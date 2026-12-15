import WMI.PackedTileBind

/-! Fixed nested tiling schedule. The local protocol connects the
three loop invariants to one actual tile command. The compiler and
clock proof make no assumption of rectangular divisibility. -/
namespace WMI.Packed.Tile
open WMI.RAM
variable {b p k w u d fee : ℕ} {s t : State b}

def depthStart : List Op := [.lit 224 0,.mov 225 241]
def columnStart : List Op := [.lit 219 0,.mov 220 242]

def history (call : Cmd) : Cmd :=
  .seq (block depthStart) (depthAxis.sweep call)
def columns (call : Cmd) : Cmd :=
  .seq (block columnStart) (columnAxis.sweep (history call))
def stack (call : Cmd) : Cmd := rowAxis.sweep (columns call)

def innerFee (k d fee : ℕ) := 3+(fee+8)*Rows.parts k d
def colFee (k w u d fee : ℕ) := 3+(innerFee k d fee+8)*Rows.parts w u
def totalFee (p k w u d fee : ℕ) := 1+(colFee k w u d fee+8)*Rows.parts p u

structure Protocol (call : Cmd) (p k w u d fee : ℕ) (b : ℕ) where
  row : ℕ → ℕ → State b → Prop
  col : ℕ → ℕ → ℕ → State b → Prop
  sub : ℕ → ℕ → ℕ → ℕ → State b → Prop
  rowEnter : ∀ {i m j} {s t : State b}, 0<m → i+m=p →
    row i m s → Exec rowAxis.choose s j t → rowAxis.Prepared t i m u →
    columnAxis.Cursor (execute columnStart t) 0 w u ∧ col i 0 w (execute columnStart t)
  rowLeave : ∀ {i m} {s : State b}, 0<m → i+m=p → col i w 0 s →
    rowAxis.Prepared s i m u ∧
      row (i+min m u) (m-min m u) (execute rowAxis.advance s)
  colEnter : ∀ i {j m ticks} {s t : State b}, 0<m → j+m=w →
    col i j m s → Exec columnAxis.choose s ticks t → columnAxis.Prepared t j m u →
    depthAxis.Cursor (execute depthStart t) 0 k d ∧ sub i j 0 k (execute depthStart t)
  colLeave : ∀ i {j m} {s : State b}, 0<m → j+m=w → sub i j k 0 s →
    columnAxis.Prepared s j m u ∧
      col i (j+min m u) (m-min m u) (execute columnAxis.advance s)
  issue : ∀ i j {h m ticks} {s t : State b}, 0<m → h+m=k →
    sub i j h m s → Exec depthAxis.choose s ticks t → depthAxis.Prepared t h m d →
    ∃ v steps, Exec call t steps v ∧ steps≤fee ∧ depthAxis.Prepared v h m d ∧ sub i j (h+min m d) (m-min m d) (execute depthAxis.advance v)

variable {call : Cmd}

theorem histories (T : Protocol call p k w u d fee b) (i : ℕ) {j m ticks : ℕ}
    {a v : State b} (pos : 0<m) (sum : j+m=w) (H : T.col i j m a)
    (choose : Exec columnAxis.choose a ticks v) (shape : columnAxis.Prepared v j m u)
    (depth : 0<d) (hd : d<2^b) (hk : k<2^b) :
    ∃ t j₁, Exec (history call) v j₁ t ∧ j₁ ≤ innerFee k d fee ∧
      columnAxis.Prepared t j m u ∧
      T.col i (j+min m u) (m-min m u) (execute columnAxis.advance t) := by
  obtain ⟨ready,S⟩ := T.colEnter i pos sum H choose shape
  obtain ⟨t,k₁,bill,go,K,C,_,out,_⟩ :=
    Axis.sweep_exec (fee:=fee) (x:=0) (m:=k) (I:=T.sub i j) depth hd (by simpa using hk)
      ready S (fun pos e cur sel shape => T.issue i j pos (by simpa using e) cur sel shape)
  rw [Nat.zero_add] at out
  refine ⟨t,_,.seq (block_exec _ _) go,?_,T.colLeave i pos sum out⟩
  unfold innerFee
  rw [Nat.add_mul]
  change 2+k₁≤_
  omega

theorem columns_exec (T : Protocol call p k w u d fee b) {i m ticks : ℕ}
    {a v : State b} (pos : 0<m) (sum : i+m=p) (H : T.row i m a)
    (choose : Exec rowAxis.choose a ticks v) (shape : rowAxis.Prepared v i m u)
    (width : 0<u) (hu : u<2^b) (hw : w<2^b)
    (depth : 0<d) (hd : d<2^b) (hk : k<2^b) :
    ∃ t j₁, Exec (columns call) v j₁ t ∧ j₁≤colFee k w u d fee ∧
      rowAxis.Prepared t i m u ∧
      T.row (i+min m u) (m-min m u) (execute rowAxis.advance t) := by
  obtain ⟨ready,S⟩ := T.rowEnter pos sum H choose shape
  obtain ⟨t,l,bill,go,K,C,_,out,_⟩ :=
    Axis.sweep_exec (fee:=innerFee k d fee) (x:=0) (m:=w) (I:=T.col i)
      width hu (by simpa using hw) ready S
      (fun pos e cur sel shape => histories T i pos (by simpa using e) cur sel shape depth hd hk)
  rw [Nat.zero_add] at out
  refine ⟨t,_,.seq (block_exec _ _) go,?_,T.rowLeave pos sum out⟩
  unfold colFee
  rw [Nat.add_mul]
  change 2+l≤_
  omega

theorem stack_exec (T : Protocol call p k w u d fee b) (hs : rowAxis.Cursor s 0 p u)
    (H : T.row 0 p s) (width : 0<u) (hu : u<2^b) (hp : p<2^b) (hw : w<2^b)
    (depth : 0<d) (hd : d<2^b) (hk : k<2^b) :
    ∃ t j, Exec (stack call) s j t ∧ j≤totalFee p k w u d fee ∧ T.row p 0 t := by
  obtain ⟨t,l,bill,go,K,C,_,out,_⟩ :=
    Axis.sweep_exec (fee:=colFee k w u d fee) (x:=0) (m:=p)
      width hu (by simpa using hp) hs H
      (fun pos e cur sel shape => columns_exec T pos (by simpa using e) cur sel shape width hu hw depth hd hk)
  refine ⟨t,_,go,?_,by simpa only [Nat.zero_add] using out⟩
  unfold totalFee
  rw [Nat.add_mul]
  omega

theorem stack_fee (hp : 0<p) (hw : 0<w) (hk : 0<k) :
    totalFee p k w (cap p w) (depth (cap p w)) fee ≤ (fee+31)*count p k w + 1 := by
  let u := cap p w
  let d := depth u
  have hd : 0 < d := (capacity_pos hp hw).2
  have K : 1≤Rows.parts k d := by
    exact (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have W : 1≤Rows.parts w u := by
    exact (Nat.le_div_iff_mul_le (capacity_pos hp hw).1).mpr (by omega)
  have H₁ : innerFee k d fee+8 ≤ (fee+19)*Rows.parts k d := by
    unfold innerFee
    nlinarith
  have H₂ : colFee k w u d fee+8 ≤ (fee+30)*Rows.parts k d*Rows.parts w u := by
    unfold colFee
    have H₁' := Nat.mul_le_mul_right (Rows.parts w u) H₁
    have Hpos := Nat.mul_le_mul K W
    nlinarith
  have H₃ := Nat.mul_le_mul_right (Rows.parts p u) H₂
  change totalFee p k w u d fee ≤ (fee+31)*(Rows.parts p u*Rows.parts k d*Rows.parts w u)+1
  unfold totalFee
  calc
    _ ≤ 1+(fee+30)*Rows.parts k d*Rows.parts w u*Rows.parts p u := by omega
    _ = (fee+30)*(Rows.parts p u*Rows.parts k d*Rows.parts w u)+1 := by ring
    _ ≤ _ := by gcongr;omega

end WMI.Packed.Tile
