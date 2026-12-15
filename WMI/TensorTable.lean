import WMI.TensorRow
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

/-! Word-RAM Cartesian products of packed row slabs, in lexicographic order. -/
namespace WMI.TensorPrune.Table

open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {F : Type} [Semiring F] {b q : ℕ}

def lineHead : List Op :=
  [.mov 170 180,.mov 171 183,.mov 172 184,.mov 173 182,.mov 174 186]
def lineBump : List Op :=
  [.alu .add 183 183 181,.mov 184 172,.alu .sub 185 185 186]

def lineBody (e : F ≃ Fin q) : Cmd :=
  .seq (block lineHead) (.seq (Row.program e) (block lineBump))

def line (e : F ≃ Fin q) : Cmd := .loop 185 (lineBody e)

def lineBill (e : F ≃ Fin q) (p r : ℕ) := 1+(10+Row.bill e p)*r

structure LineArgs (s : State b) (x y z p r q : ℕ) : Prop where
  lhs : s.reg 180 = word b x
  stride : s.reg 181 = word b (p*q)
  packets : s.reg 182 = word b p
  rhs : s.reg 183 = word b y
  out : s.reg 184 = word b z
  count : s.reg 185 = word b r
  one : s.reg 186 = word b 1

structure LineRoom (b q x y z p r : ℕ) : Prop where
  xf : x+p*q ≤ 2^b
  yf : y+r*(p*q) ≤ 2^b
  zf : z+r*(p*q) ≤ 2^b
  pf : p < 2^b
  rf : r < 2^b
  qf : q < 2^b
  xa : x+p*q ≤ z ∨ z+r*(p*q) ≤ x
  ya : y+r*(p*q) ≤ z ∨ z+r*(p*q) ≤ y

theorem line_saved (e : F ≃ Fin q) (a : Reg) (ha : 187 ≤ a.val) :
    Rows.saves a (line e) = true := by
  have ne (z : Reg) (hz : z.val < 187) : a ≠ z :=
    fun h => by rw [h] at ha; omega
  simp [line,lineBody,lineHead,lineBump,Rows.saves,Rows.silent,block,
    Row.avoids e a (by omega),ne 170 (by decide),ne 171 (by decide),ne 172 (by decide),
    ne 173 (by decide),ne 174 (by decide),ne 183 (by decide),ne 184 (by decide),ne 185 (by decide)]

theorem line_exec (e : F ≃ Fin q) {x y z p r : ℕ} {s : State b}
    (h : LineArgs s x y z p r q) (hr : LineRoom b q x y z p r) :
    ∃ t, Exec (line e) s (lineBill e p r) t ∧ Row.Frame s t z (r*(p*q)) ∧
      LineArgs t x (y+r*(p*q)) (z+r*(p*q)) p 0 q ∧
      ∀ j<r, ∀ u<p, ∀ (lane : Fin b) (A B : F),
        Enc (Image.codec e) s (word b (x+u*q)) lane A →
        Enc (Image.codec e) s (word b (y+j*(p*q)+u*q)) lane B →
        Enc (Image.codec e) t (word b (z+j*(p*q)+u*q)) lane (A*B) := by
  induction r generalizing s y z with
  | zero =>
    exact ⟨s, by simpa [line,lineBill] using (.stop h.count : Exec (.loop 185 _) s 1 s),
      fun _ _ => rfl, by simpa using h, fun j hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ r ih =>
    let a := execute lineHead s
    have hx := hr.xf
    have hy := hr.yf
    have hz := hr.zf
    have hxa := hr.xa
    have hya := hr.ya
    simp only [Nat.succ_mul] at hy hz hxa hya
    have hA : Row.Args a x y z p := ⟨h.lhs,h.rhs,h.out,h.packets,h.one⟩
    have hR : Row.Room b q x y z p :=
      ⟨hx,by omega,by omega,hr.pf,hr.qf,by omega,by omega⟩
    obtain ⟨u,hu,huf,hfinish,hvalue⟩ := Row.exec e hA hR
    have keeps (w : Reg) (hw : 176 ≤ w.val) : u.reg w = s.reg w :=
      by
      have ne (z : Reg) (hz : z.val < 176) : w ≠ z :=
        fun h => by rw [h] at hw; omega
      rw [Rows.saved hu w (Row.avoids _ _ hw)]
      simp [a,lineHead,Op.exec,State.put,ne 170 (by decide),ne 171 (by decide),
        ne 172 (by decide),ne 173 (by decide),ne 174 (by decide)]
    let v := execute lineBump u
    have hv : LineArgs v x (y+p*q) (z+p*q) p r q := by
      refine ⟨(keeps _ (by decide)).trans h.lhs,(keeps _ (by decide)).trans h.stride,
        (keeps _ (by decide)).trans h.packets,?_,hfinish.target,?_,(keeps _ (by decide)).trans h.one⟩
      · change Bin.eval .add (u.reg 183) (u.reg 181) = _
        rw [keeps _ (by decide),keeps _ (by decide),h.rhs,h.stride,wAdd]
      · change Bin.eval .sub (u.reg 185) (u.reg 186) = _
        rw [keeps _ (by decide),keeps _ (by decide),h.count,h.one,wSub hr.rf (by omega)]
        rfl
    have hvR : LineRoom b q x (y+p*q) (z+p*q) p r :=
      ⟨hx,by omega,by omega,hr.pf,Nat.lt_of_succ_lt hr.rf,hr.qf,by omega,by omega⟩
    obtain ⟨t,ht,htf,hfinal,hout⟩ := ih hv hvR
    have hex : Exec (line e) s (lineBill e p (r+1)) t := by
      rw [show lineBill e p (r+1) =
        1+(lineHead.length+(Row.bill e p+lineBump.length))+1+lineBill e p r by
          simp [lineBill,lineHead,lineBump,Nat.mul_succ]; omega]
      exact .more (h.count ▸ wNonzero hr.rf (by omega))
        (.seq (block_exec _ _) (.seq hu (block_exec _ _))) ht
    refine ⟨t,hex,?_,?_,?_⟩
    · intro ptr hp
      simp only [Nat.succ_mul] at hp
      exact (htf ptr (by omega)).trans (huf ptr (by omega))
    · simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm (p*q)] using hfinal
    · intro j hj w hw lane A B ha hb
      have hwp := Nat.mul_le_mul_right q (show w+1≤p by omega)
      rw [Nat.succ_mul] at hwp
      by_cases h0 : j=0
      · subst j
        simp only [Nat.zero_mul,Nat.add_zero] at hb ⊢
        exact (Row.preserve e (by omega) (Or.inl (by omega)) htf lane _).mpr
          (hvalue w hw lane A B ha hb)
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have hjm := Nat.mul_le_mul_right (p*q) (show j+1≤r by omega)
        rw [Nat.succ_mul] at hjm
        have hA' : Enc (Image.codec e) v (word b (x+w*q)) lane A :=
          (Row.preserve e (by omega) (by omega) huf lane _).mpr ha
        have hB' : Enc (Image.codec e) v (word b (y+p*q+j*(p*q)+w*q)) lane B :=
          (Row.preserve e (by omega) (by omega) huf lane _).mpr
            (by
              have heq := hb
              change Enc (Image.codec e) a (word b (y+(j+1)*(p*q)+w*q)) lane B at heq
              simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm (p*q)] using heq)
        simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm (p*q)] using
          hout j (by omega) w hw lane A B hA' hB'


def gridHead : List Op :=
  [.mov 180 190,.mov 183 191,.mov 184 193,.mov 185 192,.mov 186 195]
def gridBump : List Op :=
  [.alu .add 190 190 181,.mov 193 184,.alu .sub 194 194 195]

def gridBody (e : F ≃ Fin q) : Cmd :=
  .seq (block gridHead) (.seq (line e) (block gridBump))

def grid (e : F ≃ Fin q) : Cmd := .loop 194 (gridBody e)

def gridBill (e : F ≃ Fin q) (p n m : ℕ) := 1+(10+lineBill e p n)*m

structure GridArgs (s : State b) (x y z p n m q : ℕ) : Prop where
  lhs : s.reg 190 = word b x
  rhs : s.reg 191 = word b y
  target : s.reg 193 = word b z
  stride : s.reg 181 = word b (p*q)
  packets : s.reg 182 = word b p
  rB : s.reg 192 = word b n
  rA : s.reg 194 = word b m
  one : s.reg 195 = word b 1

structure GridRoom (b q x y z p n m : ℕ) : Prop where
  xf : x+m*(p*q) ≤ 2^b
  yf : y+n*(p*q) ≤ 2^b
  zf : z+m*(n*(p*q)) ≤ 2^b
  pf : p < 2^b
  nf : n < 2^b
  mf : m < 2^b
  qf : q < 2^b
  xa : x+m*(p*q) ≤ z ∨ z+m*(n*(p*q)) ≤ x
  ya : y+n*(p*q) ≤ z ∨ z+m*(n*(p*q)) ≤ y

theorem grid_exec (e : F ≃ Fin q) {x y z p n m : ℕ} {s : State b}
    (h : GridArgs s x y z p n m q) (hr : GridRoom b q x y z p n m) :
    ∃ t, Exec (grid e) s (gridBill e p n m) t ∧ Row.Frame s t z (m*(n*(p*q))) ∧
      GridArgs t (x+m*(p*q)) y (z+m*(n*(p*q))) p n 0 q ∧
      ∀ i<m, ∀ j<n, ∀ u<p, ∀ (lane : Fin b) (A B : F),
        Enc (Image.codec e) s (word b (x+i*(p*q)+u*q)) lane A →
        Enc (Image.codec e) s (word b (y+j*(p*q)+u*q)) lane B →
        Enc (Image.codec e) t (word b (z+i*(n*(p*q))+j*(p*q)+u*q)) lane (A*B) := by
  induction m generalizing s x z with
  | zero =>
    exact ⟨s, by simpa [grid,gridBill] using (.stop h.rA : Exec (.loop 194 _) s 1 s),
      fun _ _ => rfl, by simpa using h, fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ m ih =>
    let a := execute gridHead s
    have hx := hr.xf
    have hy := hr.yf
    have hz := hr.zf
    have hxa := hr.xa
    have hya := hr.ya
    simp only [Nat.succ_mul] at hx hz hxa hya
    have hA : LineArgs a x y z p n q := ⟨h.lhs,h.stride,h.packets,h.rhs,h.target,h.rB,h.one⟩
    have hR : LineRoom b q x y z p n :=
      ⟨by omega,hy,by omega,hr.pf,hr.nf,hr.qf,by omega,by omega⟩
    obtain ⟨u,hu,huf,hfinish,hvalue⟩ := line_exec e hA hR
    have keeps (w : Reg) (hw : 187 ≤ w.val) : u.reg w = s.reg w := by
      have ne (z : Reg) (hz : z.val < 187) : w ≠ z :=
        fun h => by rw [h] at hw; omega
      rw [Rows.saved hu w (line_saved _ _ hw)]
      simp [a,gridHead,Op.exec,State.put,ne 180 (by decide),ne 183 (by decide),
        ne 184 (by decide),ne 185 (by decide),ne 186 (by decide)]
    let v := execute gridBump u
    have hv : GridArgs v (x+p*q) y (z+n*(p*q)) p n m q := by
      refine ⟨?_,(keeps _ (by decide)).trans h.rhs,hfinish.out,hfinish.stride,
        hfinish.packets,(keeps _ (by decide)).trans h.rB,?_,(keeps _ (by decide)).trans h.one⟩
      · change Bin.eval .add (u.reg 190) (u.reg 181) = _
        rw [keeps _ (by decide),h.lhs,hfinish.stride,wAdd]
      · change Bin.eval .sub (u.reg 194) (u.reg 195) = _
        rw [keeps _ (by decide),keeps _ (by decide),h.rA,h.one,wSub hr.mf (by omega)]
        rfl
    have hvR : GridRoom b q (x+p*q) y (z+n*(p*q)) p n m :=
      ⟨by omega,hy,by omega,hr.pf,hr.nf,Nat.lt_of_succ_lt hr.mf,hr.qf,by omega,by omega⟩
    obtain ⟨t,ht,htf,hfinal,hout⟩ := ih hv hvR
    have hex : Exec (grid e) s (gridBill e p n (m+1)) t := by
      rw [show gridBill e p n (m+1) =
        1+(gridHead.length+(lineBill e p n+gridBump.length))+1+gridBill e p n m by
          simp [gridBill,gridHead,gridBump,Nat.mul_succ]; omega]
      exact .more (h.rA ▸ wNonzero hr.mf (by omega))
        (.seq (block_exec _ _) (.seq hu (block_exec _ _))) ht
    refine ⟨t,hex,?_,?_,?_⟩
    · intro ptr hp
      simp only [Nat.succ_mul] at hp
      exact (htf ptr (by omega)).trans (huf ptr (by omega))
    · simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm (p*q),Nat.add_comm (n*(p*q))] using hfinal
    · intro i hi j hj w hw lane A B ha hb
      have hwp := Nat.mul_le_mul_right q (show w+1≤p by omega)
      have hjp := Nat.mul_le_mul_right (p*q) (show j+1≤n by omega)
      rw [Nat.succ_mul] at hwp hjp
      by_cases h0 : i=0
      · subst i
        simp only [Nat.zero_mul,Nat.add_zero] at ha ⊢
        exact (Row.preserve e (by omega) (Or.inl (by omega)) htf lane _).mpr
          (hvalue j hj w hw lane A B ha hb)
      · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have hip := Nat.mul_le_mul_right (p*q) (show i+1≤m by omega)
        rw [Nat.succ_mul] at hip
        have hA' : Enc (Image.codec e) v (word b (x+p*q+i*(p*q)+w*q)) lane A :=
          (Row.preserve e (by omega) (by omega) huf lane _).mpr
            (by
              have heq := ha
              change Enc (Image.codec e) a (word b (x+(i+1)*(p*q)+w*q)) lane A at heq
              simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm (p*q)] using heq)
        have hB' : Enc (Image.codec e) v (word b (y+j*(p*q)+w*q)) lane B :=
          (Row.preserve e (by omega) (by omega) huf lane _).mpr hb
        simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm (n*(p*q))] using
          hout i (by omega) j hj w hw lane A B hA' hB'

theorem compiled (e : F ≃ Fin q) {x y z p n m : ℕ} {s : State b}
    (h : GridArgs s x y z p n m q) (hr : GridRoom b q x y z p n m)
    (pc : (grid e).span < 2^b) :
    ∃ t, RAM.run (compile (grid e)) (gridBill e p n m+1) (word b 0) s = some t ∧
      Row.Frame s t z (m*(n*(p*q))) ∧
      ∀ i<m, ∀ j<n, ∀ u<p, ∀ (lane : Fin b) (A B : F),
        Enc (Image.codec e) s (word b (x+i*(p*q)+u*q)) lane A →
        Enc (Image.codec e) s (word b (y+j*(p*q)+u*q)) lane B →
        Enc (Image.codec e) t (word b (z+i*(n*(p*q))+j*(p*q)+u*q)) lane (A*B) := by
  obtain ⟨t,he,hf,_,hv⟩ := grid_exec e h hr
  exact ⟨t,he.run_compile pc,hf,hv⟩

omit [Semiring F] in
theorem wide_charge (e : F ≃ Fin q) {r N : ℕ} (hr : 0<r) (hRN : r≤N) :
    gridBill e (Rows.parts N (Nat.sqrt r)) r r + 1 ≤
      12*(35+Tape.cost (Image.codec e))*N*r*Nat.sqrt r := by
  let L := Nat.sqrt r
  let p := Rows.parts N L
  let c := Tape.cost (Image.codec e)
  have hL : 0<L := Nat.sqrt_pos.mpr hr
  have hLn : L≤N := (Nat.sqrt_le_self r).trans hRN
  have hpl : p*L ≤ N+L-1 := Nat.div_mul_le_self _ _
  have hpN : (p+1)*L ≤ 3*N := by rw [Nat.succ_mul]; omega
  have hsq : r < (L+1)*(L+1) := by
    dsimp [L]
    exact Nat.lt_succ_sqrt _ 
  have hs : r≤4*L*L := by
    have hh := Nat.mul_le_mul (show L+1≤2*L by omega) (show L+1≤2*L by omega)
    nlinarith
  have hpr : (p+1)*r ≤ 12*N*L := calc
    _ ≤ (p+1)*(4*L*L) := Nat.mul_le_mul_left _ hs
    _ = 4*L*((p+1)*L) := by ac_rfl
    _ ≤ (4*L)*(3*N) := Nat.mul_le_mul_left _ hpN
    _ = 12*N*L := by ring
  have hrr : r ≤ r*r := by
    simpa using Nat.mul_le_mul_right r (show 1≤r by omega)
  have hpqr : r*r ≤ (p+1)*(r*r) := by
    simpa using Nat.mul_le_mul_right (r*r) (show 1≤p+1 by omega)
  change gridBill e p r r + 1 ≤ _
  have hb : gridBill e p r r + 1 ≤ (35+c)*((p+1)*r)*r := by
    dsimp [gridBill, lineBill, Row.bill, c]
    have hbig := Nat.mul_le_mul_left (Tape.cost (Image.codec e)) hpqr
    nlinarith
  calc
    _ ≤ (35+c)*((p+1)*r)*r := hb
    _ ≤ (35+c)*(12*N*L)*r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpr)
    _ = _ := by ring

end WMI.TensorPrune.Table
