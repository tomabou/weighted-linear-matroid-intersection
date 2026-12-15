import WMI.PivotUWrite
import WMI.PivotPlaneFlush

/-!
# The packed U append, including entering-lane extraction

Only one selected lane is read from each packed baseline row and each old
V row. These O(r+k) scalar cells are staged once. The new column of U
appears in both its scalar mirror and its resident broadcast panel. No
full-width V unpack, future pivot, or whole-scale proof is used.
-/
namespace WMI.PivotCache.UAppend

open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.Word
variable {F : Type} [Field F] {b q r n addr ds pR sR L : Nat}
variable {s t : State b} {e : F ≃ Fin q} {C : Cache F r n} {i : Fin r} {j : Fin n}
variable {A : UWrite.Area}

structure PackedArgs (s : State b) (addr ds pR sR packet lane : Nat) : Prop where
  base : s.reg 212 = word b addr
  bstride : s.reg 215 = word b ds
  right : s.reg 218 = word b pR
  rstride : s.reg 219 = word b sR
  packet : s.reg 239 = word b packet
  lane : s.reg 240 = word b lane

structure ScalarInputs (e : F ≃ Fin q) (s : State b) (A : UWrite.Area) (C : Cache F r n) : Prop where
  old : ∀ i, Cells e s (A.u+i.val*A.cap) (C.history.map fun o => o.u i)
  sub : Table e (·-·) s A.sub
  add : Table e (·+·) s A.add
  mul : Table e (·*·) s A.mul
  inv : Append.Inverses e s A.inv

def selectB (q : Nat) : List Op :=
  [.mov 230 212,.mov 223 215,.mov 231 239,.lit 232 q,.mov 233 240,
   .mov 225 186,.mov 226 199,.mov 227 195]

def selectV : List Op :=
  [.mov 230 218,.mov 223 219,.mov 225 187,.mov 226 185]

def stage (q : Nat) : Cmd := .seq (block (selectB q))
  (.seq (URead.code q) (.seq (block selectV) (URead.code q)))

def code (q : Nat) : Cmd := .seq (stage q) (UWrite.code q)

def stageTicks (q r k : Nat) := 14+(10+7*q)*(r+k)
def ticks (q r k : Nat) := stageTicks q r k+UWrite.ticks q r k

private theorem selectB_saves (q : Nat) (z : Reg)
    (h : z.val<223 ∨ 233<z.val) : Rows.saves z (block (selectB q)) = true := by
  have hn (a : Reg) (h₁ : 223≤a.val) (h₂ : a.val≤233) : z ≠ a := by intro he; subst z; omega
  simp [selectB,block,Rows.saves,Rows.silent,hn 230 (by decide) (by decide),
    hn 223 (by decide) (by decide),hn 231 (by decide) (by decide),hn 232 (by decide) (by decide),
    hn 233 (by decide) (by decide),hn 225 (by decide) (by decide),hn 226 (by decide) (by decide),
    hn 227 (by decide) (by decide)]

private theorem selectV_saves (z : Reg) (h : z.val<223 ∨ 230<z.val) :
    Rows.saves z (block selectV) = true := by
  have hn (a : Reg) (h₁ : 223≤a.val) (h₂ : a.val≤230) : z ≠ a := by intro he; subst z; omega
  simp [selectV,block,Rows.saves,Rows.silent,hn 230 (by decide) (by decide),
    hn 223 (by decide) (by decide),hn 225 (by decide) (by decide),hn 226 (by decide) (by decide)]

theorem stage_saves (q : Nat) (z : Reg) (h : z.val<223 ∨ 238<z.val) :
    Rows.saves z (stage q) = true := by
  have hn (a : Reg) (ha : 223 ≤ a.val) (hb : a.val ≤ 238) : z ≠ a := by intro e; subst z; omega
  have hp : z.val<234 ∨ 238<z.val := by omega
  simp only [stage,Rows.saves,selectB_saves _ _ (by omega : z.val<223 ∨ 233<z.val),
    selectV_saves _ (by omega : z.val<223 ∨ 230<z.val),
    URead.saves _ _ ⟨hn 225 (by decide) (by decide),hn 226 (by decide) (by decide),
      hn 230 (by decide) (by decide),hp⟩,Bool.and_self]

private theorem stage_exec (G : UWrite.Args e A s C i) (P : PackedArgs s addr ds pR sR (j.val/L) (j.val%L))
    (hL : 0 < L) (hb : L ≤ b)
    (RB : URead.Room b q addr A.base r ds (j.val/L) q)
    (RV : URead.Room b q pR A.v C.history.length sR (j.val/L) q)
    (dsts : A.base+r ≤ A.v)
    (vEarly : ∀ h < C.history.length, pR+h*sR+(j.val/L)*q+q ≤ A.base)
    (base : PlaneFlush.StateOf e C s hL hb addr ds 0)
    (right : ∀ h : Fin C.history.length,
      Enc (Image.codec e) s (word b (pR+h.val*sR+(j.val/L)*q)) (PlaneFlush.lane j hL hb)
        (C.right h j)) :
    ∃ t, Exec (stage q) s (stageTicks q r C.history.length) t ∧
      (∀ i : Fin r, t.mem (word b (A.base+i.val)) = enc e b (C.base i j)) ∧
      (∀ k : Fin C.history.length, t.mem (word b (A.v+k.val)) = enc e b (C.right k j)) ∧
      Gather.Outside s t A.base (A.v+C.history.length-A.base) := by
  let l := PlaneFlush.lane j hL hb
  let u := execute (selectB q) s
  have Q : URead.Ready u addr A.base r ds (j.val/L) q l :=
    ⟨⟨P.base,P.packet,rfl,P.lane⟩,P.bstride,G.dot.base,G.rows,G.one⟩
  have bi (k : Fin r) : Enc (Image.codec e) u (word b (addr+k.val*ds+(j.val/L)*q)) l (C.base k j) := by
    have h := base k j
    rw [ite_eq_right (Nat.not_lt_zero _)] at h
    exact h
  obtain ⟨v,rB,vsB,fB⟩ := URead.exec Q RB (fun k => C.base k j) bi
  let w := execute selectV v
  have rs (z : Reg) (hz : z.val<223 ∨ 238<z.val) : v.reg z = s.reg z :=
    (Rows.saved rB z (URead.saves _ _ (by
      have hn (p : Reg) (hp : 223 ≤ p.val) (hq : p.val ≤ 238) : z ≠ p := by intro e; subst z; omega
      exact ⟨hn 225 (by decide) (by decide), hn 226 (by decide) (by decide),
        hn 230 (by decide) (by decide), by omega⟩))).trans
      (Rows.saved (block_exec (selectB q) _) z (selectB_saves _ _ (by omega)))
  have rp (z : Reg) (hz : z = 231 ∨ z = 232 ∨ z = 233) : v.reg z = u.reg z := by
    rcases hz with hz|hz|hz <;> subst z <;> exact Rows.saved rB _ (URead.saves q _ (by decide))
  have W : URead.Ready w pR A.v C.history.length sR (j.val/L) q l :=
    ⟨⟨(rs 218 (by decide)).trans P.right,(rp 231 (by decide)).trans Q.peek.packet,
      (rp 232 (by decide)).trans Q.peek.stride,(rp 233 (by decide)).trans Q.peek.lane⟩,
      (rs 219 (by decide)).trans P.rstride,(rs 187 (by decide)).trans G.dot.v,
      (rs 185 (by decide)).trans G.dot.active,(Rows.saved rB 227 (URead.saves q _ (by decide))).trans Q.one⟩
  have vi (k : Fin C.history.length) :
      Enc (Image.codec e) w (word b (pR+k.val*sR+(j.val/L)*q)) l (C.right k j) := by
    intro x
    rw [hit,show slot (Image.codec e) (word b (pR+k.val*sR+(j.val/L)*q)) x =
      word b (pR+k.val*sR+(j.val/L)*q+(e x).val) from wAdd _ _]
    change (v.mem _).val.testBit _ = true ↔ _
    have hx := (e x).isLt
    have ht := RV.fits k.val k.isLt
    have hh := vEarly k.val k.isLt
    rw [fB _ (Or.inl (by rw [word_exact (by omega)]; omega)), ← show slot (Image.codec e)
      (word b (pR+k.val*sR+(j.val/L)*q)) x =
      word b (pR+k.val*sR+(j.val/L)*q+(e x).val) from wAdd _ _]
    exact right k x
  obtain ⟨t,rV,vsV,fV⟩ := URead.exec W RV (fun k => C.right k j) vi
  refine ⟨t,?_,?_,vsV,?_⟩
  · have run : Exec (stage q) s (8+(URead.ticks q r+(4+URead.ticks q C.history.length))) t :=
      .seq (block_exec _ _) (.seq rB (.seq (block_exec _ _) rV))
    convert run using 1
    unfold stageTicks URead.ticks
    ring
  · intro k
    have hk := k.isLt
    have fit := RV.dest
    rw [fV _ (Or.inl (by rw [word_exact (by omega)]; omega))]
    exact vsB k
  · intro a ha
    have hD : A.base ≤ A.v+C.history.length := by omega
    exact (fV a (by omega)).trans (fB a (by omega))

omit [Field F] in
private theorem cells_read {xs : List F} {p : Nat}
    (h : ∀ i : Fin xs.length, s.mem (word b (p+i.val)) = enc e b xs[i]) :
    Cells e s p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    constructor
    · exact h ⟨0,by simp⟩
    · apply ih
      intro i
      rw [show p+1+i.val=p+i.succ.val by rw [Fin.val_succ]; omega]
      exact h i.succ

private theorem stage_args (G : UWrite.Args e A s C i)
    (H : Exec (stage q) s k t) : UWrite.Args e A t C i := by
  have keep (z : Reg) (hz : z.val<223) : t.reg z=s.reg z :=
    Rows.saved H z (stage_saves q z (Or.inl hz))
  constructor
  · constructor
    all_goals rw [keep _ (by decide)]
    all_goals first | exact G.dot.u | exact G.dot.cap | exact G.dot.base | exact G.dot.v |
      exact G.dot.ap | exact G.dot.mp | exact G.dot.ip | exact G.dot.active
  · exact (keep 183 (by decide)).trans G.plane
  · exact (keep 184 (by decide)).trans G.stride
  · exact (keep 188 (by decide)).trans G.sub
  · exact (keep 193 (by decide)).trans G.pivot
  · exact (keep 195 (by decide)).trans G.one
  · exact (keep 196 (by decide)).trans G.zero
  · exact (keep 197 (by decide)).trans G.unit
  · exact (keep 199 (by decide)).trans G.rows

theorem exec (G : UWrite.Args e A s C i) (P : PackedArgs s addr ds pR sR (j.val/L) (j.val%L))
    (initial : ScalarInputs e s A C) (R : UWrite.Bounds A r q C.history.length b)
    (hL : 0 < L) (hb : L ≤ b)
    (RB : URead.Room b q addr A.base r ds (j.val/L) q)
    (RV : URead.Room b q pR A.v C.history.length sR (j.val/L) q)
    (vEarly : ∀ h < C.history.length, pR+h*sR+(j.val/L)*q+q ≤ A.base)
    (base : PlaneFlush.StateOf e C s hL hb addr ds 0)
    (right : ∀ h : Fin C.history.length,
      Enc (Image.codec e) s (word b (pR+h.val*sR+(j.val/L)*q)) (PlaneFlush.lane j hL hb)
        (C.right h j)) :
    ∃ t, Exec (code q) s (ticks q r C.history.length) t ∧
      UWrite.RawPrefix e t C i j A r ∧ UWrite.PlanePrefix e t C i j A r ∧
      (∀ a : Word b,
        (∀ f<r, a.val ≠ UWrite.raw A f C.history.length) →
        (∀ f<r, a.val < UWrite.packed A q f C.history.length ∨
          UWrite.packed A q f C.history.length+q ≤ a.val) →
        (a.val<A.base ∨ A.v+C.history.length ≤ a.val) → t.mem a=s.mem a) := by
  obtain ⟨u,st,bas,rhs,fr⟩ := stage_exec G P hL hb RB RV R.third vEarly base right
  have lo : A.plane ≤ A.base := by have := R.second; omega
  have hi := R.fourth
  have hAdd := R.fifth
  have hMul := R.sixth
  have hInv := R.seventh
  have hEnd := R.last
  have hframe (p : Nat) (hp : p < 2^b) (hh : A.v+C.history.length ≤ p) :
      u.mem (word b p) = s.mem (word b p) := by
    apply fr
    have h := R.third
    rw [word_exact hp]
    omega
  have key (x y : F) : q*(e x).val+(e y).val<q*q := by
    simpa [Address.digit,Nat.mul_comm (e x).val q] using Address.digit_lt (e x).isLt (e y).isLt
  have old (k : Fin r) : Cells e u (A.u+k.val*A.cap) (C.history.map fun x => x.u k) := by
    apply cells_read
    intro m
    have hm : m.val < C.history.length := by simpa only [List.length_map] using m.isLt
    have hk := Address.digit_lt k.isLt (hm.trans R.active)
    unfold Address.digit at hk
    have := R.first
    have hf := RB.dest
    rw [fr _ (Or.inl (by rw [word_exact (by omega)]; omega))]
    -- Eliminate the temporary Fin cast introduced by List.map.
    change _ = enc e b ((C.history.map fun x => x.u k)[m.val])
    rw [List.getElem_map]
    have hCells (xs : List F) (p : Nat) (h : Cells e s p xs) :
        ∀ f : Fin xs.length, s.mem (word b (p+f.val)) = enc e b xs[f] := by
      induction xs generalizing p with
      | nil => intro f; exact Fin.elim0 f
      | cons x xs ih =>
        intro f
        cases f using Fin.cases with
        | zero => exact h.1
        | succ f =>
          rw [show p+f.succ.val=p+1+f.val by rw [Fin.val_succ]; omega]
          exact ih _ h.2 f
    have g := hCells _ _ (initial.old k) m
    change _ = enc e b ((C.history.map fun x => x.u k)[m.val]) at g
    rwa [List.getElem_map] at g
  have H : UWrite.Mem e A u C j := by
    refine ⟨old,bas,cells_read ?_,?_,?_,?_,?_⟩
    · intro m
      have hm : m.val < C.history.length := by simpa only [List.length_map] using m.isLt
      change _ = enc e b ((C.history.map fun x => x.v j)[m.val])
      rw [List.getElem_map]
      exact rhs ⟨m.val,hm⟩
    · intro x y
      have h := key x y
      rw [hframe _ (by unfold address; omega) (by unfold address; omega)]
      exact initial.sub x y
    · intro x y
      have h := key x y
      rw [hframe _ (by unfold address; omega) (by unfold address; omega)]
      exact initial.add x y
    · intro x y
      have h := key x y
      rw [hframe _ (by unfold address; omega) (by unfold address; omega)]
      exact initial.mul x y
    · intro x
      have h := (e x).isLt
      rw [hframe _ (by omega) (by omega)]
      exact initial.inv x
  obtain ⟨t,wr,raw,plane,_,fo⟩ := UWrite.exec (stage_args G st) H R
  refine ⟨t,.seq st wr,raw,plane,?_⟩
  intro a ha hb hc
  apply (fo a ha hb).trans
  apply fr
  have h : A.base ≤ A.v+C.history.length := by have := R.third; omega
  rwa [Nat.add_sub_of_le h]

end WMI.PivotCache.UAppend
