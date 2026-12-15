import WMI.PivotTwinDualMeta

/-! Packed entry around rebase. The input relation is the actual pair
of priority-ordered primal banks, not a preinstalled reverse image or
directory. The machine initializes the directory and both transposes. -/
namespace WMI.PivotCache.TwinDual.Cold.Enter
open WMI.RAM WMI.Packed WMI.StepTranspose WMI.Cost
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side Book)
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] {b q r n H g h : ℕ} {s t : State b}
  {e : F ≃ Fin q} {B : Book F r n} {η : ℝ} {P : Engines e η g h}
  {hb : 2^H≤b} {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)}

abbrev layout (P : Engines e η g h) (r n H : ℕ) :=
  PlaceFixed.layout P r n H

structure Bare (P : Engines e η g h) (B : Book F r n) (s : State b) (H : ℕ)
    (hb : 2^H≤b) (perm : Bool → Fin (cols r n) ≃ Fin (cols r n)) : Prop where
  room : Room P (layout P r n H perm) H b
  rows : s.mem (word b 0)=word b r
  cols : Bank.Header s n
  planes : ∀ x, Bank.Suspended e (CrossBlock.permute (perm x) (B.cache x)) s
    (Nat.two_pow_pos H) hb (side g h x) n
  labels : ∀ x, Labels.Image s (SlotsInit.index x r n) (SlotsInit.inv x r n) (B.layout x).labels
  pos : ∀ x, Position.Image s (PlaceFixed.lowMap r n x) (perm x)
  eval : ∀ x, (B.cache x).eval=(B.layout x).A

theorem below (R : Room P (layout P r n H perm) H b) (fr : Meta.Frame (layout P r n H perm) s t)
    (a : Word b) (ha : a.val<SlotsInit.stop r n) : t.mem a=s.mem a := by
  have A := R.keylow
  have L := R.metaLow false
  have Q := R.metaLow true
  exact fr a (Or.inl (ha.trans_le A)) (Or.inl (by omega)) (Or.inl (by omega))

theorem above (R : Room P (layout P r n H perm) H b) (fr : Meta.Frame (layout P r n H perm) s t)
    (a : Word b) (ha : start g h n false≤a.val) : t.mem a=s.mem a :=
  fr a (Or.inr (R.keyhigh.trans ha)) (Or.inr ((R.metaHi false).trans ha)) (Or.inr ((R.metaHi true).trans ha))

private theorem map_mem (fr : Meta.Frame (layout P r n H perm) s t) {x : Bool}
    (a : Word b) (lo : PlaceFixed.lowMap r n x≤a.val)
    (hi : a.val<PlaceFixed.lowMap r n x+cols r n) : t.mem a=s.mem a := by
  let Z := layout P r n H perm
  apply fr a (Or.inr ?_) ?_ ?_
  · change PlaceFixed.lowKeys n+4≤a.val
    cases x <;> unfold PlaceFixed.lowMap at lo <;> simp at lo <;> omega
  · change a.val<PlaceFixed.lowHeader r n false+16 ∨ PlaceFixed.lowHeader r n false+25≤a.val
    cases x
    · apply Or.inl
      unfold PlaceFixed.lowHeader
      omega
    · apply Or.inr
      simp only [PlaceFixed.lowHeader,PlaceFixed.lowMap] at lo ⊢
      simp at lo ⊢
      omega
  · apply Or.inl
    change a.val<PlaceFixed.lowHeader r n true+16
    cases x <;> simp only [PlaceFixed.lowHeader,PlaceFixed.lowMap] at hi ⊢ <;> simp at hi ⊢ <;> omega

theorem activate (A : Bare P B s H hb perm)
    (M : Meta.Ready P (layout P r n H perm) t H) (fr : Meta.Frame (layout P r n H perm) s t) :
    Primal P (layout P r n H perm) B t H hb := by
  let R := A.room
  have B1 : 1 < SlotsInit.stop r n := R.old.header.trans_le (Nat.le_add_right _ _)
  have f : 1<2^b := by have := Nat.lt_two_pow_self (n:=b);have := Nat.two_pow_pos H;have := R.hB;omega
  have m₀ := below R fr (word b 0) (by rw [word_exact (by omega)];omega)
  have m₁ := below R fr (word b 1) (by rw [word_exact f];omega)
  refine ⟨R,m₀.trans A.rows,m₁.trans A.cols,M.1,?_⟩
  intro x
  exact ⟨(A.planes x).frame (fun a ha _ => above R fr a ((R.start_le x).trans ha)),
    PackedPrep.labels_keep (A.labels x) (by have a := (SlotsInit.bounds x r n).2;change SlotsInit.index x r n+cols r n+cols r n≤SlotsInit.stop r n;omega)
      (fun a h => below R fr a h),
    (A.pos x).frame (fun z lo hi => map_mem fr z lo hi),(M.2 x).1,(M.2 x).2,A.eval x⟩

def code (P : Engines e η g h) := Cmd.seq (Meta.code q g h (PlaceFixed.edge P)) (Cold.code q g h 8)

theorem exec (A : Bare P B s H hb perm) (empty : B.Empty)
    (hl : s.reg 247=word b (2^H)) (hd : s.reg 246=word b H)
    (text : (code P).span<2^b) :
    ∃ t k, Exec (code P) s k t ∧ RAM.run (compile (code P)) (k+1) (word b 0) s=some t ∧
      k+1≤Meta.ticks g h (PlaceFixed.edge P)+fee q r n H g h 8 ∧
      Present P (layout P r n H perm) B t H hb ∧
      (∀ a : Word b, a.val<SlotsInit.stop r n ∨ stop (layout P r n H perm) q H≤a.val →
        t.mem a=s.mem a) ∧
      (∀ a : Word b, Off (layout P r n H perm).keys ((layout P r n H perm).keys+4) a.val →
        (∀ x, Off (((layout P r n H perm).data x).headerAddr+16)
          (((layout P r n H perm).data x).headerAddr+25) a.val ∧
          Off ((layout P r n H perm).data x).base
            (Planes.endDst ((layout P r n H perm).data x).base q H r (cols r n)) a.val ∧
          Off ((layout P r n H perm).data x).tile (((layout P r n H perm).data x).tile+2^H) a.val) →
        t.mem a=s.mem a) := by
  have pc := text
  simp only [code,Cmd.span] at pc
  let R := A.room
  obtain ⟨v,m,_,M,fr⟩ := Meta.exec R A.cols A.rows hl hd (by omega)
  have V := activate A M fr
  obtain ⟨t,k,f,_,hb',T,_,F,G⟩ := Cold.exec V empty (PlaceFixed.key_slot P perm) (by omega)
  have go : Exec (code P) s (Meta.ticks g h (PlaceFixed.edge P)+k) t := .seq m f
  refine ⟨t,_,go,go.run_compile text,by omega,T,?_,?_⟩
  · intro a ha
    rcases ha with l | hi
    · have l' := l.trans_le ((R.old.low false).trans (R.prior false))
      exact (F a (Or.inl l')).trans (below R fr a l)
    · have hi' : start g h n false≤a.val := ((R.bankOrder false).trans (R.bankStop false)).trans hi
      exact (F a (Or.inr hi)).trans (above R fr a hi')
  · intro a hK S
    exact (G a (fun x => (S x).2)).trans (fr a hK (S false).1 (S true).1)

end WMI.PivotCache.TwinDual.Cold.Enter
