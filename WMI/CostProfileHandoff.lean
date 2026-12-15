import WMI.CostProfileAnyAllocation

/-! Native handoff from the certified tensor profile to the original
label remapping and compact gather ABI. The radix pointer is rebuilt
from the still intact input header; no volatile register need survive
the expression kernel. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.TensorPrune.Order
variable {F : Type} [Field F] {b q i h p d cap bound src bits r n : ℕ}
variable {s start : State b} {g : Layout} {W : Word b → Prop}

theorem completed_tree_headers (e : F ≃ Fin q) (P : Policy e g b bits cap bound)
    (residual : Cmd) (fee : ℕ → ℕ) (paid : ResidualContract e g P residual fee)
    (M : Matrix (Fin (height h)) (Fin g.columns) F)
    (V : P.valid i h p 0 src W) (H : Header g s)
    (A : Cursor s i h p 0 0) (I : Resident e s g i src M) :
    ∃ (t : State b) (k : ℕ) (Y : Finset (Fin g.columns)), ∃ _ : WMI.Cost.Merge.OrderedTape t (g.out i) Y,
      Exec (code (callbacks e residual)) s k t ∧
      k≤callbackBill g bits fee h+overhead h+7 ∧ Header g t ∧
      (∀ a : Word b, W a → t.mem a = s.mem a) ∧ Plan h M Y := by
  obtain ⟨u,k,Y,o,J,hk,Hu,hp,hl⟩ := build e P residual fee paid M V H A I
  have G := P.scope V
  obtain ⟨run,hf,hw⟩ := run_root J A G.room G.watchStack
  let t := (Op.lit 224 0).exec u
  let tt := OrderedTape.keep_mem (v:=t) o rfl
  have HH : Header g t := ⟨Hu.metadata,Hu.tapes,Hu.slots,Hu.packets,Hu.lanes,Hu.width,Hu.mask,Hu.half⟩
  exact ⟨t,k+overhead h+7,Y,tt,run,by omega,HH,hw,hp⟩

def handOps : List Op :=
  WMI.Cold.boot ++
    [.alu .add 132 207 204,.alu .add 132 132 203,.alu .add 191 231 232,.alu .add 192 236 233]

def handoff := block handOps

theorem handoff_exec (H : Header g s) (hR : s.mem (word b 0)=word b r)
    (hN : s.mem (word b 1)=word b n) :
    let t := execute handOps s
    Exec handoff s 13 t ∧ t.mem=s.mem ∧
      t.reg 132=word b (WMI.Cost.Radix.layout r n).src ∧
      t.reg 191=word b (g.out 1) ∧ t.reg 192=word b (g.mask+g.packets) := by
  let t := execute handOps s
  have cold := WMI.Cost.Radix.headed hR hN
  let u := execute WMI.Cold.boot s
  refine ⟨block_exec handOps s,rfl,?_,?_,?_⟩
  · change Bin.eval .add (Bin.eval .add (u.reg 207) (u.reg 204)) (u.reg 203) = _
    rw [cold.start,cold.cols,cold.rows,wAdd,wAdd];rfl
  · change Bin.eval .add (s.reg 231) (s.reg 232) = _
    rw [H.tapes,H.slots,wAdd];simp [Layout.out]
  · change Bin.eval .add (s.reg 236) (s.reg 233) = _
    rw [H.mask,H.packets,wAdd]

theorem hand_selection (e : F ≃ Fin q) {p0 Hh : ℕ}
    (C : AnyAllocation e g b bits p0 Hh) {S : Finset (Fin n)}
    {ord : Equiv.Perm (Fin n)} (T : WMI.Cost.Merge.OrderedTape s (g.out 1) S)
    (H : Header g s) (hR : s.mem (word b 0)=word b r) (hN : s.mem (word b 1)=word b n)
    (hcount : S.card≤r^2) (hZ : r*r≤2^Hh)
    (hord : ∀ j, s.mem (word b ((WMI.Cost.Radix.layout r n).src+j.val)) = word b (ord j).val)
    (before : (WMI.Cost.Radix.layout r n).src+n≤g.out 1)
    (gFit : g.mask+g.packets+WMI.Cost.Gather.size r*r^2<2^b)
    (preserved : ∀ a : Word b, a.val<WMI.Cost.Radix.frameEnd r n → s.mem a=start.mem a) :
    ∃ t, Exec handoff s 13 t ∧
      WMI.Cost.ProfileOrder.Selection start t ord S T.enumeration r (g.out 1) (g.mask+g.packets) := by
  let t := execute handOps s
  obtain ⟨run,tm,ho,hp,hg⟩ := handoff_exec H hR hN
  let tu := OrderedTape.keep_mem (v:=t) T tm
  have hF : g.out 1+2^Hh+1≤g.mask := C.base.tapeHi (by have := Nat.two_pow_pos Hh;omega)
  have hS : S.card≤2^Hh := hcount.trans (by simpa [pow_two] using hZ)
  have choose : WMI.Cost.ProfileOrder.Input t (g.out 1) ord (Subtype.val ∘ T.enumeration) r := by
    have mem := tu.toInput hp ho (fun j => (congrFun tm _).trans (hord j))
    -- The finite enumerations of equal resident index lists agree.
    refine ⟨mem.profileReg,mem.sortReg,mem.count,?_,mem.order⟩
    intro j
    rw [tm]
    exact T.memEnum j
  have hP : WMI.Cold.scratch r n+n+r≤g.out 1 := by
    change (WMI.Cost.Radix.layout r n).src≤g.out 1
    omega
  have hEnd := C.base.maskFit
  have hM := Nat.mul_le_mul_left (WMI.Cost.Gather.size r) hcount
  exact ⟨t,run,⟨choose,⟨before,by omega⟩,hg,⟨hP,by omega,by omega⟩,
    fun a ha => (congrFun tm a).trans (preserved a ha)⟩⟩

theorem plan_profile (a : WMI.Contract.Problem F r n) (ord : Equiv.Perm (Fin n))
    (hA : Antitone (a.weight ∘ ord)) (hr : r*r≤height h) (S : Finset (Fin n))
    (J : Plan h (paddedInput (WMI.Cost.ProfileOrder.columns a.left ord)
      (WMI.Cost.ProfileOrder.columns a.right ord) hr) S) :
    WMI.TensorPrune.ReplacementProfile
      (WMI.Cost.ProfileOrder.columns a.left ord) (WMI.Cost.ProfileOrder.columns a.right ord)
      (a.weight ∘ ord) S ∧ S.card≤r^2 := by
  have B : Basis (K := F) (WMI.TensorPrune.productColumn (WMI.Cost.ProfileOrder.columns a.left ord)
      (WMI.Cost.ProfileOrder.columns a.right ord)) S :=
    J.correct.pull_linear (padTensor hr) (padTensor_injective hr)
  have hc := LinearIndependent.fintype_card_le_finrank B.indep
  exact ⟨B.replacement _ _ _ hA,by simpa [Module.finrank_fintype_fun_eq_card,pow_two] using hc⟩

end WMI.Cost.ProfileDriver

