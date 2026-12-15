import WMI.PivotTwinDualBoundary
import WMI.PivotCrossReverseBill

/-! # Enter full packed mode from two physically resident primal dictionaries
Only the two transpose output slabs and their tile workspaces are written.
At a Step start there are no correction rows, so there are no active
entries in either transposed U bank. The immutable map and geometry assume
the primal banks are already in their Step-frozen column order. -/
namespace WMI.PivotCache.TwinDual.Cold
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose WMI.Cost
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side Book)
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
variable {F : Type} [Field F] {b q r n H g h d : ℕ}
  {s t : State b} {e : F ≃ Fin q} {B : Book F r n} {η : ℝ}
  {P : Engines e η g h} {Z : Layout r n} {hb : 2^H≤b} {x : Bool}

structure PrimalSide (e : F ≃ Fin q) (Z : Layout r n) (B : Book F r n)
    (s : State b) (g h H : ℕ) (hb : 2^H≤b) (x : Bool) : Prop where
  packed : Bank.Suspended e (CrossBlock.permute (Z.data x).perm (B.cache x)) s
    (Nat.two_pow_pos H) hb (side g h x) n
  labels : Labels.Image s (SlotsInit.index x r n) (SlotsInit.inv x r n) (B.layout x).labels
  pos : Position.Image s (Z.data x).map (Z.data x).perm
  append : ReverseMove.Header s (Z.data x).headerAddr (Bank.raw (side g h x) n)
    (Z.data x).scan (Z.data x).u r q (2^H)
  refresh : ReverseEager.Meta s (Z.data x).headerAddr (Z.data x).base (Z.data x).tile H
  eval : (B.cache x).eval=(B.layout x).A

structure Primal (P : Engines e η g h) (Z : Layout r n) (B : Book F r n)
    (s : State b) (H : ℕ) (hb : 2^H≤b) : Prop where
  room : Room P Z H b
  rows : s.mem (word b 0)=word b r
  cols : Bank.Header s n
  keys : metaImage Z s
  one : ∀ x, PrimalSide e Z B s g h H hb x

theorem Primal.ofPresent (I : Present P Z B s H hb) : Primal P Z B s H hb :=
  ⟨I.room,I.rows,I.cols,I.keys,
    fun x => ⟨(I.one x).packed,(I.one x).labels,(I.one x).pos,(I.one x).append,
      (I.one x).refresh,(I.one x).eval⟩⟩

theorem Primal.keep (I : Primal P Z B s H hb)
    (fr : ∀ a : Word b, a.val<(Z.data false).scan → t.mem a=s.mem a) :
    Primal P Z B t H hb := by
  let R := I.room
  have z₀ : 1<start g h n false := R.old.header.trans_le ((Nat.le_add_right _ _).trans (R.old.low false))
  have z₁ : 1<2^b := by have := Nat.lt_two_pow_self (n:=b);have := R.hB;have := Nat.two_pow_pos H;omega
  have small : 1<(Z.data false).scan := z₀.trans_le (R.prior false)
  have fit : (Z.data false).scan≤2^b := (R.scanOrder false).trans ((R.revStop false).trans R.fit)
  have keysFit : Z.keys+4≤(Z.data false).scan := R.keyhigh.trans (R.prior false)
  refine ⟨R,?_,?_,?_,?_⟩
  · rw [fr _ (by rw [word_exact (by omega)];omega)]
    exact I.rows
  · unfold Bank.Header at *
    rw [fr _ (by rw [word_exact z₁];exact small)]
    exact I.cols
  · intro y
    have a₀ : Z.keys+(if y then 2 else 0)<(Z.data false).scan := by cases y <;> simp <;> omega
    have a₁ : Z.keys+(if y then 2 else 0)+1<(Z.data false).scan := by cases y <;> simp <;> omega
    exact ⟨(fr _ (by rw [word_exact (a₀.trans_le fit)];exact a₀)).trans (I.keys y).1,
      (fr _ (by rw [word_exact (a₁.trans_le fit)];exact a₁)).trans (I.keys y).2⟩
  · intro y
    have lb : SlotsInit.inv y r n+Seed.cols r n≤(Z.data false).scan := by
      have lim := (SlotsInit.bounds y r n).2
      have le := (R.old.low false).trans (R.prior false)
      unfold SlotsInit.inv
      omega
    have prior := R.prior false
    have mh := (R.metaHi y).trans prior
    have ref := I.one y
    refine ⟨ref.packed.frame (fun a _ ha => fr a (ha.trans_le ?_)),
      PackedPrep.labels_keep ref.labels lb fr,
      ref.pos.frame (fun a _ ha => fr a (ha.trans_le ((R.mapHi y).trans prior))),
      ref.append.keep (fun a _ ha => fr a (ha.trans_le (by omega))) (by omega),
      ref.refresh.keep (mh.trans fit) (fun a _ ha => fr a (ha.trans_le mh)),ref.eval⟩
    exact (Nat.le_add_right _ _).trans (R.bank_before_reverse y false)

private theorem keys_exec_raw (K : Bank.Header s n) (I : metaImage Z s)
    (addr : Z.keys=Bank.ptr d n) :
    ∃ t, Exec (keysCode d x) s (d+12) t ∧ t.mem=s.mem ∧
      t.reg 211=word b (Z.data x).headerAddr ∧ Bank.Controls s t := by
  obtain ⟨pos,mem,regs⟩ := Bank.position_exec d K
  let v := execute (Bank.position d) s
  let t := execute (keysBoot x) v
  have a : v.reg 90=word b Z.keys := by rw [addr]; exact pos.2
  have init : Bin.eval .add (v.reg 90) (word b (if x then 2 else 0))=word b (Z.keys+(if x then 2 else 0)) := by
    rw [a,wAdd]
  have ptr : t.reg 211=word b (Z.data x).headerAddr := by
    change v.mem (Bin.eval .add (Bin.eval .add (v.reg 90) (word b (if x then 2 else 0))) (word b 1))=_
    rw [init,wAdd,mem]
    exact (I x).2
  have run : Exec (keysCode d x) s (d+12) t := by
    rw [show d+12=(d+6)+6 by omega,← Bank.position_length d]
    exact .seq (block_exec _ _) (block_exec _ _)
  refine ⟨t,run,mem,ptr,?_⟩
  intro z hz
  have carry : Rows.saves z (block (keysBoot x))=true := by
    simp only [Bank.Control,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with h|h|h|h|h|h|h|h|h|h|h <;> subst z <;> cases x <;> decide
  exact (Rows.saved (block_exec (keysBoot x) v) z carry).trans (Bank.controls_resume (fun a _ h₀ h₁ h₂ h₃ => regs a h₀ h₁ h₂ h₃) _ hz)

def half (q g h d : ℕ) (x : Bool) :=
  Cmd.seq (keysCode d x) (.seq (block ReverseEager.loadMeta) (ReverseRefresh.code (side g h x) q))

def code (q g h d : ℕ) := Cmd.seq (half q g h d false) (half q g h d true)

def Frame (Z : Layout r n) (q H : ℕ) (x : Bool) (s t : State b) :=
  Planes.Frame s t (Z.data x).base (Z.data x).tile q H r (cols r n)

theorem base_le (R : Room P Z H b) : (Z.data x).scan≤(Z.data x).base := by
  have a := R.pack x;have b := R.ut x;omega

theorem Frame.band (R : Room P Z H b) (I : Frame Z q H x s t)
    (z : Word b) (off : Off (Z.data x).scan (endReverse (Z.data x) q H) z.val) :
    t.mem z=s.mem z := by
  have highA : Planes.endDst (Z.data x).base q H r (cols r n)≤endReverse (Z.data x) q H :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have highB : (Z.data x).tile+2^H≤endReverse (Z.data x) q H :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  exact I z (off.imp (fun lo => lo.trans_le (base_le R)) (fun hi => highA.trans hi))
    (off.imp (fun lo => lo.trans_le (R.temp x)) (fun hi => highB.trans hi))

theorem Frame.protected (R : Room P Z H b) (I : Frame Z q H x s t) :
    Protected P Z H x s t :=
  fun a _ _ off => I.band R a off

theorem Frame.low (R : Room P Z H b) (I : Frame Z q H x s t) (a : Word b)
    (ha : a.val<(Z.data false).scan) : t.mem a=s.mem a := by
  apply I.band R a (Or.inl (ha.trans_le ?_))
  cases x
  · exact le_rfl
  · exact (R.scanOrder false).trans R.split

theorem Frame.high (R : Room P Z H b) (I : Frame Z q H x s t) (a : Word b)
    (ha : stop Z q H≤a.val) : t.mem a=s.mem a :=
  I.band R a (Or.inr ((R.revStop x).trans ha))

theorem half_exec (A : Primal P Z B s H hb) (empty : B.Empty)
    (addr : Z.keys=Bank.ptr d n) (text : (half q g h d x).span<2^b) :
    ∃ t k, Exec (half q g h d x) s (d+side g h x+64+k) t ∧
      k≤CrossBlock.refreshCharge q r (cols r n) H ∧ One e B t Z g h H hb x ∧
      Frame Z q H x s t ∧ Bank.Controls s t := by
  obtain ⟨v,go,vm,ptr,vc⟩ := keys_exec_raw (x:=x) A.cols A.keys addr
  let w := execute ReverseEager.loadMeta v
  let R := A.room
  have wm : w.mem=s.mem := vm
  have s' := A.one x
  have hf : (Z.data x).headerAddr+25≤(Z.data false).scan :=
    (R.metaHi x).trans (R.prior false)
  have fit := (R.scanOrder false).trans ((R.revStop false).trans R.fit)
  have Mh := s'.refresh.keep (t:=v) (hf.trans fit) (fun a _ _ => congrFun vm a)
  have port := ReverseEager.meta_loaded Mh ptr
  have bk := s'.packed.frame (t:=w) (fun a _ _ => congrFun wm a)
  have head : Bank.Header w n := (congrFun wm _).trans A.cols
  have pc := text
  simp only [half,Cmd.span] at pc
  obtain ⟨t,k,E,_,bill,U,V,terms,_,_,cts,_⟩ := ReverseRefresh.exec port (R.planes x) bk head
    ((R.ts x).trans (base_le R)) (R.tm x) (by omega)
  have fr : Frame Z q H x s t := fun a lo hi => (terms a lo hi).trans (congrFun wm a)
  have I := A.keep (fun a ha => fr.low R a ha)
  refine ⟨t,k,?_,bill,⟨U,?_,V,(I.one x).labels,(I.one x).pos,(I.one x).append,
    (I.one x).refresh,s'.eval⟩,fr,?_⟩
  · rw [show d+side g h x+64+k=(d+12)+(8+(side g h x+44+k)) by omega]
    exact .seq go (.seq (block_exec _ _) E)
  · intro i
    have z := i.isLt
    have h := empty x
    simp only [CrossBlock.permute_length] at z
    change (B.cache x).history.length=0 at h
    omega
  · exact fun a ha => (cts a ha).trans ((ReverseEager.loadMeta_controls v a ha).trans (vc a ha))

def fee (q r n H g h d : ℕ) :=
  2*d+g+h+129+2*CrossBlock.refreshCharge q r (cols r n) H

/-- Reconstruct both resident views in one fixed machine execution.
The frame includes all memory outside the four actual write ranges. -/
theorem exec (A : Primal P Z B s H hb) (empty : B.Empty)
    (addr : Z.keys=Bank.ptr d n) (text : (code q g h d).span<2^b) :
    ∃ t k, Exec (code q g h d) s k t ∧
      RAM.run (compile (code q g h d)) (k+1) (word b 0) s=some t ∧
      k+1≤fee q r n H g h d ∧ Present P Z B t H hb ∧ Bank.Controls s t ∧
      (∀ a : Word b, a.val<(Z.data false).scan ∨ stop Z q H≤a.val → t.mem a=s.mem a) ∧
      (∀ a : Word b, (∀ x, Off (Z.data x).base (Planes.endDst (Z.data x).base q H r (cols r n)) a.val ∧
        Off (Z.data x).tile ((Z.data x).tile+2^H) a.val) → t.mem a=s.mem a) := by
  have pc := text
  simp only [code,Cmd.span] at pc
  let R := A.room
  obtain ⟨v,k₀,lv,b₀,v₀,f₀,c₀⟩ := half_exec (x:=false) A empty addr (by omega)
  have A' := A.keep (fun a ha => f₀.low R a ha)
  obtain ⟨t,k₁,rt,b₁,t₁,f₁,c₁⟩ := half_exec (x:=true) A' empty addr (by omega)
  have A'' := A'.keep (fun a ha => f₁.low R a ha)
  have t₀ := R.one_mem v₀ (R.other_mem (by decide : false≠true) (f₁.protected R))
  let k := (d+side g h false+64+k₀)+(d+side g h true+64+k₁)
  have go : Exec (code q g h d) s k t := .seq lv rt
  refine ⟨t,k,go,go.run_compile text,?_,⟨R,A''.rows,A''.cols,A''.keys,?_⟩,
    (fun a ha => (c₁ a ha).trans (c₀ a ha)),?_,?_⟩
  · simp [k,fee,side]
    omega
  · intro x
    cases x
    · exact t₀
    · exact t₁
  · intro a ha
    exact ((ha.elim (f₁.low R a) (f₁.high R a))).trans (ha.elim (f₀.low R a) (f₀.high R a))
  · intro a ha
    exact (f₁ a (ha true).1 (ha true).2).trans (f₀ a (ha false).1 (ha false).2)

theorem fee_bound {c : ℕ} (wide : 2^H≤cols r n) (rank : 2^H≤c*r) :
    fee q r n H g h d * 2^H ≤
      (2*d+g+h+129)*2^H+210*q*(2+2*c)*(cols r n)*r*(H+1) := by
  unfold fee
  have a := CrossBlock.refresh_charge_le (q:=q) wide rank
  rw [Nat.add_mul,Nat.mul_assoc]
  have eq : 210*q*(2+2*c)*(cols r n)*r*(H+1)=2*(105*q*(2+2*c)*(cols r n)*r*(H+1)) := by ring
  rw [eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 a) _

end WMI.PivotCache.TwinDual.Cold
