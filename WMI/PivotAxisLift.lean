import WMI.PivotAxisBoot
import WMI.GXCompactHigh

/-! Width-derived output queue for the uncompressed branch. Multiplication
by n+2 is started directly from the first power. The four cycles saved
here cover the same four-instruction lift as on compressed inputs. -/
namespace WMI.PivotCache.Rebase.Register
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

open WMI.PivotCache.Twin.OuterPins WMI.Search.Cut Finset
variable {orig : State b} {C : Calls} {K R : ℝ}
  {perm : Shift r n} {xs : List (Solver.Phase m × ℕ × List Event)} {τ : List Cost.Entry}


namespace Axis
variable {θ : Equiv.Perm (Fin r)}
set_option maxHeartbeats 1600000

open WMI.StepTranspose WMI.Packed
variable {ρ σ κ : ℝ} {c : ℕ}

variable [DecidableEq F] {setup left right : Cmd} {ha : A.admissible d} {M : ℕ}

def low : List Op :=
  [.lit 89 1, .load 90 89,.lit 185 2,.alu .add 90 90 185,
   .alu .mul 203 90 90,.alu .mul 203 203 90,.alu .mul 203 203 90,
   .alu .mul 203 203 90,.alu .mul 203 203 90,.alu .mul 203 203 90,
   .alu .mul 203 203 90,.alu .add 203 203 185,.load 179 203]

omit [DecidableEq F] in
theorem low_start (W : Ready P Z H hb y j u B s) (addr : Z.keys=Bank.ptr 8 n) :
    ArchiveStart P Z s (execute low s) := by
  let v := execute low s
  have keep (i : Reg) (hi : 92 ≤ i.val) (x : i≠179) (a : i≠185) (c : i≠203) :
      v.reg i=s.reg i := by
    have n₀ : i≠89 := by intro h;subst i;exact (by decide : ¬92≤(89 : Reg).val) hi
    have n₁ : i≠90 := by intro h;subst i;exact (by decide : ¬92≤(90 : Reg).val) hi
    simp [v,low,execute,Op.exec,State.put,n₀,n₁,x,a,c]
  refine ⟨rfl,keep,
    (keep 178 (by decide) (by decide) (by decide) (by decide)).trans W.live.pins.lhs,?_,
    (keep 167 (by decide) (by decide) (by decide) (by decide)).trans W.live.pins.mask⟩
  let N := Bin.eval .add (s.mem (word b 1)) (word b 2)
  let E := (Bin.eval .mul · N)
  have c : s.mem (word b 1)=word b n := W.packed.cols
  change s.mem (Bin.eval .add (E (E (E (E (E (E (E N))))))) (word b 2))=_
  unfold E N
  rw [c,wAdd,wMul,wMul,wMul,wMul,wMul,wMul,wMul,wAdd]
  have m := (W.packed.keys true).1
  rw [addr,ptr] at m
  simp only [pow_succ,pow_zero,one_mul] at m
  exact m

def query (C : Calls) :=
  Cmd.seq (block low) (.seq (block Generic.queueLift) (Stage.probe C.setup C.left C.right))

structure Lifted (P : Engines e η g h) (u : Solver.Phase m) (s : State b)
    (C : Calls) (y : ℕ) (K : ℝ) : Prop where
  trial : ∀ t, Generic.QueueStart P Z s t →
    ∃ J : Trials.Job, Stage.Launch u (s.reg 141).val t (SlotsInit.index false r n)
      (keybase r n) (ptr y n) J C.setup C.left C.right ∧
    ∀ a, a≤r.log2+1 → (u.liveEntry (s.reg 141).val).accepted r u.q.labels.length=capAt r a →
      (∀ j<a,2^j<r) → (Trials.spent J (a+1) : ℝ) ≤ power K u (s.reg 141).val

def liftCap (P : Engines e η g h) (Z : TwinDual.Layout r n)
    (u : Solver.Phase m) (s : State b) (setup left right : Cmd) (y : ℕ) (K : ℝ) :=
  ∀ t, Generic.QueueStart P Z s t →
    ∃ J : Trials.Job, Stage.Launch u (s.reg 141).val t (SlotsInit.index false r n)
      (keybase r n) (ptr y n) J setup left right ∧
    ∀ h, 0<h → h≤r → (Trials.per J h:ℝ)≤K*Real.sqrt h

theorem lifted_caps (hr : 0<r) (K₀ : 0≤K)
    (supply : liftCap P Z u s C.setup C.left C.right y K) :
    Lifted (Z:=Z) P u s C y (5*K) := by
  constructor
  intro t arch
  obtain ⟨J,L,all⟩ := supply t arch
  refine ⟨J,L,?_⟩
  intro a _ cap prev
  rw [power,cap,←L.rank]
  exact Trials.spend_geometric K₀
    (fun h pos le=>all h pos (le.trans_eq L.rank)) (L.rank.symm ▸ hr)
    (fun j hj=>(prev j hj).trans_eq L.rank.symm)


theorem lifted_offer (W : Ready P Z H hb y j u B s) (addr : Z.keys=Bank.ptr 8 n)
    (load : Lifted (Z:=Z) P u s C y K) (entry : u.dispatch=some (cap,es)) :
    ∃ D : Delivery (n:=n) P (query C) s u, Reserved D Z H ∧ D.lo=(s.reg 141).val ∧
      ((hitFee D y j + 2 : ℕ) : ℝ) ≤ (overhead P.reserve 8 y j r n:ℝ) +
        power K u (s.reg 141).val ∧
      missFee D H 8 ≤ (overhead P.reserve 8 y j r n:ℝ) +
        power K u (s.reg 141).val + boundaryFee P r n H 8 := by

  let t := execute low s
  have tag : ArchiveStart P Z s t := low_start W addr
  obtain ⟨J,L,price⟩ := load.trial (execute Generic.queueLift t) ⟨t,tag,rfl⟩
  obtain ⟨w,cpu,a,run,tax,bound,accept,failed,inp,out,stamp,fr⟩ :=
    L.produce W.packed.room.old.pos W.live.cursor
  have gap := W.position.array
  let D : Delivery (n:=n) P (query C) s u :=
    ⟨(s.reg 141).val,ptr y n,J.output ((u.liveEntry (s.reg 141).val).accepted r u.q.labels.length),J.queue,
      13+(4+(22*(r-(s.reg 141).val)+29+Trials.spent J (a+1))),W.live.cursor,by omega,out,
      w,_,.seq (block_exec low s) (.seq (block_exec Generic.queueLift t) run),
      Nat.add_le_add_left (Nat.add_le_add_left tax _) _,inp,stamp,
      fun x h => (fr _ h).trans (congrFun tag.mem _)⟩
  have S : Reserved D Z H := ⟨W.position.order,gap⟩
  have bill : D.budget=13+(4+(22*(r-D.lo)+29+Trials.spent J (a+1))) := rfl
  have paid := price a bound accept failed
  have high := u.receipt_size entry W.packed.room.old.pos
  rw [W.phase.labels,Solver.length] at high
  have len := (u.live_total W.packed.room.old.pos D.cur entry).2.2
  have size : (answer (u.liveEntry D.lo).tape).length ≤ Stage.eventMax r (n+r) := by
    rw [len,List.length_append] at high
    omega
  have ok : hitFee D y j+2 ≤ overhead P.reserve 8 y j r n+Trials.spent J (a+1) := by
    unfold hitFee parserFee preparationFee overhead;omega
  have dark : parserFee D + 2 + (P.reserve+49+28*(answer (u.liveEntry D.lo).tape).length)
      ≤ overhead P.reserve 8 y j r n+Trials.spent J (a+1) := by
    unfold parserFee preparationFee overhead;omega
  refine ⟨D,S,rfl,?_,?_⟩
  · exact (Nat.cast_le (α:=ℝ) |>.mpr ok).trans (by rw [Nat.cast_add];gcongr)
  · have k := Nat.cast_le (α:=ℝ) |>.mpr dark
    unfold missFee
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_add (overhead _ _ _ _ _ _),Nat.cast_ofNat] at k
    rw [add_right_comm (parserFee D:ℝ) (boundaryFee P r n H 8) 2,
      add_right_comm ((parserFee D:ℝ)+2) (boundaryFee P r n H 8)]
    exact add_le_add (k.trans (add_le_add le_rfl paid)) le_rfl



end Axis
end WMI.PivotCache.Rebase.Register
