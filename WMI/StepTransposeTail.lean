import WMI.StepTransposePlanes
import WMI.PackedTail

/-! Canonical zero padding for the last word packet of every live row.
This actual packed pass costs O(q·rows) and never visits a scalar lane.
It accepts the common final-packet address/stride so it also applies
when the whole rectangle has just been transposed into another bank. -/
namespace WMI.StepTranspose.TailRows
open WMI.RAM WMI.Packed WMI.Packed.Walk
open WMI.PivotCache

variable {F : Type} [Zero F] {b q p ds n valid L : ℕ} {e : F ≃ Fin q} {s t : State b}

def advance : List Op := [.alu .add 239 239 233,.alu .sub 232 232 234]
def code (e : F ≃ Fin q) : Cmd := .loop 232 (.seq (Tail.code e) (block advance))

structure Args (s : State b) (p ds n valid L : ℕ) : Prop where
  tail : Tail.Input s p valid L
  stride : s.reg 233=word b ds
  count : s.reg 232=word b n
  one : s.reg 234=word b 1

structure Room (b q p ds n valid L : ℕ) : Prop where
  fit : p+n*ds≤2^b
  stride : q≤ds
  count : n<2^b
  live : valid≤L
  lanes : L≤b
  positive : 0<L

omit [Zero F] in
private theorem frame_enc {lo : ℕ} {lane : Fin b} {x : F}
    (E : Enc (Image.codec e) s (word b lo) lane x) (bound : lo+q≤2^b)
    (fr : ∀ z : Word b, lo≤z.val → z.val<lo+q → t.mem z=s.mem z) :
    Enc (Image.codec e) t (word b lo) lane x := by
  intro a
  have h := E a
  have h' := (e a).isLt
  unfold hit slot Image.codec at h ⊢
  dsimp only at h ⊢
  rw [wAdd] at h ⊢
  rw [fr _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega)]
  exact h

def TailView (e : F ≃ Fin q) (s t : State b) (p ds n valid L : ℕ) : Prop :=
  ∀ r<n,
    (∀ lane : Fin b, lane.val<valid → ∀ x,
      Enc (Image.codec e) s (word b (p+r*ds)) lane x →
        Enc (Image.codec e) t (word b (p+r*ds)) lane x) ∧
    (∀ lane : Fin b, valid≤lane.val → lane.val<L →
      Enc (Image.codec e) t (word b (p+r*ds)) lane 0)

def ticks (q n : ℕ) := 1+(13+6*q)*n

private theorem bump (p ds r : ℕ) : p+ds+r*ds=p+(r+1)*ds := by rw [Nat.succ_mul];omega

theorem exec (A : Args s p ds n valid L) (R : Room b q p ds n valid L) :
    ∃ t, Exec (code e) s (ticks q n) t ∧ Gather.RectFrame s t p ds n q ∧
      TailView e s t p ds n valid L := by
  induction n generalizing p s with
  | zero => exact ⟨s,.stop A.count,fun _ _=>rfl,fun _ h=>False.elim (by omega)⟩
  | succ n ih =>
    have rp := R.fit
    rw [Nat.succ_mul] at rp
    have sp := R.stride
    have hp : p+q≤2^b := by omega
    obtain ⟨u,ex,fr,va,vz⟩ := Tail.exec e A.tail R.live R.lanes R.positive hp
    let v := execute advance u
    have keep (z : Reg) (h : z.val<242) := Rows.saved ex z (Tail.saves e z (Or.inl h))
    have B : Args v (p+ds) ds n valid L := by
      refine ⟨⟨?_,(keep 240 (by decide)).trans A.tail.valid,
        (keep 241 (by decide)).trans A.tail.lanes⟩,
        (keep 233 (by decide)).trans A.stride,?_,(keep 234 (by decide)).trans A.one⟩
      · change Bin.eval .add (u.reg 239) (u.reg 233) = _
        rw [keep 239 (by decide),keep 233 (by decide),A.tail.ptr,A.stride,wAdd]
      · change Bin.eval .sub (u.reg 232) (u.reg 234) = _
        rw [keep 232 (by decide),keep 234 (by decide),A.count,A.one,wSub R.count (by omega)]
        rfl
    have R' : Room b q (p+ds) ds n valid L :=
      ⟨by omega,R.stride,by have := R.count;omega,R.live,R.lanes,R.positive⟩
    obtain ⟨t,run,rest,view⟩ := ih B R'
    refine ⟨t,?_,?_,?_⟩
    · rw [show ticks q (n+1) = 1+((9+6*q)+advance.length)+1+ticks q n by
        simp only [ticks,advance,List.length_cons,List.length_nil,Nat.mul_succ];omega]
      exact .more (A.count ▸ wNonzero R.count (by omega)) (.seq ex (block_exec _ _)) run
    · intro z hz
      exact (rest z (fun j hj => by rw [bump];exact hz (j+1) (by omega))).trans
        (fr z (by simpa using hz 0 (by omega)))
    · intro r hr
      cases r with
      | zero =>
        simp only [Nat.zero_mul,Nat.add_zero]
        have hFrame : ∀ z : Word b, p≤z.val → z.val<p+q → t.mem z=u.mem z := by
          intro z _ hz
          apply rest
          intro i hi
          left;omega
        exact ⟨fun i vi x h => frame_enc (va i vi x h) hp hFrame,
          fun i lo hi => frame_enc (vz i lo hi) hp hFrame⟩
      | succ r =>
        have r' := view r (by omega)
        rw [bump] at r'
        refine ⟨fun i hi x E => r'.1 i hi x ?_,r'.2⟩
        have hpos : p+q≤p+(r+1)*ds := by rw [Nat.succ_mul];omega
        have hfit := Nat.mul_le_mul_right ds (show r+1≤n by omega)
        have all := R.fit
        apply frame_enc E (by omega)
        intro z lo _
        exact fr z (.inr (hpos.trans lo))

end WMI.StepTranspose.TailRows
