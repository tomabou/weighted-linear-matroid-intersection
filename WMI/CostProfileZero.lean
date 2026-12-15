import WMI.CostProfileTree

/-! Native packed field-zero rows for padding the root tensor to a
power of two. Each packet of each added row writes its zero plane and
clears other planes once, without revisiting original tensor rows. -/
namespace WMI.Cost.ProfileDriver.Zero
open WMI.RAM WMI.Packed WMI.Packed.Walk
open WMI.Cost.Merge (Frame)
variable {F : Type} [Field F] {b q x k L : ℕ} {s : State b}

def plane (e : F ≃ Fin q) (f : Fin q) : List Op :=
  [.lit 163 f.val,.alu .add 163 156 163,.store 163 (if f=e 0 then 160 else 161)]
def packet (e : F ≃ Fin q) : List Op := (List.finRange q).flatMap (plane e)
def bump : List Op := [.alu .add 156 156 158,.alu .sub 157 157 159]
def body (e : F ≃ Fin q) := Cmd.seq (block (packet e)) (block bump)
def fill (e : F ≃ Fin q) := Cmd.loop 157 (body e)
def bill (q k : ℕ) := 1+(3*q+4)*k

structure Ready (s : State b) (x k q L : ℕ) : Prop where
  ptr : s.reg 156=word b x
  count : s.reg 157=word b k
  stride : s.reg 158=word b q
  one : s.reg 159=word b 1
  mask : s.reg 160=WMI.Cost.Leaf.Mask.low b L
  zero : s.reg 161=word b 0

def value (e : F ≃ Fin q) (b L : ℕ) (f : Fin q) :=
  if f=e 0 then WMI.Cost.Leaf.Mask.low b L else word b 0

theorem plane_write (e : F ≃ Fin q) (A : Ready s x k q L) (f : Fin q) :
    (execute (plane e f) s).mem =
      (s.write (word b (x+f.val)) (value e b L f)).mem := by
  by_cases h : f=e 0
  · simp only [plane,value,ite_eq_left h]
    change (s.write (Bin.eval .add (s.reg 156) (word b f.val)) (s.reg 160)).mem = _
    rw [A.ptr,A.mask,wAdd]
  · simp only [plane,value,ite_eq_right h]
    change (s.write (Bin.eval .add (s.reg 156) (word b f.val)) (s.reg 161)).mem = _
    rw [A.ptr,A.zero,wAdd]

theorem plane_ready (e : F ≃ Fin q) (A : Ready s x k q L) (f : Fin q) :
    Ready (execute (plane e f) s) x k q L := by
  unfold plane
  split <;> exact ⟨A.ptr,A.count,A.stride,A.one,A.mask,A.zero⟩

theorem packet_aux (e : F ≃ Fin q) (A : Ready s x k q L) (hfit : x+q≤2^b)
    (fs : List (Fin q)) (hN : fs.Nodup) :
    let t := execute (fs.flatMap (plane e)) s
    Ready t x k q L ∧ Frame s t x q ∧ ∀ f : Fin q,
      t.mem (word b (x+f.val)) = if f∈fs then value e b L f else s.mem (word b (x+f.val)) := by
  induction fs generalizing s with
  | nil => exact ⟨A,fun _ _ => rfl,fun _ => rfl⟩
  | cons f fs ih =>
    obtain ⟨hF,hN'⟩ := List.nodup_cons.mp hN
    let u := execute (plane e f) s
    obtain ⟨R,H,hw⟩ := ih (plane_ready e A f) hN'
    simp only [List.flatMap_cons,execute_append]
    refine ⟨R,?_,?_⟩
    · intro z hz
      rw [H z hz,plane_write e A,State.write_ne]
      intro he
      have hf := f.isLt
      rw [he,word_exact (by omega)] at hz
      omega
    · intro z
      rw [hw,plane_write e A]
      by_cases he : z=f
      · subst z
        simp [hF,State.write_eq]
      · by_cases hz : z∈fs
        · simp [he,hz]
        · have hh : word b (x+z.val) ≠ word b (x+f.val) := by
            intro Eq
            have hx := congrArg Fin.val Eq
            have h₁ := z.isLt
            have h₂ := f.isLt
            rw [word_exact (by omega),word_exact (by omega)] at hx
            exact he (Fin.ext (by omega))
          rw [ite_eq_right hz,ite_eq_right (by simp [he,hz]),State.write_ne _ _ hh]

theorem packet_exact (e : F ≃ Fin q) (A : Ready s x k q L)
    (hfit : x+q≤2^b) (hL : L≤b) :
    let t := execute (packet e) s
    Ready t x k q L ∧ Frame s t x q ∧
    ∀ lane : Fin b, lane.val<L → Enc (Image.codec e) t (word b x) lane 0 := by
  obtain ⟨R,H,hv⟩ := packet_aux e A hfit (List.finRange q) (List.nodup_finRange q)
  refine ⟨R,H,?_⟩
  intro lane hl z
  unfold hit
  have hs : slot (Image.codec e) (word b x) z = word b (x+(e z).val) := wAdd _ _
  rw [packet,hs,hv,ite_eq_left (List.mem_finRange _)]
  by_cases hz : z=0
  · subst z
    simp only [value,ite_true,WMI.Cost.Leaf.Mask.low_bit lane hL,decide_eq_true hl]
  · have he : e z ≠ e 0 := fun H => hz (e.injective H)
    simp [value,he,hz]

theorem step (e : F ≃ Fin q) (A : Ready s x (k+1) q L)
    (hfit : x+(k+1)*q<2^b) (hk : k+1<2^b) (hL : L≤b) :
    let t := execute bump (execute (packet e) s)
    Ready t (x+q) k q L ∧ Frame s t x q ∧
    ∀ lane : Fin b, lane.val<L → Enc (Image.codec e) t (word b x) lane 0 := by
  let u := execute (packet e) s
  have hj := Nat.mul_le_mul_right q (show 1≤k+1 by omega)
  rw [Nat.one_mul] at hj
  obtain ⟨R,H,hv⟩ := packet_exact e A (by omega) hL
  refine ⟨⟨?_,?_,R.stride,R.one,R.mask,R.zero⟩,H,hv⟩
  · change Bin.eval .add (u.reg 156) (u.reg 158)=_
    rw [R.ptr,R.stride,wAdd]
  · change Bin.eval .sub (u.reg 157) (u.reg 159)=_
    rw [R.count,R.one,wSub hk (by omega)]
    rfl

theorem packet_charge (e : F ≃ Fin q) : (packet e).length=3*q := by
  have hl (fs : List (Fin q)) : (fs.flatMap (plane e)).length=3*fs.length := by
    induction fs with
    | nil => rfl
    | cons a fs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,plane,
        List.length_nil,ih];omega
  rw [packet,hl,List.length_finRange]

theorem fill_exec (e : F ≃ Fin q) (A : Ready s x k q L)
    (hfit : x+k*q<2^b) (hk : k<2^b) (hL : L≤b) :
    ∃ t, Exec (fill e) s (bill q k) t ∧ Frame s t x (k*q) ∧
      ∀ j < k, ∀ lane : Fin b, lane.val<L → Enc (Image.codec e) t (word b (x+j*q)) lane 0 := by
  induction k generalizing s x with
  | zero =>
    have he : bill q 0=1 := by simp [bill]
    rw [he]
    exact ⟨s,.stop A.count,fun _ _ => rfl,fun j h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    obtain ⟨B,fr,hor⟩ := step e A hfit hk hL
    simp only [Nat.succ_mul] at hfit
    obtain ⟨t,he,fr',hall⟩ := ih B (by omega) (by omega)
    refine ⟨t,?_,?_,?_⟩
    · rw [show bill q (k+1)=1+((packet e).length+bump.length)+1+bill q k by
        rw [packet_charge];simp [bump,bill,Nat.mul_add];omega]
      exact .more (A.count ▸ wNonzero hk (by omega))
        (.seq (block_exec (packet e) s) (block_exec bump _)) he
    · intro z hz
      simp only [Nat.succ_mul] at hz
      exact (fr' z (by omega)).trans (fr z (by omega))
    · intro j hj lane hl
      cases j with
      | zero =>
        simp only [Nat.zero_mul,Nat.add_zero]
        apply (WMI.TensorPrune.Row.preserve e (by omega)
            (Or.inl (by omega)) fr' lane 0).mpr
        exact hor lane hl
      | succ j =>
        rw [show x+j.succ*q=x+q+j*q by rw [Nat.succ_mul];omega]
        exact hall j (by omega) lane hl

end WMI.Cost.ProfileDriver.Zero

