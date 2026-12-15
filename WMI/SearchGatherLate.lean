import WMI.SearchGatherEarly
import WMI.SearchGatherCell

/-! # The numerical stripe and price generator share one physical ID line -/
namespace WMI.Search.Gather
open WMI.RAM WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
variable {b h e q a p k w d z n m : ℕ} {s t u : State b}
variable {side permute : Bool} {ids : ℕ → ℕ} {ys : List Packet} {f : Frozen} {C : Slots b}
variable {B : Panel b} {rows : Node → ℕ}
open WMI.PivotCache
variable {M : Meta} {vs : Seen}

def late (side : Bool) := Cmd.seq (block (boot side)) (code side)

def lateCost (B : Panel b) (n : ℕ) := 45+(B.slots.k*(n*(11*B.planes+12)+9)+1)

theorem late_exec (h : Typed s q side M B) (count : s.reg 35=word b n)
    (input : IndexCopy.Index s M.line n ids) (L : Limits B n d)
    (line : M.line+n ≤ B.flags)
    (sources : ∀ i<n, M.sources+ids i*B.planes+B.planes≤B.flags)
    (targets : M.targets+B.slots.k*(1+B.planes)≤B.flags) :
    ∃ t, Exec (late side) s (lateCost B n) t ∧ Stable s t ∧
      Parser.Frame s t B.flags (B.slots.k*(n*(1+2*B.planes))) ∧
      Cross.Filter.Inputs t B.mask n B.slots.k B.lanes B.shift B.fields B.flags
        B.stride B.planes ∧ Image side s t M.sources n M.targets B.slots.k B.planes B.flags ids := by
  obtain ⟨args,ctrl,mem⟩ := boot_ports h count L
  let v := execute (boot side) s
  have fit : B.flags+B.slots.k*(n*(1+2*B.planes))<2^b := by
    rw [←Nat.mul_assoc]
    have := L.enough
    have := L.separate
    have := L.capacity
    have := L.fit
    omega
  have idx : IndexCopy.Index v M.line n ids :=
    fun i hi => (congrFun mem _).trans (input i hi)
  obtain ⟨t,go,fr,image⟩ := run side args idx
    ⟨fit,L.planes,L.rows,L.stripes,line,sources,targets⟩
  refine ⟨t,.seq (block_exec _ _) go,?_,fun z hz => (fr z hz).trans (congrFun mem _),?_,?_⟩
  · intro r hr _
    have ok : 20≤r.val ∧ r.val≤39 ∨ 87≤r.val := by
      simp only [CrossSpill.visible,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (saved go _ (by omega)).trans (boot_saved h _ ok)
  · exact ⟨⟨by rw [saved go _ (by decide),ctrl.base],by rw [saved go _ (by decide),ctrl.stripes],
       by rw [saved go _ (by decide),ctrl.callers],by rw [saved go _ (by decide),ctrl.stride],
       (saved go _ (by decide)).trans ctrl.dest,ctrl.separate,ctrl.capacity,ctrl.scale⟩,
       (saved go _ (by decide)).trans ctrl.zero,(saved go _ (by decide)).trans ctrl.strideA,
       (saved go _ (by decide)).trans ctrl.data,by rw [saved go _ (by decide),ctrl.width],
       ctrl.spare,ctrl.enough⟩
  intro j hj i hi
  have e := image j hj i hi
  rw [mem] at e
  exact e.move (fun _ _ => (congrFun mem _).symm) (fun _ _ => (congrFun mem _).symm)
    (fun _ _ _ => rfl)

theorem stripe_frame {K : Type} [Field K] {q L out : ℕ} {enc : K ≃ Fin q}
    {D : Cache K n (k*L)} (num : CrossBlock.StripeResult enc D s out)
    (low : out+k*(n*q)≤p) (fit : p<2^b)
    (keep : ∀ x : Word b, x.val<p → t.mem x=s.mem x) :
    CrossBlock.StripeResult enc D t out := by
  intro i j l hl x
  have cell := num i j l hl x
  unfold Packed.hit Packed.slot at cell ⊢
  change (t.mem (Bin.eval .add (word b (out+(j.val*n+i.val)*q)) (word b (enc x).val))).val.testBit _ = true ↔ _
  rw [keep]
  · exact cell
  · rw [Parser.add,word_exact]
    · have len := Nat.mul_le_mul_right q (show j.val*n+i.val+1≤k*n by
        have := Nat.mul_le_mul_right n j.isLt
        rw [Nat.succ_mul] at this;omega)
      rw [Nat.succ_mul,Nat.mul_assoc] at len;omega
    · have len := Nat.mul_le_mul_right q (show j.val*n+i.val+1≤k*n by
        have := Nat.mul_le_mul_right n j.isLt
        rw [Nat.succ_mul] at this;omega)
      rw [Nat.succ_mul,Nat.mul_assoc] at len;omega

end WMI.Search.Gather
