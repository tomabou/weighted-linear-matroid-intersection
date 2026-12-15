import WMI.SearchClinicStamp

/-! # Emitting the exact nineteen-word stripe seed -/
namespace WMI.Search.Build.Band.Clinic
open WMI.RAM WMI.Packed.Walk WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.PivotCache WMI.GX.Net.Lane
open WMI.Search.Gather
variable {b a p n l k q i j r d w g h o N H out start line target addr amount : ℕ}
variable {s t u v : State b} {side : Bool} {M : Meta} {B : Panel b}
variable {K : Type} [Field K] {enc : K ≃ Fin q} {C : Slots b} {T : Numeric.Warp}
variable {xs : ℕ → Stripe.Item} {charge : ℕ → ℕ → ℕ}

open WMI.PivotCache.Seed
variable {tags selectors prices active bankSrc width : ℕ}


set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
theorem formed (enc : K ≃ Fin q)
    (read : Ports s side tags selectors prices active bankSrc)
    (mark : Mark s addr r width H N g line start amount) (lane : C.L=2^H) :
    let t := execute (form q (enc 0).val side) s
    let M := hmeta addr width b r N g line bankSrc side
    let B := panel enc C addr width r N g line side charge
    Trials.Values t headFields
      (Stripe.seed M B (tags+start) (selectors+start) prices active amount) ∧
    t.reg 58=word b (addr+beginAt side+13) ∧ t.reg 59=word b 1 ∧ t.mem=s.mem := by
  intro t M B
  have seam : t.reg 53=word b (Suffix.pointer line N g side) := by
    change Bin.eval .add (s.reg 43) (Bin.eval .mul (word b side.toNat) (s.reg 140))=_
    rw [mark.seam,mark.limit,wMul,wAdd];rfl
  have twice : t.reg 55=word b (2*(width+b)) := by
    change Bin.eval .mul (word b 2) (Bin.eval .add (s.reg 213) (s.reg 136))=_
    rw [mark.len,mark.bits,wAdd,wMul]
  have high : t.reg 56=word b (side.toNat*half width b r) := by
    change Bin.eval .mul (word b side.toNat) (Bin.eval .add (t.reg 55)
      (Bin.eval .mul (s.reg 213) (Bin.eval .add (s.reg 135) (word b 1))))=_
    rw [twice,mark.len,mark.plane,wAdd,wMul,wAdd,wMul];rfl
  have label : t.reg 54=word b (labels addr width b r side) := by
    change Bin.eval .add (Bin.eval .add (s.reg 92) (word b 105)) (t.reg 56)=_
    rw [high,mark.mark,wAdd,wAdd];rfl
  have next : t.reg 57=word b M.targets := by
    change Bin.eval .add (t.reg 54) (t.reg 55)=_
    rw [label,twice,wAdd];rfl
  have items : t.reg 60=word b (tags+start) := by
    have val : t.reg 60=Bin.eval .add (s.reg (if side then 218 else 217)) (s.reg 50) := by cases side <;> rfl
    rw [val,read.tag,mark.first,wAdd]
  have ids : t.reg 61=word b (selectors+start) := by
    have val : t.reg 61=Bin.eval .add (s.reg (if side then 228 else 215)) (s.reg 50) := by cases side <;> rfl
    rw [val,read.sel,mark.first,wAdd]
  have live : t.reg 63=word b active := by
    cases side
    · change Bin.eval .add (s.reg 216) (word b 0)=_
      have x : s.reg 216=word b active := read.live
      rw [x,wAdd,Nat.add_zero]
    · exact read.live
  have spill : t.reg 64=word b M.spill := by
    change Bin.eval .add (t.reg 53) (s.reg 139)=_
    rw [seam,mark.slab,wAdd]
    simp only [M,hmeta,PanelLease.metadata,PanelLease.pos,one_mul]
  have flags : t.reg 66=word b B.flags := by
    change Bin.eval .add (t.reg 53) (Bin.eval .mul (word b 8) (s.reg 139))=_
    rw [seam,mark.slab,wMul,wAdd];rfl
  have mask : t.reg 67=word b B.mask := by
    change Bin.eval .add (t.reg 53) (Bin.eval .mul (word b 9) (s.reg 139))=_
    rw [seam,mark.slab,wMul,wAdd];rfl
  have lanes : t.reg 68=word b B.lanes := by
    change Bin.eval .add (t.reg 53) (Bin.eval .mul (word b 10) (s.reg 139))=_
    rw [seam,mark.slab,wMul,wAdd];rfl
  have fields : t.reg 69=word b B.fields := by
    change Bin.eval .add (Bin.eval .add (t.reg 53)
      (Bin.eval .mul (word b 7) (s.reg 139))) (word b (enc 0).val)=_
    rw [seam,mark.slab,wMul,wAdd,wAdd];rfl
  have ptr : t.reg 58=word b (addr+beginAt side+13) := by
    change Bin.eval .add (s.reg 92) (word b (beginAt side+13))=_
    rw [mark.mark,wAdd,Nat.add_assoc]
  have size : s.reg 137=word b B.slots.L := by change _=word b C.L;rw [lane,mark.dyadic]
  refine ⟨⟨items,ids,?_,live,label,?_,?_,seam,?_,spill,?_,next,?_,flags,mask,?_,lanes,fields,
    ?_,trivial⟩,ptr,?_,?_⟩
  all_goals first | exact size | exact mark.size | exact mark.plane | exact mark.cmp | rfl | (cases side <;> first | exact read.key | exact read.src)

end WMI.Search.Build.Band.Clinic
