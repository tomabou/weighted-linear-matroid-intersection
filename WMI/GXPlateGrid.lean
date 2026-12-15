import WMI.GXPlateMark

/-!
# From generated table words to the precise activation predicate

The matrix data are still required as a separate physical image.
Here the encoded support, price scatter, eligibility bits, descriptor
headers and permanent labels meet at a single state.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Plate
open WMI.RAM Lane Lane.Stream Ink WMI.Cost.Trace
open WMI.Contract WMI.GX.Net.Priority WMI.Search

variable {E K : Type} [Field K] [DecidableEq E] {r b q D a p msk z w j x t : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {u : Stage c E E} {s : State b} {F : Bool → ℕ} {side : Bool}
variable {es : List Event} {f : V E r → Bool} {v : V E r}
variable {codec : WMI.Packed.Codec K}
variable {nd : u.q.labels.Nodup} {space : Space u.q.labels.length r b}

def Encoded (s : State b) (bound : ℕ) (codec : WMI.Packed.Codec K)
    (start jump : ℕ) (hb : 0 < b) (j : ℕ) (x : K) :=
  ∃ block, WMI.Packed.slot codec block 0 = word b (start+j/b*jump) ∧
    (∀ v, (WMI.Packed.slot codec block v).val < bound) ∧
    WMI.Packed.Enc codec s block (lane hb j) x

structure Cap (u : Stage c E E) (space : Space u.q.labels.length r b)
    (side : Bool) (msk z w q : ℕ) : Prop where
  wide : planes r ≤ b
  avail : msk + packets (extent u.q.labels.length r (target side)) b*planes r < space.base
  zero : ∀ j < extent u.q.labels.length r (roles side),
    z+w*j+packets (extent u.q.labels.length r (target side)) b*q < space.base

theorem entry (cap : Cap u space side msk z w q)
    (marks : Marked u nd space es side s p msk z w q)
    (get : ((u.book nd space).group (roles side))[j]? = some v) :
    let G := u.book nd space
    let Z := costAt u es side
    let onFlag := active side u.q.labels.length (u.p.tag v.2)
    let value := Ink.price side u.q.labels.length (u.p.tag v.2) (Z v.2)
    Desc.field s (p+10*j) 0 = word b onFlag.toNat ∧
      Desc.PackedFields G (target side) s (p+10*j) ⟨z+w*j,msk,q,planes r⟩
        (serial (Z ∘ rowTag u side) value) := by
  intro G Z onFlag value
  have hj : j < extent u.q.labels.length r (roles side) := by
    have := (List.getElem?_eq_some_iff.mp get).choose
    rw [group_size] at this
    exact this
  have tag : tagAt G u.p (roles side) j = u.p.tag v.2 := by
    rw [tagAt,Atlas.tags,List.getElem?_map,get];rfl
  have val : valueAt G Z (roles side) j = Z v.2 := by rw [valueAt,get];rfl
  have low : space.base ≤ space.lo (target side) := Nat.le_add_right _ _
  have raw := marks j hj
  dsimp only [G,Z] at tag val
  dsimp only at raw
  rw [tag,val] at raw
  exact unpack raw cap.wide (serial_small _ _) ((cap.zero _ hj).trans_le low)
    (cap.avail.trans_le low)

omit [DecidableEq E] in
theorem activate {zz : ℕ} {l : K} {enabled : Bool} (cap : Cap u space side msk z w q)
    (hj : j < extent u.q.labels.length r (target side))
    (hit : Charged (u.book nd space) (target side) s msk j x enabled)
    (enc : Encoded s space.base codec zz q space.positive j l) :
    Exchange.Static (u.book nd space) (target side) s ⟨zz,msk,q,planes r⟩
      j codec l (enabled = true) x := by
  have hv := packet space.positive hj
  have low := Nat.mul_le_mul_right (planes r) hv.le
  refine ⟨?_,hit.price,enc,?_,?_⟩
  · rw [count,group_size]
    exact hv
  · exact (Nat.add_le_add_left low _).trans_lt cap.avail
  · exact (congrArg (fun f => f = true) hit.bit).to_iff


theorem left_card (cap : Cap u space false msk z w q)
    (keys : u.NormalTags)
    (marks : Marked u nd space es false s p msk z w q)
    (img : Painted u nd space es false s msk) (i : Fin r)
    (grid : ∀ j, ∀ hj : j < u.q.labels.length,
      Encoded s space.base codec (z+w*i.val) q space.positive j
        (u.q.v₀.grid i u.q.labels[j])) :
    Desc.Card (u.book nd space) u.state (costAt u es false) (costAt u es true)
      s (p+10*i.val) (roles false) (false,u.state.b₀ i) := by
  have get : ((u.book nd space).group (roles false))[i.val]? = some (false,u.state.b₀ i) := by
    change ((List.finRange r).map (fun j => (false,u.q.v₀.basic j)))[i.val]? = _
    rw [List.getElem?_map,List.getElem?_eq_getElem (by simp),List.getElem_finRange,
      u.q.grid.left];rfl
  obtain ⟨flag,read⟩ := entry cap marks get
  have lim : 1 < 2^b := by have := space.positive;have := Nat.lt_two_pow_self (n:=b);omega
  refine .left (i:=i) (codec:=codec) (by rw [flag];exact Rank.nonzero lim Nat.one_pos) read ?_
  intro j hj
  exact activate cap hj (img.left keys j hj) (grid j hj)

theorem right_card (cap : Cap u space true msk z w q)
    (keys : u.NormalTags)
    (marks : Marked u nd space es true s p msk z w q)
    (img : Painted u nd space es true s msk) (j : ℕ) (hj : j < u.q.labels.length)
    (grid : ∀ i : Fin r,
      Encoded s space.base codec (z+w*j) q space.positive i.val
        (u.q.v₁.grid i u.q.labels[j])) :
    Desc.Card (u.book nd space) u.state (costAt u es false) (costAt u es true)
      s (p+10*j) (roles true) (true,u.q.v₁.free u.q.labels[j]) := by
  have get : ((u.book nd space).group (roles true))[j]? =
      some (true,u.q.v₁.free u.q.labels[j]) := by
    change (u.q.labels.map (fun l => (true,u.q.v₁.free l)))[j]? = _
    rw [List.getElem?_map,List.getElem?_eq_getElem hj];rfl
  obtain ⟨flag,read⟩ := entry cap marks get
  have lim : 1 < 2^b := by have := space.positive;have := Nat.lt_two_pow_self (n:=b);omega
  cases lab : u.q.v₁.free u.q.labels[j] with
  | inr k =>
    refine .dead ?_ ⟨k,.inl rfl⟩
    simpa only [lab,active,keys.2,ite_true,decide_eq_false (Nat.not_lt.mpr
      (Nat.le_add_right _ _)),Bool.toNat_false] using flag
  | inl e =>
    have on : active true u.q.labels.length (u.p.tag (.inl e)) = true := by
      simp [active,keys.1 e]
    simp only [lab,Ink.price,on,ite_true,Bool.toNat_true] at flag read
    refine .right (codec:=codec) (by rw [flag];exact Rank.nonzero lim Nat.one_pos) lab read ?_
    intro i
    have hv := activate cap i.isLt (img.right i) (grid i)
    rw [eq_self] at hv
    exact hv

end WMI.GX.Net.Physical.Book.Link.Build.Plate
