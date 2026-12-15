import WMI.GXDictGrow

/-!
# Constructing the quotient dictionary from the live basis

Traverse the first r entries of the forward slot map. Each supplies
a permanent tag, which indexes the price tape. No sorted quotient
array is assumed at entry. The only scratch used is a 2r-word area.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build
open WMI.RAM Lane Rank
variable {b p r a f : ℕ} {x : ℤ} {s t : State b} {xs : List ℕ}
variable {side : Bool} {ys : List ℤ} {z : Fin r → ℤ}

def Agenda (s : State b) (p r f a : ℕ) (side : Bool) (ys : List ℤ) : Prop :=
  ∀ i x, ys[i]? = some x →
    f+i < p ∧ Clean b r x ∧ ∃ j, a+8*j+8 ≤ p ∧
      s.mem (word b (f+i)) = word b j ∧ atPrice s a j side x

theorem Agenda.tail (h : Agenda s p r f a side (x::ys))
    (room : p+2*r < 2^b) (fr : Frame s t p (2*r)) :
    Agenda t p r (f+1) a side ys := by
  intro i v hv
  obtain ⟨hf,hc,j,ha,data,tag⟩ := h (i+1) v hv
  have hn : side.toNat ≤ 1 := by cases side <;> decide
  rw [show f+1+i=f+(i+1) by omega]
  refine ⟨hf,hc,j,ha,?_,?_⟩
  · rw [fr _ (by rw [word_exact (by omega : f+(i+1) < 2^b)];omega),data]
  · unfold atPrice
    rw [fr _ (by rw [word_exact (by omega : a+8*j+4*side.toNat < 2^b)];omega)]
    exact tag

def scanFee (r : ℕ) := (visitFee r+2)*r+1
def collect (side : Bool) := Cmd.loop 31 (addBasic side)

theorem scan (h : Visiting s p r xs.length f a ys.length side)
    (ag : Agenda s p r f a side ys) (ws : Words s p xs) (ord : xs.Pairwise (· < ·))
    (room : p+2*r < 2^b) (limit : xs.length+2*ys.length ≤ 2*r) :
    ∃ t k, ∃ zs : List ℕ, Exec (collect side) s k t ∧ k ≤ (visitFee r+2)*ys.length+1 ∧
      Visiting t p r zs.length (f+ys.length) a 0 side ∧
      Words t p zs ∧ zs.Pairwise (· < ·) ∧ Frame s t p (2*r) ∧
      ∀ v, v ∈ zs ↔ v ∈ xs ∨ ∃ x ∈ ys, matchesKey b r x v := by
  induction ys generalizing s f xs with
  | nil =>
    exact ⟨s,1,xs,.stop h.rest,by simp,h,ws,ord,fun _ _ => rfl,by simp⟩
  | cons x ys ih =>
    rw [List.length_cons] at limit h ⊢
    obtain ⟨_,fit,j,_,addr,price⟩ := ag 0 x rfl
    obtain ⟨u,k,e,hk,hu,wu,fr⟩ := visit h addr price fit ws (by omega) (by omega) (by omega)
    have whole : Frame s u p (2*r) := fun i hi => fr i (by omega)
    have tail := ag.tail room whole
    obtain ⟨t,l,zs,et,hl,ht,wt,ot,ft,mem⟩ :=
      ih hu tail wu (grow_order b r x ord) (by have := grow_span b r x xs;omega)
    have on : s.reg 31 ≠ word b 0 := by
      rw [h.rest];exact nonzero (by omega) (Nat.succ_pos _)
    rw [show f+(ys.length+1)=f+1+ys.length by omega]
    refine ⟨_,_,zs,.more on e et,?_,ht,wt,ot,fun i hi => (ft i hi).trans (whole i hi),?_⟩
    · rw [Nat.mul_add,Nat.mul_one];omega
    · intro v
      rw [mem,grow_mem]
      simp only [List.mem_cons]
      constructor
      · rintro ((hx|hx)|⟨y,hy,hm⟩)
        · exact .inl hx
        · exact .inr ⟨x,.inl rfl,hx⟩
        · exact .inr ⟨y,.inr hy,hm⟩
      · rintro (hx|⟨y,(rfl|hy),hm⟩)
        · exact .inl (.inl hx)
        · exact .inl (.inr hm)
        · exact .inr ⟨y,hy,hm⟩

theorem build (h : Visiting s p r 0 f a r side)
    (ag : Agenda s p r f a side (List.ofFn z)) (room : p+2*r < 2^b) :
    ∃ t k, ∃ zs : List ℕ, Exec (collect side) s k t ∧ k ≤ scanFee r ∧
      Visiting t p r zs.length (f+r) a 0 side ∧
      Words t p zs ∧ Exact b z zs ∧ Frame s t p (2*r) := by
  obtain ⟨t,k,zs,e,hk,ht,wt,ot,ft,mem⟩ :=
    scan (by rw [List.length_ofFn];exact h) ag (Words.nil s p) (by simp) room (by simp)
  rw [List.length_ofFn] at hk ht
  refine ⟨_,_,zs,e,hk,ht,wt,⟨ot,?_⟩,ft⟩
  ext v
  rw [List.mem_toFinset,mem]
  simp only [List.not_mem_nil,false_or,List.mem_ofFn,Finset.mem_image,table,
    Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨y,⟨i,rfl⟩,hkey⟩
    rcases hkey with hkey|hkey
    · exact ⟨_,⟨i,.inl rfl⟩,hkey.symm⟩
    · exact ⟨_,⟨i,.inr rfl⟩,hkey.symm⟩
  · rintro ⟨y,⟨i,h|h⟩,rfl⟩
    · exact ⟨_,⟨i,rfl⟩,.inl (congrArg _ h)⟩
    · exact ⟨_,⟨i,rfl⟩,.inr (congrArg _ h)⟩

end WMI.GX.Net.Physical.Book.Link.Build
