import WMI.GXDictRadixDedup

/-! Actual sorted quotient indices to the exact compressed GX dictionary
used by the lookup program. -/
namespace WMI.GX.Net.Physical.Book.Link.Build.Dedup
open WMI.RAM
variable {b r p d kbase : ℕ} {s : State b} {z : Fin r → ℤ}

def biased (b : ℕ) (z : Fin r → ℤ) (i : Fin (2*r)) : ℕ :=
  let x := z ⟨i.val/2,by have := i.isLt;omega⟩
  if i.val%2=0 then code b r x else bias b r (quotient r x-1)

theorem biased_fit (paid : ∀ j, Clean b r (z j)) (i : Fin (2*r)) :
    biased b z i<2^b := by
  let j : Fin r := ⟨i.val/2,by have := i.isLt;omega⟩
  have P := (paid j).quot.2.2
  have Q := (paid j).pred
  unfold biased
  change (if i.val%2=0 then code b r (z j) else bias b r (quotient r (z j)-1)) < _
  split
  · exact P
  · omega

theorem biased_range (x : ℕ) : (∃ i : Fin (2*r), biased b z i=x) ↔
    x ∈ (Lane.table (Lane.radix r) z).image (bias b r) := by
  constructor
  · rintro ⟨i,rfl⟩
    let j : Fin r := ⟨i.val/2,by have := i.isLt;omega⟩
    unfold biased
    change (if i.val%2=0 then code b r (z j) else bias b r (quotient r (z j)-1)) ∈ _
    split
    · exact Finset.mem_image.mpr ⟨_,(Lane.keys _ z j).1,rfl⟩
    · exact Finset.mem_image.mpr ⟨_,(Lane.keys _ z j).2,rfl⟩
  · intro h
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨j,_,inJ⟩ := Finset.mem_biUnion.mp hq
    have H : q=quotient r (z j) ∨ q=quotient r (z j)-1 := by
      simpa only [Finset.mem_insert,Finset.mem_singleton,quotient] using inJ
    rcases H with rfl|rfl
    · let i : Fin (2*r) := ⟨2*j.val,by have := j.isLt;omega⟩
      refine ⟨i,?_⟩
      simp [biased,i,code]
    · let i : Fin (2*r) := ⟨2*j.val+1,by have := j.isLt;omega⟩
      refine ⟨i,?_⟩
      have Eq : (⟨i.val/2,by have := i.isLt;omega⟩ : Fin r)=j := by
        apply Fin.ext;change (2*j.val+1)/2=j.val;omega
      have odd : i.val%2≠0 := by change (2*j.val+1)%2≠0;omega
      simp only [biased,Eq,ite_eq_right odd]

theorem Input.indexed {C : ℕ} (xs : List (ℕ×ℕ))
    (H : ∀ i : Fin xs.length, xs[i].1<C ∧ xs[i].2<2^b ∧
      s.mem (word b (p+i.val))=word b xs[i].1 ∧
      s.mem (word b (kbase+xs[i].1))=word b xs[i].2) :
    Input s p kbase C xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    have z := H ⟨0,Nat.succ_pos _⟩
    change x.1<C ∧ x.2<2^b ∧ s.mem (word b (p+0))=word b x.1 ∧
      s.mem (word b (kbase+x.1))=word b x.2 at z
    rw [Nat.add_zero] at z
    refine ⟨z.1,z.2.1,z.2.2.1,z.2.2.2,ih ?_⟩
    intro i
    have a := H ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩
    change xs[i].1<C ∧ xs[i].2<2^b ∧
      s.mem (word b (p+(i.val+1)))=word b xs[i].1 ∧
      s.mem (word b (kbase+xs[i].1))=word b xs[i].2 at a
    rwa [show p+(i.val+1)=p+1+i.val by omega] at a

theorem from_sorted
    (ord : Equiv.Perm (Fin (2*r))) (mon : Monotone (biased b z ∘ ord))
    (paid : ∀ j, Clean b r (z j))
    (H : Args s p d kbase (2*r))
    (sortTape : ∀ i : Fin (2*r), s.mem (word b (p+i.val))=word b (ord i).val)
    (wordTape : ∀ i : Fin (2*r), s.mem (word b (kbase+i.val))=word b (biased b z i))
    (src : p+2*r≤d) (key : kbase+2*r≤d) (bits : 1<b) (room : d+2*r<2^b) :
    ∃ t fuel ys, Exec command s fuel t ∧ fuel≤30*r+5 ∧
      t.reg 37=word b ys.length ∧ Words t d ys ∧ Exact b z ys ∧ Frame s t d ys.length := by
  let items := fun i : Fin (2*r) => ((ord i).val,biased b z (ord i))
  let xs := List.ofFn items
  have len : xs.length=2*r := List.length_ofFn
  have get : ∀ i : Fin xs.length, xs[i]=items (finCongr len i) := by
    intro i
    change (List.ofFn items)[i.val]'(by exact i.isLt)=_
    rw [List.getElem_ofFn]
    rfl
  have I : Input s p kbase (2*r) xs := Input.indexed xs (fun i => by
    rw [get]
    let j := finCongr len i
    exact ⟨(ord j).isLt,biased_fit paid (ord j),sortTape j,wordTape (ord j)⟩)
  have vals : xs.map Prod.snd=List.ofFn (biased b z ∘ ord) := by simp only [xs,List.map_ofFn];rfl
  have sorted : (xs.map Prod.snd).Pairwise (·≤·) := by
    rw [vals,List.pairwise_ofFn]
    exact fun i j lt => mon lt.le
  have exactSet : (xs.map Prod.snd).toFinset=(Lane.table (Lane.radix r) z).image (bias b r) := by
    ext v
    rw [vals,List.mem_toFinset,List.mem_ofFn,←biased_range]
    exact ⟨fun ⟨i,h⟩ => ⟨ord i,h⟩,fun ⟨i,h⟩ => ⟨ord.symm i,by simpa using h⟩⟩
  have A : Args s p d kbase xs.length := len.symm ▸ H
  obtain ⟨t,k,go,clock,num,out,fr⟩ := execute_dedup A I (by rwa [len]) key bits
    (by rwa [len]) (by rw [len];omega)
  exact ⟨t,k,_,go,by omega,num,out,exact_of_list sorted exactSet,fr⟩

end WMI.GX.Net.Physical.Book.Link.Build.Dedup
