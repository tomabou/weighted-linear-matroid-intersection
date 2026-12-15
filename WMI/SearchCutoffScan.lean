import WMI.SearchCutoffProbe

/-! # Linear scan, retaining at most two basis records per rank slot -/
namespace WMI.Search.Cuts
open WMI.RAM
variable {b a p n l k q i j r d w g h u v m z : ℕ} {s t y : State b}
variable {x : Key} {xs : List Key} {vs ws : List ℕ}

def Input (s : State b) (p a u v d : ℕ) : List Key → Prop
 | [] => True
 | x::xs => Source s p a u v d x ∧ Input s (p+1) a u v d xs

theorem Input.keep (src : Input s p a u v d xs) (low : d≤z) (fit : d<2^b)
    (pass : ∀ i : Word b, i.val<d → t.mem i=s.mem i) : Input t p a u v z xs := by
  have eq (i : ℕ) (h : i<d) := pass (word b i) (by rw [word_exact (by omega)];exact h)
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨⟨idx,tier,slot,lo,lt,li,sm⟩,tail⟩ := src
    exact ⟨⟨(eq _ lo).trans idx,(eq _ lt).trans tier,(eq _ li).trans slot,by omega,
      by omega,by omega,sm⟩,ih tail⟩

def Image (s : State b) (d q w : ℕ) : List ℕ → Prop
 | [] => True
 | x::xs => s.mem (word b d)=word b x ∧ s.mem (word b (d+1))=word b q ∧
    Image s (d+2) (q+w) w xs

theorem Image.index (src : Image s d q w vs) (i : ℕ) (hi : i<vs.length) :
    s.mem (word b (d+2*i))=word b vs[i] ∧
    s.mem (word b (d+2*i+1))=word b (q+i*w) := by
  induction vs generalizing d q i with
  | nil => contradiction
  | cons x vs ih =>
    cases i with
    | zero =>
      rw [Nat.zero_mul,Nat.add_zero]
      exact ⟨src.1,src.2.1⟩
    | succ i =>
      rw [show d+2*(i+1)=d+2+2*i by omega,show q+(i+1)*w=q+w+i*w by rw [Nat.succ_mul];omega]
      exact ih src.2.2 i (Nat.lt_of_succ_lt_succ hi)

theorem Image.append (fst : Image s d q w vs)
    (snd : Image t (d+2*vs.length) (q+vs.length*w) w ws)
    (fit : d+2*vs.length<2^b)
    (keep : ∀ i : Word b, i.val<d+2*vs.length → t.mem i=s.mem i) :
    Image t d q w (vs++ws) := by
  induction vs generalizing d q with
  | nil => simpa using snd
  | cons x vs ih =>
    rw [List.length_cons,Nat.succ_mul vs.length,
      show d+2*(vs.length+1)=d+2+2*vs.length by omega,show q+(vs.length*w+w)=q+w+vs.length*w by omega] at snd
    rw [List.length_cons] at fit keep
    exact ⟨(keep _ (by rw [word_exact (by omega)];omega)).trans fst.1,
      (keep _ (by rw [word_exact (by omega)];omega)).trans fst.2.1,
      ih fst.2.2 snd (by omega) (fun i hi => keep _ (by omega))⟩

theorem scan (pins : Pins s p xs.length a u v r d q w)
    (input : Input s p a u v d xs)
    (big : 1<b) (size : xs.length<2^b) (fit : d+2*(selected r xs).length<2^b)
    (rows : r<2^b) :
    ∃ t k, Exec code s k t ∧ k≤26*xs.length+1 ∧
      Parser.Frame s t d (2*(selected r xs).length) ∧ Image t d q w (selected r xs) := by
  induction xs generalizing p d s q with
  | nil => exact ⟨s,1,.stop pins.rem,by simp,fun _ _ => rfl,trivial⟩
  | cons x xs ih =>
    rw [List.length_cons] at size pins ⊢
    obtain ⟨v',k,go,price,post,mem,cut,flag⟩ :=
      inspect_exec pins input.1 big size (by omega) rows
    let y := execute inspect v'
    have nz : s.reg 61≠word b 0 := by rw [pins.rem];exact Emit.nz (by omega) size
    by_cases hit : x.slot<r
    · have eq : selected r (x::xs)=x.cut::selected r xs := by simp [selected,hit]
      rw [eq,List.length_cons] at fit
      have yes : y.reg 74≠word b 0 := by rw [flag,ite_eq_left hit];exact Trials.nz (big.trans Nat.lt_two_pow_self)
      obtain ⟨out,fr,cell,ptr⟩ := output post cut (by omega)
      have tail := Input.keep (t:=execute emit y) (z:=d+2) input.2 (by omega) (by omega)
        (fun i hi => (fr _ (Or.inl hi)).trans (congrFun mem _))
      obtain ⟨t,j,rest,fee,frame,data⟩ := ih out tail (by omega) (by omega)
      rw [eq,List.length_cons]
      refine ⟨t,_,.more nz (.seq (block_exec _ _) (.seq go (.seq (block_exec _ _)
        (.yes yes (block_exec _ _))))) rest,?_,?_,
        (frame _ (.inl (by rw [word_exact (by omega)];omega))).trans cell,
        (frame _ (.inl (by rw [word_exact (by omega)];omega))).trans ptr,data⟩
      · change 1+(10+(k+(3+(1+5+1))))+1+j≤_
        omega
      · intro z hz
        exact (frame z (by omega)).trans ((fr z (by omega)).trans (congrFun mem z))
    · have eq : selected r (x::xs)=selected r xs := by simp [selected,hit]
      rw [eq] at fit ⊢
      rw [ite_eq_right hit] at flag
      obtain ⟨t,j,rest,fee,frame,data⟩ := ih post
        (Input.keep input.2 le_rfl (by omega) (fun _ _ => congrFun mem _)) (by omega) fit
      exact ⟨t,_,.more nz (.seq (block_exec _ _) (.seq go (.seq (block_exec _ _)
        (.no flag .skip)))) rest,by change 1+(10+(k+(3+(1+0))))+1+j≤_;omega,
        fun z hz => (frame z hz).trans (congrFun mem z),data⟩

end WMI.Search.Cuts
