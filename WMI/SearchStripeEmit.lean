import WMI.SearchStripeOne

/-! # Counted emission of a whole contiguous interval of target slots -/
namespace WMI.Search.Stripe
open WMI.RAM WMI.GX.Bits WMI.Search.Splice
variable {b a p n l k q i j r d w g h : ℕ} {s t u : State b} {side : Bool}
variable {m e z : ℕ} {xs : ℕ → Item}

def Count (n l m : ℕ) := n≤m*l ∧ ∀ j < m, j*l<n

theorem Count.tail (H : Count n l (m+1)) : Count (n-min n l) l m := by
  obtain ⟨upper,lower⟩ := H
  rw [Nat.succ_mul] at upper
  refine ⟨by omega,?_⟩
  intro j hj
  have := lower (j+1) (by omega)
  rw [Nat.succ_mul] at this;omega

def Tiled (s : State b) (side : Bool) (d g w l n m : ℕ) (xs : ℕ → Item) :=
  ∀ j < m, Row s side (d+2*(j*l)) (g+j*(w+1)) w (min (n-j*l) l) (fun i => xs (j*l+i))

theorem Row.keep (h : Row s side d g w n xs) 
    (a : ∀ i : ℕ, i < d+2*n → t.mem (word b i)=s.mem (word b i))
    (p : ∀ i : ℕ, g ≤ i → i < g+(w+1) → t.mem (word b i)=s.mem (word b i)) :
    Row t side d g w n xs := by
  constructor
  · intro j hj
    obtain ⟨pair,bits⟩ := h.1 j hj
    refine ⟨⟨(a _ (by omega)).trans pair.1,(a _ (by omega)).trans pair.2⟩,?_⟩
    intro i hi
    obtain ⟨small,ok⟩ := bits i hi
    exact ⟨small,fun z hz => by rw [p _ (by omega) (by omega),ok _ hz]⟩
  intro i hi
  rw [p _ (by omega) (by omega),h.2 i hi]

def cost (w n m : ℕ) := n*(14*(w+1)+22)+12*m+1

theorem run (pre : Bank s side a p q h d g w l n k) (src : Tape s a p q h d w n xs)
    (bound : w+1≤b) (big : 1<b) (small : l≤b) (len : n<2^b)
    (low : d+2*n≤g) (fit : g+m*(w+1)<2^b) (count : Count n l m) :
    ∃ t j, Exec code s j t ∧ j≤cost w n m ∧
      Bank t side (a+n) (p+n) q h (d+2*n) (g+m*(w+1)) w l 0 (k+m) ∧
      Outside s t d (2*n) g (m*(w+1)) ∧ Tiled t side d g w l n m xs := by
  induction m generalizing a p d n k g s xs with
  | zero =>
    have hn : n=0 := by simpa using count.1
    subst n
    simp only [Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
    exact ⟨s,1,.stop pre.size,by simp [cost],pre,fun _ _ _ => rfl,by simp [Tiled]⟩
  | succ m ih =>
    let u := min n l
    have le : u≤n := min_le_left _ _
    have nz : s.reg 103≠word b 0 := by
      have pos := count.2 0 (by omega)
      rw [pre.size];exact Emit.nz (by omega) len
    rw [Nat.succ_mul m] at fit
    obtain ⟨v,j,go,price,post,fr,row⟩ := stripe pre src bound big small len low (by omega)
    have tail := src.skip (t:=v) (e:=d+2*u) le (by omega) (by omega)
      (fun z hz => fr z (by omega) (by omega))
    obtain ⟨t,i,rest,paid,done,frame,data⟩ := ih post tail (by omega) (by omega)
      (by omega) count.tail
    have fee : n*(14*(w+1)+22) = u*(14*(w+1)+22)+(n-u)*(14*(w+1)+22) := by
      rw [←Nat.add_mul,Nat.add_sub_of_le le]
    change j≤u*(14*(w+1)+22)+10 at price
    change i≤cost w (n-u) m at paid
    have same : min n l=u := rfl
    rw [same] at done frame data
    rw [show a+u+(n-u)=a+n by omega,show p+u+(n-u)=p+n by omega,
      show d+2*u+2*(n-u)=d+2*n by omega,
      show g+(w+1)+m*(w+1)=g+(m+1)*(w+1) by rw [Nat.succ_mul m];omega,
      show k+1+m=k+(m+1) by omega] at done
    refine ⟨t,_,.more nz go rest,by unfold cost at paid ⊢;omega,done,?_,?_⟩
    · intro z hz hg
      rw [Nat.succ_mul m] at hg
      rw [same] at fr
      exact (frame z (by omega) (by omega)).trans (fr z (by omega) (by omega))
    intro j hj
    cases j with
    | zero =>
      simp only [Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.sub_zero,Nat.zero_add]
      rw [same] at row ⊢
      apply row.keep
      · intro z hz
        apply frame <;> rw [word_exact (by omega)] <;> omega
      · intro z h₀ h₁
        apply frame <;> rw [word_exact (by omega)] <;> omega
    | succ j =>
      have less := count.2 _ hj
      rw [Nat.succ_mul j] at less
      have full : u=l := min_eq_right (by omega)
      have eq := data j (by omega)
      rw [full] at eq
      rw [show d+2*((j+1)*l)=d+2*l+2*(j*l) by rw [Nat.succ_mul j];omega,
        show g+(j+1)*(w+1)=g+(w+1)+j*(w+1) by rw [Nat.succ_mul j];omega,
        show n-(j+1)*l=n-l-j*l by rw [Nat.succ_mul j];omega,
        show (j+1)*l=l+j*l by rw [Nat.succ_mul j];omega]
      simpa only [Nat.add_assoc] using eq

theorem saved (go : Exec code s k t) (j : Reg)
    (hj : j.val<93 ∨ 121<j.val) : t.reg j=s.reg j := by
  have ne (i : Reg) (p : 93 ≤ i.val ∧ i.val ≤ 121) : j≠i := by rintro rfl;omega
  apply PivotCache.Move.Preserves.value go
  simp only [code,body,select,clear,bump,loop,tick,fetch,table,Trials.store,step,Index.scatter,
    Index.store,block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)

end WMI.Search.Stripe
