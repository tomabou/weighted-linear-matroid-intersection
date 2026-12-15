import WMI.GXDictCut

/-!
# Logarithmic charged lookup

The clock depends on the dictionary length, not the bit length of
the input price, not the number of free columns, and not a promised
lower bound on the gap between distinct keys.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build
open WMI.RAM Rank
variable {b p x i a : ℕ} {s : State b} {xs : List ℕ}

theorem halves (xs : List ℕ) (hn : 0 < xs.length) :
    ∃ l y r, xs = l ++ y::r ∧ l.length = xs.length/2 := by
  have h : xs.length/2 < xs.length := by omega
  exact ⟨_,xs[xs.length/2],_,by
    simpa only [List.drop_eq_getElem_cons h] using
      (List.take_append_drop (xs.length/2) xs).symm,by rw [List.length_take,min_eq_left h.le]⟩

theorem bisection (h : Seeking s p xs.length x i a)
    (hs : Words s p xs) (ord : xs.Pairwise (· < ·))
    (hb : 1 < b) (fit : xs.length < 2^b) (hx : x < 2^b)
    (fuel : ℕ) (small : xs.length < 2^fuel) :
    ∃ t k, Exec (.loop 16 probe) s k t ∧ k ≤ 14*fuel+1 ∧
      t.reg 18 = word b (seek x i a xs) ∧ t.mem = s.mem := by
  induction fuel generalizing s p xs i with
  | zero =>
    rw [pow_zero] at small
    have eq : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact ⟨_,_,.stop h.left,by decide,by simpa [seek] using h.out,rfl⟩
  | succ u ih =>
    by_cases hn : xs.length = 0
    · have eq : xs = [] := List.length_eq_zero_iff.mp hn
      subst xs
      exact ⟨_,_,.stop h.left,by omega,by simpa [seek] using h.out,rfl⟩
    have nz : s.reg 16 ≠ word b 0 := by rw [h.left]; exact nonzero fit (by omega)
    obtain ⟨l,y,r,rfl,hm⟩ := halves xs (by omega)
    rw [pow_succ] at small
    obtain ⟨hl,hr⟩ := hs.split
    obtain ⟨hy,head⟩ := hr.head
    obtain ⟨val,get,cmp⟩ := readMid_ok h head hb fit hx hy hm
    rw [seek_split ord]
    by_cases he : x=y
    · rw [ite_eq_left he] at cmp ⊢
      have yes : (execute readMid s).reg 21 ≠ word b 0 := by
        rw [cmp]; exact nonzero (hb.trans Nat.lt_two_pow_self) (by decide)
      refine ⟨_,_,.more nz (.seq (block_exec _ _) (.yes yes (block_exec _ _)))
        (.stop h.zero),?_,?_,rfl⟩
      · change 11 ≤ 14*(u+1)+1;omega
      · change Bin.eval .add (s.reg 17) ((execute readMid s).reg 19) = _
        rw [h.pos,val,addWord]
    rw [ite_eq_right he] at cmp ⊢
    let v := Op.exec (.alu .lt 21 12 20) (execute readMid s)
    have hv : Seeking v p (l ++ y::r).length x i a :=
      ⟨h.key,h.one,h.zero,h.cursor,h.left,h.pos,h.out⟩
    have lt : v.reg 21 = word b (if x<y then 1 else 0) := by
      change Bin.eval .lt (s.reg 12) ((execute readMid s).reg 20) = _
      rw [get,h.key,Bin.eval,word_exact hx,word_exact hy]
    simp only [List.length_append,List.length_cons] at small hm
    obtain ⟨ol,orst,_⟩ := List.pairwise_append.mp ord
    by_cases hw : x < y
    · rw [ite_eq_left hw] at lt ⊢
      have lt' : v.reg 21 ≠ word b 0 := by
        rw [lt];exact nonzero (hb.trans Nat.lt_two_pow_self) (by decide)
      have cont : Seeking (Op.exec (.mov 16 19) v) p l.length x i a :=
        ⟨h.key,h.one,h.zero,h.cursor,val,h.pos,h.out⟩
      obtain ⟨t,k,e,hk,res,mem⟩ := ih cont (fun j z hz => hl j z hz) ol
        (by simp at fit;omega) (by omega)
      refine ⟨_,_,.more nz (.seq (block_exec _ _) (.no cmp (.seq .op (.yes lt' .op)))) e,
        ?_,res,mem⟩
      change 11+k ≤ 14*(u+1)+1;omega
    · rw [ite_eq_right hw] at lt ⊢
      have cont := goHigh hv val fit (by simp)
      rw [List.length_append,List.length_cons,
        show l.length+(r.length+1)-(l.length+1)=r.length by omega,←Nat.add_assoc p] at cont
      obtain ⟨t,k,e,hk,res,mem⟩ := ih cont (fun j z hz => hr.tail j z hz)
        (List.pairwise_cons.mp orst).2 (by simp at fit;omega) (by omega)
      refine ⟨_,_,.more nz (.seq (block_exec _ _) (.no cmp (.seq .op (.no lt (block_exec _ _))))) e,
        ?_,res,mem⟩
      change 13+k ≤ 14*(u+1)+1;omega

theorem lookup (h : Request s p xs.length x) (hs : Words s p xs)
    (ord : xs.Pairwise (· < ·)) (hb : 1 < b) (fit : xs.length < 2^b) (hx : x < 2^b) :
    ∃ t k, Exec lookupKey s k t ∧ k ≤ 14*(xs.length.log2+1)+5 ∧
      t.reg 18 = word b (seek x 0 (xs.length+1) xs) ∧ t.mem = s.mem := by
  have start : Seeking (execute seekBoot s) p xs.length x 0 (xs.length+1) := by
    refine ⟨h.key,h.one,h.zero,h.base,h.size,h.zero,?_⟩
    change Bin.eval .add (s.reg 11) (s.reg 13) = _
    rw [h.size,h.one,addWord]
  obtain ⟨t,k,e,hk,r,m⟩ := bisection start (fun i z hz => hs i z hz) ord hb fit hx _
    Nat.lt_log2_self
  refine ⟨_,_,.seq (block_exec _ _) e,?_,r,m⟩
  change 4+k ≤ 14*(xs.length.log2+1)+5;omega

end WMI.GX.Net.Physical.Book.Link.Build
