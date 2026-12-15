import WMI.GXDictStep

/-!
# The insertion loop and its write footprint

The carry visits at most the current length; the only permitted
writes are within this table and at most its first spare cell.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build
open WMI.RAM Rank
variable {b p d x : ℕ} {s t : State b} {xs : List ℕ}

theorem insertion (h : Inserting s p xs.length d x) (hs : Words s p xs)
    (fit : p+xs.length+1 < 2^b) (hx : x < 2^b) :
    ∃ t k, Exec (.loop 17 insertOne) s k t ∧ k ≤ 14*(xs.length+1) ∧
      t.reg 11 = word b (d+(slide x xs).length) ∧ Words t p (slide x xs) ∧
      Frame s t p (xs.length+1) := by
  have on : s.reg 17 ≠ word b 0 := by rw [h.on];exact nonzero (by omega) (by decide)
  induction xs generalizing p d x s with
  | nil =>
    let t := execute push s
    have stop : t.reg 17 = word b 0 := h.zero
    have mem : t.mem = (s.write (word b p) (word b x)).mem := by
      change (s.write (s.reg 15) (s.reg 12)).mem = _
      rw [h.cursor,h.key]
    refine ⟨t,_,.more on (.no h.left (block_exec _ _)) (.stop stop),by decide,?_,
      Words.cons hx (by rw [mem,State.write_eq]) (Words.nil _ _),?_⟩
    · change Bin.eval .add (s.reg 11) (s.reg 13) = _
      rw [h.size,h.one,addWord];rfl
    · intro z hz
      rw [mem,State.write_ne _ _ (by
        rintro rfl;rw [word_exact (by omega : p < 2^b)] at hz;omega)]
  | cons y ys ih =>
    obtain ⟨hy,head⟩ := hs.head
    simp only [slide,List.length_cons] at fit h ⊢
    by_cases eq : x=y
    · subst y
      have test : (execute peek s).reg 19 ≠ word b 0 := by
        change Bin.eval .eq (s.reg 12) (s.mem (s.reg 15)) ≠ _
        rw [h.key,h.cursor,head,Bin.eval,ite_eq_left rfl]
        exact nonzero (by omega) (by decide)
      rw [ite_eq_left rfl]
      have hn : s.reg 16 ≠ word b 0 := by rw [h.left];exact nonzero (by omega) (Nat.succ_pos _)
      refine ⟨_,_,.more on (.yes hn (.seq (block_exec _ _) (.yes test .op))) (.stop h.zero),
        ?_,h.size,?_,fun _ _ => rfl⟩
      · change 10 ≤ 14*(ys.length+1+1);omega
      · exact fun i z hz => hs i z hz
    · rw [ite_eq_right eq]
      obtain ⟨u,k,e,hk,hu,mem⟩ := carry h head (by omega) hx hy eq
      have tail : Words u (p+1) ys := hs.tail.keep (by omega) (by
        intro z hz _
        rw [mem,State.write_ne _ _ (by
          rintro rfl;rw [word_exact (by omega : p < 2^b)] at hz;omega)])
      obtain ⟨t,l,et,hl,ht,words,fr⟩ := ih hu tail (by omega) (by omega)
        (by rw [hu.on];exact nonzero (by omega) (by decide))
      refine ⟨_,_,.more on e et,by omega,?_,Words.cons (by omega) ?_ words,?_⟩
      · rw [ht,List.length_cons,show d+1+(slide (max x y) ys).length =
          d+((slide (max x y) ys).length+1) by omega]
      · rw [fr _ (by rw [word_exact (by omega : p < 2^b)];omega),mem,State.write_eq]
      · intro z hz
        rw [fr _ (by omega),mem,State.write_ne _ _ (by
          rintro rfl;rw [word_exact (by omega : p < 2^b)] at hz;omega)]

structure Request (s : State b) (p n x : ℕ) : Prop where
  base : s.reg 10 = word b p
  size : s.reg 11 = word b n
  key : s.reg 12 = word b x
  one : s.reg 13 = word b 1
  zero : s.reg 14 = word b 0

theorem insertKey (h : Request s p xs.length x) (hs : Words s p xs)
    (fit : p+xs.length+1 < 2^b) (hx : x < 2^b) :
    ∃ t k, Exec ins s k t ∧ k ≤ 17*(xs.length+1) ∧
      t.reg 11 = word b (slide x xs).length ∧ Words t p (slide x xs) ∧
      Frame s t p (xs.length+1) := by
  have start : Inserting (execute beginIns s) p xs.length 0 x :=
    ⟨h.base,h.size,h.one,by rw [Nat.zero_add];exact h.size,h.key,h.one,h.zero⟩
  obtain ⟨t,k,e,hk,r,m,f⟩ := insertion start (fun i z hz => hs i z hz) fit hx
  rw [Nat.zero_add] at r
  refine ⟨_,_,.seq (block_exec _ _) e,?_,r,m,fun i hi => f i hi⟩
  change 3+k ≤ 17*(xs.length+1)
  omega

end WMI.GX.Net.Physical.Book.Link.Build
