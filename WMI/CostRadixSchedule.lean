import WMI.CostRadixScatter

/-!
# A fixed number of stable passes, least significant digit first

The resident shift grows by the chosen radix bit width after each pass.
Equal digits preserve the previous order, so the sorted residue grows
by precisely one digit, not just a single bucket arrangement. Scratch
tapes swap by register moves, not by copying records.
-/
namespace WMI.Cost.Radix
open WMI.RAM WMI.Contract

variable {b n h off j : ℕ} {s t : State b} {P : Layout}

def Layout.swap (P : Layout) : Layout := ⟨P.dst,P.src,P.count,P.keys⟩

theorem Room.swap {B : ℕ} (h : Room P b n B) : Room P.swap b n B :=
  ⟨h.distinct.symm,h.dst,h.src,h.count,h.keys,h.radix,h.one⟩

def rotate : List Op := [.mov 152 132,.mov 132 133,.mov 133 152,.alu .add 136 136 190]

def schedule : ℕ → Cmd
  | 0 => .skip
  | p+1 => .seq (.seq code (block rotate)) (schedule p)

theorem digit_formula {w : Word b} {j h : ℕ} (hoff : h*j < b) (hwidth : h ≤ b) :
    dig (h*j) (2^h-1) w = (w.val/(2^h)^j) % 2^h := by
  have hcap := Nat.pow_le_pow_right (show 0 < 2 by decide) hwidth
  have hO : h*j < 2^b := hoff.trans Nat.lt_two_pow_self
  have hdiv := Nat.div_le_self w.val (2^(h*j))
  have hw : w.val / 2^(h*j) < 2^b := hdiv.trans_lt w.isLt
  have hm : 2^h-1 < 2^b := by have := Nat.two_pow_pos h;omega
  have hs : Bin.eval .shr w (word b (h*j)) = word b (w.val/2^(h*j)) := by
    rw [Bin.eval,word_exact hO,ite_eq_left hoff,Nat.shiftRight_eq_div_pow]
  rw [dig,hs]
  change (word b ((word b (w.val/2^(h*j))).val &&& (word b (2^h-1)).val)).val = _
  rw [word_exact hw,word_exact hm,Nat.and_two_pow_sub_one_eq_mod,
    word_exact ((Nat.mod_lt _ (Nat.two_pow_pos h)).trans_le hcap),Nat.pow_mul]

def StableResidue (key : Fin n → Word b) (xs : Fin n → Fin n) (B j : ℕ) :=
  Monotone (fun x => (key (xs x)).val % B^j)

theorem residue_next (B x j : ℕ) (_hb : 0<B) :
    x % B^(j+1) = x % B^j + B^j*(x/B^j % B) := by
  rw [pow_succ,←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_mod x (B^j) B]
  exact (Nat.mod_add_div _ _).symm

theorem next_sorted {B : ℕ} {xs : Fin n → Fin n} {key : Fin n → Word b}
    (h : StableResidue key xs B j) (hb : 0<B)
    {f : ℕ → ℕ} (digit : ∀ i : Fin n, f i.val = ((key (xs i)).val / B^j) % B) :
    StableResidue key (xs ∘ (perm f n).symm) B (j+1) := by
  intro x y hxy
  let u := (perm f n).symm x
  let v := (perm f n).symm y
  have hx : place f n u.val = x.val := congrArg Fin.val ((perm f n).apply_symm_apply x)
  have hy : place f n v.val = y.val := congrArg Fin.val ((perm f n).apply_symm_apply y)
  have hnc : ¬f v.val < f u.val := by
    intro hf
    have hp := place_order v.isLt hf
    rw [hy,hx] at hp
    exact (not_lt_of_ge hxy) hp
  change (key (xs u)).val % B^(j+1) ≤ (key (xs v)).val % B^(j+1)
  rw [residue_next B _ j hb,residue_next B _ j hb,←digit u,←digit v]
  by_cases he : f u.val=f v.val
  · have hvu : u ≤ v := by
      by_contra! hl
      have hq := place_stable (n:=n) (show v.val < u.val from hl) he.symm
      rw [hy,hx] at hq
      exact (not_lt_of_ge hxy) hq
    rw [he]
    exact Nat.add_le_add_right (h hvu) _
  · have hstrict : f u.val+1 ≤ f v.val := by omega
    have hmul := Nat.mul_le_mul_left (B^j) hstrict
    rw [Nat.mul_add,Nat.mul_one] at hmul
    have hmod := Nat.mod_lt (key (xs u)).val (Nat.pow_pos (n:=j) hb)
    exact (Nat.add_le_add_right hmod.le _).trans ((Nat.add_comm _ _).le.trans
      (hmul.trans (Nat.le_add_left _ _)))

theorem pass_rotate {xs : Fin n → Fin n} {key : Fin n → Word b} {off h : ℕ}
    (g : ABI s P n (2^h) off (2^h-1)) (h190 : s.reg 190 = word b h)
    (room : Room P b n (2^h)) (hoff : off < b) (hwidth : h ≤ b) :
    let f := digitAt off (2^h-1) xs key
    (∀ i, s.mem (word b (P.src+i.val)) = word b (xs i).val) →
    (∀ i, s.mem (word b (P.keys+i.val)) = key i) →
    ∃ t, Exec (.seq code (block rotate)) s (clocks n (2^h)+4) t ∧
      ABI t P.swap n (2^h) (off+h) (2^h-1) ∧ t.reg 190 = word b h ∧
      (∀ i, t.mem (word b (P.dst+i.val)) = word b (xs ((perm f n).symm i)).val) ∧
      (∀ i, t.mem (word b (P.keys+i.val)) = key i) ∧ Apart s t P n (2^h) := by
  intro f hs hk
  have hd : ∀ y, dig off (2^h-1) (key y) < 2^h := by
    intro y
    have hcap := Nat.pow_le_pow_right (show 0<2 by decide) hwidth
    have hO : off < 2^b := hoff.trans Nat.lt_two_pow_self
    have hdiv := Nat.div_le_self (key y).val (2^off)
    have hw : (key y).val/2^off < 2^b := hdiv.trans_lt (key y).isLt
    have hm : 2^h-1 < 2^b := by have := Nat.two_pow_pos h;omega
    have hs : Bin.eval .shr (key y) (word b off) = word b ((key y).val/2^off) := by
      rw [Bin.eval,word_exact hO,ite_eq_left hoff,Nat.shiftRight_eq_div_pow]
    rw [dig,hs]
    change (word b ((word b ((key y).val/2^off)).val &&& (word b (2^h-1)).val)).val < _
    rw [word_exact hw,word_exact hm,Nat.and_two_pow_sub_one_eq_mod,
      word_exact ((Nat.mod_lt _ (Nat.two_pow_pos h)).trans_le hcap)]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have g' : ABI (execute boot s) P n (2^h) off (2^h-1) :=
    ⟨g.radix,g.rows,g.src,g.dst,g.count,g.keys,g.shift,g.mask,rfl,rfl⟩
  have input : Input s P off (2^h-1) xs key (2^h) := ⟨hs,hk,hd⟩
  obtain ⟨u,hu,ha,hw,hfr⟩ := execution g' room input
  have he : u.reg 190 = word b h := (Counter.preserved hu (by decide)).trans h190
  refine ⟨execute rotate u,Exec.seq hu (block_exec rotate u),
    ⟨ha.radix,ha.rows,ha.dst,ha.src,ha.count,ha.keys,?_,ha.mask,ha.one,ha.zero⟩,he,?_,?_,hfr⟩
  · change Bin.eval .add (u.reg 136) (u.reg 190) = _
    rw [ha.shift,he]
    apply Fin.ext
    simp only [Bin.eval,word_val,←Nat.add_mod]
  · intro i
    let j := (perm f n).symm i
    have hp : place f n j.val = i.val := congrArg Fin.val ((perm f n).apply_symm_apply i)
    change u.mem (word b (P.dst+i.val)) = _
    rw [←hp]
    exact hw j j.isLt
  · intro i
    exact (hfr.input input room).keys i

def StableTies (key : Fin n → Word b) (xs : Fin n → Fin n) :=
  ∀ u v : Fin n, u ≤ v → key (xs u) = key (xs v) → xs u ≤ xs v

theorem next_ties {xs : Fin n → Fin n} {key : Fin n → Word b} (st : StableTies key xs)
    (off mask : ℕ) :
    StableTies key (xs ∘ (perm (digitAt off mask xs key) n).symm) := by
  intro x y hxy he
  let f := digitAt off mask xs key
  let u := (perm f n).symm x
  let v := (perm f n).symm y
  have hx : place f n u.val = x.val := congrArg Fin.val ((perm f n).apply_symm_apply x)
  have hy : place f n v.val = y.val := congrArg Fin.val ((perm f n).apply_symm_apply y)
  have hf : f u.val = f v.val := by
    change key (xs u) = key (xs v) at he
    simp only [f,digitAt,u.isLt,v.isLt,dite_eq_left,he]
  have hn : u ≤ v := by
    by_contra! hlt
    have hq := place_stable (n:=n) (show v.val < u.val from hlt) hf.symm
    rw [hy,hx] at hq
    exact (not_lt_of_ge hxy) hq
  exact st u v hn he

def Layout.after (P : Layout) : ℕ → Layout
  | 0 => P
  | p+1 => P.swap.after p

def Exterior (s t : State b) (P : Layout) (n B : ℕ) :=
  ∀ a : Word b, (a.val < P.count ∨ P.count+B ≤ a.val) →
    (a.val < P.src ∨ P.src+n ≤ a.val) →
    (a.val < P.dst ∨ P.dst+n ≤ a.val) → t.mem a = s.mem a

theorem schedule_exec {p : ℕ} {xs : Fin n → Fin n} {key : Fin n → Word b}
    (g : ABI s P n (2^h) (h*j) (2^h-1)) (h190 : s.reg 190 = word b h)
    (room : Room P b n (2^h)) (hgt : 0 < h) (hspan : h*(j+p) ≤ b)
    (hs : ∀ i, s.mem (word b (P.src+i.val)) = word b (xs i).val)
    (hk : ∀ i, s.mem (word b (P.keys+i.val)) = key i)
    (sorted : StableResidue key xs (2^h) j) (ties : StableTies key xs)
    (bij : Function.Bijective xs) :
    ∃ t y, Exec (schedule p) s ((clocks n (2^h)+4)*p) t ∧
      ABI t (P.after p) n (2^h) (h*(j+p)) (2^h-1) ∧ t.reg 190 = word b h ∧
      (∀ i, t.mem (word b ((P.after p).src+i.val)) = word b (y i).val) ∧
      (∀ i, t.mem (word b (P.keys+i.val)) = key i) ∧
      StableResidue key y (2^h) (j+p) ∧ StableTies key y ∧ Function.Bijective y ∧
      Exterior s t P n (2^h) := by
  induction p generalizing s P j xs with
  | zero =>
    simp only [schedule,Layout.after,Nat.mul_zero,Nat.add_zero]
    exact ⟨s,xs,Exec.skip,g,h190,hs,hk,sorted,ties,bij,fun _ _ _ _ => rfl⟩
  | succ p ih =>
    have hadd : h*(j+(p+1))=h*j+h*p+h := by ring
    have hO : h*j < b := by omega
    have hh : h≤b := by omega
    obtain ⟨u,hu,ha,hU,hs',hk',hf⟩ := pass_rotate g h190 room hO hh hs hk
    let f := digitAt (h*j) (2^h-1) xs key
    let y := xs ∘ (perm f n).symm
    have hsort : StableResidue key y (2^h) (j+1) :=
      next_sorted sorted (Nat.two_pow_pos h) (fun i => by
        change digitAt (h*j) (2^h-1) xs key i.val = _
        simp only [digitAt,dite_eq_left i.isLt,digit_formula hO hh])
    have hties : StableTies key y := next_ties ties _ _
    have hbij : Function.Bijective y := bij.comp (perm f n).symm.bijective
    have hAl : ABI u P.swap n (2^h) (h*(j+1)) (2^h-1) := by
      rwa [Nat.mul_add,Nat.mul_one]
    have hspan' : h*(j+1+p) ≤ b := by
      convert hspan using 1
      ring
    obtain ⟨t,x,ht,hAt,hwt,hs'',hk'',hm,htie,hb,he⟩ := ih hAl hU room.swap hspan' hs' hk' hsort hties hbij
    have hidx : j+(p+1)=j+1+p := by omega
    rw [show (clocks n (2^h)+4)*(p+1) = (clocks n (2^h)+4)+(clocks n (2^h)+4)*p by ring]
    rw [hidx]
    exact ⟨t,x,Exec.seq hu ht,hAt,hwt,hs'',hk'',hm,htie,hb,fun z hc hsrc hdst =>
      (he z hc hdst hsrc).trans (hf z hc hdst)⟩

end WMI.Cost.Radix

