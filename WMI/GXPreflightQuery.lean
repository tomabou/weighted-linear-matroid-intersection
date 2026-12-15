import WMI.GXDictInit
import WMI.PackedWalk

/-! # One exact serialization per permanent tag -/
namespace WMI.PivotCache.Rebase.Register.Preflight.Lookup
open WMI.RAM WMI.Packed.Walk
open WMI.GX.Net.Lane
open WMI.GX.Net.Physical.Book.Link WMI.GX.Net.Physical.Book.Link.Build

variable {b r a i n p q d f j : ℕ} {s t : State b} {side : Bool}
  {xs : List ℕ} {z : Fin r → ℤ} {v : ℕ → ℤ} {x : ℤ}

def store : List Op :=
  [.store 30 29,.alu .add 30 30 13,.alu .add 34 34 13,.alu .sub 31 31 13]
def step (side : Bool) := Cmd.seq (block (readPrice side)) (.seq query (block store))
def loop (side : Bool) := Cmd.loop 31 (step side)
def bill (r n : ℕ) := (queryFee r+10)*n+1

structure Ready (s : State b) (p r j a d i n : ℕ) (side : Bool) : Prop
    extends Open s p r j, Reader s a side where
  ptr : s.reg 30=word b d
  tag : s.reg 34=word b i
  left : s.reg 31=word b n

theorem once (H : Ready s p r xs.length a d i (n+1) side)
    (clean : Clean b r x) (key : atPrice s a i side x)
    (bound : ∀ j, Clean b r (z j)) (X : Exact b z xs) (W : Words s p xs)
    (room : d+n+1<2^b) :
    ∃ t k, Exec (step side) s k t ∧ k≤queryFee r+8 ∧
      Ready t p r xs.length a (d+1) (i+1) n side ∧
      t.mem (word b d)=word b (serial z x) ∧ Frame s t d 1 := by
  let u := execute (readPrice side) s
  have O : Open u p r xs.length := by
    cases side <;> exact ⟨⟨H.one,H.zero,H.high,H.shift,H.mask,H.radixWord⟩,H.base,H.size⟩
  have mem : u.mem=s.mem := by cases side <;> rfl
  obtain ⟨y,k,e,hk,val,m⟩ := serialize O clean
    (readPrice_eq ⟨H.priceBase,H.stride,H.zero⟩ H.tag key) bound X (by unfold Words;rw [mem];exact W)
  have safe (j : Reg) (h : j.val=10 ∨ j.val=11 ∨ j.val=13 ∨ j.val=14 ∨
      22≤j.val ∧ j.val≤25 ∨ 30≤j.val) : y.reg j=s.reg j := by
    apply Rank.frame (.seq (block_exec (readPrice side) s) e)
      (f:=fun x => decide (x.val=12 ∨ 15≤x.val ∧ x.val≤21 ∨ 26≤x.val ∧ x.val≤29))
      (by cases side <;> decide)
    simp only [decide_eq_false_iff_not];omega
  have ptr := (safe _ (by decide)).trans H.ptr
  have tt := (safe _ (by decide)).trans H.tag
  have one := (safe _ (by decide)).trans H.one
  have storeMem : (execute store y).mem=(y.write (word b d) (word b (serial z x))).mem := by
    change (y.write (y.reg 30) (y.reg 29)).mem=_
    rw [ptr,val]
  have len : (readPrice side).length≤4 := by cases side <;> decide
  refine ⟨_,_,.seq (block_exec (readPrice side) s) (.seq e (block_exec store y)),?_,
    ⟨⟨⟨one,(safe _ (by decide)).trans H.zero,(safe _ (by decide)).trans H.high,
      (safe _ (by decide)).trans H.shift,(safe _ (by decide)).trans H.mask,(safe _ (by decide)).trans H.radixWord⟩,
      (safe _ (by decide)).trans H.base,(safe _ (by decide)).trans H.size⟩,
      (safe _ (by decide)).trans H.priceBase,(safe _ (by decide)).trans H.stride,?_,?_,?_⟩,?_,?_⟩
  · change (readPrice side).length+(k+4)≤_;omega
  · change Bin.eval .add (y.reg 30) (y.reg 13)=_
    rw [ptr,one,wAdd]
  · change Bin.eval .add (y.reg 34) (y.reg 13)=_
    rw [tt,one,wAdd]
  · change Bin.eval .sub (y.reg 31) (y.reg 13)=_
    rw [safe _ (by decide),H.left,one,Rank.dec (by omega)]
  · rw [storeMem,State.write_eq]
  · intro h hx
    rw [storeMem,State.write_ne,m,mem]
    intro eq;rw [eq,word_exact (by omega)] at hx;omega

def Source (s : State b) (r a d i n : ℕ) (side : Bool) (v : ℕ → ℤ) :=
  ∀ j, i≤j → j < i+n → a+8*j+8≤d ∧ Clean b r (v j) ∧ atPrice s a j side (v j)

theorem execute_all (H : Ready s p r xs.length a d i n side)
    (K : Source s r a d i n side v)
    (bound : ∀ j, Clean b r (z j)) (X : Exact b z xs) (W : Words s p xs)
    (sep : p+xs.length≤d) (room : d+n<2^b) :
    ∃ t k, Exec (loop side) s k t ∧ k≤bill r n ∧ Frame s t d n ∧
      ∀ j<n, t.mem (word b (d+j))=word b (serial z (v (i+j))) := by
  induction n generalizing d i s with
  | zero =>
    exact ⟨s,1,.stop H.left,by simp [bill],fun _ _=>rfl,fun _ h=>False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨_,clean,key⟩ := K i le_rfl (by omega)
    obtain ⟨y,k,e,hk,A,E,F⟩ := once H clean key bound X W (by omega)
    have ks : Source y r a (d+1) (i+1) n side v := by
      intro j lo hi
      obtain ⟨h,c,g⟩ := K j (by omega) (by omega)
      refine ⟨by omega,c,?_⟩
      have := show side.toNat≤1 by cases side <;> decide
      unfold atPrice
      rw [F _ (.inl (by rw [word_exact (by omega)];omega))]
      exact g
    have words := W.keep (t:=y) (by omega) (fun x _ h=>F x (.inl (by omega)))
    obtain ⟨t,l,L,Y,T,M⟩ := ih A ks words (by omega) (by omega)
    have nz : s.reg 31≠word b 0 := by rw [H.left];exact wNonzero (by omega) (by omega)
    refine ⟨t,_,.more nz e L,?_,?_,?_⟩
    · unfold bill at *;rw [Nat.mul_succ];omega
    · intro x hx;exact (T x (by omega)).trans (F x (by omega))
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero,Nat.add_zero,T _ (.inl (by rw [word_exact (by omega)];omega)),E]
      | succ j =>
        rw [show d+j.succ=d+1+j by omega,show i+j.succ=i+1+j by omega,M _ (by omega)]

end WMI.PivotCache.Rebase.Register.Preflight.Lookup
