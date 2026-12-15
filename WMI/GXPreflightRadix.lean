import WMI.GXRankCode
import WMI.PackedWalk

/-! # Sorting arbitrary unsigned words with a fixed pass loop
The only pass counter is a word initially equal to zero minus one.
Leading zeros of the key need no special handling. -/
namespace WMI.PivotCache.Rebase.Register.Preflight.Binary
open WMI.RAM WMI.Packed.Walk WMI.Cost.Radix
open WMI.GX.Net.Physical.Book.Link.Rank (frame check)

variable {b m n j : ℕ} {s t : State b} {P : Layout}
set_option maxHeartbeats 900000

def round := Cmd.seq (.seq code (block rotate)) (.op (.alu .shr 188 188 190))
def all := Cmd.loop 188 round
def bill (n m : ℕ) := (clocks n 2+7)*m+1

theorem step {x : Word b} (big : 1<b) (top : m+1≤b)
    (eq : x=word b (2^(m+1)-1)) :
    x≠word b 0 ∧ Bin.eval .shr x (word b 1)=word b (2^m-1) := by
  have cap := Nat.pow_le_pow_right (show 0<2 by decide) top
  have ha := Nat.two_pow_pos m
  have f : 2^(m+1)-1<2^b := by rw [pow_succ] at *;omega
  rw [eq]
  refine ⟨wNonzero f (by rw [pow_succ];omega),?_⟩
  rw [Bin.eval,word_exact f,word_exact (big.trans Nat.lt_two_pow_self),ite_eq_left big,
     Nat.shiftRight_eq_div_pow,pow_one,show (2^(m+1)-1)/2=2^m-1 by rw [pow_succ];omega]

theorem runtime {key : Fin n → Word b} {xs : Fin n → Fin n}
    (g : ABI s P n 2 j 1) (one : s.reg 190=word b 1)
    (lim : s.reg 188=word b (2^m-1))
    (room : Room P b n 2) (big : 1<b) (rem : j+m=b)
    (src : ∀ i, s.mem (word b (P.src+i.val))=word b (xs i).val)
    (keys : ∀ i, s.mem (word b (P.keys+i.val))=key i)
    (order : StableResidue key xs 2 j) (bij : Function.Bijective xs) :
    ∃ t, ∃ y : Fin n → Fin n, Exec all s (bill n m) t ∧ ABI t (P.after m) n 2 b 1 ∧
      (∀ i : Fin n, t.mem (word b ((P.after m).src+i.val))=word b (y i).val) ∧
      (∀ i : Fin n, t.mem (word b (P.keys+i.val))=key i) ∧
      Monotone (fun i => (key (y i)).val) ∧ Function.Bijective y ∧ Exterior s t P n 2 := by
  induction m generalizing s P j xs with
  | zero =>
    have h : j=b := by omega
    subst j
    refine ⟨s,xs,?_,g,src,keys,?_,bij,fun _ _ _ _=>rfl⟩
    · rw [bill,Nat.mul_zero];exact .stop (by simpa only [pow_zero,Nat.sub_self] using lim)
    · intro i j h
      simpa only [Nat.mod_eq_of_lt (key _).isLt] using order h
  | succ m ih =>
    obtain ⟨nz,sh⟩ := step big (by omega : m+1≤b) lim
    obtain ⟨v,e,hv,o,ds,ks,fr⟩ :=
      pass_rotate (h:=1) (xs:=xs) (key:=key) g one room (by omega) (by omega) src keys
    let y := xs ∘ (perm (digitAt j 1 xs key) n).symm
    let u := (Op.alu .shr 188 188 190).exec v
    have g' : ABI u P.swap n 2 (j+1) 1 :=
      ⟨hv.radix,hv.rows,hv.src,hv.dst,hv.count,hv.keys,hv.shift,hv.mask,hv.one,hv.zero⟩
    have lim' : u.reg 188=word b (2^m-1) := by
      change Bin.eval .shr (v.reg 188) (v.reg 190)=_
      rw [o,preserved e (j:=188) (by decide)];exact sh
    have order' : StableResidue key y 2 (j+1) :=
      next_sorted order (by decide) (fun i => by
        simp only [digitAt,dite_eq_left i.isLt]
        simpa using digit_formula (w:=key (xs i)) (h:=1) (j:=j) (by omega) (by omega))
    obtain ⟨t,z,E,T,d',k',O,B,F⟩ :=
      ih (s:=u) g' o lim' room.swap (by omega) ds ks order'
        (bij.comp (perm (digitAt j 1 xs key) n).symm.bijective)
    have ee : Exec round s ((clocks n 2+4)+1) u := .seq e .op
    refine ⟨t,z,?_,T,d',k',O,B,fun a c l r => (F a c r l).trans (fr a c r)⟩
    rw [show bill n (m+1)=1+((clocks n 2+4)+1)+1+bill n m by unfold bill;ring]
    exact .more nz ee E

theorem sort {key : Fin n → Word b}
    (g : ABI s P n 2 0 1) (one : s.reg 190=word b 1)
    (lim : s.reg 188=word b (2^b-1)) (room : Room P b n 2) (big : 1<b)
    (src : ∀ i : Fin n, s.mem (word b (P.src+i.val))=word b i.val)
    (keys : ∀ i, s.mem (word b (P.keys+i.val))=key i) :
    ∃ t, ∃ y : Fin n → Fin n, Exec all s (bill n b) t ∧ t.reg 132=word b (P.after b).src ∧
      (∀ i : Fin n, t.mem (word b ((P.after b).src+i.val))=word b (y i).val) ∧
      (∀ i : Fin n, t.mem (word b (P.keys+i.val))=key i) ∧
      Monotone (fun i => (key (y i)).val) ∧ Function.Bijective y ∧ Exterior s t P n 2 := by
  obtain ⟨t,y,e,T,d,k,m,z,f⟩ :=
    runtime (xs:=id) (key:=key) g one lim room big (by omega) src keys
      (fun i j _ => by simp [Nat.mod_one]) Function.bijective_id
  exact ⟨t,y,e,T.src,d,k,m,z,f⟩

end WMI.PivotCache.Rebase.Register.Preflight.Binary
