import WMI.SearchSeekSuffix
import WMI.SearchTreeModes

/-!
# One RAM comparison of a physical tag with a permanent rank
-/
namespace WMI.Search.Build.Band.Seek
open WMI.RAM WMI.Search.Cut WMI.GX WMI.GX.Net
variable {E K F₀ F₁ : Type} [Field K] {b r n H k l x j : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
variable [DecidableEq E] [DecidableEq K] {lo : ℕ}
open WMI.Search.Splice WMI.GX.Net.Lane WMI.PivotCache WMI.PivotCache.Seed
variable {side : Bool} {C : Slots b} {π : (E ⊕ Fin r) ≃ Fin (cols r n)}
variable {Z : TwinDual.Layout r n} {ρ : Equiv.Perm (Fin r)}
open WMI.GX.Net.Priority.Stage
variable {w : ℕ} {v₀ v₁ : Node}
variable {a p q h d e u g m cut best here old upper : ℕ} {s t : State b} {X : Axis A side w}
variable {σ : F₀ ≃ Fin (n+r)} {τ : F₁ ≃ Fin (n+r)} {Bk : Twin.Book K r n}
variable {hb : 2^H≤b}
open WMI.Search.Gather

open WMI.Search.LeafCursor WMI.Packed.Walk
variable {G : Grid b} {ds : List ℕ} {pts : List Native.Point}

structure Tape (X : Axis A side w) (s : State b) (a p h u d : ℕ) : Prop where
  low : a+w≤d
  lowP : p+w≤d
  tag : ∀ i : Fin w, s.mem (word b (a+i.val))=word b (A.p.tag (X.label i))
  bit : ∀ i : Fin w, ∃ j, s.mem (word b (p+i.val))=word b j ∧ h+j<d ∧
    s.mem (word b (h+j))=word b (X.live i).toNat
  key : ∀ i : Fin w, X.live i=true →
    u+32*A.p.tag (X.label i)<d ∧ (s.mem (word b (u+32*A.p.tag (X.label i)))).val=rank X i

theorem from_mode (mode : ModeImage G s d A ds pts) (src : Stripe.Tape s a p q h d (planes r) w X.items)
    (lo : a+w≤d) (lo' : p+w≤d)
    (bound : ∀ i, X.live i=true → rank X i≤2*A.q.top+1) :
    Tape X s a p h (G.ranks+17+side.toNat) d := by
  have ok (i : Fin w) := src i.val i.isLt
  refine ⟨lo,lo',?_,?_,?_⟩
  · intro i; simpa only [Axis.items,Fin.isLt,dite_true,Fin.eta] using (ok i).tag
  · intro i; simpa only [Axis.items,Fin.isLt,dite_true,Fin.eta] using (ok i).live
  · intro i live
    obtain ⟨_,_,_,_,_,⟨v,_⟩⟩ := mode.read side (X.label i)
    have add := Nat.mul_le_mul_left 32 (Nat.succ_le_of_lt (mode.tags (X.label i)))
    have high := mode.ranks
    have small : side.toNat≤1 := by cases side <;> decide
    have lt : rank X i<2^b := lt_of_le_of_lt (bound i live) mode.small
    rw [show G.ranks+17+side.toNat+32*A.p.tag (X.label i)=
      G.ranks+32*A.p.tag (X.label i)+17+side.toNat by omega]
    exact ⟨by omega,(congrArg Fin.val v).trans (word_exact lt)⟩

theorem Tape.keep (tape : Tape X s a p h u d) (fit : d≤2^b)
    (fr : ∀ z : Word b, z.val<d → t.mem z=s.mem z) :
    Tape X t a p h u d := by
  have same (n : ℕ) (h : n<d) := fr (word b n) (by rwa [word_exact (h.trans_le fit)])
  have low := tape.low
  have lowP := tape.lowP
  refine ⟨low,lowP,?_,?_,?_⟩
  · intro i;exact (same _ (by have := i.isLt;omega)).trans (tape.tag i)
  · intro i;obtain ⟨j,m₁,le,m₂⟩ := tape.bit i
    exact ⟨_,(same _ (by have := i.isLt;omega)).trans m₁,le,(same _ le).trans m₂⟩
  · intro i live;obtain ⟨le,m₀⟩ := tape.key i live
    exact ⟨le,by rw [same _ le,m₀]⟩

structure Args (s : State b) (a p h u cut k best : ℕ) : Prop where
  count : s.reg 20=word b k
  found : s.reg 21=word b best
  target : s.reg 22=word b cut
  one : s.reg 23=word b 1
  tags : s.reg 24=word b a
  ids : s.reg 25=word b p
  mask : s.reg 26=word b h
  tier : s.reg 27=word b u
  step : s.reg 28=word b 32

def probe : List Op :=
  [.alu .sub 16 20 23,.alu .add 17 24 16,.load 17 17,
   .alu .add 18 25 16,.load 18 18,.alu .add 19 26 18,.load 19 19]
def ask : List Op :=
  [.alu .mul 18 28 17,.alu .add 18 27 18,.load 18 18,.alu .lt 18 18 22]
def skip : List Op := [.mov 20 16,.mov 29 16]
def accept : List Op := [.mov 21 16,.mov 20 16,.mov 29 16]
def on := Cmd.seq (block ask) (.branch 18 (block accept) (.op (.lit 29 0)))
def tick := Cmd.seq (block probe) (.branch 19 on (block skip))
def loop := Cmd.loop 29 tick
def scan := Cmd.seq (.op (.mov 29 20)) loop

theorem inspect (src : Tape X s a p h u d) (pin : Args s a p h u cut (k+1) best)
    (j : Fin w) (e₁ : j.val=k) (fit : w<2^b) (limit : cut<2^b) :
    let t := execute probe s
    t.reg 16=word b k ∧ t.reg 19=word b (X.live j).toNat ∧
      (X.live j=true → (execute ask t).reg 18=word b (if rank X j<cut then 1 else 0)) := by
  subst k
  intro t
  have lt := j.isLt
  have next : t.reg 16=word b j.val := by
    change Bin.eval .sub (s.reg 20) (s.reg 23)=_
    rw [pin.count,pin.one,wSub (by omega) (by omega),Nat.add_sub_cancel]
  have tag : t.reg 17=word b (A.p.tag (X.label j)) := by
    change s.mem (Bin.eval .add (s.reg 24) (t.reg 16))=_
    rw [pin.tags,next,wAdd,src.tag j]
  obtain ⟨slot,read,_,data⟩ := src.bit j
  refine ⟨next,?_,?_⟩
  · change s.mem (Bin.eval .add (s.reg 26) (s.mem (Bin.eval .add (s.reg 25) (t.reg 16))))=_
    rw [pin.mask,pin.ids,next,wAdd,read,wAdd,data]
  · intro live
    change Bin.eval .lt (s.mem (Bin.eval .add (s.reg 27)
      (Bin.eval .mul (s.reg 28) (t.reg 17)))) (s.reg 22)=_
    rw [pin.tier,pin.step,tag,pin.target,wMul,wAdd,Bin.eval,(src.key j live).2,word_exact limit]

end WMI.Search.Build.Band.Seek
