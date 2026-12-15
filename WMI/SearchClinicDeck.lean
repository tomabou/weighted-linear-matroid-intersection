import WMI.SearchClinicFields
import WMI.SearchPanelLease

/-! # Suffixting the physical sixteen-word numerical suffix of a panel
A static scatter list is used, and both orientations pay all products,
shifts, pointer increments and stores. -/
namespace WMI.Search.Build.Band.Clinic
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache
open WMI.PivotCache.Seed WMI.PivotCache.TwinDual
open WMI.PivotCache.Twin (Engines)
open WMI.Search.Gather
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
variable {F : Type} [Field F] {q r n H g h b : ℕ} {e : F ≃ Fin q} {η : ℝ}
  {P : Engines e η g h} {perm : Bool → Equiv.Perm (Fin (cols r n))}
  {s t : State b} {B : Twin.Book F r n} {hb : 2^H≤b}
  {line addr N j iota start p : ℕ} {side : Bool}

namespace Suffix

def Moves (s : State b) : List Reg → List ℕ → Prop
  | [],[] => True
  | j::js,x::xs => s.reg j=word b x ∧ Moves s js xs
  | _,_ => False

def can : List Reg → Prop
  | [] => True
  | j::js => j≠88 ∧ can js

def stores : List Reg → List Op
  | [] => []
  | j::js => .store 88 j :: .alu .add 88 88 87 :: stores js

theorem Moves.keep {js : List Reg} {xs : List ℕ} (A : Moves s js xs)
    (ad : can js) (same : ∀ j, j≠88 → t.reg j=s.reg j) :
    Moves t js xs := by
  induction js generalizing xs with
  | nil => cases xs <;> exact A
  | cons j js ih =>
    cases xs with
    | nil => exact A
    | cons x xs => exact ⟨(same _ ad.1).trans A.1,ih A.2 ad.2⟩

theorem stores_written {js : List Reg} {xs : List ℕ} (A : Moves s js xs)
    (ad : can js) (one : s.reg 87=word b 1) (ptr : s.reg 88=word b p)
    (room : p+js.length < 2^b) :
    let t := execute (stores js) s
    Lanes.Written t p xs ∧ Parser.Frame s t p js.length ∧
      ∀ j, j≠88 → t.reg j=s.reg j := by
  induction js generalizing xs s p with
  | nil =>
    cases xs with
    | nil => exact ⟨trivial,fun _ _=>rfl,fun _ _=>rfl⟩
    | cons _ _ => exact False.elim A
  | cons j js ih =>
    cases xs with
    | nil => exact False.elim A
    | cons x xs =>
      rw [List.length_cons] at room
      have hp := word_exact (b:=b) (show p<2^b by omega)
      let v := s.write (s.reg 88) (s.reg j)
      let z := v.put 88 (Bin.eval .add (v.reg 88) (v.reg 87))
      have next : z.reg 88=word b (p+1) := by
        change Bin.eval .add (s.reg 88) (s.reg 87)=_
        rw [ptr,one,wAdd]
      have save (j : Reg) (hj : j≠88) : z.reg j=s.reg j := State.put_ne _ _ hj
      have adv : Moves z js xs := Moves.keep A.2 ad.2 save
      obtain ⟨w,fr,k⟩ := ih adv ad.2 one next (by omega)
      change Lanes.Written (execute (stores js) z) p (x::xs) ∧
        Parser.Frame s (execute (stores js) z) p (js.length+1) ∧ _
      refine ⟨⟨?_,w⟩,?_,fun i hi => (k i hi).trans (save i hi)⟩
      · rw [fr _ (.inl (by rw [hp];omega))]
        change (s.write (s.reg 88) (s.reg j)).mem _=_
        rw [ptr,State.write_eq,A.1]
      · intro a ha
        rw [fr _ (by omega)]
        change (s.write (s.reg 88) (s.reg j)).mem a=_
        rw [ptr,State.write_ne]
        intro eq
        subst a
        omega

def pick : Bool → List Reg
  | false => [239,54,62,61,60,87,241,242,58,244,59,234,64,65,65,65]
  | true  => [240,54,62,61,60,87,57,242,247,248,66,234,64,250,138,63]

def prefixCode (q : ℕ) (side : Bool) : List Op :=
  [.lit 53 side.toNat,.alu .mul 53 53 140,.alu .add 53 43 53,
   .lit 87 1,.alu .sub 54 137 87,.alu .band 54 50 54,.alu .shr 55 50 138,
   .lit 56 q,.alu .mul 56 55 56,.alu .mul 57 50 242,.alu .add 57 246 57,
   .alu .add 58 243 56,.alu .add 59 245 56,.lit 65 0,.alu .add 66 249 56]

def sites : List Op :=
  [.lit 60 2,.alu .mul 60 60 139,.alu .add 60 53 60,
   .lit 61 3,.alu .mul 61 61 139,.alu .add 61 53 61,
   .lit 62 4,.alu .mul 62 62 139,.alu .add 62 53 62,
   .lit 63 5,.alu .mul 63 63 139,.alu .add 63 53 63,
   .lit 64 7,.alu .mul 64 64 139,.alu .add 64 53 64]

def target (side : Bool) : List Op :=
  [.lit 88 (beginAt side+32),.alu .add 88 92 88]

def commands (q : ℕ) (side : Bool) :=
  prefixCode q side ++ sites ++ target side

def pointer (line N j : ℕ) (side : Bool) := line+side.toNat*PanelLease.extent N j

end Suffix

open Suffix

def deck (q : ℕ) (side : Bool) := Cmd.seq (block (commands q side)) (block (stores (pick side)))

def warp (P : Engines e η g h) (perm : Bool → Equiv.Perm (Fin (cols r n)))
    (H line N j iota start : ℕ) (side : Bool) : Numeric.Warp :=
  let U := PanelLease.site (pointer line N j side) N j iota start (2^H)
  if side then Tall.Fixed.site U (ReverseMirror.Place.u P n) (ReverseMirror.Place.baseline P n)
    (VBank.addr P n true) q r H (start/2^H)
  else Numeric.location (VBank.Z P r n H perm) U q (2^H) g h (start/2^H) false

def survives (i : Reg) :=
  31 ≤ i.val ∧ i.val ≤ 52 ∨ 90 ≤ i.val ∧ i.val ≤ 92 ∨ 135 ≤ i.val


private theorem reg_keep (q : ℕ) (side : Bool) (s : State b)
    (j : Reg) (hj : survives j) :
    (execute (commands q side) s).reg j=s.reg j := by
  have hz : ∀ i : Reg, 53 ≤ i.val → i.val ≤ 88 → j≠i := by
    intro i hi le eq
    subst i
    unfold survives at hj
    omega
  apply Move.Preserves.value (block_exec _ _)
  simp only [commands,prefixCode,sites,target,List.cons_append,List.nil_append,block,Move.Preserves]
  repeat' first | exact True.intro | exact hz _ (by decide) (by decide) | constructor

private theorem slots (F0 : Fields P B s H perm)
    (mark : s.reg 92=word b addr) (left : s.reg 43=word b line)
    (slab : s.reg 139=word b (PanelLease.slab N j))
    (ext : s.reg 140=word b (PanelLease.extent N j))
    (L : s.reg 137=word b (2^H)) (height : s.reg 138=word b H)
    (io : s.reg 234=word b iota) (first : s.reg 50=word b start)
    (hb : 2^H≤b) (fit : start<2^b) (side : Bool) :
    let u := execute (commands q side) s
    Moves u (pick side) ((warp P perm H line N j iota start side).words
      (B.cache side).history.length) ∧
    u.reg 87=word b 1 ∧ u.reg 88=word b (addr+beginAt side+32) := by
  intro u
  let v := pointer line N j side
  let w := start/2^H
  have loc : u.reg 53 = word b v := by
    change Bin.eval .add (s.reg 43) (Bin.eval .mul (word b side.toNat) (s.reg 140))=_
    rw [left,ext,wMul,wAdd]
    rfl
  have div : u.reg 55 = word b w := by
    change Bin.eval .shr (s.reg 50) (s.reg 138)=_
    rw [first,height,ReverseV.quotient_word fit hb]
  have delta : u.reg 56=word b (w*q) := by
    change Bin.eval .mul (u.reg 55) (word b q)=_
    rw [div,wMul]
  have off : u.reg 54=word b (start%2^H) := by
    change Bin.eval .band (s.reg 50) (Bin.eval .sub (s.reg 137) (word b 1))=_
    rw [first,L,wSub (hb.trans_lt Nat.lt_two_pow_self) (Nat.two_pow_pos H),
      ReverseV.remain_word fit hb]
  have lo : u.reg 57=word b (ReverseMirror.Place.u P n+
      (w*2^H+start%2^H)*Start.leftStride q r) := by
    change Bin.eval .add (s.reg 246) (Bin.eval .mul (s.reg 50) (s.reg 242))=_
    rw [F0.u₁,F0.su₀,first,wMul,wAdd]
    rw [show w*2^H+start%2^H=start from Nat.div_add_mod' start (2^H)]
  have rp : u.reg 58=word b (Start.right (source g h r n) q r+w*q) := by
    change Bin.eval .add (s.reg 243) (u.reg 56)=_
    rw [F0.v₀,delta,wAdd]
  have zp : u.reg 59=word b (Start.address (source g h r n) q r (cols r n)+w*q) := by
    change Bin.eval .add (s.reg 245) (u.reg 56)=_
    rw [F0.base₀,delta,wAdd]
  have rb : u.reg 66=word b (ReverseMirror.Place.baseline P n+w*q) := by
    change Bin.eval .add (s.reg 249) (u.reg 56)=_
    rw [F0.base₁,delta,wAdd]
  have pos (k : ℕ) : Bin.eval .add (u.reg 53)
      (Bin.eval .mul (word b k) (s.reg 139))=word b (PanelLease.pos v N j k) := by
    rw [loc,slab,wMul,wAdd]
    rfl
  have tag : u.reg 88=word b (addr+beginAt side+32) := by
    change Bin.eval .add (s.reg 92) (word b (beginAt side+32))=_
    rw [mark,wAdd,Nat.add_assoc]
  refine ⟨?_,rfl,tag⟩
  cases side
  · exact ⟨F0.k₀,off,pos 4,pos 3,pos 2,rfl,F0.u₀,F0.su₀,rp,F0.sv₀,zp,io,pos 7,rfl,rfl,rfl,trivial⟩
  · exact ⟨F0.k₁,off,pos 4,pos 3,pos 2,rfl,lo,F0.su₀,F0.v₁,F0.su₁,rb,io,pos 7,F0.sv₁,height,pos 5,trivial⟩

theorem deck_exec (F0 : Fields P B s H perm)
    (mark : s.reg 92=word b addr) (left : s.reg 43=word b line)
    (slab : s.reg 139=word b (PanelLease.slab N j))
    (ext : s.reg 140=word b (PanelLease.extent N j))
    (L : s.reg 137=word b (2^H)) (height : s.reg 138=word b H)
    (io : s.reg 234=word b iota) (first : s.reg 50=word b start)
    (hb : 2^H≤b) (fit : start<2^b) (side : Bool) (room : addr+beginAt side+48<2^b) :
    ∃ t, Exec (deck q side) s 64 t ∧
      Lanes.Written t (addr+beginAt side+32) ((warp P perm H line N j iota start side).words
        (B.cache side).history.length) ∧
      Parser.Frame s t (addr+beginAt side+32) 16 ∧ ∀ i, survives i → t.reg i=s.reg i := by
  obtain ⟨moves,one,ptr⟩ := slots F0 mark left slab ext L height io first hb fit side
  have len : (pick side).length=16 := by cases side <;> rfl
  have span : (stores (pick side)).length=32 := by cases side <;> rfl
  obtain ⟨wr,fr,rg⟩ := stores_written moves (by cases side <;> simp only [pick,can] <;> decide)
    one ptr (by omega)
  rw [len] at fr
  have st := block_exec (stores (pick side)) (execute (commands q side) s)
  rw [span] at st
  have guard (i : Reg) (hi : survives i) : i≠88 := by
    rintro rfl
    exact (by unfold survives;decide : ¬survives 88) hi
  refine ⟨_,.seq (block_exec _ _) st,wr,?_,fun i hi => (rg _ (guard i hi)).trans (reg_keep q side s i hi)⟩
  exact fr

end WMI.Search.Build.Band.Clinic
