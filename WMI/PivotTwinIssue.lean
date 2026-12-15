import WMI.PivotTwinPlan
import WMI.PivotCapacityCounter
import WMI.SearchStackMoves

/-!
# Issuing actual queue records to the two packed banks

The root-to-terminal queue has four words per row: the left basic/free
slot pair, then the right basic/free slot pair. Reading uses r163 and
the two inverse anchors prepared by the parser; r141 and r170 retain
the new cursor and parser status across all numerical instructions.
-/
namespace WMI.PivotCache.Twin
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.GX
variable {F : Type} [Field F] {b q r n g h u a k : ℕ} {s t v : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η : ℝ}
  {B T : Book F r n} {x : Bool} {P : Engines e η g h}

structure Pins (s : State b) (r n u a : ℕ) : Prop where
  rows : s.reg 102 = word b r
  base : s.reg 163 = word b u
  count : s.reg 165 = word b a
  left : s.reg 178 = word b (SlotsInit.inv false r n)
  right : s.reg 179 = word b (SlotsInit.inv true r n)

def Guarded (s t : State b) : Prop :=
  t.reg 141 = s.reg 141 ∧ t.reg 170 = s.reg 170

theorem Guarded.trans (A : Guarded s t) (C : Guarded t v) : Guarded s v :=
  ⟨C.1.trans A.1,C.2.trans A.2⟩

theorem Pins.controls (K : Pins s r n u a) (h : Controls s t) :
    Pins t r n u a ∧ Guarded s t :=
  ⟨⟨(h 102 (by decide)).trans K.rows,(h 163 (by decide)).trans K.base,
    (h 165 (by decide)).trans K.count,(h 178 (by decide)).trans K.left,
    (h 179 (by decide)).trans K.right⟩,
    h 141 (by decide),h 170 (by decide)⟩

def loadSlots (x : Bool) : List Op :=
  [.lit 92 1,.load 92 92,.alu .add 92 92 102,.alu .add 92 92 102,
   .mov 101 (if x then 179 else 178),.alu .sub 100 101 92,
   .lit 92 (if x then 2 else 0),.alu .add 92 163 92,.load 103 92,
   .lit 93 1,.alu .add 92 92 93,.load 104 92]

def PairAt (s : State b) (u : ℕ) (x : Bool) (i : Fin r) (j : Fin (n+r)) :=
  let p := u + (if x then 2 else 0)
  s.mem (word b p) = word b i.val ∧ s.mem (word b (p+1)) = word b j.val

theorem Pins.load {i : Fin r} {j : Fin (n+r)}
    (K : Pins s r n u a) (H : Present e B s hb g h) (inp : PairAt s u x i j) :
    let t := execute (loadSlots x) s
    Exec (block (loadSlots x)) s 12 t ∧ t.mem = s.mem ∧ Pins t r n u a ∧ Guarded s t ∧
    Labels.Args t (SlotsInit.index x r n) (SlotsInit.inv x r n) i j := by
  have inv : s.reg (if x then 179 else 178) = word b (SlotsInit.inv x r n) := by
    cases x
    · exact K.left
    · exact K.right
  have fit : SlotsInit.inv x r n < 2^b := by
    have hi := (H.image x).bound.hi
    have hr := H.space.pos
    omega
  have sub : Bin.eval .sub (s.reg (if x then 179 else 178))
      (Bin.eval .add (Bin.eval .add (s.mem (word b 1)) (s.reg 102)) (s.reg 102)) =
      word b (SlotsInit.index x r n) := by
    have hd : s.mem (word b 1) = word b n := H.cols
    rw [inv,K.rows,hd,wAdd,wAdd,show n+r+r = Seed.cols r n by unfold Seed.cols;omega,
      wSub fit (Nat.le_add_left _ _)]
    unfold SlotsInit.inv;rw [Nat.add_sub_cancel]
  have get₀ : s.mem (Bin.eval .add (s.reg 163) (word b (if x then 2 else 0))) = word b i.val := by
    rw [K.base,wAdd];exact inp.1
  have get₁ : s.mem (Bin.eval .add (Bin.eval .add (s.reg 163)
      (word b (if x then 2 else 0))) (word b 1)) = word b j.val := by
    rw [K.base,wAdd,wAdd];exact inp.2
  cases x <;> exact ⟨block_exec _ _,rfl,⟨K.rows,K.base,K.count,K.left,K.right⟩,
    ⟨rfl,rfl⟩,sub,inv,K.rows,get₀,get₁⟩

def bump : List Op := [.lit 92 4,.alu .add 163 163 92,.alu .sub 165 165 92]

theorem Pins.bump (K : Pins s r n u (4*(k+1))) (fit : 4*(k+1)<2^b) :
    let t := execute Twin.bump s
    Exec (block Twin.bump) s 3 t ∧ t.mem = s.mem ∧ Pins t r n (u+4) (4*k) ∧ Guarded s t := by
  refine ⟨block_exec _ _,rfl,⟨K.rows,?_,?_,K.left,K.right⟩,rfl,rfl⟩
  · change Bin.eval .add (s.reg 163) (word b 4) = _
    rw [K.base,wAdd]
  · change Bin.eval .sub (s.reg 165) (word b 4) = _
    rw [K.count,wSub fit (by omega),show 4*(k+1)-4=4*k by omega]

structure Band (P : Engines e η g h) (b r n u a : ℕ) : Prop where
  lo : P.stop r n ≤ u
  fit : u+a < 2^b

theorem Band.next (G : Band P b r n u (4*(k+1))) :
    Band P b r n (u+4) (4*k) := by
  obtain ⟨lo,fit⟩ := G
  exact ⟨by omega,by omega⟩

theorem Band.frame {z : ℕ} (G : Band P b r n u a) (M : Saved P s t r n)
    (lo : u ≤ z) (hi : z < u+a) : t.mem (word b z) = s.mem (word b z) := by
  apply M
  refine Or.inr (Or.inr ?_)
  rw [word_exact (hi.trans G.fit)]
  exact G.lo.trans lo

variable {L R : Type} {σ : L ≃ Fin (n+r)} {τ : R ≃ Fin (n+r)}
  {ms : List (Table.Move (Fin r) L)} {ns : List (Table.Move R (Fin r))}

theorem Band.queue (G : Band P b r n u (4*ms.length)) (M : Saved P s t r n)
    (Q : Search.Parser.Queue s σ τ u ms ns) :
    Search.Parser.Queue t σ τ u ms ns := by
  induction ms generalizing u ns with
  | nil => cases ns <;> exact Q
  | cons x xs ih =>
    cases ns with
    | nil => exact Q
    | cons y ys =>
      rw [List.length_cons] at G
      obtain ⟨⟨a,d,e,f⟩,tail⟩ := Q
      refine ⟨⟨?_,?_,?_,?_⟩,ih G.next tail⟩
      all_goals rwa [G.frame M (by omega) (by omega)]

def Engines.issue (P : Engines e η g h) (x : Bool) :=
  Cmd.seq (block (loadSlots x)) (P.change x)

theorem Present.issue {i : Fin r} {j : Fin (n+r)}
    (H : Present e B s hb g h) (width : P.Fits n b)
    (sl : B.slack) (K : Pins s r n u a) (inp : PairAt s u x i j) :
    ∃ t k, Exec (P.issue x) s (12+(B.ticks q g h x j+k)) t ∧
      Present e (B.advance x i j) t hb g h ∧
      Saved P s t r n ∧ Pins t r n u a ∧ Guarded s t ∧
      Price P x r n ((B.cache x).history.length+1) k ∧ (B.advance x i j).slack := by
  obtain ⟨step,mem,pin,keep,args⟩ := K.load H inp
  obtain ⟨t,k,he,U,sa,ctrl,cost,lt⟩ := (H.mem mem).paid width sl args
  obtain ⟨kt,kt'⟩ := pin.controls ctrl
  exact ⟨t,k,.seq step he,U,fun z hz => (sa z hz).trans (congrFun mem z),kt,
    keep.trans kt',cost,lt⟩

end WMI.PivotCache.Twin
