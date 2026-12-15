import WMI.PivotTwinDualChange
import WMI.PivotReverseEagerBill

/-! Actual pointer and slot loads for each chronological two-bank queue word. -/
namespace WMI.PivotCache.TwinDual
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side Book Pins PairAt Guarded)
variable {F : Type} [Field F] {b q r n H g h u a d : ℕ}
  {s t : State b} {e : F ≃ Fin q} {B : Book F r n} {η : ℝ}
  {P : Engines e η g h} {hb : 2^H≤b} {Z : Layout r n} {x : Bool}
  {i : Fin r} {j : Fin (n+r)}

def keysBoot (x : Bool) : List Op :=
  [.lit 96 (if x then 2 else 0),.alu .add 96 90 96,.load 99 96,
   .lit 93 1,.alu .add 96 96 93,.load 211 96]
def keysCode (d : ℕ) (x : Bool) :=
  Cmd.seq (block (Bank.position d)) (block (keysBoot x))

theorem keys_exec (I : Present P Z B s H hb) (addr : Z.keys=Bank.ptr d n) :
    ∃ t, Exec (keysCode d x) s (d+12) t ∧ t.mem=s.mem ∧
      t.reg 99=word b (Z.data x).map ∧ t.reg 211=word b (Z.data x).headerAddr ∧ Bank.Controls s t := by
  obtain ⟨pos,mem,regs⟩ := Bank.position_exec d I.cols
  let v := execute (Bank.position d) s
  let t := execute (keysBoot x) v
  have a : v.reg 90=word b Z.keys := by rw [addr]; exact pos.2
  have init : Bin.eval .add (v.reg 90) (word b (if x then 2 else 0))=word b (Z.keys+(if x then 2 else 0)) := by
    rw [a,wAdd]
  have ptr₀ : t.reg 99=word b (Z.data x).map := by
    change v.mem (Bin.eval .add (v.reg 90) (word b (if x then 2 else 0)))=_
    rw [init,mem]
    exact (I.keys x).1
  have ptr₁ : t.reg 211=word b (Z.data x).headerAddr := by
    change v.mem (Bin.eval .add (Bin.eval .add (v.reg 90) (word b (if x then 2 else 0))) (word b 1))=_
    rw [init,wAdd,mem]
    exact (I.keys x).2
  have run : Exec (keysCode d x) s (d+12) t := by
    rw [show d+12=(d+6)+6 by omega,← Bank.position_length d]
    exact .seq (block_exec _ _) (block_exec _ _)
  refine ⟨t,run,mem,ptr₀,ptr₁,?_⟩
  intro z hz
  have safe : z≠89 ∧ z≠90 ∧ z≠185 ∧ z≠203 := by
    simp only [Bank.Control,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with h|h|h|h|h|h|h|h|h|h|h <;> subst z <;> decide
  have carry : Rows.saves z (block (keysBoot x))=true := by
    simp only [Bank.Control,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with h|h|h|h|h|h|h|h|h|h|h <;> subst z <;> cases x <;> decide
  exact (Rows.saved (block_exec (keysBoot x) v) z carry).trans
    (regs z safe.1 safe.2.1 safe.2.2.1 safe.2.2.2)

theorem present_mem (I : Present P Z B s H hb) (mem : t.mem=s.mem) : Present P Z B t H hb :=
  ⟨I.room,(congrFun mem _).trans I.rows,(congrFun mem _).trans I.cols,
    fun x => ⟨(congrFun mem _).trans (I.keys x).1,(congrFun mem _).trans (I.keys x).2⟩,
    fun x => I.room.one_mem (I.one x) (fun a _ => congrFun mem a)⟩

theorem slots_exec (K : Pins s r n u a) (I : Present P Z B s H hb) (inp : PairAt s u x i j) :
    let t := execute (Twin.loadSlots x) s
    Exec (block (Twin.loadSlots x)) s 12 t ∧ t.mem=s.mem ∧ Pins t r n u a ∧ Guarded s t ∧
      Labels.Args t (SlotsInit.index x r n) (SlotsInit.inv x r n) i j := by
  have inv : s.reg (if x then 179 else 178)=word b (SlotsInit.inv x r n) := by
    cases x
    · exact K.left
    · exact K.right
  have fit : SlotsInit.inv x r n<2^b := by
    have hi := (I.one x).labels.bound.hi
    have hr := I.room.old.pos
    omega
  have sub : Bin.eval .sub (s.reg (if x then 179 else 178)) (Bin.eval .add
      (Bin.eval .add (s.mem (word b 1)) (s.reg 102)) (s.reg 102))=word b (SlotsInit.index x r n) := by
    have hdr : s.mem (word b 1)=word b n := I.cols
    rw [inv,K.rows,hdr,wAdd,wAdd,show n+r+r=Seed.cols r n by unfold Seed.cols;omega,
      wSub fit (Nat.le_add_left _ _)]
    unfold SlotsInit.inv
    rw [Nat.add_sub_cancel]
  have get₀ : s.mem (Bin.eval .add (s.reg 163) (word b (if x then 2 else 0)))=word b i.val := by
    rw [K.base,wAdd];exact inp.1
  have get₁ : s.mem (Bin.eval .add (Bin.eval .add (s.reg 163) (word b (if x then 2 else 0)))
      (word b 1))=word b j.val := by
    rw [K.base,wAdd,wAdd];exact inp.2
  cases x <;> exact ⟨block_exec _ _,rfl,⟨K.rows,K.base,K.count,K.left,K.right⟩,⟨rfl,rfl⟩,sub,inv,K.rows,get₀,get₁⟩

def issue (P : Engines e η g h) (d : ℕ) (x : Bool) :=
  Cmd.seq (keysCode d x) (.seq (block (Twin.loadSlots x)) (moveCmd P x))

theorem issue_exec (I : Present P Z B s H hb) (width : P.Fits n b) (sl : B.slack)
    (K : Pins s r n u a) (addr : Z.keys=Bank.ptr d n) (cell : PairAt s u x i j)
    (text : (issue P d x).span<2^b) :
    ∃ t k, Exec (issue P d x) s (d+24+(changeBill P Z H x B j+k)) t ∧
      ReverseEager.Receipt q (side g h x) r (cols r n) H (B.cache x).history.length (P.D x) η k ∧
      Present P Z (B.advance x i j) t H hb ∧ (B.advance x i j).slack ∧
      Protected P Z H x s t ∧ Pins t r n u a ∧ Guarded s t := by
  obtain ⟨v,keys,mem,ptr,metaPtr,controls⟩ := keys_exec (x:=x) I addr
  obtain ⟨Kv,Uv⟩ := K.controls controls
  let w := execute (Twin.loadSlots x) v
  have I' := present_mem I mem
  have cell' : PairAt v u x i j := by unfold PairAt at *;rw [mem];exact cell
  obtain ⟨loaded,mw,Kw,Uw,ports⟩ := slots_exec Kv I' cell'
  have mw' : w.mem=s.mem := mw.trans mem
  have p99 : w.reg 99=word b (Z.data x).map := by cases x <;> exact ptr
  have p211 : w.reg 211=word b (Z.data x).headerAddr := by cases x <;> exact metaPtr
  have span := text
  simp only [issue,Cmd.span] at span
  obtain ⟨t,k,R,price,V,sl',fr,ctr⟩ := change_exec (present_mem I mw') width sl ports p99 p211 (by omega)
  have go : Exec (issue P d x) s (d+24+(changeBill P Z H x B j+k)) t := by
    rw [show d+24+(changeBill P Z H x B j+k)=(d+12)+(12+(changeBill P Z H x B j+k)) by omega]
    exact .seq keys (.seq loaded R)
  obtain ⟨Kt,Ut⟩ := Kw.controls ctr
  exact ⟨t,k,go,price,V,sl',fun a hs₀ hs₁ hs₂ => (fr a hs₀ hs₁ hs₂).trans (congrFun mw' a),
    Kt,(Uv.trans Uw).trans Ut⟩

def Saved (_P : Engines e η g h) (Z : Layout r n) (H : ℕ) (s t : State b) : Prop :=
  ∀ a : Word b, a.val<Seed.limit r n ∨
    (SlotsInit.stop r n≤a.val ∧ a.val<start g h n false) ∨ stop Z q H≤a.val → t.mem a=s.mem a

theorem protects_saved (R : Room P Z H b) (p : Protected P Z H x s t) : Saved P Z H s t := by
  intro a ha
  rcases ha with h|⟨l,h⟩|h
  · have hs := (SlotsInit.bounds x r n).1
    have k := R.old.low x
    have l := R.old.low false
    have j := R.prior x
    have bh : Seed.limit r n≤SlotsInit.stop r n := hs.trans (by have := (SlotsInit.bounds x r n).2;omega)
    exact p a (Or.inl (h.trans_le hs)) (Or.inl (h.trans_le (bh.trans k)))
      (Or.inl (h.trans_le ((bh.trans l).trans j)))
  · exact protected_meta R p a l h
  · exact protected_high R p a h

theorem Saved.trans {v : State b} (p : Saved P Z H s t) (q' : Saved P Z H t v) : Saved P Z H s v :=
  fun a h => (q' a h).trans (p a h)

end WMI.PivotCache.TwinDual
