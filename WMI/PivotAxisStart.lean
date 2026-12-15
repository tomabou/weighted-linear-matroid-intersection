import WMI.PivotAxisSorted
import WMI.PivotAxisInit
import WMI.PivotAxisChoose

/-! # A complete physical scale entrance

The initial priority is constant on each side.  The ordinary columns
are in canonical order; the right basis slots still require the actual
sorted row directory, since these slots need not be in tag order.
-/
namespace WMI.PivotCache.Rebase.Register.Packet
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost WMI.Cost.Trace
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.PivotCache.Twin
open WMI.PivotCache.TwinDual WMI.PivotCache.Twin.OuterPins
variable {F : Type} [Field F] {b q r n g h d i k y H Q : ℕ} {s t v orig : State b}
  {e : F ≃ Fin q} {hb : 2^H ≤ b} {η : ℝ} {P : Engines e η g h}
  {a : Problem F r n} {ha : a.admissible d} {B : Book F r n} {m : Match a d (i+1)}

set_option maxHeartbeats 1600000
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.GX.Net.Physical.Book.Link

theorem Site.limit (D : Site P r n b H Q) : Seed.limit r n<2^b := by
  have low : Seed.limit r n≤SlotsInit.stop r n := Nat.le_add_right _ _
  have hi := D.area
  have fit := D.cell
  omega

theorem prices (D : Site P r n b H Q) (U : Supply P ha hb m s) (fr : Low s t r n) :
    Values m t ∧ ∀ j, KeyPair t m j := by
  have fit := Seed.space ha.1 D.limit
  have guard (z : Word b) (h : z.val<keybase r n) : t.mem z=s.mem z :=
    fr z (by simp only [Slots.base,keybase,First.layout] at *;omega)
  cases U with
  | first R =>
    have I := Boot.image ha R fit.2.2.2 (D.alph.trans Nat.lt_two_pow_self.le)
    exact ⟨data_keep (s:=s) ⟨fun j=>(I.weights j).1,fun j=>(I.weights j).2.1⟩
      D.limit guard,fun j=>KeyPair.kept (I.keys j) fit.1 fr⟩
  | next R _ _ =>
    exact ⟨data_keep (s:=s) ⟨fun j=>(R.weights j).1,fun j=>(R.weights j).2.1⟩
      D.limit guard,fun j=>KeyPair.kept (R.keys j) fit.1 fr⟩

theorem records (ha : a.admissible d) (K : ∀ j, KeyPair s m j) :
    Edit.Initial (Rebase.initial m) s (keybase r n) (fun _ => false) := by
  have tags := Rebase.aligned ha m
  have assoc := Edit.aligned_first r Solver.cover (inventory n r)
  intro j e he
  rw [List.getElem?_map] at he
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp he
  have id : Edit.recordId v.1 ((Rebase.initial m).p.tag v.2) = j := assoc.loc hv
  rw [tags.tags] at id
  have pair := K v.2
  rcases v with ⟨_|_,z⟩
  · change 2*Boot.idx z+0 = j at id
    rw [show keybase r n+4*j = keybase r n+8*Boot.idx z by omega]
    exact ⟨pair.1.price,pair.1.priority,pair.1.edited⟩
  · change 2*Boot.idx z+1 = j at id
    rw [show keybase r n+4*j = keybase r n+8*Boot.idx z+4 by omega]
    exact ⟨pair.2.price,pair.2.priority,pair.2.edited⟩



def startCode (P : Engines e η g h) (Q : ℕ) := Cmd.seq (select P Q) (config P Q)
def startCost (P : Engines e η g h) (r n d H Q : ℕ) :=
  charge P r n d H Q + configFee P r n Q

theorem ordered (D : Site P r n b H Q) (U : Supply P ha hb m s)
    (head : Detect.Head s r n d) (ctr : (s.reg 190).val=i)
    (text : (Cold.Meta.code q g h (PlaceFixed.edge P)).span<2^b) :
    ∃ t k, Exec (startCode P Q) s k t ∧ k≤startCost P r n d H Q ∧
      SortedStep.Ordered P s H hb (Rebase.initial m) (book m) (ident r n) t := by
  obtain ⟨v,k,A,paid,V,keep,save⟩ := select_exec D U head ctr
  have empty : (book m).Empty := fun _ => rfl
  obtain ⟨t,l,E,fee,T,HD,HL,fr⟩ := init V empty D.height D.power D.lanes D.width D.cell text
  have guard := high_limit r n
  unfold high at guard
  have low : Seed.limit r n≤SlotsInit.stop r n := Nat.le_add_right _ _
  obtain ⟨values,key⟩ := prices D U
    (t:=t) (fun x hx=>(fr x (.inl (by omega))).trans (keep x hx))
  refine ⟨t,_,.seq A E,Nat.add_le_add paid fee,⟨T,empty,Rebase.aligned ha m,values,
    Stamp.begin U.active ha.1,⟨_,records ha key⟩,?_,?_,
    save.move (fun x a _=>fr x (.inr a)) D.cell,HD,HL⟩⟩
  · change 1≤2*Seed.cols r n
    have h := ha.1
    unfold Seed.cols;omega
  · intro x j k jk
    exact Or.inr ⟨rfl,jk⟩

def make (P : Engines e η g h) (Q : ℕ) :=
  Cmd.seq (startCode P Q) (StepTranspose.BasisInstall.Boot.fixed P)
def makeCost (P : Engines e η g h) (r n d H Q : ℕ) :=
  startCost P r n d H Q + StepTranspose.BasisInstall.Boot.fixedFee P H r n

theorem make_exec [DecidableEq F] (D : Site P r n b H Q) (U : Supply P ha hb m s)
    (head : Detect.Head s r n d) (ctr : (s.reg 190).val=i)
    (text : (Cold.Meta.code q g h (PlaceFixed.edge P)).span<2^b) :
    ∃ t k, Exec (make P Q) s k t ∧ k≤makeCost P r n d H Q ∧
      Axis.Primed (Axis.plain P m b H) s hb (Rebase.initial m) (book m) (ident r n) t := by
  obtain ⟨v,k,X,paid,V⟩ := ordered D U head ctr text
  obtain ⟨t,l,Y,fee,T,_⟩ := Axis.prime V ha D.wide D.lanes
  exact ⟨t,_,.seq X Y,Nat.add_le_add paid fee,T⟩

end WMI.PivotCache.Rebase.Register.Packet
