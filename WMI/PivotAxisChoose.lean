import WMI.PivotAxisCanon
import WMI.PivotRebaseDetect

/-! # The same numerical command for cold and later scales

The three outer registers are parked before inspecting the unchanged
dummy objective.  Both branches reestablish an unpermuted live cache.
-/
namespace WMI.PivotCache.Rebase.Register.Packet
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost WMI.Cost.Trace
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.PivotCache.Twin
open WMI.PivotCache.TwinDual WMI.PivotCache.Twin.OuterPins
variable {F : Type} [Field F] {b q r n g h d i k y H Q : ℕ} {s t v orig : State b}
  {e : F ≃ Fin q} {hb : 2^H ≤ b} {η : ℝ} {P : Engines e η g h}
  {a : Problem F r n} {ha : a.admissible d} {B : Book F r n} {m : Match a d (i+1)}

set_option maxHeartbeats 1600000

structure Site (P : Engines e η g h) (r n b H Q : ℕ) : Prop where
  space : Place P r n H b
  width : 1<b
  alph : q≤b
  left : Depth e g n b
  right : Depth e h n b
  wide : ptr (SortedStep.slot P+3) n<2^b
  height : H=depth r n Q
  lanes : 2^H≤n+2
  power : r^(3*(Q+4))<2^b

theorem Site.cell (D : Site P r n b H Q) : P.cell n<2^b := by
  have o := D.space.old
  have F := SortedStep.wide P n (o.pos.trans_le o.rank) D.wide
  have E := SortedStep.headroom P n
  omega

theorem Site.area (D : Site P r n b H Q) : SlotsInit.stop r n+4≤P.cell n :=
  (Nat.add_le_add_right D.space.slots_low 4).trans
    (PlaceFixed.stops_before_spill P D.space.old D.lanes (ident r n))

def resumeCode (P : Engines e η g h) (Q : ℕ) :=
  Cmd.seq (back P Q) (Rebase.pair e g h)

theorem current_exec {l : ℕ} {m : Match a d l}
    (D : Site P r n b H Q) (old : Returned P hb m s)
    (rows : s.mem (word b 0)=word b r) (cols : Header s n)
    (before : ∀ z : Word b, z.val<P.cell n-2 → v.mem z=s.mem z) :
    ∃ t k, Exec (resumeCode P Q) v k t ∧ k≤backFee P H r n Q+Rebase.cost q g h*(r*n) ∧
      Base P (book m) t hb ∧ Low v t r n ∧
      ∀ x : Word b, P.cell n-2≤x.val → x.val≤P.cell n → t.mem x=v.mem x := by
  have low := high_limit r n
  unfold high at low
  have stop' : limit r n≤SlotsInit.stop r n := Nat.le_add_right _ _
  have head := SortedStep.headroom P n
  cases old with
  | @last previous perm B orig w _ rd done _ frame =>
    obtain ⟨u,full,A,linked⟩ := done.exit
    have U := recover (Cold.Primal.ofPresent A.packed) rows cols frame
    have M := U.room
    have lo : stop (PlaceFixed.layout P r n H perm) q H+4≤P.cell n :=
      PlaceFixed.stops_before_spill P M.old D.lanes perm
    have V := U.keep (t:=v) (fun x hx=>before x (lt_of_lt_of_le
      (hx.trans_le ((M.scanOrder false).trans (M.revStop false))) (by omega)))
    obtain ⟨z,k,run,fee,Z,fr⟩ := back_exec V A.empty D.lanes D.wide D.width D.height D.power
    obtain ⟨t,a,finish,paid,T,save⟩ :=
      transition full Z A.map A.empty D.lanes D.alph D.width D.cell
    rw [linked]
    refine ⟨t,_,.seq run finish,Nat.add_le_add fee paid,T,?_,?_⟩
    · intro x hx;exact (save _ (.inl (by omega))).trans (fr _ (.inl (by omega)))
    · intro x x₁ x₂;exact (save _ (.inr x₁)).trans (fr _ (.inr ⟨x₁,by omega⟩))

def select (P : Engines e η g h) (Q : ℕ) :=
  Cmd.seq (OuterPins.save P.reserve) (.seq (Detect.code P.reserve)
    (.branch 188 (bootCode e g h Q) (resumeCode P Q)))

def charge (P : Engines e η g h) (r n d H Q : ℕ) :=
  P.reserve+11 + (Detect.steps r n d P.reserve + (2+setupRate q g h Q*(r*n)+
    backFee P H r n Q+Rebase.cost q g h*(r*n)))

theorem index_le (U : Supply P ha hb m s) : i≤(First.top r n d).log2 := by
  cases U with
  | first => exact le_rfl
  | next _ _ later => exact later.le

theorem select_exec (D : Site P r n b H Q) (U : Supply P ha hb m s)
    (head : Detect.Head s r n d) (ctr : (s.reg 190).val=i) :
    ∃ t k, Exec (select P Q) s k t ∧ k≤charge P r n d H Q ∧ Base P (book m) t hb ∧
      Low s t r n ∧ Image s t (P.cell n) := by
  have i₀ := index_le U
  have low := high_limit r n
  unfold high at low
  have mid : limit r n≤SlotsInit.stop r n := Nat.le_add_right _ _
  have lim := D.area
  have cell := D.cell
  have area : Slots.base r n+10*r<2^b := by omega
  obtain ⟨w,A,pins,keep,_⟩ := save_exec (j:=P.reserve) head.cols (show 2≤P.cell n by omega) cell
  change Image s w (P.cell n) at pins
  change Frame s w (P.cell n) at keep
  have hold : Spill.Parked w P.reserve n (word b i) := pins.1.trans (by rw [←ctr,word_round])
  have early : Low s w r n := fun z z₀=>keep z (.inl (by omega))
  obtain ⟨v,E,mem,bit⟩ := Detect.check (head.keep early ha.1 area) D.width hold i₀
  have a : Low s v r n := fun x hx=>(congrFun mem x).trans (early x hx)
  have J := pins.move (v:=v) (fun x _ _=>congrFun mem x) cell
  unfold charge
  cases U with
  | first raw =>
    have raw' := Search.SeedRAM.ColdStart.retain raw area a
    obtain ⟨t,k,run,fee,W,save⟩ :=
      warmup ha raw' D.left D.right D.space hb D.lanes D.cell D.power D.height
    have ok : v.reg 188≠word b 0 := by
      rw [bit,ite_eq_left rfl]
      exact wNonzero (D.width.trans Nat.lt_two_pow_self) Nat.one_pos
    have cand : Slots.base r n+10*r≤first r n := by unfold first;omega
    exact ⟨t,_,.seq A (.seq E (.yes ok run)),by omega,W,
      fun x hx=>(save x (.inl (hx.trans_le cand))).trans (a x hx),
      J.move (fun x y _=>save x (.inr y)) cell⟩
  | next fresh old later =>
    have no : v.reg 188=word b 0 := by rw [bit,ite_eq_right (Ne.symm (ne_of_lt later))]
    obtain ⟨t,k,run,fee,W,lo,hi⟩ :=
      current_exec (v:=v) D old head.rows head.cols
        (fun z h=>(congrFun mem z).trans (keep z (.inl h)))
    exact ⟨t,_,.seq A (.seq E (.no no run)),by omega,W,
      fun x hx=>(lo x hx).trans (a x hx),J.move hi cell⟩

end WMI.PivotCache.Rebase.Register.Packet
