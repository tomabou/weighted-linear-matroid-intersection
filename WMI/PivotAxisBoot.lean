import WMI.PivotAxisFrame
import WMI.PivotRegisterInstall

/-! # Boot the physical basis mirror before loading the epoch header. -/
namespace WMI.PivotCache.Rebase.Register
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

open WMI.PivotCache.Twin.OuterPins WMI.Search.Cut Finset
variable [DecidableEq F] {orig : State b} {C : Calls} {K R : ℝ} {G : Directory P m b H}
  {perm : Shift r n} {xs : List (Solver.Phase m × ℕ × List Event)} {τ : List Cost.Entry}


namespace Axis
variable {θ : Equiv.Perm (Fin r)}
set_option maxHeartbeats 1600000

def visible (G : Directory P m b H) :=
  ∀ {perm u} {before after : Word b → Word b},
    G.ok (VBank.Z P r n H perm) u before →
    (∀ x : Word b, ReverseMirror.Place.top P n≤x.val → x.val<P.cell n-2 → after x=before x) →
    G.ok (VBank.Z P r n H perm) u after

def plain (P : Engines e η g h) (m : Match A d (i+1)) (b H : ℕ) : Directory P m b H :=
  ⟨fun _ _ _ => True,fun _ _ => trivial,fun _ _ => trivial⟩

theorem accessible (P : Engines e η g h) (m : Match A d (i+1)) (b H : ℕ) :
    visible (plain P m b H) := fun _ _ => trivial

def arm (P : Engines e η g h) := Cmd.seq (Cold.Enter.code P) (ReverseMirror.Place.boot P)

theorem armed {mode : Mode} (D : Primed G orig hb u B perm s) (dim : Cap P r n H b y)
    (data : StateIn s r n u.state.deficit 0 u.q.top (P.cell n) mode)
    (none : mode≠.win) (text : (ReverseMirror.Place.boot P).span<2^b) :
    ∃ w k, Exec (arm P) s k w ∧ k+1≤dualCost P r n H+ReverseMirror.Place.bootFee P r n H ∧
      Aligned P u B w hb perm ∧ Present P (VBank.Z P r n H perm) B w H hb ∧
      StateIn w r n u.state.deficit 0 u.q.top (P.cell n) mode ∧
      ∀ a : Word b, a.val<SlotsInit.stop r n ∨ ReverseMirror.Place.top P n≤a.val →
        w.mem a=s.mem a := by
  let Z := VBank.Z P r n H perm
  have above := dim.fit
  have array := dim.array
  have fit : P.cell n<2^b := by omega
  have F := D.base
  obtain ⟨θ,maps,ord⟩ := D.fresh
  obtain ⟨v,k,run,_,paid,I,fr,_⟩ := Cold.Enter.exec F.bare F.empty F.lanes F.depth dim.text
  have M := ReverseMirror.Place.preserve_maps (t:=v) maps I.room dim.lanes fit.le
    (fun a h _ => fr a (.inr h))
  obtain ⟨w,l,go,_,time,W,_,keep⟩ := ReverseMirror.Place.boot_exec (VBank.initial I F.empty)
    F.empty M dim.lanes fit.le text
  have low : SlotsInit.stop r n≤stop Z q H := I.room.slots_low
  have top := ReverseMirror.Place.top_cell P I.room.old
  have bot : stop Z q H≤ReverseMirror.Place.start P n :=
    ReverseMirror.Place.reverse_before I.room dim.lanes
  have save (a : Word b) (h : a.val<SlotsInit.stop r n ∨ ReverseMirror.Place.top P n≤a.val) :
      w.mem a=s.mem a := by
    have st : ReverseMirror.Place.start P n≤ReverseMirror.Place.top P n := by
      unfold ReverseMirror.Place.start ReverseMirror.Place.top PlaceFixed.slabBase;omega
    apply Eq.trans (keep a (h.imp_left (fun h =>
      h.trans_le (low.trans (bot.trans (Nat.le_add_right _ _))))))
    exact fr a (h.imp_right (fun ha => bot.trans (st.trans ha)))
  refine ⟨w,_,.seq run go,?_,⟨θ,W,ord⟩,W.primal.axes,?_,save⟩
  · unfold dualCost;omega
  · refine ⟨W.primal.axes.rows,W.primal.axes.cols,?_⟩
    cases mode with
    | boot => exact data.values
    | win => exact (none rfl).elim
    | miss =>
      have hw := word_exact (b:=b) (show P.cell n+4<2^b by omega)
      simp only
      rw [save _ (.inr (by omega))]
      simpa only using data.values

def activate (P : Engines e η g h) (y j : ℕ) (mode : Mode) :=
  Cmd.seq (arm P) (fresh P.reserve y j mode)
def activateFee (P : Engines e η g h) (r n H y j : ℕ) (mode : Mode) :=
  Register.activateFee P r n H y j mode + ReverseMirror.Place.bootFee P r n H

theorem activated {mode : Mode} (ha : A.admissible d) (dim : Cap P r n H b y)
    (vis : visible G) (text : (ReverseMirror.Place.boot P).span<2^b)
    (D : Primed G orig hb u B perm s) (counter : orig.reg 190=word b i)
    (U : Stamp u) (mask : u.q.mask=u.p.freshMask u.q.labels) (cut : u.q.cut=0)
    (data : StateIn s r n u.state.deficit 0 u.q.top (P.cell n) mode)
    (none : mode≠.win) (j : ℕ) :
    ∃ t k, Exec (activate P y j mode) s k t ∧
      k+1≤activateFee P r n H y j mode ∧
      Live G orig (PlaceFixed.layout P r n H perm) hb y j u B t ∧ Aligned P u B t hb perm ∧
      ∀ x : Word b, x.val<SlotsInit.stop r n → t.mem x=s.mem x := by
  let Z := PlaceFixed.layout P r n H perm
  have F := D.base
  obtain ⟨v,k,run,paid,L,I,V,fr⟩ := armed D dim data none text
  have top := ReverseMirror.Place.top_cell P I.room.old
  have gap : stop Z q H+2≤P.cell n := by
    have t := PlaceFixed.stops_before_spill P F.bare.room.old dim.lanes perm
    change stop Z q H+4≤P.cell n at t
    omega
  have bot : SlotsInit.stop r n ≤ stop Z q H := I.room.slots_low
  have above := dim.fit
  have array := dim.array
  have fit : P.cell n<2^b := by omega
  have E : Place P Z H b y := ⟨by omega,array,above⟩
  have digit : Twin.Spill.Parked v P.reserve n (word b i) := by
    change v.mem (word b (P.cell n))=_
    rw [fr _ (.inr (show ReverseMirror.Place.top P n≤_ by rw [word_exact fit];omega)),F.pins.1,counter]
  have lt : Seed.limit r n ≤ SlotsInit.stop r n := Nat.le_add_right _ _
  obtain ⟨f,keys⟩ := F.keys
  have K := keep_initial (t:=v) U keys (E.low I) (fun x hx => fr x (.inl (hx.trans_le lt)))
  obtain ⟨t,post,A,keep⟩ := reset ha E I (Twin.Book.clean F.empty) F.aligned U K digit mask cut V j
  have low (x : Word b) (h : x.val<SlotsInit.stop r n) : t.mem x=s.mem x :=
    (keep x (.inl (by omega))).trans (fr _ (.inl h))
  have stable (x : Word b) (h : ReverseMirror.Place.top P n≤x.val) (upper : x.val≤P.cell n) : t.mem x=s.mem x :=
    (keep x (.inl (by omega))).trans (fr _ (.inr h))
  have key := tape_low r n
  refine ⟨t,_,.seq run post,?_,⟨A, data_keep F.values (E.low I) (fun x hx => low x (by omega)),
    F.pins.move (fun x l h => stable x (by omega) h) fit,PlaceFixed.key_slot P perm,gap,
    vis F.directory (fun x l h => stable x l (by omega))⟩,?_,low⟩
  · unfold activateFee Register.activateFee;omega
  · obtain ⟨θ,M,ord⟩ := L.body
    exact ⟨θ,ReverseMirror.Place.carry M (Twin.Book.clean F.empty) dim.lanes fit.le A.packed
      (fun a l h => keep a (.inl (by omega))),ord⟩

theorem install (ha : A.admissible d) (active : Active m) (dim : Cap P r n H b y)
    (vis : visible G) (text : (ReverseMirror.Place.boot P).span<2^b)
    (D : Primed G orig hb (initial m) B perm s) (counter : orig.reg 190=word b i) (j : ℕ) :
    ∃ t k, Exec (activate P y j .boot) s k t ∧
      k+1≤activateFee P r n H y j .boot ∧
      Live G orig (PlaceFixed.layout P r n H perm) hb y j (initial m) B t ∧ Aligned P (initial m) B t hb perm ∧
      ∀ x : Word b, x.val<SlotsInit.stop r n → t.mem x=s.mem x :=
  activated (mode:=.boot) ha dim vis text D counter (Stamp.begin active ha.1) rfl rfl
    ⟨D.base.bare.rows,D.base.bare.cols,(round m).initial_deficit,rfl,rfl⟩ (by intro h;cases h) j

theorem again (ha : A.admissible d) (dim : Cap P r n H b y)
    (vis : visible G) (text : (ReverseMirror.Place.boot P).span<2^b)
    (D : Primed G orig hb z B perm s) (counter : orig.reg 190=word b i)
    (U : Stamp u) (cut : u.q.cut=0) (step : u.Restart z cap es)
    (old : s.mem (word b (P.cell n+4))=word b u.state.deficit) (j : ℕ) :
    ∃ t k, Exec (activate P y j .miss) s k t ∧
      k+1≤activateFee P r n H y j .miss ∧
      Live G orig (PlaceFixed.layout P r n H perm) hb y j z B t ∧ Aligned P z B t hb perm ∧
      ∀ x : Word b, x.val<SlotsInit.stop r n → t.mem x=s.mem x := by
  have clock := U.dark step
  obtain ⟨_,_,_,_,_,_,_,same,_,_,_,_,_,_,hl,_,_,next,top,_,_,mask⟩ := step
  refine activated (mode:=.miss) ha dim vis text D counter clock (by rw [hl,mask]) (next.trans cut)
    ⟨D.base.bare.rows,D.base.bare.cols,?_,rfl,?_⟩ (by intro h;cases h) j
  · rw [same];exact old
  · rw [top,U.labels,Solver.length]


end Axis
end WMI.PivotCache.Rebase.Register
