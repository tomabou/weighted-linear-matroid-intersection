import WMI.StepBasisInitial
import WMI.PivotReverseMirrorPlace
import WMI.StepColumnFixed

/-! Actual boot for the right-side frozen basis order and temporary tapes.
All polynomial address arithmetic executes on the finite-word machine. -/
namespace WMI.StepTranspose.BasisInstall.Boot
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Contract WMI.Cost
open WMI.PivotCache WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.TwinDual
open WMI.GX.Net.Physical.Book.Link
open WMI.Cost.Radix
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {F : Type} [Field F] {b q r n H g h : ℕ}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {s : State b}

def temp (P : Engines e η g h) (n : ℕ) := ReverseMirror.Place.u P n

def learn : List Op := [.mov 76 100,.mov 78 102,.mov 241 102,
  .lit 79 3,.alu .add 124 203 204,.alu .mul 79 79 124,.alu .add 79 207 79,
  .lit 124 5,.alu .add 79 79 124,
  .alu .add 80 91 91,.lit 81 1,.alu .add 81 80 81]

def slabN : List Op := [.alu .add 129 90 90]
def slabW : List Op := [.lit 125 3,.alu .mul 125 125 185,.alu .add 129 129 125]
def scratch : List Op := [.alu .add 10 129 185,.mov 242 10,.alu .add 206 10 78,.alu .add 207 206 78,
  .mov 126 206,.mov 127 78,.mov 128 91]
def setup (P : Engines e η g h) :=
  SlotsInit.select true ++ learn ++ Bank.position (PlaceFixed.edge P) ++ slabN ++
    AspectGate.power (q+7) ++ slabW ++ AspectGate.power (q+5) ++ scratch

def code (P : Engines e η g h) :=
  Cmd.seq (block (setup P)) (.seq Rank.initCode (.op (.mov 85 130)))

def fee (P : Engines e η g h) (r : ℕ) := (setup P).length+4*r.log2+16

private theorem header (hr : s.mem (word b 0)=word b r) (hn : Bank.Header s n) :
    let v := execute (SlotsInit.select true) s
    v.reg 100=word b (SlotsInit.index true r n) ∧ v.reg 102=word b r ∧
      v.reg 91=word b (cols r n) ∧ v.reg 203=word b r ∧ v.reg 204=word b n ∧
      v.reg 207=word b (Cold.scratch r n) ∧ v.mem=s.mem := by
  let u := execute Seed.start s
  intro v
  have hw : Bin.eval .add (s.mem (word b 1)) (s.mem (word b 0)) = word b (n+r) := by
    rw [show s.mem (word b 1)=_ from hn,hr,wAdd]
  have hx : u.reg 207=word b (Cold.scratch r n) := by
    change Bin.eval .add (Bin.eval .add (Bin.eval .add (word b 2) (s.mem (word b 1)))
      (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1))))
      (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1)))=_
    rw [show s.mem (word b 1)=_ from hn,hr,wMul,wAdd,wAdd,wAdd]
    rfl
  have f : u.reg 95=word b (Seed.first r n) := by
    change Bin.eval .add (Bin.eval .add (u.reg 207)
      (Bin.eval .mul (word b 11) (Bin.eval .add (s.mem (word b 1)) (s.mem (word b 0)))))
      (Bin.eval .mul (word b 13) (s.mem (word b 0)))=_
    rw [hx,hw,hr,wMul,wMul,wAdd,wAdd]
    rfl
  have c : u.reg 91=word b (cols r n) := by
    change Bin.eval .add (s.mem (word b 0)) (Bin.eval .add (s.mem (word b 1)) (s.mem (word b 0)))=_
    rw [hw,hr,wAdd]
  have b0 : u.reg 96=word b (Seed.second r n) := by
    change Bin.eval .add (u.reg 95) (Bin.eval .mul (s.mem (word b 0)) (u.reg 91))=_
    rw [f,c,hr,wMul,wAdd]
    rfl
  have eq : v=execute (SlotsInit.anchors true) u := execute_append _ _ _
  refine ⟨?_,?_,?_,?_,?_,?_,rfl⟩
  · rw [eq]
    change Bin.eval .add (Bin.eval .add (u.reg 96) (Bin.eval .mul (u.reg 92) (u.reg 91)))
      (Bin.eval .mul (word b 2) (u.reg 91))=_
    rw [b0,c,show u.reg 92=_ from hr,wMul,wMul,wAdd,wAdd]
    rfl
  · rw [eq];exact hr
  · rw [eq];exact c
  · rw [eq];exact hr
  · rw [eq];exact hn
  · rw [eq];exact hx

structure Ready (s : State b) (P : Engines e η g h) (r n H : ℕ) : Prop where
  sort : BasisInstall.Args s (SlotsInit.index true r n) (rankBase (WMI.PivotCache.Rebase.keybase r n) true)
    (temp P n) (2*cols r n+1) (baseBits r) r (temp P n+r) (temp P n+2*r)
  map : s.reg 129=word b (ReverseMirror.Place.map P n)
  forward : s.reg 126=word b (temp P n+r)
  rows : s.reg 127=word b r
  cols : s.reg 128=word b (cols r n)
  depth : s.reg 246=word b H
  lanes : s.reg 247=word b (2^H)

structure Prepared (s : State b) (P : Engines e η g h) (r n H : ℕ) : Prop where
  keys : s.reg 79=word b (rankBase (WMI.PivotCache.Rebase.keybase r n) true)
  cap : s.reg 80=word b (2*cols r n)
  radix : s.reg 81=word b (2*cols r n+1)
  scratch : s.reg 10=word b (temp P n)
  fwd : s.reg 206=word b (temp P n+r)
  inv : s.reg 207=word b (temp P n+2*r)
  ptr : s.reg 76=word b (SlotsInit.index true r n)
  remaining : s.reg 78=word b r
  map : s.reg 129=word b (ReverseMirror.Place.map P n)
  forward : s.reg 126=word b (temp P n+r)
  rows : s.reg 127=word b r
  cols : s.reg 128=word b (cols r n)
  depth : s.reg 246=word b H
  lanes : s.reg 247=word b (2^H)
  radixCount : s.reg 241=word b r
  radixBase : s.reg 242=word b (temp P n)

set_option maxHeartbeats 3000000 in
theorem prepare_exec
    (hr : s.mem (word b 0)=word b r) (hn : Bank.Header s n)
    (HD : s.reg 246=word b H) (HL : s.reg 247=word b (2^H)) :
    ∃ t, Exec (block (setup P)) s (setup P).length t ∧ Prepared t P r n H ∧ t.mem=s.mem := by
  let z := execute (SlotsInit.select true) s
  obtain ⟨f,rows,cols,cr,cn,work,mem⟩ := header hr hn
  let u := execute learn z
  have UF : u.reg 76=word b (SlotsInit.index true r n) := f
  have UR : u.reg 78=word b r := rows
  have UN : u.reg 91=word b (Seed.cols r n) := cols
  have UC : u.reg 241=word b r := rows
  have UT : u.reg 80=word b (2*Seed.cols r n) := by
    change Bin.eval .add (z.reg 91) (z.reg 91)=_
    rw [cols,wAdd,Nat.two_mul]
  have UB : u.reg 81=word b (2*Seed.cols r n+1) := by
    change Bin.eval .add (u.reg 80) (word b 1)=_
    rw [UT,wAdd]
  have UK : u.reg 79=word b (rankBase (WMI.PivotCache.Rebase.keybase r n) true) := by
    change Bin.eval .add (Bin.eval .add (z.reg 207)
      (Bin.eval .mul (word b 3) (Bin.eval .add (z.reg 203) (z.reg 204)))) (word b 5)=_
    rw [work,cr,cn,wAdd,wMul,wAdd,wAdd]
    change word b (Cold.scratch r n+3*(r+n)+5)=
      word b (Cold.scratch r n+(n+r)+(n+r)+(n+r)+1+4*1)
    congr 1
    omega
  have um : u.mem=s.mem := mem
  have HN : Bank.Header u n := (congrFun um _).trans hn
  let a := execute (Bank.position (PlaceFixed.edge P)) u
  obtain ⟨PA,MA,KA⟩ := Bank.position_exec (PlaceFixed.edge P) HN
  let w := execute slabN a
  have W0 : w.reg 129=word b (2*PlaceFixed.X P n) := by
    change Bin.eval .add (a.reg 90) (a.reg 90)=_
    rw [PA.2,wAdd,Nat.two_mul]
    rfl
  have WGas : w.reg 203=word b (n+2) := by
    change a.reg 203=_
    unfold a Bank.position
    rw [execute_append,execute_append]
    change (execute (AspectGate.power (PlaceFixed.edge P)) (execute Bank.move u)).reg 203=_
    rw [AspectGate.power_frame _ (by decide)]
    change Bin.eval .add (u.mem (word b 1)) (word b 2)=_
    rw [um,show s.mem (word b 1)=_ from hn,wAdd]
  let x := execute (AspectGate.power (q+7)) w
  have XP : x.reg 185=word b (PlaceFixed.slabWidth q n) := AspectGate.power_exact _ WGas
  have X0 := (AspectGate.power_frame (j:=129) (q+7) (by decide)).trans W0
  let y := execute slabW x
  have YM : y.reg 129=word b (ReverseMirror.Place.map P n) := by
    change Bin.eval .add (x.reg 129) (Bin.eval .mul (word b 3) (x.reg 185))=_
    rw [X0,XP,wMul,wAdd]
    rfl
  have YGas : y.reg 203=word b (n+2) :=
    (AspectGate.power_frame (j:=203) (q+7) (by decide)).trans WGas
  let v := execute (AspectGate.power (q+5)) y
  have VP : v.reg 185=word b (ReverseMirror.Place.unit q n) := AspectGate.power_exact _ YGas
  have VM : v.reg 129=word b (ReverseMirror.Place.map P n) :=
    (AspectGate.power_frame (j:=129) (q+5) (by decide)).trans YM
  have eqH : execute (setup P) s=execute scratch v := by simp only [setup,execute_append];rfl
  have hold (z : Reg) (h : z=76 ∨ z=78 ∨ z=79 ∨ z=80 ∨ z=81 ∨ z=91 ∨ z=241 ∨ z=246 ∨ z=247) :
      v.reg z=u.reg z := by
    have save (j : Reg) (hj : j≠185) := (AspectGate.power_frame (s:=y) (j:=j) (q+5) hj)
    have save2 (j : Reg) (hj : j≠185) := (AspectGate.power_frame (s:=w) (j:=j) (q+7) hj)
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (save _ (by decide)).trans ((save2 _ (by decide)).trans
        (KA _ (by decide) (by decide) (by decide) (by decide)))
  let tmp := execute scratch v
  have preMem : tmp.mem=s.mem :=
    (AspectGate.power_mem (q+5) (s:=y)).trans
      ((AspectGate.power_mem (q+7) (s:=w)).trans (MA.trans um))
  have T0 : tmp.reg 10=word b (temp P n) := by
    change Bin.eval .add (v.reg 129) (v.reg 185)=_
    rw [VM,VP,wAdd]
    simp only [temp,ReverseMirror.Place.map,ReverseMirror.Place.u,ReverseMirror.Place.region,Nat.one_mul]
  have VR : v.reg 78=word b r := (hold 78 (by decide)).trans UR
  have TR : tmp.reg 78=word b r := VR
  have TF : tmp.reg 206=word b (temp P n+r) := by
    change Bin.eval .add (tmp.reg 10) (v.reg 78)=_
    rw [T0,VR,wAdd]
  have TI : tmp.reg 207=word b (temp P n+2*r) := by
    change Bin.eval .add (tmp.reg 206) (v.reg 78)=_
    rw [TF,VR,wAdd,Nat.two_mul,Nat.add_assoc]
  have depth : tmp.reg 246=word b H := (hold 246 (by decide)).trans HD
  have lane : tmp.reg 247=word b (2^H) := (hold 247 (by decide)).trans HL
  have boot : Exec (block (setup P)) s (setup P).length tmp := by
    change Exec _ _ _ (execute scratch v)
    rw [←eqH]
    exact block_exec _ _
  exact ⟨tmp,boot,⟨(hold 79 (by decide)).trans UK,(hold 80 (by decide)).trans UT,
    (hold 81 (by decide)).trans UB,T0,TF,TI,(hold 76 (by decide)).trans UF,TR,VM,TF,TR,
    (hold 91 (by decide)).trans UN,depth,lane,(hold 241 (by decide)).trans UC,T0⟩,preMem⟩

theorem exec
    (hr : s.mem (word b 0)=word b r) (hn : Bank.Header s n)
    (HD : s.reg 246=word b H) (HL : s.reg 247=word b (2^H))
    (room : Rank.Bounds b (rankBase (WMI.PivotCache.Rebase.keybase r n) true) (temp P n) r) :
    ∃ t, Exec (code P) s (fee P r) t ∧ Ready t P r n H ∧ t.mem=s.mem := by
  obtain ⟨u,boot,B,mem⟩ := prepare_exec (P:=P) hr hn HD HL
  obtain ⟨t,init,abi,_,tm⟩ := Rank.start_run room B.radixCount B.radixBase
  let out := t.put 85 (t.reg 130)
  have frame (j : Reg) (h : Rows.saves j Rank.initCode=true) (v : ℕ) (E : u.reg j=word b v) (ne : j≠85) :
      out.reg j=word b v := (State.put_ne _ _ ne).trans ((Rows.saved init j h).trans E)
  have low : out.reg 85=word b (2^baseBits r) := (State.put_eq _ _ _).trans abi.radix
  refine ⟨out,?_,⟨⟨⟨frame _ (by decide) _ B.keys (by decide),
    frame _ (by decide) _ (by rw [B.cap,Nat.add_sub_cancel]) (by decide),
    frame _ (by decide) _ B.radix (by decide),low,
    frame _ (by decide) _ B.scratch (by decide)⟩,
    frame _ (by decide) _ B.ptr (by decide),
    frame _ (by decide) _ B.remaining (by decide),frame _ (by decide) _ B.fwd (by decide),
    frame _ (by decide) _ B.inv (by decide)⟩,frame _ (by decide) _ B.map (by decide),
    frame _ (by decide) _ B.forward (by decide),frame _ (by decide) _ B.rows (by decide),
    frame _ (by decide) _ B.cols (by decide),frame _ (by decide) _ B.depth (by decide),
    frame _ (by decide) _ B.lanes (by decide)⟩,tm.trans mem⟩
  rw [show fee P r=(setup P).length+((4*r.log2+15)+1) by unfold fee;omega]
  exact .seq boot (.seq init .op)

end WMI.StepTranspose.BasisInstall.Boot
