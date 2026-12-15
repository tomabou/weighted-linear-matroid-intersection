import WMI.PivotReverseV
import WMI.PivotContext
import WMI.PivotBankSave

/-! Actual V-transpose upkeep on the resident primal bank immediately
after a chronological pivot. This connector reads the freshly appended
native right factor, not a supplied packed copy. -/
namespace WMI.PivotCache.ReverseV
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] {b q r n H d g N : ℕ}
  {e : F ≃ Fin q} {C : Cache F r n} {o : Outer F r n} {s t : State b} {hb : 2^H≤b}

structure NativePort (s : State b) (d H : ℕ) : Prop where
  destination : s.reg 240=word b d
  depth : s.reg 241=word b H

def nativePrep (q : ℕ) : List Op :=
  [.lit 119 1,.lit 127 q,.alu .sub 128 85 119,.alu .mul 120 128 219,
    .alu .add 120 218 120,.mov 121 240,.mov 123 241,.mov 126 251,
    .alu .add 122 213 252,.alu .shr 122 122 123,.alu .mul 122 122 127]

def liveCode (q : ℕ) := Cmd.seq (block (nativePrep q)) (ReverseV.code q)

def suspendedCode (q g : ℕ) := Cmd.seq (block (Bank.restore g)) (liveCode q)

private theorem ceil1 (a : ℕ) (hB : 2^H≤b) (ha : a+2^H<2^b) :
    Bin.eval .shr (Bin.eval .add (word b a) (word b (2^H))) (word b H)
      =word b (Rows.parts (a+1) (2^H)) := by
  rw [wAdd,quotient_word ha hB]
  unfold Rows.parts
  rw [show a + 1 + 2^H = a + 2^H + 1 by ac_rfl,Nat.add_sub_cancel]

def kSource (b u q r n H k : ℕ) :=
  let G := Mirror.layout b u q r n (2^H)
  G.pR+k*G.sR

theorem prep_native (M : Bank.Live e (C.push o) s (Nat.two_pow_pos H) hb u)
    (A : NativePort s d H) (fit : C.history.length+1<2^b) (hr : r+2^H<2^b) :
    let v := execute (nativePrep q) s
    Port v (kSource b u q r n H C.history.length) d (stride r q H) n C.history.length H ∧ v.mem=s.mem := by
  intro v
  have count := M.ready.packed.active
  have t : (C.push o).history.length=C.history.length+1 := by simp [Cache.push]
  rw [t] at count
  have k : v.reg 128=word b C.history.length := by
    change Bin.eval .sub (s.reg 85) (word b 1)=_
    rw [count,wSub fit (by omega)]
    rfl
  refine ⟨⟨?_,A.destination,?_,A.depth,M.columns,k,M.lanes⟩,rfl⟩
  · change Bin.eval .add (s.reg 218) (Bin.eval .mul (v.reg 128) (s.reg 219))=_
    rw [M.ready.packed.anchors.right,M.ready.packed.anchors.right_stride,k,wMul,wAdd]
    rfl
  · change Bin.eval .mul (Bin.eval .shr (Bin.eval .add (s.reg 213) (s.reg 252)) (s.reg 241)) (word b q)=_
    rw [M.ready.packed.anchors.rows,M.lanes,A.depth,ceil1 _ hb hr,wMul]
    rfl

private theorem push_factor (M : Bank.Live e (C.push o) s (Nat.two_pow_pos H) hb u) :
    Factor e s (kSource b u q r n H C.history.length) H o.v hb := by
  have k : C.history.length<(C.push o).history.length := by simp [Cache.push]
  intro i
  have V := CrossBlock.native_v (hL:=Nat.two_pow_pos H) (hb:=hb) M.ready.packed.factors i.val i.isLt C.history.length k
  unfold CrossBlock.extendV at V
  rw [dite_eq_left i.isLt,dite_eq_left k] at V
  have vw : (C.push o).right ⟨C.history.length,k⟩ i=o.v i := by
    change ((C.history++[o])[C.history.length]'(by simp)).v i=o.v i
    simp only [List.getElem_append_right (Nat.le_refl _),Nat.sub_self,List.getElem_singleton]
  rw [vw] at V
  exact V

theorem live (M : Bank.Live e (C.push o) s (Nat.two_pow_pos H) hb u)
    (A : NativePort s d H) (fit : C.history.length+1<2^b) (hr : r+2^H<2^b)
    (cap : C.history.length≤r) (O : Image e C s d H hb)
    (room : ScanRoom b q (kSource b u q r n H C.history.length)
        (d+(C.history.length/(2^H))*q) (stride r q H) 0 n H) :
    ∃ t, Exec (liveCode q) s (11+ticks q n) t ∧ Image e (C.push o) t d H hb ∧
      Gather.RectFrame s t (d+(C.history.length/(2^H))*q) (stride r q H) n q := by
  obtain ⟨A,vm⟩ := prep_native M A fit hr
  have old : Image e C (execute (nativePrep q) s) d H hb := by
    intro j i z;rw [hit,vm];exact O j i z
  have source : Factor e (execute (nativePrep q) s) (kSource b u q r n H C.history.length) H o.v hb := by
    intro i z;rw [hit,vm];exact push_factor M i z
  obtain ⟨t,ex,E,fr⟩ := append A o old source cap (by omega) room
  exact ⟨t,.seq (block_exec _ _) ex,E,fun a h => (fr a h).trans (congrFun vm a)⟩

theorem native_room (M : Bank.Live e (C.push o) s (Nat.two_pow_pos H) hb (Bank.raw g N))
    (Nfit : n<2^b) (hi : Bank.top (Bank.raw g N) q r n (2^H)≤d)
    (Dfit : d+(C.history.length/(2^H))*q+n*stride r q H≤2^b) :
    ScanRoom b q (kSource b (Bank.raw g N) q r n H C.history.length)
      (d+(C.history.length/(2^H))*q) (stride r q H) 0 n H := by
  let G := Mirror.layout b (Bank.raw g N) q r n (2^H)
  refine ⟨hb,by simpa using Nfit,?_,Dfit,?_⟩
  · have k := slot_bound (q:=q) (H:=H) (show 0≤r by omega)
    exact (Nat.le_add_left _ _).trans k
  · intro j hj
    have p := PanelWalk.covers (Nat.two_pow_pos H) (⟨j,hj⟩ : Fin n)
    change j/(2^H)<Rows.parts n (2^H) at p
    have B := M.ready.packed.room
    have w := Nat.mul_le_mul_right q (Nat.succ_le_of_lt p)
    rw [Nat.succ_mul] at w
    have le : kSource b (Bank.raw g N) q r n H C.history.length+(j/(2^H))*q+q≤G.addr := by
      have l := B.rightFit
      have t : (C.push o).history.length=C.history.length+1 := by simp [Cache.push]
      rw [t,Nat.succ_mul] at l
      change G.pR+(C.history.length*G.sR+G.sR)≤G.addr at l
      have S : Rows.parts n (2^H)*q≤G.sR := B.rightStride
      unfold kSource
      change G.pR+C.history.length*G.sR+j/(2^H)*q+q≤G.addr
      omega
    have bound : G.addr≤d := by
      unfold Bank.top Start.offset Start.scratch at hi
      change Start.address (Mirror.head (Bank.raw g N) r) q r n≤d
      omega
    simp only [Nat.zero_add]
    exact (le.trans bound).trans (Nat.le_add_right _ _)

theorem suspended (U : Bank.Suspended e (C.push o) s (Nat.two_pow_pos H) hb g N)
    (head : Bank.Header s N) (A : NativePort s d H) (fit : C.history.length+1<2^b) (hr : r+2^H<2^b)
    (cap : C.history.length≤r) (O : Image e C s d H hb)
    (Nfit : n<2^b) (hi : Bank.top (Bank.raw g N) q r n (2^H)≤d)
    (Dfit : d+(C.history.length/(2^H))*q+n*stride r q H≤2^b)
    (prog : (suspendedCode q g).span<2^b) :
    ∃ t, Exec (suspendedCode q g) s (g+43+ticks q n) t ∧
      RAM.run (compile (suspendedCode q g)) (g+44+ticks q n) (word b 0) s=some t ∧
      Bank.Suspended e (C.push o) t (Nat.two_pow_pos H) hb g N ∧ Image e (C.push o) t d H hb ∧
      Gather.RectFrame s t (d+(C.history.length/(2^H))*q) (stride r q H) n q := by
  obtain ⟨v,ex,vm,M,vr⟩ := Bank.resume U head
  have V : NativePort v d H :=
    ⟨(vr 240 (by decide) (by decide) (by decide) (by decide) (by decide)).trans A.destination,
      (vr 241 (by decide) (by decide) (by decide) (by decide) (by decide)).trans A.depth⟩
  have O' : Image e C v d H hb := by
    intro j i z;rw [hit,vm];exact O j i z
  have rr := native_room M Nfit hi Dfit
  obtain ⟨t,run,R,F⟩ := live M V fit hr cap O' rr
  have out : Gather.RectFrame s t (d+(C.history.length/(2^H))*q) (stride r q H) n q :=
    fun a ha => (F a ha).trans (congrFun vm a)
  have bank := U.frame (t:=t) (fun a _ h => out a (fun i _ => Or.inl (by omega)))
  have E : Exec (suspendedCode q g) s (g+43+ticks q n) t := by
    rw [show g+43+ticks q n=(g+32)+(11+ticks q n) by omega]
    exact .seq ex run
  exact ⟨t,E,by rw [show g+44+ticks q n=(g+43+ticks q n)+1 by omega];exact E.run_compile prog,bank,R,out⟩

end WMI.PivotCache.ReverseV
