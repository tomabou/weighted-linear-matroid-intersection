import WMI.TensorGaussPivot
import WMI.TensorGaussNormalize

/-! Static controller wiring for the scalar positive-rank inverse. Registers
r100–r109 carry all loop geometry. No candidate rows are caller-supplied. -/
namespace WMI.TensorPrune.GaussControl
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.Word
variable {b : ℕ} {s : State b}

structure Args (s : State b) (base n ix rem tmp mul sub inv : ℕ) : Prop where
  base : s.reg 100=word b base
  size : s.reg 101=word b n
  width : s.reg 102=word b (2*n)
  index : s.reg 103=word b ix
  left : s.reg 104=word b rem
  temp : s.reg 105=word b tmp
  mul : s.reg 106=word b mul
  sub : s.reg 107=word b sub
  inv : s.reg 108=word b inv
  one : s.reg 109=word b 1

def scanPrep : List Op :=
  [.alu .mul 110 103 102,.alu .add 110 100 110,.alu .add 150 110 103,
    .mov 151 102,.mov 152 103,.mov 153 104]
def swapPrep : List Op :=
  [.mov 151 110,.alu .sub 152 150 103,.mov 153 102]
def normPrep : List Op :=
  [.mov 140 110,.mov 141 105,.mov 142 102,.mov 147 108,.alu .add 148 110 103,.mov 174 106]
def sweepPrep : List Op :=
  [.mov 125 100,.mov 126 105,.mov 127 102,.lit 128 0,.mov 129 103,
    .mov 130 101,.mov 131 106,.mov 132 107,.mov 133 109]
def bump : List Op := [.alu .add 103 103 109,.alu .sub 104 104 109]

def scanPart {F : Type} [Field F] {q : ℕ} (e : F ≃ Fin q) :=
  Cmd.seq (block scanPrep) (GaussScan.code e)
def swapPart : Cmd := .seq (block swapPrep) GaussSwap.code
def normPart (q : ℕ) : Cmd := .seq (block normPrep) (GaussNormalize.code q)
def sweepPart (q : ℕ) : Cmd := .seq (block sweepPrep) (GaussRows.code q)
def step {F : Type} [Field F] {q : ℕ} (e : F ≃ Fin q) : Cmd :=
  .seq (scanPart e) (.seq swapPart (.seq (normPart q) (.seq (sweepPart q) (block bump))))
def loop {F : Type} [Field F] {q : ℕ} (e : F ≃ Fin q) : Cmd := .loop 104 (step e)

theorem prep_scan {base n ix rem tmp mul sub inv : ℕ} (A : Args s base n ix rem tmp mul sub inv) :
    let t := execute scanPrep s
    t.reg 110=word b (base+ix*(2*n)) ∧ t.reg 150=word b (base+ix*(2*n)+ix) ∧
      t.reg 151=word b (2*n) ∧ t.reg 152=word b ix ∧ t.reg 153=word b rem ∧ t.mem=s.mem := by
  intro t
  have hx : t.reg 110=word b (base+ix*(2*n)) := by
    change Bin.eval .add (s.reg 100) (Bin.eval .mul (s.reg 103) (s.reg 102))=_
    rw [A.base,A.index,A.width,wMul,wAdd]
  refine ⟨hx,?_,A.width,A.index,A.left,rfl⟩
  change Bin.eval .add (t.reg 110) (s.reg 103)=_
  rw [hx,A.index,wAdd]

theorem prep_swap {base n ix j rem tmp mul sub inv : ℕ} (A : Args s base n ix rem tmp mul sub inv)
    (ha : s.reg 110=word b (base+ix*(2*n)))
    (hs : s.reg 150=word b (base+j*(2*n)+ix))
    (hfit : base+j*(2*n)+ix<2^b) :
    let t := execute swapPrep s
    GaussSwap.Args t (base+ix*(2*n)) (base+j*(2*n)) (2*n) ∧ t.mem=s.mem := by
  intro t
  refine ⟨⟨ha,?_,A.width⟩,rfl⟩
  change Bin.eval .sub (s.reg 150) (s.reg 103)=_
  rw [hs,A.index,wSub hfit (by omega)]
  congr 1
  omega

theorem prep_sweep {base n tmp ix rem mul sub inv : ℕ} (A : Args s base n ix rem tmp mul sub inv) :
    let t := execute sweepPrep s
    GaussSweep.Args t base tmp (2*n) 0 ix mul sub ∧ t.reg 130=word b n ∧ t.mem=s.mem :=
  ⟨⟨A.base,A.temp,A.width,rfl,A.index,A.mul,A.sub,A.one⟩,A.size,rfl⟩

theorem bumped {base n ix rem tmp mul sub inv : ℕ} (A : Args s base n ix (rem+1) tmp mul sub inv)
    (hf : rem+1<2^b) :
    Args (execute bump s) base n (ix+1) rem tmp mul sub inv := by
  refine ⟨A.base,A.size,A.width,?_,?_,A.temp,A.mul,A.sub,A.inv,A.one⟩
  · change Bin.eval .add (s.reg 103) (s.reg 109)=_
    rw [A.index,A.one,wAdd]
  · change Bin.eval .sub (s.reg 104) (s.reg 109)=_
    rw [A.left,A.one,wSub hf (by omega : 1≤rem+1)]
    rfl

abbrev Pinned (r : Reg) : Prop := 100≤r.val ∧ r.val≤109 ∨ 219<r.val

def stable {b : ℕ} (s t : State b) : Prop := ∀ r, Pinned r → t.reg r=s.reg r

theorem stable.trans {u v : State b} (h : stable s u) (g : stable u v) : stable s v :=
  fun i hi => (g i hi).trans (h i hi)

theorem Args.keep {t : State b} {base n ix rem tmp mul sub inv : ℕ}
    (A : Args s base n ix rem tmp mul sub inv) (H : stable s t) :
    Args t base n ix rem tmp mul sub inv := by
  constructor <;> first
  | exact (H _ (by decide)).trans A.base
  | exact (H _ (by decide)).trans A.size
  | exact (H _ (by decide)).trans A.width
  | exact (H _ (by decide)).trans A.index
  | exact (H _ (by decide)).trans A.left
  | exact (H _ (by decide)).trans A.temp
  | exact (H _ (by decide)).trans A.mul
  | exact (H _ (by decide)).trans A.sub
  | exact (H _ (by decide)).trans A.inv
  | exact (H _ (by decide)).trans A.one

theorem scan_saves {F : Type} [Field F] {q : ℕ} (e : F ≃ Fin q) {r : Reg}
    (hr : r.val<150 ∨ 158<r.val) : Rows.saves r (GaussScan.code e)=true := by
  have hn (w : Reg) (hw : 150≤w.val ∧ w.val≤158) : r≠w := by
    intro E
    rw [E] at hr
    omega
  simp [GaussScan.code,GaussScan.setup,GaussScan.loop,GaussScan.step,GaussScan.probe,
    GaussScan.skipZero,GaussScan.commit,block,Rows.saves,Rows.silent,hn 150 (by decide),
    hn 152 (by decide),hn 153 (by decide),hn 154 (by decide),hn 155 (by decide),
    hn 156 (by decide),hn 157 (by decide),hn 158 (by decide)]

theorem scanPart_saves {F : Type} [Field F] {q : ℕ} (e : F ≃ Fin q) {r : Reg}
    (h : Pinned r) : Rows.saves r (scanPart e)=true := by
  unfold Pinned at h
  have hn (w : Reg) (hw : 110≤w.val ∧ w.val≤158) : r≠w := by
    intro E
    rw [E] at h
    omega
  simp [scanPart,scanPrep,Rows.saves,Rows.silent,block,scan_saves e (r:=r) (by omega),
    hn 110 (by decide),hn 150 (by decide),hn 151 (by decide),hn 152 (by decide),hn 153 (by decide)]

theorem swapPart_saves {r : Reg} (h : Pinned r ∨ r=110) : Rows.saves r swapPart=true := by
  have hs : r.val<150 ∨ 159<r.val := by
    rcases h with h|h
    · unfold Pinned at h; omega
    · subst r; decide
  have hn (w : Reg) (hw : 151≤w.val ∧ w.val≤153) : r≠w := by
    intro E
    rw [E] at hs
    omega
  simp [swapPart,swapPrep,Rows.saves,Rows.silent,block,GaussSwap.saves r (by omega),
    hn 151 (by decide),hn 152 (by decide),hn 153 (by decide)]

theorem normPart_saves (q : ℕ) {r : Reg} (h : Pinned r) :
    Rows.saves r (normPart q)=true := by
  unfold Pinned at h
  have hn (w : Reg) (hw : w.val<100 ∨ 110≤w.val ∧ w.val≤219) : r≠w := by
    intro E
    rw [E] at h
    omega
  simp [normPart,normPrep,GaussNormalize.code,GaussNormalize.prep,Rows.saves,Rows.silent,block,
    ElimCommit.normalize_saves r (by omega),hn 140 (by decide),hn 141 (by decide),
    hn 142 (by decide),hn 147 (by decide),hn 148 (by decide),hn 174 (by decide),
    hn 71 (by decide),hn 68 (by decide),hn 69 (by decide),hn 73 (by decide),hn 64 (by decide),
    hn 67 (by decide),hn 70 (by decide)]

theorem sweepPart_saves (q : ℕ) {r : Reg} (h : Pinned r) :
    Rows.saves r (sweepPart q)=true := by
  unfold Pinned at h
  have hn (w : Reg) (hw : 125≤w.val ∧ w.val≤133) : r≠w := by
    intro E
    rw [E] at h
    omega
  have hs := GaussRows.operate_saves q (r:=r) (by omega)
  simp [sweepPart,sweepPrep,GaussRows.code,GaussRows.step,GaussRows.next,Rows.saves,Rows.silent,
    block,hs,hn 125 (by decide),hn 126 (by decide),hn 127 (by decide),hn 128 (by decide),
    hn 129 (by decide),hn 130 (by decide),hn 131 (by decide),hn 132 (by decide),hn 133 (by decide)]

end WMI.TensorPrune.GaussControl
