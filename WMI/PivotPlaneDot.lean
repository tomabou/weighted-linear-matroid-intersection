import WMI.PivotPlaneTerm
import WMI.PivotStrideCopy

/-!
# Read the current pivot-row packet without unpacking

A packet starts with its physical baseline planes. The fixed chronological
loop adds each active outer-product term with actual packed arithmetic. The
output can be the next inactive V packet, since the list is read only up to
the old active count. No field lanes are extracted in this routine.
-/
namespace WMI.PivotCache.PlaneDot
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.PlaneTerm
variable {F : Type} [Field F] {b q ul vr acc mtmp atmp k stride base : ℕ}
variable {s t : State b} (enc : F ≃ Fin q)

def next (q : ℕ) : List Op :=
  [.lit 183 q,.alu .add 184 184 183,.alu .add 185 185 186,.alu .sub 187 187 188]

def loop : Cmd := .loop 187 (.seq (PlaneTerm.code enc) (block (next q)))

def fold (x y : ℕ → F) (z : F) : ℕ → F
  | 0 => z
  | n+1 => fold (fun j => x (j+1)) (fun j => y (j+1)) (z+x 0*y 0) n

theorem fold_eq (x y : ℕ → F) (z : F) (n : ℕ) :
    fold x y z n = z+∑ i : Fin n, x i.val*y i.val := by
  induction n generalizing x y z with
  | zero => simp [fold]
  | succ n ih =>
    rw [fold,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,add_assoc]

structure Ready (s : State b) (ul vr acc mtmp atmp k stride : ℕ) : Prop where
  core : PlaneTerm.Ready s ul vr acc mtmp atmp
  hop : s.reg 186 = word b stride
  left : s.reg 187 = word b k
  one : s.reg 188 = word b 1

structure Fits (b q ul vr acc mtmp atmp k stride : ℕ) : Prop where
  qfit : q < 2^b
  kfit : k < 2^b
  ufit : ul+k*q ≤ 2^b
  vfit : vr+k*stride ≤ 2^b
  accfit : acc+q ≤ 2^b
  mfit : mtmp+q ≤ 2^b
  afit : atmp+q ≤ 2^b
  packet : q ≤ stride
  uc : ul+k*q≤acc ∨ acc+q≤ul
  vc : vr+k*stride≤acc ∨ acc+q≤vr
  um : ul+k*q≤mtmp ∨ mtmp+q≤ul
  vm : vr+k*stride≤mtmp ∨ mtmp+q≤vr
  ua : ul+k*q≤atmp ∨ atmp+q≤ul
  va : vr+k*stride≤atmp ∨ atmp+q≤vr
  cm : PlaneCell.Apart acc mtmp q
  ca : PlaneCell.Apart acc atmp q
  ma : PlaneCell.Apart mtmp atmp q

def loopTicks (q k : ℕ) := 1+(PlaneTerm.ticks q+6)*k

private theorem frame_trans {u : State b}
    (h₁ : Frame s u acc mtmp atmp q) (h₂ : Frame u t acc mtmp atmp q) :
    Frame s t acc mtmp atmp q :=
  fun a h₀ hₘ hₐ => (h₂ a h₀ hₘ hₐ).trans (h₁ a h₀ hₘ hₐ)

theorem loop_exec (H : Ready s ul vr acc mtmp atmp k stride)
    (B : Fits b q ul vr acc mtmp atmp k stride) :
    ∃ t, Exec (loop enc) s (loopTicks q k) t ∧ Frame s t acc mtmp atmp q ∧
      ∀ (i : Fin b) (x y : ℕ → F) (z : F),
        (∀ j < k, Enc (Image.codec enc) s (word b (ul+j*q)) i (x j)) →
        (∀ j < k, Enc (Image.codec enc) s (word b (vr+j*stride)) i (y j)) →
        Enc (Image.codec enc) s (word b acc) i z →
        Enc (Image.codec enc) t (word b acc) i (fold x y z k) := by
  induction k generalizing s ul vr with
  | zero =>
    exact ⟨s,by simpa [loop,loopTicks] using (.stop H.left : Exec (.loop 187 _) s 1 s),
      fun _ _ _ _ => rfl,fun _ _ _ _ _ _ hz => hz⟩
  | succ n ih =>
    have hu := B.ufit; have hv := B.vfit; have hb := B.packet; have hn := B.kfit
    have huc := B.uc; have hvc := B.vc; have hum := B.um; have hvm := B.vm; have hua := B.ua; have hva := B.va
    simp only [Nat.succ_mul] at hu hv huc hvc hum hvm hua hva
    have room : PlaneTerm.Fits b q ul vr acc mtmp atmp :=
      ⟨B.qfit,by omega,by omega,B.accfit,B.mfit,B.afit,
        by unfold PlaneCell.Apart; omega,by unfold PlaneCell.Apart; omega,B.cm,B.ca,B.ma⟩
    obtain ⟨a,ha,hframe,happly⟩ := term_exec enc H.core room
    let u := execute (next q) a
    have hp (z : Reg) (h : 160 ≤ z.val) : a.reg z = s.reg z :=
      Rows.saved ha z (PlaneTerm.saves enc z h)
    have hR : Ready u (ul+q) (vr+stride) acc mtmp atmp n stride :=
      ⟨⟨by
        change Bin.eval .add (a.reg 184) (word b q) = _
        rw [(hp 184 (by decide)).trans H.core.u,wAdd],by
        change Bin.eval .add (a.reg 185) (a.reg 186) = _
        rw [(hp 185 (by decide)).trans H.core.v,(hp 186 (by decide)).trans H.hop,wAdd],
        (hp 180 (by decide)).trans H.core.acc,(hp 181 (by decide)).trans H.core.prod,
        (hp 182 (by decide)).trans H.core.sum⟩,
      (hp 186 (by decide)).trans H.hop,by
        change Bin.eval .sub (a.reg 187) (a.reg 188) = _
        rw [(hp 187 (by decide)).trans H.left,(hp 188 (by decide)).trans H.one,wSub hn (by omega)]
        rfl,(hp 188 (by decide)).trans H.one⟩
    have hd : Fits b q (ul+q) (vr+stride) acc mtmp atmp n stride :=
      ⟨B.qfit,by omega,by omega,by omega,B.accfit,B.mfit,B.afit,hb,
        by omega,by omega,by omega,by omega,by omega,by omega,B.cm,B.ca,B.ma⟩
    obtain ⟨t,ht,hT,hO⟩ := ih hR hd
    have ex : Exec (loop enc) s (loopTicks q (n+1)) t := by
      rw [show loopTicks q (n+1) =
          1+(PlaneTerm.ticks q+(next q).length)+1+loopTicks q n by
        simp only [loopTicks,next,List.length_cons,List.length_nil]; ring]
      exact .more (H.left ▸ wNonzero hn (by omega)) (.seq ha (block_exec _ _)) ht
    refine ⟨t,ex,frame_trans (u:=u) (fun p h₁ h₂ h₃ => hframe p h₁ h₂ h₃) hT,?_⟩
    intro lane x y z hx hy hz
    have hz' : Enc (Image.codec enc) u (word b acc) lane (z+x 0*y 0) :=
      happly lane (x 0) (y 0) z (by simpa using hx 0 (by omega)) (by simpa using hy 0 (by omega)) hz
    have hX (j : ℕ) (hj : j < n) :
        Enc (Image.codec enc) u (word b (ul+q+j*q)) lane (x (j+1)) := by
      have Hbound := Nat.mul_le_mul_right q (show j+1≤n by omega)
      rw [Nat.succ_mul] at Hbound
      have heq : ul+(j+1)*q=ul+q+j*q := by ring
      have hdata := hx (j+1) (by omega)
      rw [heq] at hdata
      exact enc_keep enc (by omega) (fun a h₀ h₁ =>
        hframe a (by unfold Outside; omega) (by unfold Outside; omega) (by unfold Outside; omega)) hdata
    have hY (j : ℕ) (hj : j < n) :
        Enc (Image.codec enc) u (word b (vr+stride+j*stride)) lane (y (j+1)) := by
      have Hbound := Nat.mul_le_mul_right stride (show j+1≤n by omega)
      rw [Nat.succ_mul] at Hbound
      have heq : vr+(j+1)*stride=vr+stride+j*stride := by ring
      have hdata := hy (j+1) (by omega)
      rw [heq] at hdata
      exact enc_keep enc (by omega) (fun a h₀ h₁ =>
        hframe a (by unfold Outside; omega) (by unfold Outside; omega) (by unfold Outside; omega)) hdata
    exact hO lane _ _ _ hX hY hz'

def copySetup (q : ℕ) : List Op := [.mov 155 175,.mov 156 180,.lit 157 1,.lit 158 q]
def loopSetup : List Op := [.mov 184 176,.mov 185 177,.mov 187 189]

def code : Cmd :=
  .seq (block (copySetup q)) (.seq StrideCopy.code (.seq (block loopSetup) (loop enc)))

def ticks (q k : ℕ) := 8+7*q+loopTicks q k

structure PacketArgs (s : State b) (base ul vr acc mtmp atmp k stride : ℕ) : Prop where
  base : s.reg 175 = word b base
  u : s.reg 176 = word b ul
  v : s.reg 177 = word b vr
  acc : s.reg 180 = word b acc
  prod : s.reg 181 = word b mtmp
  sum : s.reg 182 = word b atmp
  hop : s.reg 186 = word b stride
  size : s.reg 189 = word b k
  one : s.reg 188 = word b 1

theorem packet_exec (H : PacketArgs s base ul vr acc mtmp atmp k stride)
    (B : Fits b q ul vr acc mtmp atmp k stride)
    (baseFit : base+q≤2^b) (bSep : PlaneCell.Apart base acc q) :
    ∃ t, Exec (code enc) s (ticks q k) t ∧ Frame s t acc mtmp atmp q ∧
      ∀ (i : Fin b) (x y : ℕ → F) (z : F),
        (∀ j<k, Enc (Image.codec enc) s (word b (ul+j*q)) i (x j)) →
        (∀ j<k, Enc (Image.codec enc) s (word b (vr+j*stride)) i (y j)) →
        Enc (Image.codec enc) s (word b base) i z →
        Enc (Image.codec enc) t (word b acc) i (fold x y z k) := by
  let v := execute (copySetup q) s
  have ready : StrideCopy.Ready v base acc q := ⟨H.base,H.acc,rfl,rfl⟩
  obtain ⟨a,hC,hmem,_⟩ := StrideCopy.copy_exec ready baseFit B.accfit B.qfit bSep
  let u := execute loopSetup a
  have gi : Ready u ul vr acc mtmp atmp k stride :=
    ⟨⟨(Rows.saved hC 176 rfl).trans H.u,(Rows.saved hC 177 rfl).trans H.v,
      (Rows.saved hC 180 rfl).trans H.acc,(Rows.saved hC 181 rfl).trans H.prod,(Rows.saved hC 182 rfl).trans H.sum⟩,
      (Rows.saved hC 186 rfl).trans H.hop,(Rows.saved hC 189 rfl).trans H.size,
      (Rows.saved hC 188 rfl).trans H.one⟩
  obtain ⟨t,he,hF,hO⟩ := loop_exec enc gi B
  have hex : Exec (code enc) s (ticks q k) t := by
    rw [show ticks q k = (copySetup q).length+((1+7*q)+(loopSetup.length+loopTicks q k)) by
      simp [ticks,copySetup,loopSetup]; omega]
    exact .seq (block_exec _ _) (.seq hC (.seq (block_exec _ _) he))
  refine ⟨t,hex,fun p h₀ h₁ h₂ => (hF p h₀ h₁ h₂).trans (hmem.frame p h₀),?_⟩
  intro i x y z hx hy hz
  have hU := B.uc
  have hV := B.vc
  have huf := B.ufit
  have hvf := B.vfit
  have hvq := B.packet
  have hz' : Enc (Image.codec enc) u (word b acc) i z := by
    intro y
    unfold hit
    rw [slots]
    change (a.mem (word b (acc+(enc y).val))).val.testBit i.val = true ↔ y=z
    rw [hmem.values _ (enc y).isLt,← slots enc base y]
    exact hz y
  exact hO i x y z
    (fun j hj => by
      have hJ := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at hJ
      exact enc_keep enc (by omega) (fun p h₀ h₁ => hmem.frame p (by omega)) (hx j hj))
    (fun j hj => by
      have hJ := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at hJ
      exact enc_keep enc (by omega) (fun p h₀ h₁ => hmem.frame p (by omega)) (hy j hj))
    hz'

theorem saves (z : Reg) (h : 160≤z.val)
    (h₀ : z≠183) (h₁ : z≠184) (h₂ : z≠185) (h₃ : z≠187) :
    Rows.saves z (code enc) = true := by
  have hn (a : Reg) (ha : a.val<160) : z≠a := by intro e; subst a; omega
  simp [code,loop,copySetup,loopSetup,next,StrideCopy.code,StrideCopy.body,
    block,Rows.saves,Rows.silent,PlaneTerm.saves enc z h,h₀,h₁,h₂,h₃,
    hn 155 (by decide),hn 156 (by decide),hn 157 (by decide),hn 158 (by decide),hn 159 (by decide)]

end WMI.PivotCache.PlaneDot

