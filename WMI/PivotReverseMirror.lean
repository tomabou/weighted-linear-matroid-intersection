import WMI.PivotCrossPermuteRows
import WMI.PivotCrossReverseBill
import WMI.PivotReverseRefreshBank

/-! Independent frozen-priority copy of the numerical basis coordinate.
No GX slots are renumbered. At Step start and after real baseline refresh,
the machine gathers whole primal packed rows according to the already
installed forward permutation, then transposes the gathered baseline.
A pivot only appends one term to the separate U mirror. -/
namespace WMI.PivotCache.ReverseMirror
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] {b q r n H src stage dst tile rp cp baseU : ℕ}
  {e : F ≃ Fin q} {C : Cache F r n} {s t : State b} {hb : 2^H≤b}
  {ρ : Equiv.Perm (Fin r)}

def Broadcast (e : F ≃ Fin q) (ρ : Equiv.Perm (Fin r)) (C : Cache F r n)
    (s : State b) (base H : ℕ) : Prop :=
  ∀ (i : Fin r) (j : Fin C.history.length) (l : Fin b), l.val<2^H →
    Enc (Image.codec e) s (word b (base+i.val*Start.leftStride q r+j.val*q)) l (C.left (ρ i) j)

structure Image (e : F ≃ Fin q) (ρ : Equiv.Perm (Fin r)) (C : Cache F r n) (s : State b)
    (baseU baseB H : ℕ) (hb : 2^H≤b) : Prop where
  u : Broadcast e ρ C s baseU H
  base : CrossBlock.BaseTranspose e (CrossBlock.permuteAxes ρ (Equiv.refl _) C) s baseB
    (2^H) (Nat.two_pow_pos H) hb

theorem empty (h : C.history.length=0)
    (B : CrossBlock.BaseTranspose e (CrossBlock.permuteAxes ρ (Equiv.refl _) C) s dst
      (2^H) (Nat.two_pow_pos H) hb) : Image e ρ C s baseU dst H hb :=
  ⟨fun _ i => Fin.elim0 (Fin.cast h i),B⟩

structure Ports (s : State b) (stage dst tile H r n : ℕ) : Prop where
  temp : s.reg 237=word b stage
  target : s.reg 238=word b dst
  scratch : s.reg 239=word b tile
  rows : s.reg 240=word b r
  cols : s.reg 241=word b n
  depth : s.reg 242=word b H
  lanes : s.reg 243=word b (2^H)

def prepare (q : ℕ) : List Op :=
  [.mov 6 237,.mov 7 238,.mov 8 240,.mov 9 241,.mov 12 239,.lit 13 q,.mov 16 243,.mov 17 242]

def rebuild (q : ℕ) :=
  Cmd.seq PriorityRows.command (.seq (block (prepare q)) (Planes.code q))

def writes (s t : State b) (q stage dst tile H r n : ℕ) :=
  ∀ x : Word b, (x.val<stage ∨ stage+r*Rows.stride n q (2^H)≤x.val) →
    (x.val<dst ∨ Planes.endDst dst q H r n≤x.val) →
    (x.val<tile ∨ tile+2^H≤x.val) → t.mem x=s.mem x

theorem rebuild_exec (P : Ports s stage dst tile H r n)
    (S : IndexCopy.RectArgs s q src rp cp (Rows.stride n q (2^H)) q stage r (Rows.parts n (2^H)))
    (J : IndexCopy.RectRoom b q src rp cp (Rows.stride n q (2^H)) q stage r
      (Rows.parts n (2^H)) (PriorityRows.ids ρ) id)
    (R : Planes.Room b q stage dst tile H r n)
    (F : Position.Forward s rp ρ) (I : IndexCopy.Index s cp (Rows.parts n (2^H)) id)
    (B : PlaneFlush.StateOf e C s (Nat.two_pow_pos H) R.lanes src (Rows.stride n q (2^H)) 0)
    (text : (rebuild q).span<2^b) :
    ∃ t k, Exec (rebuild q) s (PriorityRows.ticks q H r n+8+k) t ∧
      RAM.run (compile (rebuild q)) (PriorityRows.ticks q H r n+8+k+1) (word b 0) s=some t ∧
      k≤CrossBlock.refreshCharge q r n H ∧ writes s t q stage dst tile H r n ∧
      CrossBlock.BaseTranspose e (CrossBlock.permuteAxes ρ (Equiv.refl _) C) t dst
        (2^H) (Nat.two_pow_pos H) R.lanes := by
  obtain ⟨u,h,fr,X⟩ := BasisInstall.indexed_rows e ρ R.lanes (fun i j => C.base i j)
    S J F I (CrossBlock.base_image R.lanes B)
  let v := execute (prepare q) u
  have save (j : Reg) (hj : 210<j.val) : u.reg j=s.reg j :=
    Rows.saved h j (IndexCopy.rect_saves _ (Or.inr (Or.inr hj)))
  let D := CrossBlock.permuteAxes ρ (Equiv.refl _) C
  have Q : Planes.Args v stage dst tile q H r n :=
    ⟨(save 237 (by decide)).trans P.temp,(save 238 (by decide)).trans P.target,
      (save 240 (by decide)).trans P.rows,(save 241 (by decide)).trans P.cols,
      (save 239 (by decide)).trans P.scratch,rfl,(save 243 (by decide)).trans P.lanes,
      (save 242 (by decide)).trans P.depth⟩
  have Y : Planes.FieldImage e v stage H r n R.lanes D.base := by
    intro i j a
    exact X i j a
  obtain ⟨t,k,E,K,W,T⟩ := Planes.field_exec e Q R D.base Y
  have go : Exec (rebuild q) s (PriorityRows.ticks q H r n+8+k) t := by
    rw [Nat.add_assoc]
    exact .seq h (.seq (block_exec _ _) E)
  refine ⟨t,k,go,go.run_compile text,K,?_ ,?_⟩
  · intro x hx hy hz
    have mv : v.mem=u.mem := rfl
    exact (W x hy hz).trans ((congrFun mv x).trans (fr x hx))
  · intro i j
    have x := T i j
    change Enc (Packed.Image.codec e) t
      (Rect.slot b dst q (Rows.parts r (2^H)) i.val (j.val/(2^H)))
      ⟨j.val%(2^H),(Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le R.lanes⟩ (D.base j i) at x
    unfold Rect.slot at x
    unfold Rows.stride
    convert x using 2
    ring

theorem copy_rate {c : ℕ} (hr : 0<r) (hn : 2^H≤n) (hr' : 2^H≤c*r) :
    (PriorityRows.ticks q H r n+8+CrossBlock.refreshCharge q r n H)*2^H ≤
      (41+14*q)*n*r+105*q*(2+2*c)*n*r*(H+1) := by
  let L := (2:ℕ)^H
  have a := CrossBlock.refresh_charge_le (q:=q) hn hr'
  have oa : Rows.parts n L*L≤n+L := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have ob : Rows.parts n L*L≤2*n := oa.trans (by omega)
  have f : L≤n*r := hn.trans (Nat.le_mul_of_pos_right _ hr)
  have g := Nat.mul_le_mul_left r hn
  have j := Nat.mul_le_mul_left (r*(11+7*q)) ob
  have l := Nat.mul_le_mul_left 9 f
  have i := Nat.mul_le_mul_left 10 g
  change (PriorityRows.ticks q H r n+8+CrossBlock.refreshCharge q r n H)*L ≤ _
  rw [show (PriorityRows.ticks q H r n+8+CrossBlock.refreshCharge q r n H)*L =
    9*L+10*(r*L)+(r*(11+7*q))*(Rows.parts n L*L)+CrossBlock.refreshCharge q r n H*L by
      unfold PriorityRows.ticks L;ring]
  rw [show (41+14*q)*n*r=9*(n*r)+10*(r*n)+(r*(11+7*q))*(2*n) by ring]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add l i) j) a

end WMI.PivotCache.ReverseMirror
