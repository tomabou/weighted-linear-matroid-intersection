import WMI.PivotReverseMirror
import WMI.PivotContext

/-! Actual suspended-bank connector for refreshing the independent
priority baseline. The operands, counts and stride are read from the
resumed live primal bank; only immutable row order and lease pointers
come from the Step geometry. -/
namespace WMI.PivotCache.ReverseMirror
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] {b q r n H stage dst tile rp cp g N baseU : ℕ}
  {e : F ≃ Fin q} {C : Cache F r n} {s t : State b} {ρ : Equiv.Perm (Fin r)} {hb : 2^H≤b}

structure RebasePorts (s : State b) (stage dst tile H rp cp : ℕ) : Prop where
  temp : s.reg 237=word b stage
  target : s.reg 238=word b dst
  scratch : s.reg 239=word b tile
  depth : s.reg 242=word b H
  map : s.reg 244=word b rp
  packets : s.reg 245=word b cp

def setRebase (q : ℕ) : List Op :=
  [.lit 185 q,.lit 186 1,.mov 199 212,.mov 200 244,.mov 201 245,.mov 202 213,
    .mov 203 222,.mov 204 215,.lit 205 q,.mov 206 237,.mov 240 213,
    .mov 241 251,.mov 243 252]

def refresh (q g : ℕ) := Cmd.seq (block (Bank.restore g)) (.seq (block (setRebase q)) (rebuild q))

theorem rebase_args (R : RebasePorts s stage dst tile H rp cp)
    (M : Bank.Live e C s (Nat.two_pow_pos H) hb (Bank.raw g N)) :
    let t := execute (setRebase q) s
    Ports t stage dst tile H r n ∧
    IndexCopy.RectArgs t q (ReverseRefresh.src g N q r n) rp cp (Rows.stride n q (2^H))
      q stage r (Rows.parts n (2^H)) ∧ t.mem=s.mem :=
  ⟨⟨R.temp,R.target,R.scratch,M.ready.packed.anchors.rows,M.columns,R.depth,M.lanes⟩,
    ⟨rfl,rfl,M.ready.packed.anchors.dest,R.map,R.packets,M.ready.packed.anchors.rows,
      M.ready.packed.anchors.count,M.ready.packed.anchors.dst_stride,rfl,R.temp⟩,rfl⟩

theorem refresh_exec (P : RebasePorts s stage dst tile H rp cp)
    (J : IndexCopy.RectRoom b q (ReverseRefresh.src g N q r n) rp cp (Rows.stride n q (2^H)) q stage r
      (Rows.parts n (2^H)) (PriorityRows.ids ρ) id)
    (R : Planes.Room b q stage dst tile H r n)
    (M : Bank.Suspended e C s (Nat.two_pow_pos H) R.lanes g N) (head : Bank.Header s N)
    (F : Position.Forward s rp ρ) (I : IndexCopy.Index s cp (Rows.parts n (2^H)) id)
    (Slo : Bank.top (Bank.raw g N) q r n (2^H)≤stage)
    (Dlo : Bank.top (Bank.raw g N) q r n (2^H)≤dst)
    (Tlo : Bank.top (Bank.raw g N) q r n (2^H)≤tile)
    (hz : C.history.length=0) (text : (refresh q g).span<2^b) :
    ∃ t k, Exec (refresh q g) s (g+53+PriorityRows.ticks q H r n+k) t ∧
      RAM.run (compile (refresh q g)) (g+54+PriorityRows.ticks q H r n+k) (word b 0) s=some t ∧
      k≤CrossBlock.refreshCharge q r n H ∧ writes s t q stage dst tile H r n ∧
      Bank.Suspended e C t (Nat.two_pow_pos H) R.lanes g N ∧ Image e ρ C t baseU dst H R.lanes := by
  obtain ⟨v,E,mem,V,regs⟩ := Bank.resume M head
  have keep (r : Reg) (a : r∉Bank.regs) (h₁ : r≠89) (h₂ : r≠90) (h₃ : r≠185) (h₄ : r≠203) :
      v.reg r=s.reg r := regs r a h₁ h₂ h₃ h₄
  have A : RebasePorts v stage dst tile H rp cp :=
    ⟨(keep 237 (by decide) (by decide) (by decide) (by decide) (by decide)).trans P.temp,
      (keep 238 (by decide) (by decide) (by decide) (by decide) (by decide)).trans P.target,
      (keep 239 (by decide) (by decide) (by decide) (by decide) (by decide)).trans P.scratch,
      (keep 242 (by decide) (by decide) (by decide) (by decide) (by decide)).trans P.depth,
      (keep 244 (by decide) (by decide) (by decide) (by decide) (by decide)).trans P.map,
      (keep 245 (by decide) (by decide) (by decide) (by decide) (by decide)).trans P.packets⟩
  let w := execute (setRebase q) v
  obtain ⟨W,B,mem'⟩ := rebase_args A V
  have wm : w.mem=s.mem := mem'.trans mem
  have U : PlaneFlush.StateOf e C w (Nat.two_pow_pos H) R.lanes (ReverseRefresh.src g N q r n)
      (Rows.stride n q (2^H)) 0 := by
    intro a d x
    rw [hit,mem']
    exact V.ready.packed.base a d x
  have pc := text
  simp only [refresh,Cmd.span] at pc
  obtain ⟨t,k,ops,_,bill,W',out⟩ := rebuild_exec W B J R (show Position.Forward w rp ρ by unfold Position.Forward;rw [wm];exact F)
    (show IndexCopy.Index w cp (Rows.parts n (2^H)) id by unfold IndexCopy.Index;rw [wm];exact I) U (by omega)
  have G : Exec (refresh q g) s (g+53+PriorityRows.ticks q H r n+k) t := by
    rw [show g+53+PriorityRows.ticks q H r n+k=
      (g+32)+(13+(PriorityRows.ticks q H r n+8+k)) by omega]
    exact .seq E (.seq (block_exec _ _) ops)
  have fr : writes s t q stage dst tile H r n :=
    fun a x y z => (W' a x y z).trans (congrFun wm a)
  refine ⟨t,k,G,?_,bill,fr,M.frame (fun a _ h => fr a
    (Or.inl (h.trans_le Slo)) (Or.inl (h.trans_le Dlo)) (Or.inl (h.trans_le Tlo))),empty hz out⟩
  rw [show g+54+PriorityRows.ticks q H r n+k=g+53+PriorityRows.ticks q H r n+k+1 by omega]
  exact G.run_compile text

end WMI.PivotCache.ReverseMirror
