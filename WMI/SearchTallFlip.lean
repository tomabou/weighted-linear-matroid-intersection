import WMI.SearchTallMultiply

/-!
# Returning to the native packet order after source-lane multiplication

The second transpose takes the actual returned pitch. All tail lanes
past the selected target interval are forced to field zero.
-/
namespace WMI.Search.Gather.Tall
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.StepTranspose
variable {b q H k a x y src stride line table d tile buf p : ℕ} {s t u : State b}
variable {K : Type} {enc : K ≃ Fin q} {ids : ℕ → ℕ} {hb : 2^H≤b}
variable {X : Fin a → Fin k → K}
variable [Field K] {r n y₀ lease up bank steps : ℕ} {C : Cache K r n} {R : Fin a → Fin n}
variable {A : Matrix (Fin y) (Fin k) K} {Y : Matrix (Fin k) (Fin a) K}
variable {T : Config} {inner : Cmd} {α time : ℝ} {N space : ℕ}
variable {quota : ℝ}

def pipeline (enc : K ≃ Fin q) (inner : Cmd) :=
  Cmd.seq (evaluate enc inner) (.seq (block next) (.seq (code enc) (block finish)))

def flowCost (q a k y H : ℕ) := initCost q a k y H + 35 + ticks q y a H

def Region (T : Config) (bank q H a k y : ℕ) (s t : State b) :=
  ∀ z : Word b, (z.val<T.lease ∨ T.lease+bank≤z.val) →
    (z.val<T.first ∨ T.first+a*Rows.stride k q (2^H)≤z.val) →
    (z.val<T.tile ∨ T.tile+2^H≤z.val) →
    (z.val<T.second ∨ T.second+y*Rows.stride a q (2^H)≤z.val) →
    (z.val<T.dst ∨ Planes.endDst T.dst q H y a≤z.val) → t.mem z=s.mem z

theorem finish_hold (s : State b) : Hold s (execute finish s) ∧ Hold s (execute next s) := by
  have avoid (i : Reg) (hi : 160≤ i.val ∧ i.val<180 ∨ i.val=211)
      (j : Reg) (hj : j.val<160 ∨ 211<j.val) : i≠j := by rintro rfl;omega
  constructor <;> intro i hi
  · exact Rows.saved (block_exec finish s) i (by
      simp [finish,block,Rows.saves,Rows.silent,avoid i hi 224 (by decide),avoid i hi 85 (by decide)])
  · exact Rows.saved (block_exec next s) i (by
      simp [next,block,Rows.saves,Rows.silent,avoid i hi 216 (by decide),avoid i hi 217 (by decide),
        avoid i hi 223 (by decide),avoid i hi 214 (by decide),avoid i hi 213 (by decide),
        avoid i hi 224 (by decide),avoid i hi 85 (by decide)])

theorem pipeline_run (pins : Regs T q a k y H s)
    (room : Room T b q H a k y bank ids)
    (data : Values enc T s H ids A Y room.fwd.lanes)
    (kernel : Recipe inner enc T b bank a k y H quota) :
    ∃ t j, Exec (pipeline enc inner) s j t ∧
      ((j+1:ℕ):ℝ) ≤ quota + (flowCost q a k y H:ℝ) ∧
      Region T bank q H a k y s t ∧ Hold s t ∧
      t.reg 224=word b a ∧ t.reg 85=word b k ∧
      Full enc t T.dst H (fun j i => (A*Y) j i) := by
  obtain ⟨u,i,ptr,step,run,cost,fr,saved,r149,r150,state,rng,index,product⟩ :=
    multiply pins room data kernel
  have args := next_ready state r149 r150
  obtain ⟨t,j,flip,price,frame,full,stable⟩ := execute_code args room.rev rng
    (identity_sub index (le_max_left _ _)) (identity_sub index (le_max_right _ _))
    product room.width
  have nextRun : Exec (block next) u 7 (execute next u) := block_exec _ _
  have done : Exec (block finish) t 2 (execute finish t) := block_exec _ _
  refine ⟨_,_,.seq run (.seq nextRun (.seq flip done)),?_,?_,?_,?_,?_,full⟩
  · have price' : (j:ℝ) ≤ (ticks q y a H:ℝ) := by exact_mod_cast price
    unfold flowCost
    push_cast at cost ⊢;linarith only [cost,price']
  · intro z hz hm hw hs hd
    exact (frame _ hs hd hw).trans (fr _ hz hm hw)
  · intro z hz
    exact ((finish_hold t).1 z hz).trans ((stable _ (by unfold Saved;omega) (by omega)).trans
      (((finish_hold u).2 z hz).trans (saved _ hz)))
  · exact (stable 231 (by unfold Saved;decide) (by decide)).trans state.2.2.2.2.2.2.2.2
  · exact (stable 229 (by unfold Saved;decide) (by decide)).trans state.2.2.2.2.2.2.2.1

theorem flow_bound (q a k y H : ℕ) :
    flowCost q a k y H ≤
      (200+120*q)*((area a y H+area a k H)*(H+1)+y*k) := by
  have b1 := bill q a k H
  have b2 := bill q y a H
  have symmetry : area y a H=area a y H := by unfold area;rw [Nat.mul_comm y a];omega
  rw [symmetry] at b2
  have ha : 1+y ≤ area a y H*(H+1) := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos H))
    have pos := Nat.two_pow_pos H
    have pos2 := Nat.zero_le (a*y/(2^H))
    unfold area;omega
  unfold flowCost initCost IndexCopy.rectCost IndexCopy.lineCost
  linarith only [b1,b2,ha,Nat.zero_le (area a k H*(H+1)),Nat.zero_le (y*k),Nat.zero_le (q*y*k)]

end WMI.Search.Gather.Tall
