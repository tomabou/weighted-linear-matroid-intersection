import WMI.GXExportOps

/-! # The numerical export uses the live post-miss dictionaries -/
namespace WMI.PivotCache.Rebase.Register.Export
open WMI.StepTranspose WMI.Packed
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

def pullTicks (q r n H : ℕ) :=
  15 + Select.ticks (n+r) (Rows.stride r q (2^H))
def leftTicks (q r n H : ℕ) :=
  pullTicks q r n H + (8+q*Planes.costPlane (n+r) r H + (12+Compact.ticks r (n+r) q (2^H)))
def rightTicks (q r n H : ℕ) :=
  pullTicks q r n H + (12+Compact.ticks (n+r) r q (2^H))

def Frame (P : Engines e η g h) (r n : ℕ) (side : Bool) (s t : State b) :=
  ∀ z, z.val < (plan P r n b).support side ∨ high P r n b ≤ z.val → t.mem z=s.mem z

theorem pull (R : Safe P Z b H) (C : Pins P r n H s) (I : Present P Z B s H hb)
    (empty : B.Empty) (O : Official B u) (side : Bool) :
    let T := plan P r n b
    ∃ t, Exec (load side) s (pullTicks q r n H) t ∧
      Gather.Outside s t T.base ((n+r)*Rows.stride r q (2^H)) ∧
      Planes.FieldImage e t T.base H (n+r) r hb (values u side) := by
  intro T
  let v := execute (pick side) s
  have img : Present P Z B v H hb := keep_below I (fun _ _ => rfl)
  obtain ⟨h₁,h₂,h₃⟩ := R.capacity
  have base : stop Z q H ≤ T.base :=
    R.place.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans R.base))
  obtain ⟨t,ex,fr,out⟩ := extract img empty O (pick_ready I R.key C side) base
    (R.source.trans (h₂.trans (h₃.trans R.roomy.le)))
  exact ⟨t,.seq (block_exec _ _) ex,fun j hj => fr j hj,out⟩

theorem emit_left (R : Safe P Z b H) (C : Pins P r n H s) (I : Present P Z B s H hb)
    (empty : B.Empty) (O : Official B u) :
    ∃ t k, Exec (left q) s k t ∧ k ≤ leftTicks q r n H ∧ Frame P r n false s t ∧
      Compact.Full e t ((plan P r n b).support false) r (n+r) R.basic.2.2.2
        (fun i j => values u false j i) := by
  let T := plan P r n b
  obtain ⟨v,scan,fr,grid⟩ := pull R C I empty O false
  have cv := C.keep scan (by decide)
  have src : Planes.FieldImage e (execute swap v) T.base H (n+r) r hb (values u false) :=
    fun i j a => grid i j a
  obtain ⟨w,k,ex,fee,fw,Y⟩ := Planes.field_exec e (swap_ready cv)
    R.transposition (values u false) src
  have call : Exec (flip q) v (8+k) w := .seq (block_exec swap v) ex
  have cw := cv.keep call (transpose_ok q)
  have X : Planes.FieldImage e (execute (dense false) w) (middle P r n b) H r (n+r) hb
      (fun i j => values u false j i) := fun i j a => Y i j a
  obtain ⟨t,run,ft,out⟩ := Compact.matrix X (dense_ready R cw false) R.left
  have go : Exec (put false) w (12+Compact.ticks r (n+r) q (2^H)) t := .seq (block_exec _ _) run
  refine ⟨_,_,.seq scan (.seq call go),Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add_left fee _) _) _,?_,out⟩
  intro z hz
  obtain ⟨p₁,p₂⟩ := R.both
  obtain ⟨h₁,h₂,h₃⟩ := R.capacity
  have bound := R.transposition.dstWork
  have right : Planes.endDst (middle P r n b) q H (n+r) r ≤ tile P r n b := by
    have := Nat.two_pow_pos H
    omega
  have limit : tile P r n b + 2^H ≤ high P r n b := by
    have hl := lane_fit R.room.width
    have margin : scale r n ≤ pad r n q :=
      (show scale r n ≤ scale r n^3 by
        simpa using (Nat.pow_le_pow_right (show 0<scale r n by unfold scale;omega) (by decide : 1≤3))).trans
          (Nat.le_mul_of_pos_right _ (by omega))
    exact Nat.add_le_add_left (hl.trans margin) _
  have cap := R.source
  exact (ft _ (by omega)).trans ((fw _ (by omega) (by omega)).trans (fr _ (by omega)))

theorem emit_right (R : Safe P Z b H) (C : Pins P r n H s) (I : Present P Z B s H hb)
    (empty : B.Empty) (O : Official B u) :
    ∃ t, Exec right s (rightTicks q r n H) t ∧ Frame P r n true s t ∧
      Compact.Full e t ((plan P r n b).support true) (n+r) r R.basic.2.2.2 (values u true) := by
  obtain ⟨v,scan,fr,grid⟩ := pull R C I empty O true
  have cv := C.keep scan (by decide)
  have X : Planes.FieldImage e (execute (dense true) v) (plan P r n b).base H (n+r) r hb
      (values u true) := fun i j a => grid i j a
  obtain ⟨t,run,ft,out⟩ := Compact.matrix X (dense_ready R cv true) R.right
  refine ⟨_,.seq scan (.seq (block_exec (dense true) v) run),?_,out⟩
  intro z hz
  have p := R.both.2
  obtain ⟨h₁,h₂,h₃⟩ := R.capacity
  have cap := R.source
  exact (ft _ (by omega)).trans (fr _ (by omega))

end WMI.PivotCache.Rebase.Register.Export
