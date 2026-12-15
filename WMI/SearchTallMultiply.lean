import WMI.SearchTallInputs

/-!
# Running the inner multiplication after the actual compact gather

The output row pitch is not predicted: it is recovered from the
kernel return registers. Only the numerical multiply is parameterized.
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

def Recipe (inner : Cmd) (enc : K ≃ Fin q) (T : Config) (b bank a k y H : ℕ) (quota : ℝ) :=
  ∀ v : State b, Call.Args v (word b T.lease)
      (y*k+k*Rows.parts a (2^H)) T.up 0 (y*k) y k (Rows.parts a (2^H)) →
      ∃ w j ptr step, Exec inner v j w ∧ ((j+1:ℕ):ℝ)≤quota ∧
        Call.Product enc v w (word b T.lease) bank 0 (y*k) y k (Rows.parts a (2^H)) ptr step

def evaluate (enc : K ≃ Fin q) (inner : Cmd) :=
  Cmd.seq (start enc) (.seq (block (launch q)) inner)

def Hold (s t : State b) :=
  ∀ i : Reg, (160 ≤ i.val ∧ i.val<180 ∨ i.val=211) → t.reg i=s.reg i

theorem launch_saves (q : ℕ) (i : Reg) (hi : 160 ≤ i.val ∧ i.val<180 ∨ i.val=211) :
    Rows.saves i (block (launch q))=true := by
  have avoid (j : Reg) (hj : j.val<160 ∨ 211<j.val) : i≠j := by rintro rfl;omega
  simp [launch,dims,Rect.ceilSetup,Rows.saves,Rows.silent,block,avoid 10 (by decide),
    avoid 11 (by decide),avoid 12 (by decide),avoid 13 (by decide),avoid 14 (by decide),
    avoid 15 (by decide),avoid 16 (by decide),avoid 17 (by decide),avoid 18 (by decide),
    avoid 255 (by decide),avoid 120 (by decide),avoid 124 (by decide),avoid 125 (by decide),
    avoid 50 (by decide),avoid 127 (by decide),avoid 128 (by decide),avoid 129 (by decide),
    avoid 229 (by decide),avoid 231 (by decide)]

theorem StatePins.pass (pins : StatePins T a k y H s) (fr : Call.saved s t) :
    StatePins T a k y H t := by
  obtain ⟨o,d,w,l,h,u,f,m,n⟩ := pins
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rwa [fr _ (by decide) (by decide) (by decide) (by decide)]

theorem multiply (pins : Regs T q a k y H s)
    (room : Room T b q H a k y bank ids)
    (data : Values enc T s H ids A Y room.fwd.lanes)
    (kernel : Recipe inner enc T b bank a k y H quota) :
    ∃ t j ptr step, Exec (evaluate enc inner) s j t ∧
      ((j+1:ℕ):ℝ) ≤ quota + ((initCost q a k y H+26:ℕ):ℝ) ∧
      region T bank q H a k s t ∧ Hold s t ∧
      t.reg 149=word b ptr ∧ t.reg 150=word b step ∧ StatePins T a k y H t ∧
      IndexCopy.RectRoom b q ptr T.table T.table step q T.second y (Rows.parts a (2^H)) id id ∧
      IndexCopy.Index t T.table (max y (Rows.parts a (2^H))) id ∧
      source enc t ptr step H room.rev.lanes id (fun j i => (A*Y) j i) := by
  obtain ⟨u,i,startRun,cost,fr,save,pins',first,second⟩ := inputs pins room data
  obtain ⟨args,state,_,_⟩ := launch_ready pins' room.fwd
  obtain ⟨v,j,ptr,step,run,price,prod⟩ := kernel _ args
  have launchRun : Exec (block (launch q)) u 26 (execute (launch q) u) := block_exec _ _
  have low := room.ord
  have low' := room.ordTile
  have cross := room.slab
  have work := room.cold
  have fit := room.fit
  have frame : region T bank q H a k s v := by
    intro z hz hz' hw
    have outside := prod.2.2.2.2.2.2.2.2.2.2.1
    exact (outside z (by rw [word_exact fit]; exact hz)).trans (fr _ hz hz' hw)
  have saved := prod.2.2.2.2.2.2.2.2.2.1
  refine ⟨_,_,_,_,.seq startRun (.seq launchRun run),?_,frame,?_,prod.1,prod.2.1,
    state.pass saved,?_,?_,?_⟩
  · have cost' : (i:ℝ)≤(initCost q a k y H:ℝ) := by exact_mod_cast cost
    push_cast at price ⊢;linarith only [cost',price]
  · intro z hz
    have eq := saved z (by omega) (by rintro rfl;omega)
      (by rintro rfl;omega) (by rintro rfl;omega)
    exact eq.trans ((Rows.saved launchRun z (launch_saves q z hz)).trans
      (save _ (by unfold Saved;omega) (by omega)))
  · exact resultRoom prod (by rw [word_exact fit];exact cross)
      ((output_size T.second q H a y).trans room.rev.fitSrc) (by omega)
  · intro z hz
    have f : (word b (T.table+z)).val=T.table+z := word_exact (by omega)
    exact (frame _ (.inl (by omega)) (.inl (by omega)) (.inl (by omega))).trans
      (data.2.1 z (by omega))
  exact correction (s:=execute (launch q) u) first second prod fit

end WMI.Search.Gather.Tall
