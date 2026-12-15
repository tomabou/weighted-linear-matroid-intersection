import WMI.CostWideOuter
import WMI.PackedRows

/-!
# Located wide-kernel entry

A predicate asserting the existence of a profile somewhere in RAM is
not a usable calling convention: many different, valid arrays may be
present simultaneously. Keep the addresses selected by the producer in
r191 (count followed by original IDs) and r192 (gathered columns).
Neither Gather, the counter initializer, nor the first digit tick
changes them. These are postconditions of the existing programs, not
new inputs. No changes to bytecode or clocks are necessary.
-/
namespace WMI.Cost.WideOuter.Located
open WMI.RAM WMI.Contract WMI.Cold WMI.Packed.Rows
open WMI.TensorPrune WMI.Cost.Wide WMI.Cost.Trace
noncomputable section

variable {F : Type} [Field F] {q b r n d P G i : ℕ} {a : Problem F r n}
variable {e : F → Fin q} {s t u x : State b} {keep : Finset (Fin n)}
variable {lab : Fin keep.card ≃ Kept keep} {ha : a.admissible d}

structure Image (s : State b) (e : F → Fin q) (a : Problem F r n) (d P G : ℕ)
    (lab : Fin keep.card ≃ Kept keep) : Prop where
  data : WideImage.Image s e a d P G lab
  room : Gather.Room b r n keep.card P G
  small : keep.card ≤ r^2
  profile : s.reg 191 = word b P
  columns : s.reg 192 = word b G

omit [Field F] in
theorem Image.yields (I : Image s e a d P G lab) :
    (s.reg 191).val=P ∧ (s.reg 192).val=G ∧ (s.mem (s.reg 191)).val=keep.card := by
  have hi := I.room.endFit
  have hs := I.room.profile
  rw [I.profile,I.columns,I.data.count,word_exact (by omega),word_exact (by omega),
    word_exact (by omega)]
  exact ⟨rfl,rfl,rfl⟩

omit [Field F] in
theorem Image.identified {K : Finset (Fin n)} {l : Fin K.card ≃ Kept K} {Q H : ℕ}
    (I : Image s e a d P G lab) (J : Image s e a d Q H l) :
    P=Q ∧ G=H ∧ keep.card=K.card ∧
    ∀ (i : Fin keep.card) (j : Fin K.card), i.val=j.val → (lab i).val=(l j).val := by
  obtain ⟨p,g,k⟩ := I.yields
  obtain ⟨q,h,k'⟩ := J.yields
  have eq := p.symm.trans q
  clear q
  subst Q
  refine ⟨rfl,g.symm.trans h,k.symm.trans k',?_⟩
  intro i j he
  have lo := I.room.original
  have hp := I.room.profile
  have hi := I.room.endFit
  unfold scratch right left at lo
  have fit : n<2^b := by omega
  have a := I.data.profile i
  rw [he,J.data.profile] at a
  have values := congrArg Fin.val a
  rw [word_exact ((WideImage.label lab i).isLt.trans fit),
    word_exact ((WideImage.label l j).isLt.trans fit)] at values
  exact Fin.ext values.symm

omit [Field F] in
theorem Image.tick (I : Image s e a d P G lab) : Image (execute Counter.tick s) e a d P G lab :=
  ⟨⟨I.data.profile,I.data.h₀,I.data.h₁,I.data.count,I.data.obj,I.data.dummy,
    I.data.left,I.data.right⟩,I.room,I.small,I.profile,I.columns⟩

omit [Field F] in
theorem handoff (R : WideImage.Profiled (r:=r) s t P G lab)
    (k : keep.card ≤ r^2) (copy : Exec Gather.code t (Gather.clocks r keep.card) u)
    (I : WideImage.Image u e a d P G lab)
    (counter : Exec init u (4*(First.top r n d).log2+16) x)
    (mem : x.mem=u.mem) : Image x e a d P G lab := by
  refine ⟨?_,R.room,k,?_,?_⟩
  · constructor <;> simp only [mem]
    exact I.profile
    exact I.h₀
    exact I.h₁
    exact I.count
    exact I.obj
    exact I.dummy
    exact I.left
    exact I.right
  · rw [saved counter _ (by decide),saved copy _ (by decide),R.input.loadP]
  · rw [saved counter _ (by decide),saved copy _ (by decide),R.input.loadG]

/-- The included tick is the whole inter-scale *control* cost;
reset, rearrangement, eligible search and pivots are part of scale,
not postulated free. All output label correspondence uses lab's
actual profile order. -/
structure Kernel (e : F → Fin q) (ha : a.admissible d) (b : ℕ) (scale : Cmd)
    (η tariff : ℝ) where
  Ready : ∀ (keep : Finset (Fin n)) (_lab : Fin keep.card ≃ Kept keep) {i},
    Current a keep d i → State b → Prop
  start : ∀ {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep} {P G} {t : State b},
    Image t e a d P G lab →
    (t.reg 190).val = lengthBits r n d → Ready keep lab (seed keep ha) t
  step : ∀ {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep} {i}
    {m : Current a keep d (i+1)} {s : State b},
    Ready keep lab m s → (s.reg 190).val = i+1 →
    ∃ t k, ∃ R : Wide.Round m, Exec scale (execute Counter.tick s) k t ∧
      (t.reg 190).val = i ∧ Ready keep lab R.finish t ∧
      (k:ℝ) ≤ tariff*ledger R.buffers ((r:ℝ)^η)
  finish : ∀ {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
    {m : Current a keep d 0} {s : State b}, Ready keep lab m s →
    ∃ P S, LiftOutput.Input s P S (WideImage.label lab) (WideImage.basis lab m.b) ∧
      LiftOutput.Room b r keep.card P S

theorem loop_exec {scale : Cmd} {η tariff : ℝ} (K : Kernel e ha b scale η tariff)
    {m : Current a keep d i} (h : K.Ready keep lab m s) (hi : (s.reg 190).val=i) :
    ∃ t k, ∃ c : Wide.Chain a keep d i m,
      Exec (loop scale) s k t ∧ K.Ready keep lab c.finish t ∧
      (k:ℝ) ≤ 5*(i:ℝ)+1+tariff*c.bill η := by
  induction i generalizing s with
  | zero =>
    have hz : s.reg 190 = word b 0 := Fin.ext (by rw [hi,word_val,Nat.zero_mod])
    refine ⟨s,1,.done m,Exec.stop hz,h,?_⟩
    simp [Wide.Chain.bill]
  | succ i ih =>
    have hn : s.reg 190 ≠ word b 0 := by
      intro he;rw [he,word_val,Nat.zero_mod] at hi;omega
    obtain ⟨u,k,R,hu,hcnt,hr,hcost⟩ := K.step h hi
    obtain ⟨t,l,c,ht,hf,hres⟩ := ih hr hcnt
    have hout : Exec (body scale) s (3+k) u := Exec.seq (block_exec Counter.tick s) hu
    refine ⟨t,_,.more R c,Exec.more hn hout ht,hf,?_⟩
    rw [Wide.Chain.bill]
    push_cast
    linarith

end
end WMI.Cost.WideOuter.Located
