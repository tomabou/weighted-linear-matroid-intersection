import WMI.CostProfilePolicy

/-! Whole-tree construction of the actual charged DFS job. The algebraic
residual law and its native callback invoice are the only per-node
algorithmic premise; all leaf, alias, stack, tape-retention and union
instructions are supplied here. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Packed WMI.TensorPrune.Order WMI.TensorPrune.Residual
open WMI.Cost.Merge (OrderedTape)
variable {F : Type} [Field F] {b q i h p d cap bound src bits : ℕ}
variable {s : State b} {g : Layout} {W : Word b → Prop}

theorem build (e : F ≃ Fin q) (P : Policy e g b bits cap bound)
    (residual : Cmd) (fee : ℕ → ℕ) (paid : ResidualContract e g P residual fee)
    (M : Matrix (Fin (height h)) (Fin g.columns) F)
    (V : P.valid i h p d src W) (H : Header g s)
    (A : Cursor s i h p d 0) (I : Resident e s g i src M) :
    ∃ (t : State b) (k : ℕ) (Y : Finset (Fin g.columns)), ∃ tape : OrderedTape t (g.out i) Y,
      Job (callbacks e residual) W i h p d s k t ∧ k≤callbackBill g bits fee h ∧
      Header g t ∧ Plan h M Y ∧ tape.indices.length=Y.card := by
  induction h generalizing i p d s src W with
  | zero =>
    have G := P.scope V
    obtain ⟨t,k,Y,tape,run,hc,head,hkeep,plan,hl,hframe⟩ :=
      leafed_exec e M H A I.matrix.one (G.leafRoom rfl) I.pointer P.half
        G.maskTop G.tapeTop (G.watchLeaf rfl)
    let u := execute mark t
    have O := OrderedTape.keep_mem (v:=u) tape rfl
    exact ⟨u,k,Y,O,.leaf run hkeep,hc,head.mark,plan,O.length_eq⟩
  | succ h ih =>
    have G := P.scope V
    have GChild := G.children
    have ABox := P.arena
    have ha := ABox.ptrFit
    have hm := G.metaTop
    have hs := G.room.stack
    have hpf : g.ptr i<2^b := by
      have := G.cell
      unfold Layout.ptr
      omega
    have pfit : p<2^b := by omega
    have hmip : p<g.ptr i := by unfold Layout.ptr;omega
    have hmil : p<g.ptr (2*i) := by unfold Layout.ptr;omega
    have blockfit : p+1<2^b := by omega
    have hnotAlias (z : Word b) (hz : z=word b (g.ptr i) ∨ matrixBand g q src (height (h+1)) z) :
        z.val≠g.ptr (2*i) := by
      rcases hz with hz|hz
      · rw [hz,word_exact hpf]
        have := G.positive
        unfold Layout.ptr
        omega
      · have hv := G.srcMeta
        unfold matrixBand at hz
        unfold Layout.ptr
        omega
    have hnotPush (z : Word b) (hz : z=word b (g.ptr i) ∨ matrixBand g q src (height (h+1)) z) :
        z.val≠p := by
      rcases hz with hz|hz
      · rw [hz,word_exact hpf]
        omega
      · have hv := G.srcStack
        unfold matrixBand at hz
        omega
    obtain ⟨u,lrun,uH,uK,lptr,lframe⟩ :=
      lefted_exec H A G.room ABox (by omega : 2*i<bound) (by omega) (G.watchAlias (by omega))
    let v := execute push u
    have Au : Cursor u i (h+1) p d 0 := A.keep uK
    have Av : Cursor v (2*i) h (p+1) (d+1) 0 := push_cursor Au G.room
    have VP := P.left V
    have leftSpace := P.scope VP
    have pushOther (z : Word b) (hz : z.val≠p) : v.mem z=u.mem z := by
      rw [push_mem Au,State.write_ne]
      intro hf
      exact hz (by rw [hf,word_exact pfit])
    have hpfL : g.ptr (2*i)<2^b := by unfold Layout.ptr;omega
    have vMatrix : PackedMat e v g src M :=
      I.matrix.frame G.srcFit (fun z hz =>
        (pushOther z (hnotPush z (.inr hz))).trans (lframe z (hnotAlias z (.inr hz))))
    have vI : Resident e v g (2*i) src (top M) := by
      refine ⟨?_,vMatrix.top⟩
      rw [pushOther _ (by rw [word_exact hpfL];omega),lptr,I.pointer]
    obtain ⟨a,ka,S,o,JL,hka,HA,LP,hlen⟩ := ih (top M) VP uH.push Av vI
    have LA := JL.outcome Av leftSpace.room leftSpace.watchStack
    let ia := execute inspect a
    let c := execute turn ia
    have IA := inspected LA.ready blockfit
    have AC := turn_cursor IA.1 G.room
    have cFrame (z : Word b) (hz : z.val≠p) : c.mem z=a.mem z := by
      rw [turn_mem IA.1 IA.2.1,State.write_ne,IA.2.2.2]
      intro hf
      exact hz (by rw [hf,word_exact pfit])
    have cI : Resident e c g i src M := by
      apply I.frame G.srcFit
      intro z hz
      rw [cFrame z (hnotPush z hz),LA.watch z (.inr hz),pushOther z (hnotPush z hz),
        lframe z (hnotAlias z hz)]
    have htape : g.out (2*i)+height h+1<2^b :=
      by have := ABox.out_room (i:=2*i) (by omega) leftSpace.size; omega
    have hLout : p < g.out (2*i) := by
      have := ABox.sep
      unfold Layout.out
      omega
    let oC := OrderedTape.frameBand o (Plan.size_le LP) htape (fun z hz =>
      cFrame z (by unfold tapeBand at hz;omega))
    obtain ⟨y,kr,src',L,oY,rRun,hkr,yH,yK,hP,yI,VY⟩ :=
      paid V HA.turn AC cI LP oC
    let matrixR := (Matrix.of fun j x => lower (col (top M)) (col (bottom M)) L x j)
    let once := execute right y
    have GO := P.scope VY
    have yA : Cursor y i (h+1) (p+1) (d+1) 1 := AC.keep yK
    have AR := right_cursor yA G.room
    have IR : Resident e once g (2*i+1) src' matrixR := yI.frame GO.srcFit (fun _ _ => rfl)
    obtain ⟨f,kf,T,ot,JR,hkf,fH,RP,hL'⟩ := ih matrixR VY yH.right AR IR
    have RA := JR.outcome AR GO.room GO.watchStack
    let pp := execute pop (execute inspect f)
    have pfA := pop_cursor (inspected RA.ready blockfit).1 G.room (inspected RA.ready blockfit).2.1
    have ppMem : pp.mem=f.mem := rfl
    let oL := OrderedTape.frameBand oY (Plan.size_le LP) htape (t:=pp) (fun z hz =>
      (congrFun ppMem z).trans (RA.watch z (.inr hz)))
    let oR := OrderedTape.keep_mem ot ppMem
    have sum : S.card+T.card≤height (h+1) := by
      have L := (Plan.size_le LP)
      have R := (Plan.size_le RP)
      simp only [height]
      omega
    obtain ⟨t,km,oz,mRun,hm,tH,tK,PlanZ,zlen,zframe⟩ :=
      merged_exec M L hP LP RP oL oR fH.pop pfA G.room ABox G.positive GChild
        (sum.trans G.size) P.cols G.tapeTop (W:=W) (fun z hz => by
          have := G.watchMerge (by omega) z hz
          omega)
    have whole : Job (callbacks e residual) W i (h+1) p d s (5+ka+kr+kf+km) t :=
      .node lrun uK (JL.mono (fun z hz => .inl hz)) rRun yK
        (JR.mono (fun z hz => .inl hz)) mRun tK
    refine ⟨t,_,S∪T,oz,whole,?_,tH,PlanZ,oz.length_eq⟩
    rw [callbackBill]
    omega

theorem completed_tree (e : F ≃ Fin q) (P : Policy e g b bits cap bound)
    (residual : Cmd) (fee : ℕ → ℕ) (paid : ResidualContract e g P residual fee)
    (M : Matrix (Fin (height h)) (Fin g.columns) F)
    (V : P.valid i h p 0 src W) (H : Header g s)
    (A : Cursor s i h p 0 0) (I : Resident e s g i src M) :
    ∃ (t : State b) (k : ℕ) (Y : Finset (Fin g.columns)), ∃ tape : OrderedTape t (g.out i) Y,
      Exec (code (callbacks e residual)) s k t ∧
      k≤callbackBill g bits fee h+overhead h+7 ∧
      (∀ a : Word b, W a → t.mem a = s.mem a) ∧ Plan h M Y ∧ tape.indices.length=Y.card := by
  obtain ⟨u,k,Y,o,J,hk,Hu,hp,hl⟩ := build e P residual fee paid M V H A I
  have G := P.scope V
  obtain ⟨run,hf,hw⟩ := run_root J A G.room G.watchStack
  let t := (Op.lit 224 0).exec u
  let ot := OrderedTape.keep_mem (v:=t) o rfl
  exact ⟨t,k+overhead h+7,Y,ot,run,by omega,hw,hp,ot.length_eq⟩

end WMI.Cost.ProfileDriver

