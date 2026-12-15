import WMI.CostProfileFromSorted

/-! One native selector from the already sorted label tape to the
actual compact-gather interface. The only unimplemented node action
is parameterized explicitly as the weighted-profile residual. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Contract WMI.Cold WMI.Packed WMI.Packed.Walk WMI.TensorPrune WMI.TensorPrune.Order
variable {F : Type} [Field F] {b q r n d : ℕ} {a : Problem F r n}

def selectorCmd (e : F ≃ Fin q) (residual : Cmd) : Cmd :=
  .seq (fromSorted e) (.seq (Boot.code q) (.seq (Zero.code e)
    (.seq (block (guardOps q)) (.seq (code (callbacks e residual)) handoff))))

def selectorBill (e : F ≃ Fin q) (r n h l : ℕ) (fee : ℕ → ℕ) : ℕ :=
  let v := Setup.layout q r n
  let g := guardLayout (Boot.layout v q n (2^h) h (2^l)) q
  (155+40*q+12*(35+Tape.cost (Image.codec e)))*n*r*Nat.sqrt r +
    (41+5*h+7*l) + (16+(3*q+4)*Zero.count v r n (2^h)) +
    2 + (callbackBill g l fee h+overhead h+7) + 13

structure SelectorRoom (b q r n : ℕ) : Prop where
  tensor : TensorRoom b q r n
  word : 1<b
  power : 2*(r*r)≤2^b
  tail : ∀ h, r*r≤2^h → 2^h<2*(r*r) →
    Boot.finish (Setup.layout q r n) q n (2^h) h+q+WMI.Cost.Gather.size r*r^2<2^b

def Supply (e : F ≃ Fin q) (b r n : ℕ) (residual : Cmd) (fee : ℕ → ℕ) :=
  ∀ h l, r*r≤2^h → 2^h<2*(r*r) →
    let v := Setup.layout q r n
    let g := guardLayout (Boot.layout v q n (2^h) h (2^l)) q
    ∀ C : AnyAllocation e g b l (Boot.stack v q n (2^h)) h,
      ResidualContract e g C.policy residual fee

theorem selector_execution (e : F ≃ Fin q) (residual : Cmd) (fee : ℕ → ℕ)
    (ha : a.admissible d) (R : SelectorRoom b q r n)
    (native : Supply e b r n residual fee) {start s : State b} {ord : Equiv.Perm (Fin n)}
    (H : Prepare.Inv e a d (n+r) start) (sort : Radix.SortOutput start s a ord) :
    ∃ (t : State b) (k h l : ℕ) (keep : Finset (Fin n)) (P G : ℕ),
    ∃ lab : Fin keep.card ≃ WMI.Cost.Wide.Kept keep,
      Exec (selectorCmd e residual) s k t ∧ k≤selectorBill e r n h l fee ∧
      r*r≤2^h ∧ 2^h<2*(r*r) ∧ 2^l<b ∧ b≤2^l*2 ∧
      keep.card≤r^2 ∧ ReplacementProfile (ProfileOrder.columns a.left ord)
        (ProfileOrder.columns a.right ord) (a.weight ∘ ord) keep ∧
      ProfileOrder.Selection start t ord keep lab r P G := by
  let v := Setup.layout q r n
  have fits := R.tail
  have hFit (h : ℕ) (H₁ : r*r≤2^h) (H₂ : 2^h<2*(r*r)) : Boot.finish v q n (2^h) h<2^b := by
    have H := fits h H₁ H₂
    change Boot.finish v q n (2^h) h+q+Gather.size r*r^2<2^b at H
    omega
  have hRaw : scratch r n<2^b := by
    have H := (Setup.size_upper (q:=q) ha.1 ha.2.1).trans_lt R.tensor.tensor
    dsimp [v,Setup.layout,Radix.layout] at H
    omega
  have raw := Radix.prepared_input H ha.2.2.1 hRaw
  obtain ⟨u,j,hu,hj,gABI,U⟩ := fromSorted_exec e ha H sort R.tensor
  obtain ⟨c,k,h,l,hc,hk,hRZ,hZ,hHalf,hHalf₂,cCur,cHead,cArena,cRoom,cPtr,cFrame,cOrder⟩ :=
    Boot.boot_exec (q:=q) v gABI ha.1 R.word hFit R.power
  let g₀ := Boot.layout v q n (2^h) h (2^l)
  let g := guardLayout g₀ q
  let p₀ := Boot.stack v q n (2^h)
  let M := paddedInput (ProfileOrder.columns a.left ord) (ProfileOrder.columns a.right ord)
    (h:=h) (by simpa only [height_eq] using hRZ)
  have gpLo : p₀≤g₀.ptr 1 := by
    change p₀≤p₀+h+1
    omega
  have gcFit : g₀.ptr 1<2^b := by
    have X : g₀.metadata+2*2^h<2^b := cArena.ptrFit
    have : 0<2^h := Nat.two_pow_pos h
    unfold Layout.ptr
    omega
  have startLo : Radix.frameEnd r n + n≤p₀ := by
    dsimp [p₀,Boot.stack,v,Setup.layout,Radix.frameEnd,Radix.layout]
    omega
  have frameU (z : Word b) (hz : z.val<p₀) : c.mem z=u.mem z := by
    apply cFrame z
    intro q
    rw [q] at hz
    exact (not_lt_of_ge gpLo) hz
  have frameC (z : Word b) (hz : z.val<Radix.frameEnd r n) : c.mem z=start.mem z :=
    (frameU z (by omega)).trans (U.frame z hz)
  have pFit := cRoom.stack
  have suFit : Zero.atStart v q r n≤p₀ := by
    unfold Zero.atStart p₀ Boot.stack
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hRZ) _
  have hMat : PackedMat e c g₀ v.tensor (Zero.flatInput (ProfileOrder.columns a.left ord)
      (ProfileOrder.columns a.right ord)) :=
    (Zero.sorted_flat (h:=h) (bits:=l) e a ord U).frame (suFit.trans (by omega))
      (fun z hz => frameU z (by exact hz.2.trans_le suFit))
  have hmemR : c.mem (word b 0)=word b r := by
    rw [frameC _ (by simp;unfold Radix.frameEnd scratch Cold.right left;omega)]
    exact raw.rows
  have hL : v.lanes≤b := R.tensor.lanes
  have hhH : r*r≤height h := by simpa [height_eq] using hRZ
  have cHead' : Header (Boot.layout v q n (height h) h (2^l)) c := by simpa [height_eq] using cHead
  have cPtr' : c.mem (word b ((Boot.layout v q n (height h) h (2^l)).ptr 1))=word b v.tensor := by
    simpa [height_eq] using cPtr
  have cMat' : PackedMat e c (Boot.layout v q n (height h) h (2^l)) v.tensor
      (Zero.flatInput (ProfileOrder.columns a.left ord) (ProfileOrder.columns a.right ord)) := by
    exact hMat
  obtain ⟨z,hz,zFrame,zH,zKeep,zI⟩ := Zero.pad_resident e v (ProfileOrder.columns a.left ord)
    (ProfileOrder.columns a.right ord) hhH cHead' hmemR cPtr' cMat' hL
    (by have := R.word;omega) (by simpa [height_eq] using hFit h hRZ hZ)
  let f := execute (guardOps q) z
  have zHead : Header g₀ z := by simpa [height_eq] using zH
  have ⟨hf,fH,fMem,fReg⟩ := guard_exec (q:=q) zHead
  have Cf : Cursor f 1 h p₀ 0 0 := by
    have fu (j : Reg) (H : 220 ≤ j.val ∧ j.val≤226) : f.reg j=c.reg j :=
      (fReg j (by intro e;rw [e] at H;omega) (by intro e;rw [e] at H;omega)).trans
        (zKeep j (.inr (by omega)))
    exact ⟨(fu 220 (by decide)).trans cCur.node,(fu 221 (by decide)).trans cCur.rank,
      (fu 222 (by decide)).trans cCur.top,(fu 223 (by decide)).trans cCur.depth,
      (fu 224 (by decide)).trans cCur.run,(fu 225 (by decide)).trans cCur.mode,
      (fu 226 (by decide)).trans cCur.one⟩
  have Bfit : Boot.finish v q n (2^h) h+q+Gather.size r*r^2<2^b := fits h hRZ hZ
  have C : AnyAllocation e g b l p₀ h :=
    guard_allocation e v (Nat.sqrt_pos.mpr ha.1) hL R.tensor.width R.word hHalf hHalf₂ (by omega)
  have fI : Resident e f g 1 v.tensor M := by
    let gg := Boot.layout v q n (height h) h (2^l)
    have f' : Resident e f gg 1 v.tensor M := by
      exact zI.frame (by change Boot.stack v q n (height h)≤2^b;rw [height_eq];omega)
        (fun a ha => congrFun fMem a)
    exact ⟨by simpa [gg,g,g₀,guardLayout,Layout.ptr,height_eq] using f'.pointer,f'.matrix⟩
  have initialEq : v.tensor+height h*rowWords g q=p₀ := by
    change v.tensor+height h*(Input.packets v n*q)=p₀
    rw [height_eq]
    rfl
  have V := C.initial initialEq
  obtain ⟨w,wk,keep,tape,wr,wc,wHead,wFrame,yP⟩ :=
    completed_tree_headers e C.policy residual fee (native h l hRZ hZ C) M V fH Cf fI
  have frameEnd : Zero.atStart v q r n+Zero.count v r n (height h)*q=p₀ := by
    unfold Zero.atStart Zero.count p₀ Boot.stack
    rw [Nat.mul_assoc (height h-r*r),Nat.add_assoc,←Nat.add_mul,height_eq,show r*r+(2^h-r*r)=2^h by omega]
  have beforeStart : Radix.frameEnd r n+n≤Zero.atStart v q r n := by
    dsimp [Zero.atStart,v,Setup.layout,Radix.frameEnd,Radix.layout]
    omega
  have W0 (z' : Word b) (hplace : z'.val<Zero.atStart v q r n) : w.mem z'=u.mem z' := by
    have hp : z'.val<p₀ := hplace.trans_le suFit
    rw [wFrame _ hp,fMem,zFrame _ (.inl hplace),frameU _ hp]
  have wOrd (j' : Fin n) :
      w.mem (word b ((Radix.layout r n).src+j'.val)) = word b (ord j').val := by
    rw [W0 _ (by
      have H : (Radix.layout r n).src+j'.val < Zero.atStart v q r n := by
        have := j'.isLt
        change Radix.frameEnd r n+j'.val < Zero.atStart v q r n
        omega
      rw [word_exact (H.trans_le (suFit.trans (by omega)))]
      exact H),U.labels]
  have wRaw (z' : Word b) (hp : z'.val<Radix.frameEnd r n) : w.mem z'=start.mem z' :=
    (W0 _ (by omega)).trans (U.frame z' hp)
  have rankW : w.mem (word b 0)=word b r := by
    rw [wRaw _ (by simp;unfold Radix.frameEnd scratch Cold.right left;omega)]
    exact raw.rows
  have colsW : w.mem (word b 1)=word b n := by
    have hb : 1<2^b := Nat.one_lt_two_pow (by have := R.word;omega)
    rw [wRaw _ (by rw [word_exact hb];unfold Radix.frameEnd scratch Cold.right left;omega)]
    exact raw.cols
  obtain ⟨PR,hK⟩ := plan_profile a ord U.ordered hhH keep yP
  have hBefore : (Radix.layout r n).src+n≤g.out 1 := by
    have H := C.base.tapeLo 1
    have P0 : p₀≤g.metadata := by change p₀≤p₀+h;omega
    change Radix.frameEnd r n+n≤g.out 1
    omega
  have gend : g.mask+g.packets+Gather.size r*r^2<2^b := by
    change (g₀.mask+q)+g₀.packets+Gather.size r*r^2<2^b
    change (g₀.mask+g₀.packets)+q+Gather.size r*r^2<2^b at Bfit
    omega
  obtain ⟨t,tRun,tChoice⟩ := hand_selection e C tape wHead rankW colsW hK hRZ wOrd hBefore gend wRaw
  have hz' : Exec (Zero.code e) c (16+(3*q+4)*Zero.count v r n (2^h)) z := by simpa [height_eq] using hz
  refine ⟨t,_,h,l,keep,g.out 1,g.mask+g.packets,tape.enumeration,
    .seq hu (.seq hc (.seq hz' (.seq hf (.seq wr tRun)))),?_,
    hRZ,hZ,hHalf,hHalf₂,hK,PR,tChoice⟩
  change _ ≤ (155+40*q+12*(35+Tape.cost (Image.codec e)))*n*r*Nat.sqrt r +
    (41+5*h+7*l) + (16+(3*q+4)*Zero.count v r n (2^h)) +
    2 + (callbackBill g l fee h+overhead h+7) + 13
  omega

theorem selector (e : F ≃ Fin q) (residual : Cmd) (fee : ℕ → ℕ) (budget : ℝ)
    (ha : a.admissible d) (R : SelectorRoom b q r n)
    (native : Supply e b r n residual fee)
    (bill : ∀ h l, r*r≤2^h → 2^h<2*(r*r) → 2^l<b → b≤2^l*2 →
       (selectorBill e r n h l fee : ℝ)≤budget) :
    ProfileOrder.Selector e a d b (selectorCmd e residual) budget := by
  intro start s ord H sort
  obtain ⟨t,k,h,l,keep,P,G,lab,run,hk,h1,h2,h3,h4,small,rep,sel⟩ :=
    selector_execution e residual fee ha R native H sort
  exact ⟨t,k,keep,P,G,lab,run,(by exact_mod_cast hk : (k:ℝ)≤selectorBill e r n h l fee).trans
    (bill h l h1 h2 h3 h4),small,rep,sel⟩

end WMI.Cost.ProfileDriver

