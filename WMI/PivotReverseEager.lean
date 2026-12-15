import WMI.PivotReverseBankMove
import WMI.PivotReverseRefreshBank
import WMI.PivotCapacityCounter
import WMI.PivotMappedBank

/-! One bank's actual reverse-aware update and eager flush decision. -/
namespace WMI.PivotCache.ReverseEager
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose WMI.Cost
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] {b q r n H g N fwd inv mapBase spill scan ub bb tile : ℕ}
  {s t : State b} {e : F ≃ Fin q} {C : Cache F r (r+n)}
  {i : Fin r} {j : Fin n} {z : WMI.GX.Layout (Fin (r+n)) (Fin n) F r}
  {P : Fin (r+n) ≃ Fin (r+n)}

structure Meta (s : State b) (spill bb tile H : ℕ) : Prop where
  base : s.mem (word b (spill+22))=word b bb
  work : s.mem (word b (spill+23))=word b tile
  depth : s.mem (word b (spill+24))=word b H

theorem Meta.keep (K : Meta s spill bb tile H) (fit : spill+25≤2^b)
    (fr : ∀ a : Word b, spill+22≤a.val → a.val<spill+25 → t.mem a=s.mem a) :
    Meta t spill bb tile H := by
  have step (d : ℕ) (hd : 22≤d) (h : d<25) :
      t.mem (word b (spill+d))=s.mem (word b (spill+d)) := by
    have w := word_exact (b:=b) (show spill+d<2^b by omega)
    exact fr _ (by rw [w];omega) (by rw [w];omega)
  exact ⟨(step 22 (by decide) (by decide)).trans K.base,
    (step 23 (by decide) (by decide)).trans K.work,(step 24 (by decide) (by decide)).trans K.depth⟩

def loadMeta : List Op :=
  [.lit 150 22,.lit 151 1,.alu .add 150 211 150,
    .load 243 150,.alu .add 150 150 151,.load 244 150,.alu .add 150 150 151,.load 245 150]

theorem meta_loaded (K : Meta s spill bb tile H) (ptr : s.reg 211=word b spill) :
    ReverseRefresh.Port (execute loadMeta s) bb tile H := by
  have atA : Bin.eval .add (s.reg 211) (word b 22)=word b (spill+22) := by rw [ptr,wAdd]
  have next (k : ℕ) : Bin.eval .add (word b (spill+k)) (word b 1)=word b (spill+(k+1)) := by
    rw [wAdd,Nat.add_assoc]
  refine ⟨?_,?_,?_⟩
  · change s.mem (Bin.eval .add (s.reg 211) (word b 22))=_
    rw [atA,K.base]
  · change s.mem (Bin.eval .add (Bin.eval .add (s.reg 211) (word b 22)) (word b 1))=_
    rw [atA,next,K.work]
  · change s.mem (Bin.eval .add (Bin.eval .add (Bin.eval .add (s.reg 211) (word b 22))
      (word b 1)) (word b 1))=_
    rw [atA,next,next,K.depth]

theorem loadMeta_saves (x : Reg) (h : x≠150) (h2 : x≠151) (a : x≠243) (d : x≠244)
    (c : x≠245) : Rows.saves x (block loadMeta)=true := by
  simp [loadMeta,block,Rows.saves,Rows.silent,h,h2,a,d,c]

theorem loadMeta_controls (s : State b) : Bank.Controls s (execute loadMeta s) := by
  intro x hx
  have ne (j : Reg) (hj : ¬Bank.Control j) : x≠j := by intro eq;subst x;exact hj hx
  exact Rows.saved (block_exec loadMeta s) x (loadMeta_saves x (ne _ (by decide)) (ne _ (by decide))
    (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)))

def code (e : F ≃ Fin q) (inner : Cmd) (g : ℕ) :=
  Cmd.seq (Bank.mappedReverse e g) (.seq (block loadMeta) (ReverseRefresh.maybeRefill inner g q))

inductive Receipt (q g r n H live : ℕ) (D η : ℝ) : ℕ → Prop
  | light (h : live+1<blockSize r) : Receipt q g r n H live D η (Bank.probeBill g r+1)
  | heavy {a b : ℕ} (h : live+1=blockSize r)
      (prime : ((a+1:ℕ):ℝ)≤D*n*(r:ℝ)^(1+η)/(2^H:ℕ))
      (transposed : b≤CrossBlock.refreshCharge q r n H) :
      Receipt q g r n H live D η (Bank.probeBill g r+(1+(Bank.flushBill g a+(g+44+b))+1))

def Frame (s t : State b) (g N q r n H fwd inv scan ub k bb tile lease : ℕ) : Prop :=
  ∀ a : Word b, (a.val<fwd ∨ inv+n≤a.val) →
    (a.val<Bank.ptr g N ∨ Bank.top (Bank.raw g N) q r n (2^H)+(N+2)^lease≤a.val) →
    (a.val<scan ∨ scan+r≤a.val) →
    (a.val<ub+k*Rows.stride r q (2^H) ∨ ub+(k+1)*Rows.stride r q (2^H)≤a.val) →
    (a.val<bb ∨ Planes.endDst bb q H r n≤a.val) →
    (a.val<tile ∨ tile+2^H≤a.val) → t.mem a=s.mem a

theorem exec {inner : Cmd} {grid cw lease : ℕ} {η D : ℝ}
    (keep : FlushBoot.Keeps inner) (pass : FlushBoot.Pass e grid η inner cw lease D)
    (R₀ : Planes.Room b q (ReverseRefresh.src g N q r (r+n)) bb tile H r (r+n))
    (B : Bank.Suspended e (CrossBlock.permute P C) s (Nat.two_pow_pos H) R₀.lanes g N)
    (head : Bank.Header s N) (hk : C.history.length<blockSize r)
    (A : Labels.Args s fwd inv i j) (I : Labels.Image s fwd inv z.labels)
    (M : Position.Image s mapBase P) (mPtr : s.reg 99=word b mapBase)
    (lo : inv+(r+n)≤mapBase) (hi : mapBase+(r+n)≤Bank.ptr g N) (fwd1 : 1<fwd)
    (eval : C.eval=z.A)
    (T : ReverseMove.Header s spill (Bank.raw g N) scan ub r q (2^H))
    (Q : Meta s spill bb tile H) (tPtr : s.reg 211=word b spill)
    (metaBand : (spill+25≤fwd ∨ inv+(r+n)≤spill) ∧ spill+25≤Bank.ptr g N)
    (R : ReverseU.Room b q r (2^H) (Bank.raw g N) scan ub C.history.length)
    (sep : Bank.top (Bank.raw g N) q r (r+n) (2^H)≤scan)
    (baseHigh : ub+(C.history.length+1)*Rows.stride r q (2^H)≤bb)
    (baseFit : bb+(r+n)*Rows.stride r q (2^H)≤2^b)
    (workHigh : Bank.top (Bank.raw g N) q r (r+n) (2^H)≤tile)
    (U : ReverseU.Image e (CrossBlock.permute P C) s ub (2^H) (Nat.two_pow_pos H) R₀.lanes)
    (V : CrossBlock.BaseTranspose e (CrossBlock.permute P C) s bb (2^H) (Nat.two_pow_pos H) R₀.lanes)
    (hw : Contract.wordBits cw N≤b) (hr : 0<r) (hrN : r≤N+1) (hn : r+n≤(N+2)^grid)
    (hl : 2^H≤logUnit (r+n)) (hoff : Bank.top (Bank.raw g N) q r (r+n) (2^H)≤(N+2)^grid)
    (text : (code e inner g).span<2^b) :
    let E := Bank.afterLimit (C.push (C.prepare i (z.free j)))
    ∃ t k, Exec (code e inner g) s (Bank.reverseBill q g r C.history.length (r+n) (2^H)
        (z.free j).val (P.symm (z.free j)).val+(8+k)) t ∧
      RAM.run (compile (code e inner g))
        (Bank.reverseBill q g r C.history.length (r+n) (2^H)
          (z.free j).val (P.symm (z.free j)).val+(8+k)+1) (word b 0) s=some t ∧
      Receipt q g r (r+n) H C.history.length D η k ∧
      Bank.Suspended e (CrossBlock.permute P E) t (Nat.two_pow_pos H) R₀.lanes g N ∧
      ReverseU.Image e (CrossBlock.permute P E) t ub (2^H) (Nat.two_pow_pos H) R₀.lanes ∧
      CrossBlock.BaseTranspose e (CrossBlock.permute P E) t bb (2^H) (Nat.two_pow_pos H) R₀.lanes ∧
      Labels.Image t fwd inv (z.swap i j).labels ∧ Position.Image t mapBase P ∧
      E.eval=(z.swap i j).A ∧ E.history.length<blockSize r ∧
      Bank.Header t N ∧ Bank.Controls s t ∧
      ReverseMove.Header t spill (Bank.raw g N) scan ub r q (2^H) ∧ Meta t spill bb tile H ∧
      t.reg 211=word b spill ∧
      Frame s t g N q r (r+n) H fwd inv scan ub C.history.length bb tile lease := by
  let E := Bank.afterLimit (C.push (C.prepare i (z.free j)))
  have argBand : spill+22≤fwd ∨ inv+(r+n)≤spill ∧ spill+22≤Bank.ptr g N :=
    metaBand.1.imp (fun h => by omega) (fun h => ⟨h,by have := metaBand.2;omega⟩)
  obtain ⟨v,pivot,ready,RU,RB,Vmap,Mmap,ev,cap,hd,control,meta',ptr',outer⟩ :=
    Bank.mappedReverse_exec B head hk A I M mPtr lo hi fwd1 eval T tPtr argBand R sep baseHigh baseFit U V
  let w := execute loadMeta v
  have ew : Exec (block loadMeta) v 8 w := block_exec _ _
  have memW : w.mem=v.mem := rfl
  have cPtr : 1<Bank.ptr g N := fwd1.trans_le ((Nat.le_add_right _ _).trans
    (I.bound.lo.trans ((Nat.le_add_right _ _).trans (lo.trans (by omega)))))
  have below : inv+(r+n)≤Bank.ptr g N := lo.trans (by omega)
  have above := Bank.raw_le (Bank.raw g N) q r (r+n) (2^H)
  have rawFit : Bank.raw g N≤2^b := by
    have := R.space; have := R.order; have := R.endFit; omega
  have bankFit : Bank.ptr g N≤2^b := (Nat.le_add_right _ _).trans rawFit
  have fitMeta : spill+25≤2^b := metaBand.2.trans bankFit
  have safeLo : Bank.ptr g N≤scan := (Nat.le_add_right _ _).trans (above.trans sep)
  have ubLo : Bank.ptr g N≤ub := safeLo.trans (by have := R.order;omega)
  have bbLo : Bank.ptr g N≤bb := ubLo.trans (by omega)
  have tileLo : Bank.ptr g N≤tile := (Nat.le_add_right _ _).trans (above.trans workHigh)
  have qV : Meta v spill bb tile H := Q.keep fitMeta (fun x hlo hhi =>
    outer x (metaBand.1.imp (fun h => hhi.trans_le h) (fun h => h.trans (by omega)))
      (Or.inl (hhi.trans_le metaBand.2)) (Or.inl (hhi.trans_le (metaBand.2.trans safeLo)))
      (Or.inl (hhi.trans_le (metaBand.2.trans (ubLo.trans (Nat.le_add_right _ _))))))
  have ports := meta_loaded qV ptr'
  have ww := ready.frame (t:=w) (fun x _ _ => congrFun memW x)
  have ptrW : w.reg 211=word b spill :=
    (Rows.saved ew 211 (loadMeta_saves _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans ptr'
  have bW : CrossBlock.BaseTranspose e _ w bb (2^H) (Nat.two_pow_pos H) R₀.lanes :=
    CrossBlock.BaseTranspose.keep RB baseFit (fun x _ _=>congrFun memW x)
  have ruFit : ub+(CrossBlock.permute P (C.push (C.prepare i (z.free j)))).history.length*
      Rows.stride r q (2^H)≤2^b := by simpa [Cache.push,CrossBlock.permute_length] using R.endFit
  have uW := ReverseMove.u_keep RU ruFit (fun x _ _=>congrFun memW x)
  have pc := text
  simp only [code,Cmd.span] at pc
  obtain ⟨t,k,guard,_,done,both,uDone,count,equality,control',ptrDone,frame,receipt⟩ :=
    ReverseRefresh.maybeRefill_exec keep pass ports R₀ ww hd hw hr (by omega) hrN hn
      (by simpa [CrossBlock.permute_length] using cap) hl hoff cPtr
      (sep.trans (by have := R.order;omega)) workHigh bW uW (by omega)
  have eq := Bank.afterLimit_permute (P:=P) (C:=C.push (C.prepare i (z.free j)))
  have run : Exec (code e inner g) s _ t := .seq pivot (.seq ew guard)
  have fr (x : Word b) (hx : x.val<Bank.ptr g N) : t.mem x=v.mem x :=
    (frame x (Or.inl hx) (Or.inl (hx.trans_le bbLo)) (Or.inl (hx.trans_le tileLo))).trans (congrFun memW x)
  have re : Receipt q g r (r+n) H C.history.length D η k := by
    rcases receipt with ⟨h,kEq,_⟩|⟨h,f,p,kEq,bill,tr⟩
    · rw [kEq]
      exact .light (by simpa [CrossBlock.permute_length,Cache.push] using h)
    · rw [kEq]
      exact .heavy (by simpa [CrossBlock.permute_length,Cache.push] using h) bill tr
  refine ⟨t,k,run,run.run_compile text,re,eq ▸ done,eq ▸ uDone,eq ▸ both,
    PackedPrep.labels_keep Vmap below fr,Mmap.frame (fun x _ hx => fr x (hx.trans_le hi)),
    Bank.afterLimit_eval.trans ev,by simpa [eq,CrossBlock.permute_length,E] using count,
    ?_,(fun x hx => (control' x hx).trans ((loadMeta_controls v _ hx).trans (control x hx))),
    meta'.keep (fun x _ h => fr x (h.trans_le (by have := metaBand.2;omega))) (by omega),
    qV.keep fitMeta (fun x _ hx => fr x (hx.trans_le metaBand.2)),ptrDone.trans ptrW,?_⟩
  · unfold Bank.Header at *
    rw [fr _ (by rw [word_exact (by have := R₀.lanes; have := Nat.two_pow_pos H; have := Nat.lt_two_pow_self (n:=b);omega)];exact cPtr)]
    exact hd
  · intro x h₀ h₁ h₂ h₃ h₄ h₅
    exact (frame x h₁ h₄ h₅).trans ((congrFun memW x).trans
      (outer x h₀ (h₁.imp id (fun h => (Nat.le_add_right _ _).trans h)) h₂ h₃))

end WMI.PivotCache.ReverseEager
