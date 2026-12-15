import WMI.PivotTwinDualCounted
import WMI.PivotTwinBoundary

/-! Actual end-of-Step materialization for both directions. A numerical
miss commits both primal remainders and refreshes the reverse bases.
The packed transpose writes exactly its declared slabs; slot maps,
journal words and accepted search tape remain untouched. -/
namespace WMI.PivotCache.TwinDual
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose WMI.Cost WMI.GX
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side Book)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
variable {F : Type} [Field F] {b q r n H g h d : ℕ}
  {s t : State b} {e : F ≃ Fin q} {B : Book F r n} {η : ℝ}
  {P : Engines e η g h} {Z : Layout r n} {hb : 2^H≤b} {x : Bool}

def force (P : Engines e η g h) (d : ℕ) (x : Bool) :=
  Cmd.seq (keysCode d x) (.seq (block ReverseEager.loadMeta)
    (ReverseRefresh.refill (P.cmd x) (side g h x) q))

def boundary (P : Engines e η g h) (d : ℕ) :=
  Cmd.seq (force P d false) (force P d true)

def Untouched (_P : Engines e η g h) (Z : Layout r n) (H : ℕ) (s t : State b) : Prop :=
  ∀ a : Word b, a.val<start g h n false ∨ stop Z q H≤a.val → t.mem a=s.mem a

noncomputable def forceFee (P : Engines e η g h) (r n H d : ℕ) (x : Bool) : ℝ :=
  (d+20:ℕ)+dues P r n H x

noncomputable def boundaryFee (P : Engines e η g h) (r n H d : ℕ) : ℝ :=
  forceFee P r n H d false+forceFee P r n H d true

theorem force_exec (I : Present P Z B s H hb) (width : P.Fits n b)
    (cap : (B.cache x).history.length≤blockSize r)
    (addr : Z.keys=Bank.ptr d n) (text : (force P d x).span<2^b) :
    ∃ t k, Exec (force P d x) s k t ∧
      ((k+1:ℕ):ℝ)≤forceFee P r n H d x ∧
      Present P Z (B.commit x) t H hb ∧ Untouched P Z H s t ∧ Bank.Controls s t := by
  let S := Z.data x
  have R := I.room
  obtain ⟨v,keys,vm,_,ptr,ctrl⟩ := keys_exec (x:=x) I addr
  let w := execute ReverseEager.loadMeta v
  have run₀ : Exec (block ReverseEager.loadMeta) v 8 w := block_exec _ _
  have wm : w.mem=s.mem := vm
  have J := present_mem I wm
  have C := J.one x
  have below0 : S.headerAddr+25≤start g h n false := R.metaHi x
  have low := below0.trans (R.start_le x)
  have fit : S.headerAddr+25≤2^b :=
    low.trans (((R.bankOrder x).trans (R.bankStop x)).trans R.fit)
  have VM : ReverseEager.Meta v S.headerAddr S.base S.tile H :=
    (I.one x).refresh.keep fit (fun a _ _ => congrFun vm a)
  have ports := ReverseEager.meta_loaded VM ptr
  have pc := text
  simp only [force,Cmd.span] at pc
  have rank := R.old.pos
  have width' := R.old.rank
  have nlo : 1 < Bank.ptr (side g h x) n := R.old.header.trans_le
    ((Nat.le_add_right _ _).trans (R.old.low x))
  have baseHigh : bankTop q r n H g h x≤S.base :=
    (R.ts x).trans (by
      have := R.pack x
      have := R.ut x
      change (Z.data x).scan≤(Z.data x).base
      omega)
  obtain ⟨t,k,f,go,_,price,transpose,native,base,empty,control,_,frame⟩ :=
    ReverseRefresh.refill_exec (P.keep x) (P.pass x) ports (R.planes x) C.packed J.cols (width x)
      rank (by unfold Seed.cols;omega) (by omega) (Twin.size _ _ rank width')
      (by simpa [CrossBlock.permute_length] using cap) R.width (R.ts' x) nlo
      baseHigh (R.tm x) (by omega)
  have head0 : Exec (force P d x) s ((d+12)+(8+(Bank.flushBill (side g h x) k+
      (side g h x+44+f)))) t := .seq keys (.seq run₀ go)
  have pLow : start g h n false≤S.base := (R.prior x).trans (by
    have := R.pack x
    have := R.ut x
    change (Z.data x).scan≤(Z.data x).base
    omega)
  have tLow : start g h n false≤S.tile := (R.prior x).trans (R.temp x)
  have frameLow (a : Word b) (ha : a.val<start g h n false) : t.mem a=s.mem a :=
    (frame _ (Or.inl (ha.trans_le (R.start_le x))) (Or.inl (ha.trans_le pLow))
      (Or.inl (ha.trans_le tLow))).trans (congrFun wm a)
  have upperBase : Planes.endDst S.base q H r (Seed.cols r n)≤endReverse S q H :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have upperTile : S.tile+2^H≤endReverse S q H :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have frameHigh (a : Word b) (ha : stop Z q H≤a.val) : t.mem a=s.mem a :=
    (frame _ (Or.inr ((R.bankStop x).trans ha)) (Or.inr (upperBase.trans ((R.revStop x).trans ha)))
      (Or.inr (upperTile.trans ((R.revStop x).trans ha)))).trans (congrFun wm a)
  have stable : Protected P Z H x s t := by
    intro a _ h₀ h₁
    apply Eq.trans ?_ (congrFun wm a)
    apply frame a h₀
    · rcases h₁ with ha|ha
      · exact Or.inl (ha.trans_le (by have := R.pack x;have := R.ut x;change (Z.data x).scan≤(Z.data x).base;omega))
      · exact Or.inr (upperBase.trans ha)
    · exact h₁.imp (fun l => l.trans_le (R.temp x)) (fun r => upperTile.trans r)
  have lab : SlotsInit.inv x r n+Seed.cols r n≤start g h n false := by
    have j := (SlotsInit.bounds x r n).2
    have l : SlotsInit.stop r n≤start g h n false := R.old.low false
    unfold SlotsInit.inv
    omega
  have offset : (B.commit x).cache x=(B.cache x).flush := by simp [Book.commit,Book.put]
  have shape : (B.commit x).layout = B.layout := by
    funext y
    by_cases e0 : y=x <;> simp [Book.commit,Book.put,e0]
  have eq : (CrossBlock.permute S.perm (B.cache x)).flush=CrossBlock.permute S.perm ((B.commit x).cache x) :=
    (CrossBlock.permute_flush _ _).symm.trans (congrArg (CrossBlock.permute S.perm) offset.symm)
  have fit22 : S.headerAddr+22≤2^b := (show S.headerAddr+22≤S.headerAddr+25 by omega).trans fit
  have low22 : S.headerAddr+22≤start g h n false :=
    (show S.headerAddr+22≤S.headerAddr+25 by omega).trans below0
  have side' : One e (B.commit x) t Z g h H hb x :=
    ⟨eq ▸ native,eq ▸ empty,eq ▸ base,
      by rw [shape];exact PackedPrep.labels_keep (I.one x).labels lab frameLow,
      (I.one x).pos.frame (fun a _ high => frameLow a (high.trans_le (R.mapHi x))),
      (I.one x).append.keep (fun a _ high => frameLow a (high.trans_le low22)) fit22,
      (I.one x).refresh.keep fit (fun a _ high => frameLow a (high.trans_le below0)),
      by rw [offset,shape,Cache.flush_eval];exact (I.one x).eval⟩
  have keys' : metaImage Z t := by
    intro side
    have lim := R.keyhigh
    have fit' : start g h n false≤2^b :=
      ((R.bankOrder false).trans (R.bankStop false)).trans R.fit
    have w₀ := word_exact (b:=b) (show Z.keys+(if side then 2 else 0)<2^b by cases side <;> simp <;> omega)
    have w₁ := word_exact (b:=b) (show Z.keys+(if side then 2 else 0)+1<2^b by cases side <;> simp <;> omega)
    refine ⟨?_,?_⟩
    · rw [frameLow _ (by rw [w₀]; cases side <;> simp <;> omega)]
      exact (I.keys side).1
    · rw [frameLow _ (by rw [w₁]; cases side <;> simp <;> omega)]
      exact (I.keys side).2
  have small : 1<start g h n false := R.old.header.trans_le ((Nat.le_add_right _ _).trans (R.old.low false))
  have big : 1<2^b := by have := Nat.lt_two_pow_self (n:=b);have := R.hB;have := Nat.two_pow_pos H;omega
  have result : Present P Z (B.commit x) t H hb := by
    refine ⟨R,?_,?_,keys',?_⟩
    · rw [frameLow _ (by rw [word_exact (by omega)];omega)]
      exact I.rows
    · unfold Bank.Header at *
      rw [frameLow _ (by rw [word_exact big];exact small)]
      exact I.cols
    · intro y
      by_cases e0 : y=x
      · subst y;exact side'
      · have other := R.one_mem (I.one y) (R.other_mem e0 stable)
        have cache : (B.commit x).cache y=B.cache y := by simp [Book.commit,Book.put,e0]
        refine ⟨?_,?_,?_,?_,other.pos,other.append,other.refresh,?_⟩
        · rw [cache];exact other.packed
        · rw [cache];exact other.u
        · rw [cache];exact other.base
        · rw [shape];exact other.labels
        · rw [cache,shape];exact other.eval
  refine ⟨t,_,head0,?_,result,(fun a h => h.elim (frameLow a) (frameHigh a)),
    fun a ha => (control a ha).trans ((ReverseEager.loadMeta_controls v _ ha).trans (ctrl a ha))⟩
  have bt : (f:ℝ)≤CrossBlock.refreshCharge q r (Seed.cols r n) H := by exact_mod_cast transpose
  unfold forceFee dues ReverseEager.flushUnit Bank.flushBill
  push_cast at price ⊢
  linarith only [price,bt]

theorem boundary_exec (I : Present P Z B s H hb) (width : P.Fits n b) (sl : B.slack)
    (addr : Z.keys=Bank.ptr d n) (text : (boundary P d).span<2^b) :
    ∃ t k, Exec (boundary P d) s k t ∧
      RAM.run (compile (boundary P d)) (k+1) (word b 0) s=some t ∧
      ((k+2:ℕ):ℝ)≤boundaryFee P r n H d ∧ Present P Z B.clear t H hb ∧ B.clear.Empty ∧
      Untouched P Z H s t ∧ Bank.Controls s t := by
  have prog := text
  simp only [boundary,Cmd.span] at prog
  obtain ⟨v,i,a,ca,V,fa,control₀⟩ := force_exec (x:=false) I width (sl false).le addr (by omega)
  have c : ((B.commit false).cache true).history.length≤blockSize r := by
    have h' : ((B.commit false).cache true) = B.cache true := by simp [Book.commit,Book.put]
    rw [h']; exact (sl true).le
  obtain ⟨t,j,b,cb,T,fb,control₁⟩ := force_exec (x:=true) V width c addr (by omega)
  have run : Exec (boundary P d) s (i+j) t := .seq a b
  refine ⟨t,_,run,run.run_compile text,?_,T,B.empty,
    (fun a h => (fb a h).trans (fa a h)),fun a h => (control₁ a h).trans (control₀ a h)⟩
  unfold boundaryFee
  push_cast at ca cb ⊢
  linarith only [ca,cb]

end WMI.PivotCache.TwinDual
