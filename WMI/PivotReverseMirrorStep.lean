import WMI.PivotReverseMirrorPorts
import WMI.PivotReverseMirrorRoom
import WMI.PivotTwinVStep

/-! The priority mirror is synchronized behind the actual chronological
one-bank issue. The numerical update, capacity policy, labels and
transposed V remain the existing verified programs. The independent
mirror is only written for a right-dictionary issue. -/
namespace WMI.PivotCache.ReverseMirror.Place
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose WMI.Cost
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side Book Pins PairAt Guarded)
open WMI.PivotCache.TwinDual
set_option maxRecDepth 4096
set_option maxHeartbeats 2800000
variable {F : Type} [Field F] {q r n H g h b p a : ℕ} {e : F ≃ Fin q} {η : ℝ}
  {P : Engines e η g h} {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)}
  {B : Book F r n} {s t : State b} {hb : 2^H≤b} {ρ : Equiv.Perm (Fin r)} {x : Bool}

def numerical (B : Book F r n) (perm : Bool → Fin (cols r n) ≃ Fin (cols r n)) :=
  CrossBlock.permute (perm true) (B.cache true)

structure Maps (P : Engines e η g h) (s : State b) (r n H : ℕ) (ρ : Equiv.Perm (Fin r)) : Prop where
  forward : Position.Forward s (map P n) ρ
  backward : Position.Image s (inverse P r n) ρ
  identity : IndexCopy.Index s (packets P r n) (Rows.parts (cols r n) (2^H)) id

structure Live (P : Engines e η g h) (B : Book F r n) (s : State b) (H : ℕ) (hb : 2^H≤b)
    (perm : Bool → Fin (cols r n) ≃ Fin (cols r n)) (ρ : Equiv.Perm (Fin r)) : Prop where
  primal : VBank.Live P B s H hb perm
  selectors : Maps P s r n H ρ
  mirror : Image e ρ (numerical B perm) s (u P n) (baseline P n) H hb

theorem selectors_end (R : Room P (VBank.Z P r n H perm) H b) (hL : 2^H≤n+2) :
    map P n+r≤u P n ∧ inverse P r n+r≤u P n ∧
      packets P r n+Rows.parts (cols r n) (2^H)≤u P n := by
  have h := (sizes (H:=H) R.old hL (R.planes true).qPos).2.2.2.2
  unfold map inverse packets u region
  omega

theorem map_frame (A : Maps P s r n H ρ) (R : Room P (VBank.Z P r n H perm) H b)
    (hL : 2^H≤n+2) (fit : P.cell n≤2^b)
    (fr : ∀ z : Word b, start P n≤z.val → z.val<u P n → t.mem z=s.mem z) :
    Maps P t r n H ρ := by
  obtain ⟨z₀,z₁,z₂⟩ := selectors_end R hL
  have w : u P n≤2^b := by
    have z := limit_cell P R.old
    unfold u limit region at *
    omega
  constructor
  · intro i
    have h : map P n+i.val<u P n := by have := i.isLt;omega
    rw [fr _ (by rw [word_exact (h.trans_le w)];unfold map;omega) (by rw [word_exact (h.trans_le w)];exact h)]
    exact A.forward i
  · exact A.backward.frame (fun a lo hi => fr a (by unfold inverse at lo;omega) (hi.trans_le z₁))
  · intro i hi
    have h : packets P r n+i<u P n := by omega
    rw [fr _ (by rw [word_exact (h.trans_le w)];unfold packets;omega) (by rw [word_exact (h.trans_le w)];exact h)]
    exact A.identity i hi

theorem old_frame {D : Cache F r (cols r n)}
    (A : Image e ρ D s (u P n) (baseline P n) H hb)
    (R : Room P (VBank.Z P r n H perm) H b) (hL : 2^H≤n+2) (fit : P.cell n≤2^b)
    (cap : D.history.length≤r+1) (fr : ∀ z : Word b, start P n≤z.val → t.mem z=s.mem z) :
    Image e ρ D t (u P n) (baseline P n) H hb := by
  have Z := ordered R hL
  have k := limit_cell P R.old
  have Bfit : baseline P n+cols r n*Rows.stride r q (2^H)≤2^b :=
    (Z.2.2.2.1.trans ((Nat.le_add_right _ _).trans (Z.2.2.2.2.trans ((Nat.le_add_right _ _).trans (k.trans fit)))))
  refine ⟨?_,CrossBlock.BaseTranspose.keep A.base Bfit ?_⟩
  · intro i j l hl
    apply PlaneTerm.enc_keep e _ _ (A.u i j l hl)
    · have Ji : j.val≤r := by have := j.isLt;omega
      have J := Nat.mul_le_mul_right q (Nat.succ_le_succ Ji)
      rw [Nat.succ_mul] at J
      change j.val*q+q≤Start.leftStride q r at J
      have X := Nat.mul_le_mul_right (Start.leftStride q r) (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at X
      have X' : r*Start.leftStride q r≤(r+1)*Start.leftStride q r :=
        Nat.mul_le_mul_right _ (Nat.le_succ r)
      have t := Z.2.1.trans ((Nat.le_add_right _ _).trans (Z.2.2.1.trans ((Nat.le_add_right _ _).trans Bfit)))
      omega
    · intro a ax _
      apply fr
      unfold u region at ax
      omega
  · intro a sa ea
    apply fr
    unfold baseline region at sa
    omega

theorem high_of_step (R : Room P (VBank.Z P r n H perm) H b) (hL : 2^H≤n+2)
    (X : VBank.Frame P r n H perm x s t) :
    ∀ z : Word b, start P n≤z.val → t.mem z=s.mem z := by
  intro z hz
  have key := reverse_before R hL
  have allBank := (R.bankStop x).trans key
  have rev := (R.revStop x).trans key
  have lab := (R.old.range x false).trans ((R.bankOrder false).trans ((R.bankStop false).trans key))
  have v' : VBank.addr P n x+PlaceFixed.slabWidth q n≤start P n := by
    unfold start PlaceFixed.slabBase VBank.addr VBank.slot
    cases x <;> simp only [Bool.false_eq_true,ite_false,ite_true,PlaceFixed.slabBase] <;> omega
  exact X z (Or.inr (lab.trans hz)) (Or.inr (allBank.trans hz)) (Or.inr (rev.trans hz)) (Or.inr (v'.trans hz))

theorem low_primal (A : VBank.Live P B s H hb perm) (sl : B.slack)
    (fit : P.cell n≤2^b)
    (fr : ∀ z : Word b, z.val<start P n → t.mem z=s.mem z) (hL : 2^H≤n+2) :
    VBank.Live P B t H hb perm := by
  let R := A.axes.room
  refine ⟨VBank.axes_keep A.axes (fun z hz=>fr z (hz.trans_le (reverse_before R hL))),?_⟩
  intro x i j sym
  let V := VBank.addr P n x
  let ds := ReverseV.stride r q H
  have m : i.val≤r := by
    have z := sl x
    have w := i.isLt.trans_le (CrossBlock.permute_length (perm x) (B.cache x)).le
    unfold blockSize at z
    have u := Nat.sqrt_le_self r
    omega
  have cs : i.val/(2^H)*q+q≤ds := ReverseV.slot_bound (q:=q) (H:=H) m
  have J := Nat.mul_le_mul_right ds (Nat.succ_le_of_lt j.isLt)
  rw [Nat.succ_mul] at J
  have hd : (e sym).val<q := (e sym).isLt
  have x0 : V+j.val*ds+i.val/(2^H)*q+(e sym).val<V+(cols r n)*ds := by omega
  have L : V+cols r n*ds≤start P n := by
    have h := PlaceFixed.vTranspose_fits (H:=H) R.old
    unfold V ds VBank.addr ReverseV.stride VBank.slot start PlaceFixed.slabBase
    cases x <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  have L' : start P n≤2^b := by
    have c := (limit_cell P R.old).trans fit
    unfold limit region at c
    omega
  rw [hit,RowMajor.slot_word,
    fr _ (by rw [word_exact (x0.trans_le (L.trans L'))];exact x0.trans_le L)]
  simpa only [hit,RowMajor.slot_word] using A.factor x i j sym

def sync (P : Engines e η g h) := Cmd.seq (setup P) (guarded q h)
def step (P : Engines e η g h) (x : Bool) := Cmd.seq (VBank.step P x)
  (if x then sync P else Cmd.skip)

def syncFee (P : Engines e η g h) (r : ℕ) :=
  setupFee P + regular q h r

def slip (P : Engines e η g h) (r n H k : ℕ) (x : Bool) :=
  if x then syncFee P r+Bank.fires (blockSize r) k*rebuildFee q h r (cols r n) H else 0

theorem sync_exec {i : Fin r} {j : Fin (n+r)}
    (A : VBank.Live P (B.advance true i j) s H hb perm) (sl : B.slack)
    (sl' : (B.advance true i j).slack)
    (F : Maps P s r n H ρ)
    (M : Image e ρ (numerical B perm) s (u P n) (baseline P n) H hb)
    (hL : 2^H≤n+2) (fit : P.cell n≤2^b) (text : (sync P).span<2^b) :
    ∃ t k, Exec (sync P) s k t ∧ k≤slip P r n H (B.cache true).history.length true ∧
      Live P (B.advance true i j) t H hb perm ρ ∧ Bank.Controls s t ∧
      (∀ z : Word b, z.val<start P n ∨ PlaceFixed.slabBase P n 4≤z.val → t.mem z=s.mem z) := by
  let C := numerical B perm
  let O := CrossBlock.relabel (perm true) ((B.cache true).prepare i ((B.layout true).free j))
  let T := B.advance true i j
  let R := A.axes.room
  have txt := text
  simp only [sync,Cmd.span] at txt
  obtain ⟨v,S,vm,U,UV,vc⟩ := setup_exec A.axes
  have hafter : numerical T perm=Bank.afterLimit (C.push O) := by
    have H : T.cache true=Bank.afterLimit ((B.cache true).push ((B.cache true).prepare i ((B.layout true).free j))) := by
      simp only [T,Book.advance,Book.limit_count,Book.exchange,Book.put,Function.update_self]
    change CrossBlock.permute (perm true) (T.cache true)=_
    rw [H,←Bank.afterLimit_permute,CrossBlock.permute_push]
    rfl
  have cnt : C.history.length=(B.cache true).history.length := CrossBlock.permute_length _ _
  have cap : C.history.length≤r := by
    have t := sl true
    unfold blockSize at t
    have f := Nat.sqrt_le_self r
    omega
  have qfit := R.qfit
  have rfit := R.rfit
  have top := bank_before R hL
  have O₁ := ordered R hL
  have O₂ := end_aligned R hL
  have tf : tile P n+2^H≤2^b := O₁.2.2.2.2.trans ((Nat.le_add_right _ _).trans ((limit_cell P R.old).trans fit))
  have BF : baseline P n+cols r n*Rows.stride r q (2^H)≤2^b :=
    O₁.2.2.2.1.trans ((Nat.le_add_right _ _).trans tf)
  have CV : Bank.Suspended e (Bank.afterLimit (C.push O)) v (Nat.two_pow_pos H) hb h n := by
    rw [←hafter]
    exact (A.axes.one true).packed.frame (fun a _ _=>congrFun vm a)
  have MM := old_frame M R hL fit (cap.trans (Nat.le_succ _)) (fun a _=>congrFun vm a)
  have FF := map_frame F R hL fit (fun a _ _=>congrFun vm a)
  have DU : u P n+(r+1)*Start.leftStride q r≤baseline P n :=
    O₁.2.1.trans ((Nat.le_add_right _ _).trans O₁.2.2.1)
  obtain ⟨t,k,run,_,bill,_,out,tc,fr⟩ := guarded_exec CV ((congrFun vm _).trans A.axes.cols) U UV
    FF.forward FF.identity MM (by omega) cap qfit (by omega)
    (rect R hL fit) (can_transpose R hL fit) (top.trans (Nat.le_add_right _ _))
    (top.trans (Nat.le_add_right _ _)) (top.trans (Nat.le_add_right _ _))
    (top.trans (Nat.le_add_right _ _)) O₁.1 DU BF (by omega)
  have lows (a : Word b) (lo : a.val<u P n) : t.mem a=s.mem a := by
    have s' : u P n≤stage P n := (Nat.le_add_right _ _).trans O₁.2.1
    have b' : u P n≤baseline P n := (Nat.le_add_right _ _).trans DU
    have t' : u P n≤tile P n := b'.trans ((Nat.le_add_right _ _).trans O₁.2.2.2.1)
    exact (fr a (Or.inl lo) (Or.inl (lo.trans_le s')) (Or.inl (lo.trans_le b')) (Or.inl (lo.trans_le t'))).trans (congrFun vm a)
  have under : start P n≤u P n := Nat.le_add_right _ _
  refine ⟨t,setupFee P+k,.seq S run,?_,⟨low_primal A sl' fit (fun z hz=>lows z (hz.trans_le under)) hL,
    map_frame F R hL fit (fun z _ hz=>lows z hz),hafter.symm ▸ out⟩,fun z hz=>(tc z hz).trans (vc z hz),?_⟩
  · simpa [slip,syncFee,cnt,Nat.add_assoc] using Nat.add_le_add_left bill (setupFee P)
  · intro z hz
    rcases hz with lo|hi
    · exact lows z (lo.trans_le under)
    · have h : limit P n≤z.val := (limit_slab P (R.old.pos.trans_le R.old.rank)).trans hi
      have t' := O₁.2.2.2.2.trans h
      have t₀ : tile P n≤z.val := (Nat.le_add_right _ _).trans t'
      exact (fr z (Or.inr (DU.trans ((Nat.le_add_right _ _).trans (O₁.2.2.2.1.trans t₀))))
        (Or.inr (O₁.2.2.1.trans ((Nat.le_add_right _ _).trans (O₁.2.2.2.1.trans t₀))))
        (Or.inr (O₂.trans t₀)) (Or.inr t')).trans (congrFun vm z)


theorem step_exec {i : Fin r} {j : Fin (n+r)} (I : Live P B s H hb perm ρ)
    (width : P.Fits n b) (sl : B.slack) (K : Pins s r n p a) (pair : PairAt s p x i j)
    (hL : 2^H≤n+2) (fit : P.cell n≤2^b) (text : (step P x).span<2^b) :
    ∃ t k v extra, Exec (step P x) s
        (8+24+(changeBill P (VBank.Z P r n H perm) H x B j+k)+(VBank.portFee P+v)+extra) t ∧
      ReverseEager.Receipt q (side g h x) r (cols r n) H (B.cache x).history.length (P.D x) η k ∧
      v≤ReverseV.afterBill q (side g h x) (cols r n) ∧
      extra≤slip P r n H (B.cache x).history.length x ∧
      Live P (B.advance x i j) t H hb perm ρ ∧ (B.advance x i j).slack ∧
      Pins t r n p a ∧ Guarded s t ∧
      (∀ z : Word b, (z.val<start P n ∨ PlaceFixed.slabBase P n 4≤z.val) →
        Off (SlotsInit.index x r n) (SlotsInit.inv x r n+cols r n) z.val →
        Off (TwinDual.start g h n x) (bankEnd P r n H x) z.val →
        Off ((VBank.Z P r n H perm).data x).scan (endReverse ((VBank.Z P r n H perm).data x) q H) z.val →
        Off (VBank.addr P n x) (VBank.addr P n x+PlaceFixed.slabWidth q n) z.val → t.mem z=s.mem z) := by
  let R := I.primal.axes.room
  have txt := text
  simp only [step,Cmd.span] at txt
  obtain ⟨u,k,v,G,receipt,bill,V,sV,frame,Kv,Hv⟩ := VBank.step_exec I.primal width sl K pair hL fit (by omega)
  have high := high_of_step R hL frame
  have SZ : (numerical B perm).history.length≤r+1 := by
    have E := sl true
    rw [numerical,CrossBlock.permute_length]
    unfold blockSize at E
    have := Nat.sqrt_le_self r
    omega
  have M := old_frame I.mirror R hL fit SZ high
  have F := map_frame I.selectors R hL fit (fun a ha _=>high a ha)
  cases x
  · have Eq : numerical (B.advance false i j) perm=numerical B perm := by
      unfold numerical
      rw [Book.untouched B (by decide : true≠false) i j]
    exact ⟨u,k,v,0,.seq G .skip,receipt,bill,Nat.zero_le _,⟨V,F,Eq.symm ▸ M⟩,
      sV,Kv,Hv,fun z _ a b c d=>frame z a b c d⟩
  · have cmdFits : (sync P).span<2^b := by simp [step,Cmd.span] at text;omega
    obtain ⟨t,extra,G',fee,done,ctl,fr⟩ := sync_exec V sl sV F M hL fit cmdFits
    obtain ⟨Kr,Hr⟩ := Kv.controls ctl
    exact ⟨t,k,v,extra,.seq G G',receipt,bill,fee,done,sV,Kr,Hv.trans Hr,
        fun z ho a b c d=>(fr z ho).trans (frame z a b c d)⟩

end WMI.PivotCache.ReverseMirror.Place
