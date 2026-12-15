import WMI.PivotTwinVStep
import WMI.PivotTwinDualCounted

/-! The chronological queue updates both primal views and Vᵀ. Only the
previous proved eager-flush receipts determine the quotient; auxiliary
Vᵀ instruction cost is charged separately on the same actual trace. -/
namespace WMI.PivotCache.TwinDual.VBank
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose WMI.Cost WMI.GX
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side Book Pins PairAt Guarded)
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
variable {F : Type} [Field F] {b q r n H g h p a : ℕ} {s t : State b}
  {e : F ≃ Fin q} {B T : Book F r n} {η : ℝ} {P : Engines e η g h}
  {hb : 2^H≤b} {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)} {x : Bool}
  {L R : Type} {σ : L ≃ Fin (n+r)} {τ : R ≃ Fin (n+r)}
  {ms : List (Table.Move (Fin r) L)} {ns : List (Table.Move R (Fin r))}

def top (P : Engines e η g h) (n : ℕ) := PlaceFixed.slabBase P n 3

theorem top_cell (P : Engines e η g h) (S : Twin.Space q r n g h) : top P n+2≤P.cell n := by
  have h := PlaceFixed.slab_limit P S
  unfold top PlaceFixed.slabBase at h ⊢
  omega

theorem axes_top (R : Room P (Z P r n H perm) H b) (L : 2^H≤n+2) :
    stop (Z P r n H perm) q H≤top P n :=
  (after R L true).trans (by unfold top addr slot PlaceFixed.slabBase;simp;omega)

def Saved (P : Engines e η g h) (s t : State b) (r n : ℕ) :=
  ∀ z : Word b, z.val<Seed.limit r n ∨
    (SlotsInit.stop r n≤z.val ∧ z.val<start g h n false) ∨ top P n≤z.val → t.mem z=s.mem z

theorem Saved.trans {v : State b} (F : Saved P s t r n) (G : Saved P t v r n) :
    Saved P s v r n := fun z z' => (G z z').trans (F z z')

theorem frame_saved (R : Room P (Z P r n H perm) H b) (L : 2^H≤n+2)
    (F : Frame P r n H perm x s t) : Saved P s t r n := by
  intro z frz
  have stop1 := (R.bankOrder false).trans (R.bankStop false)
  have lowB : SlotsInit.stop r n≤start g h n false := R.old.low false
  have stop2 := R.prior x
  have stop3 := after R L x
  have above : addr P n x+PlaceFixed.slabWidth q n≤top P n := by
    unfold top addr PlaceFixed.slabBase
    cases x <;> simp [slot] <;> omega
  rcases frz with hL | ⟨lo,hi⟩ | hH
  · have low := (SlotsInit.bounds x r n).1
    have aux : z.val<start g h n false := by unfold SlotsInit.stop at lowB;omega
    exact F z (Or.inl (hL.trans_le low)) (Or.inl (aux.trans_le (R.start_le x)))
      (Or.inl (aux.trans_le stop2)) (Or.inl (aux.trans_le (stop1.trans stop3)))
  · have lab := (SlotsInit.bounds x r n).2
    have last : SlotsInit.inv x r n+cols r n≤z.val := by unfold SlotsInit.inv;omega
    exact F z (Or.inr last) (Or.inl (hi.trans_le (R.start_le x)))
      (Or.inl (hi.trans_le stop2)) (Or.inl (hi.trans_le (stop1.trans stop3)))
  · have high : stop (Z P r n H perm) q H≤z.val := (stop3.trans ((Nat.le_add_right _ _).trans above)).trans hH
    have lB := (R.bankOrder false).trans ((R.bankStop false).trans high)
    have lab := (SlotsInit.bounds x r n).2
    exact F z (Or.inr (by unfold SlotsInit.inv;omega)) (Or.inr ((R.bankStop x).trans high))
      (Or.inr ((R.revStop x).trans high)) (Or.inr (above.trans hH))

structure Band (P : Engines e η g h) (b n p a : ℕ) : Prop where
  low : top P n≤p
  fit : p+a<2^b

theorem Band.next {m : ℕ} (G : Band P b n p (4*(m+1))) : Band P b n (p+4) (4*m) :=
  ⟨G.low.trans (Nat.le_add_right _ _),by have := G.fit;omega⟩

theorem Band.read (G : Band P b n p a) (F : Saved P s t r n)
    (lo : p≤j) (hi : j<p+a) : t.mem (word b j)=s.mem (word b j) :=
  F _ (Or.inr (Or.inr (by rw [word_exact (hi.trans G.fit)];exact G.low.trans lo)))

theorem Band.queue (G : Band P b n p (4*ms.length)) (F : Saved P s t r n)
    (Q : Search.Parser.Queue s σ τ p ms ns) : Search.Parser.Queue t σ τ p ms ns := by
  induction ms generalizing p ns with
  | nil => cases ns <;> exact Q
  | cons x xs ih =>
    cases ns with
    | nil => exact Q
    | cons y ys =>
      rw [List.length_cons] at G
      obtain ⟨⟨a,b,c,d⟩,tail⟩ := Q
      refine ⟨⟨?_,?_,?_,?_⟩,ih G.next tail⟩
      all_goals rwa [G.read F (by omega) (by omega)]

def play (P : Engines e η g h) : Cmd :=
  .loop 165 (.seq (step P false) (.seq (step P true) (block Twin.bump)))

def upkeep (P : Engines e η g h) (r n : ℕ) := stepFee P r n false+stepFee P r n true

theorem live_mem (I : Live P B s H hb perm) (M : t.mem=s.mem) : Live P B t H hb perm :=
  ⟨present_mem I.axes M,fun x j i a => by rw [hit,M];exact I.factor x j i a⟩

theorem play_exec (I : Live P B s H hb perm) (width : P.Fits n b) (sl : B.slack)
    (K : Pins s r n p (4*ms.length)) (G : Band P b n p (4*ms.length))
    (Q : Search.Parser.Queue s σ τ p ms ns) (hL : 2^H≤n+2) (fit : P.cell n≤2^b)
    (text : (play P).span<2^b) :
    ∃ t T k extra, Exec (play P) s (k+extra) t ∧
      Replay P σ τ (Z P r n H perm) H 8 B ms ns T k ∧
      extra≤ms.length*upkeep P r n ∧ Live P T t H hb perm ∧ T.slack ∧
      Saved P s t r n ∧ Pins t r n (p+4*ms.length) 0 ∧ Guarded s t := by
  have pc := text
  simp only [play,Cmd.span] at pc
  have left : (step P false).span<2^b := by omega
  have right : (step P true).span<2^b := by omega
  induction ms generalizing B s p ns with
  | nil =>
    cases ns with
    | nil =>
      exact ⟨s,B,1,0,.stop K.count,.done B,by simp,I,sl,fun _ _=>rfl,K,rfl,rfl⟩
    | cons y ys => exact False.elim Q
  | cons l ls ih =>
    cases ns with
    | nil => exact False.elim Q
    | cons z zs =>
      rw [List.length_cons] at K G ⊢
      have bound := G.fit
      have flag : s.reg 165≠word b 0 := by rw [K.count]; exact wNonzero (by omega) (by omega)
      have pair₀ : PairAt s p false l.g (σ l.h) := ⟨Q.1.1,Q.1.2.1⟩
      obtain ⟨v,i,a,e₀,C₀,pay₀,I₀,s₀,f₀,K₀,g₀⟩ := step_exec I width sl K pair₀ hL fit left
      have save₀ := frame_saved I.axes.room hL f₀
      have Q₀ := G.queue save₀ Q
      have pair₁ : PairAt v p true z.h (τ z.g) := ⟨Q₀.1.2.2.1,Q₀.1.2.2.2⟩
      obtain ⟨w,j,c,e₁,C₁,pay₁,I₁,s₁,f₁,K₁,g₁⟩ := step_exec I₀ width s₀ K₀ pair₁ hL fit right
      rw [changeBill_eq _ _ _ (by decide : true≠false)] at e₁
      rw [Book.untouched _ (by decide : true≠false)] at C₁
      have save₁ := frame_saved I₀.axes.room hL f₁
      obtain ⟨e₂,mem,K₂,g₂⟩ := K₁.bump (by omega)
      have tail := (G.queue (save₀.trans save₁) Q).2.stable mem
      obtain ⟨t,T,k,ext,e₃,rec,hn,W,sl₂,F,Kt,gt⟩ := ih (live_mem I₁ mem) s₁ K₂ G.next tail
      let extra := (portFee P+a)+(portFee P+c)+ext
      let old := 1+((8+24+(changeBill P (Z P r n H perm) H false B (σ l.h)+i))+
        ((8+24+(changeBill P (Z P r n H perm) H true B (τ z.g)+j))+3))+1+k
      have ex : Exec (play P) s (old+extra) t := by
        rw [show old+extra=1+((8+24+(changeBill P (Z P r n H perm) H false B (σ l.h)+i)+(portFee P+a))+
          ((8+24+(changeBill P (Z P r n H perm) H true B (τ z.g)+j)+(portFee P+c))+3))+1+(k+ext)
          by unfold old extra;omega]
        exact .more flag (.seq e₀ (.seq e₁ e₂)) e₃
      refine ⟨t,T,old,extra,ex,.more l z sl C₀ C₁ rec,?_,W,sl₂,?_,?_,((g₀.trans g₁).trans g₂).trans gt⟩
      · rw [Nat.succ_mul]
        simp only [extra,upkeep,stepFee] at hn ⊢
        omega
      · exact (save₀.trans save₁).trans (fun a ha => (F a ha).trans (congrFun mem a))
      · rwa [show p+4*(ls.length+1)=p+4+4*ls.length by omega]

theorem play_counted (I : Live P B s H hb perm) (width : P.Fits n b) (sl : B.slack)
    (K : Pins s r n p (4*ms.length)) (G : Band P b n p (4*ms.length))
    (Q : Search.Parser.Queue s σ τ p ms ns) (hL : 2^H≤n+2) (fit : P.cell n≤2^b)
    (text : (play P).span<2^b) :
    ∃ t T k, Exec (play P) s k t ∧ RAM.run (compile (play P)) (k+1) (word b 0) s=some t ∧
      Live P T t H hb perm ∧ T.slack ∧
      (T.cache false).eval=(leftPivots σ (B.layout false) ms).A ∧
      (T.cache true).eval=(rightPivots τ (B.layout true) ns).A ∧
      Saved P s t r n ∧ Pins t r n (p+4*ms.length) 0 ∧ Guarded s t ∧
      ((k+1:ℕ):ℝ)≤budget P B r n H 8 ms.length+(ms.length:ℝ)*upkeep P r n := by
  obtain ⟨t,T,k,ext,go,base,fee,Y,sl₂,F,KT,keep⟩ := play_exec I width sl K G Q hL fit text
  obtain ⟨l,rEq⟩ := base.ordered
  have h := base.quotient I.axes.room.old.pos sl
  have cost : (ext:ℝ)≤(ms.length:ℝ)*upkeep P r n := by exact_mod_cast fee
  refine ⟨t,T,k+ext,go,go.run_compile text,Y,sl₂,?_,?_,F,KT,keep,?_⟩
  · rw [(Y.axes.one false).eval,l]
  · rw [(Y.axes.one true).eval,rEq]
  · unfold budget
    push_cast
    linarith only [h,cost]

end WMI.PivotCache.TwinDual.VBank
