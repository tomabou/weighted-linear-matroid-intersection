import WMI.PivotReverseMirrorStep
import WMI.PivotTwinVQueue

/-! Same-trace amortization of the actual frozen-priority mirror.
The original chronological parser queue controls both physical
numerical views. A single right-cache flush quotient funds all its
priority copies; no prefabricated mirror tape or reset between
records is used. -/
namespace WMI.PivotCache.ReverseMirror.Place
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose WMI.Cost WMI.GX
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side Book Pins PairAt Guarded)
open WMI.PivotCache.TwinDual
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
variable {F : Type} [Field F] {q r n H g h b p a : ℕ} {e : F ≃ Fin q} {η : ℝ}
  {P : Engines e η g h} {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)}
  {B T : Book F r n} {s t : State b} {hb : 2^H≤b} {ρ : Equiv.Perm (Fin r)} {x : Bool}
  {L R : Type} {σ : L ≃ Fin (n+r)} {τ : R ≃ Fin (n+r)}
  {ms : List (Table.Move (Fin r) L)} {ns : List (Table.Move R (Fin r))}

def top (P : Engines e η g h) (n : ℕ) := PlaceFixed.slabBase P n 4

theorem top_cell (P : Engines e η g h) (S : Twin.Space q r n g h) : top P n+2≤P.cell n := by
  have h := PlaceFixed.slab_limit P S
  unfold top PlaceFixed.slabBase at h ⊢
  omega

def Saved (P : Engines e η g h) (s t : State b) (r n : ℕ) :=
  ∀ z : Word b, z.val<Seed.limit r n ∨
    (SlotsInit.stop r n≤z.val ∧ z.val<TwinDual.start g h n false) ∨ top P n≤z.val → t.mem z=s.mem z

theorem Saved.trans {v : State b} (F : Saved P s t r n) (G : Saved P t v r n) :
    Saved P s v r n := fun z z' => (G z z').trans (F z z')

theorem frame_saved (R : Room P (VBank.Z P r n H perm) H b) (L : 2^H≤n+2)
    (F : ∀ z : Word b, (z.val<start P n ∨ top P n≤z.val) →
      Off (SlotsInit.index x r n) (SlotsInit.inv x r n+cols r n) z.val →
      Off (TwinDual.start g h n x) (bankEnd P r n H x) z.val →
      Off ((VBank.Z P r n H perm).data x).scan (endReverse ((VBank.Z P r n H perm).data x) q H) z.val →
      Off (VBank.addr P n x) (VBank.addr P n x+PlaceFixed.slabWidth q n) z.val → t.mem z=s.mem z) :
    Saved P s t r n := by
  intro z frz
  have stop1 := (R.bankOrder false).trans (R.bankStop false)
  have lowB : SlotsInit.stop r n≤TwinDual.start g h n false := R.old.low false
  have stop2 := R.prior x
  have stop3 := VBank.after R L x
  have stop4 := stop1.trans (reverse_before R L)
  have above : VBank.addr P n x+PlaceFixed.slabWidth q n≤top P n := by
    unfold top VBank.addr PlaceFixed.slabBase
    cases x <;> simp [VBank.slot] <;> omega
  rcases frz with hL | ⟨lo,hi⟩ | hH
  · have low := (SlotsInit.bounds x r n).1
    have aux : z.val<TwinDual.start g h n false := by unfold SlotsInit.stop at lowB;omega
    exact F z (Or.inl (aux.trans_le stop4)) (Or.inl (hL.trans_le low))
      (Or.inl (aux.trans_le (R.start_le x))) (Or.inl (aux.trans_le stop2))
      (Or.inl (aux.trans_le (stop1.trans stop3)))
  · have lab := (SlotsInit.bounds x r n).2
    have last : SlotsInit.inv x r n+cols r n≤z.val := by unfold SlotsInit.inv;omega
    exact F z (Or.inl (hi.trans_le stop4)) (Or.inr last) (Or.inl (hi.trans_le (R.start_le x)))
      (Or.inl (hi.trans_le stop2)) (Or.inl (hi.trans_le (stop1.trans stop3)))
  · have high : stop (VBank.Z P r n H perm) q H≤z.val :=
      (stop3.trans ((Nat.le_add_right _ _).trans above)).trans hH
    have lB := stop1.trans high
    have lab := (SlotsInit.bounds x r n).2
    exact F z (Or.inr hH) (Or.inr (by unfold SlotsInit.inv;omega)) (Or.inr ((R.bankStop x).trans high))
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

theorem live_mem (I : Live P B s H hb perm ρ) (M : t.mem=s.mem) :
    Live P B t H hb perm ρ := by
  refine ⟨VBank.live_mem I.primal M,⟨?_,I.selectors.backward.frame (fun a _ _=>congrFun M a),?_⟩,⟨?_,?_⟩⟩
  · intro i;rw [M];exact I.selectors.forward i
  · intro i h;rw [M];exact I.selectors.identity i h
  · intro i j l hl a;rw [hit,M];exact I.mirror.u i j l hl a
  · intro i j a;rw [hit,M];exact I.mirror.base i j a

def play (P : Engines e η g h) : Cmd :=
  .loop 165 (.seq (step P false) (.seq (step P true) (block Twin.bump)))

theorem play_exec (I : Live P B s H hb perm ρ) (width : P.Fits n b) (sl : B.slack)
    (K : Pins s r n p (4*ms.length)) (G : Band P b n p (4*ms.length))
    (Q : Search.Parser.Queue s σ τ p ms ns) (hL : 2^H≤n+2) (fit : P.cell n≤2^b)
    (text : (play P).span<2^b) :
    ∃ t T k extra extraM f, Exec (play P) s (k+extra+extraM) t ∧
      Replay P σ τ (VBank.Z P r n H perm) H 8 B ms ns T k ∧
      extra≤ms.length*VBank.upkeep P r n ∧
      Bank.Counter (blockSize r) (liveCount B true+ms.length) f (liveCount T true) ∧
      extraM≤ms.length*syncFee P r+f*rebuildFee q h r (cols r n) H ∧
      Live P T t H hb perm ρ ∧ T.slack ∧
      Saved P s t r n ∧ Pins t r n (p+4*ms.length) 0 ∧ Guarded s t := by
  have pc := text
  simp only [play,Cmd.span] at pc
  have left : (step P false).span<2^b := by omega
  have right : (step P true).span<2^b := by omega
  induction ms generalizing B s p ns with
  | nil =>
    cases ns with
    | nil =>
      exact ⟨s,B,1,0,0,0,.stop K.count,.done B,by simp,⟨sl true,by simp⟩,by simp,
        I,sl,fun _ _=>rfl,K,rfl,rfl⟩
    | cons y ys => exact False.elim Q
  | cons l ls ih =>
    cases ns with
    | nil => exact False.elim Q
    | cons z zs =>
      rw [List.length_cons] at K G ⊢
      have bound := G.fit
      have flag : s.reg 165≠word b 0 := by rw [K.count]; exact wNonzero (by omega) (by omega)
      have pair₀ : PairAt s p false l.g (σ l.h) := ⟨Q.1.1,Q.1.2.1⟩
      obtain ⟨v,i,a,m₀,E₀,C₀,pay₀,M₀,I₀,s₀,K₀,g₀,f₀⟩ := step_exec I width sl K pair₀ hL fit left
      have save₀ := frame_saved I.primal.axes.room hL f₀
      have Q₀ := G.queue save₀ Q
      have pair₁ : PairAt v p true z.h (τ z.g) := ⟨Q₀.1.2.2.1,Q₀.1.2.2.2⟩
      obtain ⟨w,j,c,m₁,E₁,C₁,pay₁,M₁,I₁,s₁,K₁,g₁,f₁⟩ := step_exec I₀ width s₀ K₀ pair₁ hL fit right
      rw [changeBill_eq _ _ _ (by decide : true≠false)] at E₁
      rw [Book.untouched _ (by decide : true≠false)] at C₁ M₁
      have save₁ := frame_saved I₀.primal.axes.room hL f₁
      obtain ⟨e₂,mem,K₂,g₂⟩ := K₁.bump (by omega)
      have tail := (G.queue (save₀.trans save₁) Q).2.stable mem
      obtain ⟨t,T,k,ext,mirror,f,e₃,rec,hn,cnt,hm,W,sl₂,F,Kt,gt⟩ :=
        ih (live_mem I₁ mem) s₁ K₂ G.next tail
      let extra := (VBank.portFee P+a)+(VBank.portFee P+c)+ext
      let old := 1+((8+24+(changeBill P (VBank.Z P r n H perm) H false B (σ l.h)+i))+
        ((8+24+(changeBill P (VBank.Z P r n H perm) H true B (τ z.g)+j))+3))+1+k
      let fresh := m₀+m₁+mirror
      have ex : Exec (play P) s (old+extra+fresh) t := by
        rw [show old+extra+fresh=1+((8+24+(changeBill P (VBank.Z P r n H perm) H false B (σ l.h)+i)+(VBank.portFee P+a)+m₀)+
          ((8+24+(changeBill P (VBank.Z P r n H perm) H true B (τ z.g)+j)+(VBank.portFee P+c)+m₁)+3))+1+(k+ext+mirror)
          by unfold old extra fresh;omega]
        exact .more flag (.seq E₀ (.seq E₁ e₂)) e₃
      have cc : Bank.Counter (blockSize r) (liveCount B true+(ls.length+1))
          (f+Bank.fires (blockSize r) (liveCount B true)) (liveCount T true) := by
        refine ⟨cnt.rem_lt,?_⟩
        have atS := cnt.exact_count
        rw [pair_count] at atS
        have initial : Bank.Counter (blockSize r) (liveCount B true) 0 (liveCount B true) :=
          ⟨sl true,by simp⟩
        have a := initial.advance.exact_count
        rw [Nat.zero_add] at a
        rw [Nat.add_mul]
        omega
      refine ⟨t,T,old,extra,fresh,_,ex,.more l z sl C₀ C₁ rec,?_,cc,?_,
        W,sl₂,?_,?_,((g₀.trans g₁).trans g₂).trans gt⟩
      · rw [Nat.succ_mul]
        simp only [extra,VBank.upkeep,VBank.stepFee] at hn ⊢
        omega
      · simp [slip] at M₀ M₁
        simp only [fresh,Nat.succ_mul,Nat.add_mul,liveCount]
        omega
      · exact (save₀.trans save₁).trans (fun a ha => (F a ha).trans (congrFun mem a))
      · rwa [show p+4*(ls.length+1)=p+4+4*ls.length by omega]

theorem play_counted (I : Live P B s H hb perm ρ) (width : P.Fits n b) (sl : B.slack)
    (K : Pins s r n p (4*ms.length)) (G : Band P b n p (4*ms.length))
    (Q : Search.Parser.Queue s σ τ p ms ns) (hL : 2^H≤n+2) (fit : P.cell n≤2^b)
    (text : (play P).span<2^b) :
    ∃ t T k, Exec (play P) s k t ∧ RAM.run (compile (play P)) (k+1) (word b 0) s=some t ∧
      Live P T t H hb perm ρ ∧ T.slack ∧
      (T.cache false).eval=(leftPivots σ (B.layout false) ms).A ∧
      (T.cache true).eval=(rightPivots τ (B.layout true) ns).A ∧
      Saved P s t r n ∧ Pins t r n (p+4*ms.length) 0 ∧ Guarded s t ∧
      (∀ x, liveCount T x=(liveCount B x+ms.length)%blockSize r) ∧
      ((k+1:ℕ):ℝ)≤budget P B r n H 8 ms.length+(ms.length:ℝ)*
        (VBank.upkeep P r n+syncFee P r)+
        (((liveCount B true+ms.length)/blockSize r:ℕ):ℝ)*rebuildFee q h r (cols r n) H := by
  obtain ⟨t,T,k,ext,mirror,f,go,base,fee,cc,hm,Y,sl₂,F,KT,keep⟩ := play_exec I width sl K G Q hL fit text
  obtain ⟨l,rEq⟩ := base.ordered
  have mainFee := base.quotient I.primal.axes.room.old.pos sl
  have cost : (ext:ℝ)≤(ms.length:ℝ)*VBank.upkeep P r n := by exact_mod_cast fee
  have costM : (mirror:ℝ)≤(ms.length:ℝ)*syncFee P r+
      (((liveCount B true+ms.length)/blockSize r:ℕ):ℝ)*rebuildFee q h r (cols r n) H := by
    rw [cc.div]
    exact_mod_cast hm
  refine ⟨t,T,k+ext+mirror,go,go.run_compile text,Y,sl₂,?_,?_,F,KT,keep,?_,?_⟩
  · rw [(Y.primal.axes.one false).eval,l]
  · rw [(Y.primal.axes.one true).eval,rEq]
  · obtain ⟨f₀,f₁,L,R,_⟩ := base.bill I.primal.axes.room.old.pos sl
    intro x
    cases x
    · exact L.mod.symm
    · exact R.mod.symm
  · unfold budget
    push_cast
    nlinarith only [mainFee,cost,costM]

end WMI.PivotCache.ReverseMirror.Place
