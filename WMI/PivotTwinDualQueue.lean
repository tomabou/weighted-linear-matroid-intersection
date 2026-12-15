import WMI.PivotTwinDualIssue

/-! Both oriented numerical dictionaries now execute the real parsed
queue. Accepted chronological records are never transformed into an
unpriced sequence of algebraic updates. -/
namespace WMI.PivotCache.TwinDual
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Cost WMI.GX
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side Book Pins PairAt Guarded)
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] {b q r n H g h u a d : ℕ}
  {s t : State b} {e : F ≃ Fin q} {B T : Book F r n} {η : ℝ}
  {P : Engines e η g h} {hb : 2^H≤b} {Z : Layout r n}
  {L R : Type} {σ : L ≃ Fin (n+r)} {τ : R ≃ Fin (n+r)}
  {ms : List (Table.Move (Fin r) L)} {ns : List (Table.Move R (Fin r))}

structure Band (Z : Layout r n) (q H b u a : ℕ) : Prop where
  lo : stop Z q H≤u
  fit : u+a<2^b

theorem Band.next {k : ℕ} (G : Band Z q H b u (4*(k+1))) :
    Band Z q H b (u+4) (4*k) := by
  exact ⟨G.lo.trans (by omega),by have := G.fit;omega⟩

theorem Band.frame {z : ℕ} (G : Band Z q H b u a) (M : Saved P Z H s t)
    (lo : u≤z) (hi : z<u+a) : t.mem (word b z)=s.mem (word b z) := by
  apply M
  right;right
  rw [word_exact (hi.trans G.fit)]
  exact G.lo.trans lo

theorem Band.queue (G : Band Z q H b u (4*ms.length)) (M : Saved P Z H s t)
    (Q : Search.Parser.Queue s σ τ u ms ns) : Search.Parser.Queue t σ τ u ms ns := by
  induction ms generalizing u ns with
  | nil => cases ns <;> exact Q
  | cons x xs ih =>
    cases ns with
    | nil => exact Q
    | cons y ys =>
      rw [List.length_cons] at G
      obtain ⟨⟨p,d,e,f⟩,tail⟩ := Q
      refine ⟨⟨?_,?_,?_,?_⟩,ih G.next tail⟩
      all_goals rwa [G.frame M (by omega) (by omega)]

def play (P : Engines e η g h) (d : ℕ) : Cmd :=
  .loop 165 (.seq (issue P d false) (.seq (issue P d true) (block Twin.bump)))

inductive Replay (P : Engines e η g h) (σ : L ≃ Fin (n+r)) (τ : R ≃ Fin (n+r))
    (Z : Layout r n) (H d : ℕ) :
    Book F r n → List (Table.Move (Fin r) L) → List (Table.Move R (Fin r)) →
    Book F r n → ℕ → Prop where
  | done (B : Book F r n) : Replay P σ τ Z H d B [] [] B 1
  | more {B T : Book F r n} {i j k : ℕ} {ms ns}
      (l : Table.Move (Fin r) L) (z : Table.Move R (Fin r))
      (sl : B.slack)
      (p₀ : ReverseEager.Receipt q g r (cols r n) H (B.cache false).history.length (P.D false) η i)
      (p₁ : ReverseEager.Receipt q h r (cols r n) H (B.cache true).history.length (P.D true) η j)
      (tail : Replay P σ τ Z H d ((B.advance false l.g (σ l.h)).advance true z.h (τ z.g)) ms ns T k) :
      Replay P σ τ Z H d B (l::ms) (z::ns) T
        (1+((d+24+(changeBill P Z H false B (σ l.h)+i))+
          ((d+24+(changeBill P Z H true B (τ z.g)+j))+3))+1+k)

theorem changeBill_eq (_P : Engines e η g h) (Z : Layout r n) (H : ℕ) {x y : Bool} (ne : y≠x)
    (B : Book F r n) (i : Fin r) (j l : Fin (n+r)) :
    changeBill _P Z H y (B.advance x i j) l=changeBill _P Z H y B l := by
  unfold changeBill
  rw [Book.stays _ ne,Book.untouched _ ne]

theorem play_exec (I : Present P Z B s H hb) (width : P.Fits n b) (sl : B.slack)
    (K : Pins s r n u (4*ms.length)) (G : Band Z q H b u (4*ms.length))
    (A : Search.Parser.Queue s σ τ u ms ns) (addr : Z.keys=Bank.ptr d n)
    (text : (play P d).span<2^b) :
    ∃ t T k, Exec (play P d) s k t ∧ RAM.run (compile (play P d)) (k+1) (word b 0) s=some t ∧
      Present P Z T t H hb ∧ T.slack ∧ Replay P σ τ Z H d B ms ns T k ∧
      Saved P Z H s t ∧ Pins t r n (u+4*ms.length) 0 ∧ Guarded s t := by
  have pc := text
  simp only [play,Cmd.span] at pc
  have pc₀ : (issue P d false).span<2^b := by omega
  have pc₁ : (issue P d true).span<2^b := by omega
  induction ms generalizing B s u ns with
  | nil =>
    cases ns with
    | nil =>
      have run : Exec (play P d) s 1 s := .stop K.count
      exact ⟨s,B,1,run,run.run_compile text,I,sl,.done B,fun _ _=>rfl,K,rfl,rfl⟩
    | cons _ _ => exact False.elim A
  | cons l ls ih =>
    cases ns with
    | nil => exact False.elim A
    | cons z zs =>
      rw [List.length_cons] at K G ⊢
      have fit := G.fit
      have flag : s.reg 165≠word b 0 := by rw [K.count]; exact wNonzero (by omega) (by omega)
      have cell₀ : PairAt s u false l.g (σ l.h) := ⟨A.1.1,A.1.2.1⟩
      obtain ⟨v,i,e₀,C₀,V,sl₀,fr₀,Kv,kv⟩ := issue_exec I width sl K addr cell₀ pc₀
      have save₀ := protects_saved I.room fr₀
      have Q₀ := G.queue save₀ A
      have cell₁ : PairAt v u true z.h (τ z.g) := ⟨Q₀.1.2.2.1,Q₀.1.2.2.2⟩
      obtain ⟨w,j,e₁,C₁,W,sl₁,fr₁,Kw,kw⟩ := issue_exec V width sl₀ Kv addr cell₁ pc₁
      have save₁ := protects_saved V.room fr₁
      rw [changeBill_eq P Z H (by decide : true≠false)] at e₁
      rw [Book.untouched B (by decide : true≠false)] at C₁
      obtain ⟨e₂,mem,K',keep⟩ := Kw.bump (by omega)
      have tail := (G.queue (save₀.trans save₁) A).2.stable mem
      obtain ⟨t,T,k,e₃,_,Y,sl₂,receipt,fr₂,Kt,kt⟩ := ih (present_mem W mem) sl₁ K' G.next tail
      have go : Exec (play P d) s _ t := .more flag (.seq e₀ (.seq e₁ e₂)) e₃
      refine ⟨t,T,_,go,go.run_compile text,Y,sl₂,.more l z sl C₀ C₁ receipt,?_,?_,((kv.trans kw).trans keep).trans kt⟩
      · exact (save₀.trans save₁).trans (fun a ha => (fr₂ a ha).trans (congrFun mem a))
      · rw [show u+4*(ls.length+1)=u+4+4*ls.length by omega]
        exact Kt

theorem Replay.layouts {π : E ≃ Fin (cols r n)} {z₀ : WMI.GX.Layout E L F r} {z₁ : WMI.GX.Layout E R F r}
    [DecidableEq L] [DecidableEq R]
    (A : Replay P σ τ Z H d B ms ns T k)
    (left : Twin.View π σ (B.layout false) z₀) (right : Twin.View π τ (B.layout true) z₁) :
    Twin.View π σ (T.layout false) (z₀.applyLeft ms) ∧ Twin.View π τ (T.layout true) (z₁.applyRight ns) := by
  induction A generalizing z₀ z₁ with
  | done => exact ⟨left,right⟩
  | @more B T i j k ms ns a c _ _ _ _ ih =>
    apply ih (z₀:=z₀.swap a.g a.h) (z₁:=z₁.swap c.h c.g)
    · rw [Book.stays _ (by decide : false≠true),Book.takes]
      exact left.exchange _ _
    · rw [Book.takes,Book.stays _ (by decide : true≠false)]
      exact right.exchange _ _

end WMI.PivotCache.TwinDual
