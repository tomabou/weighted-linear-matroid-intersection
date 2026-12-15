import WMI.PivotTwinDualBill

/-! The executable numerical part of a Step: actual ordered pivot list,
two persistent representations per bank, and a sum of the same
execution's instruction costs. -/
namespace WMI.PivotCache.TwinDual
open WMI.RAM WMI.Packed WMI.Cost WMI.GX
open WMI.PivotCache.Twin (Engines side Book Pins Guarded Grid)
variable {F : Type} [Field F] {b q r n H g h d u : ℕ}
  {s : State b} {e : F ≃ Fin q} {B T : Book F r n} {η : ℝ}
  {P : Engines e η g h} {Z : Layout r n} {hb : 2^H≤b}
  {L R : Type} {σ : L ≃ Fin (n+r)} {τ : R ≃ Fin (n+r)}
  {ms : List (Table.Move (Fin r) L)} {ns : List (Table.Move R (Fin r))}

def leftPivots (σ : L ≃ Fin (n+r)) (initial : Grid F r n) (moves : List (Table.Move (Fin r) L)) :=
  moves.foldl (fun z m => z.swap m.g (σ m.h)) initial

def rightPivots (τ : R ≃ Fin (n+r)) (initial : Grid F r n) (moves : List (Table.Move R (Fin r))) :=
  moves.foldl (fun z m => z.swap m.h (τ m.g)) initial

theorem Replay.ordered {k : ℕ} (A : Replay P σ τ Z H d B ms ns T k) :
    T.layout false=leftPivots σ (B.layout false) ms ∧
    T.layout true=rightPivots τ (B.layout true) ns := by
  induction A with
  | done => exact ⟨rfl,rfl⟩
  | @more B T i j k ls rs l z sl rec₀ rec₁ tail ih =>
    have left : ((B.advance false l.g (σ l.h)).advance true z.h (τ z.g)).layout false =
        (B.layout false).swap l.g (σ l.h) := by
      rw [Book.stays (B.advance false l.g (σ l.h)) (by decide : false≠true),Book.takes]
    have right : ((B.advance false l.g (σ l.h)).advance true z.h (τ z.g)).layout true =
        (B.layout true).swap z.h (τ z.g) := by
      rw [Book.takes,Book.stays B (by decide : true≠false)]
    rw [left,right] at ih
    exact ih

noncomputable def budget (P : Engines e η g h) (B : Book F r n) (r' n' H d m : ℕ) : ℝ :=
  2+(m:ℝ)*unit P r' n' H d+
    ((liveCount B false+m)/blockSize r':ℕ)*dues P r' n' H false+
    ((liveCount B true+m)/blockSize r':ℕ)*dues P r' n' H true

theorem play_counted (I : Present P Z B s H hb) (width : P.Fits n b) (sl : B.slack)
    (K : Pins s r n u (4*ms.length)) (G : Band Z q H b u (4*ms.length))
    (A : Search.Parser.Queue s σ τ u ms ns) (addr : Z.keys=Bank.ptr d n)
    (text : (play P d).span<2^b) :
    ∃ t T k, Exec (play P d) s k t ∧
      RAM.run (compile (play P d)) (k+1) (word b 0) s=some t ∧
      Present P Z T t H hb ∧ T.slack ∧
      (T.cache false).eval=(leftPivots σ (B.layout false) ms).A ∧
      (T.cache true).eval=(rightPivots τ (B.layout true) ns).A ∧
      Pins t r n (u+4*ms.length) 0 ∧ Guarded s t ∧ Saved P Z H s t ∧
      ((k+1:ℕ):ℝ)≤budget P B r n H d ms.length := by
  obtain ⟨t,T,k,go,runtime,W,bounds,cert,alone,pin,keep⟩ :=
    play_exec I width sl K G A addr text
  obtain ⟨l,r⟩ := cert.ordered
  have h := cert.quotient I.room.old.pos sl
  refine ⟨t,T,k,go,runtime,W,bounds,?_,?_,pin,keep,alone,?_⟩
  · rw [(W.one false).eval,l]
  · rw [(W.one true).eval,r]
  · unfold budget
    push_cast
    linarith only [h]

end WMI.PivotCache.TwinDual
