import WMI.CostProfileDriver

/-! Exact native transition and whole-tree charge of the fixed DFS
scheduler. The proof-level Job contains physical callback executions
and their frames. It is not a preloaded schedule or consulted by code. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Packed.Walk
variable {b i h p d k : ℕ} {s t u : State b} {C : Calls} {W : Word b → Prop}

def overhead : ℕ → ℕ
  | 0 => 5
  | h+1 => 2*overhead h+40

theorem overhead_exact (h : ℕ) : overhead h+40=45*2^h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [overhead,Nat.pow_succ,←Nat.mul_assoc];omega

theorem active (R : Room b i h p d) {m : ℕ} (A : Cursor s i h p d m) :
    s.reg 224 ≠ word b 0 :=
  A.run ▸ wNonzero (Nat.one_lt_two_pow (by have := R.word;omega)) (by decide)

theorem mode_run (R : Room b i h p d) (A : Cursor s i h p d 1) :
    s.reg 225 ≠ word b 0 :=
  A.mode ▸ wNonzero (Nat.one_lt_two_pow (by have := R.word;omega)) (by decide)

theorem enter_zero (A : Cursor s i 0 p d 0) (H : Exec C.leaf s k u) :
    Exec (body C) s (k+3) (execute mark u) := by
  rw [show k+3=1+(1+(k+mark.length)) by simp [mark];omega]
  exact .no A.mode (.no A.rank (.seq H (block_exec mark u)))

theorem enter_succ (A : Cursor s i (h+1) p d 0) (R : Room b i (h+1) p d)
    (H : Exec C.left s k u) :
    Exec (body C) s (k+8) (execute push u) := by
  rw [show k+8=1+(1+(k+push.length)+1) by simp [push];omega]
  exact .no A.mode (.yes (A.rank ▸ wNonzero R.height (by omega)) (.seq H (block_exec push u)))

theorem resume_left (A : Cursor s (2*i) h (p+1) (d+1) 1) (R : Room b i (h+1) p d)
    (phase : s.mem (word b p) = word b 0)
    (H : Exec C.residual (execute turn (execute inspect s)) k u) :
    Exec (body C) s (k+14) (execute right u) := by
  have hf := R.stack
  have hd := R.depth
  have h := inspected A (by omega)
  have hz : (execute inspect s).reg 228 = word b 0 := h.2.2.1.trans phase
  rw [show k+14=1+(1+(inspect.length+(1+(turn.length+(k+right.length))))+1)+1 by
    simp [inspect,turn,right,up];omega]
  exact .yes (mode_run R.left A) (.yes (A.depth ▸ wNonzero (by omega) (by omega))
    (.seq (block_exec inspect s) (.no hz (.seq (block_exec turn _) (.seq H (block_exec right u))))))

theorem resume_right (A : Cursor s (2*i+1) h (p+1) (d+1) 1) (R : Room b i (h+1) p d)
    (phase : s.mem (word b p) = word b 1)
    (H : Exec C.merge (execute pop (execute inspect s)) k t) :
    Exec (body C) s (k+12) t := by
  have hf := R.stack
  have hd := R.depth
  have h := inspected A (by omega)
  have hn : (execute inspect s).reg 228 ≠ word b 0 :=
    (h.2.2.1.trans phase) ▸ wNonzero (Nat.one_lt_two_pow (by have := R.word;omega)) (by decide)
  rw [show k+12=1+(1+(inspect.length+(1+(pop.length+k)+1))+1)+1 by
    simp [inspect,pop,up];omega]
  exact .yes (mode_run R.right A) (.yes (A.depth ▸ wNonzero (by omega) (by omega))
    (.seq (block_exec inspect s) (.yes hn (.seq (block_exec pop _) H))))

inductive Job (C : Calls) (W : Word b → Prop) :
    (i h p d : ℕ) → State b → ℕ → State b → Prop where
  | leaf {i p d k : ℕ} {s u : State b} (run : Exec C.leaf s k u) (keep : Keep W p s u) :
      Job C W i 0 p d s k (execute mark u)
  | node {i h p d kl ka kr kb km : ℕ} {s u a v c t : State b}
      (leftView : Exec C.left s kl u) (leftKeep : Keep W p s u)
      (leftChild : Job C W (2*i) h (p+1) (d+1) (execute push u) ka a)
      (residual : Exec C.residual (execute turn (execute inspect a)) kr v)
      (resKeep : Keep W (p+1) (execute turn (execute inspect a)) v)
      (rightChild : Job C W (2*i+1) h (p+1) (d+1) (execute right v) kb c)
      (merge : Exec C.merge (execute pop (execute inspect c)) km t)
      (mergeKeep : Keep W p (execute pop (execute inspect c)) t) :
      Job C W i (h+1) p d s (kl+ka+kr+kb+km) t

def WatchApart (W : Word b → Prop) (p h : ℕ) :=
  ∀ z : Word b, W z → z.val<p ∨ p+h≤z.val

theorem WatchApart.child (W₀ : WatchApart W p (h+1)) : WatchApart W (p+1) h := by
  intro z hz
  have := W₀ z hz
  omega

structure Outcome (C : Calls) (W : Word b → Prop) (i h p d : ℕ) (s : State b)
    (payload : ℕ) (t : State b) : Prop where
  ready : Cursor t i h p d 1
  lower : ∀ z : Word b, z.val<p → t.mem z=s.mem z
  watch : ∀ z : Word b, W z → t.mem z=s.mem z
  suffix : ∀ {z : State b} {cl : ℕ}, Exec (code C) t cl z →
    Exec (code C) s (payload+overhead h+cl) z

theorem Job.outcome (J : Job C W i h p d s k t)
    (A : Cursor s i h p d 0) (R : Room b i h p d)
    (WA : WatchApart W p h) : Outcome C W i h p d s k t := by
  induction J with
  | @leaf i p d k s u run keep =>
    refine ⟨mark_cursor (A.keep keep),keep.lower,keep.watch,?_⟩
    intro z cl E
    rw [show k+overhead 0+cl=1+(k+3)+1+cl by simp [overhead];omega]
    exact .more (active R A) (enter_zero A run) E
  | @node i h p d kl ka kr kb km s u a v c t lv lk aJ res rk cJ mer mk ia ic =>
    have Au := A.keep lk
    have goL := push_cursor Au R
    have Lout := ia goL R.left WA.child
    have hp0 := R.stack
    have hp : p<2^b := by omega
    have phaseL : a.mem (word b p) = word b 0 := by
      rw [Lout.lower _ (by rw [word_exact hp];omega),push_mem Au,State.write_eq]
    have inL := inspected Lout.ready (by omega)
    have Av : Cursor v i (h+1) (p+1) (d+1) 1 := (turn_cursor inL.1 R).keep rk
    have goR := right_cursor Av R
    have Rout := ic goR R.right WA.child
    have phaseR : c.mem (word b p) = word b 1 := by
      rw [Rout.lower _ (by rw [word_exact hp];omega)]
      change v.mem (word b p) = _
      rw [rk.lower _ (by rw [word_exact hp];omega),turn_mem inL.1 inL.2.1,State.write_eq]
    have inR := inspected Rout.ready (by omega)
    have At := (pop_cursor inR.1 R inR.2.1).keep mk
    have pushOutside (z : Word b) (hz : z.val≠p) : (execute push u).mem z=u.mem z := by
      rw [push_mem Au,State.write_ne]
      intro h;exact hz (by rw [h,word_exact hp])
    have turnOutside (z : Word b) (hz : z.val≠p) :
        (execute turn (execute inspect a)).mem z=a.mem z := by
      rw [turn_mem inL.1 inL.2.1,State.write_ne,inL.2.2.2]
      intro h;exact hz (by rw [h,word_exact hp])
    refine ⟨At,?_,?_,?_⟩
    · intro z hz
      rw [mk.lower _ hz]
      change c.mem z=s.mem z
      rw [Rout.lower _ (by omega)]
      change v.mem z=s.mem z
      rw [rk.lower _ (by omega),turnOutside _ (by omega),Lout.lower _ (by omega),
        pushOutside _ (by omega),lk.lower _ hz]
    · intro z hz
      have hfar := WA z hz
      rw [mk.watch _ hz]
      change c.mem z=s.mem z
      rw [Rout.watch _ hz]
      change v.mem z=s.mem z
      rw [rk.watch _ hz,turnOutside _ (by omega),Lout.watch _ hz,
        pushOutside _ (by omega),lk.watch _ hz]
    · intro z cl E
      have E₁ := Exec.more (active R.right Rout.ready) (resume_right Rout.ready R phaseR mer) E
      have E₂ := Rout.suffix E₁
      have E₃ := Exec.more (active R.left Lout.ready) (resume_left Lout.ready R phaseL res) E₂
      have E₄ := Lout.suffix E₃
      have E₅ := Exec.more (active R A) (enter_succ A R lv) E₄
      convert E₅ using 1 <;> (try simp only [overhead]) <;> first | rfl | omega

theorem finish_root (A : Cursor s i h p 0 1) (R : Room b i h p 0) :
    Exec (code C) s 7 ((Op.lit 224 0).exec s) := by
  have H : Exec (body C) s 4 ((Op.lit 224 0).exec s) :=
    .yes (mode_run R A) (.no A.depth .op)
  exact .more (active R A) H (.stop (by simp [Op.exec]))

theorem run_root (J : Job C W i h p 0 s k t)
    (A : Cursor s i h p 0 0) (R : Room b i h p 0) (WA : WatchApart W p h) :
    let u := (Op.lit 224 0).exec t
    Exec (code C) s (k+overhead h+7) u ∧
      (∀ z : Word b, z.val<p → u.mem z=s.mem z) ∧
      (∀ z : Word b, W z → u.mem z=s.mem z) := by
  have O := J.outcome A R WA
  exact ⟨O.suffix (finish_root O.ready R),O.lower,O.watch⟩

end WMI.Cost.ProfileDriver

