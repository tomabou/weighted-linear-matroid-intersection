import WMI.PivotReverseMirrorPlace

/-! # Fixed arithmetic and memory bytecode for reading the crossing header
Each field is a constant (with respect to dimensions) expression over input
words, saved bank headers and fixed powers computed by multiplication.
All loads and address operations are charged. No register used by the
trial stack is touched by the expression evaluator. -/
namespace WMI.Search.Build.Band.Clinic
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Cost WMI.PivotCache
open WMI.PivotCache.Seed WMI.PivotCache.TwinDual
open WMI.PivotCache.Twin (Engines)
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

namespace Read

inductive Pin where
  | lanes | depth | inv

def pin : Pin → Reg
  | .lanes => 137
  | .depth => 138
  | .inv => 178

inductive Form where
  | lit (v : ℕ)
  | input (i : Pin)
  | power (k : ℕ)
  | load (p : Form)
  | bin (op : Bin) (x y : Form)

def tmp (i : ℕ) : Reg := ⟨i%24, by omega⟩

def Form.emit (i : ℕ) : Form → List Op
  | .lit v => [.lit (tmp i) v]
  | .input p => [.mov (tmp i) (pin p)]
  | .power k => AspectGate.power k ++ [.mov (tmp i) 185]
  | .load p => p.emit i ++ [.load (tmp i) (tmp i)]
  | .bin op x y => x.emit i ++ y.emit (i+1) ++ [.alu op (tmp i) (tmp i) (tmp (i+1))]

def Form.fits (i : ℕ) : Form → Bool
  | .load p => p.fits i
  | .bin _ x y => x.fits i && y.fits (i+1)
  | _ => decide (i<24)

structure Env (b : ℕ) where
  μ : Word b → Word b
  base : ℕ
  read : Pin → Word b

variable {b i : ℕ} {s t : State b} {w : Word b} {E : Env b}

def Form.eval (E : Env b) : Form → Word b
  | .lit v => word b v
  | .input p => E.read p
  | .power k => word b (E.base^k)
  | .load p => E.μ (p.eval E)
  | .bin op x y => Bin.eval op (x.eval E) (y.eval E)

structure Given (s : State b) (E : Env b) : Prop where
  input : ∀ p, s.reg (pin p) = E.read p
  base : s.reg 203=word b E.base
  mem : s.mem=E.μ

def Safe (i : ℕ) (j : Reg) := (j.val < i ∨ 24≤j.val) ∧ j≠185

structure Result (s t : State b) (i : ℕ) (w : Word b) : Prop where
  value : t.reg (tmp i) = w
  reg : ∀ j, Safe i j → t.reg j = s.reg j
  mem : t.mem=s.mem

theorem pin_safe (i : ℕ) (p : Pin) : Safe i (pin p) := by
  cases p <;> exact ⟨.inr (by decide),by decide⟩

theorem Result.keep (h : Result s t i w) (base : Given s E) : Given t E :=
  ⟨fun p => (h.reg _ (pin_safe i p)).trans (base.input p),
   (h.reg _ ⟨.inr (by decide),by decide⟩).trans base.base,h.mem.trans base.mem⟩

theorem fresh (hi : i<24) (j : Reg) (hj : Safe i j) : j≠tmp i := by
  rintro rfl
  unfold Safe tmp at hj
  simp only [Nat.mod_eq_of_lt hi] at hj
  omega

theorem Form.bound (x : Form) (ok : x.fits i) : i<24 := by
  induction x with
  | load _ ih => exact ih ok
  | bin _ _ _ ih _ => exact ih (Bool.and_eq_true_iff.mp ok).1
  | _ => exact of_decide_eq_true ok

theorem Form.correct (x : Form) (base : Given s E) (ok : x.fits i) :
    Result s (execute (x.emit i) s) i (x.eval E) := by
  have hi := x.bound ok
  induction x generalizing i s with
  | lit v =>
    exact ⟨State.put_eq _ _ _,fun j hj => State.put_ne _ _ (fresh hi j hj),rfl⟩
  | input p =>
    exact ⟨(State.put_eq _ _ _).trans (base.input p),fun j hj => State.put_ne _ _ (fresh hi j hj),rfl⟩
  | power k =>
    rw [emit,execute_append,execute_cons,execute_nil,Op.exec]
    exact ⟨(State.put_eq _ _ _).trans (AspectGate.power_exact k base.base),
      fun j hj => (State.put_ne _ _ (fresh hi j hj)).trans (AspectGate.power_frame k hj.2),
      AspectGate.power_mem _⟩
  | load p ih =>
    have val := ih base ok hi
    rw [emit,execute_append,execute_cons,execute_nil,Op.exec]
    refine ⟨?_,fun j hj => (State.put_ne _ _ (fresh hi j hj)).trans (val.reg _ hj),val.mem⟩
    rw [State.put_eq,val.value,val.mem,base.mem,eval]
  | bin op x y ih ih' =>
    rw [fits,Bool.and_eq_true] at ok
    have left := ih base ok.1 hi
    have right := ih' (left.keep base) ok.2 (y.bound ok.2)
    have first := (right.reg (tmp i) (by
      unfold Safe tmp
      refine ⟨.inl (by simp only [Nat.mod_eq_of_lt hi];omega),?_⟩
      intro h
      have := congrArg Fin.val h
      change i%24=185 at this
      omega)).trans left.value
    rw [emit,execute_append,execute_append,execute_cons,execute_nil,Op.exec]
    refine ⟨?_,?_,right.mem.trans left.mem⟩
    · rw [State.put_eq,first,right.value,eval]
    · intro j hj
      rw [State.put_ne _ _ (fresh hi j hj),right.reg _ (by exact ⟨hj.1.imp_left (fun h => Nat.lt_succ_of_lt h),hj.2⟩),left.reg _ hj]

abbrev Script := List (Reg × Form)
def dst (j : Reg) := decide (211≤j.val)

def code : Script → List Op
  | [] => []
  | (d,x)::xs => x.emit 0 ++ (.mov d (tmp 0))::code xs

def valid : Script → Bool
  | [] => true
  | (d,x)::xs => dst d && x.fits 0 && decide (d ∉ xs.map Prod.fst) && valid xs

def Stable {b : ℕ} (s t : State b) :=
  ∀ j, Safe 0 j → dst j = false → t.reg j = s.reg j

structure Written {b : ℕ} (s t : State b) (xs : Script) (E : Env b) : Prop where
  get : ∀ (i : ℕ) (j : Reg) (x : Form), xs[i]? = some (j,x) → t.reg j = x.eval E
  keep : ∀ j, Safe 0 j → j ∉ xs.map Prod.fst → t.reg j = s.reg j
  stable : Stable s t
  mem : t.mem = s.mem

variable {b : ℕ} {s t : State b} {xs : Script} {E : Env b}

theorem Stable.given (h : Stable s t) (hm : t.mem=s.mem) (H : Given s E) : Given t E := by
  exact ⟨fun p => (h _ (pin_safe _ _) (by cases p <;> decide)).trans (H.input p),
    (h _ ⟨.inr (by decide),by decide⟩ (by decide)).trans H.base,hm.trans H.mem⟩

theorem assign (H : Given s E) (ok : valid xs = true) :
    Written s (execute (code xs) s) xs E := by
  induction xs generalizing s with
  | nil => exact ⟨by simp,fun _ _ _ => rfl,fun _ _ _ => rfl,rfl⟩
  | cons dx xs ih =>
    obtain ⟨d,x⟩ := dx
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨target,depth⟩,fresh⟩,good⟩ := ok
    have ds : Safe 0 d := by simp only [dst,decide_eq_true_eq] at target;exact ⟨.inr (by omega),by intro eq;subst d;exact (by decide : ¬211≤(185:Reg).val) target⟩
    let u := execute (x.emit 0) s
    let v := u.put d (u.reg (tmp 0))
    have e : Result s u 0 (x.eval E) := x.correct H depth
    have unchanged (j : Reg) (safe : Safe 0 j) (ne : j ≠ d) : v.reg j = s.reg j :=
      (State.put_ne _ _ ne).trans (e.reg _ safe)
    have kept : Stable s v := by
      intro j safe notTarget
      apply unchanged j safe
      rintro rfl;rw [notTarget] at target;contradiction
    have tail := ih (kept.given e.mem H) good
    rw [code,execute_append,execute_cons]
    change Written s (execute (code xs) v) ((d,x)::xs) E
    refine ⟨?_,?_,fun j hj h => (tail.stable _ hj h).trans (kept _ hj h),tail.mem.trans e.mem⟩
    · intro i j y hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at hi
        obtain ⟨rfl,rfl⟩ := hi
        rw [tail.keep _ ds fresh,show v.reg d = u.reg (tmp 0) from State.put_eq _ _ _,e.value]
      | succ i => exact tail.get i j y hi
    · intro j hj hv
      simp only [List.map_cons,List.mem_cons,not_or] at hv
      rw [tail.keep _ hj hv.2, unchanged _ hj hv.1]

end Read
end WMI.Search.Build.Band.Clinic
