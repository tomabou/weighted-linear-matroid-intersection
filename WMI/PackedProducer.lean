import WMI.PackedRound

/-!
# A size-uniform tape producer for the rank-table power

On entry the arena, power-depth and next free tape address are in fixed
registers. The program itself derives every arithmetic gate address, and
its clock includes emission and all loop/setup charges. A behavioral record
carries the three semantic transform certificates for the independent
correctness proof. No size-dependent instructions appear in program text.
-/
namespace WMI.Packed.Producer
open WMI.RAM WMI.Packed.Tape WMI.Packed.Form WMI.Packed.Emit WMI.Packed.Walk
open WMI.Packed.Tensor WMI.Packed.Arena WMI.Packed.Round

variable {F : Type} [CommSemiring F] {m b pc bank A B C scratch z0 h r i j k q : ℕ}
variable {s : State b}

def lower (R : Recipe F i j k r) (enc : F ≃ Fin q) : Cmd :=
  .seq (phase R enc .left) (phase R enc .right)

def code (R : Recipe F i j k r) (enc : F ≃ Fin q) : Cmd :=
  control (lower R enc) (leafCode q r) (phase R enc .out)

def leftRight (i j k r d e : ℕ) := Round.charge .left i j k r d e + Round.charge .right i j k r d e

theorem aligned (i j k r : ℕ) :
    Schedule.Aligned i j k r 10 (leftRight i j k r) (Round.charge .out i j k r) := by
  intro d e
  simp only [leftRight,Round.charge,Stage.charge,Stage.locate,Stage.Side.baseReg,
    Stage.Side.widthReg,Stage.Side.width,reduceCtorEq,ite_false,ite_true,List.append_nil,
    List.cons_append,List.nil_append,List.length_cons,List.length_nil,
    Round.terms,Round.arity,Layer.toll,Layer.eachCost]
  rw [Nat.mul_comm k j]
  ring_nf
  omega

theorem record_lower (i j k r d e : ℕ) :
    record .left i j k r d e + record .right i j k r d e = Schedule.across i j k r d e := by
  unfold record Schedule.across terms arity Stage.Side.width
  rw [← Nat.mul_add,Nat.mul_comm k j]

theorem record_out (i j k r d e : ℕ) :
    record .out i j k r d e = Schedule.back i j r d e := rfl

/-- Each produced segment denotes the correct nodewise linear transform.
This witness describes all inputs, not a concrete memory result. -/
def Meaning (R : Recipe F i j k r) (enc : F ≃ Fin q) (side : Stage.Side)
    (d e bank A B C scratch z0 h : ℕ) (gs : List (Gate m)) : Prop :=
  let w := (side.width (i*k) (k*j) (i*j))^e
  let a := terms side i j k r
  ∀ (v : Values F m) (f : ℕ → F) (X : ℕ → ℕ → Fin w → F),
    (∀ row ∈ coefficients R enc side, ∀ j ∈ row, At v (bank+j) (f j)) →
    (∀ j' < r^d, ∀ k' < a, ∀ u : Fin w,
      At v (side.source (address side A B C) d (r^h)+j'*(a*w)+k'*w+u.val) (X j' k' u)) →
    At v z0 0 →
    Layer.Effect v gs (coefficients R enc side) (r^d) w
      (side.dest (address side A B C) d (r^h)) scratch f X

inductive Downward (R : Recipe F i j k r) (enc : F ≃ Fin q)
    (bank A B C scratch z0 h : ℕ) : ℕ → ℕ → List (Gate m) → Prop
  | start : Downward R enc bank A B C scratch z0 h 0 h []
  | step {d e : ℕ} {old left right : List (Gate m)} :
    Downward R enc bank A B C scratch z0 h d (e+1) old →
    Meaning R enc .left d e bank A B C scratch z0 h left →
    Meaning R enc .right d e bank A B C scratch z0 h right →
    Downward R enc bank A B C scratch z0 h (d+1) e ((old++left)++right)

inductive Upward (R : Recipe F i j k r) (enc : F ≃ Fin q)
    (hs : Space m bank q A B C scratch z0 r h) : ℕ → ℕ → List (Gate m) → Prop
  | leaf {old : List (Gate m)} :
    Downward R enc bank A B C scratch z0 h h 0 old →
    Upward R enc hs h 0 (old++Leaf.tape (leafFits hs))
  | step {d e : ℕ} {old out : List (Gate m)} :
    Upward R enc hs (d+1) e old → Meaning R enc .out d e bank A B C scratch z0 h out →
    Upward R enc hs d (e+1) (old++out)

omit [CommSemiring F] in
theorem moveLoaded {c : Codec F} {gs : List (Gate m)} {u v : State b}
    (hm : u.mem = v.mem) (g : Loaded c v pc gs) : Loaded c u pc gs := by
  induction gs generalizing pc with
  | nil => trivial
  | cons g' gs ih =>
    rw [Loaded,hm]
    exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,ih g.2.2.2.2⟩

omit [CommSemiring F] in
private theorem moveWritten {c : Codec F} {gs : List (Gate m)} {u v : State b}
    (g : Written c s u pc gs) (hm : v.mem = u.mem) (hr : v.reg 20 = u.reg 20) :
    Written c s v pc gs :=
  ⟨g.fit,moveLoaded hm g.data,fun z hz => (congrFun hm z).trans (g.frame z hz),hr.trans g.cursor⟩

def budget (i j k r h : ℕ) :=
  Schedule.records (Schedule.across i j k r) 0 h+r^h+Schedule.records (Schedule.back i j r) 0 h

theorem emit_program (c : Codec F) (enc : F ≃ Fin q) (hcq : c.symbols.length = q)
    (R : Recipe F i j k r)
    (hi : i*k ≤ r) (hj : k*j ≤ r) (hk : i*j ≤ r) (hr : 0 < r)
    (hs : Space m bank q A B C scratch z0 r h) (H : Entry s bank A B C scratch z0 r h)
    (hh : s.reg 61 = word b h) (hp : s.reg 20 = word b pc) (fh : h < 2^b) (fs : r^h < 2^b)
    (fit : pc+4*budget i j k r h ≤ 2^b) :
    ∃ t steps gs, Exec (code R enc) s steps t ∧
      steps ≤ 2+downToll (leftRight i j k r) 0 h+(4+Leaf.toll r h)+upToll (Round.charge .out i j k r) h 0 ∧
      gs.length = budget i j k r h ∧ Written c s t pc gs ∧ Upward R enc hs 0 h gs := by
  let ac := Schedule.across i j k r
  let bk := Schedule.back i j r
  let da := Schedule.records ac 0 h
  let D (d e : ℕ) (u : State b) : Prop :=
    d+e=h ∧ Entry u bank A B C scratch z0 r h ∧ ∃ gs : List (Gate m),
      gs.length = da-Schedule.records ac d e ∧ Written c s u pc gs ∧
      Downward R enc bank A B C scratch z0 h d e gs
  let U (d e : ℕ) (u : State b) : Prop :=
    d+e=h ∧ Entry u bank A B C scratch z0 r h ∧ ∃ gs : List (Gate m),
      gs.length = da+r^h+Schedule.records bk d e ∧ Written c s u pc gs ∧
      Upward R enc hs d e gs
  have hD : Stable D := by
    intro d e u t hm hreg ht
    obtain ⟨hd,hE,gs,hL,hW,hsem⟩ := ht
    exact ⟨hd,hE.of_regs (fun z hz => (hreg z (by intro eq; rw [eq] at hz; omega)
        (by intro eq; rw [eq] at hz; omega) (by intro eq; rw [eq] at hz; omega)).symm),
      gs,hL,moveWritten hW hm.symm (hreg 20 (by decide) (by decide) (by decide)).symm,hsem⟩
  have hU : Stable U := by
    intro d e u t hm hreg ht
    obtain ⟨hd,hE,gs,hL,hW,hsem⟩ := ht
    exact ⟨hd,hE.of_regs (fun z hz => (hreg z (by intro eq; rw [eq] at hz; omega)
        (by intro eq; rw [eq] at hz; omega) (by intro eq; rw [eq] at hz; omega)).symm),
      gs,hL,moveWritten hW hm.symm (hreg 20 (by decide) (by decide) (by decide)).symm,hsem⟩
  have init : D 0 h s :=
    ⟨by simp,H,[],by simp [da],⟨by simpa using (show pc ≤ 2^b by omega),trivial,fun _ _ => rfl,by simpa using hp⟩,
      .start⟩
  have stepD : ∀ d e (u : State b), d+e+1 < 2^b → Depth u d e → D d (e+1) u →
      ∃ t steps, Exec (lower R enc) u steps t ∧ steps ≤ leftRight i j k r d e ∧ D (d+1) e t := by
    intro d e u hf hd hh
    obtain ⟨he,hE,gs,hL,hW,hsem⟩ := hh
    have hde : d+e+1 = h := by omega
    have ha := Schedule.records_le ac d (e+1)
    rw [he] at ha
    change Schedule.records ac d (e+1) ≤ da at ha
    rw [Schedule.records,show ac d e = record .left i j k r d e + record .right i j k r d e from (record_lower i j k r d e).symm] at ha hL
    have ha' : gs.length+record .left i j k r d e+record .right i j k r d e =
        da-Schedule.records ac (d+1) e := by omega
    have hfit : pc+4*gs.length+4*record .left i j k r d e+
        4*record .right i j k r d e ≤ 2^b := by
      change pc+4*(da+r^h+Schedule.records bk 0 h) ≤ 2^b at fit
      omega
    obtain ⟨v,tL,gL,exL,costL,lenL,wL,entryL,semL⟩ :=
      phase_exec c enc hcq R .left hi hj hk hr hs hE hd hde hW.cursor fh fs (by omega)
    obtain ⟨t,tR,gR,exR,costR,lenR,wR,entryR,semR⟩ :=
      phase_exec c enc hcq R .right hi hj hk hr hs entryL (hd.frame exL (phase_preserves R enc .left))
        hde wL.cursor fh fs (by omega)
    have hWL := hW.append wL
    have wR' : Written c v t (pc+4*(gs++gL).length) gR := by
      rw [List.length_append,show pc+4*(gs.length+gL.length)=pc+4*gs.length+4*gL.length by omega]
      exact wR
    exact ⟨t,tL+tR,.seq exL exR,by unfold leftRight; omega,by omega,entryR,
      (gs++gL)++gR,by simpa only [List.length_append,lenL,lenR] using ha',
      hWL.append wR',.step hsem semL semR⟩
  have stepLeaf : ∀ d (u : State b), d < 2^b → Depth u d 0 → D d 0 u →
      ∃ t steps, Exec (leafCode q r) u steps t ∧ steps ≤ 4+Leaf.toll r d ∧ U d 0 t := by
    intro d u hfit hd hh
    obtain ⟨he,hE,gs,hL,hW,hsem⟩ := hh
    have hed : d=h := by omega
    subst d
    have hL' : gs.length = da := by simpa [Schedule.records] using hL
    obtain ⟨t,ex,w,entry,_⟩ := leaf_exec c hs hE hd fh hW.cursor (by
      change pc+4*(da+r^h+Schedule.records bk 0 h) ≤ 2^b at fit
      omega)
    rw [hcq] at ex
    exact ⟨t,_,ex,Nat.le_refl _,by omega,entry,gs++Leaf.tape (leafFits hs),
      by simp [hL',Schedule.records],hW.append w,.leaf hsem⟩
  have stepU : ∀ d e (u : State b), d+e+1 < 2^b → Depth u d e → U (d+1) e u →
      ∃ t steps, Exec (phase R enc .out) u steps t ∧ steps ≤ Round.charge .out i j k r d e ∧ U d (e+1) t := by
    intro d e u hf hd hh
    obtain ⟨he,hE,gs,hL,hW,hsem⟩ := hh
    have hde : d+(e+1)=h := by omega
    have ha := Schedule.records_le bk d (e+1)
    rw [hde,Schedule.records,show bk d e = record .out i j k r d e from (record_out i j k r d e).symm] at ha
    have hfit : pc+4*gs.length+4*record .out i j k r d e ≤ 2^b := by
      change pc+4*(da+r^h+Schedule.records bk 0 h) ≤ 2^b at fit
      omega
    obtain ⟨t,steps,g,hex,hclock,hLen,hw,hEntry,hY⟩ :=
      phase_exec c enc hcq R .out hi hj hk hr hs hE hd (by omega) hW.cursor fh fs hfit
    refine ⟨t,steps,hex,hclock,by omega,hEntry,gs++g,?_,hW.append hw,.step hsem hY⟩
    rw [List.length_append,hL,hLen,Schedule.records,show record .out i j k r d e = bk d e from record_out i j k r d e]
    omega
  have hLow : Walk.Preserves (lower R enc) := by
    obtain ⟨h0,h1,h2⟩ := phase_preserves R enc .left
    obtain ⟨h3,h4,h5⟩ := phase_preserves R enc .right
    exact ⟨by simp [lower,Rows.saves,h0,h3],by simp [lower,Rows.saves,h1,h4],
      by simp [lower,Rows.saves,h2,h5]⟩
  obtain ⟨t,steps,he,hcost,_,ho⟩ := control_exec (lower R enc) (leafCode q r) (phase R enc .out)
    hLow (leaf_preserves q r) (phase_preserves R enc .out)
    (leftRight i j k r) (Round.charge .out i j k r) (fun h => 4+Leaf.toll r h)
    D U hD hU stepD stepLeaf stepU hh init fh
  obtain ⟨_,_,gs,hL,hW,hSem⟩ := ho
  exact ⟨t,steps,gs,he,hcost,hL,hW,hSem⟩

end WMI.Packed.Producer

