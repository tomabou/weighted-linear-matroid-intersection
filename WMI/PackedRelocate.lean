import WMI.PackedFrame

/-!
# An offset-addressed instance of the packed matrix command

The original kernel uses registers 0 through 136. Reserve register 255
for a base address and 254 for an address temporary. Split each memory
instruction into one address addition and the original access. This
translation doubles the clock at most and leaves all other instructions
unchanged. The virtual address map is a permutation of the whole word
space, so the simulation itself needs no non-wrapping hypothesis.
-/
namespace WMI.Packed.Relocate
open WMI.RAM
variable {b : ℕ} {s t v : State b} {off : Word b}

def shift (off x : Word b) : Word b := word b (x.val+off.val)

private theorem cancel {x y : Word b} (h : shift off x = shift off y) : x = y := by
  have he := congrArg Fin.val h
  simp only [shift,word_val] at he
  have hx := x.isLt
  have hy := y.isLt
  have ho := off.isLt
  have reduce (z : Word b) : (z.val+off.val) % 2^b =
      if z.val+off.val < 2^b then z.val+off.val else z.val+off.val-2^b := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  rw [reduce,reduce] at he
  apply Fin.ext
  split at he <;> split at he <;> omega

def virtual (off : Word b) (s : State b) : State b :=
  ⟨s.reg, fun x => s.mem (shift off x)⟩

structure Match (off : Word b) (guest host : State b) : Prop where
  atBase : host.reg 255 = off
  low : ∀ z : Reg, z.val ≤ 136 → host.reg z = guest.reg z
  mem : ∀ x : Word b, host.mem (shift off x) = guest.mem x

def Proper : Op → Prop
  | .lit d _ => d.val ≤ 136
  | .mov d x | .load d x | .store d x => d.val ≤ 136 ∧ x.val ≤ 136
  | .alu _ d x y => d.val ≤ 136 ∧ x.val ≤ 136 ∧ y.val ≤ 136

def Safe : Cmd → Prop
  | .skip => True
  | .op o => Proper o
  | .seq x y => Safe x ∧ Safe y
  | .branch z x y => z.val ≤ 136 ∧ Safe x ∧ Safe y
  | .loop z x => z.val ≤ 136 ∧ Safe x

def scalar : Op → Cmd
  | .load d x => .seq (.op (.alu .add 254 x 255)) (.op (.load d 254))
  | .store x v => .seq (.op (.alu .add 254 x 255)) (.op (.store 254 v))
  | o => .op o

def rebase : Cmd → Cmd
  | .skip => .skip
  | .op o => scalar o
  | .seq x y => .seq (rebase x) (rebase y)
  | .branch z x y => .branch z (rebase x) (rebase y)
  | .loop z x => .loop z (rebase x)

def Preserves (s t : State b) := ∀ z : Reg, 136 < z.val → z ≠ 254 → t.reg z = s.reg z

theorem Match.put (h : Match off s t) (d : Reg) (hd : d.val ≤ 136) (w : Word b) :
    Match off (s.put d w) (t.put d w) ∧ Preserves t (t.put d w) := by
  refine ⟨⟨?_,?_,h.mem⟩,?_⟩
  · rw [State.put_ne _ _ (by intro e; rw [← e] at hd; contradiction : (255:Reg) ≠ d)]
    exact h.atBase
  · intro z hz
    by_cases he : z = d
    · rw [he,State.put_eq,State.put_eq]
    · rw [State.put_ne _ _ he,State.put_ne _ _ he,h.low z hz]
  · intro z hz _
    exact State.put_ne _ _ (by intro e; rw [e] at hz; omega)

theorem Preserves.then {w : State b} (h : Preserves s t) (g : Preserves t w) : Preserves s w :=
  fun z hz he => (g z hz he).trans (h z hz he)

theorem Match.address (h : Match off s t) (x : Reg) (hx : x.val ≤ 136) :
    let v := (Op.alu .add 254 x 255).exec t
    Match off s v ∧ Preserves t v ∧ v.reg 254 = shift off (s.reg x) := by
  intro v
  refine ⟨⟨h.atBase,?_,h.mem⟩,?_,?_⟩
  · intro z hz
    exact (State.put_ne _ _ (show z ≠ (254:Reg) by intro he; rw [he] at hz; contradiction)).trans
      (h.low z hz)
  · exact fun _ _ he => State.put_ne _ _ he
  · change Bin.eval .add (t.reg x) (t.reg 255) = _
    rw [h.low x hx,h.atBase]; rfl

private theorem scalar_exec (h : Match off s t) (o : Op) (ok : Proper o) :
    ∃ w n, Exec (scalar o) t n w ∧ n ≤ 2 ∧ Match off (o.exec s) w ∧ Preserves t w := by
  cases o with
  | lit d x =>
    exact ⟨_,1,.op,by decide,h.put d ok _⟩
  | mov d x =>
    refine ⟨_,1,.op,by decide,?_⟩
    change Match off (s.put d (s.reg x)) (t.put d (t.reg x)) ∧ Preserves t (t.put d (t.reg x))
    rw [h.low x ok.2]
    exact h.put d ok.1 _
  | alu f d x y =>
    refine ⟨_,1,.op,by decide,?_⟩
    simp only [Op.exec,h.low x ok.2.1,h.low y ok.2.2]
    exact h.put d ok.1 _
  | load d x =>
    obtain ⟨ha,hf,hx⟩ := h.address x ok.2
    let u := (Op.alu .add 254 x 255).exec t
    refine ⟨_,2,.seq .op .op,by decide,?_⟩
    change Match off (s.put d _) (u.put d (u.mem (u.reg 254))) ∧
      Preserves t (u.put d (u.mem (u.reg 254)))
    rw [hx,ha.mem]
    obtain ⟨hm,hp⟩ := ha.put d ok.1 (s.mem (s.reg x))
    exact ⟨hm,hf.then hp⟩
  | store x y =>
    obtain ⟨ha,hf,hx⟩ := h.address x ok.1
    let u := (Op.alu .add 254 x 255).exec t
    refine ⟨_,2,.seq .op .op,by decide,⟨ha.atBase,ha.low,?_⟩,hf⟩
    intro z
    change (u.write (u.reg 254) (u.reg y)).mem (shift off z) =
      (s.write (s.reg x) (s.reg y)).mem z
    rw [hx,ha.low y ok.2]
    by_cases he : z = s.reg x
    · rw [he,State.write_eq,State.write_eq]
    · rw [State.write_ne _ _ (mt cancel he),State.write_ne _ _ he,ha.mem]

theorem translate {cmd : Cmd} {n : ℕ} (e : Exec cmd s n v) (ok : Safe cmd)
    (h : Match off s t) :
    ∃ w k, Exec (rebase cmd) t k w ∧ k ≤ 2*n ∧ Match off v w ∧ Preserves t w := by
  induction e generalizing t with
  | skip => exact ⟨_,0,.skip,Nat.le_refl _,h,fun _ _ _ => rfl⟩
  | op => exact scalar_exec h _ ok
  | seq _ _ ih it =>
    obtain ⟨_,_,eh,hn,hm,hp⟩ := ih ok.1 h
    obtain ⟨_,_,et,tn,tm,tp⟩ := it ok.2 hm
    exact ⟨_,_,.seq eh et,by omega,tm,hp.then tp⟩
  | yes hn _ ih =>
    obtain ⟨_,_,eh,hk,hm,hp⟩ := ih ok.2.1 h
    exact ⟨_,_,.yes ((h.low _ ok.1).trans_ne hn) eh,by omega,hm,hp⟩
  | no hz _ ih =>
    obtain ⟨_,_,eh,hk,hm,hp⟩ := ih ok.2.2 h
    exact ⟨_,_,.no ((h.low _ ok.1).trans hz) eh,by omega,hm,hp⟩
  | stop hz => exact ⟨_,_,.stop ((h.low _ ok.1).trans hz),by decide,h,fun _ _ _ => rfl⟩
  | more hn _ _ ih it =>
    obtain ⟨_,_,eh,hk,hm,hp⟩ := ih ok.2 h
    obtain ⟨_,_,et,tn,tm,tp⟩ := it ok hm
    exact ⟨_,_,.more ((h.low _ ok.1).trans_ne hn) eh et,by omega,tm,hp.then tp⟩

theorem start (s : State b) (ho : s.reg 255 = off) :
    Match off (virtual off s) s := ⟨ho,fun _ _ => rfl,fun _ => rfl⟩

/-- Frame recovered by inverting the modular address translation. In
particular, a host address below the displacement is a high address in
the simulated memory, rather than an alias of the active interval. -/
theorem outside {w : State b} {L : ℕ} (H : Match off v w)
    (hf : ∀ x : Word b, L ≤ x.val → v.mem x = (virtual off s).mem x)
    (safe : off.val+L ≤ 2^b) (a : Word b) (ha : a.val < off.val ∨ off.val+L ≤ a.val) :
    w.mem a = s.mem a := by
  obtain ⟨x,he,hx⟩ : ∃ x : Word b, shift off x = a ∧ L ≤ x.val := by
    rcases ha with hs|hs
    · refine ⟨⟨a.val+2^b-off.val,by omega⟩,Fin.ext ?_,?_⟩
      · change (a.val+2^b-off.val+off.val) % 2^b = a.val
        rw [Nat.sub_add_cancel (by omega),Nat.add_mod_right,Nat.mod_eq_of_lt a.isLt]
      · change L ≤ a.val+2^b-off.val; omega
    · refine ⟨⟨a.val-off.val,by omega⟩,Fin.ext ?_,?_⟩
      · change (a.val-off.val+off.val) % 2^b = a.val
        rw [Nat.sub_add_cancel (by omega),Nat.mod_eq_of_lt a.isLt]
      · change L ≤ a.val-off.val; omega
  rw [← he]
  exact (H.mem x).trans (hf x hx)

end WMI.Packed.Relocate

namespace WMI.Packed.Relocate
open WMI.RAM WMI.Packed.Tensor

def low : Op → Bool
  | .lit d _ => decide (d.val ≤ 136)
  | .mov d x | .load d x | .store d x => decide (d.val ≤ 136 ∧ x.val ≤ 136)
  | .alu _ d x y => decide (d.val ≤ 136 ∧ x.val ≤ 136 ∧ y.val ≤ 136)

def check : Cmd → Bool
  | .skip => true
  | .op o => low o
  | .seq x y => check x && check y
  | .branch z x y => decide (z.val ≤ 136) && (check x && check y)
  | .loop z x => decide (z.val ≤ 136) && check x

private theorem verified {c : Cmd} (h : check c = true) : Safe c := by
  induction c with
  | skip => trivial
  | op o => cases o <;> simpa only [check,low,decide_eq_true_eq,Safe,Proper] using h
  | seq x y ih it =>
    rw [check,Bool.and_eq_true] at h
    exact ⟨ih h.1,it h.2⟩
  | branch z x y ih it =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1,ih h.2.1,it h.2.2⟩
  | loop z x ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1,ih h.2⟩

private theorem append {xs ys : List Op} (hx : check (block xs) = true)
    (hy : check (block ys) = true) : check (block (xs++ys)) = true := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    rw [block,check,Bool.and_eq_true] at hx
    exact Bool.and_eq_true _ _ |>.mpr ⟨hx.1,ih hx.2⟩

private theorem flat {α : Type} {f : α → List Op} (hf : ∀ x, check (block (f x)) = true)
    (xs : List α) : check (block (xs.flatMap f)) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons]
    exact append (hf x) ih

private theorem field {F : Type} (c : Codec F) (f : F → F → F) :
    check (block (Packed.code c f)) = true :=
  append (flat (f:=clear c) (by intro x; rfl) _)
    (flat (f:=fire c f) (by intro x; rfl) _)

private theorem interpreter {F : Type} (c : Codec F) (f g : F → F → F) :
    check (Tape.program c f g) = true := by
  simp only [Tape.program,Tape.body,Tape.dispatch,check,field]
  rfl

private theorem form (q : ℕ) (xs : List ℕ) : check (Form.code q xs) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Form.code,check,ih]; rfl

private theorem map (q : ℕ) (rows : List (List ℕ)) :
    check (Transform.mapCode q rows) = true := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [Transform.mapCode,Transform.mapRow,Form.compactCode,check,form,ih]
    rfl

private theorem stage (q i j k r n : ℕ) (side : Stage.Side) (rows : List (List ℕ)) :
    check (Stage.code q i j k r side n rows) = true := by
  simp only [Stage.code,Layer.layer,Walk.nodes,Walk.nodesLoop,Layer.node,check,map]
  cases side <;> rfl

theorem kernel_safe {F : Type} [CommSemiring F] {q i j k r : ℕ}
    (a : ℕ) (c : Codec F) (R : Recipe F i j k r) (enc : F ≃ Fin q) :
    Safe (DriveBoot.program a c R enc) := by
  apply verified
  have ph (side : Stage.Side) : check (Round.phase R enc side) = true := stage _ _ _ _ _ _ _ _
  have pr : check (Producer.code R enc) = true := by
    simp only [Producer.code,Producer.lower,Walk.control,Walk.down,Walk.up,Walk.downBody,
      Walk.upBody,check,ph]
    rfl
  simp only [DriveBoot.program,Transfer.code,Transfer.writeAll,check,pr,interpreter]
  rfl

end WMI.Packed.Relocate

namespace WMI.Packed.Relocate
open WMI.RAM WMI.Packed.Tensor WMI.Packed.Tape WMI.Packed.Arena
open WMI.Packed.DriveBoot WMI.Packed.Transfer WMI.Packed.Evaluation

variable {F : Type} [CommSemiring F] {q i j k r b a u bank z X Y p l w : ℕ} {s : State b}

/-- One relocatable product. The caller owns everything outside
[off,off+limit). Input and output wires are measured relative to off,
and `virtual` is just their modular address translation. No preservation
of volatile registers 0..136 or 254 is promised. This is an entry/exit
frame for a sequential caller, not an isolation or non-access statement
about memory at intermediate instructions. -/
theorem multiply (c : Codec F) (R : Recipe F i j k r) (enc : F ≃ Fin q) (off : Word b)
    (hcq : c.symbols.length = q)
    (hi : i*k ≤ r) (hj : k*j ≤ r) (hk : i*j ≤ r)
    (h₁ : 0 < i) (h₂ : 0 < j) (h₃ : 0 < k) (h₄ : 2 ≤ r)
    (ha : 2 ≤ a) (hu : 0 < u) (H : Input s bank z u X Y p l w)
    (huFit : a*u ≤ 2^b) (hb : 2 < b) (ho : s.reg 255 = off)
    (hx : X+p*l ≤ bank) (hy : Y+l*w ≤ bank) (hz : z < bank+q)
    (shape : ∀ h, DepthFits a u h → p ≤ i^h ∧ l ≤ k^h ∧ w ≤ j^h)
    (space : ∀ h, DepthFits a u h → off.val+Guard.limit bank q i j k r h < 2^b ∧ r^h < 2^b)
    (lay : ∀ m, m*c.symbols.length ≤ 2^b → Layout c m b) :
    ∃ h t n, DepthFits a u h ∧ Exec (rebase (DriveBoot.program a c R enc)) s n t ∧
      n ≤ 2*(26+9*h+Transfer.charge c i j k r h) ∧ Preserves s t ∧
      (∀ x : Word b, x.val < off.val ∨ off.val+Guard.limit bank q i j k r h ≤ x.val →
        t.mem x = s.mem x) ∧
      ∀ (lane : Fin b) (d : Values F (physical bank q r h))
        (M : Matrix (Fin p) (Fin l) F) (N : Matrix (Fin l) (Fin w) F),
        Represents c (virtual off s) lane d → Constants d enc bank z → Transfer.flat d X M → Transfer.flat d Y N →
        ∀ (row : Fin p) (col : Fin w) (wire : Fin (physical bank q r h)),
          wire.val = Arena.wires bank q r h+(row.val*j^h+col.val) →
          Enc c (virtual off t) (base c b wire) lane ((M*N) row col) := by
  have Hv : Input (virtual off s) bank z u X Y p l w :=
    ⟨H.alphabet,H.zero,H.scale,H.left,H.right,H.rows,H.inner,H.columns⟩
  have safe (h : ℕ) (hh : DepthFits a u h) :
      cursor bank q r h+4*records i j k r h < 2^b ∧ r^h < 2^b := by
    obtain ⟨hf,hr⟩ := space h hh
    exact ⟨(Nat.le_add_left _ _).trans_lt hf,hr⟩
  obtain ⟨h,v,n,hh,he,ht,hout⟩ := DriveBoot.exec c R enc hcq hi hj hk h₁ h₂ h₃ h₄ ha hu
    Hv huFit hb (fun h hh => Room.plan hx hy hz (Nat.le_refl _) hi hj hk (shape h hh).1
      (shape h hh).2.1 (shape h hh).2.2) safe lay
  obtain ⟨hp,hl,hw⟩ := shape h hh
  obtain ⟨hf,hs⟩ := safe h hh
  have hlo : physical bank q r h*c.symbols.length ≤ 2^b := by
    rw [hcq]
    unfold cursor at hf
    omega
  have hf' := Guard.high c R enc hcq hi hj hk h₁ h₂ h₃ h₄ ha hu Hv huFit hb hh hx hy hz
    hp hl hw hf hs (lay _ hlo) he
  obtain ⟨t,m,e,hcost,match',regs⟩ := translate he (kernel_safe _ _ _ _) (start s ho)
  refine ⟨h,t,m,hh,e,hcost.trans (Nat.mul_le_mul_left _ ht),regs,
    outside match' hf' (space h hh).1.le,?_⟩
  intro lane d M N hd heq hM hN row col wire hw' x
  change (t.mem (shift off (slot c (base c b wire) x))).val.testBit lane.val = true ↔ x = _
  rw [match'.mem]
  exact hout lane d M N hd heq hM hN row col wire hw' x

end WMI.Packed.Relocate
