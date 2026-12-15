import WMI.PackedRows

/-!
# Uniform finite-control schedule for recursive bilinear recipes

The control code is independent of matrix size. It visits the binary
multiply layer between a down sweep and its mirrored up sweep. A transform
callback sees node-prefix depth d and suffix depth e (so d+e+1=h).
The standalone power primitive computes the corresponding bank widths
and number of nodes. Both are charged scalar RAM programs, not extra
mathematical primitive instructions.
-/
namespace WMI.Packed.Walk
open WMI.RAM
variable {b : ℕ} {s t : State b}

theorem wAdd (a c : ℕ) :
    Bin.eval .add (word b a) (word b c) = word b (a+c) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,← Nat.add_mod]

theorem wMul (a c : ℕ) :
    Bin.eval .mul (word b a) (word b c) = word b (a*c) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,← Nat.mul_mod]

theorem wSub {a c : ℕ} (ha : a < 2^b) (hc : c ≤ a) :
    Bin.eval .sub (word b a) (word b c) = word b (a-c) := by
  rw [Bin.eval,word_exact ha,word_exact (show c < 2^b by omega)]
  apply Fin.ext
  rw [word_val,word_val,show a+2^b-c = a-c+2^b by omega,Nat.add_mod_right]

theorem wNonzero {a : ℕ} (ha : a < 2^b) (h : 0 < a) : word b a ≠ word b 0 := by
  intro he
  have hh := congrArg Fin.val he
  rw [word_exact ha,word_exact (show 0 < 2^b by omega)] at hh
  omega

/-- r66 = base, r67 = exponent (consumed), r68 = result, r69 = one. -/
def strides : List Op := [.alu .mul 68 68 66, .alu .sub 67 67 69]
def powerLoop : Cmd := .loop 67 (block strides)
def power : Cmd := .seq (block [.lit 68 1,.lit 69 1]) powerLoop

private theorem powerLoop_exec {a n u : ℕ}
    (ha : s.reg 66 = word b a) (hn : s.reg 67 = word b n)
    (hu : s.reg 68 = word b u) (h1 : s.reg 69 = word b 1) (fit : n < 2^b) :
    ∃ t, Exec powerLoop s (1+4*n) t ∧ t.reg 67 = word b 0 ∧
      t.reg 68 = word b (u*a^n) ∧ t.mem = s.mem := by
  induction n generalizing s u with
  | zero => exact ⟨s,.stop hn,hn,by simpa using hu,rfl⟩
  | succ n ih =>
    let v := execute strides s
    have h67 : v.reg 67 = word b n := by
      change Bin.eval .sub (s.reg 67) (s.reg 69) = _
      rw [hn,h1,wSub fit (Nat.succ_le_succ (Nat.zero_le _))]
      rfl
    have h68 : v.reg 68 = word b (u*a) := by
      change Bin.eval .mul (s.reg 68) (s.reg 66) = _
      rw [hu,ha,wMul]
    obtain ⟨t,he,h0,hr,hm⟩ := ih (s:=v) ha h67 h68 h1 (by omega)
    have he' : Exec powerLoop s (1+4*(n+1)) t := by
      rw [show 1+4*(n+1)=1+strides.length+1+(1+4*n) by simp [strides]; omega]
      exact .more (hn ▸ wNonzero fit (by omega)) (block_exec _ _) he
    refine ⟨t,he',h0,?_,hm⟩
    rwa [Nat.pow_succ',← Nat.mul_assoc]

theorem power_exec {a n : ℕ} (ha : s.reg 66 = word b a) (hn : s.reg 67 = word b n)
    (fit : n < 2^b) :
    ∃ t, Exec power s (3+4*n) t ∧ t.reg 67 = word b 0 ∧
      t.reg 68 = word b (a^n) ∧ t.mem = s.mem := by
  obtain ⟨t,he,h0,hr,hm⟩ := powerLoop_exec
    (s:=execute [.lit 68 1,.lit 69 1] s) ha hn rfl rfl fit
  refine ⟨t,?_,h0,by simpa using hr,hm⟩
  rw [show 3+4*n = ([Op.lit 68 1,.lit 69 1]).length+(1+4*n) by simp; omega]
  exact .seq (block_exec _ _) he

/-- Depth counters of a down/up pass. They are never held in ordinary
memory, so allocator, tape emitter and tensor transform callbacks can
all be composed without shadowing them. -/
structure Depth (s : State b) (d e : ℕ) : Prop where
  pre : s.reg 60 = word b d
  post : s.reg 61 = word b e
  one : s.reg 62 = word b 1

def Preserves (c : Cmd) : Prop :=
  Rows.saves 60 c = true ∧ Rows.saves 61 c = true ∧ Rows.saves 62 c = true

theorem Depth.frame {c : Cmd} {n d e : ℕ} (h : Depth s d e)
    (he : Exec c s n t) (hc : Preserves c) : Depth t d e :=
  ⟨(Rows.saved he 60 hc.1).trans h.pre,
   (Rows.saved he 61 hc.2.1).trans h.post,
   (Rows.saved he 62 hc.2.2).trans h.one⟩

def downBody (step : Cmd) : Cmd :=
  .seq (.op (.alu .sub 61 61 62)) (.seq step (.op (.alu .add 60 60 62)))

def upBody (step : Cmd) : Cmd :=
  .seq (.op (.alu .sub 60 60 62)) (.seq step (.op (.alu .add 61 61 62)))

def down (step : Cmd) : Cmd := .loop 61 (downBody step)
def up (step : Cmd) : Cmd := .loop 60 (upBody step)

def control (desc leaf asc : Cmd) : Cmd :=
  .seq (block [.lit 60 0,.lit 62 1]) (.seq (down desc) (.seq leaf (up asc)))

/-- The same set of (prefix,suffix) pairs in opposite orders. Burden of
computing bank pointers during a callback is part of the toll. -/
def downToll (cost : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | d, e+1 => 4+cost d e + downToll cost (d+1) e

def upToll (cost : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d+1, e => 4+cost d e + upToll cost d (e+1)

private theorem down_exec (c : Cmd) (hc : Preserves c) (cost : ℕ → ℕ → ℕ)
    (P : ℕ → ℕ → State b → Prop)
    (step : ∀ d e (v : State b), d+e+1 < 2^b → Depth v d e → P d (e+1) v →
      ∃ w n, Exec c v n w ∧ n ≤ cost d e ∧ P (d+1) e w)
    {d e : ℕ} (h : Depth s d e) (hp : P d e s) (fit : d+e < 2^b)
    (erase : ∀ v d e, P d (e+1) v →
      P d (e+1) ((Op.alu .sub 61 61 62).exec v))
    (fold : ∀ v d e, P (d+1) e v →
      P (d+1) e ((Op.alu .add 60 60 62).exec v)) :
    ∃ t n, Exec (down c) s n t ∧ n ≤ downToll cost d e ∧
      Depth t (d+e) 0 ∧ P (d+e) 0 t := by
  induction e generalizing s d with
  | zero => exact ⟨s,1,.stop h.post,by simp [downToll],h,hp⟩
  | succ e ih =>
    let v := (Op.alu .sub 61 61 62).exec s
    have hv : Depth v d e := ⟨h.pre,by
      change Bin.eval .sub (s.reg 61) (s.reg 62) = _
      rw [h.post,h.one,wSub (by omega) (by omega)]
      rfl,h.one⟩
    obtain ⟨w,n,he,hcost,hh⟩ := step d e v (by omega) hv (erase _ _ _ hp)
    have hw := hv.frame he hc
    let u := (Op.alu .add 60 60 62).exec w
    have hu : Depth u (d+1) e := ⟨by
      change Bin.eval .add (w.reg 60) (w.reg 62) = _
      rw [hw.pre,hw.one,wAdd],hw.post,hw.one⟩
    obtain ⟨t,m,ht,hcm,hd,ht'⟩ := ih hu (fold _ _ _ hh) (by omega)
    have ex : Exec (down c) s (1+(1+(n+1))+1+m) t :=
      .more (h.post ▸ wNonzero (by omega) (by omega)) (.seq .op (.seq he .op)) ht
    exact ⟨t,_,ex,by rw [downToll]; omega,by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hd,
      by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ht'⟩

private theorem up_exec (c : Cmd) (hc : Preserves c) (cost : ℕ → ℕ → ℕ)
    (P : ℕ → ℕ → State b → Prop)
    (step : ∀ d e (v : State b), d+e+1 < 2^b → Depth v d e → P (d+1) e v →
      ∃ w n, Exec c v n w ∧ n ≤ cost d e ∧ P d (e+1) w)
    {d e : ℕ} (h : Depth s d e) (hp : P d e s) (fit : d+e < 2^b)
    (erase : ∀ v d e, P (d+1) e v →
      P (d+1) e ((Op.alu .sub 60 60 62).exec v))
    (fold : ∀ v d e, P d (e+1) v →
      P d (e+1) ((Op.alu .add 61 61 62).exec v)) :
    ∃ t n, Exec (up c) s n t ∧ n ≤ upToll cost d e ∧
      Depth t 0 (d+e) ∧ P 0 (d+e) t := by
  induction d generalizing s e with
  | zero => simpa only [upToll,Nat.zero_add] using (show ∃ t n, Exec (up c) s n t ∧ n ≤ 1 ∧ Depth t 0 e ∧ P 0 e t from ⟨s,1,.stop h.pre,Nat.le_refl _,h,hp⟩)
  | succ d ih =>
    let v := (Op.alu .sub 60 60 62).exec s
    have hv : Depth v d e := ⟨by
      change Bin.eval .sub (s.reg 60) (s.reg 62) = _
      rw [h.pre,h.one,wSub (by omega) (by omega)]
      rfl,h.post,h.one⟩
    obtain ⟨w,n,he,hcost,hh⟩ := step d e v (by omega) hv (erase _ _ _ hp)
    have hw := hv.frame he hc
    let u := (Op.alu .add 61 61 62).exec w
    have hu : Depth u d (e+1) := ⟨hw.pre,by
      change Bin.eval .add (w.reg 61) (w.reg 62) = _
      rw [hw.post,hw.one,wAdd],hw.one⟩
    obtain ⟨t,m,ht,hcm,hd,ht'⟩ := ih hu (fold _ _ _ hh) (by omega)
    have ex : Exec (up c) s (1+(1+(n+1))+1+m) t :=
      .more (h.pre ▸ wNonzero (by omega) (by omega)) (.seq .op (.seq he .op)) ht
    exact ⟨t,_,ex,by rw [upToll]; omega,by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hd,
      by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ht'⟩

/-- An invariant may mention memory, tape cursor and all scratch registers
except the three reserved control registers, which are exposed separately. -/
def Stable (P : ℕ → ℕ → State b → Prop) : Prop :=
  ∀ d e s t, s.mem = t.mem →
    (∀ z : Reg, z ≠ 60 → z ≠ 61 → z ≠ 62 → s.reg z = t.reg z) →
    P d e s → P d e t

/-- Raw RAM cost of a full down/leaf/up traversal. The callbacks need
independent code certificates, not preloaded records. -/
theorem control_exec (desc leaf asc : Cmd) (hdesc : Preserves desc) (hleaf : Preserves leaf)
    (hasc : Preserves asc) (dc ac : ℕ → ℕ → ℕ) (lc : ℕ → ℕ)
    (D U : ℕ → ℕ → State b → Prop) (hD : Stable D) (hU : Stable U)
    (stepD : ∀ d e (v : State b), d+e+1 < 2^b → Depth v d e → D d (e+1) v →
      ∃ w n, Exec desc v n w ∧ n ≤ dc d e ∧ D (d+1) e w)
    (stepLeaf : ∀ d (v : State b), d < 2^b → Depth v d 0 → D d 0 v →
      ∃ w n, Exec leaf v n w ∧ n ≤ lc d ∧ U d 0 w)
    (stepU : ∀ d e (v : State b), d+e+1 < 2^b → Depth v d e → U (d+1) e v →
      ∃ w n, Exec asc v n w ∧ n ≤ ac d e ∧ U d (e+1) w)
    {h : ℕ} (hraw : s.reg 61 = word b h) (hinit : D 0 h s) (fit : h < 2^b) :
    ∃ t n, Exec (control desc leaf asc) s n t ∧
      n ≤ 2+downToll dc 0 h+lc h+upToll ac h 0 ∧ Depth t 0 h ∧ U 0 h t := by
  let v := execute [.lit 60 0,.lit 62 1] s
  have hv : Depth v 0 h := ⟨rfl,hraw,rfl⟩
  have hk : D 0 h v := hD _ _ s v rfl
    (by intro z h₀ _ h₂; simp [v,Op.exec,State.put_ne,h₀,h₂]) hinit
  obtain ⟨a,n,he,hn,hadep,ha⟩ := down_exec desc hdesc dc D stepD hv hk (by simpa using fit)
    (fun v d e hp => hD _ _ v ((Op.alu .sub 61 61 62).exec v) rfl (by intro z _ hh _; simp [Op.exec,State.put_ne,hh]) hp)
    (fun v d e hp => hD _ _ v ((Op.alu .add 60 60 62).exec v) rfl (by intro z hh _ _; simp [Op.exec,State.put_ne,hh]) hp)
  simp only [Nat.zero_add] at hadep ha
  obtain ⟨u,k,hl,hk',hu⟩ := stepLeaf h a fit hadep ha
  obtain ⟨t,l,ht,htc,htdep,htp⟩ := up_exec asc hasc ac U stepU
    (hadep.frame hl hleaf) hu (by simpa using fit)
    (fun v d e hp => hU _ _ v ((Op.alu .sub 60 60 62).exec v) rfl (by intro z hh _ _; simp [Op.exec,State.put_ne,hh]) hp)
    (fun v d e hp => hU _ _ v ((Op.alu .add 61 61 62).exec v) rfl (by intro z _ hh _; simp [Op.exec,State.put_ne,hh]) hp)
  exact ⟨t,2+(n+(k+l)),.seq (block_exec _ _) (.seq he (.seq hl ht)),by omega,
    by simpa using htdep,by simpa using htp⟩

end WMI.Packed.Walk

