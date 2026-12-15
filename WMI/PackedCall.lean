import WMI.PackedPlaced
import WMI.PackedBroadcast

/-!
# Packed matrix multiplication as a callable RAM routine

The caller supplies dimensions, locations and the two row-major operands.
The command writes the field literals and computes the product and its
physical base and row stride. All auxiliary wires may initially be dirty.
Outside the selected memory interval, return values are precisely the
entry values. This is a sequential calling convention, not a restriction
on intermediate accesses.
-/
namespace WMI.Packed.Call

open WMI.RAM WMI.Contract WMI.Packed.Tape WMI.Packed.Form WMI.Packed.Arena
open WMI.Packed.Evaluation WMI.Packed.DriveBoot WMI.Packed.Walk

variable {F : Type} {b q bank X Y p l w m u : ℕ} {s t : State b}
    {off : Word b} {enc : F ≃ Fin q} {lane : Fin b}

def RowsAt (e : F ≃ Fin q) (s : State b) (lane : Fin b) (ptr step : ℕ)
    (M : Matrix (Fin p) (Fin l) F) : Prop :=
  ∀ x y, Enc (Image.codec e) s (word b (ptr+x.val*step+y.val*q)) lane (M x y)

def InMatrix (e : F ≃ Fin q) (s : State b) (off : Word b) (lane : Fin b) (addr : ℕ)
    (M : Matrix (Fin p) (Fin l) F) :=
  RowsAt e s lane (off.val+addr*q) (l*q) M

def Populated (e : F ≃ Fin q) (s : State b) (off : Word b) (bank : ℕ) :=
  ∀ (lane : Fin b) (x : F),
    Enc (Image.codec e) s (word b (off.val+(bank+(e x).val)*q)) lane x

def Cell (e : F ≃ Fin q) (s : State b) (off : Word b) (lane : Fin b) (z : ℕ) (x : F) :=
  Enc (Image.codec e) s (word b (off.val+z*q)) lane x

theorem cell_virtual (z : Fin m) (x : F) :
    Cell enc s off lane z.val x ↔
    Enc (Image.codec enc) (Relocate.virtual off s) (base (Image.codec enc) b z) lane x := by
  have h (y : F) : Relocate.shift off (word b (z.val*q+(enc y).val)) =
      word b (off.val+z.val*q+(enc y).val) := by
    change Bin.eval .add (word b _) off = _
    have H := wAdd (b:=b) (z.val*q+(enc y).val) off.val
    rw [word_round] at H
    rw [H]; congr 1; omega
  unfold Cell Enc
  simp only [base,Image.codec_len,hit,RowMajor.slot_word,Relocate.virtual,h]

/-- Optional semantic values are recovered from physical planes lane by lane.
A wire which is not one-hot need not correspond to any value. -/
theorem decode (e : F ≃ Fin q) (s : State b) (off : Word b) (lane : Fin b) (m : ℕ) :
    ∃ v : Values F m, Represents (Image.codec e) (Relocate.virtual off s) lane v ∧
      ∀ z x, Cell e s off lane z x → At v z x := by
  classical
  let v : Values F m := fun z =>
    if h : ∃ x, Cell e s off lane z.val x then some h.choose else none
  refine ⟨v,?_,?_⟩
  · intro z x hv
    unfold v at hv
    split at hv
    · rename_i h
      exact (cell_virtual z x).mp ((Option.some.inj hv : h.choose = x) ▸ h.choose_spec)
    · contradiction
  · intro z x hx i hi
    have hh : ∃ y, Cell e s off lane i.val y := ⟨x,hi.symm ▸ hx⟩
    have H : hh.choose = x := by
      rw [← hi] at hx
      exact (hx hh.choose).mp ((hh.choose_spec hh.choose).mpr rfl)
    simp [v,hh,H]

theorem read_matrix {v : Values F m} {M : Matrix (Fin p) (Fin l) F}
    (h : ∀ z x, Cell enc s off lane z x → At v z x) (hin : InMatrix enc s off lane X M) :
    Transfer.flat v X M := by
  intro x y
  apply h
  unfold Cell
  rw [show off.val+(X+(x.val*l+y.val))*q = off.val+X*q+x.val*(l*q)+y.val*q by ring]
  exact hin x y

theorem preserve_inputs {M : Matrix (Fin p) (Fin l) F}
    (hM : InMatrix enc s off lane X M)
    (hx : X+p*l ≤ bank) (hs : off.val+bank*q ≤ 2^b)
    (hf : Load.Outside s t (off.val+bank*q) (q*q)) :
    InMatrix enc t off lane X M := by
  intro x y z
  have hxy : x.val*l+y.val < p*l := Address.digit_lt x.isLt y.isLt
  have hz : (X+(x.val*l+y.val))*q+(enc z).val < bank*q :=
    Address.digit_lt (by omega) (enc z).isLt
  have H : off.val+X*q+x.val*(l*q)+y.val*q+(enc z).val < off.val+bank*q := by
    rw [show off.val+X*q+x.val*(l*q)+y.val*q+(enc z).val =
       off.val+((X+(x.val*l+y.val))*q+(enc z).val) by ring]
    omega
  have ht := hM x y z
  rw [hit,RowMajor.slot_word] at ht ⊢
  rw [hf _ (Or.inl (by rw [word_exact (H.trans_le hs)]; exact H))]
  exact ht

variable [Field F]
theorem populated {v : Values F m} (hp : Populated enc s off bank)
    (h : ∀ z x, Cell enc s off lane z x → At v z x) :
    Constants v enc bank (bank+(enc 0).val) := by
  refine ⟨fun c hc => ?_,h _ _ (hp lane 0)⟩
  apply h
  have he : (enc (Coeff.decode enc c)).val = c := by
    simp [Coeff.decode,hc]
  simpa only [Cell,he] using hp lane (Coeff.decode enc c)

structure Args (s : State b) (off : Word b) (bank u X Y p l w : ℕ) : Prop where
  offset : s.reg 255 = off
  alphabet : s.reg 50 = word b bank
  scale : s.reg 120 = word b u
  left : s.reg 124 = word b X
  right : s.reg 125 = word b Y
  rows : s.reg 127 = word b p
  inner : s.reg 128 = word b l
  columns : s.reg 129 = word b w

def setup (q z : ℕ) : List Op :=
  [.mov 137 50,.mov 138 120,.lit 56 z,.alu .add 56 50 56,
   .lit 30 0,.lit 32 q,.alu .mul 31 50 32,.alu .add 31 255 31,.lit 34 0,.lit 35 1]

def prepare (e : F ≃ Fin q) : Cmd :=
  .seq (block (setup q (e 0).val)) (Broadcast.fill false q)

def precharge (q : ℕ) := 10+Broadcast.ticks q q

def saved (s t : State b) := ∀ z : Reg, 139 ≤ z.val → z ≠ 149 → z ≠ 150 → z ≠ 254 →
  t.reg z = s.reg z

omit [Field F] in
private theorem fill_saves (q : ℕ) (z : Reg) (h : 38 < z.val) :
    Rows.saves z (Broadcast.fill false q) = true := by
  have hn (a : Reg) (ha : a.val ≤ 38) : z ≠ a := by intro e; subst a; omega
  simp [Broadcast.fill,Broadcast.item,Broadcast.before,Broadcast.inner,Broadcast.one,
    Broadcast.after,Rows.saves,Rows.silent,block,hn 30 (by decide),hn 31 (by decide),
    hn 32 (by decide),hn 33 (by decide),
    hn 36 (by decide),hn 37 (by decide),hn 38 (by decide)]

omit [Field F] in
private theorem setup_saves (q z0 : ℕ) (z : Reg) (h : 139 ≤ z.val) :
    Rows.saves z (block (setup q z0)) = true := by
  have hn (a : Reg) (ha : a.val ≤ 138) : z ≠ a := by intro e; subst a; omega
  simp [setup,Rows.saves,Rows.silent,block,hn 137 (by decide),hn 138 (by decide),
    hn 56 (by decide),hn 30 (by decide),hn 32 (by decide),hn 31 (by decide),
    hn 34 (by decide),hn 35 (by decide)]

theorem prepare_exec (e : F ≃ Fin q) (arg : Args s off bank u X Y p l w)
    (hq : q < 2^b) (hs : off.val+bank*q+q*q ≤ 2^b) :
    ∃ t, Exec (prepare e) s (precharge q) t ∧
      Input t bank (bank+(e 0).val) u X Y p l w ∧ t.reg 255 = off ∧
      t.reg 137 = word b bank ∧ t.reg 138 = word b u ∧ saved s t ∧
      Load.Outside s t (off.val+bank*q) (q*q) ∧ Populated e t off bank := by
  let v := execute (setup q (e 0).val) s
  have hv : Broadcast.Ready v 0 (off.val+bank*q) q := by
    refine ⟨rfl,?_,rfl,rfl,rfl⟩
    change Bin.eval .add (s.reg 255) (Bin.eval .mul (s.reg 50) (word b q)) = _
    rw [arg.offset,arg.alphabet,wMul]
    simpa using wAdd (b:=b) off.val (bank*q)
  obtain ⟨t,he,_,hf,hbit⟩ := Broadcast.fill_exec false hv (by simp) hs hq hq
  have fix (z : Reg) (hz : 38 < z.val) := Rows.saved he z (fill_saves q z hz)
  have et : Exec (prepare e) s (precharge q) t :=
    .seq (block_exec _ _) he
  refine ⟨t,et,⟨(fix 50 (by decide)).trans arg.alphabet,?_,
    (fix 120 (by decide)).trans arg.scale,(fix 124 (by decide)).trans arg.left,
    (fix 125 (by decide)).trans arg.right,(fix 127 (by decide)).trans arg.rows,
    (fix 128 (by decide)).trans arg.inner,(fix 129 (by decide)).trans arg.columns⟩,
    (fix 255 (by decide)).trans arg.offset,(fix 137 (by decide)).trans arg.alphabet,
    (fix 138 (by decide)).trans arg.scale,?_,hf,?_⟩
  · rw [fix 56 (by decide)]
    change Bin.eval .add (s.reg 50) (word b (e 0).val) = _
    rw [arg.alphabet,wAdd]
  · intro z hz _ _ _
    exact (fix z (by omega)).trans (Rows.saved (block_exec _ _) z (setup_saves _ _ z hz))
  · intro L x y
    rw [hit,RowMajor.slot_word,Nat.add_mul,← Nat.add_assoc,
      hbit _ (e x).isLt _ (e y).isLt L,Broadcast.entry,ite_eq_right (by decide),Nat.zero_add]
    constructor
    · intro hh
      have H := congrArg Fin.val hh
      rw [word_exact ((e x).isLt.trans hq),word_exact ((e y).isLt.trans hq)] at H
      exact e.injective (Fin.ext H.symm)
    · rintro rfl; rfl

def locate (q r : ℕ) : List Op :=
  [.lit 51 3,.alu .mul 51 51 61,.lit 52 (3+2*r),.alu .add 51 51 52,
   .alu .mul 149 51 149,.alu .add 149 137 149,.lit 52 q,.alu .add 149 149 52,
   .alu .mul 149 149 52,.alu .add 149 255 149,.alu .mul 150 150 52]

def finish (a q j r : ℕ) : Cmd :=
  .seq (.op (.mov 120 138)) (.seq (PadRAM.code a)
    (.seq (powInto r 61 149) (.seq (powInto j 61 150) (block (locate q r)))))

def postcharge (h : ℕ) := 30+13*h

def result (off : Word b) (bank q r h : ℕ) := off.val+Arena.wires bank q r h*q

theorem prepare_saves (e : F ≃ Fin q) (z : Reg) (hz : 139 ≤ z.val) :
    Rows.saves z (prepare e) = true :=
  (Bool.and_eq_true _ _).mpr ⟨setup_saves q _ z hz,fill_saves q z (by omega)⟩

theorem finish_saves (a q j r : ℕ) (z : Reg) (hz : 139 ≤ z.val) (hi : z ≠ 149)
    (hj : z ≠ 150) : Rows.saves z (finish a q j r) = true := by
  have hn (a : Reg) (ha : a.val < 139) : z ≠ a := by intro e; subst a; omega
  have hs := PadRAM.saves a z ⟨hn 61 (by decide),hn 121 (by decide),hn 122 (by decide),
    hn 123 (by decide),hn 133 (by decide)⟩
  have hp (c : ℕ) (d : Reg) (hd : z ≠ d) := powInto_saves c 61 d z hd
    (hn 66 (by decide)) (hn 67 (by decide)) (hn 68 (by decide)) (hn 69 (by decide))
  simp [finish,locate,Rows.saves,Rows.silent,block,hn 120 (by decide),hs,
    hp r 149 hi,hp j 150 hj,hn 51 (by decide),hn 52 (by decide),hi,hj]

theorem finish_exec {a h : ℕ} (j q r : ℕ) (hbank : s.reg 137 = word b bank)
    (hu : s.reg 138 = word b u) (ho : s.reg 255 = off)
    (ha : 2 ≤ a) (hu' : 0 < u) (hf : a*u ≤ 2^b) (hd : DepthFits a u h) :
    ∃ t, Exec (finish a q j r) s (postcharge h) t ∧ t.mem = s.mem ∧ saved s t ∧
      t.reg 149 = word b (result off bank q r h) ∧ t.reg 150 = word b (j^h*q) := by
  let v := (Op.mov 120 138).exec s
  obtain ⟨h',v₁,e₁,H,h₁,h₂,_,hm⟩ := PadRAM.depth_exec (s:=v) ha hu' hu hf
  have hh := Accelerated.same_depth ha hd h₁ h₂
  subst h'
  have hf' : h < 2^b := Nat.lt_two_pow_self.trans_le
    ((Nat.pow_le_pow_left ha h).trans (h₂.trans_le hf).le)
  obtain ⟨v₂,e₂,hR,hm₂⟩ := powInto_exec r h 61 149 (by decide) H.depth hf'
  have h₃ : v₂.reg 61 = word b h := (Rows.saved e₂ 61 rfl).trans H.depth
  obtain ⟨v₃,e₃,hJ,hm₃⟩ := powInto_exec j h 61 150 (by decide) h₃ hf'
  let t := execute (locate q r) v₃
  have hB : v₃.reg 137 = word b bank := (Rows.saved e₃ 137 rfl).trans
    ((Rows.saved e₂ 137 rfl).trans ((Rows.saved e₁ 137 rfl).trans hbank))
  have hO : v₃.reg 255 = off := (Rows.saved e₃ 255 rfl).trans
    ((Rows.saved e₂ 255 rfl).trans ((Rows.saved e₁ 255 rfl).trans ho))
  have hD := (Rows.saved e₃ 61 rfl).trans h₃
  have hV := (Rows.saved e₃ 149 rfl).trans hR
  have he : Exec (finish a q j r) s (postcharge h) t := by
    rw [show postcharge h = 1+((6+5*h)+((6+4*h)+((6+4*h)+(locate q r).length))) by
      simp [postcharge,locate]; omega]
    exact .seq .op (.seq e₁ (.seq e₂ (.seq e₃ (block_exec _ _))))
  refine ⟨t,he,hm₃.trans (hm₂.trans hm),fun z hz hi hj _ =>
    Rows.saved he z (finish_saves a q j r z hz hi hj),?_,?_⟩
  · change Bin.eval .add (v₃.reg 255) (Bin.eval .mul
      (Bin.eval .add (Bin.eval .add (v₃.reg 137) (Bin.eval .mul
        (Bin.eval .add (Bin.eval .mul (word b 3) (v₃.reg 61)) (word b (3+2*r))) (v₃.reg 149)))
        (word b q)) (word b q)) = _
    rw [hO,hB,hV,hD,wMul,wAdd,wMul,wAdd,wAdd,wMul,← word_round off,wAdd]
    unfold result Arena.wires temp Arena.output second first span
    simp only [word_round]; congr 1; ring
  · change Bin.eval .mul (v₃.reg 150) (word b q) = _
    rw [hJ,wMul]

end WMI.Packed.Call
