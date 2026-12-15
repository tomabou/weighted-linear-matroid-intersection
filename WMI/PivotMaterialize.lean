import WMI.PivotContext
import WMI.PivotSeed

/-!
# Fixed bank addresses and a runtime-computed packed width

For one of the two row-major dictionaries emitted by `Seed.cold`,
compute all five launch arguments from the original header. The
ordinary column count sets the lane width; both identity blocks are
included in the physical row stride.
-/
namespace WMI.PivotCache.Bank
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.Seed

variable {F : Type} [Field F] {b q r n d g : ℕ} {a : Problem F r n}
  {s t : State b} {e : F ≃ Fin q} {ha : a.admissible d}

def src (side : Bool) (r n : ℕ) := if side then second r n else first r n
def scan := Cmd.loop 188 (block Counter.shift)
def choose (side : Bool) : List Op :=
  [.mov 11 (if side then 96 else 95),.mov 13 91,.mov 15 92,.mov 203 205,
   .lit 190 1,.alu .shr 188 203 201]
def post : List Op := [.mov 17 190,.lit 12 13,.alu .add 12 185 12]
def prepare (side : Bool) (g : ℕ) :=
  Cmd.seq (block start) (.seq (block (choose side)) (.seq (block (AspectGate.power g))
    (.seq scan (block post))))

def setupCost (n g : ℕ) := 35 + g + 4*(n+2).log2

omit [Field F] in
theorem header (H : Boot.Raw s e a d) (hf : Cold.scratch r n < 2^b) : Header s n := by
  have hh : 1 < Cold.scratch r n := by unfold Cold.scratch Cold.right Cold.left; omega
  unfold Header
  rw [H.frame _ (by rw [word_exact (by omega)]; omega)]
  simp only [Contract.initial,State.start,word_exact (by omega : 1 < 2^b),(Cold.header e a).2]
  rfl

omit [Field F] in
theorem prepare_exec (side : Bool) (g : ℕ) (hr : 0 < r)
    (H : Boot.Raw s e a d) (hf : limit r n < 2^b) :
    ∃ t, Exec (prepare side g) s (setupCost n g) t ∧ t.mem = s.mem ∧
      Start.Args t (src side r n) (raw g n) r (cols r n) (logUnit n) := by
  let v := execute start s
  let w := execute (choose side) v
  let z := execute (AspectGate.power g) w
  have hv := openCursor H hr hf
  have hn := (space hr hf).2.2.2
  have hx : n+2 < 2^b := by unfold Cold.scratch Cold.right Cold.left at hn; omega
  have hb : 1 < b := by
    by_contra! hh
    have h := Nat.pow_le_pow_right (n:=2) (by decide) hh
    norm_num at h
    omega
  have hx' : w.reg 203 = word b (n+2) := by
    change Bin.eval .add (word b 2) (s.mem (word b 1)) = _
    rw [show s.mem (word b 1) = _ from header H hn,wAdd,Nat.add_comm]
  have hpow : z.reg 185 = word b (ptr g n) := AspectGate.power_exact _ hx'
  have hscan : Counter.Scanning z (n+2) 1 := by
    refine ⟨AspectGate.power_frame _ (by decide : (190:Reg) ≠ 185),
      AspectGate.power_frame _ (by decide : (201:Reg) ≠ 185),?_⟩
    unfold z
    rw [AspectGate.power_frame _ (by decide : (188:Reg) ≠ 185)]
    change Bin.eval .shr (w.reg 203) (word b 1) = _
    rw [hx',Bin.eval,word_exact (by omega : 1 < 2^b),ite_eq_left hb,
      word_exact hx,Nat.shiftRight_eq_div_pow,Nat.pow_one]
  obtain ⟨t,he,ht,hm⟩ := Counter.scan hscan hb hx
  have hx₀ : w.reg 11 = word b (src side r n) := by
    change v.reg (if side then 96 else 95) = _
    cases side
    · change (execute start s).reg 95 = word b (first r n)
      simpa only [loc,Nat.zero_mul,Nat.add_zero] using hv.lhs
    · change (execute start s).reg 96 = word b (second r n)
      simpa only [loc,Nat.zero_mul,Nat.add_zero] using hv.rhs
  have h₀ : Exec (prepare side g) s (24+(6+((g+1)+(4*(n+2).log2+1+3))))
      (execute post t) := by
    rw [← AspectGate.power_length g]
    exact .seq (block_exec _ _) (.seq (block_exec _ _) (.seq (block_exec _ _) (.seq he (block_exec _ _))))
  refine ⟨execute post t,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (show 24+(6+((g+1)+(4*(n+2).log2+1+3))) = setupCost n g by
      unfold setupCost; omega) ▸ h₀
  · exact hm.trans (AspectGate.power_mem g (s:=w))
  · change t.reg 11 = _
    rw [Rows.saved he _ rfl]
    exact (AspectGate.power_frame _ (by decide : (11:Reg) ≠ 185)).trans hx₀
  · change Bin.eval .add (t.reg 185) (word b 13) = _
    rw [Rows.saved he _ rfl,hpow,wAdd];rfl
  · change t.reg 13 = _
    rw [Rows.saved he _ rfl]
    exact (AspectGate.power_frame _ (by decide : (13:Reg) ≠ 185)).trans hv.width
  · change t.reg 15 = _
    rw [Rows.saved he _ rfl]
    exact (AspectGate.power_frame _ (by decide : (15:Reg) ≠ 185)).trans hv.rows
  · change t.reg 190 = _
    rw [ht,Nat.add_comm];rfl

theorem cols_le (hr : 0 < r) (hn : r ≤ n) (hg : 8 ≤ g) : cols r n ≤ ptr g n := by
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < n+2) (show 2 ≤ g by omega))
  unfold cols
  nlinarith

theorem below (hr : 0 < r) (hn : r ≤ n) (hg : 8 ≤ g) : limit r n ≤ ptr g n := by
  have hx : Cold.scratch r n ≤ (n+2)^6 := by
    have h : 2 ≤ (n+2)^4 := (by decide : 2 ≤ 3^4).trans (Nat.pow_le_pow_left (by omega) _)
    have aux := Nat.mul_le_mul_right ((n+2)^2) h
    rw [← Nat.pow_add] at aux
    apply le_trans _ aux
    unfold Cold.scratch Cold.right Cold.left
    nlinarith [Nat.mul_le_mul_right n hn]
  have ht := limit_le hr hn 0
  have hu : 2 ≤ (n+2)^2 := (by decide : 2 ≤ 3^2).trans (Nat.pow_le_pow_left (by omega) _)
  have hv := Nat.mul_le_mul_right ((n+2)^6) hu
  rw [← Nat.pow_add] at hv
  have hw := hv.trans (Nat.pow_le_pow_right (by omega) hg)
  unfold ptr
  norm_num at ht hv hw
  omega

theorem arena (hn : 0 < n) (g : ℕ) : raw g n ≤ (n+2)^(g+3) := by
  have hx : 1 ≤ (n+2)^g := Nat.pow_pos (by omega)
  have hy : 14 ≤ (n+2)^3 := (by decide : 14 ≤ 3^3).trans (Nat.pow_le_pow_left (by omega) _)
  rw [Nat.pow_add]
  exact le_trans (show (n+2)^g + 13 ≤ (n+2)^g * 14 by omega) (Nat.mul_le_mul_left _ hy)

theorem top_le (q : ℕ) (hr : 0 < r) (hn : r ≤ n) (hg : 8 ≤ g) :
    top (raw g n) q r (cols r n) (logUnit n) ≤ (n+2)^Mirror.degree q (g+3) :=
  Mirror.extent (by unfold cols;omega) (cols_le hr hn (show 8 ≤ g+3 by omega))
    (arena (hr.trans_le hn) g) (Nat.succ_pos _)

theorem Pair_frame {z : State b} (P : Pair e ha z s (r*cols r n))
    (hm : ∀ a : Word b, a.val < limit r n → t.mem a = s.mem a)
    (hf : limit r n < 2^b) :
    Boot.Raw t e a d ∧ ∀ side (i : Fin r) (j : Fin (cols r n)),
      t.mem (word b (src side r n + i.val*cols r n + j.val)) =
        Word.enc e b ((Seed.initial ha side).base i j) := by
  refine ⟨Search.SeedRAM.ColdStart.retain P.valid (Seed.space ha.1 hf).1
    (fun a hz => hm a (by unfold limit second first;omega)),?_⟩
  intro side i j
  have hp := Nat.mul_le_mul_right (cols r n) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at hp
  have h₀ : src side r n ≤ second r n := by unfold src second;split <;> omega
  have h₁ : src side r n+i.val*cols r n+j.val < limit r n := by unfold limit;omega
  rw [hm _ (by rw [word_exact (h₁.trans hf)]; exact h₁)]
  exact P.complete side i j

def materialize (e : F ≃ Fin q) (side : Bool) (g : ℕ) :=
  Cmd.seq (prepare side g) (.seq (Mirror.boot e) (block (save g)))

def bill (q g : ℕ) := 83+2*g+3*(72+20*q+4*FieldInit.span q)

def cost (q r n g : ℕ) := setupCost n g + (Mirror.ticks q r (cols r n) (logUnit n)+(g+32))

theorem cost_le (q g : ℕ) (hr : 0 < r) (hn : r ≤ n) : cost q r n g ≤ bill q g*(r*n) := by
  have hl := Nat.log2_le_self (n+2)
  have hp := hr.trans_le hn
  have hh : n ≤ r*n := by simpa using Nat.mul_le_mul_right n hr
  have h₀ : r*cols r n ≤ 3*(r*n) := by
    rw [show 3*(r*n) = r*(3*n) by ring]
    exact Nat.mul_le_mul_left _ (by unfold cols;omega)
  have h₁ := (Nat.le_succ _).trans (Mirror.charge (lanes:=logUnit n) q hr
      (by unfold cols;omega : 0 < cols r n) (Nat.succ_pos _ : 0 < logUnit n))
  have h₂ := h₁.trans (Nat.mul_le_mul_left _ h₀)
  have h₃ := Nat.mul_le_mul_left (79+2*g) (Nat.mul_pos hr hp)
  rw [Nat.mul_one] at h₃
  rw [bill,show 83+2*g+3*(72+20*q+4*FieldInit.span q) =
    (79+2*g)+4+(72+20*q+4*FieldInit.span q)*3 by ring,
    Nat.add_mul,Nat.add_mul (79+2*g), Nat.mul_assoc (72+20*q+4*FieldInit.span q)]
  unfold cost setupCost
  omega

def Prepared (e : F ≃ Fin q) (g cw : ℕ) : Prop :=
  ∀ {r n d b : ℕ} {a : Problem F r n} (ha : a.admissible d)
    (side : Bool) (s : State b) (hb : logUnit n ≤ b),
    wordBits cw n ≤ b → limit r n < 2^b → Boot.Raw s e a d →
    (∀ i j, s.mem (word b (src side r n + i.val*cols r n + j.val)) =
      Word.enc e b ((Seed.initial ha side).base i j)) →
    ∃ t, Exec (materialize e side g) s (cost q r n g) t ∧
      (∀ x : Word b, x.val < ptr g n ∨ top (raw g n) q r (cols r n) (logUnit n) ≤ x.val →
        t.mem x = s.mem x) ∧
      Suspended e (Seed.initial ha side) t (Nat.succ_pos _ : 0 < logUnit n) hb g n

theorem prepared (enc : F ≃ Fin q) (hg : 8 ≤ g) : ∃ cw, Prepared enc g cw := by
  obtain ⟨cw,_,hb⟩ := Mirror.compiled enc (g+3)
  refine ⟨cw,?_⟩
  intro r n d b a ha side s hL hw hf H M
  have hr := ha.1
  have hn := ha.2.1
  have hsep : src side r n+r*cols r n ≤ raw g n := by
    apply le_trans _ ((below hr hn hg).trans (Nat.le_add_right _ 13))
    unfold src limit second;split <;> omega
  obtain ⟨v,hv,hm,A⟩ := prepare_exec side g hr H hf
  obtain ⟨_,_,run⟩ := hb n b r (cols r n) (logUnit n) (src side r n) (raw g n)
    (Seed.initial ha side) hw hr (by unfold cols;omega)
    (cols_le hr hn (show 8 ≤ g+3 by omega)) (arena (hr.trans_le hn) g)
    hsep rfl (Nat.succ_pos _) hL
  obtain ⟨w,he,_,_,fr,R,hcol,hl⟩ := run v A (by rw [hm];exact M)
  have hd := header H (Seed.space hr hf).2.2.2
  have hlo : ptr g n ≤ Start.address (Mirror.head (raw g n) r) q r (cols r n) := by
    unfold Start.address Start.right Mirror.head raw;omega
  have hhi := Mirror.table_end (raw g n) q r (cols r n) (logUnit n)
  have hptr : 1 < ptr g n := by
    have h := below hr hn hg
    unfold limit second first at h
    omega
  have hw' : Header w n := by
    unfold Header
    rw [fr _ (Or.inl (by rw [word_exact (by unfold limit second first at hf;omega)]
                         exact hptr.trans_le hlo)),hm]
    exact hd
  obtain ⟨t,ht,hs,U⟩ := suspend (g:=g) (N:=n)
    (show Live enc (Seed.initial ha side) w _ _ _ from
      ⟨R,show 0 ≤ r+1 by omega,hcol,hl⟩) hw'
  refine ⟨t,.seq hv (.seq he ht),?_,U⟩
  intro x hx
  have hl' := raw_le (raw g n) q r (cols r n) (logUnit n)
  have hr' : raw g n = ptr g n+13 := rfl
  rw [hs _ (by omega),fr _ (by unfold top at hx; omega),hm]

end WMI.PivotCache.Bank
