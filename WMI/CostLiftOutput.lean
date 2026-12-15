import WMI.CostGather

/-!
# Physical lift of the reduced terminal basis

The left basis array at r193 uses labels 0…k−1 for retained columns and
k…k+r−1 for permanent dummies. Each retained label is mapped through
the original profile tape at r191. Dummy labels reset the final tag
to zero; their payloads are ignored. This remains defined for k=0.
-/
namespace WMI.Cost.LiftOutput
open WMI.RAM WMI.Contract WMI.Cold

variable {b r n k P S i m : ℕ} {s t : State b}
variable {label : Fin k → Fin n} {p : Fin r → Fin k ⊕ Fin r}

def setup : List Op :=
  [.lit 120 0,.lit 121 1,.load 122 120,.load 123 191,.alu .add 124 191 121,
   .mov 125 193,.mov 126 121,.mov 127 121]
def body : List Op :=
  [.load 128 125,.alu .lt 129 128 123,.alu .mul 127 127 129,
   .alu .mul 128 128 129,.alu .add 128 124 128,.load 128 128,
   .store 126 128,.alu .add 125 125 121,.alu .add 126 126 121,.alu .sub 122 122 121]
def commit : Op := .store 120 127
def code := Cmd.seq (block setup) (.seq (.loop 122 (block body)) (.op commit))
def clocks (r : ℕ) := 12*r+11

structure Room (b r k P S : ℕ) : Prop where
  prof : r < P
  basis : P+1+k ≤ S
  fit : S+r < 2^b

structure Input (s : State b) (P S : ℕ) (label : Fin k → Fin n) (p : Fin r → Fin k ⊕ Fin r) : Prop where
  loadP : s.reg 191 = word b P
  loadS : s.reg 193 = word b S
  count : s.mem (word b 0) = word b r
  size : s.mem (word b P) = word b k
  profile : ∀ j, s.mem (word b (Gather.selected P j.val)) = word b (label j).val
  basis : ∀ j, s.mem (word b (S+j.val)) = word b (Prepare.idx (p j))

structure Prefix (s : State b) (P S : ℕ) (label : Fin k → Fin n) (p : Fin r → Fin k ⊕ Fin r) (i : ℕ) : Prop where
  zero : s.reg 120 = word b 0
  one : s.reg 121 = word b 1
  rem : s.reg 122 = word b (r-i)
  size : s.reg 123 = word b k
  prof : s.reg 124 = word b (P+1)
  src : s.reg 125 = word b (S+i)
  dst : s.reg 126 = word b (i+1)
  tag : s.reg 127 = word b (Decode.flag p i)
  profile : ∀ j, s.mem (word b (Gather.selected P j.val)) = word b (label j).val
  basis : ∀ j, s.mem (word b (S+j.val)) = word b (Prepare.idx (p j))
  output : ∀ (j : Fin r) (l : Fin k), j.val < i → p j = .inl l →
    s.mem (word b (j.val+1)) = word b (label l).val

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem mul (x y : ℕ) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.mul_mod]

theorem begin_pass (h : Input s P S label p) : Prefix (execute setup s) P S label p 0 := by
  refine ⟨rfl,rfl,h.count,?_,?_,h.loadS,rfl,?_,h.profile,h.basis,?_⟩
  · change s.mem (s.reg 191) = _
    rw [h.loadP,h.size]
  · change Bin.eval .add (s.reg 191) (word b 1) = _
    rw [h.loadP,add]
  · rw [Decode.flag_zero]; rfl
  · intro _ _ h _
    omega

theorem selected (h : Prefix s P S label p i) (hi : i<r) :
    s.mem (s.reg 125) = word b (Prepare.idx (p ⟨i,hi⟩)) := by
  rw [h.src]
  exact h.basis ⟨i,hi⟩

private theorem index {j : Fin k ⊕ Fin r} : Prepare.idx j < k+r := Link.label_lt j

theorem test (h : Prefix s P S label p i) (hi : i<r) (room : Room b r k P S) :
    Bin.eval .lt (s.mem (s.reg 125)) (s.reg 123) = word b (if Prepare.idx (p ⟨i,hi⟩) < k then 1 else 0) := by
  have ht := index (j := p ⟨i,hi⟩)
  obtain ⟨_,_,_⟩ := room
  rw [selected h hi,h.size,Bin.eval,word_exact (by omega),word_exact (by omega)]

def data (s : State b) : Word b :=
  s.mem (Bin.eval .add (s.reg 124)
    (Bin.eval .mul (s.mem (s.reg 125)) (Bin.eval .lt (s.mem (s.reg 125)) (s.reg 123))))

theorem write (h : Prefix s P S label p i) (hi : i<r) (room : Room b r k P S)
    (a : Word b) :
    (execute body s).mem a = if a.val = i+1 then data s else s.mem a := by
  obtain ⟨_,_,_⟩ := room
  change (if a = s.reg 126 then data s else s.mem a) = _
  rw [h.dst]
  have he : a = word b (i+1) ↔ a.val=i+1 := by rw [Fin.ext_iff,word_exact (by omega)]
  simp only [he]

theorem retained (h : Prefix s P S label p i) (hi : i<r) (room : Room b r k P S)
    (j : Fin k) (hj : p ⟨i,hi⟩ = .inl j) : data s = word b (label j).val := by
  unfold data
  rw [test h hi room,selected h hi,h.prof,hj,Prepare.idx,ite_eq_left j.isLt,mul,Nat.mul_one,add]
  exact h.profile j

theorem update (h : Prefix s P S label p i) (hi : i<r) (room : Room b r k P S) :
    Prefix (execute body s) P S label p (i+1) := by
  have ha := room.prof
  have hg := room.basis
  have hf := room.fit
  have keep (a : ℕ) (h₁ : a < 2^b) (h₂ : a ≠ i+1) :
      (execute body s).mem (word b a) = s.mem (word b a) := by
    rw [write h hi room,word_exact h₁,ite_eq_right h₂]
  refine ⟨h.zero,h.one,?_,h.size,h.prof,?_,?_,?_,?_,?_,?_⟩
  · change Bin.eval .sub (s.reg 122) (s.reg 121) = _
    rw [h.one]
    have hm : (s.reg 122).val = r-i-1+1 := by rw [h.rem,word_exact (by omega)];omega
    apply Fin.ext
    rw [Digit.dec hm,word_exact (by omega)]
    omega
  · change Bin.eval .add (s.reg 125) (s.reg 121) = _
    rw [h.src,h.one,add,Nat.add_assoc]
  · change Bin.eval .add (s.reg 126) (s.reg 121) = _
    rw [h.dst,h.one,add]
  · change Bin.eval .mul (s.reg 127) (Bin.eval .lt (s.mem (s.reg 125)) (s.reg 123)) = _
    rw [h.tag,test h hi room,mul,Decode.flag_step hi]
  · intro j
    rw [keep _ (by unfold Gather.selected;omega) (by unfold Gather.selected;omega)]
    exact h.profile j
  · intro j
    rw [keep _ (by omega) (by omega)]
    exact h.basis j
  · intro j l hj hl
    by_cases he : j.val=i
    · have hh : j=⟨i,hi⟩ := Fin.ext he
      subst j
      rw [write h hi room,word_exact (by omega),ite_eq_left rfl,retained h hi room l hl]
    · rw [keep _ (by omega) (by omega)]
      exact h.output j l (by omega) hl

theorem scan (h : Prefix s P S label p i) (room : Room b r k P S) (hm : i+m=r) :
    ∃ t, Exec (.loop 122 (block body)) s (12*m+1) t ∧ Prefix t P S label p r := by
  induction m generalizing i s with
  | zero =>
    have he : i=r := by omega
    subst i
    exact ⟨s,Exec.stop (by rw [h.rem,Nat.sub_self]),h⟩
  | succ m ih =>
    have hr := room.fit
    have hn : s.reg 122 ≠ word b 0 := by
      intro he
      have hv := congrArg Fin.val he
      rw [h.rem,word_exact (by omega),word_val,Nat.zero_mod] at hv
      omega
    obtain ⟨t,ht,w⟩ := ih (update h (by omega) room) (by omega)
    rw [show 12*(m+1)+1=1+10+1+(12*m+1) by omega]
    exact ⟨t,Exec.more hn (block_exec body s) ht,w⟩

theorem store (h : Prefix s P S label p r) (room : Room b r k P S) (hn : n < 2^b) :
    Contract.output b r n (commit.exec s) ((GX.decode p).map (label ∘ ·)) := by
  have ht : (commit.exec s).mem (word b 0) = word b (Decode.flag p r) := by
    change (s.write (s.reg 120) (s.reg 127)).mem _ = _
    rw [h.zero,h.tag,State.write_eq]
  have hspace := room.fit
  unfold GX.decode
  split
  next good =>
    have hg : Decode.Good p r := fun j _ => good j
    rw [Decode.flag,ite_eq_left hg] at ht
    refine ⟨ht,?_⟩
    intro j
    have he : word b (j.val+1) ≠ word b 0 := by
      intro he
      have hv := congrArg Fin.val he
      rw [word_exact (by omega),word_val,Nat.zero_mod] at hv
      omega
    change ((s.write (s.reg 120) (s.reg 127)).mem (word b (j.val+1))).val = _
    rw [h.zero,State.write_ne _ _ he,h.output _ _ j.isLt (Sum.inl_getLeft (p j) (good j)).symm,
      word_exact ((label _).isLt.trans hn)]
    rfl
  next bad =>
    have hg : ¬ Decode.Good p r := fun g => bad (fun i => g i i.isLt)
    rw [Decode.flag,ite_eq_right hg] at ht
    exact ht

theorem execution (h : Input s P S label p) (room : Room b r k P S) (hn : n < 2^b) :
    ∃ t, Exec code s (clocks r-1) t ∧
      Contract.output b r n t ((GX.decode p).map (label ∘ ·)) := by
  obtain ⟨t,ht,w⟩ := scan (begin_pass h) room (Nat.zero_add _)
  rw [show clocks r-1=8+((12*r+1)+1) by unfold clocks;omega]
  exact ⟨_,Exec.seq (block_exec setup s) (Exec.seq ht Exec.op),store w room hn⟩

end WMI.Cost.LiftOutput

