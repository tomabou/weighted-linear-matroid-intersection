import WMI.CostWideFull

/-!
# Native scalar instructions for one stable radix pass

The input records are only indices; canonical unsigned keys are retained
in a separate read-only array. The two index tapes can be swapped on the
next pass without moving the keys. Both signs and the direction of sorting
are handled by the key encoder, not by the counting pass.
-/
namespace WMI.Cost.Radix
open WMI.RAM WMI.Contract

variable {b n B : ℕ} {s t : State b}

structure Layout where
  src : ℕ
  dst : ℕ
  count : ℕ
  keys : ℕ

structure Room (P : Layout) (b n B : ℕ) : Prop where
  distinct : P.src+n ≤ P.dst ∨ P.dst+n ≤ P.src
  src : P.src+n ≤ P.count
  dst : P.dst+n ≤ P.count
  count : P.count+B ≤ P.keys
  keys : P.keys+n < 2^b
  radix : 0 < B
  one : 1 < 2^b

variable {P : Layout}

def boot : List Op := [.lit 138 1,.lit 139 0]
def indexCount : List Op := [.mov 140 134,.mov 141 130]
def indexSrc : List Op := [.mov 140 132,.mov 141 131]
def tick : List Op := [.alu .add 140 140 138,.alu .sub 141 141 138]
def zero : List Op := [.store 140 139] ++ tick
def readDigit : List Op :=
  [.load 142 140,.alu .add 143 135 142,.load 143 143,
   .alu .shr 143 143 136,.alu .band 143 143 137,.alu .add 144 134 143,.load 145 144]
def bump : List Op := [.alu .add 145 145 138,.store 144 145]
def count : List Op := readDigit ++ bump ++ tick
def prefixOps : List Op :=
  [.load 145 140,.store 140 146,.alu .add 146 146 145] ++ tick
def scatter : List Op :=
  readDigit ++ [.alu .add 147 133 145,.store 147 142] ++ bump ++ tick

def zeroCmd := Cmd.seq (block indexCount) (.loop 141 (block zero))
def countCmd := Cmd.seq (block indexSrc) (.loop 141 (block count))
def prefixCmd := Cmd.seq (block (indexCount ++ [.lit 146 0])) (.loop 141 (block prefixOps))
def scatterCmd := Cmd.seq (block indexSrc) (.loop 141 (block scatter))
def code := Cmd.seq (block boot) (.seq zeroCmd (.seq countCmd (.seq prefixCmd scatterCmd)))
def clocks (n B : ℕ) := 15+12*B+28*n

structure ABI (s : State b) (P : Layout) (n B off mask : ℕ) : Prop where
  radix : s.reg 130 = word b B
  rows : s.reg 131 = word b n
  src : s.reg 132 = word b P.src
  dst : s.reg 133 = word b P.dst
  count : s.reg 134 = word b P.count
  keys : s.reg 135 = word b P.keys
  shift : s.reg 136 = word b off
  mask : s.reg 137 = word b mask
  one : s.reg 138 = word b 1
  zero : s.reg 139 = word b 0

structure Cursor (s : State b) (start width j : ℕ) : Prop where
  ptr : s.reg 140 = word b (start+j)
  rem : s.reg 141 = word b (width-j)

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,←Nat.add_mod]

private theorem nz {x : ℕ} (h : x < 2^b) (hp : 0 < x) : word b x ≠ word b 0 := by
  intro he
  have hv := congrArg Fin.val he
  rw [word_exact h,word_val,Nat.zero_mod] at hv
  omega

theorem Cursor.advance {start width j : ℕ} (h : Cursor s start width j)
    (h₁ : s.reg 138 = word b 1) (hw : width < 2^b) (hj : j<width) :
    Cursor (execute tick s) start width (j+1) := by
  refine ⟨?_,?_⟩
  · change Bin.eval .add (s.reg 140) (s.reg 138) = _
    rw [h.ptr,h₁,add,Nat.add_assoc]
  · change Bin.eval .sub (s.reg 141) (s.reg 138) = _
    rw [h₁]
    have hx : (s.reg 141).val = width-j-1+1 := by rw [h.rem,word_exact (by omega)];omega
    apply Fin.ext
    rw [WMI.Cost.Digit.dec hx,word_exact (by omega)]
    omega

theorem Cursor.nonzero {start width j : ℕ} (h : Cursor s start width j)
    (hw : width < 2^b) (hj : j<width) : s.reg 141 ≠ word b 0 := by
  rw [h.rem]
  exact nz (by omega) (by omega)

theorem Cursor.stop {start width : ℕ} (h : Cursor s start width width) : s.reg 141 = word b 0 := by
  rw [h.rem,Nat.sub_self]

def Interval (s t : State b) (p q : ℕ) : Prop :=
  ∀ a : Word b, a.val < p ∨ q ≤ a.val → t.mem a = s.mem a

theorem frame_same {p q z : ℕ} (h : Interval s t p q) (hf : z < 2^b)
    (hz : z<p ∨ q≤z) : t.mem (word b z) = s.mem (word b z) :=
  h _ (by rw [word_exact hf]; exact hz)

/-- What the keys and input indices mean at the boundary of a pass.
Each digit is a real machine operation at supplied offset and mask. -/
def dig (off mask : ℕ) (w : Word b) : ℕ :=
  (Bin.eval .band (Bin.eval .shr w (word b off)) (word b mask)).val

structure Input (s : State b) (P : Layout) (off mask : ℕ) (xs : Fin n → Fin n)
    (key : Fin n → Word b) (B : ℕ) : Prop where
  index : ∀ j, s.mem (word b (P.src+j.val)) = word b (xs j).val
  keys : ∀ j, s.mem (word b (P.keys+j.val)) = key j
  fits : ∀ j, dig off mask (key j) < B

theorem Input.frame {off mask : ℕ} {xs : Fin n → Fin n} {key : Fin n → Word b}
    (h : Input s P off mask xs key B) (room : Room P b n B)
    (f : Interval s t P.count (P.count+B)) : Input t P off mask xs key B := by
  have hs := room.src
  have hk := room.keys
  have hc := room.count
  refine ⟨?_,?_,h.fits⟩
  · intro j
    rw [frame_same f (by omega) (.inl (by omega)),h.index]
  · intro j
    rw [frame_same f (by omega) (.inr (by omega)),h.keys]

theorem digit_exact {off mask i : ℕ} {xs : Fin n → Fin n} {key : Fin n → Word b}
    (h : ABI s P n B off mask) (_room : Room P b n B)
    (g : Input s P off mask xs key B) (p : Cursor s P.src n i) (hi : i<n) :
    let j : Fin n := ⟨i,hi⟩
    let z := dig off mask (key (xs j))
    let t := execute readDigit s
    t.reg 142 = word b (xs j).val ∧
    t.reg 144 = word b (P.count+z) ∧
    t.reg 145 = s.mem (word b (P.count+z)) ∧ t.mem = s.mem := by
  intro j z t
  have hl : t.reg 142 = word b (xs j).val := by
    change s.mem (s.reg 140) = _
    rw [p.ptr]
    exact g.index j
  have ha : Bin.eval .add (s.reg 135) (t.reg 142) = word b (P.keys+(xs j).val) := by
    rw [h.keys,hl,add]
  have hz : t.reg 143 = word b z := by
    change Bin.eval .band (Bin.eval .shr (s.mem (Bin.eval .add (s.reg 135) (t.reg 142)))
      (s.reg 136)) (s.reg 137) = _
    rw [ha,g.keys,h.shift,h.mask]
    exact (word_round _).symm
  have hc : t.reg 144 = word b (P.count+z) := by
    change Bin.eval .add (s.reg 134) (t.reg 143) = _
    rw [h.count,hz,add]
  exact ⟨hl,hc,(congrArg s.mem hc),rfl⟩

theorem scan {j k w tcost start : ℕ} {body : Cmd} {Inv : State b → ℕ → Prop}
    (p : Inv s j) (h : j+k=w) (hw : w < 2^b)
    (cursor : ∀ u m, Inv u m → Cursor u start w m)
    (next : ∀ u m, Inv u m → m<w → ∃ v, Exec body u tcost v ∧ Inv v (m+1)) :
    ∃ v, Exec (.loop 141 body) s ((tcost+2)*k+1) v ∧ Inv v w := by
  induction k generalizing s j with
  | zero =>
    have he : j=w := by omega
    subst j
    exact ⟨s,Exec.stop (cursor _ _ p).stop,p⟩
  | succ k ih =>
    obtain ⟨u,hu,hq⟩ := next _ _ p (by omega)
    obtain ⟨v,hv,hr⟩ := ih hq (by omega)
    rw [show (tcost+2)*(k+1)+1 = 1+tcost+1+((tcost+2)*k+1) by rw [Nat.mul_add];omega]
    exact ⟨v,Exec.more ((cursor _ _ p).nonzero hw (by omega)) hu hv,hr⟩

/-- Clearing is itself charged, with no assumption that recycled counts
are already zero at entry. -/
theorem clear {off mask : ℕ} (h : ABI s P n B off mask) (room : Room P b n B) :
    ∃ t, Exec zeroCmd s (5*B+3) t ∧ ABI t P n B off mask ∧
      (∀ j<B, t.mem (word b (P.count+j)) = word b 0) ∧ Interval s t P.count (P.count+B) := by
  let I (u : State b) (j : ℕ) :=
    ABI u P n B off mask ∧ Cursor u P.count B j ∧
      (∀ k<j, u.mem (word b (P.count+k)) = word b 0) ∧ Interval s u P.count (P.count+B)
  have pre : I (execute indexCount s) 0 := by
    refine ⟨⟨h.radix,h.rows,h.src,h.dst,h.count,h.keys,h.shift,h.mask,h.one,h.zero⟩,
      ⟨h.count,h.radix⟩,fun k hk => False.elim (by omega),fun _ _ => rfl⟩
  have hs := room.keys
  have hc := room.count
  have hb : B < 2^b := by omega
  have next (u : State b) (j : ℕ) (p : I u j) (hj : j<B) :
      ∃ v, Exec (block zero) u 3 v ∧ I v (j+1) := by
    obtain ⟨g,a,hz,hf⟩ := p
    let v := execute zero u
    have ha : Cursor (u.write (u.reg 140) (u.reg 139)) P.count B j := ⟨a.ptr,a.rem⟩
    have ht : Cursor v P.count B (j+1) := ha.advance g.one hb hj
    refine ⟨v,block_exec zero _,⟨g.radix,g.rows,g.src,g.dst,g.count,g.keys,g.shift,g.mask,g.one,g.zero⟩,
      ht,?_,?_⟩
    · intro i hi
      change (u.write (u.reg 140) (u.reg 139)).mem (word b (P.count+i)) = _
      rw [a.ptr,g.zero]
      by_cases he : i=j
      · subst i;exact State.write_eq _ _ _
      · have hn : word b (P.count+i) ≠ word b (P.count+j) := by
          intro qe
          have hv := congrArg Fin.val qe
          rw [word_exact (by omega),word_exact (by omega)] at hv
          omega
        rw [State.write_ne _ _ hn]
        exact hz i (by omega)
    · intro z hz
      change (u.write (u.reg 140) (u.reg 139)).mem z = _
      rw [a.ptr,State.write_ne _ _ (by intro he;rw [he,word_exact (by omega)] at hz;omega)]
      exact hf z hz
  obtain ⟨u,hu,hg,_,hz,hf⟩ := scan pre (Nat.zero_add B) hb (fun _ _ p => p.2.1) next
  rw [show 5*B+3=2+(5*B+1) by omega]
  exact ⟨u,Exec.seq (block_exec indexCount _) hu,hg,hz,hf⟩

end WMI.Cost.Radix

