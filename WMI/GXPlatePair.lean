import WMI.GXPlateLoop

/-!
# Loading the opposite-side coordinate and both signed price cells

The mate branch is emitted whenever the current source tag is an
ordinary tag. The matching bit is fixed by that source's role. A
disabled singleton may fetch stale data, but only the zero active
flag matters and no field of the inactive record is dereferenced.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Plate.Pair
open WMI.RAM Rank
variable {b f p y z a t n j d N : ℕ} {s u : State b}
variable {side : Bool} {x₀ x₁ wt : ℤ} {lane : Fin b}

def layout : List Reg := [43,44,45,46,47,48,55,55,55,55]
def read : List Op := [
  .load 34 30,.alu .lt 43 34 40,.alu .mul 35 34 33,
  .alu .add 44 35 53,.alu .add 45 44 13,.load 44 44,.load 45 45,
  .alu .add 46 34 54,.load 46 46,
  .alu .add 47 35 32,.alu .add 48 47 39,.load 47 47,.load 48 48]
def program := loop (block read) layout

structure Args (s : State b) (a t y n : ℕ) (side : Bool) : Prop where
  key : s.reg 32 = word b a
  stride : s.reg 33 = word b 8
  half : s.reg 39 = word b 4
  ordinary : s.reg 40 = word b n
  slot : s.reg 53 = word b (t+4*(!side).toNat)
  weight : s.reg 54 = word b y
  mode : s.reg 55 = word b side.toNat

structure Cells (s : State b) (a t y j : ℕ) (side : Bool)
    (d : ℕ) (lane : Fin b) (x₀ x₁ wt : ℤ) : Prop where
  addr : (s.mem (word b (Atlas.cell t (!side) j))).val = d
  pos : (s.mem (word b (Atlas.cell t (!side) j+1))).val = lane.val
  weight : s.mem (word b (y+j)) = Signed.enc b wt
  first : s.mem (word b (a+8*j)) = Signed.enc b x₀
  second : s.mem (word b (a+8*j+4)) = Signed.enc b (-x₁)

structure Live (s : State b) (side : Bool) (d : ℕ) (lane : Fin b)
    (x₀ x₁ wt : ℤ) : Prop where
  addr : (s.reg 44).val = d
  pos : (s.reg 45).val = lane.val
  weight : s.reg 46 = Signed.enc b wt
  first : s.reg 47 = Signed.enc b x₀
  second : s.reg 48 = Signed.enc b (-x₁)
  mode : s.reg 55 = word b side.toNat

theorem Args.keep (h : Args s a t y n side) (pres : Preserves s u p N) :
    Args u a t y n side := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [pres.reg _ (by decide)]
  all_goals first | exact h.key | exact h.stride | exact h.half | exact h.ordinary | exact h.slot | exact h.weight | exact h.mode

theorem Cells.keep (h : Cells s a t y j side d lane x₀ x₁ wt)
    (pres : Preserves s u p N) (low : a+8*j+8 ≤ p) (sl : t+8*j+8 ≤ p)
    (obj : y+j < p) (cap : p < 2^b) :
    Cells u a t y j side d lane x₀ x₁ wt := by
  have : (!side).toNat ≤ 1 := by cases side <;> decide
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    rw [pres.mem _ (.inl (by
      try unfold Atlas.cell
      rw [word_exact (by omega)]
      omega))]
  all_goals first | exact h.addr | exact h.pos | exact h.weight | exact h.first | exact h.second

theorem flag (h : Args s a t y n side) (ptr : s.reg 30 = word b f)
    (lab : s.mem (word b f) = word b j) (hn : n < 2^b) (hj : j < 2^b) :
    (execute read s).reg 43 = word b (decide (j<n)).toNat := by
  change Bin.eval .lt (s.mem (s.reg 30)) (s.reg 40) = _
  rw [ptr,lab,h.ordinary,Bin.eval,word_exact hj,word_exact hn]
  by_cases hit : j<n <;> simp [hit]

theorem access (h : Args s a t y n side) (one : s.reg 13 = word b 1)
    (ptr : s.reg 30 = word b f) (lab : s.mem (word b f) = word b j)
    (raw : Cells s a t y j side d lane x₀ x₁ wt) :
    Live (execute read s) side d lane x₀ x₁ wt := by
  let tag := s.mem (s.reg 30)
  let index := Bin.eval .mul tag (s.reg 33)
  let cell := Bin.eval .add index (s.reg 53)
  let key := Bin.eval .add index (s.reg 32)
  have tagEq : tag = word b j := by unfold tag;rw [ptr,lab]
  have mul : index = word b (8*j) := by unfold index;rw [tagEq,h.stride,timesWord,Nat.mul_comm]
  have slot : cell = word b (Atlas.cell t (!side) j) := by
    unfold cell Atlas.cell
    rw [mul,h.slot,addWord,show 8*j+(t+4*(!side).toNat) = t+8*j+4*(!side).toNat by omega]
  have price : key = word b (a+8*j) := by unfold key;rw [mul,h.key,addWord,Nat.add_comm]
  refine ⟨?_,?_,?_,?_,?_,h.mode⟩
  · change (s.mem cell).val = _
    rw [slot,raw.addr]
  · change (s.mem (Bin.eval .add cell (s.reg 13))).val = _
    rw [slot,one,addWord,raw.pos]
  · change s.mem (Bin.eval .add tag (s.reg 54)) = _
    rw [tagEq,h.weight,addWord,Nat.add_comm,raw.weight]
  · change s.mem key = _
    rw [price,raw.first]
  · change s.mem (Bin.eval .add key (s.reg 39)) = _
    rw [price,h.half,addWord,raw.second]

theorem decode (h : Row layout s p (fun v => Live v side d lane x₀ x₁ wt)) :
    Desc.MateFields s p d lane x₀ x₁ wt side := by
  obtain ⟨v,live,words⟩ := h
  exact ⟨(congrArg Fin.val (words 1 44 rfl)).trans live.addr,
    (congrArg Fin.val (words 2 45 rfl)).trans live.pos,(words 3 46 rfl).trans live.weight,
    (words 4 47 rfl).trans live.first,(words 5 48 rfl).trans live.second,
    (words 6 55 rfl).trans live.mode⟩

end WMI.GX.Net.Physical.Book.Link.Build.Plate.Pair
