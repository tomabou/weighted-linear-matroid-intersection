import WMI.GXAtlasLoop

/-!
# Register setup and one whole coordinate segment

The only persistent inputs are the two slot arrays, a destination base,
the four packet arrays, their widths and the two dimensions. The same
block is specialized to the four fixed roles, independently of size.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Atlas
open WMI.RAM Rank

variable {b f m w i n p j r : ℕ} {s t : State b} {a : Bank} {ys : List ℕ}

def fwd (side : Bool) : Reg := if side then 47 else 46
def address : Bank → Reg
  | (false,false) => 48
  | (false,true) => 49
  | (true,false) => 50
  | (true,true) => 51

def forward (f : Bool → ℕ) (r : ℕ) (a : Bank) :=
  f a.1 + if a.2 then r else 0

def setup (a : Bank) : List Op :=
  [.lit 13 1,.lit 14 0,.alu .add 30 (fwd a.1) (if a.2 then 52 else 14),
   .mov 31 (if a.2 then 40 else 52),.lit 33 8,.lit 35 (4*a.1.toNat),
   .alu .add 35 35 45,.mov 36 (address a),.lit 37 0,.lit 41 (!a.2).toNat]
def segment (a : Bank) := Cmd.seq (block (setup a)) (.loop 31 (update a.1))
def fee (n : ℕ) := 24*n+11

variable {F : Bool → ℕ} {M : Bank → ℕ}

structure Args (s : State b) (p n r w : ℕ) (F : Bool → ℕ) (M : Bank → ℕ) : Prop where
  lanes : s.reg 38 = word b b
  width : s.reg 39 = word b w
  ncols : s.reg 40 = word b n
  dest : s.reg 45 = word b p
  src : ∀ x, s.reg (fwd x) = word b (F x)
  rows : ∀ a, s.reg (address a) = word b (M a)
  rank : s.reg 52 = word b r

theorem Args.opened (h : Args s p n r w F M) (a : Bank) :
    let u := execute (setup a) s
    Head u p n a ∧ Cursor u (forward F r a) (extent n r a) (M a) w 0 ∧ u.mem = s.mem := by
  intro u
  refine ⟨⟨rfl,?_,h.ncols,rfl⟩,⟨rfl,rfl,?_,?_,?_,by rw [Nat.zero_mod];rfl,h.lanes,h.width⟩,rfl⟩
  · change Bin.eval .add (word b (4*a.1.toNat)) (s.reg 45) = _
    rw [h.dest,addWord,Nat.add_comm]
  · rcases a with ⟨x,y⟩
    cases y
    · cases x <;> first
      | exact (show Bin.eval .add (s.reg (fwd false)) (word b 0) = word b (F false+0) by rw [h.src,addWord])
      | exact (show Bin.eval .add (s.reg (fwd true)) (word b 0) = word b (F true+0) by rw [h.src,addWord])
    · have H : Bin.eval .add (s.reg (fwd x)) (s.reg 52) = word b (F x+r) := by rw [h.src,h.rank,addWord]
      cases x <;> exact H
  · rcases a with ⟨x,y⟩
    cases y
    · exact h.rank
    · exact h.ncols
  · rw [loc,Nat.zero_div,Nat.zero_mul,Nat.add_zero]
    rcases a with ⟨x,y⟩
    cases x <;> cases y <;> exact h.rows _

def edits (j : Reg) := decide (j.val=13 ∨ j.val=14 ∨ j.val=30 ∨ j.val=31 ∨
  33 ≤ j.val ∧ j.val ≤ 37 ∨ 41 ≤ j.val ∧ j.val ≤ 44)

theorem edits_ok (a : Bank) : check edits (segment a) = true := by
  rcases a with ⟨x,y⟩
  cases x <;> cases y <;> decide

theorem Args.next (h : Args s p n r w F M) (k : ℕ) (e : Exec (segment a) s k t) :
    Args t p n r w F M := by
  have fr := frame e (edits_ok a)
  refine ⟨(fr 38 (by decide)).trans h.lanes,(fr 39 (by decide)).trans h.width,
    (fr 40 (by decide)).trans h.ncols,(fr 45 (by decide)).trans h.dest,
    fun x => (fr _ ?_).trans (h.src x),fun j => (fr _ ?_).trans (h.rows j),
    (fr 52 (by decide)).trans h.rank⟩
  · cases x <;> decide
  · rcases j with ⟨x,y⟩;cases x <;> cases y <;> decide

theorem enough (a : Bank) (p j n : ℕ) (hj : j < n) :
    cell p a.1 j+4 ≤ p+8*n := by
  have : a.1.toNat ≤ 1 := by cases a.1 <;> decide
  unfold cell;omega

theorem sweep (h : Args s p n r w F M)
    (labels : Words s (forward F r a) ys) (nd : ys.Nodup)
    (len : ys.length = extent n r a) (bound : ∀ j ∈ ys, j < n+r)
    (endPtr : forward F r a + ys.length ≤ p) (fit : p+8*(n+r) < 2^b) :
    ∃ t k, Exec (segment a) s k t ∧ k ≤ fee (extent n r a) ∧ Args t p n r w F M ∧
      Painted t p n (M a) w a 0 ys ∧ Except s t p a.1 ys ∧ Frame s t p (8*(n+r)) := by
  obtain ⟨hd,cur,mem⟩ := h.opened a
  rw [←len] at cur
  have ws : Words (execute (setup a) s) (forward F r a) ys := by unfold Words;rw [mem];exact labels
  obtain ⟨u,k,e,hk,pt,fr⟩ := walk hd cur ws nd
    (fun j hj => (enough a p j _ (bound _ hj)).trans_lt fit) endPtr (by omega) (by omega)
  have run : Exec (segment a) s (10+k) u := .seq (block_exec _ _) e
  have fr' : Except s u p a.1 ys := fun x hx => (fr x hx).trans (congrFun mem x)
  exact ⟨_,_,run,by unfold fee;omega,h.next _ run,pt,fr',fr'.frame bound⟩

end WMI.GX.Net.Physical.Book.Link.Build.Atlas
