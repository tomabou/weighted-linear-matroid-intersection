import WMI.GXRankSort

/-!
# Fused tie scan and scatter into permanent GX keys

Walk the returned permutation in RAM. Each visit reads the raw key
from the dense radix workspace, compares to the previous key, and
scatters the first rank of this tied block to +1 of the actual record.
Neither the sorted stream nor an inverse permutation is an extra input.
-/
namespace WMI.GX.Net.Physical.Book.Link.Rank
open WMI.RAM WMI.Cost WMI.Cost.Radix

variable {b p a q n i m k x j : ℕ} {s t : State b} {es : List Adjust.Entry}

def beginScan : List Op := [.mov 63 242,.mov 64 241,.lit 65 0,.lit 66 0,.lit 67 0,.lit 68 1,.lit 69 4]
def readKey : List Op := [.load 70 63,.alu .add 71 135 70,.load 71 71,.alu .eq 72 71 66,
  .alu .mul 70 70 69,.alu .add 70 70 240,.alu .add 70 70 68]
def choose := Cmd.branch 72 .skip (.op (.mov 67 65))
def scatter : List Op := [.mov 66 71,.store 70 67,.alu .add 63 63 68,.alu .sub 64 64 68,
  .alu .add 65 65 68]
def visit := Cmd.seq (block readKey) (.seq choose (block scatter))
def scanCode := Cmd.seq (block beginScan) (.loop 64 visit)

structure Ready (s : State b) (p a q n i m k : ℕ) : Prop where
  src : s.reg 63 = word b p
  count : s.reg 64 = word b n
  index : s.reg 65 = word b i
  prev : s.reg 66 = word b m
  rank : s.reg 67 = word b k
  one : s.reg 68 = word b 1
  four : s.reg 69 = word b 4
  keys : s.reg 135 = word b q
  output : s.reg 240 = word b a

theorem Ready.step (h : Ready s p a q (n+1) i m k)
    (loc : s.mem (word b p) = word b j)
    (data : s.mem (word b (q+j)) = word b x)
    (hn : n+1 < 2^b) (hx : x < 2^b) (hm : m < 2^b) :
    let u := if x=m then k else i
    ∃ t, Exec visit s 14 t ∧ Ready t (p+1) a q n (i+1) x u ∧
      t.mem = (s.write (word b (a+4*j+1)) (word b u)).mem := by
  intro u
  let f := execute readKey s
  have fx : f.reg 71 = word b x := by
    change s.mem (Bin.eval .add (s.reg 135) (s.mem (s.reg 63))) = _
    rw [h.keys,h.src,loc,addWord,data]
  have fa : f.reg 70 = word b (a+4*j+1) := by
    change Bin.eval .add
      (Bin.eval .add (Bin.eval .mul (s.mem (s.reg 63)) (s.reg 69)) (s.reg 240)) (s.reg 68) = _
    rw [h.src,loc,h.four,h.output,h.one,timesWord,addWord,addWord,Nat.mul_comm j,
      Nat.add_comm (4*j)]
  have test : f.reg 72 = word b (if x=m then 1 else 0) := by
    change Bin.eval .eq (f.reg 71) (s.reg 66) = _
    rw [fx,h.prev,Bin.eval,word_exact hx,word_exact hm]
  have branch : ∃ r, Exec choose f 2 r ∧ Ready r p a q (n+1) i m u ∧
      r.reg 70 = word b (a+4*j+1) ∧ r.reg 71 = word b x ∧ r.mem = s.mem := by
    by_cases he : x=m
    · rw [ite_eq_left he] at test
      refine ⟨f,.yes (by rw [test];exact nonzero (by omega) (by decide)) .skip,?_,fa,fx,rfl⟩
      simp only [u,ite_eq_left he]
      exact ⟨h.src,h.count,h.index,h.prev,h.rank,h.one,h.four,h.keys,h.output⟩
    · rw [ite_eq_right he] at test
      refine ⟨_,.no test .op,?_,fa,fx,rfl⟩
      simp only [u,ite_eq_right he]
      exact ⟨h.src,h.count,h.index,h.prev,h.index,h.one,h.four,h.keys,h.output⟩
  obtain ⟨r,er,hr,ra,rx,mem⟩ := branch
  refine ⟨execute scatter r,.seq (block_exec _ _) (.seq er (block_exec _ _)),
    ⟨?_,?_,?_,rx,hr.rank,hr.one,hr.four,hr.keys,hr.output⟩,?_⟩
  · change Bin.eval .add (r.reg 63) (r.reg 68) = _
    rw [hr.src,hr.one,addWord]
  · change Bin.eval .sub (r.reg 64) (r.reg 68) = _
    rw [hr.count,hr.one,dec hn]
  · change Bin.eval .add (r.reg 65) (r.reg 68) = _
    rw [hr.index,hr.one,addWord]
  · change (r.write (r.reg 70) (r.reg 67)).mem = _
    rw [ra,hr.rank]
    simp only [State.write,mem]

def numbers (i m k : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
    let d := if x=m then k else i
    d :: numbers (i+1) x d xs

theorem stream (i m k x : ℕ) (xs : List ℕ) :
    numbers i m k (x :: xs) = rankStream i (if x=m then k else i) (x :: xs) := by
  induction xs generalizing i m k x with
  | nil => rfl
  | cons y ys ih =>
    rw [numbers,rankStream,ih]
    simp only [eq_comm (a:=y) (b:=x)]

theorem sorted_ranks {xs ks : List ℕ} (perm : xs.Perm ks) (hs : xs.Pairwise (· ≤ ·)) :
    numbers 0 0 0 xs = xs.map (compress ks) := by
  rw [← rankStream_correct perm hs]
  cases xs with
  | nil => rfl
  | cons x xs => rw [stream,ite_self]

end WMI.GX.Net.Physical.Book.Link.Rank
