import WMI.GXDictTape

/-!
# In-place insertion: one scalar step

Carry the larger of the candidate and resident keys. Equality ends
the insertion; a key reaching the end extends the array by one word.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build
open WMI.RAM Rank
variable {b p n d x y : ℕ} {s t : State b} {xs : List ℕ}

def beginIns : List Op := [.mov 15 10,.mov 16 11,.mov 17 13]
def push : List Op := [.store 15 12,.alu .add 11 11 13,.mov 17 14]
def peek : List Op := [.load 18 15,.alu .eq 19 12 18]
def swap : List Op := [.store 15 12,.mov 12 18]
def advance : List Op := [.alu .add 15 15 13,.alu .sub 16 16 13]
def pass := Cmd.seq (.op (.alu .lt 19 12 18)) (.seq (.branch 19 (block swap) .skip)
  (block advance))
def insertOne := Cmd.branch 16 (.seq (block peek) (.branch 19 (.op (.mov 17 14)) pass)) (block push)
def ins := Cmd.seq (block beginIns) (.loop 17 insertOne)

structure Inserting (s : State b) (p n d x : ℕ) : Prop where
  cursor : s.reg 15 = word b p
  left : s.reg 16 = word b n
  on : s.reg 17 = word b 1
  size : s.reg 11 = word b (d+n)
  key : s.reg 12 = word b x
  one : s.reg 13 = word b 1
  zero : s.reg 14 = word b 0

theorem swapHead (h : Inserting s p (n+1) d x)
    (head : s.mem (word b p) = word b y)
    (hq : n+1 < 2^b) (hx : x < 2^b) (hy : y < 2^b) :
    ∃ t k, Exec pass (execute peek s) k t ∧ k ≤ 7 ∧
      Inserting t (p+1) n (d+1) (max x y) ∧
      t.mem = (s.write (word b p) (word b (min x y))).mem := by
  let u := Op.exec (.alu .lt 19 12 18) (execute peek s)
  have val : u.reg 18 = word b y := by
    change s.mem (s.reg 15) = _
    rw [h.cursor,head]
  have cmp : u.reg 19 = word b (if x<y then 1 else 0) := by
    change Bin.eval .lt (s.reg 12) (u.reg 18) = _
    rw [val,h.key,Bin.eval,word_exact hx,word_exact hy]
  have middle : ∃ v k, Exec (.branch 19 (block swap) .skip) u k v ∧ k ≤ 4 ∧
      Inserting v p (n+1) d (max x y) ∧
      v.mem = (s.write (word b p) (word b (min x y))).mem := by
    by_cases ht : x < y
    · rw [ite_eq_left ht] at cmp
      rw [min_eq_left ht.le,max_eq_right ht.le]
      refine ⟨_,_,.yes (by rw [cmp];exact nonzero (by omega) (by decide)) (block_exec _ _),
        by decide,⟨h.cursor,h.left,h.on,h.size,val,h.one,h.zero⟩,?_⟩
      change (s.write (s.reg 15) (s.reg 12)).mem = _
      rw [h.cursor,h.key]
    · rw [ite_eq_right ht] at cmp
      rw [min_eq_right (by omega),max_eq_left (by omega)]
      refine ⟨_,_,.no cmp .skip,by decide,⟨h.cursor,h.left,h.on,h.size,h.key,h.one,h.zero⟩,?_⟩
      change s.mem = _
      ext i
      by_cases e : i=word b p
      · rw [e,State.write_eq,head]
      · rw [State.write_ne _ _ e]
  obtain ⟨v,k,e,hk,m,mem⟩ := middle
  refine ⟨_,_,.seq .op (.seq e (block_exec _ _)),?_,⟨?_,?_,m.on,?_,m.key,m.one,m.zero⟩,mem⟩
  · change 1 + (k+2) ≤ 7; omega
  · change Bin.eval .add (v.reg 15) (v.reg 13) = _
    rw [m.cursor,m.one,addWord]
  · change Bin.eval .sub (v.reg 16) (v.reg 13) = _
    rw [m.left,m.one,dec hq]
  · rw [show d+1+n = d+(n+1) by omega]
    exact m.size

theorem carry (h : Inserting s p (n+1) d x)
    (head : s.mem (word b p) = word b y)
    (hq : n+1 < 2^b) (hx : x < 2^b) (hy : y < 2^b) (ne : x ≠ y) :
    ∃ t k, Exec insertOne s k t ∧ k ≤ 12 ∧
      Inserting t (p+1) n (d+1) (max x y) ∧
      t.mem = (s.write (word b p) (word b (min x y))).mem := by
  obtain ⟨t,k,e,hk,m,mem⟩ := swapHead h head hq hx hy
  have test : (execute peek s).reg 19 = word b 0 := by
    change Bin.eval .eq (s.reg 12) (s.mem (s.reg 15)) = _
    rw [h.key,h.cursor,head,Bin.eval,word_exact hx,word_exact hy,ite_eq_right ne]
  refine ⟨_,_,.yes (by rw [h.left];exact nonzero hq (Nat.succ_pos _))
    (.seq (block_exec _ _) (.no test e)),?_,m,mem⟩
  change 1 + (2 + (1+k)) + 1 ≤ 12
  omega

end WMI.GX.Net.Physical.Book.Link.Build
