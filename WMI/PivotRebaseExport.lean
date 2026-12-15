import WMI.PivotRebasePair

/-!
# Reading a finished matching from the slot maps

The same unit-stride loop copies basic labels and computes match flags.
For a permanent tag its inverse slot is basic precisely when the slot
number is below the rank. The flag loop never scans a basis to test
membership, even when the two physical bases have different orders.
-/
namespace WMI.PivotCache.Rebase.Export
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.Seed WMI.PivotCache.Bank
variable {b r n p u i m N : ℕ} {z s t : State b} {check : Bool}

def transform (check : Bool) (r : ℕ) (x : Word b) : Word b :=
  if check then Bin.eval .lt x (word b r) else x

def put (check : Bool) : List Op :=
  [.load 117 114, if check then .alu .lt 117 117 102 else .mov 117 117, .store 115 117,
   .alu .add 114 114 94, .alu .add 115 115 94, .alu .sub 116 116 94]
def loop (check : Bool) := Cmd.loop 116 (block (put check))

structure At (s : State b) (r p u N i : ℕ) : Prop where
  rank : s.reg 102 = word b r
  inc : s.reg 94 = word b 1
  src : s.reg 114 = word b (p+i)
  dst : s.reg 115 = word b (u+i)
  todo : s.reg 116 = word b (N-i)

structure Written (z s : State b) (check : Bool) (r p u N i : ℕ) : Prop where
  frame : Load.Outside z s u N
  past : ∀ j < i, s.mem (word b (u+j))=transform check r (z.mem (word b (p+j)))

theorem next (H : At s r p u N i) (fit : N<2^b) (hi : i<N) :
    At (execute (put check) s) r p u N (i+1) := by
  cases check <;>
    refine ⟨H.rank,H.inc,?_,?_,?_⟩
  all_goals
    first
    | change Bin.eval .add (s.reg 114) (s.reg 94) = _
      rw [H.src,H.inc,wAdd,Nat.add_assoc]
    | change Bin.eval .add (s.reg 115) (s.reg 94) = _
      rw [H.dst,H.inc,wAdd,Nat.add_assoc]
    | change Bin.eval .sub (s.reg 116) (s.reg 94) = _
      rw [H.todo,H.inc,wSub (by omega) (by omega),Nat.sub_sub]

theorem cell (H : At s r p u N i) (W : Written z s check r p u N i)
    (sep : u+N≤p) (fit : p+N<2^b) (hi : i<N) :
    Written z (execute (put check) s) check r p u N (i+1) := by
  have addr := word_exact (b:=b) (show u+i<2^b by omega)
  have read : s.mem (word b (p+i))=z.mem (word b (p+i)) :=
    W.frame _ (Or.inr (by rw [word_exact (by omega)];omega))
  have store (a : Word b) : (execute (put check) s).mem a =
      if a=word b (u+i) then transform check r (z.mem (word b (p+i))) else s.mem a := by
    cases check
    · change (if a=s.reg 115 then s.mem (s.reg 114) else s.mem a) = _
      rw [H.dst,H.src,read];rfl
    · change (if a=s.reg 115 then Bin.eval .lt (s.mem (s.reg 114)) (s.reg 102) else s.mem a) = _
      rw [H.dst,H.src,H.rank,read];rfl
  constructor
  · intro a ha
    rw [store,ite_eq_right (show a≠word b (u+i) by intro h;rw [h,addr] at ha;omega)]
    exact W.frame a ha
  · intro j hj
    rw [store]
    by_cases h : j=i
    · subst j;rw [ite_eq_left rfl]
    · rw [ite_eq_right (show word b (u+j)≠word b (u+i) by
        intro eq;have hv := congrArg Fin.val eq;rw [word_exact (by omega),addr] at hv;omega)]
      exact W.past j (by omega)

theorem scan (H : At s r p u N i) (W : Written z s check r p u N i)
    (sep : u+N≤p) (fit : p+N<2^b) (rem : i+m=N) :
    ∃ t, Exec (loop check) s (8*m+1) t ∧ Written z t check r p u N N := by
  induction m generalizing i s with
  | zero =>
    have : i=N := by omega
    subst i
    exact ⟨s,.stop (by rw [H.todo,Nat.sub_self]),W⟩
  | succ m ih =>
    have nonzero : s.reg 116 ≠ word b 0 := by rw [H.todo]; exact wNonzero (by omega) (by omega)
    obtain ⟨t,ht,T⟩ := ih (next H (by omega) (by omega)) (cell H W sep fit (by omega)) (by omega)
    have len : (put check).length=6 := rfl
    rw [show 8*(m+1)+1=1+(put check).length+1+(8*m+1) by omega]
    exact ⟨t,.more nonzero (block_exec _ _) ht,T⟩

def source (r n : ℕ) (x c : Bool) :=
  if c then SlotsInit.inv x r n else SlotsInit.index x r n
def dest (r n : ℕ) (x c : Bool) :=
  if c then (First.layout r n).flag else if x then Slots.base r n+8*r+r else Slots.base r n+8*r
def count (r n : ℕ) (c : Bool) := if c then n+r else r

def setup (x c : Bool) : List Op :=
  [.mov 114 (if c then 101 else 100),
   .alu .add 115 182 220,.alu .add 115 115 220,
   .mov 115 (if c then 115 else if x then 173 else 172),.mov 116 (if c then 220 else 171)]

def launch (x c : Bool) :=
  Cmd.seq (block (SlotsInit.select x)) (.seq (block Slots.setup) (block (setup x c)))

theorem initial (H : Tags.Size s r n) (x c : Bool) :
    ∃ t, Exec (launch x c) s 59 t ∧ t.mem=s.mem ∧
      At t r (source r n x c) (dest r n x c) (count r n c) 0 := by
  let v := execute (SlotsInit.select x) s
  let u := execute Slots.setup v
  obtain ⟨fwd,inv,rank,_,one,mem⟩ := Tags.addresses x H
  have h₀ : v.mem (word b 0) = word b r := by rw [show v.mem=s.mem from mem];exact H.rows
  have h₁ : v.mem (word b 1) = word b n := by rw [show v.mem=s.mem from mem];exact H.cols
  have P := Slots.begin_pass h₀ h₁
  have sc : u.reg 182 = word b (Cold.scratch r n) := by
    change Bin.eval .add (Bin.eval .add (Bin.eval .add (word b 2) (v.mem (word b 1)))
      (Bin.eval .mul (v.mem (word b 0)) (v.mem (word b 1))))
      (Bin.eval .mul (v.mem (word b 0)) (v.mem (word b 1))) = _
    rw [h₀,h₁,wMul,wAdd,wAdd,wAdd];rfl
  have total : u.reg 220 = word b (n+r) := P.l
  have flag : Bin.eval .add (Bin.eval .add (u.reg 182) (u.reg 220)) (u.reg 220) =
      word b (First.layout r n).flag := by rw [sc,total,wAdd,wAdd];rfl
  refine ⟨execute (setup x c) u,.seq (block_exec _ _) (.seq (block_exec _ _) (block_exec _ _)),
    mem,rank,one,?_,?_,?_⟩
  · cases c
    · exact fwd
    · exact inv
  · cases c
    · cases x
      · exact P.ready.weight
      · exact P.ready.flag
    · exact flag
  · cases c
    · exact P.ready.remaining
    · exact P.l

def run (x c : Bool) := Cmd.seq (launch x c) (loop c)

theorem sweep (H : Tags.Size s r n) (x c : Bool) (fit : SlotsInit.stop r n < 2^b) :
    ∃ t, Exec (run x c) s (59+(8*count r n c+1)) t ∧
      Written s t c r (source r n x c) (dest r n x c) (count r n c) (count r n c) := by
  obtain ⟨v,hv,mem,C⟩ := initial H x c
  have w : Written s v c r (source r n x c) (dest r n x c) (count r n c) 0 :=
    ⟨fun z _ => congrFun mem z,fun _ h => False.elim (by omega)⟩
  have sep : dest r n x c + count r n c ≤ source r n x c := by
    have hx := (SlotsInit.bounds x r n).1
    unfold source dest count First.layout SlotsInit.inv
    simp only
    unfold limit second first Slots.base at hx
    unfold Slots.base
    split_ifs <;> omega
  have hi : source r n x c + count r n c < 2^b := by
    have hx := (SlotsInit.bounds x r n).2
    unfold Seed.cols at hx
    unfold source count SlotsInit.inv Seed.cols
    split_ifs <;> omega
  obtain ⟨t,ht,T⟩ := scan C w sep hi (Nat.zero_add _)
  exact ⟨t,.seq hv ht,T⟩

end WMI.PivotCache.Rebase.Export
