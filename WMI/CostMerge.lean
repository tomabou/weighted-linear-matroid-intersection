import WMI.CostProfilePaid

/-!
# Fixed bytecode merge of disjoint profile-index tapes

The merge compares the sorted *positions*, not weights. The position
order already includes the original stable tie rule. The basic routine
is a stable multiset merge (left wins if positions equal); in a tensor
residual the selected position sets are disjoint, so the output is the
sorted union without duplicates. Input and output address ranges do not
alias and all non-output words are preserved.
-/
namespace WMI.Cost.Merge
open WMI.RAM

variable {b l r d : ℕ} {s t : State b} {xs ys : List ℕ}

def cmp (i j : ℕ) : Bool := decide (i ≤ j)
def sorted (xs ys : List ℕ) := xs.merge ys cmp

def Tape (s : State b) : ℕ → List ℕ → Prop
  | _, [] => True
  | p, x::xs => s.mem (word b p) = word b x ∧ Tape s (p+1) xs

def Apart (p n q m : ℕ) : Prop := p+n≤q ∨ q+m≤p

structure Room (b l r d m n : ℕ) : Prop where
  inputs : Apart l m r n
  left : Apart l m d (m+n)
  right : Apart r n d (m+n)
  leftFit : l+m < 2^b
  rightFit : r+n < 2^b
  dstFit : d+m+n < 2^b
  one : 1 < 2^b

structure Ready (s : State b) (l r d m n : ℕ) : Prop where
  srcL : s.reg 180 = word b l
  srcR : s.reg 181 = word b r
  dst : s.reg 182 = word b d
  remL : s.reg 183 = word b m
  remR : s.reg 184 = word b n
  rem : s.reg 185 = word b (m+n)
  one : s.reg 186 = word b 1

def pickL : List Op :=
  [.load 187 180,.store 182 187,.alu .add 180 180 186,.alu .sub 183 183 186]
def pickR : List Op :=
  [.load 187 181,.store 182 187,.alu .add 181 181 186,.alu .sub 184 184 186]
def choose : List Op := [.load 187 180,.load 188 181,.alu .lt 189 188 187]
def tick : List Op := [.alu .add 182 182 186,.alu .sub 185 185 186]

def both := Cmd.seq (block choose) (.branch 189 (block pickR) (block pickL))
def side := Cmd.branch 184 (.branch 183 both (block pickR)) (block pickL)
def body := Cmd.seq side (block tick)
def loop := Cmd.loop 185 body

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,←Nat.add_mod]

private theorem dec {x : ℕ} (hb : x+1<2^b) :
    Bin.eval .sub (word b (x+1)) (word b 1) = word b x := by
  apply Fin.ext
  rw [WMI.Cost.Digit.dec (word_exact hb),word_exact (by omega)]

private theorem word_nz {x : ℕ} (hq : x < 2^b) (hx : 0<x) : word b x ≠ word b 0 := by
  intro h
  have hv := congrArg Fin.val h
  rw [word_exact hq,word_val,Nat.zero_mod] at hv
  omega

def Frame (s t : State b) (d m : ℕ) : Prop :=
  ∀ z : Word b, z.val<d ∨ d+m≤z.val → t.mem z = s.mem z

theorem Tape.frame {p d m : ℕ} (h : Tape s p xs) (frame : Frame s t d m)
    (hf : p+xs.length < 2^b) (apart : Apart p xs.length d m) :
    Tape t p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_,ih h.2 (by simp at hf; omega) (by unfold Apart at *; simp at apart;omega)⟩
    rw [frame _ (by rw [word_exact (by omega)]; unfold Apart at apart; simp at apart;omega)]
    exact h.1

theorem roomL {i j : ℕ} (h : Room b l r d (i+1) j) : Room b (l+1) r (d+1) i j where
  inputs := by have := h.inputs;unfold Apart at *;omega
  left := by have := h.left;unfold Apart at *;omega
  right := by have := h.right;unfold Apart at *;omega
  leftFit := by have := h.leftFit;omega
  rightFit := h.rightFit
  dstFit := by have := h.dstFit;omega
  one := h.one

theorem roomR {i j : ℕ} (h : Room b l r d i (j+1)) : Room b l (r+1) (d+1) i j where
  inputs := by have := h.inputs;unfold Apart at *;omega
  left := by have := h.left;unfold Apart at *;omega
  right := by have := h.right;unfold Apart at *;omega
  leftFit := h.leftFit
  rightFit := by have := h.rightFit;omega
  dstFit := by have := h.dstFit;omega
  one := h.one

theorem left_write {x : ℕ} (h : Ready s l r d (xs.length+1) ys.length)
    (input : Tape s l (x::xs)) (room : Room b l r d (xs.length+1) ys.length) :
    let t := execute tick (execute pickL s)
    Ready t (l+1) r (d+1) xs.length ys.length ∧
      t.mem (word b d) = word b x ∧ Frame s t d 1 := by
  intro t
  have hf := room.leftFit
  have hd := room.dstFit
  have he : s.reg 185 = word b (xs.length+ys.length+1) := by rw [h.rem];congr 1;omega
  refine ⟨⟨?_,h.srcR,?_,?_,h.remR,?_,h.one⟩,?_,?_⟩
  · change Bin.eval .add (s.reg 180) (s.reg 186) = _
    rw [h.srcL,h.one,add]
  · change Bin.eval .add (s.reg 182) (s.reg 186) = _
    rw [h.dst,h.one,add]
  · change Bin.eval .sub (s.reg 183) (s.reg 186) = _
    rw [h.remL,h.one,dec (by omega)]
  · change Bin.eval .sub (s.reg 185) (s.reg 186) = _
    rw [he,h.one,dec (by omega)]
  · change (s.write (s.reg 182) (s.mem (s.reg 180))).mem _ = _
    rw [h.dst,State.write_eq,h.srcL,input.1]
  · intro z hz
    change (s.write (s.reg 182) (s.mem (s.reg 180))).mem z = _
    rw [h.dst,State.write_ne _ _]
    intro he
    rw [he,word_exact (by omega)] at hz
    omega

theorem right_write {y : ℕ} (h : Ready s l r d xs.length (ys.length+1))
    (input : Tape s r (y::ys)) (room : Room b l r d xs.length (ys.length+1)) :
    let t := execute tick (execute pickR s)
    Ready t l (r+1) (d+1) xs.length ys.length ∧
      t.mem (word b d) = word b y ∧ Frame s t d 1 := by
  intro t
  have hf := room.rightFit
  have hd := room.dstFit
  have he : s.reg 185 = word b (xs.length+ys.length+1) := by rw [h.rem,Nat.add_assoc]
  refine ⟨⟨h.srcL,?_,?_,h.remL,?_,?_,h.one⟩,?_,?_⟩
  · change Bin.eval .add (s.reg 181) (s.reg 186) = _
    rw [h.srcR,h.one,add]
  · change Bin.eval .add (s.reg 182) (s.reg 186) = _
    rw [h.dst,h.one,add]
  · change Bin.eval .sub (s.reg 184) (s.reg 186) = _
    rw [h.remR,h.one,dec (by omega)]
  · change Bin.eval .sub (s.reg 185) (s.reg 186) = _
    rw [he,h.one,dec (by omega)]
  · change (s.write (s.reg 182) (s.mem (s.reg 181))).mem _ = _
    rw [h.dst,State.write_eq,h.srcR,input.1]
  · intro z hz
    change (s.write (s.reg 182) (s.mem (s.reg 181))).mem z = _
    rw [h.dst,State.write_ne _ _]
    intro he
    rw [he,word_exact (by omega)] at hz
    omega

theorem Tape.mem_congr {u v : State b} {p : ℕ} (T : Tape u p xs) (hm : v.mem = u.mem) : Tape v p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih => exact ⟨by rw [hm]; exact T.1, ih T.2⟩

theorem choose_exact {x y : ℕ} (h : Ready s l r d (xs.length+1) (ys.length+1))
    (L : Tape s l (x::xs)) (R : Tape s r (y::ys))
    (hx : x<2^b) (hy : y<2^b) :
    (execute choose s).reg 189 = word b (if y<x then 1 else 0) := by
  change Bin.eval .lt (s.mem (s.reg 181)) (s.mem (s.reg 180)) = _
  rw [h.srcL,h.srcR,L.1,R.1,Bin.eval,word_exact hx,word_exact hy]

structure Single (s t : State b) (l r d x : ℕ) (xs ys : List ℕ) : Prop where
  ready : Ready t l r (d+1) xs.length ys.length
  left : Tape t l xs
  right : Tape t r ys
  fresh : t.mem (word b d) = word b x
  frame : Frame s t d 1

theorem keep_left {x : ℕ}
    (room : Room b l r d (xs.length+1) ys.length)
    (L : Tape s l (x::xs)) (R : Tape s r ys)
    (hp : Ready t (l+1) r (d+1) xs.length ys.length)
    (hs : t.mem (word b d) = word b x) (hf : Frame s t d 1) :
    Single s t (l+1) r d x xs ys := by
  have hl := room.left
  have hr := room.right
  refine ⟨hp,L.2.frame hf (by have := room.leftFit;omega) (by unfold Apart at *;omega),
    R.frame hf room.rightFit (by unfold Apart at *;omega),hs,hf⟩

theorem keep_right {y : ℕ}
    (room : Room b l r d xs.length (ys.length+1))
    (L : Tape s l xs) (R : Tape s r (y::ys))
    (hp : Ready t l (r+1) (d+1) xs.length ys.length)
    (hs : t.mem (word b d) = word b y) (hf : Frame s t d 1) :
    Single s t l (r+1) d y xs ys := by
  have hl := room.left
  have hr := room.right
  refine ⟨hp,L.frame hf room.leftFit (by unfold Apart at *;omega),
    R.2.frame hf (by have := room.rightFit;omega) (by unfold Apart at *;omega),hs,hf⟩

theorem left_only {x : ℕ} (h : Ready s l r d (xs.length+1) 0)
    (L : Tape s l (x::xs)) (room : Room b l r d (xs.length+1) 0) :
    ∃ t, Exec body s 7 t ∧ Single s t (l+1) r d x xs [] := by
  obtain ⟨h₁,h₂,h₃⟩ := left_write (ys:=[]) h L room
  exact ⟨_,Exec.seq (Exec.no h.remR (block_exec pickL s)) (block_exec tick _),
    keep_left room L trivial h₁ h₂ h₃⟩

theorem right_only {y : ℕ} (h : Ready s l r d 0 (ys.length+1))
    (R : Tape s r (y::ys)) (room : Room b l r d 0 (ys.length+1)) :
    ∃ t, Exec body s 9 t ∧ Single s t l (r+1) d y [] ys := by
  have hb := room.rightFit
  have hn : s.reg 184 ≠ word b 0 := by rw [h.remR];exact word_nz (by omega) (by omega)
  obtain ⟨h₁,h₂,h₃⟩ := right_write (xs:=[]) h R room
  exact ⟨_,Exec.seq (Exec.yes hn (Exec.no h.remL (block_exec pickR s))) (block_exec tick _),
    keep_right room trivial R h₁ h₂ h₃⟩

theorem left_first {x y : ℕ} (h : Ready s l r d (xs.length+1) (ys.length+1))
    (L : Tape s l (x::xs)) (R : Tape s r (y::ys))
    (room : Room b l r d (xs.length+1) (ys.length+1))
    (hx : x<2^b) (hy : y<2^b) (hle : x≤y) :
    ∃ t, Exec body s 14 t ∧ Single s t (l+1) r d x xs (y::ys) := by
  let v := execute choose s
  have hfL := room.leftFit
  have hfR := room.rightFit
  have hnL : s.reg 183 ≠ word b 0 := by rw [h.remL];exact word_nz (by omega) (by omega)
  have hnR : s.reg 184 ≠ word b 0 := by rw [h.remR];exact word_nz (by omega) (by omega)
  have hc : v.reg 189 = word b 0 := by rw [choose_exact h L R hx hy,ite_eq_right (by omega)]
  have hv : Ready v l r d (xs.length+1) (ys.length+1) :=
    ⟨h.srcL,h.srcR,h.dst,h.remL,h.remR,h.rem,h.one⟩
  obtain ⟨h₁,h₂,h₃⟩ := left_write (ys:=y::ys) hv (L.mem_congr rfl) room
  refine ⟨_,Exec.seq (Exec.yes hnR (Exec.yes hnL (Exec.seq (block_exec choose s)
    (Exec.no hc (block_exec pickL v))))) (block_exec tick _),?_⟩
  exact keep_left room L R h₁ h₂ h₃

theorem right_first {x y : ℕ} (h : Ready s l r d (xs.length+1) (ys.length+1))
    (L : Tape s l (x::xs)) (R : Tape s r (y::ys))
    (room : Room b l r d (xs.length+1) (ys.length+1))
    (hx : x<2^b) (hy : y<2^b) (hlt : y<x) :
    ∃ t, Exec body s 15 t ∧ Single s t l (r+1) d y (x::xs) ys := by
  let v := execute choose s
  have hfL := room.leftFit
  have hfR := room.rightFit
  have hnL : s.reg 183 ≠ word b 0 := by rw [h.remL];exact word_nz (by omega) (by omega)
  have hnR : s.reg 184 ≠ word b 0 := by rw [h.remR];exact word_nz (by omega) (by omega)
  have hc : v.reg 189 ≠ word b 0 := by
    rw [choose_exact h L R hx hy,ite_eq_left hlt]
    exact word_nz room.one (by decide)
  have hv : Ready v l r d (xs.length+1) (ys.length+1) :=
    ⟨h.srcL,h.srcR,h.dst,h.remL,h.remR,h.rem,h.one⟩
  obtain ⟨h₁,h₂,h₃⟩ := right_write (xs:=x::xs) hv (R.mem_congr rfl) room
  refine ⟨_,Exec.seq (Exec.yes hnR (Exec.yes hnL (Exec.seq (block_exec choose s)
    (Exec.yes hc (block_exec pickR v))))) (block_exec tick _),?_⟩
  exact keep_right room L R h₁ h₂ h₃

/-- Combine one charged write with the remaining recursion, framing all
words outside the full output tape. -/
theorem Single.follow {u : State b} {l' r' d' x p steps : ℕ}
    (step : Exec body s p u) (hr : s.reg 185 ≠ word b 0) (h : Single s u l' r' d' x xs ys)
    (halt : Exec loop u steps t) (hout : Tape t (d'+1) (sorted xs ys))
    (hframe : Frame u t (d'+1) (xs.length+ys.length)) (hfit : d' < 2^b) :
    Exec loop s (1+p+1+steps) t ∧ Tape t d' (x::sorted xs ys) ∧
      Frame s t d' (xs.length+ys.length+1) := by
  refine ⟨Exec.more hr step halt,⟨?_,hout⟩,?_⟩
  · exact (hframe _ (.inl (by rw [word_exact hfit];omega))).trans h.fresh
  · intro z hz
    exact (hframe z (by omega)).trans (h.frame z (by omega))

theorem loop_exec (h : Ready s l r d xs.length ys.length)
    (L : Tape s l xs) (R : Tape s r ys) (room : Room b l r d xs.length ys.length)
    (lf : ∀ x ∈ xs, x<2^b) (rf : ∀ y ∈ ys, y<2^b) :
    ∃ t k, Exec loop s k t ∧ k ≤ 17*(xs.length+ys.length)+1 ∧
      Tape t d (sorted xs ys) ∧ Frame s t d (xs.length+ys.length) := by
  generalize hg : xs.length+ys.length=m
  induction m using Nat.strong_induction_on generalizing s l r d xs ys with
  | h m ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => exact ⟨s,1,Exec.stop h.rem,by omega,by simp [sorted,Tape],fun _ _ => rfl⟩
      | cons y ys =>
        have hf := room.dstFit
        have hnon : s.reg 185 ≠ word b 0 := by rw [h.rem];exact word_nz (by simp at hf; simp;omega) (by simp)
        obtain ⟨u,hu,one⟩ := right_only h R room
        obtain ⟨v,k,hv,hk,ht,hf'⟩ := ih ys.length (by simp at hg;omega)
          one.ready one.left one.right (roomR room) lf (fun y h => rf _ (List.mem_cons_of_mem _ h)) (by simp)
        obtain ⟨he,ho,hfr⟩ := one.follow hu hnon hv ht (by simpa using hf') (by simp at hf;omega)
        refine ⟨v,_,he,by simp at *;omega,?_,?_⟩
        · simpa [sorted,List.merge] using ho
        · rw [←hg]; simpa [Nat.add_assoc] using hfr
    | cons x xs =>
      cases ys with
      | nil =>
        have hf := room.dstFit
        have hnon : s.reg 185 ≠ word b 0 := by rw [h.rem];exact word_nz (by simp at hf; simp;omega) (by simp)
        obtain ⟨u,hu,one⟩ := left_only h L room
        obtain ⟨v,k,hv,hk,ht,hf'⟩ := ih xs.length (by simp at hg;omega)
          one.ready one.left one.right (roomL room) (fun x h => lf _ (List.mem_cons_of_mem _ h)) rf (by simp)
        obtain ⟨he,ho,hfr⟩ := one.follow hu hnon hv ht hf' (by simp at hf;omega)
        refine ⟨v,_,he,by simp at *;omega,?_,?_⟩
        · simpa [sorted,List.merge] using ho
        · rw [←hg];simpa using hfr
      | cons y ys =>
        have hf := room.dstFit
        have hnon : s.reg 185 ≠ word b 0 := by rw [h.rem];exact word_nz (by omega) (by simp)
        have hx := lf x List.mem_cons_self
        have hy := rf y List.mem_cons_self
        by_cases hle : x≤y
        · obtain ⟨u,hu,one⟩ := left_first h L R room hx hy hle
          obtain ⟨v,k,hv,hk,ht,hf'⟩ := ih (xs.length+(y::ys).length) (by simp at hg ⊢;omega)
            one.ready one.left one.right (roomL room) (fun x h => lf _ (List.mem_cons_of_mem _ h)) rf rfl
          obtain ⟨he,ho,hfr⟩ := one.follow hu hnon hv ht hf' (by omega)
          refine ⟨v,_,he,by simp at *;omega,?_,by rw [←hg];simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hfr⟩
          simpa only [sorted,List.merge,cmp,decide_eq_true hle,ite_true] using ho
        · obtain ⟨u,hu,one⟩ := right_first h L R room hx hy (by omega)
          obtain ⟨v,k,hv,hk,ht,hf'⟩ := ih ((x::xs).length+ys.length) (by simp at hg ⊢;omega)
            one.ready one.left one.right (roomR room) lf (fun y h => rf _ (List.mem_cons_of_mem _ h)) rfl
          obtain ⟨he,ho,hfr⟩ := one.follow hu hnon hv ht hf' (by omega)
          refine ⟨v,_,he,by simp at *;omega,?_,by rw [←hg];simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hfr⟩
          simpa only [sorted,List.merge,cmp,decide_eq_false hle,Bool.false_eq_true,ite_false] using ho

end WMI.Cost.Merge

