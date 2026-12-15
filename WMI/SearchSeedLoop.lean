import WMI.SearchSeedRAM
import WMI.Signed

/-!
# Active-seed loop: exact emissions, word bounds and frame

The precondition supplies only the suffix of the input label array,
with a single endpoint priority for each singleton encountered. No
address below the cursor in the basis array is needed.
-/
namespace WMI.Search.SeedRAM
open WMI.RAM
variable {b : ℕ} {p : Job} {s t : State b} {i j k : ℕ} {xs : List Cell} {c : Cell}

def Input (s : State b) (p : Job) : ℕ → List Cell → Prop
  | _,[] => True
  | i,c::cs => At s p i c ∧ Input s p (i+1) cs

def Tape (s : State b) : ℕ → List Seed → Prop
  | _,[] => True
  | u,v::vs => Record s u v ∧ Tape s (u+3) vs

def roots (p : Job) : ℕ → List Cell → List Seed
  | _,[] => []
  | i,c::cs =>
    if c.tag < p.n then roots p (i+1) cs else make i p.cut c :: roots p (i+1) cs

theorem roots_length (p : Job) (i : ℕ) (xs : List Cell) :
    (roots p i xs).length ≤ xs.length := by
  induction xs generalizing i with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    rw [roots]
    split <;> simp only [List.length_cons] <;> have := ih (i+1) <;> omega

theorem Input.frame (h : Fit b p) (hx : Input s p i xs) (hi : i + xs.length ≤ p.r)
    (fr : Frame s t (p.out+3*j) k) : Input t p i xs := by
  induction xs generalizing i with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨a,rest⟩ := hx
    rw [List.length_cons] at hi
    have eq (x : ℕ) (hl : x < p.out) : t.mem (word b x) = s.mem (word b x) := by
      have := h.cap
      apply fr
      rw [word_exact (by omega)]
      omega
    refine ⟨⟨a.width,?_,?_⟩,ih rest (by omega)⟩
    · rw [eq _ (by have := h.labelArea; omega),a.read]
    · intro root
      rw [eq _ (by have := h.keyArea; have := a.width; omega)]
      exact a.load root

theorem Record.frame {dst n : ℕ} {v : Seed} (h : Record s dst v)
    (space : dst + 2 < 2^b) (fr : Frame s t (dst+3) n) : Record t dst v := by
  have eq (x : ℕ) (hl : x ≤ dst+2) : t.mem (word b x) = s.mem (word b x) := by
    apply fr
    rw [word_exact (by omega)]
    omega
  obtain ⟨g,hg,ha,hb,hc⟩ := h
  refine ⟨g,hg,?_,?_,?_⟩ <;> rw [eq _ (by omega)] <;> assumption

private theorem nonzero (h : 1 < 2^b) : word b 1 ≠ word b 0 := by
  intro he
  have hv := congrArg Fin.val he
  rw [word_exact h,word_val,Nat.zero_mod] at hv
  contradiction

private theorem test (h : Fit b p) (g : Ready s p i j) (hi : i < p.r) :
    s.reg 155 ≠ word b 0 := by
  rw [g.loop,flag,ite_eq_left hi]
  exact nonzero h.one

theorem ordinary (h : Fit b p) (g : Ready s p i j) (a : At s p i c)
    (hi : i < p.r) (ord : c.tag < p.n) :
    ∃ t, Exec body s 7 t ∧ Ready t p (i+1) j ∧ t.mem = s.mem := by
  obtain ⟨g',mem,_,cond⟩ := inspect h g a
  rw [flag,ite_eq_left ord] at cond
  have ne : (execute probe s).reg 158 ≠ word b 0 := by rw [cond]; exact nonzero h.one
  exact ⟨_,.seq (block_exec _ _) (.seq (.yes ne .skip) (block_exec _ _)),bump h g' hi,mem⟩

theorem singleton (h : Fit b p) (g : Ready s p i j) (a : At s p i c)
    (hi : i < p.r) (hj : j < p.r) (root : p.n ≤ c.tag) :
    ∃ t, Exec body s 20 t ∧ Ready t p (i+1) (j+1) ∧
      Record t (p.out+3*j) (make i p.cut c) ∧ Frame s t (p.out+3*j) 1 := by
  obtain ⟨g',_,tag,cond⟩ := inspect h g a
  rw [flag,ite_eq_right (not_lt_of_ge root)] at cond
  have ax : At (execute probe s) p i c := ⟨a.width,a.read,a.load⟩
  obtain ⟨g'',record,frame⟩ := write h g' ax hi hj tag root
  exact ⟨_,.seq (block_exec _ _) (.seq (.no cond (block_exec _ _)) (block_exec _ _)),
    bump h g'' hi,record,frame⟩

theorem scan (h : Fit b p) (g : Ready s p i j) (a : Input s p i xs)
    (hi : i + xs.length = p.r) (hj : j ≤ i) :
    let ys := roots p i xs
    ∃ t k, Exec (.loop 155 body) s k t ∧ k ≤ 22*xs.length+1 ∧
      Ready t p p.r (j+ys.length) ∧ Tape t (p.out+3*j) ys ∧ Frame s t (p.out+3*j) ys.length := by
  induction xs generalizing i j s with
  | nil =>
    have hh : i = p.r := hi
    subst i
    have stop : s.reg 155 = word b 0 := by rw [g.loop,flag,ite_eq_right (lt_irrefl _)]
    exact ⟨s,1,.stop stop,by simp,g,trivial,fun _ _ => rfl⟩
  | cons c xs ih =>
    obtain ⟨cell,rest⟩ := a
    rw [List.length_cons] at hi
    have hi' : i+1+xs.length = p.r := by omega
    have hr : i < p.r := by omega
    rw [roots]
    by_cases ord : c.tag < p.n
    · rw [ite_eq_left ord]
      obtain ⟨u,run,gu,hu⟩ := ordinary h g cell hr ord
      have remaining : Input u p (i+1) xs := Input.frame (j:=j) (k:=0) h rest hi'.le
        (fun _ _ => congrFun hu _)
      obtain ⟨t,k,execute,hk,done,tape,frame⟩ := ih gu remaining hi' (by omega)
      refine ⟨t,_,.more (test h g hr) run execute,?_,done,tape,?_⟩
      · rw [List.length_cons]; omega
      · intro z hz
        rw [frame z hz,hu]
    · rw [ite_eq_right ord]
      obtain ⟨u,run,gu,record,hu⟩ := singleton h g cell hr (by omega) (le_of_not_gt ord)
      have remaining := Input.frame h rest hi'.le hu
      obtain ⟨t,k,execute,hk,done,tape,frame⟩ := ih gu remaining hi' (by omega)
      have eu : p.out+3*(j+1) = p.out+3*j+3 := by omega
      rw [eu] at tape frame
      refine ⟨t,_,.more (test h g hr) run execute,?_,?_,⟨record.frame ?_ frame,tape⟩,?_⟩
      · rw [List.length_cons]; omega
      · rw [List.length_cons,show j + ((roots p (i+1) xs).length + 1) =
          j+1+(roots p (i+1) xs).length by omega]
        exact done
      · have := h.cap; omega
      · intro z hz
        rw [List.length_cons] at hz
        rw [frame _ (by omega),hu _ (by omega)]


theorem finish_exact (g : Ready s p p.r j) (le : j ≤ p.deficit) :
    (execute finish s).reg 160 = word b (p.top + 3*(p.deficit-j)) := by
  change Bin.eval .add (s.reg 144)
    (Bin.eval .mul (word b 3) (Bin.eval .sub (s.reg 143) (s.reg 152))) = _
  rw [g.top,g.deficit,g.count,← Signed.enc_nat,← Signed.enc_nat,← Signed.enc_nat,
      ← Signed.enc_nat,Signed.sub,Signed.mul,Signed.add,← Int.natCast_sub le]
  simpa using Signed.enc_nat b (p.top + 3*(p.deficit-j))

theorem preserved (run : Exec code s k t) (z : Reg) (h : z.val < 150 ∨ 161 < z.val) :
    t.reg z = s.reg z := by
  apply WMI.PivotCache.Move.Preserves.value run
  have ne (j : Reg) (lo : 150 ≤ j.val) (hi : j.val ≤ 161) : z ≠ j := by
    rintro rfl; omega
  simp only [code,setup,body,probe,emit,advance,finish,block,WMI.PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide) (by decide)

structure Result (s t : State b) (p : Job) (ys : List Seed) : Prop where
  count : (t.reg 152).val = ys.length
  clock : (t.reg 160).val = p.top + 3*(p.deficit-ys.length)
  records : Tape t p.out ys
  frame : Frame s t p.out ys.length
  preserved : ∀ z : Reg, z.val < 150 ∨ 161 < z.val → t.reg z = s.reg z

theorem execute_code (h : Fit b p) (g : Args s p) (a : Input s p p.lo xs)
    (hlen : xs.length = p.r-p.lo) (enough : (roots p p.lo xs).length ≤ p.deficit)
    (hd : p.deficit ≤ p.r) :
    ∃ t k, Exec code s k t ∧ k ≤ 22*(p.r-p.lo)+11 ∧ Result s t p (roots p p.lo xs) := by
  have hi := h.inside
  have hx : Input (execute setup s) p p.lo xs :=
    Input.frame (j:=0) (k:=0) h a (by omega) (fun _ _ => rfl)
  obtain ⟨u,k,he,hk,hg,records,fr⟩ := scan h (init h g) hx (by omega) (by omega)
  simp only [Nat.zero_add,Nat.mul_zero,Nat.add_zero] at hg records fr
  have run : Exec code s (6+(k+4)) (execute finish u) :=
    .seq (block_exec _ _) (.seq he (block_exec _ _))
  refine ⟨_,_,run,by omega,?_,?_,?_,?_,?_⟩
  · change (u.reg 152).val = _
    rw [hg.count,word_exact (enough.trans_lt (hd.trans_lt h.width.1))]
  · rw [finish_exact hg enough,word_exact (by have := h.clock; omega)]
  · have eq : ∀ d vs, Tape u d vs → Tape (execute finish u) d vs := by
      intro d vs
      induction vs generalizing d with
      | nil => exact id
      | cons v vs ih => exact fun h => ⟨h.1,ih _ h.2⟩
    exact eq _ _ records
  · exact fr
  · exact preserved run

end WMI.Search.SeedRAM
