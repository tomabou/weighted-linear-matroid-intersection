import WMI.PivotPatchSuccess

/-!
# Transporting a Step's live-target mask

A numerical pivot changes labels but not target-slot marks. We therefore
run this pass over the reduced event tape *before* replay, using the
old two inverse dictionaries. Only expose events write; every store
clears a single target. No loop over all slots occurs here.
-/
namespace WMI.PivotCache.Rebase.Mark
open WMI.RAM WMI.Search WMI.Packed.Walk WMI.PivotCache.Bank
variable {b a p r n j m k : ℕ} {s t : State b} {es : List Event} {e : Event}

def pick : List Op :=
  [.load 53 50,.alu .add 50 50 52,.load 54 50,.alu .add 50 50 52,
   .alu .sub 51 51 52,.lit 55 5,.lit 56 6,.alu .eq 55 53 55,.alu .eq 56 53 56]

def left : List Op :=
  [.alu .add 57 178 54,.load 57 57,.alu .sub 57 57 102,.alu .add 57 58 57,.store 57 59]
def right : List Op :=
  [.alu .add 57 179 54,.load 57 57,.alu .add 57 60 57,.store 57 59]

def act := Cmd.branch 55 (block left) (.branch 56 (block right) .skip)
def step := Cmd.seq (block pick) act

def put (s : State b) (j : ℕ) := s.write (word b j) (word b 0)

/-- A proof-only association between a permanent exposed tag and a
physical old slot. This function is not supplied to the machine. -/
structure Rules (s : State b) (a r n : ℕ) (f : ℕ → Event) (es : List Event) : Prop where
  uniq : ∀ i j, i<n+r → j<n+r → f i=f j → i=j
  out : ∀ i, i<n+r → ∃ w z, f i = .expose w z
  leftHit : ∀ g, Event.expose false g ∈ es → ∃ i, i<n ∧ f i=.expose false g ∧
    s.mem (word b (SlotsInit.inv false r (n-r) + g)) = word b (r+i)
  rightHit : ∀ g, Event.expose true g ∈ es → ∃ i, i<r ∧ f (n+i)=.expose true g ∧
    s.mem (word b (SlotsInit.inv true r (n-r) + g)) = word b i
  lo : SlotsInit.inv false r (n-r) + (r+n) ≤ a
  hi : SlotsInit.inv true r (n-r) + (r+n) ≤ a
  small : ∀ g c, Event.expose c g ∈ es → g<r+n

structure Args (s : State b) (p a r n m : ℕ) : Prop where
  src : s.reg 50=word b p
  cnt : s.reg 51=word b m
  one : s.reg 52=word b 1
  base : s.reg 58=word b a
  zero : s.reg 59=word b 0
  rest : s.reg 60=word b (a+n)
  row : s.reg 102=word b r
  lhs : s.reg 178=word b (SlotsInit.inv false r (n-r))
  rhs : s.reg 179=word b (SlotsInit.inv true r (n-r))

def clear (f : ℕ → Event) (es : List Event) (a n : ℕ) (s t : State b) : Prop :=
  Parser.Frame s t a n ∧ ∀ j, j<n →
    t.mem (word b (a+j)) = if f j ∈ es then word b 0 else s.mem (word b (a+j))

variable {f : ℕ → Event}

theorem clears {g : Event} (U : Rules s a r n f es) (fg : f j=g) (hj : j<n+r)
    (fit : a+(n+r)<2^b) (eq : t.mem=(put s (a+j)).mem) :
    clear f [g] a (n+r) s t := by
  constructor
  · intro x hx
    rw [eq]
    exact State.write_ne _ _ (fun h => by
      have val := congrArg Fin.val h
      rw [word_exact (by omega)] at val
      omega)
  intro i hi
  simp only [eq,List.mem_singleton]
  by_cases h : f i=g
  · rw [ite_eq_left h,U.uniq _ _ hi hj (h.trans fg.symm)]
    exact State.write_eq ..
  · rw [ite_eq_right h]
    apply State.write_ne
    intro hh
    have val := congrArg Fin.val hh
    rw [word_exact (by omega),word_exact (by omega)] at val
    exact h (by rw [show i=j by omega,fg])

private theorem tests (hw : 11<2^b) (d : ℕ) (hd : d≤11) :
    Bin.eval .eq (word b (Parser.kind e)) (word b d) =
      word b (if Parser.kind e=d then 1 else 0) := by
  rw [Bin.eval,word_exact ((Parser.kind_le e).trans_lt hw),word_exact (hd.trans_lt hw)]

theorem first (H : Args s p a r n (es.length+1)) (U : Rules s a r n f (e::es))
    (fit : a+(n+r)<2^b) (hw : 11<2^b) (mfit : es.length+1<2^b)
    (D : Parser.Tape s p (e::es)) :
    ∃ t k, Exec step s k t ∧ k ≤ 16 ∧ Args t (p+2) a r n es.length ∧
      clear f [e] a (n+r) s t := by
  let v := execute pick s
  have x : v.reg 53=word b (Parser.kind e) := by
    change s.mem (s.reg 50)=_
    rw [H.src];exact D.1
  have y : v.reg 54=word b (Parser.payload e) := by
    change s.mem (Bin.eval .add (s.reg 50) (s.reg 52))=_
    rw [H.src,H.one,wAdd];exact D.2.1
  have l : v.reg 55=word b (if Parser.kind e=5 then 1 else 0) := by
    change Bin.eval .eq (v.reg 53) (word b 5)=_
    rw [x,tests hw _ (by decide)]
  have u : v.reg 56=word b (if Parser.kind e=6 then 1 else 0) := by
    change Bin.eval .eq (v.reg 53) (word b 6)=_
    rw [x,tests hw _ (by decide)]
  have V : Args v (p+2) a r n es.length := by
    refine ⟨?_,?_,H.one,H.base,H.zero,H.rest,H.row,H.lhs,H.rhs⟩
    · change Bin.eval .add (Bin.eval .add (s.reg 50) (s.reg 52)) (s.reg 52)=_
      rw [H.src,H.one,wAdd,wAdd]
    · change Bin.eval .sub (s.reg 51) (s.reg 52)=_
      rw [H.cnt,H.one,wSub mfit (by omega),Nat.add_sub_cancel]
  have start := block_exec pick s
  have h : word b 1 ≠ word b 0 := wNonzero (by omega) (by decide)
  by_cases L : Parser.kind e = 5
  · have he : e=.expose false (Parser.payload e) := by
      rcases e with _|⟨_|_,_⟩|⟨_|_,_⟩|⟨_|_,_⟩|_|(⟨_|_,_⟩|⟨_|_,_⟩) <;>
        first | rfl | simp [Parser.kind] at L
    obtain ⟨i,hi,fi,rd⟩ := U.leftHit _ (List.mem_cons.mpr (.inl he.symm))
    have nz : v.reg 55 ≠ word b 0 := by rw [l,ite_eq_left L];exact h
    let t := execute left v
    refine ⟨t,_,.seq start (.yes nz (block_exec left v)),by decide,
      ⟨V.src,V.cnt,V.one,V.base,V.zero,V.rest,V.row,V.lhs,V.rhs⟩,
      clears U (fi.trans he.symm) (by omega) fit ?_⟩
    have load : v.mem (Bin.eval .add (v.reg 178) (v.reg 54))=word b (r+i) := by
      rw [V.lhs,y,wAdd];exact rd
    change (v.write (Bin.eval .add (v.reg 58) (Bin.eval .sub
      (v.mem (Bin.eval .add (v.reg 178) (v.reg 54))) (v.reg 102))) (v.reg 59)).mem = _
    rw [load,V.row,V.base,V.zero,wSub (by omega) (by omega),Nat.add_sub_cancel_left,wAdd]
    rfl
  rw [ite_eq_right L] at l
  by_cases R : Parser.kind e = 6
  · have he : e=.expose true (Parser.payload e) := by
      rcases e with _|⟨_|_,_⟩|⟨_|_,_⟩|⟨_|_,_⟩|_|(⟨_|_,_⟩|⟨_|_,_⟩) <;>
        first | rfl | simp [Parser.kind] at R
    obtain ⟨i,hi,fi,rd⟩ := U.rightHit _ (List.mem_cons.mpr (.inl he.symm))
    have nz : v.reg 56 ≠ word b 0 := by rw [u,ite_eq_left R];exact h
    let t := execute right v
    refine ⟨t,_,.seq start (.no l (.yes nz (block_exec right v))),by decide,
      ⟨V.src,V.cnt,V.one,V.base,V.zero,V.rest,V.row,V.lhs,V.rhs⟩,
      clears U (fi.trans he.symm) (by omega) fit ?_⟩
    have load : v.mem (Bin.eval .add (v.reg 179) (v.reg 54))=word b i := by
      rw [V.rhs,y,wAdd];exact rd
    change (v.write (Bin.eval .add (v.reg 60) (v.mem
      (Bin.eval .add (v.reg 179) (v.reg 54)))) (v.reg 59)).mem = _
    rw [load,V.rest,V.zero,wAdd,Nat.add_assoc]
    rfl
  rw [ite_eq_right R] at u
  refine ⟨v,_,.seq start (.no l (.no u .skip)),by decide,V,fun _ _ => rfl,?_⟩
  intro i hi
  simp only [List.mem_singleton]
  rw [ite_eq_right]
  · rfl
  intro h
  obtain ⟨b',x',hx⟩ := U.out i hi
  rw [←h,hx] at L R
  cases b' <;> simp [Parser.kind] at L R


theorem Rules.keep {xs : List Event} (H : Rules s a r n f es)
    (sub : xs ⊆ es) (fit : a+(n+r)<2^b)
    (fr : ∀ x : Word b, x.val < a → t.mem x=s.mem x) : Rules t a r n f xs := by
  refine ⟨H.uniq,H.out,?_,?_,H.lo,H.hi,fun g c h => H.small g c (sub h)⟩
  · intro g hg
    obtain ⟨i,hi,fi,read⟩ := H.leftHit _ (sub hg)
    have := H.small _ _ (sub hg)
    have := H.lo
    exact ⟨i,hi,fi,(fr _ (by rw [word_exact (by omega)];omega)).trans read⟩
  · intro g hg
    obtain ⟨i,hi,fi,read⟩ := H.rightHit _ (sub hg)
    have := H.small _ _ (sub hg)
    have := H.hi
    exact ⟨i,hi,fi,(fr _ (by rw [word_exact (by omega)];omega)).trans read⟩

theorem all (H : Args s p a r n es.length) (U : Rules s a r n f es)
    (gap : a+(n+r)≤p) (hw : 11<2^b) (top : p+2*es.length<2^b)
    (D : Parser.Tape s p es) :
    ∃ t k, Exec (.loop 51 step) s k t ∧ k ≤ 18*es.length+1 ∧ clear f es a (n+r) s t := by
  induction es generalizing s p with
  | nil =>
    refine ⟨_,_,.stop H.cnt,le_rfl,fun _ _ => rfl,?_⟩
    simp
  | cons e es ih =>
    rw [List.length_cons] at top H ⊢
    obtain ⟨v,j,X,pay,V,F⟩ := first H U (by omega) hw (by omega) D
    have next : Parser.Tape v (p+2) es :=
      Twin.Journal.agree D.2.2 (by omega) (fun x hx _ => F.1 x (.inr (by omega)))
    obtain ⟨t,k,Y,pay',G⟩ := ih V
      (U.keep (List.subset_cons_of_subset _ (List.Subset.refl _)) (by omega)
        (fun x hx => F.1 x (.inl hx))) (by omega) (by omega) next
    have nz : s.reg 51 ≠ word b 0 := by rw [H.cnt];exact wNonzero (by omega) (by omega)
    refine ⟨t,_,.more nz X Y,by omega,fun x hx => (G.1 _ hx).trans (F.1 _ hx),?_⟩
    intro i hi
    rw [G.2 i hi,F.2 i hi]
    by_cases h : f i=e <;> by_cases k : f i∈es <;> simp [h,k]

def beginPass : List Op :=
  [.mov 50 162,.mov 51 164,.lit 52 1,.lit 59 0,.lit 58 5,.alu .add 58 90 58,
   .load 60 52,.alu .add 60 60 102,.alu .add 60 58 60]

def code (j : ℕ) :=
  Cmd.seq (block (Bank.position j)) (.seq (block beginPass) (.loop 51 step))

theorem applyTape (col : s.mem (word b 1)=word b n)
    (row : s.reg 102=word b r)
    (lhs : s.reg 178=word b (SlotsInit.inv false r n))
    (rhs : s.reg 179=word b (SlotsInit.inv true r n))
    (D : Parser.Tape s p es) (tape : s.reg 162=word b p) (todo : s.reg 164=word b es.length)
    (U : Rules s (ptr j n+5) r (n+r) f es)
    (gap : ptr j n+5+(n+r+r)≤p) (hw : 11<2^b) (top : p+2*es.length<2^b) :
    ∃ t k, Exec (code j) s k t ∧ k ≤ j+16+18*es.length ∧ clear f es (ptr j n+5) (n+r+r) s t ∧
      ∀ z : Reg, 93≤z.val → z≠185 → z≠203 → t.reg z=s.reg z := by
  let v := execute (Bank.position j) s
  obtain ⟨⟨_,base⟩,mem,regs⟩ := Bank.position_exec j (show Header s n from col)
  let w := execute beginPass v
  have a : Args w p (ptr j n+5) r (n+r) es.length := by
    have hrow : v.reg 102=word b r := (regs 102 (by decide) (by decide) (by decide) (by decide)).trans row
    have hbase : w.reg 58=word b (ptr j n+5) := by
      change Bin.eval .add (v.reg 90) (word b 5) = _
      rw [show v.reg 90=_ from base,wAdd]
    refine ⟨(regs 162 (by decide) (by decide) (by decide) (by decide)).trans tape,
      (regs 164 (by decide) (by decide) (by decide) (by decide)).trans todo,
      rfl,hbase,rfl,?_,hrow,?_,?_⟩
    · change Bin.eval .add (w.reg 58) (Bin.eval .add (v.mem (word b 1)) (v.reg 102))=_
      rw [hbase,hrow,show v.mem = _ from mem,col,wAdd,wAdd]
    · rw [Nat.add_sub_cancel]
      exact (regs 178 (by decide) (by decide) (by decide) (by decide)).trans lhs
    · rw [Nat.add_sub_cancel]
      exact (regs 179 (by decide) (by decide) (by decide) (by decide)).trans rhs
  have same : w.mem=s.mem := mem
  obtain ⟨t,k,run,pay,fr,out⟩ := all a (U.keep (List.Subset.refl _) (by omega)
    (fun x _ => congrFun same x)) gap hw top
    (Twin.Journal.agree D top (fun x _ _ => congrFun same x))
  have main := Exec.seq (block_exec beginPass v) run
  refine ⟨_,_,.seq (block_exec _ s) main,?_,⟨fun x hx => (fr x hx).trans (congrFun same x),
    fun i hi => by rw [out i hi,same]⟩,?_⟩
  · simp only [Bank.position,List.length_append,WMI.Cost.AspectGate.power_length,
      show Bank.move.length=4 from rfl,List.length_cons,List.length_nil,show beginPass.length=9 from rfl]
    omega
  intro z hz h₀ h₁
  have nz (j : Reg) (hj : j.val<93) : z ≠ j := fun h => by subst z;omega
  have P : Move.Preserves (.seq (block beginPass) (.loop 51 step)) z := by
    simp only [Move.Preserves,beginPass,step,pick,act,left,right,block,ne_eq]
    repeat' first | constructor | exact nz _ (by decide)
  exact (Move.Preserves.value main P).trans (regs z
    (nz _ (by decide)) (nz _ (by decide)) h₀ h₁)

end WMI.PivotCache.Rebase.Mark
