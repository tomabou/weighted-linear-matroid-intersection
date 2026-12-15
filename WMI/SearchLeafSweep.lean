import WMI.SearchLeafNative

/-! # Linear native predecessor-mode sweep through all sorted endpoint IDs
The Cursor partition is maintained through the sweep. The number of
advanced separators telescopes. No list is constructed by the machine:
lists below describe the live native tapes and output field semantics. -/
namespace WMI.Search.LeafCursor.Native
open WMI.RAM
variable {b d e m p a u N : ℕ} {s t : State b}

def scan : Cmd := .loop 61 step

def Input (s : State b) (d e a : ℕ) (pts : List Point) :=
  ∀ j : Fin pts.length, Image s (d+j.val) e a pts[j]

def OffAt (m p : ℕ) (x : Point) (a : Word b) :=
  ∀ o : ℕ, o=15 ∨ o=17 ∨ o=27 ∨ o=29 →
    a.val≠m+32*x.tag+o+x.side.toNat ∧ a.val≠p+32*x.tag+o+x.side.toNat

def FinalFrame (s t : State b) (m p : ℕ) (pts : List Point) :=
  ∀ a : Word b, (∀ x∈pts, OffAt m p x a) → t.mem a=s.mem a

def Correct (s : State b) (m p : ℕ) (breaks : List ℕ) (pts : List Point) :=
  ∀ x∈pts, ∃ c, (c∈breaks ∨ c=0) ∧ c≤x.rank ∧
    (∀ y∈breaks, y≤x.rank → y≤c) ∧
    ModeRAM.Out s x.side (m+32*x.tag) (p+32*x.tag) x.rank
      (ModeRAM.target x.side x.mate c x.other)

structure Space (b d e a m p u N : ℕ) (pts : List Point) (xs : List ℕ) : Prop where
  bwide : 1<b
  fields : p+32*N≤2^b
  apart : m+32*N≤p
  sortedLow : d+pts.length≤m
  dataLow : e+4*(2*N)≤m
  mateLow : a+2*N≤m
  cutLow : u+2*xs.length≤m
  points : ∀ x∈pts, x.tag<N ∧ x.rank<2^b ∧ x.other<2^b
  size : pts.length<2^b
  cutSize : xs.length<2^b

private theorem last_upper {ls : List ℕ} (h : ls.Pairwise (·≤·)) :
    ∀ z∈ls, z≤ls.getLastD 0 := by
  induction ls with
  | nil => simp
  | cons x ls ih =>
    have H := List.pairwise_cons.mp h
    intro z hz
    rw [List.getLastD_cons]
    by_cases emp : ls=[]
    · subst ls
      simpa using (List.mem_singleton.mp hz).le
    · have Lm : ls.getLastD x∈ls := by
        cases ls with
        | nil => exact (emp rfl).elim
        | cons a bs =>
          rw [List.getLastD_cons]
          exact List.getLastD_mem_cons
      rcases List.mem_cons.mp hz with rfl|hn
      · exact H.1 _ Lm
      · have eq : ls.getLastD x=ls.getLastD 0 := by cases ls <;> first | contradiction | rw [List.getLastD_cons,List.getLastD_cons]
        rw [eq]
        exact ih H.2 _ hn

private theorem last_spec {ls : List ℕ} (h : ∀ z∈ls, z≤k) :
    (ls.getLastD 0∈ls ∨ ls.getLastD 0=0) ∧ ls.getLastD 0≤k := by
  cases ls with
  | nil => exact ⟨.inr rfl,Nat.zero_le _⟩
  | cons a as =>
    rw [List.getLastD_cons]
    exact ⟨.inl List.getLastD_mem_cons,h _ List.getLastD_mem_cons⟩

private theorem last_join (seen pass : List ℕ) :
    (seen++pass).getLastD 0=pass.getLastD (seen.getLastD 0) := by
  induction seen with
  | nil => rfl
  | cons y ys ih =>
    cases pass with
    | nil => simp
    | cons z zs =>
      have E (l : List ℕ) (u v : ℕ) (h : l≠[]) : l.getLastD u=l.getLastD v := by
        cases l with
        | nil => contradiction
        | cons w ws => rw [List.getLastD_cons,List.getLastD_cons]
      rw [List.cons_append,List.getLastD_cons,List.getLastD_cons,
        E _ y 0 (by simp),ih,List.getLastD_cons]

private theorem low_off (base : m≤p) (x : Point) (z : Word b) (h : z.val<m) :
    OffAt m p x z := by intro a _;constructor <;> omega

private theorem other_off {x y : Point} (apart : m+32*N≤p)
    (hx : x.tag<N) (hy : y.tag<N) (neq : x.idx≠y.idx)
    (pw : p+32*N≤2^b) (offset : ℕ)
    (o : offset=15 ∨ offset=17 ∨ offset=27 ∨ offset=29) :
    OffAt m p y (word b (m+32*x.tag+offset+x.side.toNat)) ∧
      OffAt m p y (word b (p+32*x.tag+offset+x.side.toNat)) := by
  have xs : x.side.toNat≤1 := by cases x.side <;> decide
  have ys : y.side.toNat≤1 := by cases y.side <;> decide
  have W {f : ℕ} {l : ℕ} (ok : l=15 ∨ l=17 ∨ l=27 ∨ l=29) :
      f+32*x.tag+offset+x.side.toNat≠f+32*y.tag+l+y.side.toNat := by
    intro eq
    have n : x.tag=y.tag := by omega
    rcases o with rfl|rfl|rfl|rfl <;> rcases ok with rfl|rfl|rfl|rfl <;>
      apply neq <;> unfold Point.idx <;> omega
  constructor <;>
    intro l ok <;>
    rw [word_exact (by omega)] <;>
    exact ⟨by first | apply W ok | omega, by first | apply W ok | omega⟩

private theorem carry {x : Point} {xs : List Point} {c : ℕ}
    (F : FinalFrame s t m p xs)
    (O : ModeRAM.Out s x.side (m+32*x.tag) (p+32*x.tag) x.rank
      (ModeRAM.target x.side x.mate c x.other))
    (room : ∀ y∈xs, y.tag<N ∧ x.idx≠y.idx) (hx : x.tag<N)
    (apart : m+32*N≤p) (pw : p+32*N≤2^b) :
    ModeRAM.Out t x.side (m+32*x.tag) (p+32*x.tag) x.rank
      (ModeRAM.target x.side x.mate c x.other) := by
  have M (o : ℕ) (h : o=15 ∨ o=17 ∨ o=27 ∨ o=29) :
      t.mem (word b (m+32*x.tag+o+x.side.toNat))=s.mem (word b (m+32*x.tag+o+x.side.toNat)) := by
    apply F
    intro y hy
    exact (other_off apart hx (room y hy).1 (room y hy).2 pw o h).1
  have P (o : ℕ) (h : o=15 ∨ o=17 ∨ o=27 ∨ o=29) :
      t.mem (word b (p+32*x.tag+o+x.side.toNat))=s.mem (word b (p+32*x.tag+o+x.side.toNat)) := by
    apply F
    intro y hy
    exact (other_off apart hx (room y hy).1 (room y hy).2 pw o h).2
  unfold ModeRAM.Out
  rw [M 15 (by decide),M 17 (by decide),M 27 (by decide),M 29 (by decide),
    P 15 (by decide),P 17 (by decide),P 27 (by decide),P 29 (by decide)]
  exact O

theorem sweep {pts : List Point} {seen xs : List ℕ}
    (S : Stream s d pts.length e m p a) (I : Input s d e a pts)
    (A : Round s u xs (seen.getLastD 0)) (T : Tape s u xs) (R : Space b d e a m p u N pts xs)
    (ord : (seen++xs).Pairwise (·≤·)) (age : ∀ x∈pts, ∀ y∈seen, y≤x.rank)
    (ordered : pts.Pairwise (fun x y => x.rank≤y.rank)) (unique : pts.Pairwise (fun x y => x.idx≠y.idx)) :
    ∃ t tick, Exec scan s tick t ∧ tick≤1+76*pts.length+9*xs.length ∧
      Correct t m p (seen++xs) pts ∧ FinalFrame s t m p pts := by
  induction pts generalizing s d u seen xs with
  | nil => exact ⟨s,1,.stop S.left,by omega,by intro x h;exact (List.not_mem_nil h).elim,fun _ _=>rfl⟩
  | cons x pts ih =>
    have ht := R.points x (List.mem_cons_self)
    have tagSide : x.side.toNat≤1 := by cases x.side <;> decide
    have lowM : m≤p := by have := R.apart;omega
    have pw := R.fields
    have sep := R.apart
    have lkey := R.dataLow
    have lmt := R.mateLow
    have lex := R.cutLow
    have lid := R.sortedLow
    have hidx : x.idx<2*N := by unfold Point.idx;omega
    have xf : x.idx<2^b := by omega
    have upM : m+32*x.tag+32≤p := by omega
    have hx : Image s d e a x := by simpa using I 0
    have bfit : seen.getLastD 0<2^b := ((last_spec (age x (List.mem_cons_self))).2).trans_lt ht.2.1
    obtain ⟨v,k,pass,rest,sp,go,bill,passed,restGt,V,Vround,Q,fr⟩ :=
      next S hx A T (List.pairwise_append.mp ord).2.1 R.size xf R.bwide R.cutSize bfit ht.2.1 ht.2.2
        (by omega) (by omega) (.inl (by omega))
    have BV (z : Word b) (h : z.val<m) : v.mem z=s.mem z := fr z (low_off lowM x z h)
    have sz : xs.length=pass.length+rest.length := by rw [sp,List.length_append]
    let prev := seen++pass
    have V' : Round v (u+2*pass.length) rest (prev.getLastD 0) := by
      rw [last_join]
      exact Vround
    have Rs : Space b (d+1) e a m p (u+2*pass.length) N pts rest :=
      ⟨R.bwide,R.fields,R.apart,by rw [List.length_cons] at lid;omega,R.dataLow,R.mateLow,
        by omega,fun y hy=>R.points y (List.mem_cons_of_mem _ hy),by have := R.size;rw [List.length_cons] at this;omega,
        by have := R.cutSize;omega⟩
    have TT : Tape v (u+2*pass.length) rest := by
      intro j
      have h := j.isLt
      have va : pass.length+j.val < xs.length := by omega
      let k : Fin xs.length := ⟨pass.length+j.val,va⟩
      have mem := (T k).2
      have eq : xs[k]=rest[j] := by
        change xs[pass.length+j.val]=rest[j.val]
        have O : xs[pass.length+j.val]?=rest[j.val]? := by
          rw [sp,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
        rw [List.getElem?_eq_getElem va,List.getElem?_eq_getElem j.isLt] at O
        exact Option.some.inj O
      refine ⟨by rw [←eq];exact (T k).1,?_⟩
      have adr : (u+2*pass.length)+2*j.val=u+2*k.val := by dsimp [k];omega
      rw [adr,BV _ (by rw [word_exact (by dsimp [k];omega)];dsimp [k];omega),mem,eq]
    have II : Input v (d+1) e a pts := by
      intro j
      have y : Image s (d+j.succ.val) e a pts[j] := I j.succ
      have jh := j.isLt
      have pt := R.points pts[j] (List.mem_cons_of_mem _ (List.mem_of_getElem (i:=j.val) rfl))
      have sj : pts[j].side.toNat≤1 := by cases pts[j].side <;> decide
      have sj' : (!pts[j].side).toNat≤1 := by cases pts[j].side <;> decide
      refine ⟨?_,?_,?_,?_⟩
      · rw [show d+1+j.val=d+j.succ.val by rw [Fin.val_succ];omega,
          BV _ (by rw [Fin.val_succ,word_exact (by rw [List.length_cons] at lid;omega)];rw [List.length_cons] at lid;omega)]
        exact y.idx
      · rw [BV _ (by unfold Point.idx;rw [word_exact (by omega)];omega)]
        exact y.tier
      · rw [BV _ (by unfold Point.alt;rw [word_exact (by omega)];omega)]
        exact y.opposite
      · rw [BV _ (by unfold Point.idx;rw [word_exact (by omega)];omega)]
        exact y.mate
    have saved : seen++xs=prev++rest := by simp [sp,prev,List.append_assoc]
    have inOld y (hy : y∈prev) : y∈seen++xs := by rw [saved];exact List.mem_append_left _ hy
    have prevLe (y : ℕ) (hy : y∈prev) : y≤x.rank := by
      rcases List.mem_append.mp hy with h|h
      · exact age x (List.mem_cons_self) y h
      · exact passed y h
    have age' (z : Point) (hz : z∈pts) (y : ℕ) (hy : y∈prev) : y≤z.rank :=
      (prevLe y hy).trans ((List.pairwise_cons.mp ordered).1 z hz)
    obtain ⟨t,tick,done,pay,all,frame⟩ :=
      ih V II V' TT Rs (saved ▸ ord) age' (List.pairwise_cons.mp ordered).2 (List.pairwise_cons.mp unique).2
    have nz : s.reg 61≠word b 0 := S.left ▸ WMI.Packed.Walk.wNonzero R.size (Nat.succ_pos _)
    refine ⟨t,1+k+1+tick,.more nz go done,?_,?_,?_⟩
    · rw [List.length_cons]
      omega
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · have last := last_spec prevLe
        have ordPrev := (List.pairwise_append.mp (saved ▸ ord)).1
        refine ⟨prev.getLastD 0,last.1.imp_left (inOld _),last.2,?_,?_⟩
        · intro z hz before
          rw [saved] at hz
          rcases List.mem_append.mp hz with h|h
          · exact last_upper ordPrev z h
          · exact (not_lt_of_ge before (restGt z h)).elim
        · apply carry frame (c:=prev.getLastD 0) (by rw [last_join];exact Q)
            (fun y hy => ⟨(R.points y (List.mem_cons_of_mem _ hy)).1,
              (List.pairwise_cons.mp unique).1 y hy⟩) ht.1 sep pw
      · rw [saved]
        exact all y h
    · exact fun z off => (frame z (fun y yy => off y (List.mem_cons_of_mem _ yy))).trans
        (fr z (off x (List.mem_cons_self)))

theorem start {pts : List Point} {xs : List ℕ}
    (S : Stream s d pts.length e m p a) (I : Input s d e a pts)
    (A : Round s u xs 0) (T : Tape s u xs) (R : Space b d e a m p u N pts xs)
    (ord : xs.Pairwise (·≤·)) (ordered : pts.Pairwise (fun x y => x.rank≤y.rank))
    (unique : pts.Pairwise (fun x y => x.idx≠y.idx)) :
    ∃ t tick, Exec scan s tick t ∧ tick≤1+76*pts.length+9*xs.length ∧
      Correct t m p xs pts ∧ FinalFrame s t m p pts :=
  sweep (seen:=[]) S I A T R ord (by simp) ordered unique

end WMI.Search.LeafCursor.Native
