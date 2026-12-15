import WMI.GXDictInsert
import WMI.SearchCutoffFromRank
import WMI.PivotPermuteIndex

/-! Actual rank-sized sorting at a Step boundary. Keep the old logical
basis in its resident order. Sort a separate tape by descending priority
and ascending permanent tag, retaining the logical old row in low bits. -/
namespace WMI.StepTranspose.BasisOrder
open WMI.RAM WMI.Packed WMI.Packed.Walk
open WMI.GX.Net.Physical.Book.Link.Build
variable {b r f a p R W i m : ℕ} {s t : State b}

def key (R W tier tag slot : ℕ) := W*((R-1-tier)*R+tag)+slot

def pull : List Op :=
  [.load 82 76,.lit 83 8,.alu .mul 83 82 83,.alu .add 83 79 83,.load 83 83,
   .alu .sub 12 80 83,.alu .mul 12 12 81,.alu .add 12 12 82,
   .alu .mul 12 12 85,.alu .add 12 12 77]
def bump : List Op := [.alu .add 76 76 13,.alu .add 77 77 13,.alu .sub 78 78 13]
def step : Cmd := .seq (block pull) (.seq ins (block bump))
def scan : Cmd := .loop 78 step

def boot : List Op := [.lit 11 0,.lit 13 1,.lit 14 0,.lit 77 0]
def sort : Cmd := .seq (block boot) scan
def fee (r : ℕ) := 5+(17*r+15)*r

structure Static (s : State b) (a p R W : ℕ) : Prop where
  keys : s.reg 79=word b a
  cap : s.reg 80=word b (R-1)
  radix : s.reg 81=word b R
  low : s.reg 85=word b W
  dst : s.reg 10=word b p

structure Cursor (s : State b) (f a p R W i m : ℕ) : Prop where
  static : Static s a p R W
  cursor : s.reg 76=word b (f+i)
  index : s.reg 77=word b i
  remains : s.reg 78=word b m
  length : s.reg 11=word b i
  one : s.reg 13=word b 1
  zero : s.reg 14=word b 0

structure Input (s : State b) (f a : ℕ) (tag tier : Fin r → ℕ) : Prop where
  tags : ∀ j, s.mem (word b (f+j.val))=word b (tag j)
  ranks : ∀ j, s.mem (word b (a+8*tag j))=word b (tier j)

/-- The key tape base is biased to the actual priority field, offset
1 (left) or 5 (right) of the paired normalized key. -/
structure Room (b f a p R W r : ℕ) (tag tier : Fin r → ℕ) : Prop where
  fwd : f+r≤p
  ranks : ∀ j, a+8*tag j<p
  dst : p+r<2^b
  bits : R<2^b
  size : r≤W
  radix : 0<W
  product : W*R*R≤2^b
  tag : ∀ j, tag j<R
  tier : ∀ j, tier j<R

theorem slotCode {tier tag slot : ℕ} (hr : slot<W) :
    key R W tier tag slot % W=slot := by
  unfold key
  rw [Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hr

theorem keyFit {tier tag slot : ℕ} (ht : tier<R) (hg : tag<R) (hs : slot<W)
    (hfit : W*R*R≤2^b) : key R W tier tag slot<2^b := by
  have hr : R-1-tier<R := by omega
  have a := Nat.mul_le_mul_right R (show R-1-tier+1≤R by omega)
  rw [Nat.succ_mul] at a
  have h₀ : (R-1-tier)*R+tag<R*R := by omega
  have h₁ := Nat.mul_le_mul_left W (Nat.succ_le_of_lt h₀)
  rw [Nat.mul_succ] at h₁
  rw [show W*R*R=W*(R*R) by ring] at hfit
  unfold key
  omega

private theorem ins_saves (z : Reg) (h : z.val<11 ∨ 19<z.val ∨ z=13 ∨ z=14) :
    Rows.saves z ins=true := by
  have hn (x : Reg) (hx : (11≤x.val∧x.val≤19)∧x≠13∧x≠14) : z≠x := by
    intro E;subst x
    rcases h with h|h|rfl|rfl
    · omega
    · omega
    · exact hx.2.1 rfl
    · exact hx.2.2 rfl
  simp [ins,beginIns,insertOne,peek,pass,swap,advance,push,block,Rows.saves,Rows.silent,
    hn 11 (by decide),hn 12 (by decide),hn 15 (by decide),hn 16 (by decide),
    hn 17 (by decide),hn 18 (by decide),hn 19 (by decide)]

theorem step_saves (z : Reg) (hz : 85<z.val) : Rows.saves z step=true := by
  have ne (j : Reg) (hj : j.val≤85) : z≠j := by intro E;subst j;omega
  simp [step,pull,bump,block,Rows.saves,Rows.silent,ins_saves z (.inr (.inl (by omega))),
    ne 12 (by decide),ne 82 (by decide),ne 83 (by decide),
    ne 76 (by decide),ne 77 (by decide),ne 78 (by decide)]

theorem sort_saves (z : Reg) (hz : 85<z.val) : Rows.saves z sort=true := by
  have ne (j : Reg) (hj : j.val≤85) : z≠j := by intro E;subst j;omega
  simp [sort,boot,scan,block,Rows.saves,Rows.silent,step_saves z hz,
    ne 11 (by decide),ne 13 (by decide),ne 14 (by decide),ne 77 (by decide)]

def K (R W : ℕ) (tag tier : Fin r → ℕ) (j : Fin r) := key R W (tier j) (tag j) j.val

theorem K_injective (tag tier : Fin r → ℕ) (h : r≤W) :
    Function.Injective (K R W tag tier) := by
  intro j c E
  apply Fin.ext
  have eq := congrArg (· % W) E
  unfold K at eq
  rw [slotCode (j.isLt.trans_le h),slotCode (c.isLt.trans_le h)] at eq
  exact eq

theorem Input.before {tag tier : Fin r → ℕ} (D : Input s f a tag tier) (A : Room b f a p R W r tag tier)
    {sz : ℕ} (H : Frame s t p sz) : Input t f a tag tier := by
  have hf := A.dst
  constructor <;> intro j
  · have hl := A.fwd
    have hj := j.isLt
    rw [H _ (.inl (by rw [word_exact (by omega)];omega))]
    exact D.tags j
  · have hr := A.ranks j
    rw [H _ (.inl (by rw [word_exact (by omega)];omega))]
    exact D.ranks j

theorem pull_exec {tag tier : Fin r → ℕ} (A : Cursor s f a p R W i (m+1))
    (D : Input s f a tag tier) (F : Room b f a p R W r tag tier) (j : Fin r) (ij : i=j.val) :
    let u := execute pull s
    Request u p i (K R W tag tier j) ∧ u.mem=s.mem := by
  intro u
  have x : u.reg 82=word b (tag j) := by
    change s.mem (s.reg 76)=_
    rw [A.cursor,ij,D.tags j]
  have y : u.reg 83=word b (tier j) := by
    change s.mem (Bin.eval .add (s.reg 79) (Bin.eval .mul (s.mem (s.reg 76)) (word b 8)))=_
    rw [A.static.keys,A.cursor,ij,D.tags j,wMul,wAdd,Nat.mul_comm (tag j) 8,D.ranks j]
  refine ⟨⟨A.static.dst,A.length,?_,A.one,A.zero⟩,rfl⟩
  change Bin.eval .add (Bin.eval .mul
    (Bin.eval .add (Bin.eval .mul (Bin.eval .sub (s.reg 80) (u.reg 83)) (s.reg 81)) (u.reg 82))
    (s.reg 85)) (s.reg 77)=_
  rw [A.static.cap,y,wSub (by have := F.bits;omega) (by have := F.tier j;omega),
    x,A.static.radix,A.static.low,A.index,wMul,wAdd,wMul,wAdd,ij]
  unfold K key
  congr 1
  ring

private theorem slide_grows (x : ℕ) (xs : List ℕ) (h : x∉xs) (p : xs.Pairwise (·<·)) :
    (slide x xs).length=xs.length+1 := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    have hxy : x≠y := fun e => h (by simp [e])
    obtain ⟨top,rest⟩ := List.pairwise_cons.mp p
    rw [slide,ite_eq_right hxy,List.length_cons,List.length_cons,ih _ _ rest]
    intro hm
    rcases lt_or_gt_of_ne hxy with l|l
    · rw [max_eq_right l.le] at hm
      exact (lt_irrefl y) (top y hm)
    · rw [max_eq_left l.le] at hm
      exact h (by simp [hm])

def Processed (g : Fin r → ℕ) (i : ℕ) (xs : List ℕ) : Prop :=
  xs.length = i ∧ xs.Pairwise (· < ·) ∧ (∀ z, z ∈ xs ↔ ∃ j : Fin r, j.val < i ∧ g j = z)

theorem Processed.start (g : Fin r → ℕ) : Processed g 0 [] :=
  ⟨rfl,.nil,fun _ => by simp⟩

theorem Processed.next {g : Fin r → ℕ} {xs : List ℕ}
    (A : Processed g i xs) (H : Function.Injective g) (j : Fin r) (eq : j.val=i) :
    Processed g (i+1) (slide (g j) xs) := by
  have fresh : g j∉xs := by
    intro h
    obtain ⟨k,kl,ke⟩ := (A.2.2 _).mp h
    have E := H ke
    subst k
    omega
  refine ⟨(slide_grows _ xs fresh A.2.1).trans (congrArg (·+1) A.1),
    slide_sort _ A.2.1,?_⟩
  intro z
  rw [slide_mem,A.2.2]
  constructor
  · rintro (E|⟨k,hk,nk⟩)
    · exact ⟨j,by omega,E.symm⟩
    · exact ⟨k,by omega,nk⟩
  · rintro ⟨k,hk,Hk⟩
    by_cases kl : k.val < i
    · exact .inr ⟨k,kl,Hk⟩
    · have E : k=j := Fin.ext (by omega)
      subst k
      exact .inl Hk.symm

theorem one {tag tier : Fin r → ℕ} {xs : List ℕ}
    (A : Cursor s f a p R W i (m+1)) (D : Input s f a tag tier)
    (F : Room b f a p R W r tag tier) (Q : Processed (K R W tag tier) i xs)
    (data : Words s p xs) (hr : i+(m+1)=r) :
    ∃ t k, Exec step s k t ∧ k≤17*r+13 ∧ Cursor t f a p R W (i+1) m ∧
      Processed (K R W tag tier) (i+1) (slide (K R W tag tier ⟨i,by omega⟩) xs) ∧
      Words t p (slide (K R W tag tier ⟨i,by omega⟩) xs) ∧ Frame s t p r := by
  let j : Fin r := ⟨i,by omega⟩
  let u := execute pull s
  obtain ⟨h,um⟩ := pull_exec A D F j rfl
  have dst := F.dst
  have fwd := F.fwd
  have hk : K R W tag tier j<2^b := keyFit (F.tier j) (F.tag j) (j.isLt.trans_le F.size) F.product
  have req : Request u p xs.length (K R W tag tier j) := by rw [Q.1]; exact h
  obtain ⟨v,k,hv,kc,len,words,mem⟩ := insertKey req
    (show Words u p xs from data) (by rw [Q.1];omega) hk
  let t := execute bump v
  have new := Q.next (K_injective tag tier F.size) j rfl
  have ks (z : Reg) (hz : z.val<11 ∨ 19<z.val ∨ z=13 ∨ z=14) :
      v.reg z=u.reg z := Rows.saved hv z (ins_saves z hz)
  have st : Static t a p R W := by
    refine ⟨(ks 79 (by decide)).trans A.static.keys,(ks 80 (by decide)).trans A.static.cap,
      (ks 81 (by decide)).trans A.static.radix,(ks 85 (by decide)).trans A.static.low,
      (ks 10 (by decide)).trans A.static.dst⟩
  have w1 := (ks 13 (by decide)).trans A.one
  refine ⟨t,_,.seq (block_exec _ _) (.seq hv (block_exec _ _)),?_,
    ⟨st,?_,?_,?_,?_,w1,(ks 14 (by decide)).trans A.zero⟩,new,words,?_⟩
  · change 10+(k+3)≤17*r+13
    have bound := Nat.mul_le_mul_left 17 (show xs.length+1≤r by rw [Q.1];omega)
    omega
  · change Bin.eval .add (v.reg 76) (v.reg 13)=_
    rw [(ks 76 (by decide)).trans A.cursor,w1,wAdd,Nat.add_assoc]
  · change Bin.eval .add (v.reg 77) (v.reg 13)=_
    rw [(ks 77 (by decide)).trans A.index,w1,wAdd]
  · change Bin.eval .sub (v.reg 78) (v.reg 13)=_
    rw [(ks 78 (by decide)).trans A.remains,w1,wSub (by omega : m+1<2^b) (by omega)]
    rfl
  · rw [new.1] at len
    exact len
  · intro z hz
    exact mem z (by rw [Q.1];omega)

theorem scan_exec {tag tier : Fin r → ℕ} {xs : List ℕ}
    (A : Cursor s f a p R W i m) (D : Input s f a tag tier)
    (F : Room b f a p R W r tag tier) (Q : Processed (K R W tag tier) i xs)
    (data : Words s p xs) (hr : i+m=r) :
    ∃ t k result, Exec scan s k t ∧ k≤1+(17*r+15)*m ∧
      Processed (K R W tag tier) r result ∧ Words t p result ∧ Frame s t p r := by
  induction m generalizing s i xs with
  | zero =>
    have eq : i=r := by omega
    exact ⟨s,1,xs,.stop A.remains,by simp,eq ▸ Q,data,fun _ _=>rfl⟩
  | succ m ih =>
    obtain ⟨u,k,go,hk,Cu,Qu,Du,fr⟩ := one A D F Q data hr
    obtain ⟨t,j,res,run,hj,Q',DU,fr'⟩ := ih Cu (D.before F fr) Qu Du (by omega)
    have nz : s.reg 78≠word b 0 :=
      A.remains ▸ wNonzero (by have := F.dst;omega) (by omega)
    refine ⟨t,_,res,.more nz go run,?_,Q',DU,fun z hz => (fr' z hz).trans (fr z hz)⟩
    rw [Nat.mul_succ]
    omega

theorem sort_exec {tag tier : Fin r → ℕ} (A : Static s a p R W)
    (src : s.reg 76=word b f) (rows : s.reg 78=word b r)
    (D : Input s f a tag tier) (F : Room b f a p R W r tag tier) :
    ∃ t ticks res, Exec sort s ticks t ∧ ticks≤fee r ∧
      Processed (K R W tag tier) r res ∧ Words t p res ∧ Frame s t p r := by
  let u := execute boot s
  have C : Cursor u f a p R W 0 r := ⟨⟨A.keys,A.cap,A.radix,A.low,A.dst⟩,src,rfl,rows,rfl,rfl,rfl⟩
  have du : Input u f a tag tier := ⟨fun j => D.tags j,fun j => D.ranks j⟩
  obtain ⟨t,k,ys,h,hk,Q,Z,fr⟩ := scan_exec C du F
    (Processed.start _) (Words.nil _ _) (Nat.zero_add r)
  refine ⟨t,_,ys,.seq (block_exec _ _) h,?_,Q,Z,fr⟩
  change 4+k≤fee r
  unfold fee
  omega

end WMI.StepTranspose.BasisOrder
