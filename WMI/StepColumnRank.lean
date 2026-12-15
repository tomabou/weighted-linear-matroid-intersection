import WMI.StepBasisResident

/-! Load actual normalized priorities for one orientation into a
native radix arena, complemented so that the stable radix presents
descending rank and preserves ascending permanent tags on ties. -/
namespace WMI.StepTranspose.ColumnRank
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache
open WMI.GX.Net.Physical.Book.Link
open WMI.Cost.Radix
variable {b a p u v n i T : ℕ} {s t : State b}

def openKeys : List Op :=
  [.mov 63 240,.mov 64 241,.mov 65 132,.mov 66 135,.lit 67 0,
   .lit 68 1,.lit 69 8,.alu .add 72 241 241]

def copy : List Op :=
  [.load 70 63,.alu .sub 70 72 70,.store 65 67,.store 66 70,
   .alu .add 63 63 69,.alu .sub 64 64 68,.alu .add 65 65 68,
   .alu .add 66 66 68,.alu .add 67 67 68]

def scan : Cmd := .loop 64 (block copy)
def stage : Cmd := .seq (block openKeys) scan
def order : Cmd := .seq (.seq Rank.initCode stage) (schedule 8)

structure Args (s : State b) (a p u n i T : ℕ) : Prop where
  input : s.reg 63=word b a
  count : s.reg 64=word b n
  out : s.reg 65=word b p
  keys : s.reg 66=word b u
  index : s.reg 67=word b i
  one : s.reg 68=word b 1
  eight : s.reg 69=word b 8
  cap : s.reg 72=word b T

def Input (s : State b) (a T : ℕ) (xs : List ℕ) : Prop :=
  ∀ j : Fin xs.length, xs[j]≤T ∧ s.mem (word b (a+8*j.val))=word b xs[j]

def Fields (s : State b) (p u i T : ℕ) (xs : List ℕ) : Prop :=
  ∀ j : Fin xs.length, s.mem (word b (p+j.val))=word b (i+j.val) ∧
    s.mem (word b (u+j.val))=word b (T-xs[j])

theorem step (A : Args s a p u (n+1) i T) (hc : n+1<2^b)
    (hT : T<2^b) {x : ℕ} (hx : x≤T) (read : s.mem (word b a)=word b x) :
    let t := execute copy s
    Args t (a+8) (p+1) (u+1) n (i+1) T ∧
      t.mem=((s.write (word b p) (word b i)).write (word b u) (word b (T-x))).mem := by
  intro t
  refine ⟨⟨?_,?_,?_,?_,?_,A.one,A.eight,A.cap⟩,?_⟩
  · change Bin.eval .add (s.reg 63) (s.reg 69)=_
    rw [A.input,A.eight,wAdd]
  · change Bin.eval .sub (s.reg 64) (s.reg 68)=_
    rw [A.count,A.one,wSub hc (by omega)]
    rfl
  · change Bin.eval .add (s.reg 65) (s.reg 68)=_
    rw [A.out,A.one,wAdd]
  · change Bin.eval .add (s.reg 66) (s.reg 68)=_
    rw [A.keys,A.one,wAdd]
  · change Bin.eval .add (s.reg 67) (s.reg 68)=_
    rw [A.index,A.one,wAdd]
  · change ((s.write (s.reg 65) (s.reg 67)).write (s.reg 66)
      (Bin.eval .sub (s.reg 72) (s.mem (s.reg 63)))).mem=_
    rw [A.out,A.index,A.keys,A.cap,A.input,read,wSub hT hx]

theorem read_all {xs : List ℕ} (A : Args s a p u xs.length i T)
    (D : Input s a T xs) (low : a+8*xs.length≤p) (sep : p+xs.length≤u)
    (fit : u+xs.length<2^b) (hT : T<2^b) :
    ∃ t, Exec scan s (1+11*xs.length) t ∧ Fields t p u i T xs ∧
      Rank.Outside s t p u xs.length := by
  induction xs generalizing a p u i s with
  | nil => exact ⟨s,.stop A.count,fun j=>j.elim0,fun _ _ _=>rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at A low sep fit ⊢
    let v := execute copy s
    have h := D 0
    have hx : x≤T := h.1
    have ax : s.mem (word b a)=word b x := by simpa using h.2
    obtain ⟨Cv,mem⟩ := step A (by omega) hT hx ax
    have same (z : Word b) (l : z.val≠p) (r : z.val≠u) : v.mem z=s.mem z := by
      change (execute copy s).mem z=_
      rw [mem,State.write_ne,State.write_ne]
      · intro E;rw [E,word_exact (by omega)] at l;contradiction
      · intro E;rw [E,word_exact (by omega)] at r;contradiction
    have tail : Input v (a+8) T xs := by
      intro j
      have jh := j.isLt
      have d := D j.succ
      refine ⟨d.1,?_⟩
      have id : a+8+j.val*8=a+8*j.succ.val := by rw [Fin.val_succ,Nat.mul_add];ring
      have it : a+8+8*j.val<p := by
        have sz := Nat.mul_le_mul_left 8 (show j.val+1≤xs.length by omega)
        rw [Nat.mul_succ] at sz low
        omega
      rw [same _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega),
        show a+8+8*j.val=a+8*j.succ.val by rw [←id,Nat.mul_comm j.val 8]]
      exact d.2
    obtain ⟨t,ht,out,fr⟩ := ih Cv tail (by rw [Nat.mul_succ] at low;omega) (by omega) (by omega)
    have nz : s.reg 64≠word b 0 := A.count ▸ wNonzero (by omega) (by omega)
    rw [show 1+11*(xs.length+1)=1+9+1+(1+11*xs.length) by omega]
    refine ⟨t,.more nz (block_exec _ _) ht,?_,?_⟩
    · intro j
      refine Fin.cases ?_ (fun f => ?_) j
      · change t.mem (word b p)=word b i ∧ t.mem (word b u)=word b (T-x)
        have mem' : v.mem=((s.write (word b p) (word b i)).write (word b u) (word b (T-x))).mem := mem
        have neq : word b p≠word b u := by
          intro E;have EE := congrArg Fin.val E
          rw [word_exact (by omega),word_exact (by omega)] at EE
          omega
        rw [fr _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega),
          fr _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega),
          mem',State.write_ne _ _ neq,State.write_eq,State.write_eq]
        exact ⟨rfl,rfl⟩
      · change t.mem (word b (p+(f.val+1)))=word b (i+(f.val+1)) ∧
          t.mem (word b (u+(f.val+1)))=word b (T-xs[f.val])
        have H := out f
        change t.mem (word b (p+1+f.val))=word b (i+1+f.val) ∧
          t.mem (word b (u+1+f.val))=word b (T-xs[f.val]) at H
        simpa only [Nat.add_assoc,Nat.add_comm 1] using H
    · intro z l h
      exact (fr z (by omega) (by omega)).trans (same z (by omega) (by omega))

theorem stage_saves (z : Reg) (h : z.val<63 ∨ 72<z.val ∨ z=71) :
    Rows.saves z stage=true := by
  have ne (j : Reg) (hj : 63≤j.val∧j.val≤72∧j≠71) : z≠j := by
    intro E;subst j
    rcases h with h|h|rfl
    · omega
    · omega
    · exact hj.2.2 rfl
  simp [stage,openKeys,scan,copy,block,Rows.saves,Rows.silent,
    ne 63 (by decide),ne 64 (by decide),ne 65 (by decide),ne 66 (by decide),ne 67 (by decide),
    ne 68 (by decide),ne 69 (by decide),ne 70 (by decide),ne 72 (by decide)]


def ticks (n : ℕ) := 4*n.log2+24+11*n+(clocks n (base n)+4)*8

theorem stage_abi {xs : List ℕ} (h : Rank.Bounds b a p xs.length)
    (old : Input s a (2*xs.length) xs) (gap : a+8*xs.length≤p)
    (keys : s.reg 240=word b a) (count : s.reg 241=word b xs.length)
    (loc : s.reg 242=word b p) :
    ∃ v, Exec (.seq Rank.initCode stage) s (4*xs.length.log2+24+11*xs.length) v ∧
      ABI v (Rank.region p xs.length) xs.length (base xs.length) 0 (base xs.length-1) ∧
      v.reg 190=word b (baseBits xs.length) ∧
      Fields v p (Rank.region p xs.length).keys 0 (2*xs.length) xs ∧
      (∀ x : Word b, x.val<p ∨ Rank.last p xs.length≤x.val → v.mem x=s.mem x) := by
  obtain ⟨u,init,abi,hw,um⟩ := Rank.start_run h count loc
  have inn : u.reg 240=word b a := (preserved init (j:=240) (by decide)).trans keys
  have nu : u.reg 241=word b xs.length := (preserved init (j:=241) (by decide)).trans count
  let w := execute openKeys u
  have W : Args w a p (Rank.region p xs.length).keys xs.length 0 (2*xs.length) := by
    refine ⟨inn,nu,abi.src,abi.keys,rfl,rfl,rfl,?_⟩
    change Bin.eval .add (u.reg 241) (u.reg 241)=_
    rw [nu,wAdd,Nat.two_mul]
  have oldW : Input w a (2*xs.length) xs := by
    intro j
    have m : w.mem=s.mem := um
    rw [m]
    exact old j
  have hc := h.cells
  obtain ⟨v,run,data,fr⟩ := read_all W oldW gap (by change p+xs.length≤p+xs.length+xs.length+base xs.length;omega)
    h.fits (by omega)
  have past : Exec stage u (8+(1+11*xs.length)) v := .seq (block_exec _ _) run
  have same (z : Reg) (hz : 72<z.val) := Rows.saved past z (stage_saves z (.inr (.inl hz)))
  refine ⟨v,?_,⟨(same 130 (by decide)).trans abi.radix,(same 131 (by decide)).trans abi.rows,
    (same 132 (by decide)).trans abi.src,(same 133 (by decide)).trans abi.dst,
    (same 134 (by decide)).trans abi.count,(same 135 (by decide)).trans abi.keys,
    (same 136 (by decide)).trans abi.shift,(same 137 (by decide)).trans abi.mask,
    (same 138 (by decide)).trans abi.one,(same 139 (by decide)).trans abi.zero⟩,
    (same 190 (by decide)).trans hw,data,?_⟩
  · rw [show 4*xs.length.log2+24+11*xs.length=(4*xs.length.log2+15)+(8+(1+11*xs.length)) by omega]
    exact .seq init past
  · intro z hz
    have bp : Rank.last p xs.length=p+xs.length+xs.length+base xs.length+xs.length := rfl
    rw [bp] at hz
    have hkeys : (Rank.region p xs.length).keys=p+xs.length+xs.length+base xs.length := rfl
    exact (fr z (by omega) (by rw [hkeys];omega)).trans (congrFun um _)

theorem small (n x : ℕ) (hx : x≤2*n) : x<(base n)^8 := by
  have B := base_gt n
  have h1 : 1≤base n := Nat.two_pow_pos _
  by_cases z : n=0
  · subst n
    simp only [Nat.mul_zero,Nat.le_zero] at hx
    subst x
    exact Nat.pow_pos (Nat.two_pow_pos _)
  have h2 : 2≤base n := by omega
  have h4 : (base n)^2≤(base n)^8 := Nat.pow_le_pow_right h1 (by decide)
  have h := Nat.mul_le_mul_left (base n) h2
  rw [Nat.mul_comm (base n) 2,←pow_two] at h
  omega

theorem order_exec {xs : List ℕ} (h : Rank.Bounds b a p xs.length)
    (old : Input s a (2*xs.length) xs) (gap : a+8*xs.length≤p)
    (keys : s.reg 240=word b a) (count : s.reg 241=word b xs.length)
    (loc : s.reg 242=word b p) :
    ∃ (t : State b) (ρ : Equiv.Perm (Fin xs.length)), Exec order s (ticks xs.length) t ∧
      Position.Forward t p ρ ∧
      (∀ i j : Fin xs.length, i<j →
        xs[ρ j]<xs[ρ i] ∨ xs[ρ j]=xs[ρ i] ∧ (ρ i).val<(ρ j).val) ∧
      (∀ x : Word b, x.val<p ∨ Rank.last p xs.length≤x.val → t.mem x=s.mem x) := by
  let n := xs.length
  let κ (j : Fin n) := word b (2*n-xs[j])
  obtain ⟨v,hv,A,bits,F,fr⟩ := stage_abi h old gap keys count loc
  have S : ABI v (Rank.region p n) n (2^(baseBits n)) (baseBits n*0) (2^(baseBits n)-1) := by
    rw [Nat.mul_zero]
    exact A
  have stab : StableResidue κ id (base n) 0 := by intro i j ord; simp [Nat.mod_one]
  have tie : StableTies κ id := fun _ _ ord _ => ord
  have fi (j : Fin n) : v.mem (word b ((Rank.region p n).src+j.val))=word b (id j).val := by
    exact (F j).1.trans (congrArg (word b) (Nat.zero_add j.val))
  have fk (j : Fin n) : v.mem (word b ((Rank.region p n).keys+j.val))=κ j := (F j).2
  obtain ⟨t,rs,go,_,_,perm,_,mon,stable,bij,frame⟩ :=
    schedule_exec (p:=8) (j:=0) S bits h.room (by unfold baseBits;omega)
      (by rw [Nat.zero_add];exact h.span) fi fk stab tie Function.bijective_id
  let ρ : Equiv.Perm (Fin n) := Equiv.ofBijective rs bij
  have hw : 2*n<2^b := by have := h.cells; dsimp [n];omega
  have ex : Exec order s (ticks n) t := by
    have eq : ticks n=(4*n.log2+24+11*n)+(clocks n (base n)+4)*8 := rfl
    rw [eq]
    exact .seq hv go
  refine ⟨t,ρ,ex,?_ ,?_ ,?_⟩
  · intro j
    exact perm j
  · intro i j ij
    have he := mon (le_of_lt ij)
    change (κ (rs i)).val%(base n)^(0+8)≤(κ (rs j)).val%(base n)^(0+8) at he
    have hI : 2*n-xs[rs i]<2^b := by omega
    have hJ : 2*n-xs[rs j]<2^b := by omega
    unfold κ at he
    rw [Nat.zero_add,word_exact hI,word_exact hJ,Nat.mod_eq_of_lt (small n _ (by omega)),
      Nat.mod_eq_of_lt (small n _ (by omega))] at he
    by_cases eq : xs[rs j]=xs[rs i]
    · have tie' := stable i j (le_of_lt ij) (by unfold κ;rw [eq])
      have ne : rs i≠rs j := fun E => ij.ne (bij.1 E)
      change xs[rs j]<xs[rs i] ∨ xs[rs j]=xs[rs i] ∧ (rs i).val<(rs j).val
      exact .inr ⟨eq,lt_of_le_of_ne tie' (fun e => ne (Fin.ext e))⟩
    · have il := (old (rs i)).1
      have jl := (old (rs j)).1
      exact .inl (by change xs[rs j]<xs[rs i];omega)
  · intro x hx
    have hL : Rank.last p n=p+n+n+base n+n := rfl
    rw [hL] at hx
    have hx' : x.val<p ∨ Rank.last p xs.length≤x.val := by rw [hL]; exact hx
    refine (frame x ?_ ?_ ?_).trans (fr x hx')
    · change x.val<p+n+n ∨ p+n+n+base n≤x.val
      omega
    · change x.val<p ∨ p+n≤x.val
      omega
    · change x.val<p+n ∨ p+n+n≤x.val
      omega

end WMI.StepTranspose.ColumnRank
