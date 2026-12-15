import WMI.StepColumnResident
import WMI.PivotResidentOuter
/-! # Native priority orders, including holes

The matrix columns are permanently labelled. It is therefore *all*
n+2r tags, not the current unpaired subset, that are sorted. We use
the actual normalized priority fields, with ascending permanent tag as
the deterministic tie-break. -/
namespace WMI.PivotCache.Rebase.Register.SortedStep
open WMI.RAM WMI.Cost WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.GX.Net.Physical.Book.Link WMI.Packed WMI.Packed.Walk WMI.StepTranspose
open WMI.PivotCache.Bank WMI.PivotCache.TwinDual
variable {E F : Type} [Field F] {b r n d i g h q H j k y : ℕ}
  {e : F ≃ Fin q} {η : ℝ} {P : Twin.Engines e η g h}
  {s t w : State b} {x : Bool} {p : Priority E r}
set_option maxHeartbeats 1300000

def place (j n : ℕ) (x : Bool) := (2+x.toNat)*ptr j n
def keys (r n : ℕ) (x : Bool) := BasisInstall.rankBase (keybase r n) x
def setup (x : Bool) : List Op :=
  [.lit 240 (1+4*x.toNat),.alu .add 240 145 240,.alu .add 241 102 140,
    .lit 242 (2+x.toNat),.alu .mul 242 242 142]
def rank (j : ℕ) (x : Bool) := Cmd.seq (Twin.prepare j) (.seq (block (setup x)) ColumnRank.order)
def price (r n j : ℕ) := j+41+(5+ColumnRank.ticks (Seed.cols r n))
def order (p : Priority E r) (x : Bool) {N : ℕ} (σ : Equiv.Perm (Fin N)) :=
  ∀ i j : Fin N, i<j → p.t x (σ j).val < p.t x (σ i).val ∨
    p.t x (σ j).val = p.t x (σ i).val ∧ (σ i).val < (σ j).val

structure Lane (b r n j : ℕ) (x : Bool) : Prop where
  room : Rank.Bounds b (keys r n x) (place j n x) (Seed.cols r n)
  gap : keys r n x+8*Seed.cols r n ≤ place j n x

def Read (p : Priority E r) (n : ℕ) (x : Bool) (s : State b) :=
  ColumnRank.Input s (keys r n x) (2*Seed.cols r n) (ColumnRank.ranks p x (Seed.cols r n))

theorem ranking (rows : s.mem (word b 0)=word b r) (cols : Header s n)
    (L : Lane b r n j x) (A : Read p n x s) :
    ∃ v, ∃ σ : Equiv.Perm (Fin (Seed.cols r n)), Exec (rank j x) s (price r n j) v ∧
      Position.Forward v (place j n x) σ ∧ order p x σ ∧
      ∀ z : Word b, z.val<place j n x ∨ Rank.last (place j n x) (Seed.cols r n)≤z.val →
        v.mem z=s.mem z := by
  obtain ⟨t,E,M,Y,_,_⟩ := Twin.header_hooks rows cols j
  let u := execute (setup x) t
  have a : u.reg 240=word b (keys r n x) := by
    change Bin.eval .add (t.reg 145) (word b (1+4*x.toNat))=_
    rw [Y.keys,wAdd,←Nat.add_assoc];rfl
  have z : u.reg 241=word b (Seed.cols r n) := by
    change Bin.eval .add (t.reg 102) (t.reg 140)=_
    rw [Y.rows,Y.limit,wAdd]
  have pos : u.reg 242=word b (place j n x) := by
    change Bin.eval .mul (word b (2+x.toNat)) (t.reg 142)=_
    rw [Y.dest,wMul];rfl
  have mem : u.mem=s.mem := M
  let xs := ColumnRank.ranks p x (Seed.cols r n)
  have el : xs.length=Seed.cols r n := ColumnRank.ranks_length _ _ _
  have lift : ColumnRank.Input u (keys r n x) (2*xs.length) xs := by
    rw [show xs.length=Seed.cols r n from ColumnRank.ranks_length _ _ _]
    intro j
    rw [mem]
    exact A j
  have key : Rank.Bounds b (keys r n x) (place j n x) xs.length := by
    rw [el];exact L.room
  have gap : keys r n x+8*xs.length≤place j n x := by rw [el];exact L.gap
  obtain ⟨v,σ,run,fw,ord,fr⟩ := ColumnRank.order_exec key lift gap a (z.trans (by rw [el])) pos
  let f : Fin (Seed.cols r n) ≃ Fin xs.length := finCongr el.symm
  let τ := f.trans (σ.trans f.symm)
  refine ⟨v,τ,Exec.seq E (.seq (block_exec (setup x) _) ?_),?_,?_,?_⟩
  · rw [el] at run
    exact run
  · intro j
    exact fw (f j)
  · intro i j ij
    have ord' := ord (f i) (f j) ij
    have get (a : Fin xs.length) : xs[a]=p.t x a.val := by
      change (List.ofFn (fun j : Fin (Seed.cols r n) => p.t x j.val))[a.val]=_
      rw [List.getElem_ofFn]
    rw [get,get] at ord'
    exact ord'
  · rw [el] at fr
    exact fun a h => (fr a h).trans (congrFun mem a)

def both (j : ℕ) := Cmd.seq (rank j false) (rank j true)

structure Space (b r n j : ℕ) : Prop where
  size : 5*Seed.cols r n+2≤ptr j n
  gap : keybase r n+5+8*Seed.cols r n≤2*ptr j n
  fit : 4*ptr j n<2^b
  span : Radix.baseBits (Seed.cols r n)*8≤b

theorem Space.lane (L : Space b r n j) (x : Bool) : Lane b r n j x := by
  have same : keys r n x+8*Seed.cols r n≤2*ptr j n := by
    have := L.gap
    cases x <;> simp [keys,BasisInstall.rankBase] <;> omega
  have low : 2*ptr j n≤place j n x := by cases x <;> simp [place]; omega
  have hi : place j n x≤3*ptr j n := by cases x <;> simp [place]; omega
  refine ⟨⟨by omega, (last_le _ _).trans_lt ?_,L.span⟩,same.trans low⟩
  have := L.size;have := L.fit;omega

theorem twice (rows : s.mem (word b 0)=word b r) (cols : Header s n)
    (L : Space b r n j) (A : ∀ x, Read p n x s) :
    ∃ v, ∃ ord : Shift r n, Exec (both j) s (2*price r n j) v ∧
      (∀ x, Position.Forward v (place j n x) (ord x)) ∧
      (∀ x, order p x (ord x)) ∧
      ∀ z : Word b, z.val<2*ptr j n ∨ 4*ptr j n ≤ z.val → v.mem z=s.mem z := by
  obtain ⟨u,σ,E,hσ,hi,fr⟩ := ranking rows cols (L.lane false) (A false)
  have a : place j n false=2*ptr j n := rfl
  have b' : place j n true=3*ptr j n := rfl
  have psz := L.size
  have room := L.fit
  have low (w : Word b) (h : w.val<2*ptr j n) := fr w (.inl h)
  have init : Read p n true u := by
    intro i
    have c := i.isLt.trans_eq (ColumnRank.ranks_length _ _ _)
    have gap := L.gap
    have keyEq : keys r n true=keybase r n+1+4 := rfl
    have q : keys r n true+8*i.val<2*ptr j n := by omega
    rw [low _ (by rw [word_exact (by omega)];exact q)]
    exact A true i
  have hr : u.mem (word b 0)=word b r := by rw [low _ (by rw [word_exact (by omega)];omega),rows]
  have hn : Header u n := by unfold Header;rw [low _ (by rw [word_exact (by omega)];omega)];exact cols
  obtain ⟨v,τ,G,hτ,hg,fr'⟩ := ranking hr hn (L.lane true) init
  refine ⟨v,(fun x => if x then τ else σ),by rw [two_mul];exact .seq E G,?_,?_,?_⟩
  · rintro (_|_)
    · intro i
      have c := i.isLt
      change v.mem (word b (place j n false+i.val))=word b (σ i).val
      rw [fr' _ (.inl (by rw [word_exact (by omega)];omega))]
      exact hσ i
    · exact hτ
  · rintro (_|_)
    · exact hi
    · exact hg
  · intro z hz
    have lo := last_le (place j n false) (Seed.cols r n)
    have hi := last_le (place j n true) (Seed.cols r n)
    exact (fr' z (by omega)).trans (fr z (by omega))

theorem linear (hr : 0<r) (hn : r≤n) (j : ℕ) :
    2*price r n j≤(2*j+3200)*n := by
  have c : 0<Seed.cols r n := by unfold Seed.cols;omega
  have k := Radix.base_le c
  have g := Nat.log2_le_self (Seed.cols r n)
  have d := Nat.le_mul_of_pos_right (2*j) (hr.trans_le hn)
  unfold price ColumnRank.ticks Radix.clocks
  rw [Nat.add_mul (2*j) 3200 n]
  unfold Seed.cols at *
  omega

end WMI.PivotCache.Rebase.Register.SortedStep
