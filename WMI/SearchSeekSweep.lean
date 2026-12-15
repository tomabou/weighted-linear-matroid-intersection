import WMI.SearchSeekAdvance

/-! # A single pass computes all first-slot boundaries in linear total work -/
namespace WMI.Search.Build.Band.Seek
open WMI.RAM WMI.Search.Cut WMI.GX WMI.GX.Net
variable {E K F₀ F₁ : Type} [Field K] {b r n H k l x j : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
variable [DecidableEq E] [DecidableEq K] {lo : ℕ}
open WMI.Search.Splice WMI.GX.Net.Lane WMI.PivotCache WMI.PivotCache.Seed
variable {side : Bool} {C : Slots b} {π : (E ⊕ Fin r) ≃ Fin (cols r n)}
variable {Z : TwinDual.Layout r n} {ρ : Equiv.Perm (Fin r)}
open WMI.GX.Net.Priority.Stage
variable {w : ℕ} {v₀ v₁ : Node}
variable {a p q h d e u g m cut best here old upper : ℕ} {s t : State b} {X : Axis A side w}
variable {σ : F₀ ≃ Fin (n+r)} {τ : F₁ ≃ Fin (n+r)} {Bk : Twin.Book K r n}
variable {hb : 2^H≤b}
open WMI.Search.Gather

open WMI.Packed.Walk
variable {count addr dest : ℕ} {keys : ℕ → ℕ}

structure Cursor (s : State b) (a p h u cut k best addr dest total : ℕ) : Prop extends
    Args s a p h u cut k best where
  head : s.reg 30=word b addr
  out : s.reg 31=word b dest
  left : s.reg 32=word b total
  two : s.reg 33=word b 2

structure Input (s : State b) (addr count : ℕ) (keys : ℕ → ℕ) : Prop where
  atRank : ∀ j<count, s.mem (word b (addr+2*j))=word b (keys j)
  small : ∀ j<count, keys j<2^b
  inc : Monotone keys

def finish : List Op :=
  [.store 31 21,.alu .add 31 31 23,.alu .add 30 30 33,.alu .sub 32 32 23]
def one := Cmd.seq (.op (.load 22 30)) (.seq scan (block finish))
def allCuts := Cmd.loop 32 one

set_option maxHeartbeats 700000 in
theorem single (src : Tape X s a p h u d)
    (arg : Cursor s a p h u old k best addr dest (count+1))
    (inc : Ascending A side w X.pos) (inv : Suffix X old k best)
    (now : s.mem (word b addr)=word b cut) (mono : old≤cut)
    (size : count+1<2^b) (fit : w<2^b) (limit : cut<2^b) (nonzero : 1<2^b) :
    ∃ t ticks k', Exec one s ticks t ∧ k'≤k ∧ ticks+20*k'≤24+20*k ∧
      t.mem=(s.write (word b dest) (word b (first A side w X.pos cut))).mem ∧
      Suffix X cut k' (first A side w X.pos cut) ∧
      Cursor t a p h u cut k' (first A side w X.pos cut) (addr+2) (dest+1) count := by
  let y := (Op.load 22 30).exec s
  have asked : y.reg 22=word b cut := by change s.mem (s.reg 30)=_;rw [arg.head,now]
  have ready : Args y a p h u cut k best :=
    ⟨arg.count,arg.found,asked,arg.one,arg.tags,arg.ids,arg.mask,arg.tier,arg.step⟩
  obtain ⟨v,j,k',run,le,cost,mem,suf,out⟩ :=
    advance (src.move (t:=y) rfl) ready inc (inv.pass mono) fit limit nonzero
  let t := execute finish v
  have go : Exec one s (1+(j+4)) t := .seq .op (.seq run (block_exec _ _))
  have at₀ : v.reg 30=word b addr := (preserved run 30 (by decide)).trans arg.head
  have at₁ : v.reg 31=word b dest := (preserved run 31 (by decide)).trans arg.out
  have at₂ : v.reg 32=word b (count+1) := (preserved run 32 (by decide)).trans arg.left
  have at₃ : v.reg 33=word b 2 := (preserved run 33 (by decide)).trans arg.two
  refine ⟨_,_,_,go,le,by omega,?_,suf,?_,?_,?_,?_,at₃⟩
  · change (v.write (v.reg 31) (v.reg 21)).mem=_
    rw [at₁,out.found]
    simp only [State.write,mem]
    rfl
  · exact ⟨out.count,out.found,out.target,out.one,out.tags,out.ids,out.mask,out.tier,out.step⟩
  · change Bin.eval .add (v.reg 30) (v.reg 33)=_
    rw [at₀,at₃,wAdd]
  · change Bin.eval .add (v.reg 31) (v.reg 23)=_
    rw [at₁,out.one,wAdd]
  · change Bin.eval .sub (v.reg 32) (v.reg 23)=_
    rw [at₂,out.one,wSub size (by omega),Nat.add_sub_cancel]

theorem all_cost (src : Tape X s a p h u d)
    (arg : Cursor s a p h u old k best addr dest count)
    (inc : Ascending A side w X.pos) (inv : Suffix X old k best)
    (input : Input s addr count keys) (mono : old≤keys 0)
    (low : d≤dest) (data : addr+2*count≤dest) (endAt : dest+count<2^b)
    (fit : w<2^b) (nonzero : 1<2^b) :
    ∃ t ticks, Exec allCuts s ticks t ∧ ticks≤1+26*count+20*k ∧
      Parser.Frame s t dest count ∧
      ∀ i<count, t.mem (word b (dest+i))=word b (first A side w X.pos (keys i)) := by
  induction count generalizing s old k best addr dest keys with
  | zero => exact ⟨s,_,.stop arg.left,by omega,fun _ _ => rfl,fun _ h => by omega⟩
  | succ count ih =>
    have now : s.mem (word b addr)=word b (keys 0) := by simpa using input.atRank 0 (by omega)
    obtain ⟨v,j,k',tick,le,cost,mem,suf,pins⟩ := single src arg inc inv now mono
      (by omega) fit (input.small 0 (by omega)) nonzero
    have below (z : Word b) (hz : z.val<dest) : v.mem z=s.mem z := by
      rw [mem,State.write_ne]
      intro eq;rw [eq,word_exact (by omega)] at hz;omega
    have tape : Tape X v a p h u d := src.keep (by omega) (fun z hz => below _ (by omega))
    have tail : Input v (addr+2) count (fun j => keys (j+1)) := by
      refine ⟨?_,fun j hj => input.small _ (by omega),fun _ _ e => input.inc (Nat.succ_le_succ e)⟩
      intro j hj
      rw [below _ (by rw [word_exact (by omega)];omega),
        show addr+2+2*j=addr+2*(j+1) by omega]
      exact input.atRank _ (by omega)
    obtain ⟨t,l,rest,bound,fr,out⟩ := ih tape pins suf tail (input.inc (by omega)) (by omega)
      (by omega) (by omega)
    have nz : s.reg 32≠word b 0 := arg.left ▸ wNonzero (by omega) (by omega)
    refine ⟨_,_,.more nz tick rest,by omega,?_,?_⟩
    · intro z hz
      rw [fr _ (by omega),mem,State.write_ne]
      intro eq;rw [eq,word_exact (by omega)] at hz;omega
    · intro i hi
      cases i with
      | zero => rw [Nat.add_zero,fr _ (.inl (by rw [word_exact (by omega)];omega)),
          mem,State.write_eq]
      | succ i => rw [show dest+(i+1)=dest+1+i by omega];exact out i (by omega)

theorem all_keep (run : Exec allCuts s k t) (i : Reg) (out : 33 < i.val) : t.reg i=s.reg i := by
  apply PivotCache.Move.Preserves.value run
  have ne (j : Reg) (le : j.val≤33) : i≠j := by rintro rfl;omega
  simp only [allCuts,one,finish,scan,loop,tick,probe,skip,on,ask,accept,block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)

end WMI.Search.Build.Band.Seek
