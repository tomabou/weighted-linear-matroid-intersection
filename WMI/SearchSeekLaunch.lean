import WMI.SearchSeekTables
import WMI.SearchBandScan

/-! # Pin binding and complete pair of first-position scans -/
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

open WMI.Packed.Walk Machine
variable {count : ℕ} {keys : ℕ → ℕ}
variable {maskBase mapL mapR basic fwd inv dstL dstR : ℕ}

structure Params (s : State b) (addr count ranks dstL dstR : ℕ) : Prop where
  dir : s.reg 220=word b addr
  size : s.reg 231=word b count
  levels : s.reg 230=word b ranks
  l : s.reg 232=word b dstL
  r : s.reg 233=word b dstR

def arm (side : Bool) : List Op :=
  [.mov 20 (if side then 211 else 213),.mov 21 20,.lit 22 0,.lit 23 1,
   .mov 24 (if side then 218 else 217),.mov 25 (if side then 228 else 215)] ++
   (if side then [.alu .add 26 214 212,.lit 27 18] else [.mov 26 216,.lit 27 17]) ++
  [.alu .add 27 230 27,.lit 28 32,.mov 30 220,.mov 31 (if side then 233 else 232),
   .mov 32 231,.lit 33 2]

def program (side : Bool) := Cmd.seq (block (arm side)) allCuts

theorem armed
    (arg : Ports s d r n maskBase mapL mapR basic fwd inv)
    (info : Params s a count u dstL dstR) :
    Cursor (execute (arm side) s)
      (if side then bank d r n 3 else d)
      (if side then fwd else bank d r n 1)
      (if side then maskBase+(n+r) else bank d r n 2)
      (u+17+side.toNat) 0
      (if side then r else cols r n) (if side then r else cols r n)
      a (if side then dstR else dstL) count := by
  cases side
  · refine ⟨⟨arg.size,arg.size,rfl,rfl,arg.ltags,arg.sel,arg.bitbuf,?_,rfl⟩,
      info.dir,info.l,info.size,rfl⟩
    change Bin.eval .add (s.reg 230) (word b 17)=_
    rw [info.levels,wAdd];rfl
  · refine ⟨⟨arg.rank,arg.rank,rfl,rfl,arg.rtags,arg.perm,?_,?_,rfl⟩,
      info.dir,info.r,info.size,rfl⟩
    · change Bin.eval .add (s.reg 214) (s.reg 212)=_
      rw [arg.mask,arg.free,wAdd];rfl
    · change Bin.eval .add (s.reg 230) (word b 18)=_
      rw [info.levels,wAdd];rfl

theorem arm_keep (side : Bool) (i : Reg) (hi : 33 < i.val) :
    (execute (arm side) s).reg i=s.reg i := by
  apply PivotCache.Move.Preserves.value (block_exec _ _)
  have ne (j : Reg) (le : j.val≤33) : i≠j := by rintro rfl;omega
  cases side <;> simp only [arm,ite_false,ite_true,Bool.false_eq_true,List.cons_append,
    List.nil_append,block,PivotCache.Move.Preserves]
  all_goals repeat' first | constructor | exact ne _ (by decide)

theorem call {dest : ℕ}
    (arg : Cursor (execute (arm side) s) a p h u 0 w w g dest count)
    (src : Tape X s a p h u e) (inc : Ascending A side w X.pos)
    (data : Input s g count keys) (low : e≤dest) (early : g+2*count≤e)
    (fit : dest+count<2^b) (wide : 1<2^b) :
    ∃ t k, Exec (program side) s k t ∧ k≤15+26*count+20*w ∧
      Parser.Frame s t dest count ∧ (∀ i : Reg, 33 < i.val → t.reg i=s.reg i) ∧
      ∀ i<count, t.mem (word b (dest+i))=word b (first A side w X.pos (keys i)) := by
  let v := execute (arm side) s
  have mem : v.mem=s.mem := by cases side <;> rfl
  have data' : Input v g count keys := data.keep (by omega : e≤2^b) early (fun z _ => by rw [mem])
  obtain ⟨t,k,go,cost,fr,done⟩ := all_cost (src.move mem) arg inc (fresh X 0)
    data' (Nat.zero_le _) low (by omega) fit (by have := src.low;omega) wide
  have exactLen : (arm side).length=14 := by cases side <;> rfl
  refine ⟨_,_,.seq (block_exec _ _) go,by omega,?_,?_,done⟩
  · intro z hz;exact (fr z hz).trans (congrFun mem z)
  · intro i hi;exact (all_keep go i hi).trans (arm_keep side i hi)

end WMI.Search.Build.Band.Seek
