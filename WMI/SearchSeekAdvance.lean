import WMI.SearchSeekProbe

/-! # Each live-axis query advances its real machine cursor -/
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
theorem Tape.move (src : Tape X s a p h u d) (mem : t.mem=s.mem) :
    Tape X t a p h u d := by
  obtain ⟨lo,loP,tg,bit,key⟩ := src
  exact ⟨lo,loP,by rw [mem];exact tg,by rw [mem];exact bit,by rw [mem];exact key⟩

set_option maxHeartbeats 900000 in
theorem recurse (src : Tape X s a p h u d) (pin : Args s a p h u cut k best)
    (run : s.reg 29=word b k) (inc : Ascending A side w X.pos)
    (inv : Suffix X cut k best)
    (fit : w<2^b) (limit : cut<2^b) (nonzero : 1<2^b) :
    ∃ t ticks k', Exec loop s ticks t ∧ k'≤k ∧ ticks+20*k'≤18+20*k ∧ t.mem=s.mem ∧
      Suffix X cut k' (first A side w X.pos cut) ∧
      Args t a p h u cut k' (first A side w X.pos cut) := by
  induction k generalizing s best with
  | zero =>
    have eq := inv.close inc (Nat.zero_le _)
    subst best
    exact ⟨s,_,0,.stop run,le_rfl,by omega,rfl,inv,pin⟩
  | succ k ih =>
    let i : Fin w := ⟨k,inv.room⟩
    let y := execute probe s
    obtain ⟨prev,live,ranked⟩ := inspect src pin i rfl fit limit
    have more : s.reg 29≠word b 0 := run ▸ wNonzero (inv.room.trans_lt fit) (by omega)
    have pre : Exec (block probe) s 7 y := block_exec _ _
    cases active : X.live i with
    | false =>
      rw [active] at live
      let z := execute skip y
      have go : Exec tick s 10 z := .seq pre (.no live (block_exec _ _))
      have pins : Args z a p h u cut k best :=
        ⟨prev,pin.found,pin.target,pin.one,pin.tags,pin.ids,pin.mask,pin.tier,pin.step⟩
      obtain ⟨t,j,k',rest,le,cost,fr,suf,ok⟩ := ih (s:=z) (src.move rfl) pins prev (inv.dead i rfl active)
      exact ⟨t,_,k',.more more go rest,by omega,by omega,fr,suf,ok⟩
    | true =>
      rw [active] at live
      let v := execute ask y
      have yes : y.reg 19≠word b 0 := live ▸ wNonzero nonzero (by decide)
      have asked : Exec (block ask) y 4 v := block_exec _ _
      have key := ranked active
      by_cases low : rank X i<cut
      · rw [ite_eq_left low] at key
        have nz : v.reg 18≠word b 0 := key ▸ wNonzero nonzero (by decide)
        let z := execute accept v
        have go : Exec tick s 18 z := .seq pre (.yes yes (.seq asked (.yes nz (block_exec _ _))))
        have pins : Args z a p h u cut k k :=
          ⟨prev,prev,pin.target,pin.one,pin.tags,pin.ids,pin.mask,pin.tier,pin.step⟩
        obtain ⟨t,j,k',rest,le,cost,fr,suf,ok⟩ := ih (s:=z) (src.move rfl) pins prev (inv.take i rfl active low)
        exact ⟨t,_,k',.more more go rest,by omega,by omega,fr,suf,ok⟩
      · rw [ite_eq_right low] at key
        have eq := inv.stuck inc i rfl active (Nat.le_of_not_lt low)
        let z := v.put 29 (word b 0)
        have go : Exec tick s 15 z := .seq pre (.yes yes (.seq asked (.no key .op)))
        rw [←eq]
        have pins : Args z a p h u cut (k+1) best :=
          ⟨pin.count,pin.found,pin.target,pin.one,pin.tags,pin.ids,pin.mask,pin.tier,pin.step⟩
        exact ⟨z,_,k+1,.more more go (.stop rfl),le_rfl,by omega,rfl,inv,pins⟩

theorem advance (src : Tape X s a p h u d) (pin : Args s a p h u cut k best)
    (inc : Ascending A side w X.pos) (inv : Suffix X cut k best)
    (fit : w<2^b) (limit : cut<2^b) (nonzero : 1<2^b) :
    ∃ t ticks k', Exec scan s ticks t ∧ k'≤k ∧ ticks+20*k'≤19+20*k ∧ t.mem=s.mem ∧
      Suffix X cut k' (first A side w X.pos cut) ∧
      Args t a p h u cut k' (first A side w X.pos cut) := by
  let y := s.put 29 (s.reg 20)
  have ready : Args y a p h u cut k best :=
    ⟨pin.count,pin.found,pin.target,pin.one,pin.tags,pin.ids,pin.mask,pin.tier,pin.step⟩
  obtain ⟨t,j,k',go,le,cost,fr,suf,ok⟩ := recurse (s:=y) (src.move rfl) ready pin.count inc inv fit limit nonzero
  exact ⟨t,_,k',.seq .op go,le,by omega,fr,suf,ok⟩

theorem preserved (run : Exec scan s k t) (i : Reg) (out : 29 < i.val) : t.reg i=s.reg i := by
  apply PivotCache.Move.Preserves.value run
  have ne (j : Reg) (le : j.val≤29) : i≠j := by rintro rfl;omega
  simp only [scan,loop,tick,probe,skip,on,ask,accept,block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)

end WMI.Search.Build.Band.Seek
