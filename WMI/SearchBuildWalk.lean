import WMI.SearchBuildUp

/-! # All dyadic levels, same fixed code -/
namespace WMI.Search.Build
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials
variable {b r n h i j k l a p q d m pc z : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {shield' : Reg → Prop}
variable {G : Grid b}
variable {ls rs : List Line} {up : Bool} {w : Reg} {regs : List Reg}

def Piece (s t : State b) (pc : ℕ) (ls : List Line) :=
  Emitted s t pc ls ∧ ∀ u k, Exec loop t k u → ∃ m, Exec loop s m u ∧ m≤102*ls.length+k

theorem Piece.seq (a : Piece s t pc ls) (next : Piece t u (pc+8*ls.length) rs)
    (fit : pc+8*ls.length < 2^b) : Piece s u pc (ls++rs) := by
  refine ⟨a.1.seq next.1 fit,?_⟩
  intro v k last
  obtain ⟨m,go,h⟩ := next.2 v k last
  obtain ⟨n,ex,e⟩ := a.2 _ _ go
  exact ⟨_,ex,by rw [List.length_append];omega⟩

theorem piece (fix : Fixed G s) (step : Exec tick s k t) (cost : k≤100)
    (out : Emitted s t pc ls) (pos : 1 ≤ ls.length) : Piece s t pc ls := by
  refine ⟨out,?_⟩
  intro u n ex
  have nonzero : s.reg 56≠word b 0 := by
    rw [fix.busy];exact Trials.nz (by have := fix.fit;have : 0 < (2:ℕ)^G.height := Nat.pow_pos (by decide);omega)
  exact ⟨_,.more nonzero step ex,by omega⟩

theorem subtree (args : Args G s p pc j h false)
    (bound : j+2^h ≤ 2^G.height) (aligned : 2^h ∣ j)
    (fit : pc+8*span h < 2^b) (adr : atEnd G p h<2^b) :
    ∃ t, Piece s t pc (calls G h j p) ∧ Args G t (atEnd G p h) (pc+8*span h) j h true := by
  induction h generalizing j p pc s with
  | zero =>
    simp only [atEnd,show span 0=1 by rfl,one_mul] at adr ⊢
    obtain ⟨t,k,step,le,out,last⟩ := atom_tick args bound fit adr
    exact ⟨t,piece args.toFixed step le out le_rfl,last⟩
  | succ h ih =>
    rw [span_succ] at fit
    rw [final_end] at adr
    have pos := span_pos h
    have sub : 2^h ∣ j := dvd_trans (pow_dvd_pow 2 (Nat.le_succ h)) aligned
    obtain ⟨u,k,go,hk,out,up⟩ := down_tick args bound (by omega)
    have first := piece args.toFixed go hk out le_rfl
    obtain ⟨v,top,ret⟩ := ih up (by rw [Nat.pow_succ] at bound;omega)
      (dvd_add sub (dvd_refl _)) (by omega) (by rw [high_end];omega)
    rw [high_end] at ret
    obtain ⟨w,l,ex,hl,mid,down⟩ := turn_tick ret bound aligned (by omega) (by omega)
    have second := piece ret.toFixed ex hl mid (by simp [turn])
    obtain ⟨x,bot,fin⟩ := ih down (by rw [Nat.pow_succ] at bound;omega) sub
      (by omega) (by rw [lower_end];omega)
    rw [lower_end] at fin
    obtain ⟨y,m,endRun,hm,finalOut,last⟩ := last_tick fin bound aligned (by omega) (by omega)
    have third := piece fin.toFixed endRun hm finalOut le_rfl
    have tail := bot.seq (by rw [calls_length];exact third) (by rw [calls_length];omega)
    have tail' := second.seq tail (by change _+24 < _;omega)
    have body := top.seq (by rw [calls_length];exact tail') (by rw [calls_length];omega)
    refine ⟨y,first.seq body (by change pc+8<_;omega),?_⟩
    rw [final_end,span_succ]
    convert last using 1
    omega

theorem finish (args : Args G s p pc 0 G.height true) :
    ∃ t k, Exec loop s k t ∧ k≤12 ∧ t.mem=s.mem ∧
      t.reg 50=s.reg 50 ∧ t.reg 51=s.reg 51 ∧ ∀ r : Reg, 87≤r.val → t.reg r=s.reg r := by
  obtain ⟨v,_,eq,_⟩ := args.flags_ok (by omega)
  have width : 1 < 2^b := by
    have := args.fit
    have : 0 < (2:ℕ)^G.height := Nat.pow_pos (by decide)
    omega
  have back : (execute flags s).reg 55≠word b 0 := by rw [v.back];exact Trials.nz width
  have full : (execute flags s).reg 62≠word b 0 := by rw [eq,ite_eq_left rfl];exact Trials.nz width
  have cont : s.reg 56≠word b 0 := by rw [args.busy];exact Trials.nz width
  refine ⟨_,_,.more cont (.seq (block_exec _ _) (.yes back (.yes full .op))) (.stop rfl),
    by decide,rfl,rfl,rfl,?_⟩
  intro r hr
  have ne : r ≠ 56 := by rintro rfl;revert hr;decide
  exact (State.put_ne _ _ ne).trans (same_flags _ _ (.inr (.inr (.inr hr))))

end WMI.Search.Build
