import WMI.SearchTrialRecord

/-! # Capture the actual live-seed count and starting clock once per epoch -/
namespace WMI.Search.Trials
open WMI.RAM WMI.Search.Cut WMI.Search.Nested.Dispatch
variable {b r n h i f a d p q x y z j k l : ℕ} {s t u : State b}
variable {g : Frozen} {ss : List Seed} {run : Cmd} {origin : State b}
variable {J : Job}

def stamp : List Op := [.mov 80 165,.lit 81 1] ++ store 80 81 [102,140,160,142,152]

structure Archive (J : Job) (s : State b) (p : ℕ) (ss : List Seed) : Prop where
  header : Header s J.header J.r J.n J.top
  pos : s.mem (word b (J.header+3))=word b p
  count : s.mem (word b (J.header+4))=word b ss.length
  packed : SeedRAM.Tape s p ss
  room : p+3*ss.length ≤ J.header
  endAt : J.header+5 ≤ J.base

theorem stamped (hrs : s.reg 102=word b J.r) (cnt : s.reg 140=word b J.n)
    (top : (s.reg 160).val=J.top) (out : s.reg 142=word b p) (ct : (s.reg 152).val=ss.length)
    (ptr : s.reg 165=word b J.header) (src : SeedRAM.Tape s p ss)
    (low : p+3*ss.length ≤ J.header) (last : J.header+5 ≤ J.base)
    (fit : J.base < 2^b) :
    let t := execute stamp s
    Archive J t p ss ∧ Parser.Frame s t J.header 5 ∧ ∀ i : Reg, 92 ≤ i.val → t.reg i=s.reg i := by
  intro t
  let v := execute [.mov 80 165,.lit 81 1] s
  have recs : Values v [102,140,160,142,152] [J.r,J.n,J.top,p,ss.length] :=
    ⟨hrs,cnt,(word_round _).symm.trans (congrArg (word b) top),out,
      (word_round _).symm.trans (congrArg (word b) ct),trivial⟩
  obtain ⟨words,frame,_,regs⟩ := store_exec (w:=80) (unit:=81) (p:=J.header)
    recs ptr rfl (by decide) (by decide) (by change J.header+5 < _;omega)
  have keep (i : Reg) (hi : 92 ≤ i.val) : t.reg i=s.reg i := by
    have ne : i ≠ 80 := by rintro rfl;revert hi;decide
    have nf : i ≠ 81 := by rintro rfl;revert hi;decide
    exact (regs _ ne).trans ((State.put_ne _ _ nf).trans (State.put_ne _ _ ne))
  refine ⟨⟨⟨(keep _ (by decide)).trans ptr,words.1,words.2.1,words.2.2.1⟩,words.2.2.2.1,
    words.2.2.2.2.1,?_,low,last⟩,frame,keep⟩
  exact seed_low src low (by omega) (fun _ hz => frame _ (.inl hz))

theorem Archive.attempt (data : Archive J origin p ss) (live : Live J origin t h)
    (fit : J.base < 2^b) : Archive J t p ss := by
  have last := data.endAt
  have keep (j : ℕ) (hj : j < J.base) : t.mem (word b j)=origin.mem (word b j) :=
    live.1.mem _ (.inl (by rw [word_exact (by omega)];exact hj))
  refine ⟨⟨(live.1.keep _ (by decide) (by unfold shield;decide)).trans data.header.ptr,
    (keep _ (by omega)).trans data.header.size,(keep _ (by omega)).trans data.header.count,
    (keep _ (by omega)).trans data.header.top⟩,(keep _ (by omega)).trans data.pos,
    (keep _ (by omega)).trans data.count,?_,data.room,last⟩
  exact seed_low data.packed (a:=J.base) (by have := data.room;omega) fit
    (fun _ hz => live.1.mem _ (.inl hz))

end WMI.Search.Trials
