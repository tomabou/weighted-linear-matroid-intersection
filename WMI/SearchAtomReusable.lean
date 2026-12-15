import WMI.SearchAtomWipe
import WMI.SearchAtomLow

/-! # An atomic invocation independent of the prior contents of working memory -/
namespace WMI.Search.Atom.Reuse
open WMI.RAM WMI.Search.Cross WMI.Search.Splice
variable {b z n a p r d c g : ℕ} {s t y : State b} {m : Seen} {xs ys : List Packet}
variable {J : Job} {v : Node} {rows : Bool} {desc : Node → Mode} {ts : List Token}
variable {x : Token} {P : Skeleton}

structure Args (J : Job) (s : State b) (p d : ℕ) (desc : Node → Mode)
    (ts : List Token) : Prop extends Input J s p d desc ts where
  cursor : s.reg 0 = word b p
  left : s.reg 1 = word b ts.length
  dest : s.reg 2 = word b d
  db : s.reg 4 = word b J.a
  marks : s.reg 5 = word b J.z
  widthOK : 30 < 2^b
  room : d+10*ts.length < 2^b

def code (rows : Bool) := Cmd.seq wipe (Atom.code rows)

theorem exec (a : Args J s p d desc ts) (rows : Bool) :
    let z := discover rows desc ts []
    ∃ t k, Exec (code rows) s k t ∧ k≤129*ts.length+10 ∧
      Out J s t d z.1 ∧ (t.reg 3).val=z.1.length := by
  have init : Cursor J (execute seed s) p ts.length :=
    ⟨a.marks,a.cursor,a.left,rfl,rfl,rfl,rfl⟩
  have read : Input J (execute seed s) p d desc ts :=
    ⟨written_same (s:=s) rfl a.stream,
      fun _ hx => (a.headers _ hx).frame a.base (by have := a.gap;have := a.fit;omega) (fun _ _ => rfl),a.base,a.fits,a.gap,a.fit⟩
  obtain ⟨u,k,sweepRun,bill,mem,blank⟩ := run init read a.widthOK
  have did : Exec wipe s (6+k) u := .seq (block_exec _ _) sweepRun
  have space := a.fits
  have gap := a.gap
  have fit := a.fit
  have data : Input J u p d desc ts := by
    refine ⟨write_frame a.stream (by rw [words_length];omega) ?_,
      fun _ hx => (a.headers _ hx).frame a.base (by omega)
        (fun w hw => mem.frame w (.inl hw)),a.base,a.fits,a.gap,a.fit⟩
    intro w _ hi
    rw [words_length] at hi
    exact mem.frame w (.inl (by omega))
  have inp : Atom.Args J u p d desc ts (stale J u) :=
    ⟨data,(keep did _ (by decide)).trans a.cursor,(keep did _ (by decide)).trans a.left,
      (keep did _ (by decide)).trans a.dest,(keep did _ (by decide)).trans a.db,
      (keep did _ (by decide)).trans a.marks,marks _ _,a.widthOK,a.room⟩
  obtain ⟨t,l,go,cost,out,count,_⟩ := Atom.exec inp rows
  rw [same data blank] at out count
  exact ⟨t,_,.seq did go,by omega,out.before (fun _ hz => mem.frame _ hz),count⟩

theorem preserves (go : Exec (code rows) s n t) (i : Reg) (hi : 20 ≤ i.val) :
    t.reg i=s.reg i := by
  cases go with
  | seq wipeRun search => exact (preserve_code search _ (by omega)).trans (keep wipeRun _ (by omega))

end WMI.Search.Atom.Reuse
