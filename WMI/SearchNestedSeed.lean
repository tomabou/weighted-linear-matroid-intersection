import WMI.SearchNestedTape

/-! # Initialising the outer search only from the active seed suffix -/
namespace WMI.Search.Nested
open Cut Recursive RouteRAM
variable {f : Frozen} {k top : ℕ} {g : DAG} {x : Token} {v : Node} {m : Seen}
variable {p q : Skeleton} {xs : List Token} {ys : List Packet} {caps : Budget}

variable {i : Bool} {a : ℕ} {w : Node}
open Atom

variable {ss : List Seed}

open WMI.RAM WMI.Search.Cross
variable {b p a d l j n : ℕ} {s t y : State b}

open WMI.Search.Splice
variable {r c : ℕ} {z : Seed}

def bootSetup : List Op :=
  [.mov 0 142,.mov 1 152,.lit 5 0,.lit 6 1,.lit 10 0,.lit 12 (tag (.plain (.source false 0))).1]

def bootBody := Cmd.seq (block Atom.grab)
  (.seq (block (Pull.record 10 7)) (block (Pull.record 12 11)))

def bootLoop := Cmd.loop 1 bootBody

def boot := Cmd.seq (block bootSetup) bootLoop

structure Live (s : State b) (p d n c : ℕ) : Prop where
  read : s.reg 0=word b p
  left : s.reg 1=word b n
  dest : s.reg 4=word b d
  count : s.reg 5=word b c
  one : s.reg 6=word b 1
  marker : s.reg 10=word b 0
  key : s.reg 12=word b (tag (.plain (.source false 0))).1

theorem roots_length (ss : List Seed) : (roots ss).length=2*ss.length := by
  induction ss with
  | nil => rfl
  | cons z zs ih =>
    rw [show roots (z::zs)=.keep (.marker z.1):: .plain (Stack.forget z.2)::roots zs from rfl,
      List.length_cons,List.length_cons,ih,List.length_cons];omega

theorem boot_step (h : Live s p d (n+1) c) (cell : SeedRAM.Record s p z)
    (below : p+3*(n+1) ≤ d) (fit : d+4 < 2^b) :
    ∃ t j, Exec bootBody s j t ∧ j = 18 ∧ Pull.Output s t d (roots [z]) ∧
      Live t (p+3) (d+4) n (c+2) := by
  obtain ⟨g,src,marker,label,_⟩ := cell
  let u := execute Atom.grab s
  have ready : Pull.Ports u (p+3) n (s.reg 2).val (s.reg 3).val d c z.1 := by
    refine ⟨?_,?_,(word_round _).symm,(word_round _).symm,h.dest,h.count,h.one,?_,h.marker⟩
    · change Bin.eval .add (Bin.eval .add (Bin.eval .add (s.reg 0) (s.reg 6)) (s.reg 6))
        (s.reg 6) = _
      rw [h.read,h.one,Parser.add,Parser.add,Parser.add]
    · change Bin.eval .sub (s.reg 1) (s.reg 6)=_
      rw [h.left,h.one,Parser.sub (by omega) (by omega),Nat.add_sub_cancel]
    · change s.mem (s.reg 0)=_
      rw [h.read,←marker,word_round]
  have key : u.reg 11=word b g := by
    change s.mem (Bin.eval .add (s.reg 0) (s.reg 6))=_
    rw [h.read,h.one,Parser.add,←label,word_round]
  obtain ⟨first,next⟩ := ready.push (x:=.keep (.marker z.1)) 10 7 (by decide)
    ready.zero ready.index (by omega)
  obtain ⟨second,last⟩ := next.push (x:=.plain (.source false g)) 12 11 (by decide)
    h.key key fit
  refine ⟨_,_,.seq (block_exec _ _) (.seq (block_exec _ _) (block_exec _ _)),rfl,?_,
    ⟨last.input,last.left,last.dest,last.count,last.one,last.zero,h.key⟩⟩
  rw [show roots [z]=[.keep (.marker z.1),.plain (.source false g)] by simp [roots,src]]
  exact (first.seq second (by change d+2 < 2^b;omega)).before rfl

theorem boot_loop (h : Live s p d ss.length c) (tape : SeedRAM.Tape s p ss)
    (below : p+3*ss.length ≤ d) (fit : d+4*ss.length < 2^b) :
    ∃ t j, Exec bootLoop s j t ∧ j ≤ 20*ss.length+1 ∧ Pull.Output s t d (roots ss) ∧
      t.reg 5=word b (c+(roots ss).length) := by
  induction ss generalizing s p d c with
  | nil => exact ⟨s,1,.stop h.left,le_rfl,⟨trivial,fun _ _ => rfl⟩,h.count⟩
  | cons x xs ih =>
    rw [List.length_cons] at fit below
    have nonzero : s.reg 1 ≠ word b 0 := by
      rw [h.left,List.length_cons];exact Emit.nz (by omega) (by omega)
    obtain ⟨u,j,go,q,out,next⟩ := boot_step h tape.1 below (by omega)
    have rem := seed_frame (J:=⟨0,0,d⟩) (p:=p+3) (ss:=xs) tape.2 (by change d < 2^b;omega)
      (by change _ ≤ d;omega) (t:=u) (fun w hw => out.2 w (.inl hw))
    obtain ⟨t,k,ex,le,rest,ct⟩ := ih next rem (by omega) (by omega)
    rw [List.length_cons,show roots (x::xs)=roots [x]++roots xs from rfl]
    refine ⟨t,_,.more nonzero go ex,by omega,out.seq rest ?_,?_⟩
    · change d+4 < 2^b;omega
    · rw [List.length_append,ct,←Nat.add_assoc];rfl

theorem boot_exec (ptr : s.reg 142=word b p) (len : s.reg 152=word b ss.length)
    (dest : s.reg 4=word b d) (tape : SeedRAM.Tape s p ss)
    (below : p+3*ss.length ≤ d) (fit : d+4*ss.length < 2^b) :
    ∃ t j, Exec boot s j t ∧ j ≤ 20*ss.length+7 ∧ Pull.Output s t d (roots ss) ∧
      (t.reg 5).val=(roots ss).length := by
  have ready : Live (execute bootSetup s) p d ss.length 0 := ⟨ptr,len,dest,rfl,rfl,rfl,rfl⟩
  obtain ⟨t,k,run,le,written,count⟩ := boot_loop ready
    (seed_frame (J:=⟨0,0,d⟩) tape (by change d < 2^b;omega) below (fun _ _ => rfl)) below fit
  refine ⟨t,_,.seq (block_exec _ _) run,?_,written.before rfl,?_⟩
  · change 6+k ≤ _;omega
  · rw [count,Nat.zero_add,word_exact (by rw [roots_length];omega)]

end WMI.Search.Nested
