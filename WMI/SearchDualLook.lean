import WMI.SearchDualPorts

/-! # Physical lookahead and chronological two-channel routing -/
namespace WMI.Search.Dual
open WMI.RAM WMI.Search.Cut WMI.Search.Cross WMI.Search.Splice
variable {b p d n q k l j h c a r : ℕ} {s t u : State b}
variable {f : Frozen} {caps : Budget} {x : Packet} {xs : List Token} {ys zs : List Packet}
variable {i : Bool} {v : Node} {rs : Parts} {C : Slots b} {prior : Seen}

variable {a' p' q' d' z w m : ℕ} {B : Nested.Dispatch.Panel b}

variable {c' n' : ℕ} {tokens : List Token}

def probe : List Op := [.load 81 72,.lit 82 8,.alu .eq 81 81 82]
def respond := Cmd.seq (block probe) (.branch 81 (serve true) (serve false))
def action := Cmd.branch 86 respond (block Splice.push)
def step := Cmd.seq (block Splice.ahead) action
def loop := Cmd.loop 73 step
def init : List Op := [.lit 79 1,.lit 80 0]
def code := Cmd.seq (block init) loop

structure Input (f : Frozen) (prior : Seen) (s : State b) (q d c j k : ℕ)
    (ys : List Packet) : Prop where
  ports : Ports s q ys.length d c
  width : 30 < 2^b
  order : Paired ys
  left : Bank f false prior ys s d j
  right : Bank f true prior ys s d k
  tape : Lanes.Written s q (words request ys)
  room : q+2*ys.length ≤ d
  fit : d < 2^b

theorem peek (h : Input f prior s q d c j k (x::ys)) :
    let t := execute Splice.ahead s
    Ports t (q+2) ys.length d c ∧
      t.reg 84=word b (request x).1 ∧ t.reg 85=word b (request x).2 ∧
      t.reg 86=word b (Trim.delta x) := by
  intro t
  have room := h.room
  have fit := h.fit
  have width := h.width
  have u := h.ports
  rw [List.length_cons] at room
  refine ⟨⟨?_,?_,u.dest,u.one,u.count⟩,?_,?_,?_⟩
  · change Bin.eval .add (Bin.eval .add (s.reg 72) (s.reg 79)) (s.reg 79)=_
    rw [u.read,u.one,Parser.add,Parser.add]
  · change Bin.eval .sub (s.reg 73) (s.reg 79)=_
    rw [u.left,u.one,List.length_cons,Parser.sub (by omega) (by omega),Nat.add_sub_cancel]
  · change s.mem (s.reg 72)=_
    rw [u.read];exact h.tape.1
  · change s.mem (Bin.eval .add (s.reg 72) (s.reg 79))=_
    rw [u.read,u.one,Parser.add];exact h.tape.2.1
  · change Bin.eval .eq (s.mem (s.reg 72)) (word b 20)=_
    obtain ⟨small,_,_,_,row⟩ := Trim.decode x
    rw [u.read,h.tape.1,Bin.eval,word_exact (by omega),word_exact (by omega),row]

theorem Input.tail (h : Input f prior s q d c j k (x::ys))
    {past : Seen} {a' b' : ℕ}
    (ports : Ports t (q+2) ys.length (d+2*tokens.length) (c+tokens.length))
    (left : Bank f false past ys t (d+2*tokens.length) a')
    (right : Bank f true past ys t (d+2*tokens.length) b')
    (written : Done s t d tokens) (fit : d+2*tokens.length < 2^b) :
    Input f past t (q+2) (d+2*tokens.length) (c+tokens.length) a' b' ys := by
  have room := h.room
  rw [List.length_cons] at room
  exact ⟨ports,h.width,h.order.2,left,right,
    write_frame (s:=s) h.tape.2.2 (by rw [words_length];omega)
      (fun z _ hi => written.2 z (.inl (by rw [words_length] at hi;omega))),
    by omega,fit⟩

theorem inert (h : Input f prior s q d c j k (x::ys)) {tok : Token}
    (skip : Trim.delta x=0) (same : request x=tag tok)
    (ignore : ∀ i, inputs i (x::ys)=inputs i ys) (fit : d+2 < 2^b) :
    ∃ t, Exec step s 13 t ∧ Done s t d [tok] ∧
      Input f prior t (q+2) (d+2) (c+1) j k ys := by
  obtain ⟨ports,kind,arg,flag⟩ := peek h
  rw [skip] at flag
  rw [same] at kind arg
  let u := execute Splice.ahead s
  let t := execute Splice.push u
  have mem : t.mem=((s.write (word b d) (word b (tag tok).1)).write
      (word b (d+1)) (word b (tag tok).2)).mem := by
    change ((u.write (u.reg 74) (u.reg 84)).write
      (Bin.eval .add (u.reg 74) (u.reg 79)) (u.reg 85)).mem=_
    rw [ports.dest,ports.one,kind,arg,Parser.add]
    rfl
  obtain ⟨a,b,fr⟩ := Emit.stored mem fit
  have written : Done s t d [tok] := ⟨⟨a,b,trivial⟩,fr⟩
  have lift (i : Bool) (j : ℕ) (h : Bank f i prior (x::ys) s d j) :
      Bank f i prior ys t (d+2) j := by
    obtain ⟨C,aa,p,rs,key,data,view,e⟩ := h.frame (t:=t) (by omega) fit
      (fun z hz => fr z (.inl hz)) (by
        intro r hr _
        have ne (r' : Reg) (hi : 72 ≤ r'.val) : r ≠ r' := by rintro rfl;omega
        exact PivotCache.Move.Preserves.value (Exec.seq
          (block_exec Splice.ahead s) (block_exec Splice.push (execute Splice.ahead s)))
          (by simp only [Splice.ahead,Splice.push,block,PivotCache.Move.Preserves]
              repeat' first | constructor | exact ne _ (by decide)))
    rw [Ready,ignore] at view
    exact ⟨C,aa,p,rs,key,data,view,e⟩
  refine ⟨t,.seq (block_exec _ _) (.no flag (block_exec _ _)),written,
    h.tail ?_ (lift _ _ h.left) (lift _ _ h.right) written fit⟩
  refine ⟨ports.read,ports.left,?_,ports.one,?_⟩
  · change Bin.eval .add (Bin.eval .add (u.reg 74) (u.reg 79)) (u.reg 79)=_
    rw [ports.dest,ports.one,Parser.add,Parser.add];rfl
  · change Bin.eval .add (u.reg 80) (u.reg 79)=_
    rw [ports.count,ports.one,Parser.add];rfl

theorem side_bit (h : Input f prior s q d c j k (.row v::ys)) :
    let u := execute Splice.ahead s
    let t := execute probe u
    u.reg 86 ≠ word b 0 ∧ t.reg 81=word b (side v).toNat := by
  obtain ⟨ports,_,_,flag⟩ := peek h
  have width := h.width
  refine ⟨?_,?_⟩
  · rw [flag]
    exact Emit.nz (by change 0<1;decide) (by change 1 < 2^b;omega)
  · have pair := h.order.1
    cases v with
    | target => contradiction
    | source i g =>
      obtain ⟨tail,rfl⟩ := pair
      change Bin.eval .eq (s.mem ((execute Splice.ahead s).reg 72)) (word b 8)=_
      rw [ports.read,h.tape.2.2.1]
      change Bin.eval .eq (word b (7+i.toNat)) (word b 8)=_
      rw [Bin.eval,word_exact (by cases i <;> simp <;> omega),
        word_exact (by omega)]
      cases i <;> rfl

end WMI.Search.Dual
