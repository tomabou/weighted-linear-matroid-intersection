import WMI.RankCompression

/-!
Executable *scalar* Gabow–Xu reference over GF(2). Permanent columns are
column-major bit vectors; temporary singleton columns are implicit basis
columns. The unbounded naturals/integers here are not Word-RAM words.
No asymptotic or whole-program correctness theorem is asserted in this file.
-/
namespace WMI.Reference

structure Input where
  rank : Nat
  left : Array Nat
  right : Array Nat
  weights : Array Int
  deriving Repr, Inhabited

inductive Outcome where
  | basis (labels : Array Nat)
  | noCommonBasis
  | invalidInput
  | internalError (reason : String)
  deriving Repr, Inhabited, BEq

structure Endpoint where
  right : Bool
  label : Nat
  deriving Repr, Inhabited, BEq

def Endpoint.mate (v : Endpoint) : Endpoint := ⟨!v.right, v.label⟩

structure Dictionary where
  basis : Array Nat
  col : Array Nat
  deriving Repr, Inhabited

def Dictionary.slot? (d : Dictionary) (l : Nat) : Option Nat :=
  (List.range d.basis.size).find? (fun i => d.basis[i]! == l)

def Dictionary.entry (d : Dictionary) (i label : Nat) : Bool :=
  (d.col[label]?.getD 0).testBit i

def Dictionary.pivot (d : Dictionary) (leave enter : Nat) : Option Dictionary := do
  let i ← d.slot? leave
  if (d.slot? enter).isSome || enter >= d.col.size || !d.entry i enter then none
  else
    let u := d.col[enter]! ^^^ (1 <<< i)
    pure ⟨d.basis.set! i enter, d.col.map (fun z => if z.testBit i then z ^^^ u else z)⟩

def Dictionary.parallelCopies (d : Dictionary) (m : Nat) : Dictionary :=
  ⟨(List.range d.basis.size |>.map (m + ·)).toArray, d.col⟩

structure State where
  n : Nat
  a : Dictionary
  b : Dictionary
  goal : Array Int
  current : Array Int
  px : Array Int
  py : Array Int
  tx : Array Nat
  ty : Array Nat
  paired : Array Bool
  top : Nat
  deriving Repr, Inhabited

def State.rank (s : State) : Nat := s.a.basis.size
def State.permanent (s : State) : Nat := s.goal.size
def State.width (s : State) : Nat := s.permanent + s.rank
def State.table (s : State) (right : Bool) := if right then s.b else s.a
def State.price (s : State) (v : Endpoint) : Int :=
  if v.right then s.py[v.label]! else s.px[v.label]!
def State.priority (s : State) (v : Endpoint) : Nat :=
  if v.right then s.ty[v.label]! else s.tx[v.label]!
def State.setPrice (s : State) (v : Endpoint) (x : Int) : State :=
  if v.right then { s with py := s.py.set! v.label x } else {s with px := s.px.set! v.label x}
def State.setPriority (s : State) (v : Endpoint) (t : Nat) : State :=
  if v.right then {s with ty := s.ty.set! v.label t} else {s with tx := s.tx.set! v.label t}
def State.gap (s : State) (j : Nat) : Int := s.px[j]! + s.py[j]! - s.current[j]! + 1
def State.full (s : State) : Bool := s.a.basis.all (· < s.permanent)

def boot (a : Input) : Option State := do
  let n := a.weights.size
  let r := a.rank
  if a.left.size != n || a.right.size != n ||
      !(a.left.all (· < (1 <<< r))) || !(a.right.all (· < (1 <<< r))) then none else
    let m := n+r
    let b := (List.range r |>.map (n + ·)).toArray
    let eye := (List.range r |>.map (fun i => 1 <<< i)).toArray
    let w := a.weights.foldl (fun w x => max w x.natAbs) 0
    let wpad : Int := -(2 * (r : Int) * (w : Int) + 1)
    let goal := (a.weights ++ Array.replicate r wpad).map (· * ((r : Int)+1))
    pure {n, a := ⟨b, a.left ++ eye⟩, b := ⟨b, a.right ++ eye⟩, goal,
          current := Array.replicate m 0, px := Array.replicate (m+r) 0,
          py := Array.replicate (m+r) 0, tx := Array.replicate (m+r) 1,
          ty := Array.replicate (m+r) 0, paired := (List.range m |>.map (fun i => decide (i >= n))).toArray, top := 1}

def copied (p : Array Int) (basis : Array Nat) (m : Nat) : Array Int := Id.run do
  let mut q := p
  for i in [:basis.size] do
    q := q.set! (m+i) p[basis[i]!]!
  return q.map (fun x => 2*x+1)

def signedBit (x : Int) (i : Nat) : Int :=
  if !x.natAbs.testBit i then 0 else if x < 0 then -1 else 1

def startScale (s : State) (bit : Nat) : State :=
  let m := s.permanent
  {s with a := s.a.parallelCopies m, b := s.b.parallelCopies m,
          current := (List.range m |>.map (fun i => 2*s.current[i]! + signedBit s.goal[i]! bit)).toArray,
          px := copied s.px s.a.basis m, py := copied s.py s.b.basis m,
          tx := Array.replicate s.width 1, ty := Array.replicate s.width 0, top := 1,
          paired := Array.replicate m false}

def crossCandidates (s : State) (e : Endpoint) : List Nat :=
  if e.right then
    (List.range s.rank).filterMap (fun i =>
      if s.b.entry i e.label then some s.b.basis[i]! else none)
  else
    match s.a.slot? e.label with
    | none => []
    | some i =>
      (List.range s.permanent).filter (fun j => (s.a.slot? j).isNone && s.a.entry i j)

structure Search where
  s : State
  roots : List Nat
  stack : Array Endpoint
  usedL : Array Bool
  usedR : Array Bool
  deriving Inhabited

def target? (k : Search) (e : Endpoint) : Option Endpoint :=
  (crossCandidates k.s e).foldl (fun best j =>
    let f : Endpoint := ⟨e.right,j⟩
    let spent := if e.right then k.usedR[j]! else k.usedL[j]!
    if spent || k.s.price e != k.s.price f then best else
      match best with
      | none => some f
      | some h =>
        if k.s.priority f > k.s.priority h ||
           (k.s.priority f == k.s.priority h && f.label < h.label)
        then some f else best) none

def Search.consume (k : Search) (f : Endpoint) : Search :=
  if f.right then {k with usedR := k.usedR.set! f.label true}
             else {k with usedL := k.usedL.set! f.label true}

inductive SearchResult where
  | terminal (k : Search) | exhausted (s : State) | fuel
  deriving Inhabited

def search : Nat → Search → SearchResult
  | 0, _ => .fuel
  | fuel+1, k =>
    if k.stack.isEmpty then
      match k.roots with
      | [] => .exhausted k.s
      | j :: js => search fuel { k with roots := js, stack := #[⟨false,j⟩] }
    else
      let e := k.stack[k.stack.size-1]!
      match target? k e with
      | some f =>
        let k := k.consume f
        if f.label >= k.s.permanent then .terminal {k with stack := k.stack.push f}
        else if !f.right && k.s.gap f.label != 0 then
          search fuel {k with s := k.s.setPrice f (k.s.price f - 1)}
        else
          search fuel {k with stack := (k.stack.push f).push f.mate}
      | none =>
        if e.label >= k.s.permanent then search fuel {k with stack := k.stack.pop}
        else
          let s := k.s
          let s' := {s with px := s.px.set! e.label (s.px[e.label]! - 1),
                            py := s.py.set! e.label (s.py[e.label]! + 1), top := s.top+1}
          let s' := (s'.setPriority e s.top).setPriority e.mate (s.top+1)
          search fuel {k with stack := k.stack.pop.pop, s := s'}

def complete (k : Search) : Except String Search := do
  let p := k.stack
  if p.size % 4 != 0 || p.size < 4 then throw "malformed path"
  let mut s := k.s
  for i in [:p.size/2] do
    let e := p[2*i]!
    let f := p[2*i+1]!
    let d := s.table e.right
    let leave := if e.right then f.label else e.label
    let enter := if e.right then e.label else f.label
    let some d' := d.pivot leave enter | throw "invalid pivot"
    if s.price e != s.price f then throw "pivot no longer tight"
    s := if e.right then { s with b := d' } else { s with a := d' }
    if e.label < s.permanent then
      s := s.setPrice e (s.price e + if e.right then 1 else -1)
      let t := s.priority e.mate + 1
      s := {s.setPriority e t with top := max s.top t}
    if f.label < s.permanent then s := {s with paired := s.paired.set! f.label (!s.paired[f.label]!)}
  return { k with stack := #[], s }

def stepLoop (fuel : Nat) : Search → Nat → Except String State
  | _, 0 => throw "step completion budget exhausted"
  | k, rounds + 1 =>
    match search fuel k with
    | .fuel => .error "search budget exhausted"
    | .exhausted s => .ok s
    | .terminal found => do
      let next ← complete found
      stepLoop fuel next rounds

def augmentStep (s : State) : Except String State :=
  let roots := s.a.basis.toList.filter (· >= s.permanent)
  let k : Search := ⟨s, roots, #[], Array.replicate s.width false, Array.replicate s.width false⟩
  stepLoop (8*(s.width+1)) k (s.rank+2)

structure Arc where
  src : Endpoint
  dest : Endpoint
  length : Int
  deriving Inhabited

def arcs (s : State) : Array Arc := Id.run do
  let mut out := #[]
  for j in [:s.permanent] do
    if s.paired[j]! then out := out.push ⟨⟨true,j⟩,⟨false,j⟩,0⟩
    else out := out.push ⟨⟨false,j⟩,⟨true,j⟩,s.gap j⟩
    if (s.a.slot? j).isNone then
      for i in [:s.rank] do
        if s.a.entry i j then
          let p := s.a.basis[i]!
          out := out.push ⟨⟨false,p⟩,⟨false,j⟩, s.px[p]! - s.px[j]!⟩
    if (s.b.slot? j).isNone then
      for i in [:s.rank] do
        if s.b.entry i j then
          let p := s.b.basis[i]!
          out := out.push ⟨⟨true,j⟩,⟨true,p⟩,s.py[p]! - s.py[j]!⟩
  return out

def index (w : Nat) (v : Endpoint) : Nat :=
  if v.right then w + v.label else v.label

/-- Dense reference Hungarian adjustment using bounded shortest distances. -/
def adjust (s : State) : Except String State := do
  let m := s.width
  let sentinel : Int := 5*s.rank+1
  let edges := arcs s
  if edges.any (·.length < 0) then throw "negative reduced slack"
  let mut d := Array.replicate (2*m) sentinel
  for j in s.a.basis do
    if j >= s.permanent then d := d.set! j 0
  for _ in [:(2*m)] do
    let mut changed := false
    for e in edges do
      let u := index m e.src
      let v := index m e.dest
      let k := d[u]! + e.length
      if k < d[v]! then
        d := d.set! v k
        changed := true
    if !changed then break
  let bound := s.b.basis.foldl
    (fun k j => if j >= s.permanent then min k d[m+j]! else k) sentinel
  if bound <= 0 || bound == sentinel then throw "no positive finite Hungarian adjustment"
  let mut out := s
  for i in [:m] do
    let u := bound - min bound d[i]!
    let v := bound - min bound d[m+i]!
    let l := s.tx[i]! + u.toNat * (s.top+1)
    let r := s.ty[i]! + v.toNat * (s.top+1)
    out := {out with
      px := out.px.set! i (s.px[i]! - u)
      py := out.py.set! i (s.py[i]! + v)
      tx := out.tx.set! i l
      ty := out.ty.set! i r}
  let keys := out.tx.toList ++ out.ty.toList
  return {out with
    tx := out.tx.map (WMI.compress keys)
    ty := out.ty.map (WMI.compress keys)
    top := keys.length}

def scaleLoop : Nat → State → Except String State
  | 0, _ => .error "scale budget exhausted"
  | fuel+1, s => do
    let u ← augmentStep s
    if u.full then pure u else
      let v ← adjust u
      scaleLoop fuel v

def runFrom (a : Input) (init : State) : Except String State := do
  if a.rank == 0 then return init
  let top := init.goal.foldl (fun m z => max m z.natAbs) 0
  let mut s := init
  for bit in (List.range (top.log2 + 1)).reverse do
    s ← scaleLoop (a.rank*2+3) (startScale s bit)
  return s

def runState (a : Input) : Except String State := do
  let some init := boot a | throw "invalid input"
  runFrom a init

def run (a : Input) : Outcome :=
  match boot a with
  | none => .invalidInput
  | some init =>
    match runFrom a init with
    | .error e => .internalError e
    | .ok s =>
      if s.a.basis.any (· >= s.n) then .noCommonBasis else .basis s.a.basis

end WMI.Reference
