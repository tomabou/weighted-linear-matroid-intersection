import WMI.VerifiedReference
open WMI.Reference
open WMI.VerifiedReference

private def independent (r : Nat) (cols : Array Nat) : Bool := Id.run do
  let mut basis : Array Nat := Array.replicate r 0
  for z in cols do
    let mut v := z
    let mut good := false
    for i in [:r] do
      if v.testBit i then
        if basis[i]! == 0 then
          good := true
          basis := basis.set! i v
          break
        else
          v := v ^^^ basis[i]!
    if !good then return false
  return true

private def eligible (a : Input) (ls : Array Nat) : Bool :=
  ls.size == a.rank && ls.all (· < a.weights.size) &&
  independent a.rank (ls.map (a.left[·]!)) &&
  independent a.rank (ls.map (a.right[·]!))

private def weight (a : Input) (ls : Array Nat) : Int :=
  ls.foldl (fun s i => s + a.weights[i]!) 0

private def brute (a : Input) : Option Int := Id.run do
  let mut best := none
  for i in [:1 <<< a.weights.size] do
    let ls := (List.range a.weights.size |>.filter i.testBit).toArray
    if eligible a ls then
      let w := weight a ls
      best := some (max w (best.getD w))
  return best

private def check (a : Input) : Except String Bool :=
  let p : WMI.Contract.Problem F₂ a.rank a.weights.size :=
    ⟨fun i j => bitValue a.left[j.val]! i.val, fun i j => bitValue a.right[j.val]! i.val,
     fun j => a.weights[j.val]!⟩
  let b := brute a
  match runChecked p, b with
  | some none, none => .ok false
  | some (some labels), some w =>
      let ls := (List.ofFn (fun j => (labels j).val)).toArray
      if eligible a ls && weight a ls == w then .ok true
      else .error s!"wrong certificate: {repr a}, {repr ls}, expected {w}"
  | none, _ => .error s!"certificate rejected reference state: {repr a}"
  | _, _ => .error s!"wrong certificate branch: {repr a}, expected {repr b}"

private def rng (seed : UInt32) (k : Nat) : Nat × UInt32 :=
  let s := seed * 1664525 + 1013904223
  ((s.toNat >>> 10) % k, s)

private def draw {α : Type} (n : Nat) (seed : UInt32)
    (gen : UInt32 → α × UInt32) : Array α × UInt32 := Id.run do
  let mut s := seed
  let mut a := #[]
  for _ in [:n] do
    let (x,t) := gen s
    s := t
    a := a.push x
  return (a,s)

private def trials (n : Nat) : Except String (Nat × Nat) := do
  let mut seed : UInt32 := 3993201
  let mut feasible := 0
  let mut infeasible := 0
  for i in [:n] do
    let (r0,s) := rng seed 5
    let r := r0+1
    let (n0,s) := rng s 6
    let n := r+n0
    let (a,s) := draw n s (fun z => rng z (1 <<< r))
    let (b,s) := draw n s (fun z => rng z (1 <<< r))
    let (w,s) := draw n s (fun z => let (x,t) := rng z 31;
                                  (((x : Int)-15)*(if i%11==0 then 65536 else 1),t))
    seed := s
    if ← check ⟨r,a,(if i%5==0 then a else b),(if i%7==0 then Array.replicate n 0 else w)⟩ then
      feasible := feasible+1
    else
      infeasible := infeasible+1
  pure (feasible,infeasible)

def main (args : List String) : IO Unit := do
  let n := args.head?.bind String.toNat? |>.getD 2500
  match trials n with
  | .ok (f,g) => IO.println s!"GF(2) executable dual certificate matched exhaustive optimum on {n} cases: {f} feasible, {g} infeasible."
  | .error e => throw (IO.userError e)
