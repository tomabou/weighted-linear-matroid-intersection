import WMI.SearchSpliceStage
import WMI.SearchGeometry

/-!
# Atomic discovery, not a precomputed traversal

At an atom no exchange has both endpoints in the atom. The mate
arc, if present, is either local or an outgoing seed. Source return
records carry row requests in the high mode. Repeated calls are
allowed. In particular a local mate visited directly in the same
stream need not be fresh.

The ten concrete templates below depend on the side, role and
status of a *single* node, never on the path or its length.
-/
namespace WMI.Search.Atom
open WMI.RAM WMI.Search.Splice WMI.Search.Cross

inductive Mode
 | defer (target side : Bool)
 | src (side : Bool)
 | leaf (side : Bool)
 | delay (side : Bool)
 | pair (side : Bool)
 deriving DecidableEq, Repr

def Mode.number : Mode → ℕ
 | .defer false i => i.toNat
 | .defer true i => 2+i.toNat
 | .src i => 4+i.toNat
 | .leaf i => 6+i.toNat
 | .delay i => 8+i.toNat
 | .pair i => 10+i.toNat

def mode (k : ℕ) : Mode :=
  let i := k%2 == 1
  if k<2 then .defer false i
  else if k<4 then .defer true i
  else if k<6 then .src i
  else if k<8 then .leaf i
  else if k<10 then .delay i
  else .pair i

theorem Mode.number_lt (m : Mode) : m.number < 12 := by
  rcases m with ⟨_|_,_|_⟩ | ⟨_|_⟩ | ⟨_|_⟩ | ⟨_|_⟩ | ⟨_|_⟩ <;> decide

theorem Mode.of_number (m : Mode) : mode m.number = m := by
  rcases m with ⟨_|_,_|_⟩ | ⟨_|_⟩ | ⟨_|_⟩ | ⟨_|_⟩ | ⟨_|_⟩ <;> rfl

def source (rows i : Bool) (g : ℕ) : Skeleton :=
  .guard (.source i g) <| .seq (.emit (.frame (.enter i g))) <|
    .seq (if rows then .emit (.row (.source i g)) else .nil)
      (.emit (.frame (.ret (.source i g))))

def target (i : Bool) (g : ℕ) (middle : Skeleton) : Skeleton :=
  .guard (.target i g) <| .seq (.emit (.frame (.expose i g)))
    (.seq middle (.emit (.frame (.ret (.target i g)))))

def template (rows : Bool) (g : ℕ) : Mode → Skeleton
 | .defer false i => .emit (.seed (.source i g))
 | .defer true i => .emit (.seed (.target i g))
 | .src i => source rows i g
 | .leaf i => target i g (.emit (.frame (if i then .success g else .reject false g)))
 | .delay i => target i g (.emit (.seed (.source (!i) g)))
 | .pair i => target i g (source rows (!i) g)

def term (rows : Bool) (desc : Node → Mode) : Token → Skeleton
 | .keep e => .emit (.frame e)
 | .plain v | .cross v => template rows (Parser.label v) (desc v)

def discover (rows : Bool) (desc : Node → Mode) (xs : List Token) (m : Seen) :=
  scan (forest (term rows desc) xs) m

def width : Skeleton → ℕ
 | .nil => 0
 | .emit _ => 1
 | .guard _ p => width p
 | .seq p q => width p + width q

theorem length_bound (p : Skeleton) (m : Seen) : (scan p m).1.length ≤ width p := by
  induction p generalizing m with
  | nil | emit => exact le_rfl
  | guard v p ih =>
    rw [scan,width]
    split
    · exact Nat.zero_le _
    · exact ih _
  | seq p q ih ij =>
    simp only [scan,width,List.length_append]
    exact Nat.add_le_add (ih _) (ij _)

def Local (g : ℕ) : Skeleton → Prop
 | .nil => True
 | .emit x => (request x).2 = g
 | .guard v p => Parser.label v = g ∧ Local g p
 | .seq p q => Local g p ∧ Local g q

def amount : Skeleton → ℕ
 | .nil => 0
 | .emit _ => 6
 | .guard _ p => 8+amount p
 | .seq p q => amount p+amount q

theorem template_ok (rows : Bool) (g : ℕ) (m : Mode) :
    Local g (template rows g m) ∧ width (template rows g m) ≤ 5 ∧
    amount (template rows g m) ≤ 46 := by
  cases rows <;> rcases m with ⟨_|_,_|_⟩ | ⟨_|_⟩ | ⟨_|_⟩ | ⟨_|_⟩ | ⟨_|_⟩ <;>
    simp [template,source,target,width,amount,Local,request,tag,Parser.label,Parser.payload]

theorem bound (rows : Bool) (desc : Node → Mode) (xs : List Token) (m : Seen) :
    (discover rows desc xs m).1.length ≤ 5*xs.length := by
  apply (length_bound _ _).trans
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have h : width (term rows desc x) ≤ 5 := by
      cases x with
      | keep => simp [term,width]
      | plain v | cross v => exact (template_ok _ _ _).2.1
    rw [forest,width,List.length_cons]
    omega

end WMI.Search.Atom
