import WMI.SearchTallProduct

/-!
# Fixed registers for the tall-right numerical call

The active row count, target length, and factor count are unpadded.
The only loaded row tape is the actual source list. A high-register
configuration survives both packed transposes and the product.
-/
namespace WMI.Search.Gather.Tall
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.StepTranspose
variable {b q H k a x y src stride line table d tile buf p : ℕ} {s t u : State b}
variable {K : Type} {enc : K ≃ Fin q} {ids : ℕ → ℕ} {hb : 2^H≤b}
variable {X : Fin a → Fin k → K}

structure Config where
  left : ℕ
  ls : ℕ
  vt : ℕ
  vs : ℕ
  line : ℕ
  table : ℕ
  first : ℕ
  second : ℕ
  tile : ℕ
  lease : ℕ
  dst : ℕ
  up : ℕ

variable {T : Config} {up lease : ℕ}

structure Regs (T : Config) (q a k y H : ℕ) (s : State b) : Prop where
  left : s.reg 212=word b T.left
  ls : s.reg 215=word b T.ls
  output : s.reg 218=word b T.second
  dst : s.reg 219=word b T.dst
  len : s.reg 221=word b y
  up : s.reg 226=word b T.up
  lease : s.reg 230=word b T.lease
  input : Args s T.vt T.vs T.line T.table T.first (T.lease+y*k*q) T.tile H a k

def StatePins (T : Config) (a k y H : ℕ) (s : State b) :=
  s.reg 218=word b T.second ∧ s.reg 219=word b T.dst ∧ s.reg 220=word b T.tile ∧
  s.reg 221=word b y ∧ s.reg 222=word b H ∧ s.reg 225=word b T.table ∧
  s.reg 227=word b (2^H) ∧ s.reg 229=word b k ∧ s.reg 231=word b a

def keep (s t : State b) :=
  ∀ i : Reg, Saved i → i.val<232 → t.reg i=s.reg i

theorem Regs.stable (pins : Regs T q a k y H s) (fr : keep s t) :
    Regs T q a k y H t := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals
    rw [fr _ (by unfold Saved;decide) (by decide)]
    first | exact pins.left | exact pins.ls | exact pins.output | exact pins.dst | exact pins.len
          | exact pins.up | exact pins.lease | exact pins.input.src | exact pins.input.step
          | exact pins.input.line | exact pins.input.table | exact pins.input.compact
          | exact pins.input.out | exact pins.input.work | exact pins.input.size
          | exact pins.input.depth | exact pins.input.rows | exact pins.input.terms

def leftInit (q : ℕ) : List Op :=
  [.lit 185 q,.lit 186 1,.mov 199 212,.mov 200 225,.mov 201 225,
   .mov 202 221,.mov 203 85,.mov 204 215,.lit 205 q,.mov 206 230]
def leftCode (q : ℕ) := Cmd.seq (block (leftInit q)) IndexCopy.rectangle

def launch (q : ℕ) : List Op :=
  dims q ++ Rect.ceilSetup ++
  [.mov 255 230,.mov 120 226,.lit 124 0,.alu .mul 125 221 85,
   .alu .mul 50 85 14,.alu .add 50 125 50,.mov 127 221,.mov 128 85,.mov 129 14,
   .mov 229 85,.mov 231 224]

def next : List Op :=
  [.mov 216 149,.mov 217 150,.mov 223 225,.mov 214 218,.mov 213 219,
   .mov 224 221,.mov 85 231]
def finish : List Op := [.mov 224 231,.mov 85 229]

theorem left_ready (pins : Regs T q a k y H s) :
    IndexCopy.RectArgs (execute (leftInit q) s) q T.left T.table T.table T.ls q T.lease y k :=
  ⟨rfl,rfl,pins.left,pins.input.table,pins.input.table,pins.len,pins.input.terms,pins.ls,rfl,pins.lease⟩

theorem left_saves (q : ℕ) (i : Reg) (hi : Saved i) :
    Rows.saves i (leftCode q)=true := by
  have avoid (j : Reg) (hj : 180≤j.val ∧ j.val≤210) : i≠j := by
    rintro rfl;unfold Saved at hi;omega
  have recOK := IndexCopy.rect_saves i (by unfold Saved at hi;omega)
  simp [leftCode,leftInit,Rows.saves,Rows.silent,block,recOK,
    avoid 185 (by decide),avoid 186 (by decide),avoid 199 (by decide),avoid 200 (by decide),
    avoid 201 (by decide),avoid 202 (by decide),avoid 203 (by decide),avoid 204 (by decide),
    avoid 205 (by decide),avoid 206 (by decide)]

theorem launch_ready (pins : Regs T q a k y H s)
    (R : Planes.Room b q T.first (T.lease+y*k*q) T.tile H a k) :
    let t := execute (launch q) s
    Call.Args t (word b T.lease) (y*k+k*Rows.parts a (2^H)) T.up 0 (y*k)
      y k (Rows.parts a (2^H)) ∧ StatePins T a k y H t ∧ t.mem=s.mem ∧ t.reg 211=s.reg 211 := by
  have A := pins.input
  have cold : Rect.ColdArgs (execute (dims q) s) T.first (T.lease+y*k*q) T.tile q H a k :=
    ⟨A.compact,A.out,A.work,rfl,A.rows,A.terms,A.size,A.depth⟩
  have lhs := (Rect.ceil_args cold R.lanes R.xyz R.xyy).zparts
  let v := execute Rect.ceilSetup (execute (dims q) s)
  change v.reg 14=_ at lhs
  intro t
  unfold t launch
  rw [execute_append,execute_append]
  refine ⟨⟨pins.lease,?_,pins.up,rfl,?_,pins.len,A.terms,lhs⟩,
      ⟨pins.output,pins.dst,A.work,pins.len,A.depth,A.table,A.size,A.terms,A.rows⟩,rfl,rfl⟩
  · change Bin.eval .add (Bin.eval .mul (s.reg 221) (s.reg 85)) (Bin.eval .mul (s.reg 85) (v.reg 14))=_
    rw [pins.len,A.terms,lhs,wMul,wMul,wAdd]
  · change Bin.eval .mul (s.reg 221) (s.reg 85)=_
    rw [pins.len,A.terms,wMul]

theorem next_ready (state : StatePins T a k y H s)
    (ptr : s.reg 149=word b p) (step : s.reg 150=word b stride) :
    Args (execute next s) p stride T.table T.table T.second T.dst T.tile H y a := by
  obtain ⟨o,d,t,l,h,u,f,_,n⟩ := state
  exact ⟨ptr,step,u,u,o,d,t,f,h,l,n⟩

end WMI.Search.Gather.Tall
