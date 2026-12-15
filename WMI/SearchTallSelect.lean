import WMI.SearchNumericInstall
import WMI.StepPriorityRows

/-!
# Compacting exactly the selected source rows

A row is copied as ceil(k/L) packets, where k is the live factor count;
a larger inter-row stride is allowed in the persistent image. No
unselected row between the first and last request is read. The same
instruction stream handles an empty history.
-/
namespace WMI.Search.Gather.Tall
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.StepTranspose
variable {b q H k a x y src stride line table d tile buf p : ℕ} {s t u : State b}
variable {K : Type} {enc : K ≃ Fin q} {ids : ℕ → ℕ} {hb : 2^H≤b}
variable {X : Fin a → Fin k → K}

def source (enc : K ≃ Fin q) (s : State b) (src stride H : ℕ) (hb : 2^H≤b)
    (ids : ℕ → ℕ) (X : Fin a → Fin k → K) :=
  ∀ i : Fin a, ∀ j : Fin k,
    Enc (Image.codec enc) s (word b (src+ids i.val*stride+(j.val/2^H)*q))
      (PlaneFlush.lane j (Nat.two_pow_pos H) hb) (X i j)

structure Args (s : State b) (src stride line table buf d tile H a k : ℕ) : Prop where
  src : s.reg 216=word b src
  step : s.reg 217=word b stride
  line : s.reg 223=word b line
  table : s.reg 225=word b table
  compact : s.reg 214=word b buf
  out : s.reg 213=word b d
  work : s.reg 220=word b tile
  size : s.reg 227=word b (2^H)
  depth : s.reg 222=word b H
  rows : s.reg 224=word b a
  terms : s.reg 85=word b k

def dims (q : ℕ) : List Op :=
  [.mov 10 214,.mov 11 213,.mov 12 220,.lit 13 q,.mov 14 224,.mov 15 85,.mov 16 227,.mov 17 222]

def rect : List Op :=
  [.mov 185 13,.lit 186 1,.mov 199 216,.mov 200 223,.mov 201 225,.mov 202 224,
   .mov 203 15,.mov 204 217,.mov 205 13,.mov 206 214]
def bind (q : ℕ) := dims q ++ Rect.ceilSetup ++ rect
def copy (q : ℕ) := Cmd.seq (block (bind q)) IndexCopy.rectangle

def transposeArgs (q : ℕ) : List Op :=
  [.mov 6 214,.mov 7 213,.mov 8 224,.mov 9 85,.mov 12 220,.lit 13 q,.mov 16 227,.mov 17 222]

def Saved (i : Reg) := 63 ≤ i.val ∧ i.val<180 ∨ 210 < i.val

theorem copy_preserves (q : ℕ) (i : Reg) (hi : Saved i) :
    Rows.saves i (copy q)=true := by
  have avoid (j : Reg) (hj : j.val<63 ∨ 180≤j.val ∧ j.val≤210) : i≠j := by
    rintro rfl;unfold Saved at hi;omega
  have rectOK := IndexCopy.rect_saves i (by unfold Saved at hi;omega)
  simp [copy,bind,dims,Rect.ceilSetup,rect,Rows.saves,Rows.silent,block,rectOK,
    avoid 10 (by decide),avoid 11 (by decide),avoid 12 (by decide),avoid 13 (by decide),
    avoid 14 (by decide),avoid 15 (by decide),avoid 16 (by decide),avoid 17 (by decide),
    avoid 18 (by decide),avoid 185 (by decide),avoid 186 (by decide),
    avoid 199 (by decide),avoid 200 (by decide),avoid 201 (by decide),avoid 202 (by decide),
    avoid 203 (by decide),avoid 204 (by decide),avoid 205 (by decide),avoid 206 (by decide)]

theorem Args.frame (A : Args s src stride line table buf d tile H a k)
    (mem : ∀ i : Reg, Saved i → t.reg i=s.reg i) : Args t src stride line table buf d tile H a k := by
  constructor
  all_goals rw [mem _ (by unfold Saved;decide)]
  all_goals first | exact A.src | exact A.step | exact A.line | exact A.table | exact A.compact | exact A.out | exact A.work | exact A.size | exact A.depth | exact A.rows | exact A.terms

theorem bind_ready (A : Args s src stride line table buf d tile H a k)
    (R : Planes.Room b q buf d tile H a k) :
    IndexCopy.RectArgs (execute (bind q) s) q src line table stride q buf a (Rows.parts k (2^H)) := by
  have cold : Rect.ColdArgs (execute (dims q) s) buf d tile q H a k :=
    ⟨A.compact,A.out,A.work,rfl,A.rows,A.terms,A.size,A.depth⟩
  have parts := Rect.ceil_args cold R.lanes R.xyz R.xyy
  rw [bind,execute_append,execute_append]
  exact ⟨rfl,rfl,A.src,A.line,A.table,A.rows,parts.yparts,A.step,rfl,A.compact⟩

theorem transpose_ready (A : Args s src stride line table buf d tile H a k) :
    Planes.Args (execute (transposeArgs q) s) buf d tile q H a k :=
  ⟨A.compact,A.out,A.rows,A.terms,A.work,rfl,A.size,A.depth⟩

def copyTicks (q a k H : ℕ) := 25 + IndexCopy.rectCost q a (Rows.parts k (2^H))

theorem selected (A : Args s src stride line table buf d tile H a k)
    (R : Planes.Room b q buf d tile H a k)
    (room : IndexCopy.RectRoom b q src line table stride q buf a (Rows.parts k (2^H)) ids id)
    (ri : IndexCopy.Index s line a ids) (ci : IndexCopy.Index s table (Rows.parts k (2^H)) id)
    (I : source enc s src stride H R.lanes ids X) :
    ∃ u, Exec (copy q) s (copyTicks q a k H) u ∧
      WMI.PivotCache.Gather.Outside s u buf (a*(Rows.parts k (2^H)*q)) ∧
      Args u src stride line table buf d tile H a k ∧
      Planes.FieldImage enc u buf H a k R.lanes X := by
  obtain ⟨t,run,_,frame,tape⟩ := IndexCopy.rect_exec (bind_ready A R) room ri ci
  have code : Exec (copy q) s (copyTicks q a k H) t := .seq (block_exec _ s) run
  refine ⟨_,code,frame,A.frame (fun i hi => Rows.saved code _ (copy_preserves q i hi)),?_⟩
  intro i j z
  have old := I i j z
  have hj : j.val/(2^H) < Rows.parts k (2^H) := PanelWalk.covers (Nat.two_pow_pos H) j
  have read := tape _ i.isLt _ hj _ (enc z).isLt
  change t.mem _=s.mem _ at read
  unfold Rect.slot
  unfold hit slot Image.codec at old ⊢
  dsimp only at old ⊢
  rw [wAdd] at old ⊢
  rw [show buf+(i.val*Rows.parts k (2^H)+j.val/(2^H))*q+(enc z).val =
    buf+i.val*(Rows.parts k (2^H)*q)+(j.val/(2^H))*q+(enc z).val by ring]
  rw [read]
  exact old

end WMI.Search.Gather.Tall
