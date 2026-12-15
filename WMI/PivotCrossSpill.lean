import WMI.PivotBank
import WMI.PivotCrossCaller

/-! # A memory-backed caller save for terminal crossing calls
The compact-tail routine legitimately clobbers the high registers used
by the ordinary register-only caller save. A protected sixteen-word
interval gives the same low-register ABI for either numerical command.
-/
namespace WMI.PivotCache.CrossSpill
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
open WMI.RAM WMI.Packed WMI.PivotCache.Bank
variable {b p k : ℕ} {s t u : State b} {inner : Cmd}

def visible : List Reg :=
  [24,28,34,35,87,88,89,90,91,92,141,163,165,170,178,179]

def slots : List Reg :=
  [24,28,34,35,87,88,245,246,91,92,141,163,165,170,178,179]

def beginSave : List Op := [.mov 245 89,.mov 246 90,.lit 89 1,.mov 90 211]
def beginLoad : List Op := [.lit 89 1,.mov 90 211]
def finishLoad : List Op := [.mov 89 245,.mov 90 246]

def saveBook : List Op := beginSave ++ Bank.dump slots
def loadBook : List Op := beginLoad ++ Bank.fill slots ++ finishLoad

def protect (inner : Cmd) : Cmd := .seq (block saveBook) (.seq inner (block loadBook))

theorem slots_safe : Bank.Safe slots := by
  intro x hx
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> subst x <;> decide

theorem save_exec (pReg : s.reg 211=word b p) (fit : p+16≤2^b) :
    let t := execute saveBook s
    Exec (block saveBook) s 36 t ∧
      Bank.Archive (execute beginSave s) t p slots ∧ Load.Outside s t p 16 := by
  let v := execute beginSave s
  have a : Bank.At v p := ⟨rfl,pReg⟩
  have h := Bank.dump_exec slots slots_safe a fit (fun _ _ => rfl)
  refine ⟨block_exec _ _,?_,?_⟩
  · simpa only [saveBook,execute_append] using h.1
  · exact fun a ha => h.2 a ha

private theorem finish89 (y : State b) : (execute finishLoad y).reg 89=y.reg 245 := rfl
private theorem finish90 (y : State b) : (execute finishLoad y).reg 90=y.reg 246 := rfl
private theorem finish_other (y : State b) (x : Reg) (h₁ : x≠89) (h₂ : x≠90) :
    (execute finishLoad y).reg x=y.reg x := by
  simp [finishLoad,execute_cons,execute_nil,Op.exec,State.put_ne _ _ h₁,State.put_ne _ _ h₂]
private theorem finish_mem (y : State b) : (execute finishLoad y).mem=y.mem := rfl

private theorem finish_values {s y : State b}
    (value : ∀ x∈slots, y.reg x=(execute beginSave s).reg x) :
    ∀ x∈visible, (execute finishLoad y).reg x=s.reg x := by
  have h89 : (execute finishLoad y).reg 89=s.reg 89 :=
    (finish89 y).trans ((value 245 (by unfold slots;decide)).trans rfl)
  have h90 : (execute finishLoad y).reg 90=s.reg 90 :=
    (finish90 y).trans ((value 246 (by unfold slots;decide)).trans rfl)
  have other (x : Reg) (hx : x∈slots) (hl : x≠245) (hr : x≠246) :
      (execute finishLoad y).reg x=s.reg x := by
    obtain ⟨h89,h90⟩ := slots_safe x hx
    refine (finish_other y x h89 h90).trans ((value x hx).trans ?_)
    simp [beginSave,execute_cons,execute_nil,Op.exec,State.put_ne _ _ h90,State.put_ne _ _ h89,
      State.put_ne _ _ hr,State.put_ne _ _ hl]
  intro x hx
  simp only [visible,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst x
  all_goals first | exact h89 | exact h90 |
    exact other _ (by unfold slots;decide) (by decide) (by decide)

theorem load_exec (pReg : t.reg 211=word b p) (H : Bank.Archive (execute beginSave s) t p slots) :
    let u := execute loadBook t
    Exec (block loadBook) t 36 u ∧ u.mem=t.mem ∧ ∀ x∈visible, u.reg x=s.reg x := by
  let v := execute beginLoad t
  have atV : Bank.At v p := ⟨rfl,pReg⟩
  have Hv : Bank.Archive (execute beginSave s) v p slots := H
  obtain ⟨hMem,hr⟩ := Bank.fill_exec slots slots_safe (by unfold slots;decide) atV Hv
  let y := execute (Bank.fill slots) v
  have eq : execute loadBook t=execute finishLoad y := by
    unfold y v loadBook
    rw [execute_append,execute_append]
  have restored (x : Reg) (hx : x∈slots) : y.reg x=(execute beginSave s).reg x :=
    (hr x (slots_safe x hx).2).trans (ite_eq_left hx)
  refine ⟨block_exec _ _,?_,?_⟩
  · exact (congrArg State.mem eq).trans ((finish_mem y).trans hMem)
  · intro x hx
    exact (congrArg (fun st : State b => st.reg x) eq).trans (finish_values restored x hx)

theorem wrap (pReg : s.reg 211=word b p) (fit : p+16≤2^b)
    (run : Exec inner (execute saveBook s) k t)
    (frame : ∀ a : Word b, p≤a.val → a.val<p+16 → t.mem a=(execute saveBook s).mem a)
    (still : t.reg 211=word b p) :
    let u := execute loadBook t
    Exec (protect inner) s (36+(k+36)) u ∧ u.mem=t.mem ∧ ∀ x∈visible, u.reg x=s.reg x := by
  obtain ⟨save,h,_⟩ := save_exec pReg fit
  have HT := h.frame (t:=t) (by exact fit) (by exact frame)
  obtain ⟨load,mem,regs⟩ := load_exec still HT
  exact ⟨.seq save (.seq run load),mem,regs⟩

end WMI.PivotCache.CrossSpill

