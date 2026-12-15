import WMI.SearchClinicDeck

/-! # Construct the nine-word two-orientation dispatch header
K and lanes are recovered from the two side descriptors.  The two table
pointers use the record widths of the actual packed crossing. -/
namespace WMI.Search.Build.Band.Clinic
open WMI.RAM WMI.Packed.Walk WMI.Search.Gather WMI.Search.Nested.Dispatch
open WMI.GX.Net.Lane Suffix
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {b r H addr C K line : ℕ} {s : State b} {M₀ M₁ : Meta} {B₀ B₁ : Panel b}

def headerPins : List Reg := [53,54,55,56,57,58,59,56,60]

def headerOps : List Op :=
  [.lit 87 1,.mov 88 92,.lit 61 2,
   .alu .mul 53 61 140,.alu .add 53 43 53,
   .lit 54 105,.alu .add 54 92 54,.alu .mul 56 61 137,
   .alu .add 58 213 136,.alu .mul 58 61 58,.alu .add 58 54 58,
   .alu .add 62 135 87,.alu .mul 62 213 62,.alu .add 58 58 62,
   .lit 55 (beginAt false+5),.alu .add 55 92 55,.load 55 55,
   .lit 57 (beginAt false+10),.alu .add 57 92 57,.load 57 57,
   .lit 59 (beginAt true+5),.alu .add 59 92 59,.load 59 59,
   .lit 60 (beginAt true+10),.alu .add 60 92 60,.load 60 60]

def header : Cmd := .seq (block headerOps) (block (stores headerPins))

private theorem headerFrame (s : State b) (j : Reg) (hj : survives j) :
    (execute headerOps s).reg j=s.reg j := by
  have hz : ∀ i : Reg, 53 ≤ i.val → i.val ≤ 88 → j≠i := by
    intro i hi le eq
    subst i
    unfold survives at hj
    omega
  apply WMI.PivotCache.Move.Preserves.value (block_exec _ _)
  simp only [headerOps,block,WMI.PivotCache.Move.Preserves]
  repeat' first | exact True.intro | exact hz _ (by decide) (by decide) | constructor

theorem header_exec (mark : s.reg 92=word b addr) (left : s.reg 43=word b line)
    (ext : s.reg 140=word b K) (L : s.reg 137=word b (2^H))
    (width : s.reg 136=word b b) (digits : s.reg 135=word b (planes r))
    (count : s.reg 213=word b C)
    (ws₀ : Lanes.Written s (addr+beginAt false) (M₀.header B₀))
    (ws₁ : Lanes.Written s (addr+beginAt true) (M₁.header B₁))
    (tbl₀ : B₀.table=addr+105)
    (tbl₁ : B₁.table=addr+105+2*(C+b)+C*(planes r+1))
    (lanes₀ : B₀.slots.L=2^H) (lanes₁ : B₁.slots.L=2^H)
    (room : addr+9<2^b) :
    ∃ t, Exec header s 44 t ∧
      Lanes.Written t addr ((⟨addr,line+K,B₀,B₁⟩:Dual.Twin b).header (line+2*K)) ∧
      Parser.Frame s t addr 9 ∧ ∀ i, survives i → t.reg i=s.reg i := by
  let u := execute headerOps s
  have dest : u.reg 53=word b (line+2*K) := by
    change Bin.eval .add (s.reg 43) (Bin.eval .mul (word b 2) (s.reg 140))=_
    rw [left,ext,wMul,wAdd]
  have p : u.reg 54=word b B₀.table := by
    change Bin.eval .add (s.reg 92) (word b 105)=_
    rw [mark,wAdd,tbl₀]
  have slots : u.reg 56=word b (2*2^H) := by
    change Bin.eval .mul (word b 2) (s.reg 137)=_
    rw [L,wMul]
  have q : u.reg 58=word b B₁.table := by
    change Bin.eval .add (Bin.eval .add (u.reg 54)
      (Bin.eval .mul (word b 2) (Bin.eval .add (s.reg 213) (s.reg 136))))
      (Bin.eval .mul (s.reg 213) (Bin.eval .add (s.reg 135) (word b 1)))=_
    rw [p,count,width,digits,wAdd,wMul,wAdd,wAdd,wMul,wAdd,tbl₀,tbl₁]
  have read (side : Bool) (k : ℕ) :
      s.mem (Bin.eval .add (s.reg 92) (word b (beginAt side+k))) =
      s.mem (word b (addr+beginAt side+k)) := by
    rw [mark,wAdd,Nat.add_assoc]
  have moves : Moves u headerPins ((⟨addr,line+K,B₀,B₁⟩:Dual.Twin b).header (line+2*K)) := by
    refine ⟨dest,p,(read false 5).trans ws₀.2.2.2.2.2.1,?_,
      (read false 10).trans ws₀.2.2.2.2.2.2.2.2.2.2.1,q,(read true 5).trans ws₁.2.2.2.2.2.1,
      ?_,(read true 10).trans ws₁.2.2.2.2.2.2.2.2.2.2.1,trivial⟩
    · exact slots.trans (by dsimp;rw [lanes₀])
    · exact slots.trans (by dsimp;rw [lanes₁])
  obtain ⟨wr,fr,rg⟩ := stores_written moves (by simp only [headerPins,can];decide)
    rfl mark room
  have guard (i : Reg) (hi : survives i) : i≠88 := by
    rintro rfl
    exact (by unfold survives;decide : ¬survives 88) hi
  exact ⟨_,.seq (block_exec _ _) (block_exec _ _),wr,fr,
    fun i hi => (rg _ (guard i hi)).trans (headerFrame s i hi)⟩

end WMI.Search.Build.Band.Clinic
