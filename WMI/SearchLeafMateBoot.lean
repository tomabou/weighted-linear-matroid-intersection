import WMI.SearchLeafMateImage

/-! Cold-input memory dimensions determine the hot weight, signed price,
and actual inverse table addresses. Leaf bootstrap does not clobber the
outer trial registers; only the explicit leased destination gets writes. -/
namespace WMI.Search.LeafCursor.MateTape
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Contract WMI.Cost
open WMI.PivotCache WMI.PivotCache.Seed WMI.PivotCache.Rebase
variable {b r n p : ℕ} {s t : State b}

def setup : List Op :=
  [.lit 115 0,.lit 124 1,.lit 125 2,.lit 126 4,.lit 127 8,
   .alu .add 122 203 204,.alu .add 116 122 203,.mov 121 203,.alu .add 118 207 122,
   .lit 131 3,.alu .mul 119 122 131,.alu .add 119 207 119,
   .lit 131 11,.alu .mul 117 122 131,.alu .add 117 207 117,
   .lit 131 13,.alu .mul 131 203 131,.alu .add 117 117 131,
   .alu .mul 131 203 116,.alu .add 117 117 131,.alu .add 117 117 131,.alu .add 117 117 116,
   .mov 120 234]

def launch : List Op := Cold.boot ++ setup

def raw : Cmd := .seq (block launch) code

def spill : List Op := [.mov 132 220,.mov 133 225]
def restore : List Op := [.mov 220 132,.mov 225 133]
def native : Cmd := .seq (block spill) (.seq raw (block restore))

def Shield (j : Reg) : Prop :=
  j=52 ∨ j=90 ∨ j=91 ∨ j=141 ∨ j=163 ∨ j=165 ∨ j=170 ∨ j=178 ∨ j=179

def Protected (j : Reg) : Prop := j=220 ∨ j=225 ∨ Shield j

theorem args (hr : s.mem (word b 0)=word b r) (hn : Bank.Header s n)
    (base : s.reg 234=word b p) :
    let t := execute launch s
    Args t 0 (cols r n) (SlotsInit.inv false r n) (First.layout r n).wt (keybase r n) p r (n+r) ∧
      t.mem=s.mem := by
  let u := execute Cold.boot s
  intro v
  have a : u.reg 207=word b (Cold.scratch r n) := by
    change Bin.eval .add (Bin.eval .add (Bin.eval .add (word b 2) (s.mem (word b 1)))
      (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1))))
      (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1)))=_
    rw [show s.mem (word b 1)=_ from hn,hr,wAdd,wMul,wAdd,wAdd]
    rfl
  have hd₀ : u.reg 203=word b r := hr
  have hd₁ : u.reg 204=word b n := hn
  let t := execute setup u
  have eq : v=t := execute_append _ _ _
  rw [eq]
  have real : t.reg 122=word b (n+r) := by
    change Bin.eval .add (u.reg 203) (u.reg 204)=_
    rw [hd₀,hd₁,wAdd,Nat.add_comm]
  have c : t.reg 116=word b (cols r n) := by
    change Bin.eval .add (t.reg 122) (u.reg 203)=_
    rw [real,hd₀,wAdd,Nat.add_comm]
  have W : t.reg 118=word b (First.layout r n).wt := by
    change Bin.eval .add (u.reg 207) (t.reg 122)=_
    rw [a,real,wAdd]
    rfl
  have K : t.reg 119=word b (keybase r n) := by
    change Bin.eval .add (u.reg 207) (Bin.eval .mul (t.reg 122) (word b 3))=_
    rw [a,real,wMul,wAdd]
    change word b (Cold.scratch r n+(n+r)*3)=word b (Cold.scratch r n+(n+r)+(n+r)+(n+r))
    congr 1
    omega
  have inv : t.reg 117=word b (SlotsInit.inv false r n) := by
    let work := Bin.eval .add (u.reg 207) (Bin.eval .mul (t.reg 122) (word b 11))
    let basis := Bin.eval .add work (Bin.eval .mul (u.reg 203) (word b 13))
    let block := Bin.eval .mul (u.reg 203) (t.reg 116)
    change Bin.eval .add (Bin.eval .add (Bin.eval .add basis block) block) (t.reg 116)=_
    unfold basis work block
    rw [a,real,hd₀,c,wMul,wMul,wMul,wAdd,wAdd,wAdd,wAdd,wAdd,Nat.mul_comm (n+r) 11,Nat.mul_comm r 13]
    unfold SlotsInit.inv SlotsInit.index Seed.limit Seed.second Seed.first Slots.base
    dsimp
    congr 1
    omega
  exact ⟨⟨rfl,c,inv,W,K,base,hd₀,real,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem launch_saves (j : Reg)
    (h : Shield j) :
    Rows.saves j (block launch)=true := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem raw_saves (j : Reg)
    (h : Shield j) :
    Rows.saves j raw=true := by
  have E := launch_saves j h
  have D : Rows.saves j code=true := by
    apply code_saves
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  simp [raw,Rows.saves,E,D]

theorem run_raw {V : ℕ→Value} (hr : s.mem (word b 0)=word b r) (hn : Bank.Header s n)
    (base : s.reg 234=word b p)
    (I : Input s 0 (cols r n) (SlotsInit.inv false r n) (First.layout r n).wt (keybase r n) (n+r) V)
    (R : Room b 0 (cols r n) (SlotsInit.inv false r n) (First.layout r n).wt (keybase r n) p r (n+r)) :
    ∃ t k, Exec raw s k t ∧ k≤33+36*cols r n ∧ Tape t 0 (cols r n) p r (n+r) V ∧
      Frame s t p (2*cols r n) ∧
      (∀ j, Shield j → t.reg j=s.reg j) := by
  obtain ⟨Q,H⟩ := args hr hn base
  have K : Input (execute launch s) 0 (cols r n) (SlotsInit.inv false r n)
      (First.layout r n).wt (keybase r n) (n+r) V := by
    intro j hj lo
    have Z := I j hj lo
    exact ⟨(congrFun H _).trans Z.slot, (congrArg Signed.dec (congrFun H _)).trans Z.liveWt,
      (congrArg Signed.dec (congrFun H _)).trans Z.liveLP,
      (congrArg Signed.dec (congrFun H _)).trans Z.liveRP,Z.slotFit,Z.gapFit,Z.wtFit⟩
  obtain ⟨t,k,ex,bill,out,fr⟩ := write Q K R
  have E : Exec raw s (launch.length+k) t := .seq (block_exec _ _) ex
  refine ⟨t,_,E,?_,out,fun z hz => (fr z hz).trans (congrFun H z),?_⟩
  · have C : launch.length=32 := rfl
    omega
  · exact fun j h => Rows.saved E j (raw_saves j h)


theorem spill_kept (i : Reg) (H : i=132 ∨ i=133) : Rows.saves i raw=true := by
  have h₀ : Rows.saves i (block launch)=true := by rcases H with rfl|rfl <;> decide
  have h₁ : Rows.saves i code=true := by
    apply code_saves
    rcases H with rfl|rfl <;> decide
  simp [raw,Rows.saves,h₀,h₁]

theorem run {V : ℕ→Value} (hr : s.mem (word b 0)=word b r) (hn : Bank.Header s n)
    (base : s.reg 234=word b p)
    (I : Input s 0 (cols r n) (SlotsInit.inv false r n) (First.layout r n).wt (keybase r n) (n+r) V)
    (R : Room b 0 (cols r n) (SlotsInit.inv false r n) (First.layout r n).wt (keybase r n) p r (n+r)) :
    ∃ t k, Exec native s k t ∧ k≤37+36*cols r n ∧ Tape t 0 (cols r n) p r (n+r) V ∧
      Frame s t p (2*cols r n) ∧ (∀ j, Protected j → t.reg j=s.reg j) := by
  let u := execute spill s
  have data : Input u 0 (cols r n) (SlotsInit.inv false r n)
      (First.layout r n).wt (keybase r n) (n+r) V := by
    intro j h h'
    have z := I j h h'
    exact ⟨z.slot,z.liveWt,z.liveLP,z.liveRP,z.slotFit,z.gapFit,z.wtFit⟩
  obtain ⟨v,k,X,bill,Y,F,P⟩ := run_raw (s:=u) hr hn base data R
  let t := execute restore v
  refine ⟨t,2+(k+2),.seq (block_exec _ _) (.seq X (block_exec _ _)),by omega,?_,?_,?_⟩
  · intro j hj
    have z := Y j hj
    exact ⟨z.1,z.2⟩
  · intro a ha
    exact F a ha
  · intro j h
    rcases h with rfl|rfl|h
    · exact Rows.saved X 132 (spill_kept 132 (Or.inl rfl))
    · exact Rows.saved X 133 (spill_kept 133 (Or.inr rfl))
    · have q : t.reg j=v.reg j :=
        Rows.saved (block_exec restore v) j (by rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      have p : u.reg j=s.reg j :=
        Rows.saved (block_exec spill s) j (by rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      exact q.trans ((P j h).trans p)

end WMI.Search.LeafCursor.MateTape
