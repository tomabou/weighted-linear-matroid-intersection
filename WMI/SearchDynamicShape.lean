import WMI.SearchDynamicWidth

/-! Computing the dimensional and dyadic parameters with fixed code and a
bounded logarithm loop. These registers are outputs, never advice. -/
namespace WMI.Search.Build.Rebase.DynamicLayout
open WMI.RAM WMI.Cost WMI.GX.Net.Lane WMI.Search WMI.Packed.Rows
open WMI.PivotCache WMI.PivotCache.Seed WMI.Packed.Walk WMI.PivotCache.Bank
variable {b r n a H : ℕ} {s t : State b}

def dimensions : List Op :=
  [.lit 201 1,.lit 200 0,.load 131 200,.load 132 201,
    .alu .add 130 131 131,.alu .add 130 130 132,
    .lit 202 5,.alu .add 133 165 202]

def lop := Cmd.loop 188 (block Counter.shift)

def countHeight : List Op := [.alu .add 188 131 131,.alu .shr 188 188 201,.lit 190 1]
def saveHeight : List Op := [.mov 38 190,.alu .shl 39 201 38]

def countPlanes : List Op :=
  [.lit 202 5,.alu .mul 188 131 202,.alu .add 188 188 201,.alu .shr 188 188 201,.lit 190 1]
def savePlanes : List Op := [.alu .add 135 190 190,.lit 202 2,.alu .add 135 135 202]

def countDyad : List Op := [.alu .sub 188 136 201,.alu .shr 188 188 201,.lit 190 0]
def saveDyad : List Op := [.alu .shl 145 201 190]

def dyad : Cmd := .seq (block countDyad) (.seq lop (block saveDyad))
def plane : Cmd := .seq (block countPlanes) (.seq lop (block savePlanes))
def height : Cmd := .seq (block countHeight) (.seq lop (block saveHeight))

def shape : Cmd := .seq (block dimensions) (.seq measure (.seq lane
  (.seq height (.seq plane dyad))))

def shapeTicks (r b : ℕ) : ℕ :=
  8+(4*b+4)+18+(6+4*(2*r).log2)+(9+4*(5*r+1).log2)+(5+4*(b-1).log2)

structure Dimensions (s : State b) (r n a : ℕ) : Prop where
  rows : s.reg 131=word b r
  cols : s.reg 132=word b n
  keys : s.reg 130=word b (PivotCache.Seed.cols r n)
  base : s.reg 133=word b a

structure Shape (s : State b) (r n a H : ℕ) : Prop extends Dimensions s r n a where
  height : s.reg 38=word b (Cuts.height r)
  total : s.reg 39=word b (Cuts.total r)
  planes : s.reg 135=word b (planes r)
  bits : s.reg 136=word b b
  lanes : s.reg 137=word b (2^H)
  depth : s.reg 138=word b H
  dyad : s.reg 145=word b (2^((b-1).log2))

theorem dimensions_exact (hr : s.mem (word b 0)=word b r)
    (hn : s.mem (word b 1)=word b n) (ha : s.reg 165=word b a) :
    Dimensions (execute dimensions s) r n (a+5) := by
  refine ⟨hr,hn,?_,?_⟩
  · change Bin.eval .add (Bin.eval .add (s.mem (word b 0)) (s.mem (word b 0))) (s.mem (word b 1))=_
    rw [hr,hn,wAdd,wAdd]
    congr 1
    unfold PivotCache.Seed.cols
    omega
  · change Bin.eval .add (s.reg 165) (word b 5)=_
    rw [ha,wAdd]

theorem oneShift {j : ℕ} (h : j<b) :
    Bin.eval .shl (word b 1) (word b j)=word b (2^j) := by
  have B : 1<2^b := Nat.one_lt_two_pow (by omega)
  rw [Bin.eval,word_exact (h.trans Nat.lt_two_pow_self),word_exact B,ite_eq_left h,Nat.one_shiftLeft]

theorem half {j : ℕ} (h : j<2^b) (hb : 1<b) :
    Bin.eval .shr (word b j) (word b 1)=word b (j/2) := by
  rw [Bin.eval,word_exact h,word_exact (hb.trans Nat.lt_two_pow_self),ite_eq_left hb,
    Nat.shiftRight_eq_div_pow,Nat.pow_one]

theorem lop_saved (z : Reg) (a : z≠188) (c : z≠190) :
    saves z lop=true := by simp [lop,Counter.shift,block,saves,silent,a,c]

theorem height_saved (z : Reg) (a : z≠188) (c : z≠190) (hi : z≠38) (tot : z≠39) :
    saves z height=true := by
  simp [height,countHeight,saveHeight,block,saves,silent,a,c,hi,tot,lop_saved z a c]
theorem plane_saved (z : Reg) (a : z≠188) (c : z≠190) (d : z≠202) (hi : z≠135) :
    saves z plane=true := by
  simp [plane,countPlanes,savePlanes,block,saves,silent,a,c,d,hi,lop_saved z a c]
theorem dyad_saved (z : Reg) (a : z≠188) (c : z≠190) (hi : z≠145) :
    saves z dyad=true := by
  simp [dyad,countDyad,saveDyad,block,saves,silent,a,c,hi,lop_saved z a c]

theorem height_exec (rs : s.reg 131=word b r) (one : s.reg 201=word b 1)
    (hf : Cuts.total r<2^b) (hb : 1<b) :
    ∃ t, Exec height s (6+4*(2*r).log2) t ∧ t.mem=s.mem ∧
      t.reg 38=word b (Cuts.height r) ∧ t.reg 39=word b (Cuts.total r) := by
  have rfit : 2*r<2^b := by have := Cuts.enough r;omega
  let v := execute countHeight s
  have hR : v.reg 188=word b ((2*r)/2) := by
    change Bin.eval .shr (Bin.eval .add (s.reg 131) (s.reg 131)) (s.reg 201)=_
    rw [rs,one,wAdd,show r+r=2*r by omega,half rfit hb]
  obtain ⟨u,E,E₀,mem⟩ := Counter.scan (s:=v) (i:=1) ⟨rfl,one,hR⟩ hb rfit
  have H : u.reg 190=word b (Cuts.height r) := by
    rw [E₀,Cuts.height]
    congr 1
    rw [Nat.mul_comm r 2,Nat.add_comm]
  have hcap : Cuts.height r<b := by
    unfold Cuts.total at hf
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hf
  have uOne := (saved E 201 (by decide)).trans one
  refine ⟨execute saveHeight u,?_,mem,H,?_⟩
  · rw [show 6+4*(2*r).log2=3+((4*(2*r).log2+1)+2) by omega]
    exact .seq (block_exec _ _) (.seq E (block_exec _ _))
  · change Bin.eval .shl (u.reg 201) (u.reg 190)=_
    rw [uOne,H,oneShift hcap]
    rfl

theorem plane_exec (rs : s.reg 131=word b r) (one : s.reg 201=word b 1)
    (hf : 5*r+1<2^b) (hb : 1<b) :
    ∃ t, Exec plane s (9+4*(5*r+1).log2) t ∧ t.mem=s.mem ∧
      t.reg 135=word b (planes r) := by
  let v := execute countPlanes s
  have hR : v.reg 188=word b ((5*r+1)/2) := by
    change Bin.eval .shr (Bin.eval .add (Bin.eval .mul (s.reg 131) (word b 5)) (s.reg 201)) (s.reg 201)=_
    rw [rs,one,wMul,wAdd,Nat.mul_comm r 5,half hf hb]
  obtain ⟨u,E,E₀,mem⟩ := Counter.scan (s:=v) (i:=1) ⟨rfl,one,hR⟩ hb hf
  refine ⟨execute savePlanes u,?_,mem,?_⟩
  · rw [show 9+4*(5*r+1).log2=5+((4*(5*r+1).log2+1)+3) by omega]
    exact .seq (block_exec _ _) (.seq E (block_exec _ _))
  · change Bin.eval .add (Bin.eval .add (u.reg 190) (u.reg 190)) (word b 2)=_
    rw [E₀,wAdd,wAdd,planes]
    congr 1
    omega

theorem dyad_exec (bits : s.reg 136=word b b) (one : s.reg 201=word b 1) (hb : 1<b) :
    ∃ t, Exec dyad s (5+4*(b-1).log2) t ∧ t.mem=s.mem ∧
      t.reg 145=word b (2^((b-1).log2)) := by
  let v := execute countDyad s
  have hR : v.reg 188=word b ((b-1)/2) := by
    change Bin.eval .shr (Bin.eval .sub (s.reg 136) (s.reg 201)) (s.reg 201)=_
    rw [bits,one,wSub Nat.lt_two_pow_self (by omega),half (by have : b<2^b:=Nat.lt_two_pow_self;omega) hb]
  obtain ⟨u,E,E₀,mem⟩ := Counter.scan (s:=v) (i:=0) ⟨rfl,one,hR⟩ hb (by have : b<2^b := Nat.lt_two_pow_self;omega)
  have hcap : (b-1).log2<b := (Nat.log2_le_self _).trans_lt (by omega)
  have uOne := (saved E 201 (by decide)).trans one
  refine ⟨execute saveDyad u,?_,mem,?_⟩
  · rw [show 5+4*(b-1).log2=3+((4*(b-1).log2+1)+1) by omega]
    exact .seq (block_exec _ _) (.seq E (block_exec _ _))
  · change Bin.eval .shl (u.reg 201) (u.reg 190)=_
    rw [uOne,E₀,Nat.zero_add,oneShift hcap]

theorem shape_exec (hr : s.mem (word b 0)=word b r)
    (hn : s.mem (word b 1)=word b n) (ha : s.reg 165=word b a)
    (image : s.mem (word b (laneAt r n))=word b H) (hL : 2^H≤b)
    (ht : Cuts.total r<2^b) (hp : 5*r+1<2^b) (hb : 1<b) :
    ∃ t, Exec shape s (shapeTicks r b) t ∧ Shape t r n (a+5) H ∧ t.mem=s.mem ∧ t.reg 201=word b 1 := by
  let v := execute dimensions s
  have D := dimensions_exact hr hn ha
  obtain ⟨u,E,hb₀,mu⟩ := measure_exec (s:=v) hb
  have mu' : u.mem=s.mem := mu.trans rfl
  obtain ⟨w,F,hH,hL₀,mw,Wone⟩ := lane_exec ((saved E 130 (by decide)).trans D.keys)
    (by unfold Header;rw [mu'];exact hn) (by rw [mu'];exact image) hL hb
  have S (x : Reg) (e : saves x lane=true) (f : saves x measure=true) :
      w.reg x=v.reg x := (saved F _ e).trans (saved E _ f)
  obtain ⟨u₀,E₀,m₀,hgt,tot⟩ := height_exec ((S 131 (by decide) (by decide)).trans D.rows) Wone ht hb
  obtain ⟨u₁,E₁,m₁,pl⟩ := plane_exec
    (((saved E₀ 131 (by decide)).trans (S 131 (by decide) (by decide))).trans D.rows)
    ((saved E₀ 201 (by decide)).trans Wone) hp hb
  obtain ⟨t,E₂,m₂,dy⟩ := dyad_exec ((saved E₁ 136 (by decide)).trans
    ((saved E₀ 136 (by decide)).trans ((saved F 136 (by decide)).trans hb₀)))
    ((saved E₁ 201 (by decide)).trans ((saved E₀ 201 (by decide)).trans Wone)) hb
  have EA : Exec (block dimensions) s 8 v := block_exec _ _
  have e : Exec shape s (8+(4*b+4+(18+((6+4*(2*r).log2)+((9+4*(5*r+1).log2)+(5+4*(b-1).log2)))))) t :=
    .seq EA (.seq E (.seq F (.seq E₀ (.seq E₁ E₂))))
  have T (x : Reg) (h : saves x dyad=true) (i : saves x plane=true) (j : saves x height=true) :
      t.reg x=w.reg x := (saved E₂ _ h).trans ((saved E₁ _ i).trans (saved E₀ _ j))
  have saved' (x : Reg) (h : saves x dyad=true) (i : saves x plane=true) :
      t.reg x=u₀.reg x := (saved E₂ _ h).trans (saved E₁ _ i)
  refine ⟨t,?_,⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,dy⟩,
    m₂.trans (m₁.trans (m₀.trans (mw.trans (mu.trans rfl)))),(T 201 (by decide) (by decide) (by decide)).trans Wone⟩
  · rw [show shapeTicks r b=8+(4*b+4+(18+((6+4*(2*r).log2)+((9+4*(5*r+1).log2)+(5+4*(b-1).log2))))) by unfold shapeTicks;omega]
    exact e
  · exact (T 131 (by decide) (by decide) (by decide)).trans ((S 131 (by decide) (by decide)).trans D.rows)
  · exact (T 132 (by decide) (by decide) (by decide)).trans ((S 132 (by decide) (by decide)).trans D.cols)
  · exact (T 130 (by decide) (by decide) (by decide)).trans ((S 130 (by decide) (by decide)).trans D.keys)
  · exact (T 133 (by decide) (by decide) (by decide)).trans ((S 133 (by decide) (by decide)).trans D.base)
  · exact (saved' 38 (by decide) (by decide)).trans hgt
  · exact (saved' 39 (by decide) (by decide)).trans tot
  · exact (saved E₂ 135 (by decide)).trans pl
  · exact (T 136 (by decide) (by decide) (by decide)).trans ((saved F 136 (by decide)).trans hb₀)
  · exact (T 137 (by decide) (by decide) (by decide)).trans hL₀
  · exact (T 138 (by decide) (by decide) (by decide)).trans hH

end WMI.Search.Build.Rebase.DynamicLayout

