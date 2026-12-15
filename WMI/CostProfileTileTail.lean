import WMI.CostProfileTile
import WMI.TensorTailRows

/-! Native packed subtraction with canonical zero padding in the final
packet, even when inactive input lanes are arbitrary. -/
namespace WMI.Cost.ProfileDriver.Tile
open WMI.RAM WMI.Packed WMI.Packed.Walk
open WMI.TensorPrune.Row (Frame preserve)
open WMI.TensorPrune.TailRows (scan)
variable {F : Type} [Field F] {b q l r out rows cols ls rs ds valid L : ℕ} {s : State b}

def tailPre : List Op :=
  [.alu .sub 96 87 89,.alu .mul 96 96 88,.alu .add 96 96 82,.mov 97 86]
def tailInit : List Op :=
  [.mov 239 96,.mov 240 94,.mov 241 95,.mov 251 97,.mov 252 85,.mov 253 89]
def subTail (e : F ≃ Fin q) :=
  Cmd.seq (block tailPre) (.seq (rect e (·-·)) (.seq (block tailInit) (scan e)))

def subTailTicks (e : F ≃ Fin q) (rows cols : ℕ) :=
  4+(rectTicks e rows cols+(6+WMI.TensorPrune.TailRows.ticks q rows))

structure TailArgs (s : State b) (valid L : ℕ) : Prop where
  valid : s.reg 94 = word b valid
  lanes : s.reg 95 = word b L

def lastAt (out cols q : ℕ) := out+(cols-1)*q

theorem prelast (A : RectArgs s l r out rows cols ls rs ds q) (R : RectRoom b q l r out rows cols ls rs ds)
    (hc : 0 < cols) :
    let v := execute tailPre s
    RectArgs v l r out rows cols ls rs ds q ∧ v.reg 96=word b (lastAt out cols q) ∧
      v.reg 97=word b rows ∧ v.mem=s.mem := by
  refine ⟨⟨A.left,A.right,A.out,A.lStride,A.rStride,A.dStride,A.rows,A.cols,A.q,A.one⟩,
    ?_,A.rows,rfl⟩
  change Bin.eval .add (Bin.eval .mul (Bin.eval .sub (s.reg 87) (s.reg 89)) (s.reg 88)) (s.reg 82) = _
  rw [A.cols,A.one,A.q,A.out,wSub R.countFits (show 1≤cols from hc),wMul,wAdd]
  unfold lastAt
  congr 1
  omega

theorem tailRect_saved (e : F ≃ Fin q) (z : Reg) (hz : z.val<239 ∨ 253<z.val) :
    Rows.saves z (scan e) = true := by
  have ne (r : Reg) (hr : 239≤r.val ∧ r.val≤253) : z≠r :=
    fun he => by rw [he] at hz;omega
  simp [WMI.TensorPrune.TailRows.scan,WMI.TensorPrune.TailRows.bump,block,Rows.saves,Rows.silent,
    Tail.saves e z (by omega),ne 239 (by decide),ne 251 (by decide)]

theorem subTail_saved (e : F ≃ Fin q) (z : Reg) (hz : 98≤z.val ∧ z.val<239 ∨ 253<z.val) :
    Rows.saves z (subTail e) = true := by
  have ne (r : Reg) (hr : 96≤r.val ∧ r.val≤97 ∨ 239≤r.val ∧ r.val≤253) : z≠r :=
    fun he => by rw [he] at hz;omega
  simp [subTail,tailPre,tailInit,block,Rows.saves,Rows.silent,rect_saved e _ z (by omega),
    tailRect_saved e z (by omega),ne 96 (by decide),ne 97 (by decide),
    ne 239 (by decide),ne 240 (by decide),ne 241 (by decide),ne 251 (by decide),
    ne 252 (by decide),ne 253 (by decide)]

theorem subTail_exec (e : F ≃ Fin q) (A : RectArgs s l r out rows cols ls rs ds q)
    (R : RectRoom b q l r out rows cols ls rs ds) (T : TailArgs s valid L)
    (hc : 0 < cols) (hVL : valid≤L) (hL : L≤b) (hL₀ : 0 < L)
    (hEnd : lastAt out cols q+rows*ds≤2^b) :
    ∃ t, Exec (subTail e) s (subTailTicks e rows cols) t ∧ RectFrame s t out rows cols ds q ∧
      (∀ i<rows, ∀ j<cols, ∀ lane : Fin b, (j+1<cols ∨ lane.val<valid) → ∀ x y : F,
        Enc (Image.codec e) s (word b (l+i*ls+j*q)) lane x →
        Enc (Image.codec e) s (word b (r+i*rs+j*q)) lane y →
        Enc (Image.codec e) t (word b (out+i*ds+j*q)) lane (x-y)) ∧
      ∀ i<rows, ∀ lane : Fin b, valid≤lane.val → lane.val<L →
        Enc (Image.codec e) t (word b (lastAt out cols q+i*ds)) lane 0 := by
  let v := execute tailPre s
  obtain ⟨V,gL,gRows,vm⟩ := prelast A R hc
  obtain ⟨u,hu,uF,uOut⟩ := rect_exec e (·-·) V R
  let w := execute tailInit u
  have keep (z : Reg) (hz : 93<z.val) : u.reg z=v.reg z := Rows.saved hu z (rect_saved e _ z hz)
  have keep85 : u.reg 85=s.reg 85 := (Rows.saved hu 85 (by
    simp [rect,rowBody,rowInit,rowTick,block,Rows.saves,Rows.silent,
      line_saved e (·-·) 85 (by decide)])).trans rfl
  have keep89 : u.reg 89=s.reg 89 := (Rows.saved hu 89 (by
    simp [rect,rowBody,rowInit,rowTick,block,Rows.saves,Rows.silent,
      line_saved e (·-·) 89 (by decide)])).trans rfl
  have hq : q≤ds := (Nat.le_mul_of_pos_left _ hc).trans R.outWidth
  have T₁ : WMI.TensorPrune.TailRows.Args w (lastAt out cols q) valid L ds rows := by
    refine ⟨⟨(keep 96 (by decide)).trans gL,?_,?_⟩,(keep 97 (by decide)).trans gRows,?_,?_⟩
    · exact (keep 94 (by decide)).trans T.valid
    · exact (keep 95 (by decide)).trans T.lanes
    · exact keep85.trans A.dStride
    · exact keep89.trans A.one
  obtain ⟨t,ht,tf,RR,preserveT,zeros⟩ := WMI.TensorPrune.TailRows.execute e T₁ hVL hL hL₀ hq hEnd R.rowsFit
  have hlast : (cols-1)*q+q=cols*q := calc
    _ = (cols-1+1)*q := by rw [Nat.add_mul,Nat.one_mul]
    _ = _ := by congr 1;omega
  refine ⟨t,.seq (block_exec tailPre s) (.seq hu (.seq (block_exec tailInit u) ht)),?_,?_,zeros⟩
  · intro a ha
    have ha' : ∀ i<rows, a.val<lastAt out cols q+i*ds ∨ lastAt out cols q+i*ds+q≤a.val := by
      intro i hi
      have hv := ha i hi
      unfold lastAt
      omega
    exact (tf a ha').trans ((uF a ha).trans (congrFun vm a))
  · intro i hi j hj lane active x y hx hy
    have huV := uOut i hi j hj lane x y
      (by intro z;unfold hit;rw [vm];exact hx z)
      (by intro z;unfold hit;rw [vm];exact hy z)
    by_cases hj' : j+1<cols
    · have hU := Nat.mul_le_mul_right q (show j+1≤cols by omega)
      have hV := Nat.mul_le_mul_right ds (show i+1≤rows by omega)
      rw [Nat.succ_mul] at hU hV
      have fit : out+i*ds+j*q+q≤2^b := by have := R.outFits; have := R.outWidth;omega
      intro sym
      unfold hit
      have hs := (e sym).isLt
      have htbit : slot (Image.codec e) (word b (out+i*ds+j*q)) sym =
        word b (out+i*ds+j*q+(e sym).val) := wAdd _ _
      rw [htbit,tf _ (by
        intro p hp
        rw [word_exact (by omega)]
        unfold lastAt
        by_cases hpi : p < i
        · right
          have hm := Nat.mul_le_mul_right ds (show p+1≤i by omega)
          rw [Nat.add_mul,Nat.one_mul] at hm
          have stride := R.outWidth
          omega
        · by_cases hp' : p=i
          · left
            rw [hp']
            have hh := Nat.mul_le_mul_right q (show j+1≤cols-1 by omega)
            rw [Nat.add_mul,Nat.one_mul] at hh
            omega
          · left
            have hm := Nat.mul_le_mul_right ds (show i+1≤p by omega)
            rw [Nat.add_mul,Nat.one_mul] at hm
            have stride := R.outWidth
            omega)]
      rw [←htbit]
      exact huV sym
    · have hJ : j=cols-1 := by omega
      have X : lane.val<valid := active.resolve_left hj'
      rw [show out+i*ds+j*q=lastAt out cols q+i*ds by rw [hJ];unfold lastAt;omega] at huV ⊢
      exact preserveT i hi lane X _ huV

end WMI.Cost.ProfileDriver.Tile

