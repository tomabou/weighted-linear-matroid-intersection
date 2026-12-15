import WMI.StepBasisMap

/-! End-to-end Step-frozen maps derived from the actual normalized key
table and actual logical basis tape. No partner numerical history nor
the original basis index order is modified. -/
namespace WMI.StepTranspose.BasisInstall
set_option maxRecDepth 4096
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache
open WMI.GX.Net.Physical.Book.Link.Build
variable {b q r f a p R H fw iv : ℕ} {s t : State b}

def park : List Op := [.mov 208 78,.mov 209 10,.mov 210 85]
def decodePrep : List Op :=
  [.mov 86 209,.mov 87 206,.mov 88 208,.lit 90 1,.alu .sub 89 210 90]
def inversePrep : List Op := [.mov 95 206,.mov 97 208,.mov 99 207]
def command : Cmd := .seq (block park) (.seq BasisOrder.sort
  (.seq (block decodePrep) (.seq BasisMap.decode (.seq (block inversePrep) Position.init))))

def fee (r : ℕ) := BasisOrder.fee r+16*r+15

structure Args (s : State b) (f a p R H r fw iv : ℕ) : Prop where
  sort : BasisOrder.Static s a p R (2^H)
  src : s.reg 76=word b f
  rows : s.reg 78=word b r
  forward : s.reg 206=word b fw
  inverse : s.reg 207=word b iv

structure Room (b f a p R H r fw iv : ℕ) (tag tier : Fin r → ℕ) : Prop where
  sort : BasisOrder.Room b f a p R (2^H) r tag tier
  afterSort : p+r≤fw
  afterForward : fw+r≤ iv
  fit : iv+r < 2^b
  power : 2^H<2^b
  one : 1<2^b

theorem saves (z : Reg) (h : z=92 ∨ 99<z.val∧z≠208∧z≠209∧z≠210) :
    Rows.saves z command=true := by
  have high : 91<z.val := by rcases h with rfl|h <;> omega
  have ne (j : Reg) (hj : 85<j.val∧j.val≤99∧j≠92) : z≠j := by
    intro E;subst j
    rcases h with h₀|h₀
    · exact hj.2.2 h₀
    · omega
  have ne' (j : Reg) (hj : j=208∨j=209∨j=210) : z≠j := by
    intro E;subst j
    rcases h with h₀|h₀
    · subst z; contradiction
    · exact hj.elim h₀.2.1 (fun x => x.elim h₀.2.2.1 h₀.2.2.2)
  simp [command,park,decodePrep,inversePrep,block,Rows.saves,Rows.silent,
    BasisOrder.sort_saves z (by omega),BasisMap.decode_saves z (.inr high),
    Position.init_saves z (by rcases h with rfl|h <;> omega),
    ne 86 (by decide),ne 87 (by decide),ne 88 (by decide),ne 89 (by decide),ne 90 (by decide),
    ne 95 (by decide),ne 97 (by decide),ne 99 (by decide),
    ne' 208 (by decide),ne' 209 (by decide),ne' 210 (by decide)]

theorem exec {tag tier : Fin r → ℕ} (A : Args s f a p R H r fw iv)
    (D : BasisOrder.Input s f a tag tier) (F : Room b f a p R H r fw iv tag tier)
    (hTag : Function.Injective tag) :
    ∃ (t : State b) (ticks : ℕ) (ρ : Equiv.Perm (Fin r)),
      Exec command s ticks t ∧ ticks≤fee r ∧ Position.Forward t fw ρ ∧ Position.Image t iv ρ ∧
      (∀ j k : Fin r, j<k → tier (ρ k)<tier (ρ j) ∨ tier (ρ j)=tier (ρ k) ∧ tag (ρ j)<tag (ρ k)) ∧
      (∀ z : Word b, (z.val<p ∨ p+r≤z.val) → (z.val<fw ∨ fw+r≤z.val) →
        (z.val < iv ∨ iv+r≤z.val) → t.mem z=s.mem z) := by
  let u := execute park s
  have du : BasisOrder.Input u f a tag tier := ⟨D.tags,D.ranks⟩
  have A₀ : BasisOrder.Static u a p R (2^H) :=
    ⟨A.sort.keys,A.sort.cap,A.sort.radix,A.sort.low,A.sort.dst⟩
  obtain ⟨v,k,xs,h,kc,Q,vals,fr⟩ := BasisOrder.sort_exec A₀
    (show u.reg 76=_ from A.src) (show u.reg 78=_ from A.rows) du F.sort
  have hold (z : Reg) (h₀ : 85<z.val) : v.reg z=u.reg z :=
    Rows.saved h z (BasisOrder.sort_saves z h₀)
  have vx := (hold 209 (by decide)).trans (show u.reg 209=_ from A.sort.dst)
  have vw := (hold 210 (by decide)).trans (show u.reg 210=_ from A.sort.low)
  have vr := (hold 208 (by decide)).trans (show u.reg 208=_ from A.rows)
  have vf := (hold 206 (by decide)).trans (show u.reg 206=_ from A.forward)
  have vi := (hold 207 (by decide)).trans (show u.reg 207=_ from A.inverse)
  let w := execute decodePrep v
  have D₁ : BasisMap.Args w p fw xs.length (2^H) := by
    refine ⟨vx,vf,?_,?_,rfl⟩
    · rw [Q.1]
      exact vr
    · change Bin.eval .sub (v.reg 210) (word b 1)=_
      rw [vw,wSub F.power (Nat.two_pow_pos H)]
  have hLo := F.afterSort
  have hHi := F.afterForward
  have hF := F.fit
  obtain ⟨y,ρ,hy,im,fy,asc⟩ := BasisMap.forward D₁ (by rw [Q.1];omega)
    (by rw [Q.1];omega) (by have := F.power;omega) F.one
    (show Words w p xs from vals) Q F.sort.size
  have yp (z : Reg) (hn : 91<z.val) : y.reg z=v.reg z := by
    have ne (j : Reg) (hj : j.val≤91) : z≠j := by intro e;subst j;omega
    rw [Rows.saved hy z (BasisMap.decode_saves z (.inr hn))]
    exact Rows.saved (block_exec decodePrep v) z (by
      simp [decodePrep,block,Rows.saves,Rows.silent,ne 86 (by decide),ne 87 (by decide),
        ne 88 (by decide),ne 89 (by decide),ne 90 (by decide)])
  let z := execute inversePrep y
  obtain ⟨t,hz,invImg,fwImg,frame⟩ := Position.make_inverse
    (show z.reg 95=_ from (yp 206 (by decide)).trans vf)
    (show z.reg 99=_ from (yp 207 (by decide)).trans vi)
    (show z.reg 97=_ from (yp 208 (by decide)).trans vr)
    ⟨by omega,by omega,.inl hHi,by omega⟩ (show Position.Forward z fw ρ from im)
  refine ⟨t,_,ρ,.seq (block_exec _ _) (.seq h (.seq (block_exec _ _) (.seq hy (.seq (block_exec _ _) hz)))),
    ?_,fwImg,invImg,?_,?_⟩
  · change 3+(k+(5+((1+8*r)+(3+(3+8*r)))))≤fee r
    unfold fee
    omega
  · intro j k lt
    exact BasisMap.order_key F.sort.size F.sort.tier F.sort.tag hTag (asc lt)
  · intro addr hsort hfw hiv
    exact (frame addr hiv).trans ((fy addr hfw).trans (fr addr hsort))

end WMI.StepTranspose.BasisInstall
