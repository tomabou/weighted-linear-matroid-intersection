import WMI.TensorOrderCopy
import WMI.TensorRecursion
import WMI.Contract

/-! Charged wide-branch tensor input construction. This routine consumes a
resident order tape and both uncompressed input matrices, creates sorted
rows, packs them, and writes all r² tensor rows. -/
namespace WMI.TensorPrune.Input

open WMI.RAM WMI.Packed WMI.Packed.Walk
open WMI.Contract

variable {F : Type} [Field F] {b q r n : ℕ}

def reorder : List Op :=
  [.mov 180 230,.mov 181 231,.mov 182 232,.mov 183 235,.mov 184 235,
    .alu .add 185 236 236,.lit 186 1]
def pack (q : ℕ) : List Op :=
  [.mov 11 232,.mov 12 233,.mov 13 235,.lit 14 q,.alu .add 15 236 236,.lit 16 1,.mov 17 237]
def product (q : ℕ) : List Op :=
  [.mov 190 233,.lit 181 q,.alu .mul 181 181 238,.alu .mul 191 236 181,
    .alu .add 191 233 191,.mov 193 234,.mov 182 238,.mov 192 236,.mov 194 236,.lit 195 1]
def code (e : F ≃ Fin q) : Cmd :=
  .seq (block reorder) (.seq OrderCopy.table
    (.seq (block (pack q)) (.seq Rows.table (.seq (block (product q)) (Table.grid e)))))

structure Geometry where
  src : ℕ
  order : ℕ
  sorted : ℕ
  packed : ℕ
  tensor : ℕ
  lanes : ℕ

def packets (g : Geometry) (n : ℕ) := Rows.parts n g.lanes

structure ABI (s : State b) (g : Geometry) (r n : ℕ) : Prop where
  src : s.reg 230 = word b g.src
  order : s.reg 231 = word b g.order
  sorted : s.reg 232 = word b g.sorted
  packed : s.reg 233 = word b g.packed
  tensor : s.reg 234 = word b g.tensor
  width : s.reg 235 = word b n
  rank : s.reg 236 = word b r
  lanes : s.reg 237 = word b g.lanes
  numPackets : s.reg 238 = word b (packets g n)

structure Room (b q r n : ℕ) (g : Geometry) : Prop where
  srcLo : g.src+2*r*n ≤ g.sorted
  orderLo : g.order+n ≤ g.sorted
  packedLo : g.sorted+2*r*n ≤ g.packed
  tensorLo : g.packed+2*r*(packets g n*q) ≤ g.tensor
  bound : g.tensor+r*(r*(packets g n*q)) ≤ 2^b
  nFit : n < 2^b
  rFit : 2*r < 2^b
  qFit : q < 2^b
  lanesPos : 0 < g.lanes
  lanesFit : g.lanes ≤ b

def bill (e : F ≃ Fin q) (g : Geometry) (r n : ℕ) : ℕ :=
  25+OrderCopy.tableBill (2*r) n+Rows.ticks (2*r) n q g.lanes+Table.gridBill e (packets g n) r r

def tensorAddr (g : Geometry) (q r n : ℕ) (i j p : ℕ) :=
  g.tensor+i*(r*(packets g n*q))+j*(packets g n*q)+p*q

private theorem add_div_mod (x L : ℕ) (hL : 0<L) (ℓ : ℕ) (h : ℓ<L) :
    (x*L+ℓ)/L = x ∧ (x*L+ℓ)%L = ℓ := by
  constructor
  · rw [Nat.add_comm, Nat.mul_comm x L, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt h, Nat.zero_add]
  · rw [Nat.add_comm, Nat.mul_comm x L, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem construct_exec (e : F ≃ Fin q) (a : Problem F r n) (g : Geometry) (s : State b)
    (σ : Fin n → Fin n)
    (hAB : ABI s g r n) (hR : Room b q r n g)
    (hperm : ∀ j : Fin n, s.mem (word b (g.order+j.val)) = word b (σ j).val)
    (hleft : ∀ i : Fin r, ∀ j : Fin n,
      s.mem (word b (g.src+i.val*n+j.val)) = word b (e (a.left i j)).val)
    (hright : ∀ i : Fin r, ∀ j : Fin n,
      s.mem (word b (g.src+(r+i.val)*n+j.val)) = word b (e (a.right i j)).val)
    : ∃ t, Exec (code e) s (bill e g r n - 1) t ∧
      (∀ z : Word b, z.val<g.sorted ∨
         (g.sorted+2*r*n≤z.val ∧ (z.val<g.packed ∨ g.packed+2*r*(packets g n*q)≤z.val)
          ∧ (z.val<g.tensor ∨ g.tensor+r*(r*(packets g n*q))≤z.val)) →
         t.mem z = s.mem z) ∧
      ∀ i j : Fin r, ∀ p < packets g n, ∀ (lane : Fin b) (_hl : lane.val < g.lanes)
        (hp : p*g.lanes+lane.val<n),
        Enc (Image.codec e) t (word b (tensorAddr g q r n i.val j.val p)) lane
          (a.left i (σ ⟨p*g.lanes+lane.val,hp⟩) * a.right j (σ ⟨p*g.lanes+lane.val,hp⟩)) := by
  let u := execute reorder s
  have hr2 : (s.reg 236) = word b r := hAB.rank
  have hstart : OrderCopy.TableArgs u g.src g.order g.sorted n n (2*r) :=
    ⟨hAB.src,hAB.order,hAB.sorted,hAB.width,hAB.width,by
      change Bin.eval .add (s.reg 236) (s.reg 236) = _
      rw [hr2,wAdd,Nat.two_mul],rfl⟩
  have hsr := hR.srcLo
  have hor := hR.orderLo
  have hsp := hR.packedLo
  have hpt := hR.tensorLo
  have hcb := hR.bound
  have hroom : OrderCopy.TableRoom b g.src g.order g.sorted n n (2*r) :=
    ⟨by omega,by omega,by omega,hR.nFit,hR.rFit,Or.inl hsr,Or.inl hor⟩
  have haI (j : ℕ) (hj : j < n) : (OrderCopy.wordAt u (g.order+j)).val<n := by
    change (s.mem (word b (g.order+j))).val < n
    rw [hperm ⟨j,hj⟩,word_exact ((σ ⟨j,hj⟩).isLt.trans hR.nFit)]
    exact (σ ⟨j,hj⟩).isLt
  obtain ⟨v,he,hvf,_,hvalues⟩ := OrderCopy.table_exec hstart hroom haI
  have keep (z : Reg) (hz : Rows.saves z OrderCopy.table = true) : v.reg z = u.reg z :=
    Rows.saved he z hz
  let w := execute (pack q) v
  have hw : Rows.Ready w g.sorted g.packed n (2*r) q g.lanes := by
    refine ⟨?_,?_,?_,rfl,?_,rfl,?_⟩
    · change v.reg 232 = _
      exact (keep 232 (by decide)).trans hAB.sorted
    · change v.reg 233 = _
      exact (keep 233 (by decide)).trans hAB.packed
    · change v.reg 235 = _
      exact (keep 235 (by decide)).trans hAB.width
    · change Bin.eval .add (v.reg 236) (v.reg 236) = _
      rw [keep 236 (by decide),show u.reg 236=s.reg 236 from rfl,hAB.rank,wAdd,Nat.two_mul]
    · change v.reg 237 = _
      exact (keep 237 (by decide)).trans hAB.lanes
  obtain ⟨f,hpack,hframe,hbits⟩ := Rows.table_exec hw hR.qFit hR.lanesPos hR.lanesFit hsp
    (by change g.packed+2*r*(packets g n*q) ≤ _; omega) hR.nFit hR.rFit
  have keep₂ (z : Reg) (hz : Rows.saves z Rows.table = true) (hz' : Rows.saves z OrderCopy.table = true)
      (hz'' : Rows.saves z (block (pack q)) = true) : f.reg z = u.reg z :=
    (Rows.saved hpack z hz).trans ((Rows.saved (block_exec _ _) z hz'').trans (keep z hz'))
  let outStart := execute (product q) f
  have hq (z : Reg) (hn : z ∈ ([233,234,236,238] : List Reg)) : f.reg z = s.reg z := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> exact (keep₂ _ (by decide) (by decide) (by simp [pack,block,Rows.saves,Rows.silent]))
  have hrs : r < 2^b := by have := hR.rFit; omega
  have hps : packets g n < 2^b := (Rows.parts_le hR.lanesPos).trans_lt hR.nFit
  have gargs : Table.GridArgs outStart g.packed (g.packed+r*(packets g n*q))
      g.tensor (packets g n) r r q := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,rfl⟩
    · change f.reg 233 = _
      rw [hq _ (by simp),hAB.packed]
    · change Bin.eval .add (f.reg 233)
        (Bin.eval .mul (f.reg 236) (Bin.eval .mul (word b q) (f.reg 238))) = _
      rw [hq 233 (by simp),hq 236 (by simp),hq 238 (by simp),hAB.packed,hAB.rank,hAB.numPackets]
      simp [wMul,wAdd,Nat.mul_comm q]
    · change f.reg 234 = _
      rw [hq _ (by simp),hAB.tensor]
    · change Bin.eval .mul (word b q) (f.reg 238) = _
      rw [hq _ (by simp),hAB.numPackets,wMul,Nat.mul_comm]
    · change f.reg 238 = _
      rw [hq _ (by simp),hAB.numPackets]
    · change f.reg 236 = _
      rw [hq _ (by simp),hAB.rank]
    · change f.reg 236 = _
      rw [hq _ (by simp),hAB.rank]
  have htw : 2*r*(packets g n*q) = r*(packets g n*q)+r*(packets g n*q) := by
    rw [Nat.two_mul,Nat.add_mul]
  rw [htw] at hpt
  have gr : Table.GridRoom b q g.packed (g.packed+r*(packets g n*q))
      g.tensor (packets g n) r r :=
    ⟨by omega,by omega,hcb,hps,hrs,hrs,hR.qFit,Or.inl (by omega),Or.inl (by omega)⟩
  obtain ⟨t,hgrid,hgf,_,hProd⟩ := Table.grid_exec e gargs gr
  have hExec : Exec (code e) s
      (7+(OrderCopy.tableBill (2*r) n+(7+(Rows.ticks (2*r) n q g.lanes+
        (10+Table.gridBill e (packets g n) r r))))) t :=
    .seq (block_exec _ _) (.seq he (.seq (block_exec _ _) (.seq hpack (.seq (block_exec _ _) hgrid))))
  refine ⟨t,?_,?_,?_⟩
  · unfold bill
    convert hExec using 1; omega
  · intro z hz
    obtain ⟨h₁,h₂,h₃⟩ : (z.val<g.sorted ∨ g.sorted+2*r*n≤z.val) ∧
        (z.val<g.packed ∨ g.packed+2*r*(packets g n*q)≤z.val) ∧
        (z.val<g.tensor ∨ g.tensor+r*(r*(packets g n*q))≤z.val) := by omega
    exact (hgf _ h₃).trans ((hframe _ h₂).trans (hvf _ h₁))
  · intro i j p hp lane hl hc
    let ix : Fin n := ⟨p*g.lanes+lane.val,hc⟩
    obtain ⟨hdiv,hmod⟩ := add_div_mod p g.lanes hR.lanesPos lane.val hl
    have bit (row : ℕ) (hrow : row < 2*r) (x : F)
        (hx : s.mem (word b (g.src+row*n+(σ ix).val)) = word b (e x).val) :
        Enc (Image.codec e) f (word b (g.packed+row*(packets g n*q)+p*q)) lane x := by
      intro z
      have hz := (e z).isLt
      unfold hit
      rw [show slot (Image.codec e) (word b (g.packed+row*(packets g n*q)+p*q)) z =
        word b (g.packed+row*(packets g n*q)+p*q+(e z).val) from wAdd _ _]
      have h₀ := hbits row hrow ix.val ix.isLt (e z).val hz
      have h₁ := hvalues row hrow ix.val ix.isLt
      change v.mem (word b (g.sorted+row*n+ix.val)) =
        s.mem (word b (g.src+row*n+(s.mem (word b (g.order+ix.val))).val)) at h₁
      rw [hperm ix,word_exact ((σ ix).isLt.trans hR.nFit),hx] at h₁
      change (f.mem (word b (g.packed+row*(packets g n*q)+ix.val/g.lanes*q+(e z).val))).val.testBit
        (ix.val%g.lanes) = true ↔ v.mem (word b (g.sorted+row*n+ix.val)) = _ at h₀
      change ix.val/g.lanes=p at hdiv
      change ix.val%g.lanes=lane.val at hmod
      rw [hdiv,hmod,h₁] at h₀
      rw [h₀]
      exact ⟨fun H => e.injective (Fin.ext (by
        have hv := congrArg Fin.val H
        rw [word_exact ((e x).isLt.trans hR.qFit),word_exact (hz.trans hR.qFit)] at hv
        exact hv.symm)), fun H => H ▸ rfl⟩
    have hA := bit i.val (by have := i.isLt; omega) _ (hleft i (σ ix))
    have hB := bit (r+j.val) (by have := j.isLt; omega) _ (hright j (σ ix))
    rw [Nat.add_mul,←Nat.add_assoc] at hB
    exact hProd i.val i.isLt j.val j.isLt p hp lane _ _ hA hB

theorem construct (e : F ≃ Fin q) (a : Problem F r n) (g : Geometry) (s : State b)
    (σ : Fin n → Fin n)
    (hAB : ABI s g r n) (hR : Room b q r n g)
    (hperm : ∀ j : Fin n, s.mem (word b (g.order+j.val)) = word b (σ j).val)
    (hleft : ∀ i : Fin r, ∀ j : Fin n,
      s.mem (word b (g.src+i.val*n+j.val)) = word b (e (a.left i j)).val)
    (hright : ∀ i : Fin r, ∀ j : Fin n,
      s.mem (word b (g.src+(r+i.val)*n+j.val)) = word b (e (a.right i j)).val)
    (hpc : (code e).span < 2^b) :
    ∃ t, RAM.run (compile (code e)) (bill e g r n) (word b 0) s = some t ∧
      (∀ z : Word b, z.val<g.sorted ∨
         (g.sorted+2*r*n≤z.val ∧ (z.val<g.packed ∨ g.packed+2*r*(packets g n*q)≤z.val)
          ∧ (z.val<g.tensor ∨ g.tensor+r*(r*(packets g n*q))≤z.val)) →
         t.mem z = s.mem z) ∧
      ∀ i j : Fin r, ∀ p < packets g n, ∀ (lane : Fin b) (_hl : lane.val < g.lanes)
        (hp : p*g.lanes+lane.val<n),
        Enc (Image.codec e) t (word b (tensorAddr g q r n i.val j.val p)) lane
          (a.left i (σ ⟨p*g.lanes+lane.val,hp⟩) * a.right j (σ ⟨p*g.lanes+lane.val,hp⟩)) := by
  obtain ⟨t,he,hf,hv⟩ := construct_exec e a g s σ hAB hR hperm hleft hright
  have h := he.run_compile hpc
  have hbill : 0 < bill e g r n := by unfold bill; omega
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by omega))] at h
  exact ⟨t,h,hf,hv⟩

omit [Field F] in
theorem wide_bill (e : F ≃ Fin q) {g : Geometry}
    (hr : 0<r) (hRn : r≤n) (hL : g.lanes = Nat.sqrt r) :
    bill e g r n ≤ (110+40*q+12*(35+Tape.cost (Image.codec e)))*n*r*Nat.sqrt r := by
  have hN : 0<n := by omega
  have hls : 0<g.lanes := hL.symm ▸ Nat.sqrt_pos.mpr hr
  have hb := Table.wide_charge e hr hRn
  have ht := Rows.ticks_le (rows := 2*r) (q := q) hls hN
  have hcopy : OrderCopy.tableBill (2*r) n ≤ 1+40*r*n := by
    unfold OrderCopy.tableBill OrderCopy.rowBill
    have h := Nat.mul_le_mul_left r (show 1≤n by omega)
    nlinarith
  have hcover : n*r ≤ n*r*Nat.sqrt r := by
    simpa using Nat.mul_le_mul_left (n*r) (show 1≤Nat.sqrt r by omega)
  have hexp : 25 + (1+40*r*n) + (1+2*r*n*(20+q*20)) ≤ (110+40*q)*n*r := by
    have h1 : 1 ≤ n*r := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    nlinarith
  have hm := Nat.mul_le_mul_left (110+40*q) hcover
  unfold bill packets
  rw [hL] at ht ⊢
  nlinarith

end WMI.TensorPrune.Input
