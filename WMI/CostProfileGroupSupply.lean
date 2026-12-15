import WMI.CostProfileGroupWide
import WMI.CostProfileSchurNative
import WMI.CostProfilePositiveProducer

/-! Cold very-wide profile selection from the fixed native Schur program.
The only multiplier is the selected accelerated callable Word-RAM code.
The selected profile itself is not an input or certificate. -/
namespace WMI.Cost.ProfileDriver.Groups

open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Contract WMI.Cold
open WMI.TensorPrune WMI.TensorPrune.Order
open WMI.Cost.Aspect
variable {F : Type} [Field F] [DecidableEq F] {q : ℕ}

def WideProduct (e : F ≃ Fin q) (C cw space : ℕ) (time η : ℝ) (mul : Cmd) :=
  ∀ {b N h base sp} {g : Layout}
    {M : Matrix (Fin (height (h+1))) (Fin g.columns) F}
    {Y : Matrix (Fin (height h)) (Fin g.columns) F},
    wordBits cw N≤b → height h≤N+2 →
    MultiplyGroup (b:=b) e g h ((height h)^C) N (addrExponent q C) base sp ((N+2)^space)
      (mulFee time (1+(C:ℝ)+η/2) (height h)) M Y mul

theorem supply {r N d b C cw space expo qB : ℕ} {a : Problem F r N}
    (e : F ≃ Fin q) (P : Program) (mul : Cmd) (time η : ℝ)
    (hp : WideProduct e C cw space time η mul)
    (ha : a.admissible d) (wide : WMI.Cost.WideFull.Mode N r qB)
    (hx : cw≤expo) (he : q+6+max (roomExponent q C space) 5≤expo)
    (hb : b=wordBits (Cold.factor P q d expo) N) :
    NonemptySupply e b r N (positiveCode e C mul)
      (residualNodeFee b q (Rows.parts N r.sqrt) C time η)
      ((N+2)^(roomExponent q C space)) := by
  intro H l h₁ h₂ v g geom
  let work := (N+2)^(roomExponent q C space)
  let lease := (N+2)^space
  have R : ResidualRoom g b q H work :=
    residual_room (l:=l) e P expo (roomExponent q C space) he ha hb h₁ h₂ work le_rfl
  have w0 : workAt g q H≤(15*q+40)*(N+2)^5 :=
    work_address_bound (l:=l) ha.1 ha.2.1 h₁ h₂
  have hN : 0<N := ha.1.trans_le ha.2.1
  have hFitW : wordBits cw N≤b := wider_word hx hb
  intro i h p z src W s M S J hdr cur addr input size Plan T
  let m := height h
  let k := T.indices.length
  let cap := (2^h)^C
  have hl : h<H := by have := J.base.geom.totalDepth;omega
  have mN : m≤N+2 := local_height ha.1 wide h₂ hl
  have hk : k≤m := T.length_eq.trans_le (WMI.Cost.ProfileDriver.Plan.size_le Plan)
  have capEq : cap=m^C := by unfold cap m;rw [height_eq]
  have fit : ABI.groupEnd q (workAt g q H) (height h) T.indices.length ((2^h)^C) lease≤
      workAt g q H+work := by
    rw [←show m=height h from rfl,←show k=T.indices.length from rfl,←show cap=(2^h)^C from rfl]
    exact ABI.room_growth mN hk capEq.le (E:=space) le_rfl
  have hB : ABI.bankAt q (workAt g q H) (height h) T.indices.length ((2^h)^C)≤(N+2)^(addrExponent q C) := by
    change ABI.bankAt q (workAt g q H) m k cap≤_
    rw [capEq]
    exact lower_bank w0 mN hk
  have hA : height h*T.indices.length+T.indices.length*((2^h)^C)≤(N+2)^(addrExponent q C) := by
    change m*k+k*cap≤_
    rw [capEq]
    exact alpha_bound mN hk
  have hpacks : g.packets=Rows.parts g.columns g.lanes := rfl
  have pFit : g.packets<2^b := by have := geom.base.maskFit;omega
  have cFit : cap<2^b := by
    have hc : cap≤ABI.groupEnd q (workAt g q H) m k cap lease := by
      unfold ABI.groupEnd ABI.groupSpan;omega
    exact hc.trans_lt (fit.trans_lt R.fit)
  have LM (Y : Matrix (Fin (height h)) (Fin g.columns) F) :
    MultiplyGroup (b:=b) e g h cap N (addrExponent q C)
      (ABI.suffix q (workAt g q H) m k) (ABI.groupSpan q m k cap lease) lease
      (mulFee time (1+(C:ℝ)+η/2) (2^h)) M Y mul := by
    rw [capEq,←height_eq]
    exact hp hFitW mN
  obtain ⟨t,n,L,he,hn,Hd,Pz,Pd0,Pd1,fr,agr,ans⟩ :=
    exec_positive e geom J hdr cur addr rfl input Plan T R fit hB hA hpacks hN pFit cFit
      mul (mulFee time (1+(C:ℝ)+η/2) (2^h)) LM
  have NK : positiveTicks q (2^h) k b C g.packets cap (mulFee time (1+(C:ℝ)+η/2) (2^h)) ≤
        residualNodeFee b q (Rows.parts N r.sqrt) C time η h := by
    have h' : k≤2^h := hk.trans_eq (height_eq h)
    have same : frontTicks q (2^h) k b=precursorFee b q (2^h) k := by
      unfold frontTicks precursorFee
      omega
    have gp : g.packets=Rows.parts N r.sqrt := rfl
    simpa only [positiveTicks,same,gp,Nat.add_assoc,cap] using
      (exact_node_le (b:=b) (q:=q) (P:=Rows.parts N r.sqrt) (time:=time) (η:=η) (C:=C) h')
  exact ⟨t,n,L,he,hn.trans NK,Hd,Pz,Pd0,Pd1,fr,agr,ans⟩

theorem actual_wide_producer (e : F ≃ Fin q) (d : ℕ) {η : ℝ} (hη : 0<η) :
    ∃ (cmd : Cmd) (expo C : ℕ), 0<C ∧
      ∀ (P : Program), ∃ M : ℕ, ∀ {r N} (a : Problem F r N) (p qB : ℕ),
        a.admissible d → WMI.Cost.WideFull.Mode N r qB →
        2*nodeExponent C η≤(qB:ℝ)+4 →
        WMI.Cost.WideOuter.Producer e a d (wordBits (Cold.factor P q d expo) N) cmd
          (((M+nonResidualConstant e (Cold.factor P q d expo)+150*d+212:ℕ):ℝ)*
            WMI.Cost.L r^(p+1)*branch N r (p+1) (qB+4) η) := by
  obtain ⟨C,hC,wideFamily⟩ := wide_family e hη
  obtain ⟨mul,cw,space,time,_,ht,_,run⟩ := family_code e (addrExponent q C) (wideFamily _)
  let core := positiveCode e C mul
  let E := roomExponent q C space
  let expo := max cw (max (WMI.Cost.Radix.sortExponent d) (q+6+max E 5))
  let A := nodeA q
  let B := nodeB q C time
  let ν := nodeExponent C η
  refine ⟨producerCmd e d (emptyOrCore core),expo,C,hC,?_⟩
  intro P
  let U := A (Cold.factor P q d expo) time
  let M := ⌈feeConstant (U+7*q) (B+29) η ν⌉₊
  refine ⟨M,?_⟩
  intro r N a p qB ha wide exp
  let b := wordBits (Cold.factor P q d expo) N
  let work := (N+2)^E
  let fee := residualNodeFee b q (Rows.parts N r.sqrt) C time η
  have hb : b=wordBits (Cold.factor P q d expo) N := rfl
  have cwFit : cw≤expo := le_max_left _ _
  have radixFit : WMI.Cost.Radix.sortExponent d≤expo := (le_max_left _ _).trans (le_max_right _ _)
  have roomFit : q+6+max E 5≤expo := (le_max_right _ _).trans (le_max_right _ _)
  have Y : WideProduct e C cw space time η mul := @run
  have native : NonemptySupply e b r N core fee work :=
    supply e P mul time η Y ha wide cwFit roomFit hb
  have nu : 1<ν := by
    unfold ν nodeExponent
    have := Nat.cast_nonneg (α:=ℝ) C
    linarith
  have hU : 0≤U := by unfold U A nodeA;positivity
  have hB : 0≤B := by unfold B nodeB;positivity
  have paid (j : ℕ) : (fee j:ℝ) ≤
      U*(Rows.parts N r.sqrt:ℝ)*(2:ℝ)^((1+η)*(j:ℝ))+B*(2:ℝ)^(ν*(j:ℝ)) :=
    tariff_node_log hC ht.le hη.le ha.1 ha.2.1 le_rfl
  intro s hs
  exact positive_producer e P expo E M p qB core fee work U B η ν ha native le_rfl roomFit
    radixFit hb wide hU hB hη nu exp (Nat.le_ceil _) paid hs

end WMI.Cost.ProfileDriver.Groups

