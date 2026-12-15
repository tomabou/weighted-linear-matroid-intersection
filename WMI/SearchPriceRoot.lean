import WMI.SearchPriceTapeLevels
import WMI.SearchPriceSupply
import WMI.SearchCutoffPad

/-! Uniform non-numerical part of one real weighted trial, including
setup, cap stop, exact parser handoff and reusable leaf marks. -/
namespace WMI.Search.Build
open WMI.Search WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.GX WMI.GX.Net
variable {b r n : ℕ} {E K F₀ F₁ : Type}
variable [Field K] [DecidableEq E] [DecidableEq K]
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {A : Priority.Stage c F₀ F₁}

def stageCheap (G : Grid b) (f : Frozen) (ss : List Seed) (caps : Budget) (p : ℕ) :=
  cheap caps (G.tree p) (Nested.full f) (Nested.roots ss)+G.fee+
    20*ss.length+15*(Nested.result (Nested.full f) (Nested.roots ss) caps).length+27

theorem stage_cheap (G : Grid b) (mono : Monotone G.cut) (hr : 0<r) (hn : r≤n)
    (actual : A.q.labels.length≤n) (ss : List Seed) (limit : ss.length≤r)
    (clock : G.height=Cuts.height r)
    (cut : G.cut 0=0) (p U : ℕ) (caps : Budget)
    (pass : Track A.q.graph (Nested.full A.q.graph) (supply A)
      (G.cut (0+2^G.height)) G.height U (Nested.roots ss)) :
    stageCheap G A.q.graph ss caps p ≤ 65536*(G.height+1)^2*n := by
  let V := supply A
  let F := Nested.full A.q.graph
  let xs := Nested.roots ss
  let h := G.height
  let W := (window V F (G.cut (0+2^h))).length
  have total : 2^h≤4*r := by
    change 2^G.height≤_
    rw [clock,←Cuts.total]
    exact Cuts.small hr
  have ssN := limit.trans hn
  have input : xs.length≤2*n := by
    change (Nested.roots ss).length≤_
    rw [Nested.roots_length]
    omega
  have verts : V.length≤4*n := by
    have P := supply_bound A
    unfold V
    omega
  have win : W≤4*n := (List.length_filter_le ..).trans verts
  have mass : xs.countP own≤2*n := (List.countP_le_length (p:=own)).trans input
  have Source : A.q.graph.cols ⊆ V := by intro a ha; exact in_supply.mpr (.inr (.inr ha))
  have cheapB := cheap_grid G mono Source (closed_supply A) F xs h 0 p U caps cut.symm pass (root_short _)
  have finish : (Nested.result F xs caps).length≤18*n := by
    have P := length_ticks (pass.base.closed (closed_supply A)) xs pass.nodes pass.limit caps
    change (Nested.result F xs caps).length≤4*W+xs.length at P
    omega
  have heads : G.fee≤2448*n+33 := by
    change 102*(6*2^h-5)+33≤2448*n+33
    omega
  have M : (h+1)*xs.countP own ≤ (h+1)*(2*n) := Nat.mul_le_mul_left _ mass
  have WW : h*(2*h+3)*W ≤ (2*(h+1)^2)*(4*n) := by
    refine Nat.mul_le_mul ?_ win
    nlinarith
  have S : 2^(h+1)≤8*n := by rw [Nat.pow_succ];omega
  have a : n≤(h+1)^2*n := by
    have Q : 1≤(h+1)^2 := Nat.succ_le_of_lt (Nat.pow_pos (Nat.succ_pos h))
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right n Q
  have b : (h+1)*n≤(h+1)^2*n := by
    apply Nat.mul_le_mul_right n
    nlinarith
  change cheap caps (G.tree p) F xs≤2048*((h+1)*xs.countP own+
    h*(2*h+3)*W+(2^(h+1)-1)) at cheapB
  change cheap caps (G.tree p) F xs+G.fee+20*ss.length+
    15*(Nested.result F xs caps).length+27≤65536*(h+1)^2*n
  have hN : 0<n := hr.trans_le hn
  rw [Nat.mul_left_comm (h+1) 2 n] at M
  rw [show 2*(h+1)^2*(4*n)=8*((h+1)^2*n) by ring] at WW
  rw [Nat.mul_assoc]
  omega

end WMI.Search.Build
