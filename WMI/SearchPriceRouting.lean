import WMI.SearchPriceTokenSplit

/-! Full native route and tape overhead. Crossing records are charged
by the exact packed child input, not by an unfiltered exchange graph. -/
namespace WMI.Search.Build
open WMI.Search WMI.Search.Cut WMI.Search.Recursive WMI.Search.RouteRAM WMI.Search.Nested.Dispatch
variable {b : ℕ} {α : Type} {g f : Frozen} {V : Seen} {k top : ℕ} {xs : List Token}

theorem window_split (lower : f.cut≤k) (upper : k≤top) :
    (window V f k).length+(window V (Nested.high f k) top).length=(window V f top).length := by
  induction V with
  | nil => rfl
  | cons v vs ih =>
    by_cases l : f.cut≤f.rank v <;> by_cases a : k≤f.rank v <;> by_cases c : f.rank v<top
    all_goals simp [window,Nested.high,l,a,c] at ih ⊢
    all_goals try have e : f.rank v<k := by omega
    all_goals try have e : ¬f.rank v<k := by omega
    all_goals simp_all <;> omega

theorem column_window (on : On g f) (incl : g.cols ⊆ V) (k : ℕ) :
    (Nested.high f k).dag.columns.length ≤ (window V f k).length := by
  apply (Nested.high f k).dag.distinct.length_le_of_subset
  rw [on.columns]
  intro v hv
  obtain ⟨m,h⟩ := List.mem_filter.mp hv
  obtain ⟨w,j⟩ := List.mem_filter.mp m
  exact List.mem_filter.mpr ⟨incl w,by
    simp only [decide_eq_true_eq] at h j ⊢
    rw [on.rank]
    exact ⟨j,h⟩⟩

theorem child_len (f : Frozen) (xs : List Token) :
    (Nested.calls f xs).length=2*(Nested.calls f xs).countP own+1 := by
  unfold Nested.calls
  rw [pull_len,own_pull]

def tapeMass (caps : Budget) : Nested.Dispatch.Plan α → Frozen → List Token → ℕ
  | .leaf ..,_,_ => 0
  | .node k _ a _ _ _ _ b _,f,xs =>
    let g := Nested.high f k
    let ys := Nested.result g xs caps
    let zs := Nested.crossings f k ys
    ys.length+tapeMass caps a g (Nested.calls g xs)+tapeMass caps b f (Nested.calls f zs)

def cheap (caps : Budget) (P : Nested.Dispatch.Plan α) (f : Frozen) (xs : List Token) :=
  routingPrice caps P f xs + 100*tapeMass caps P f xs

theorem cheap_node (caps : Budget) (P Q : Nested.Dispatch.Plan α) (f : Frozen) (k a z x y w : ℕ)
    (B : α) (xs : List Token) :
    let g := Nested.high f k
    let ys := Nested.result g xs caps
    let zs := Nested.crossings f k ys
    let xh := Nested.calls g xs
    let xl := Nested.calls f zs
    cheap caps (.node k a P z B x y Q w) f xs =
      cheap caps P g xh + cheap caps Q f xl +
        (110*(xs.length+zs.length)+
         36*((Nested.result g xh caps).length+(Nested.result f xl caps).length)+154+100*ys.length) := by
  simp [cheap,routingPrice,tapeMass,routeFee]
  omega

set_option maxHeartbeats 500000 in
theorem cheap_grid (G : Grid b) (mono : Monotone G.cut)
    (incl : g.cols ⊆ V) (closed : Closed g V) (f : Frozen) (xs : List Token)
    (h j p U : ℕ) (caps : Budget) (cut : f.cut=G.cut j)
    (pass : Track g f V (G.cut (j+2^h)) h U xs)
    (short : xs.length≤2*xs.countP own+1) :
    cheap caps (plan G h j p) f xs ≤ 2048*((h+1)*xs.countP own+
      h*(2*h+3)*(window V f (G.cut (j+2^h))).length+(2^(h+1)-1)) := by
  induction h generalizing j p f xs with
  | zero => simp [cheap,plan,routingPrice,tapeMass]; omega
  | succ h ih =>
    let K := G.cut (j+2^h)
    let T := G.cut (j+2^(h+1))
    let F := Nested.high f K
    let ys := outHigh f K xs caps
    let zs := insertions f K xs caps
    let xh := Nested.calls F xs
    let xl := Nested.calls f zs
    let wu := (window V F T).length
    let wl := (window V f K).length
    let wt := (window V f T).length
    have lower : f.cut≤K := cut.symm ▸ mono (Nat.le_add_right j _)
    have upper : K≤T := mono (by rw [Nat.pow_succ];have := Nat.two_pow_pos h;omega)
    have card : wl+wu=wt := window_split lower upper
    have C := column_window pass.base incl K
    have real : wu≤wt := by omega
    have Y : ys.length≤4*wu+xs.length :=
      length_ticks (f:=F) (top:=T) (pass.base.closed closed) xs pass.nodes
       (fun x hx => by have H := pass.limit x hx;cases x <;> exact H) caps
    have Z : zs.length≤ys.length+(Nested.high f K).dag.columns.length :=
      (first_space _ _ [] _).trans (Nat.add_le_add_left (List.length_filter_le _ _) _)
    have splitCount : xh.countP own+xl.countP own ≤ xs.countP own+4*wu+wl :=
      by
        have H := own_split pass closed K caps
        change xh.countP own+xl.countP own ≤ xs.countP own+4*wu+(Nested.high f K).dag.columns.length at H
        omega
    have Fbound := pass.upper lower
    have Gbound := pass.lower closed K caps
    have E : j+2^h+2^h=j+2^(h+1) := by rw [Nat.pow_succ];omega
    have A := ih F xh (j+2^h) (p+G.step) rfl (by rwa [E]) (child_len F xs).le
    have B := ih f xl j (p+delta G h+G.step+G.step+G.step) cut Gbound (child_len f zs).le
    have Ar : (Nested.result F xh caps).length≤4*wu+xh.length :=
      length_ticks (Fbound.base.closed closed) xh Fbound.nodes Fbound.limit caps
    have Br : (Nested.result f xl caps).length≤4*wl+xl.length :=
      length_ticks (Gbound.base.closed closed) xl Gbound.nodes Gbound.limit caps
    have LL : xh.length+xl.length≤2*(xs.countP own+4*wt)+2 := by
      have H := child_len F xs
      have J := child_len f zs
      change xh.length=2*xh.countP own+1 at H
      change xl.length=2*xl.countP own+1 at J
      omega
    have route :
        110*(xs.length+zs.length)+36*((Nested.result F xh caps).length+
          (Nested.result f xl caps).length)+154+100*ys.length ≤ 2048*(xs.countP own+wt+1) := by omega
    have S : (h+1)*(xh.countP own+xl.countP own) ≤ (h+1)*(xs.countP own+4*wt) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [E] at A
    change cheap caps (plan G h (j+2^h) (p+G.step)) F xh ≤
      2048*((h+1)*xh.countP own+h*(2*h+3)*wu+(2^(h+1)-1)) at A
    change cheap caps (plan G h j (p+delta G h+G.step+G.step+G.step)) f xl ≤
      2048*((h+1)*xl.countP own+h*(2*h+3)*wl+(2^(h+1)-1)) at B
    have massEq : h*(2*h+3)*wl+h*(2*h+3)*wu=h*(2*h+3)*wt := by rw [←Nat.mul_add,card]
    have carry : (h+1)*(xs.countP own+4*wt)+xs.countP own+h*(2*h+3)*wt+wt =
      (h+1+1)*xs.countP own+(h+1)*(2*(h+1)+3)*wt := by ring
    have powEq : (2:ℕ)^(h+1+1)=2*2^(h+1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have pos := Nat.two_pow_pos (h+1)
    rw [plan,cheap_node]
    change cheap caps (plan G h (j+2^h) (p+G.step)) F xh +
      cheap caps (plan G h j (p+delta G h+G.step+G.step+G.step)) f xl +
      (110*(xs.length+zs.length)+36*((Nested.result F xh caps).length+
          (Nested.result f xl caps).length)+154+100*ys.length) ≤
        2048*((h+1+1)*xs.countP own+(h+1)*(2*(h+1)+3)*wt+(2^(h+1+1)-1))
    rw [Nat.mul_add (h+1) (xh.countP own) (xl.countP own)] at S
    rw [Nat.mul_add (h+1) (xs.countP own) (4*wt)] at S carry
    omega

end WMI.Search.Build
