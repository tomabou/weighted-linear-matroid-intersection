import WMI.GXPreflightCopy

/-! # Trial cuts, from the true live keys, without a second sort -/
namespace WMI.PivotCache.Rebase.Register.Preflight
open WMI.RAM WMI.Search WMI.Search.Cut WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd N ℓ : ℕ}
  {s t v : State b} {E : Type} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
  {u z : Stage c E E} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)} {σ : E ≃ Fin (n+r)}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B : Twin.Book F r n}
  {f : V E r → Bool} {perm : Shift r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}
set_option maxHeartbeats 1800000

variable {start stride : ℕ}

def call := Cmd.seq (block setup) (.seq Cuts.FromRank.code move)
def callFee (r C : ℕ) :=
  setup.length + (Rank.cutTicks (2*C)+10+Cuts.work r (2*C) + (6+14*Cuts.total r))

structure Envelope (lo r n b : ℕ) : Prop where
  low : SlotsInit.stop r n≤lo
  fit : lease lo (Seed.cols r n)<2^b
  span : Radix.baseBits (2*Seed.cols r n)*8≤b

/-- No restrictions on the separation between equal cut values. -/
structure Evidence (u : Stage c E E) (B : Twin.Book F r n) (f : V E r → Bool)
    (xs : List Cuts.Key) : Prop where
  len : (es u f).length=2*(r+(n+r))
  size : xs.length=(es u f).length
  selected : (Cuts.selected r xs).length=r*2
  ordered : (Cuts.cuts r xs).Pairwise (·≤·)
  coverage : ∀ side j, Cuts.scarce u.p u.state side j ∈ Cuts.cuts r xs
  provenance : ∀ a∈xs, ∃ j, a=Cuts.record len (fun x => (B.layout x).labels) j

  perm : xs.Perm (List.ofFn (Cuts.record len (fun x => (B.layout x).labels)))

structure Status (s : State b) (r n lo start stride : ℕ) : Prop extends Args s lo start stride where
  midLoc : s.reg 221=word b (mid lo (Seed.cols r n))
  tokenLoc : s.reg 224=word b (tokens lo (Seed.cols r n))
  num : s.reg 52=word b (Cuts.total r)
  original : s.reg 240=word b (keybase r n)
  count : s.reg 241=word b (2*Seed.cols r n)
  ord : s.reg 242=word b (sorted lo (Seed.cols r n))
  left : s.reg 243=word b (SlotsInit.inv false r n)
  right : s.reg 244=word b (SlotsInit.inv true r n)
  rows : s.reg 245=word b r

theorem called (U : Stored u B s f) (A : Args s lo start stride) (R : Envelope lo r n b) :
    ∃ t k xs, Exec call s k t ∧ k≤callFee r (Seed.cols r n) ∧
      Evidence u B f xs ∧ Status t r n lo start stride ∧
      Cuts.Image t lo start stride (Cuts.cuts r xs) ∧
      Rank.ByPriority t (sorted lo (Seed.cols r n)) (es u f) ∧
      (∀ x : Word b, x.val<lo ∨ mid lo (Seed.cols r n)+8*Seed.cols r n≤x.val →
        t.mem x=s.mem x) ∧ (∀ j, high j → t.reg j=s.reg j) := by
  obtain ⟨H,T,D,mem,fr⟩ := pin U A
  let y := execute setup s
  let C := Seed.cols r n
  have low := R.low
  have hr := U.pos
  have hc : 0<C := by unfold C Seed.cols;omega
  have fit : lo+28*C<2^b := R.fit
  have hlen : (es u f).length=2*C := U.length
  have tail : Rank.last (sorted lo C) (es u f).length≤mid lo C := by
    unfold Rank.last Rank.region;dsimp only
    have := Radix.base_le (show 0<(es u f).length by omega)
    unfold sorted mid;omega
  have cut : 2*Cuts.total r≤8*C := by
    have := Cuts.small hr
    unfold C Seed.cols;omega
  have room : Rank.Bounds b (keybase r n) (sorted lo C) (es u f).length := by
    refine ⟨?_,by unfold mid at tail;omega,by rw [U.length];exact R.span⟩
    have := tape_low r n
    have : 0≤lo := Nat.zero_le _
    unfold SlotsInit.stop at low
    unfold sorted C Seed.cols at *
    omega
  have alive : Stored u B y f := U.keep (by omega) (fun x _ => congrFun mem _)
  have lows (x : Bool) : SlotsInit.inv x r n+C≤sorted lo C := by
    have : SlotsInit.index x r n+2*C≤SlotsInit.stop r n := (SlotsInit.bounds x r n).2
    unfold SlotsInit.inv sorted;change SlotsInit.index x r n+C+C≤_;omega
  obtain ⟨z,k,xs,e,lim,L,S,O,cov,prov,permutation,order,cnt,I,reg,M⟩ :=
    Cuts.FromRank.execution_full U.length (fun x => (B.layout x).labels)
      H room U.small alive.keys (alive.slots false) (alive.slots true) (lows false) (lows true)
      tail hr (by unfold mid;change lo+18*C+2*Cuts.total r<2^b;omega)
  have ok (j : Reg) (hj : high j ∨ j=221 ∨ j=224 ∨ 240≤j.val) :
      z.reg j=y.reg j := by
    unfold high Trials.shield at hj
    simp only [Fin.ext_iff] at hj
    apply reg <;> first | unfold Rank.Active;omega | omega
  have count := Cuts.length S
  obtain ⟨t,et,it,mt,rt⟩ := moved ((ok _ (.inr (.inl rfl))).trans D)
    ((ok _ (.inl (.inr (.inr (.inr (.inl rfl)))))).trans ((fr _ (.inr (.inr (.inr (.inl rfl))))).trans A.base))
    (by rw [count];exact cnt) (by rw [count];exact cut) R.fit I
  have saved (j : Reg) (hj : high j ∨ j=221 ∨ j=224 ∨ 240≤j.val) : t.reg j=y.reg j :=
    (rt j (by tauto)).trans (ok j hj)
  have back (j : Reg) (hj : high j) := (saved j (.inl hj)).trans (fr _ hj)
  have basis : ∀ x j, ((B.layout x).labels (.inl j)).val=
      u.p.tag (if x then u.state.b₁ j else u.state.b₀ j) := by
    intro x j;cases x <;> exact U.basic _ _
  have cov' := Cuts.physical_coverage U.length (fun x => (B.layout x).labels)
    (Cuts.canonical_tier U.aligned U.length) (s:=u.state) basis cov
  refine ⟨t,_,xs,.seq (block_exec _ _) (.seq e et),?_,⟨U.length,L,S,O,cov',prov,permutation⟩,
    ⟨⟨(back _ (by unfold high;tauto)).trans A.base,(back _ (by unfold high;tauto)).trans A.head,
      (back _ (by unfold high;tauto)).trans A.step⟩,(saved _ (by tauto)).trans D,
    (saved _ (by tauto)).trans T,(rt _ (by tauto)).trans cnt,(saved _ (by right;right;right;decide)).trans H.keys,
    (saved _ (by right;right;right;decide)).trans (H.count.trans (by rw [U.length])),
    (saved _ (by right;right;right;decide)).trans H.sorted,
    (saved _ (by right;right;right;decide)).trans H.left,(saved _ (by right;right;right;decide)).trans H.right,
    (saved _ (by right;right;right;decide)).trans H.rows⟩,it,?_,?_,back⟩
  · rw [U.length] at lim
    rw [count]
    exact Nat.add_le_add_left (Nat.add_le_add_right lim _) _
  · obtain ⟨ord,mn,old⟩ := order
    refine ⟨ord,mn,fun i => ?_⟩
    have := i.isLt
    rw [mt _ (.inr (by rw [word_exact (by unfold sorted;change lo+8*C+i.val<2^b;omega)];omega))]
    exact old i
  · intro x hx
    change x.val<lo ∨ mid lo C+8*C≤x.val at hx
    have low' : sorted lo C≤mid lo C := by unfold sorted mid;omega
    unfold sorted at *
    rw [mt _ (by omega),M _ (by change x.val<lo+8*C ∨ Rank.last (lo+8*C) (es u f).length≤x.val;omega)
      (by change x.val<mid lo C ∨ mid lo C+2*Cuts.total r≤x.val;unfold mid at *;omega)]
    exact congrFun mem _
end WMI.PivotCache.Rebase.Register.Preflight
