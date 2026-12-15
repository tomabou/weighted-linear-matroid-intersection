import WMI.SearchStripeHeader

/-! # The same counted pass emits the merge labels, price matrix and native header -/
namespace WMI.Search.Stripe
open WMI.RAM WMI.GX.Bits WMI.Search.Splice
variable {b a p n l k q i j r d w g h : ℕ} {s t u : State b} {side : Bool}
open WMI.Search.Nested.Dispatch
variable {M : Gather.Meta} {B : Panel b} {addr e z : ℕ} {xs : ℕ → Item}

theorem Tiled.keep (tile : Tiled s side d g w l n k xs)
    (low : d+2*n≤g) (fit : g+k*(w+1)<2^b)
    (fr : ∀ z : Word b, d≤z.val → z.val<g+k*(w+1) → t.mem z=s.mem z) :
    Tiled t side d g w l n k xs := by
  intro j hj
  have bound := Nat.mul_le_mul_right (w+1) hj
  rw [Nat.succ_mul] at bound
  have more := Nat.mul_le_mul_right l hj
  rw [Nat.succ_mul] at more
  by_cases small : j*l<n
  · have same (z : ℕ) (lo : d≤z) (hi : z<g+k*(w+1)) : t.mem (word b z)=s.mem (word b z) :=
      fr _ (by rw [word_exact (by omega)];exact lo) (by rw [word_exact (by omega)];exact hi)
    obtain ⟨full,last⟩ := tile j hj
    constructor
    · intro i hi
      obtain ⟨pair,lane⟩ := full i hi
      refine ⟨⟨(same _ (by omega) (by omega)).trans pair.1,
        (same _ (by omega) (by omega)).trans pair.2⟩,?_⟩
      intro y hy
      obtain ⟨size,data⟩ := lane y hy
      exact ⟨size,fun z hz => by rw [same _ (by omega) (by omega),data _ hz]⟩
    · intro i hi
      rw [same _ (by omega) (by omega),last _ hi]
  · obtain ⟨_,last⟩ := tile j hj
    refine ⟨fun i hi => False.elim (by omega),?_⟩
    intro i hi
    rw [fr _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega),
      last _ hi]

structure Geom (M : Gather.Meta) (B : Panel b) (side : Bool) (addr n : ℕ) : Prop where
  count : Count n B.slots.L B.slots.k
  width : B.planes+1≤b
  word : 1<b
  lane : B.slots.L≤b
  size : n<2^b
  lower : addr+Gather.beginAt side+13≤B.table
  mid : B.table+2*n≤M.targets
  top : M.targets+B.slots.k*(B.planes+1)<2^b

structure Out (M : Gather.Meta) (B : Panel b) (side : Bool) (addr n : ℕ)
    (xs : ℕ → Item) (s t : State b) : Prop where
  header : Lanes.Written t (addr+Gather.beginAt side) (M.header B)
  columns : Tiled t side B.table M.targets B.planes B.slots.L n B.slots.k xs
  keep : ∀ i : Reg, i.val≤92 ∨ 134 < i.val → t.reg i=s.reg i
  mem : ∀ z : Word b, z.val<addr+Gather.beginAt side ∨
    M.targets+B.slots.k*(B.planes+1)≤z.val → t.mem z=s.mem z

theorem emit_exec (geo : Geom M B side addr n) (pin : s.reg 92=word b addr)
    (src : Lanes.Written s (addr+Gather.beginAt side+13) (seed M B a p q h n))
    (tape : Tape s a p q h B.table B.planes n xs) :
    ∃ t j, Exec (emit side) s j t ∧ j≤90+cost B.planes n B.slots.k ∧
      Out M B side addr n xs s t := by
  let v := execute (init side) (execute (read side) s)
  obtain ⟨pre,payload,mem,keep⟩ := map_seed pin src
  have lo := geo.lower
  have mid := geo.mid
  have high := geo.top
  have cells : Tape v a p q h B.table B.planes n xs :=
    fun i hi => (tape i hi).keep le_rfl (by omega) (fun z _ => congrFun mem z)
  obtain ⟨u,j,go,price,bank,frame,tile⟩ :=
    run pre cells geo.width geo.word geo.lane geo.size mid high geo.count
  obtain ⟨header,fr,pass⟩ := materialize payload go
    (by rw [← Nat.zero_add B.slots.k];exact bank.done) bank.one (by omega)
  refine ⟨_,_,.seq (block_exec _ _) (.seq (block_exec _ _) (.seq go (block_exec _ _))),
    ?_,header,tile.keep mid high (fun z hz _ => fr z (.inr (by omega))),?_,?_⟩
  · change 57+(7+(j+26))≤_
    omega
  · intro i ok
    exact (pass _ (by rintro rfl;omega)).trans ((saved go _ (by omega)).trans (keep _ ok))
  · intro z hz
    exact (fr z (by omega)).trans ((frame z (by omega) (by omega)).trans (congrFun mem z))

end WMI.Search.Stripe
