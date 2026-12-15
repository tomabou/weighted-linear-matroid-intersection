import WMI.SearchPanelTallRoom

/-! Discharge both resource records of the actual recursive crossing.
One real uniformly tiled multiplication command covers both orientations.
The width certificate comes from its chosen displacement exponent, not
from evaluating any of the future product values. -/
namespace WMI.Search.Build.PanelLease
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Search.Gather WMI.Search.Gather.Numeric
open WMI.PivotCache
noncomputable section
variable {F : Type} [Field F] {q b N g e line iota a k p y L H h fee shift cw : ℕ}
variable {enc : F ≃ Fin q} {W : Warp} {M : Meta} {s : State b} {inner : Cmd}
variable {η time : ℝ} {ids : ℕ→ℕ}

theorem tail_of_width (Lpos : 0<L) (shape : Rows.parts y L=p+1) :
    ∃ v, y=p*L+v ∧ 0<v ∧ v≤L := by
  have yp : 0<y := by
    by_contra! h
    have eq : y=0 := by omega
    rw [eq,Rows.parts_zero Lpos] at shape
    omega
  have Q : (y-1)/L=p := by
    unfold Rows.parts at shape
    rw [show y+L-1=(y-1)+L by omega,Nat.add_div_right _ Lpos] at shape
    omega
  refine ⟨(y-1)%L+1,?_,by omega,?_⟩
  · have E := Nat.mod_add_div (y-1) L
    rw [Q,Nat.mul_comm L p] at E
    omega
  · have E := Nat.mod_lt (y-1) Lpos
    omega

/-- The same native opcode stream is flexible in its aspect. Left
dispatch feeds rows×history×target-packets; right dispatch feeds
target-rows×history×source-packets. -/
def Family (enc : F ≃ Fin q) (η : ℝ) : Prop :=
  ∃ (inner : Cmd) (e : ℕ) (time : ℝ), q+8≤e ∧ 0<time ∧
    ∀ shift : ℕ, ∃ cw, 0<cw ∧
      ∀ {p k w N b base : ℕ} {up : ℕ} {s : State b},
        p≤N → k≤N → w≤N → base≤(N+2)^shift → base+(N+2)^e<2^b →
        wordBits cw N≤b → Call.Args s (word b base) (p*k+k*w) up 0 (p*k) p k w →
        ∃ t ticks ptr outStep, Exec inner s ticks t ∧ ((ticks+1:ℕ):ℝ)≤time*(1+Tile.work p k w η) ∧
          Call.Product enc s t (word b base) ((N+2)^e) 0 (p*k) p k w ptr outStep

theorem family (enc : F ≃ Fin q) (positive : 0<η) : Family enc η := by
  obtain ⟨op,e,time,pos,H⟩ := Tile.tiled_accelerated enc 3 positive
  let big := max e (q+8)
  refine ⟨op,big,time,le_max_right _ _,pos,?_⟩
  intro shift
  obtain ⟨cw,hcw,Q⟩ := H shift
  refine ⟨cw,hcw,?_⟩
  intro p k w N b base up s hp hk hw disp room bits args
  have B : base<2^b := (Nat.le_add_right _ _).trans_lt room
  obtain ⟨_,t,ticks,ptr,outStep,exec,_,tick,correct⟩ :=
    Q (whole hp hk hw (by decide)) ((min_le_left p w).trans (by omega))
      (by rw [word_exact B];exact disp) bits args
  have e' : (N+2)^e≤(N+2)^big := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  exact ⟨t,ticks,ptr,outStep,exec,tick,Tile.widen_product correct e' (by rwa [word_exact B])⟩

variable (Mat : ∀ {p k w N b base : ℕ} {up : ℕ} {s : State b},
        p≤N → k≤N → w≤N → base≤(N+2)^shift → base+(N+2)^e<2^b →
        wordBits cw N≤b → Call.Args s (word b base) (p*k+k*w) up 0 (p*k) p k w →
        ∃ t ticks ptr outStep, Exec inner s ticks t ∧ ((ticks+1:ℕ):ℝ)≤time*(1+Tile.work p k w η) ∧
          Call.Product enc s t (word b base) ((N+2)^e) 0 (p*k) p k w ptr outStep)

include Mat in
theorem left_resources (G : Ports W M line N g iota) (S : Sizes b q N g) (B : Sizes b q N e)
    (le : (N+2)^e≤slab N g) {limit store : ℕ} (ha : a≤N) (hk : k≤N) (hy : y≤N)
    (lane : L≤b) (Lpos : 0<L) (off : W.off<L)
    (hfloor : h≤line) (iotaEnd : iota+max k (max a p)≤h) (hi : finish line N g<2^b)
    (dim : Rows.parts y L=p) (src : ∀ j, j+1=p → ForwardSource W limit k j q h)
    (raw : IndexCopy.Index s iota (max k (max a p)) id) (rows : ∀ i<a, ids i<limit)
    (disp : W.lease≤(N+2)^shift) (bits : wordBits cw N≤b)
    (text : (Numeric.product false enc inner).span<2^b)
    (price : time*(1+Tile.work a k p η)+(Numeric.overhead false q a k p:ℝ)+129≤(fee:ℝ)) :
    Flexible.Resources enc false inner s W M h (pos line N g 8) fee a k p L y store ids := by
  have wp : p≤N := dim ▸ (Rows.parts_le Lpos).trans hy
  have stack := pos_separate (line:=line) (g:=g) S.nonempty
  have address : W.lease+(N+2)^e<2^b := by rw [G.lease];unfold pos at stack ⊢;omega
  refine ⟨by rw [G.table];exact raw,?_⟩
  intro nz j hj
  obtain ⟨v,len,positive,short⟩ := tail_of_width Lpos (dim.trans hj)
  have pair := B.mul_double (x:=a) (y:=k) (x':=k) (y':=p) (by omega) (by omega) (by omega) (by omega)
  change (a*k+k*p)*q≤(N+2)^e at pair
  have room : Numeric.Room b q h (pos line N g 8) N e W M a k j L v ids ∧
      IndexCopy.RectRoom b q W.lp M.line W.table W.ls q W.lease a k ids id := by
    exact forward_room G S ha hk (by omega) (by rw [←len];exact hy) lane Lpos off short
      hfloor (by omega) hi rows (src j hj.symm) (by rwa [←hj]) le
  have numeric : Flexible.Kernel inner enc b N e W a k p (time*(1+Tile.work a k p η)) :=
    fun v arg => Mat ha hk wp disp address bits arg
  exact ⟨N,e,v,_,len,room.1,room.2,numeric,text,price⟩

include Mat in
theorem right_resources (G : Ports W M line N g iota) (radix : W.radix=pos line N g 5)
    (S : Sizes b q N g) (B : Sizes b q N e) (le : (N+2)^e≤slab N g)
    {limit : ℕ} (ha : a≤N) (hk : k≤N) (hy : y≤N)
    (lane : 2^H≤b) (off : W.off<2^H)
    (hfloor : h≤line) (iotaEnd : iota+max (max y k) (max a p)≤h) (hi : finish line N g<2^b)
    (dim : Rows.parts y (2^H)=p) (src : ∀ j, j+1=p → TallSource W limit y k j q h H)
    (raw : IndexCopy.Index s iota (max (max y k) (max a p)) id) (rows : ∀ i<a, ids i<limit)
    (disp : W.lease≤(N+2)^shift) (bits : wordBits cw N≤b)
    (price : time*(1+Tile.work y k (Rows.parts a (2^H)) η)+(Tall.overhead q a k y H p:ℝ)+129≤(fee:ℝ)) :
    Tall.Budget inner enc s W M h (pos line N g 8) fee a k p y H ids := by
  have wp : p≤N := dim ▸ (Rows.parts_le (Nat.two_pow_pos _)).trans hy
  have cp : Rows.parts a (2^H)≤N := (Rows.parts_le (Nat.two_pow_pos _)).trans ha
  have stack := pos_separate (line:=line) (g:=g) S.nonempty
  have address : W.lease+(N+2)^e<2^b := by rw [G.lease];unfold pos at stack ⊢;omega
  have floor : h≤M.spill := by rw [G.spill];unfold pos;omega
  refine ⟨by rw [G.table];exact raw,by rw [G.table];omega,floor,?_⟩
  intro nz j hj
  obtain ⟨v,len,positive,short⟩ := tail_of_width (Nat.two_pow_pos _) (dim.trans hj)
  have R := tall_room G radix S B le ha hk hy nz len positive short lane off hfloor (by rwa [←hj]) hi
    rows (src j hj.symm)
  have recipe : Tall.Recipe inner enc (Tall.lift W M q H) b ((N+2)^e) a k y H
      (time*(1+Tile.work y k (Rows.parts a (2^H)) η)) :=
    fun x args => Mat hy hk cp disp address bits args
  exact ⟨(N+2)^e,v,_,R,recipe,price⟩

end
end WMI.Search.Build.PanelLease
