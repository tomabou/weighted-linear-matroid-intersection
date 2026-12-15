import WMI.StepTransposeCold

/-! All planes of a fixed finite alphabet, with one common leased tile.
The q constant outer calls are generated algebraically; the dimensions
remain ordinary runtime scalars. -/
namespace WMI.StepTranspose.Planes
open WMI.RAM WMI.Packed WMI.Packed.Walk

variable {b q H z y p d w : ℕ} {s t : State b}

abbrev Z (z H : ℕ) := Rows.parts z (2^H)
abbrev endSrc (p q H z y : ℕ) := Rect.endOf p q (2^H) (Z z H) (Z y H)+q
abbrev endDst (d q H z y : ℕ) := Rect.endOf d q (2^H) (Z y H) (Z z H)+q

structure Args (s : State b) (p d w q H z y : ℕ) : Prop where
  src : s.reg 6 = word b p
  dst : s.reg 7 = word b d
  rows : s.reg 8 = word b z
  cols : s.reg 9 = word b y
  work : s.reg 12 = word b w
  planes : s.reg 13 = word b q
  size : s.reg 16 = word b (2^H)
  depth : s.reg 17 = word b H

structure Room (b q p d w H z y : ℕ) : Prop where
  qPos : 0 < q
  lanes : 2^H ≤ b
  fitSrc : endSrc p q H z y ≤ 2^b
  fitDst : endDst d q H z y ≤ 2^b
  fitWork : w+2^H ≤ 2^b
  xyz : z+2^H < 2^b
  xyy : y+2^H < 2^b
  banks : endSrc p q H z y ≤ d ∨ endDst d q H z y ≤ p
  srcWork : endSrc p q H z y ≤ w ∨ w+2^H ≤ p
  dstWork : endDst d q H z y ≤ w ∨ w+2^H ≤ d

private theorem rebase_end (p k q L U V : ℕ) :
    Rect.endOf (p+k) q L U V = Rect.endOf p q L U V+k := by unfold Rect.endOf;omega

theorem Room.one (R : Room b q p d w H z y) (a : Fin q) :
    Rect.Room b q (p+a.val) (d+a.val) w (2^H) (Z z H) (Z y H) := by
  have az := a.isLt
  have i : z<2^b := (Nat.le_add_right _ _).trans_lt R.xyz
  have j : y<2^b := (Nat.le_add_right _ _).trans_lt R.xyy
  have f := R.fitSrc
  have g := R.fitDst
  have sep := R.banks
  have sw := R.srcWork
  have dw := R.dstWork
  refine ⟨R.qPos,R.lanes,?_,?_,R.fitWork,(Rows.parts_le (Nat.two_pow_pos _)).trans_lt i,
    (Rows.parts_le (Nat.two_pow_pos _)).trans_lt j,?_,?_,?_⟩ <;>
      simp only [rebase_end, endSrc, endDst] at * <;> omega

def before (a : ℕ) : List Op :=
  [.lit 18 a,.alu .add 10 6 18,.alu .add 11 7 18,.mov 14 8,.mov 15 9]
def plane (a : ℕ) : Cmd := .seq (block (before a)) Rect.cold

def each : List (Fin q) → Cmd
  | [] => .skip
  | a::as => .seq (plane a.val) (each as)

def code (q : ℕ) : Cmd := each (List.finRange q)

private theorem start (A : Args s p d w q H z y) (a : Fin q) :
    Rect.ColdArgs (execute (before a.val) s) (p+a.val) (d+a.val) w q H z y := by
  refine ⟨?_,?_,A.work,A.planes,A.rows,A.cols,A.size,A.depth⟩
  · change Bin.eval .add (s.reg 6) (word b a.val) = _
    rw [A.src,wAdd]
  · change Bin.eval .add (s.reg 7) (word b a.val) = _
    rw [A.dst,wAdd]

private theorem plane_saves (a : ℕ) (z : Reg)
    (hz : z.val<10 ∨ z=12 ∨ z=13 ∨ z=16 ∨ z=17) : Rows.saves z (plane a) = true := by
  have hn (r : Reg) (hr : (10≤r.val ∧ r.val≤18) ∧ r≠12 ∧ r≠13 ∧ r≠16 ∧ r≠17 ∨ 19≤r.val) : z≠r := by
    intro e; subst r
    rcases hz with h|h|h|h|h
    · omega
    all_goals (subst z; contradiction)
  have hStripe : Rows.saves z Stripe.command=true := Stripe.saves z ⟨Or.inl (by
    rcases hz with h|h|h|h|h <;> first | omega | (subst z; decide)),
    hn _ (by decide)⟩
  simp [plane,before,Rect.cold,Rect.ceilSetup,Rect.code,Rect.setup,Grid.command,Grid.beginStripe,
    Grid.advanceStripe,Rows.saves,Rows.silent,block,hStripe,
    hn 10 (by decide),hn 11 (by decide),hn 14 (by decide),hn 15 (by decide),hn 18 (by decide),
    hn 19 (by decide),hn 20 (by decide),hn 21 (by decide),hn 22 (by decide),hn 23 (by decide),
    hn 24 (by decide),hn 32 (by decide),hn 33 (by decide),hn 34 (by decide),hn 35 (by decide),
    hn 36 (by decide),hn 37 (by decide),hn 38 (by decide),hn 59 (by decide),hn 60 (by decide),
    hn 61 (by decide),hn 62 (by decide)]

private theorem args_after (A : Args s p d w q H z y) {a k : ℕ} (ex : Exec (plane a) s k t) :
    Args t p d w q H z y := by
  constructor
  all_goals rw [Rows.saved ex _ (plane_saves a _ (by decide))]
  all_goals first | exact A.src | exact A.dst | exact A.rows | exact A.cols | exact A.work | exact A.planes | exact A.size | exact A.depth

def costPlane (z y H : ℕ) := 105*(z*y/(2^H)+z+y+2^H)*(H+1)

private theorem cost_plane (z y H : ℕ) :
    5+100*(z*y/(2^H)+z+y+2^H)*(H+1) ≤ costPlane z y H := by
  let e := z*y/(2^H)+z+y+2^H
  have one : 1≤e := (Nat.two_pow_pos H).trans_le (Nat.le_add_left _ _)
  have f : 5≤5*(e*(H+1)) := by simpa using Nat.mul_le_mul_left 5 (Nat.mul_pos one (Nat.succ_pos H))
  change 5+100*e*(H+1) ≤ 105*e*(H+1)
  rw [show 105*e*(H+1)=100*e*(H+1)+5*(e*(H+1)) by ring]
  omega

private theorem slot_bounds {o q L U V r j : ℕ} (hq : 0<q) (hr : r<U*L) (hj : j<V) :
    o ≤ o+(r*V+j)*q ∧ o+(r*V+j)*q < Rect.endOf o q L U V := by
  have h := Nat.mul_le_mul_right V (Nat.succ_le_of_lt hr)
  rw [Nat.succ_mul] at h
  have h' : r*V+j < (U*L+1)*V := by rw [Nat.succ_mul];omega
  have a := Nat.mul_lt_mul_of_pos_right h' hq
  unfold Rect.endOf
  rw [← Nat.mul_assoc]
  omega

private theorem slot_range {o q L U V r j : ℕ} (hfit : Rect.endOf o q L U V≤2^b)
    (hq : 0<q) (hr : r<U*L) (hj : j<V) :
    o ≤ (Rect.slot b o q V r j).val ∧ (Rect.slot b o q V r j).val < Rect.endOf o q L U V := by
  obtain ⟨h₁,h₂⟩ := slot_bounds (o:=o) hq hr hj
  unfold Rect.slot
  rw [word_exact (h₂.trans_le hfit)]
  exact ⟨h₁,h₂⟩

def Frame (s t : State b) (d w q H z y : ℕ) : Prop :=
  ∀ a : Word b, (a.val<d ∨ endDst d q H z y≤a.val) →
    (a.val<w ∨ w+2^H≤a.val) → t.mem a=s.mem a

def OtherPlane (s t : State b) (d q H z y : ℕ) (e : Fin q) : Prop :=
  ∀ r<Z y H*2^H, ∀ j<Z z H,
    t.mem (Rect.slot b (d+e.val) q (Z z H) r j)=s.mem (Rect.slot b (d+e.val) q (Z z H) r j)

def PlaneView (s t : State b) (p d q H z y : ℕ) (a : Fin q) : Prop :=
  ∀ r<z,∀ c<y,
    bit (t.mem (Rect.slot b (d+a.val) q (Z z H) c (r/(2^H)))) (r%(2^H)) =
    bit (s.mem (Rect.slot b (p+a.val) q (Z y H) r (c/(2^H)))) (c%(2^H))

private theorem frame_slots (R : Room b q p d w H z y) {a : Fin q}
    (fr : Grid.Frame s t (d+a.val) w (Z z H*q) q (2^H*(Z z H*q)) (2^H)
      (Z z H) (Z y H)) : Frame s t d w q H z y := by
  intro x hx hw
  have ra := R.one a
  apply fr x
  · intro k hk e
    have h := congrArg Fin.val e
    have hf : w+k*1<2^b := (show TileRoom b w 1 (2^H) from
      ⟨by decide,by simpa using R.fitWork,R.lanes⟩).valid hk
    unfold addr at h
    rw [word_exact hf,Nat.mul_one] at h
    omega
  · intro i hi j hj r hr e
    have h := congrArg Fin.val e
    rw [Rect.dst_slot] at h
    have hg : j*(2^H)+r<Z y H*(2^H) := by
      have hh := Nat.mul_le_mul_right (2^H) (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at hh
      omega
    have rr := slot_range (r:=j*(2^H)+r) (j:=i) ra.fitDst R.qPos hg hi
    rw [h] at hx
    have qf := a.isLt
    rw [rebase_end] at rr
    unfold endDst at hx
    omega

private theorem otherPlane (R : Room b q p d w H z y) {a e : Fin q} (ne : e≠a)
    (fr : Grid.Frame s t (d+a.val) w (Z z H*q) q (2^H*(Z z H*q)) (2^H)
      (Z z H) (Z y H)) : OtherPlane s t d q H z y e := by
  intro r hr j hj
  let x := Rect.slot b (d+e.val) q (Z z H) r j
  have ra := R.one a
  have re := R.one e
  have rx := slot_range (r:=r) (j:=j) re.fitDst R.qPos hr hj
  apply fr x
  · intro k hk e'
    have h := congrArg Fin.val e'
    have hf : w+k*1<2^b := (show TileRoom b w 1 (2^H) from
      ⟨by decide,by simpa using R.fitWork,R.lanes⟩).valid hk
    unfold addr at h
    rw [word_exact hf,Nat.mul_one] at h
    rw [rebase_end] at rx
    have hw := R.dstWork
    change x.val=w+k at h
    change d+e.val≤x.val ∧ x.val<Rect.endOf d q (2^H) (Z y H) (Z z H)+e.val at rx
    have he := e.isLt
    unfold endDst at hw
    omega
  · intro i hi c hc u hu e'
    rw [Rect.dst_slot] at e'
    have hrows : c*(2^H)+u<Z y H*(2^H) := by
      have hh := Nat.mul_le_mul_right (2^H) (Nat.succ_le_of_lt hc)
      rw [Nat.succ_mul] at hh
      omega
    have hefit := (slot_bounds (o:=d+e.val) R.qPos hr hj).2.trans_le re.fitDst
    have hafit := (slot_bounds (o:=d+a.val) R.qPos hrows hi).2.trans_le ra.fitDst
    have eg := congrArg Fin.val e'
    change (Rect.slot b (d+e.val) q (Z z H) r j).val = _ at eg
    unfold Rect.slot at eg
    rw [word_exact hefit,word_exact hafit] at eg
    have nc : e.val+(r*Z z H+j)*q = a.val+((c*(2^H)+u)*Z z H+i)*q := by omega
    have mm := congrArg (fun n=>n%q) nc
    rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt e.isLt,Nat.mod_eq_of_lt a.isLt] at mm
    exact ne (Fin.ext mm)

private theorem sourceWord (R : Room b q p d w H z y) {a : Fin q}
    (F : Frame s t d w q H z y) {r j : ℕ} (hr : r<z) (hj : j<Z y H) :
    t.mem (Rect.slot b (p+a.val) q (Z y H) r j)=s.mem (Rect.slot b (p+a.val) q (Z y H) r j) := by
  have ra := R.one a
  have bounds := slot_range (r:=r) (j:=j) ra.fitSrc R.qPos
    (hr.trans_le (Rect.cover z _ (Nat.two_pow_pos H))) hj
  rw [rebase_end] at bounds
  have ba := R.banks
  have sa := R.srcWork
  have a' := a.isLt
  unfold endSrc at ba sa
  apply F <;> omega

private theorem plane_exec (A : Args s p d w q H z y) (R : Room b q p d w H z y) (a : Fin q) :
    ∃ t k, Exec (plane a.val) s k t ∧ k≤costPlane z y H ∧ Args t p d w q H z y ∧
      PlaneView s t p d q H z y a ∧ Frame s t d w q H z y ∧
      ∀ e : Fin q,e≠a → OtherPlane s t d q H z y e := by
  let u := execute (before a.val) s
  obtain ⟨t,k,run,cost,view,fr⟩ := Rect.cold_exec (start A a) (R.one a) R.xyz R.xyy
  have he : Exec (plane a.val) s (5+k) t := .seq (block_exec _ _) run
  have ff := frame_slots R fr
  exact ⟨t,5+k,he,(by have h := cost_plane z y H;omega),args_after A he,
    view,ff,fun e ne => otherPlane R ne fr⟩

theorem each_exec (A : Args s p d w q H z y) (R : Room b q p d w H z y)
    (planes : List (Fin q)) :
    ∃ t k, Exec (each planes) s k t ∧ k≤planes.length*costPlane z y H ∧
      Frame s t d w q H z y ∧ (∀ e∈planes,PlaneView s t p d q H z y e) ∧
      (∀ e∉planes,OtherPlane s t d q H z y e) := by
  induction planes generalizing s with
  | nil => exact ⟨s,0,.skip,by simp,fun _ _ _ => rfl,by simp,fun _ _ _ _ _ _=>rfl⟩
  | cons a as ih =>
    obtain ⟨u,k,run,kcost,A',v,F,others⟩ := plane_exec A R a
    obtain ⟨t,l,rest,lcost,ff,vs,os⟩ := ih A'
    refine ⟨t,k+l,.seq run rest,?_,fun x xa xw => (ff x xa xw).trans (F x xa xw),?_,?_⟩
    · simp only [List.length_cons,Nat.succ_mul]
      omega
    · intro e he r hr c hc
      by_cases es : e∈as
      · have hh := vs e es r hr c hc
        have c' : c/(2^H)<Z y H := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos H)).mpr
          (hc.trans_le (Rect.cover y _ (Nat.two_pow_pos H)))
        rw [sourceWord R F hr c'] at hh
        exact hh
      · have eq := (List.mem_cons.mp he).resolve_right es
        subst e
        have rr : r/(2^H)<Z z H := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos H)).mpr
          (hr.trans_le (Rect.cover z _ (Nat.two_pow_pos H)))
        rw [os a es c (hc.trans_le (Rect.cover y _ (Nat.two_pow_pos H))) _ rr]
        exact v r hr c hc
    · intro e he r hr j hj
      have h₁ : e∉as := fun ne => he (List.mem_cons_of_mem _ ne)
      have h₂ : e≠a := fun ne => he (List.mem_cons.mpr (.inl ne))
      exact (os e h₁ r hr j hj).trans (others e h₂ r hr j hj)

theorem exec (A : Args s p d w q H z y) (R : Room b q p d w H z y) :
    ∃ t k, Exec (code q) s k t ∧ k≤q*costPlane z y H ∧
      Frame s t d w q H z y ∧ ∀ a : Fin q, PlaneView s t p d q H z y a := by
  obtain ⟨t,k,run,cost,frame,V,_⟩ := each_exec A R (List.finRange q)
  exact ⟨t,k,run,by simpa using cost,frame,fun a => V a (List.mem_finRange a)⟩


def FieldImage {F : Type} (e : F ≃ Fin q) (s : State b)
    (p H height width : ℕ) (hb : 2^H≤b) (X : Fin height → Fin width → F) : Prop :=
  ∀ (r : Fin height) (c : Fin width),
    Enc (Image.codec e) s (Rect.slot b p q (Z width H) r.val (c.val/(2^H)))
      ⟨c.val%(2^H),(Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le hb⟩ (X r c)

theorem field_exec {F : Type} (e : F ≃ Fin q) (A : Args s p d w q H z y)
    (R : Room b q p d w H z y) (X : Fin z → Fin y → F)
    (inImage : FieldImage e s p H z y R.lanes X) :
    ∃ t k, Exec (code q) s k t ∧ k≤q*costPlane z y H ∧
      Frame s t d w q H z y ∧ FieldImage e t d H y z R.lanes (fun c r => X r c) := by
  obtain ⟨t,k,run,cost,frame,V⟩ := exec A R
  refine ⟨t,k,run,cost,frame,?_⟩
  intro c r a
  have old := inImage r c a
  have eq (p n r j a : ℕ) :
      Bin.eval .add (Rect.slot b p q n r j) (word b a) = Rect.slot b (p+a) q n r j := by
    unfold Rect.slot
    rw [wAdd]
    congr 1
    omega
  unfold slot Image.codec hit at old ⊢
  dsimp only at old ⊢
  rw [eq] at old ⊢
  change bit (t.mem (Rect.slot b (d+(e a).val) q (Z z H) c.val (r.val/(2^H)))) (r.val%(2^H)) = true ↔ _
  rw [V (e a) r.val r.isLt c.val c.isLt]
  exact old

theorem compiled {F : Type} (e : F ≃ Fin q) (A : Args s p d w q H z y)
    (R : Room b q p d w H z y) (X : Fin z → Fin y → F) (pc : (code q).span<2^b)
    (input : FieldImage e s p H z y R.lanes X) :
    ∃ t k, RAM.run (compile (code q)) (k+1) (word b 0) s = some t ∧
      k+1≤q*costPlane z y H+1 ∧ Frame s t d w q H z y ∧
      FieldImage e t d H y z R.lanes (fun c r => X r c) := by
  obtain ⟨t,k,run,cost,frame,image⟩ := field_exec e A R X input
  exact ⟨t,k,run.run_compile pc,by omega,frame,image⟩

end WMI.StepTranspose.Planes
