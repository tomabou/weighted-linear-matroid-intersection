import WMI.StepTransposeStripe

/-! Fixed outer traversal of a padded packed rectangle. Each stripe is a
physical sequence of strided tile transfers, not a callback oracle. -/
namespace WMI.StepTranspose.Grid
open WMI.RAM WMI.Packed WMI.Packed.Walk
open Stripe (srcAt step_addr addr_zero)

variable {b H Z Y L p d w ss ds gP gD lP lD : ℕ} {s t : State b}

def beginStripe : List Op := [.mov 32 19,.mov 33 20,.mov 59 24]
def advanceStripe : List Op := [.alu .add 19 19 22,.alu .add 20 20 23,.alu .sub 21 21 62]
def command : Cmd := .loop 21
  (.seq (block beginStripe) (.seq Stripe.command (block advanceStripe)))

structure Args (s : State b) (p d w ss ds gP gD lP lD H Z Y : ℕ) : Prop where
  src : s.reg 19 = word b p
  dst : s.reg 20 = word b d
  outerCount : s.reg 21 = word b Z
  srcStep : s.reg 22 = word b gP
  dstStep : s.reg 23 = word b gD
  innerCount : s.reg 24 = word b Y
  work : s.reg 34 = word b w
  srcStride : s.reg 35 = word b ss
  dstStride : s.reg 36 = word b ds
  lanes : s.reg 37 = word b (2^H)
  depth : s.reg 38 = word b H
  innerSrcStep : s.reg 60 = word b lP
  innerDstStep : s.reg 61 = word b lD
  one : s.reg 62 = word b 1

def tileAddr (p g l i j : ℕ) := srcAt (srcAt p g i) l j

structure Room (b p d w ss ds gP gD lP lD L Z Y : ℕ) : Prop where
  count : Z < 2^b
  row : ∀ i<Z, Stripe.Room b (srcAt p gP i) (srcAt d gD i) w ss ds lP lD L Y
  srcDst : ∀ i<Z, ∀ i'<Z, ∀ j<Y, ∀ j'<Y, ∀ r<L, ∀ a<L,
    addr b (tileAddr p gP lP i j) ss r ≠ addr b (tileAddr d gD lD i' j') ds a
  distinct : ∀ i<Z, ∀ i'<Z, i≠i' → ∀ j<Y, ∀ j'<Y, ∀ r<L, ∀ a<L,
    addr b (tileAddr d gD lD i j) ds r ≠ addr b (tileAddr d gD lD i' j') ds a

def Frame (s t : State b) (d w ds gD lD L Z Y : ℕ) : Prop :=
  ∀ a : Word b, (∀ r<L,a≠addr b w 1 r) →
    (∀ i<Z,∀ j<Y,∀ r<L,a≠addr b (tileAddr d gD lD i j) ds r) → t.mem a=s.mem a

def View (s t : State b) (p d ss ds gP gD lP lD L Z Y : ℕ) : Prop :=
  ∀ i<Z, ∀ j<Y, ∀ r<L, ∀ c<L,
    read t (tileAddr d gD lD i j) ds r c = read s (tileAddr p gP lP i j) ss c r

theorem tileAddr_start : tileAddr p gP lP 0 j = srcAt p lP j := by simp [tileAddr,addr_zero]
theorem tileAddr_next : tileAddr (p+gP) gP lP i j = tileAddr p gP lP (i+1) j := by
  simp [tileAddr,step_addr]

theorem Room.next {Z : ℕ} (R : Room b p d w ss ds gP gD lP lD L (Z+1) Y) :
    Room b (p+gP) (d+gD) w ss ds gP gD lP lD L Z Y := by
  refine ⟨by have := R.count; omega,?_,?_,?_⟩
  · intro i hi; rw [step_addr,step_addr]; exact R.row (i+1) (by omega)
  · intro i hi a ha j hj c hc r hr t ht
    rw [tileAddr_next,tileAddr_next]
    exact R.srcDst (i+1) (by omega) (a+1) (by omega) j hj c hc r hr t ht
  · intro i hi a ha ne j hj c hc r hr t ht
    rw [tileAddr_next,tileAddr_next]
    exact R.distinct (i+1) (by omega) (a+1) (by omega) (by omega) j hj c hc r hr t ht

theorem begin_saves (z : Reg) (h : z≠32 ∧ z≠33 ∧ z≠59) :
    Rows.saves z (block beginStripe) = true := by
  simp [beginStripe,block,Rows.saves,Rows.silent,h.1,h.2.1,h.2.2]

def cost (L H Z Y : ℕ) := 1+(8+Stripe.cost L H Y)*Z

theorem exec (A : Args s p d w ss ds gP gD lP lD H Z Y)
    (R : Room b p d w ss ds gP gD lP lD (2^H) Z Y) :
    ∃ t n, Exec command s n t ∧ n≤cost (2^H) H Z Y ∧
      Frame s t d w ds gD lD (2^H) Z Y ∧ View s t p d ss ds gP gD lP lD (2^H) Z Y := by
  induction Z generalizing s p d with
  | zero => exact ⟨s,1,.stop A.outerCount,by simp [cost],fun _ _ _=>rfl,fun _ h=>False.elim (by omega)⟩
  | succ k ih =>
    let u := execute beginStripe s
    have B : Stripe.Args u p d w ss ds lP lD H Y :=
      ⟨⟨A.src,A.dst,A.work,A.srcStride,A.dstStride,A.lanes,A.depth⟩,
        A.innerSrcStep,A.innerDstStep,A.innerCount,A.one⟩
    have ht : Stripe.Room b p d w ss ds lP lD (2^H) Y := by
      simpa only [addr_zero] using R.row 0 (by omega)
    obtain ⟨v,n,ex,charge,fr,view⟩ := Stripe.exec B ht
    let a := execute advanceStripe v
    have keep (z : Reg) (h : (z.val < 32 ∨ (56<z.val ∧ z.val<180)) ∧ z ≠ 59) :
        v.reg z=s.reg z :=
      (Rows.saved ex z (Stripe.saves z h)).trans (Rows.saved (block_exec beginStripe s) z (begin_saves z
        ⟨fun ne => by rw [ne] at h; contradiction,fun ne => by rw [ne] at h; contradiction,h.2⟩))
    have mid (z : Reg) (h : (z.val<32 ∨ (56<z.val ∧ z.val<180)) ∧ z≠59 ∧ z≠19 ∧ z≠20 ∧ z≠21) :
        a.reg z=s.reg z := (Rows.saved (block_exec advanceStripe v) z
          (by simp [advanceStripe,block,Rows.saves,Rows.silent,h.2.2.1,h.2.2.2.1,h.2.2.2.2])).trans
          (keep z ⟨h.1,h.2.1⟩)
    have A' : Args a (p+gP) (d+gD) w ss ds gP gD lP lD H k Y := by
      refine ⟨?_,?_,?_,(mid 22 (by decide)).trans A.srcStep,(mid 23 (by decide)).trans A.dstStep,
        (mid 24 (by decide)).trans A.innerCount,?_,?_,?_,?_,?_,(mid 60 (by decide)).trans A.innerSrcStep,
        (mid 61 (by decide)).trans A.innerDstStep,(mid 62 (by decide)).trans A.one⟩
      · change Bin.eval .add (v.reg 19) (v.reg 22) = _
        rw [keep 19 (by decide),keep 22 (by decide),A.src,A.srcStep,wAdd]
      · change Bin.eval .add (v.reg 20) (v.reg 23) = _
        rw [keep 20 (by decide),keep 23 (by decide),A.dst,A.dstStep,wAdd]
      · change Bin.eval .sub (v.reg 21) (v.reg 62) = _
        rw [keep 21 (by decide),keep 62 (by decide),A.outerCount,A.one,wSub R.count (by omega)]
        rfl
      all_goals
        -- The stripe invokes the transfer, which preserves its permanent parameters.
        have keepArgs (z : Reg) (hz : 34 ≤ z.val ∧ z.val ≤ 38) : v.reg z = s.reg z := by
          have st : Rows.saves z Stripe.command = true := by
            have ne (r : Reg) (hr : r=32 ∨ r=33 ∨ r=59) : z≠r := by
              intro e; subst z
              rcases hr with e|e|e <;> subst r <;> omega
            simp [Stripe.command,Stripe.bump,Rows.saves,Rows.silent,block,Stripe.transfer_saves z (by omega),
              ne 32 (by decide),ne 33 (by decide),ne 59 (by decide)]
          exact (Rows.saved ex z st).trans (Rows.saved (block_exec beginStripe s) z
            (begin_saves z ⟨by intro e;subst z;omega,by intro e;subst z;omega,by intro e;subst z;omega⟩))
        first
        | exact (keepArgs 34 (by decide)).trans A.work
        | exact (keepArgs 35 (by decide)).trans A.srcStride
        | exact (keepArgs 36 (by decide)).trans A.dstStride
        | exact (keepArgs 37 (by decide)).trans A.lanes
        | exact (keepArgs 38 (by decide)).trans A.depth
    obtain ⟨t,k',run,hcost,partialFrame,future⟩ := ih A' R.next
    have F : Frame s t d w ds gD lD (2^H) (k+1) Y := by
      intro a hw hd
      have hd₀ : ∀ c<Y,∀ r<2^H,a≠addr b (srcAt d lD c) ds r := fun j hj r hr => by
        simpa only [tileAddr_start] using hd 0 (by omega) j hj r hr
      have hd₁ : ∀ i<k,∀ j<Y,∀ r<2^H,a≠addr b (tileAddr (d+gD) gD lD i j) ds r :=
        fun i hi j hj r hr => by rw [tileAddr_next]; exact hd (i+1) (by omega) j hj r hr
      exact (partialFrame a hw hd₁).trans (fr a hw hd₀)
    refine ⟨t,_,.more (A.outerCount ▸ wNonzero R.count (by omega))
      (.seq (block_exec _ _) (.seq ex (block_exec _ _))) run,?_,F,?_⟩
    · unfold cost at hcost ⊢
      rw [Nat.mul_succ]
      simp only [beginStripe,advanceStripe,List.length_cons,List.length_nil]
      omega
    · intro i hi j hj r hr c hc
      cases i with
      | zero =>
        simp only [tileAddr_start]
        have z := ht.sites j hj
        have keepWork : ∀ u<2^H,addr b (srcAt d lD j) ds r ≠ addr b w 1 u :=
          fun _ h => Stripe.apart_work z.dst z.work z.apartDst hr h
        have keepCopies : ∀ i<k,∀ j'<Y,∀ r'<2^H,
            addr b (srcAt d lD j) ds r ≠ addr b (tileAddr (d+gD) gD lD i j') ds r' := by
          intro i hi j' hj' r' hr'
          rw [tileAddr_next]
          simpa only [tileAddr_start] using R.distinct 0 (by omega) (i+1) (by omega) (by omega) j hj j' hj' r hr r' hr'
        unfold read
        rw [partialFrame _ keepWork keepCopies]
        exact view j hj r hr c hc
      | succ z =>
        have h := future z (by omega) j hj r hr c hc
        rw [tileAddr_next,tileAddr_next] at h
        change read t _ _ _ _ = read v _ _ _ _ at h
        rw [h]
        unfold read
        have Rz := (R.row (z+1) hi).sites j hj
        unfold tileAddr
        have F := fr (addr b (srcAt (srcAt p gP (z+1)) lP j) ss c)
          (fun a ha => Stripe.apart_work Rz.src Rz.work Rz.apartSrc hc ha)
          (fun a ha b hb => by
            simpa only [tileAddr_start,tileAddr,addr_zero] using R.srcDst (z+1) hi 0 (by omega) j hj a ha c hc b hb)
        rw [F]
        rfl

end WMI.StepTranspose.Grid
