import WMI.StepTransposeTransfer

/-! Process a physical stripe of tiles without preloaded addresses.
Each source and destination pointer advances by its own runtime step.
The proof is independent of the surrounding rectangle and applies to
any bank whose source words, output tiles, and work area are separated. -/
namespace WMI.StepTranspose.Stripe
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache

variable {b H p d w ss ds ps dt k : ℕ} {s t : State b}

private theorem gather_saves (z : Reg) (h : z.val<180) :
    Rows.saves z Gather.copy = true := by
  have ne (x : Reg) (a : 180≤x.val) : z ≠ x := by intro eq; subst x; omega
  simp [Gather.copy,Gather.row,Gather.seed,Gather.line,Gather.body,Gather.next,Rows.saves,Rows.silent,block,
    ne 180 (by decide),ne 181 (by decide),ne 184 (by decide),ne 187 (by decide),ne 188 (by decide),
    ne 189 (by decide),ne 190 (by decide)]

theorem transfer_saves (z : Reg) (h : z.val<40 ∨ 56<z.val∧z.val<180) :
    Rows.saves z Transfer.code = true := by
  have ne (x : Reg) (lo : 40≤x.val) (hi : x.val≤43) : z ≠ x := by intro eq; subst x; omega
  have na (x : Reg) (lo : 180≤x.val) : z ≠ x := by intro eq; subst x; omega
  simp [Transfer.code,Transfer.inArgs,Transfer.tileArgs,Transfer.outArgs,
    Rows.saves,Rows.silent,block,gather_saves z (by omega),tile_saves z (by omega),
    ne 40 (by decide) (by decide),ne 41 (by decide) (by decide),
    ne 42 (by decide) (by decide),ne 43 (by decide) (by decide),
    na 180 (by decide),na 181 (by decide),na 182 (by decide),na 183 (by decide),na 184 (by decide),
    na 185 (by decide),na 186 (by decide)]

def bump : List Op := [.alu .add 32 32 60,.alu .add 33 33 61,.alu .sub 59 59 62]
def command : Cmd := .loop 59 (.seq Transfer.code (block bump))

structure Args (s : State b) (p d w ss ds ps dt H k : ℕ) : Prop where
  tile : Transfer.Args s p d w ss ds H
  srcStep : s.reg 60 = word b ps
  dstStep : s.reg 61 = word b dt
  remaining : s.reg 59 = word b k
  one : s.reg 62 = word b 1

def srcAt (p step j : ℕ) := p+j*step

structure Room (b p d w ss ds ps dt L k : ℕ) : Prop where
  count : k < 2^b
  sites : ∀ i<k, Transfer.Room b (srcAt p ps i) (srcAt d dt i) w ss ds L
  disjOut : ∀ i<k, ∀ j<k, i≠j → ∀ r<L, ∀ a<L,
    addr b (srcAt d dt i) ds r ≠ addr b (srcAt d dt j) ds a
  disjIO : ∀ i<k, ∀ j<k, ∀ r<L, ∀ a<L,
    addr b (srcAt p ps i) ss r ≠ addr b (srcAt d dt j) ds a

def Frame (s t : State b) (d w ds dt L k : ℕ) : Prop :=
  ∀ a : Word b, (∀ r<L,a≠addr b w 1 r) →
    (∀ i<k,∀ r<L,a≠addr b (srcAt d dt i) ds r) → t.mem a=s.mem a

def View (s t : State b) (p d ss ds ps dt L k : ℕ) : Prop :=
  ∀ i<k, ∀ r<L, ∀ j<L,
    read t (srcAt d dt i) ds r j = read s (srcAt p ps i) ss j r

theorem step_addr (p step i : ℕ) : srcAt (p+step) step i = srcAt p step (i+1) := by
  unfold srcAt; rw [Nat.succ_mul]; omega

theorem addr_zero (p step : ℕ) : srcAt p step 0 = p := by simp [srcAt]

theorem apart_work {a c L step i j : ℕ}
    (P : TileRoom b a step L) (C : TileRoom b c 1 L)
    (sep : a+L*step≤c ∨ c+L≤a) (hi : i<L) (hj : j<L) :
    addr b a step i ≠ addr b c 1 j := by
  intro eq
  have h := congrArg Fin.val eq
  unfold addr at h
  rw [word_exact (P.valid hi),word_exact (C.valid hj),Nat.mul_one] at h
  have ha := Nat.mul_le_mul_right step (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at ha
  have hp := P.stridePos
  omega

private theorem Room.next {k L : ℕ} (R : Room b p d w ss ds ps dt L (k+1)) :
    Room b (p+ps) (d+dt) w ss ds ps dt L k := by
  refine ⟨by have := R.count; omega,?_,?_,?_⟩
  · intro j hj
    simpa only [step_addr] using R.sites (j+1) (by omega)
  · intro i hi j hj ne r hr a ha
    rw [step_addr,step_addr]
    exact R.disjOut (i+1) (by omega) (j+1) (by omega) (by omega) r hr a ha
  · intro i hi j hj r hr a ha
    rw [step_addr,step_addr]
    exact R.disjIO (i+1) (by omega) (j+1) (by omega) r hr a ha


theorem saves (z : Reg) (hz : (z.val<32 ∨ (56<z.val ∧ z.val<180)) ∧ z ≠ 59) :
    Rows.saves z command = true := by
  have n₀ : z ≠ 32 := fun e => by subst z; contradiction
  have n₁ : z ≠ 33 := fun e => by subst z; contradiction
  simp [command,bump,Rows.saves,Rows.silent,block,transfer_saves z (by have := hz.1; omega),
    n₀,n₁,hz.2]

def cost (L H k : ℕ) := 1+(Transfer.Bound L H+5)*k

theorem exec (A : Args s p d w ss ds ps dt H k)
    (R : Room b p d w ss ds ps dt (2^H) k) :
    ∃ t n, Exec command s n t ∧ n≤cost (2^H) H k ∧
      Frame s t d w ds dt (2^H) k ∧ View s t p d ss ds ps dt (2^H) k := by
  induction k generalizing s p d with
  | zero => exact ⟨s,1,.stop A.remaining,by simp [cost],fun _ _ _=>rfl,fun _ h=>False.elim (by omega)⟩
  | succ k ih =>
    have room : Transfer.Room b p d w ss ds (2^H) := by
      simpa only [addr_zero] using R.sites 0 (by omega)
    obtain ⟨u,n,ex,charge,view,fr⟩ := Transfer.exec A.tile room
    let v := execute bump u
    have keep (z : Reg) (h : z.val<40 ∨ 56<z.val∧z.val<180) :=
      Rows.saved ex z (transfer_saves z h)
    have B : Args v (p+ps) (d+dt) w ss ds ps dt H k := by
      refine ⟨⟨?_,?_,(keep 34 (by decide)).trans A.tile.work,
        (keep 35 (by decide)).trans A.tile.srcStride,(keep 36 (by decide)).trans A.tile.dstStride,
        (keep 37 (by decide)).trans A.tile.size,(keep 38 (by decide)).trans A.tile.depth⟩,
        (keep 60 (by decide)).trans A.srcStep,(keep 61 (by decide)).trans A.dstStep,?_,
        (keep 62 (by decide)).trans A.one⟩
      · change Bin.eval .add (u.reg 32) (u.reg 60) = _
        rw [keep 32 (by decide),keep 60 (by decide),A.tile.src,A.srcStep,wAdd]
      · change Bin.eval .add (u.reg 33) (u.reg 61) = _
        rw [keep 33 (by decide),keep 61 (by decide),A.tile.dst,A.dstStep,wAdd]
      · change Bin.eval .sub (u.reg 59) (u.reg 62) = _
        rw [keep 59 (by decide),keep 62 (by decide),A.remaining,A.one,wSub R.count (by omega)]
        rfl
    obtain ⟨t,k',run,hcost,rest,future⟩ := ih B R.next
    have F : Frame s t d w ds dt (2^H) (k+1) := by
      intro a hw ho
      have fr₀ : ∀ r<2^H,a≠addr b d ds r := by
        intro r hr
        simpa only [addr_zero] using ho 0 (by omega) r hr
      exact (rest a hw (fun i hi r hr => by rw [step_addr]; exact ho (i+1) (by omega) r hr)).trans
        (fr a hw fr₀)
    refine ⟨t,_,.more (A.remaining ▸ wNonzero R.count (by omega)) (.seq ex (block_exec _ _)) run,
      ?_,F,?_⟩
    · unfold cost at hcost ⊢
      rw [Nat.mul_succ]
      simp only [bump,List.length_cons,List.length_nil]
      omega
    · intro i hi r hr j hj
      cases i with
      | zero =>
        simp only [addr_zero]
        have hw : ∀ a<2^H, addr b d ds r ≠ addr b w 1 a := fun a ha => apart_work room.dst room.work room.apartDst hr ha
        have hf : ∀ z<k,∀ a<2^H,addr b d ds r ≠ addr b (srcAt (d+dt) dt z) ds a := by
          intro z hz a ha
          rw [step_addr]
          simpa only [addr_zero] using R.disjOut 0 (by omega) (z+1) (by omega) (by omega) r hr a ha
        unfold read
        rw [rest _ hw hf]
        exact view r hr j hj
      | succ z =>
        have h := future z (by omega) r hr j hj
        rw [step_addr,step_addr] at h
        change read t _ _ _ _ = read u _ _ _ _ at h
        rw [h]
        unfold read
        have Rz := R.sites (z+1) hi
        rw [fr _ (fun a ha => apart_work Rz.src Rz.work Rz.apartSrc hj ha)]
        intro a ha
        simpa only [addr_zero] using R.disjIO (z+1) hi 0 (by omega) j hj a ha

end WMI.StepTranspose.Stripe
