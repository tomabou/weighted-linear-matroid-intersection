import WMI.PivotReverseMirrorResident
import WMI.PivotReverseMirrorRefresh
import WMI.PivotReverseVGuard
import WMI.PivotCapacityCounter

/-! A mirror update is driven by the saved count after the real eager
pivot. A nonzero count implies one new U slot, while zero implies a
completed native flush and a rebuilt priority baseline. Only one
branch executes and the proof charges only that branch. -/
namespace WMI.PivotCache.ReverseMirror
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose WMI.Cost
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
variable {F : Type} [Field F] {b q r n H g N dst baseB stage tile rp cp : ℕ}
  {e : F ≃ Fin q} {C : Cache F r n} {o : Outer F r n} {s t : State b}
  {hb : 2^H≤b} {ρ : Equiv.Perm (Fin r)}

private theorem transpose_saves (q : ℕ) (z : Reg) (h : 62<z.val ∧ z.val<180) :
    Rows.saves z (Planes.code q)=true := by
  have nons (i : Reg) (lo : i.val≤62) : z≠i := by intro eq;subst i;omega
  have str := Stripe.saves z ⟨Or.inr ⟨by omega,h.2⟩,nons 59 (by decide)⟩
  have each (l : List (Fin q)) : Rows.saves z (Planes.each l)=true := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp [Planes.each,Planes.plane,Planes.before,Rect.cold,Rect.ceilSetup,Rect.code,
        Rect.setup,Grid.command,Grid.beginStripe,Grid.advanceStripe,Rows.saves,Rows.silent,
        block,str,ih,nons 10 (by decide),nons 11 (by decide),nons 14 (by decide),
        nons 15 (by decide),nons 18 (by decide),nons 19 (by decide),nons 20 (by decide),
        nons 21 (by decide),nons 22 (by decide),nons 23 (by decide),nons 24 (by decide),
        nons 32 (by decide),nons 33 (by decide),nons 34 (by decide),nons 35 (by decide),
        nons 36 (by decide),nons 37 (by decide),nons 38 (by decide),nons 59 (by decide),
        nons 60 (by decide),nons 61 (by decide),nons 62 (by decide)]
  exact each _

private theorem control_range (z : Reg) (hz : Bank.Control z) :
    62<z.val ∧ z.val<180 := by
  simp only [Bank.Control,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with h|h|h|h|h|h|h|h|h|h|h <;> subst z <;> decide

private theorem saved_refresh (q : ℕ) (z : Reg) (hz : Bank.Control z) :
    Rows.saves z (.seq (block (setRebase q)) (rebuild q))=true := by
  have h := control_range z hz
  have ns (i : Reg) (hi : i.val ≤ 17 ∨ 180≤ i.val) : z≠i := by intro eq;subst i;omega
  have X : Rows.saves z PriorityRows.command=true := IndexCopy.rect_saves z (Or.inl (by omega))
  simp [setRebase,rebuild,prepare,Rows.saves,Rows.silent,block,X,transpose_saves q z h,
    ns 6 (by decide),ns 7 (by decide),ns 8 (by decide),ns 9 (by decide),ns 12 (by decide),
    ns 13 (by decide),ns 16 (by decide),ns 17 (by decide),ns 185 (by decide),ns 186 (by decide),
    ns 199 (by decide),ns 200 (by decide),ns 201 (by decide),ns 202 (by decide),ns 203 (by decide),
    ns 204 (by decide),ns 205 (by decide),ns 206 (by decide),ns 240 (by decide),ns 241 (by decide),
    ns 243 (by decide)]

private theorem saved_append (q : ℕ) (z : Reg) (hz : Bank.Control z) :
    Rows.saves z (nativeAppend q)=true := by
  have h := control_range z hz
  have ns (i : Reg) (hi : 180≤ i.val ∨ i=85) : z≠i := by
    intro eq;subst i
    rcases hi with a|a
    · omega
    · subst z;simp [Bank.Control] at hz
  have X : Rows.saves z (Pitched.code q)=true := Pitched.saves q z (Or.inl (by omega))
    ⟨ns 229 (by decide),ns 231 (by decide),ns 232 (by decide),ns 234 (by decide)⟩
  simp [nativeAppend,setNative,appendCode,setUpdate,Rows.saves,Rows.silent,block,X,ns 229 (by decide),
    ns 231 (by decide),ns 232 (by decide),ns 233 (by decide),ns 234 (by decide),ns 235 (by decide),
    ns 236 (by decide),ns 237 (by decide),ns 240 (by decide),ns 245 (by decide)]

private theorem block_end (xs : List Op) {w v : State b} {clock : ℕ}
    (E : Exec (block xs) w clock v) : v=execute xs w := by
  induction xs generalizing w v clock with
  | nil => cases E;rfl
  | cons o os ih =>
    cases E with
    | seq A B => cases A;exact ih B

private theorem restore_controls {w v : State b} {clock : ℕ} {D : Cache F r n}
    (S : Bank.Suspended e D w (Nat.two_pow_pos H) hb g N) (h : Bank.Header w N)
    (E : Exec (block (Bank.restore g)) w clock v) : Bank.Controls w v := by
  obtain ⟨a,_,archive,_⟩ := S
  rw [block_end _ E]
  exact Bank.controls_resume (Bank.restore_exec h archive).2.2

private theorem command_controls {v t : State b} {clock : ℕ} {cmd : Cmd} {D : Cache F r n}
    (S : Bank.Suspended e D v (Nat.two_pow_pos H) hb g N) (head : Bank.Header v N)
    (saved : ∀ z, Bank.Control z → Rows.saves z cmd=true)
    (E : Exec (Cmd.seq (block (Bank.restore g)) cmd) v clock t) : Bank.Controls v t := by
  cases E with
  | seq pre body =>
    have G := restore_controls S head pre
    intro z h
    exact (Rows.saved body z (saved z h)).trans (G z h)

theorem refresh_controls {clock : ℕ}
    (S : Bank.Suspended e C s (Nat.two_pow_pos H) hb g N) (head : Bank.Header s N)
    (E : Exec (refresh q g) s clock t) : Bank.Controls s t :=
  command_controls S head (saved_refresh q) E

structure GuardPorts (s : State b) (stage dst tile H rp cp : ℕ) : Prop where
  temp : s.reg 237=word b stage
  target : s.reg 238=word b dst
  scratch : s.reg 239=word b tile
  depth : s.reg 242=word b H
  map : s.reg 244=word b rp
  packets : s.reg 245=word b cp

-- Both physical mirror banks come from the same persistent geometry.
-- The destination register for append is shifted from baseline to U.
def useU : List Op := [.mov 238 246,.mov 239 244]

def guarded (q g : ℕ) :=
  Cmd.seq (block (Bank.restore g))
    (.branch 85 (.seq (block useU) (suspendedAppend q g)) (refresh q g))

def regular (q g r : ℕ) := 2*g+72+appendTicks q r
def rebuildFee (q g r n H : ℕ) := 2*g+88+PriorityRows.ticks q H r n+CrossBlock.refreshCharge q r n H

def GuardFrame (s t : State b) (q r n H baseU baseB stage tile : ℕ) : Prop :=
  ∀ a : Word b,
    (a.val<baseU ∨ baseU+(r+1)*Start.leftStride q r≤a.val) →
    (a.val<stage ∨ stage+r*Rows.stride n q (2^H)≤a.val) →
    (a.val<baseB ∨ Planes.endDst baseB q H r n≤a.val) →
    (a.val<tile ∨ tile+2^H≤a.val) → t.mem a=s.mem a

theorem guarded_exec (U : Bank.Suspended e (Bank.afterLimit (C.push o)) s (Nat.two_pow_pos H) hb g N)
    (head : Bank.Header s N) (P : GuardPorts s stage baseB tile H rp cp) (PU : s.reg 246=word b baseU)
    (F : Position.Forward s rp ρ) (I : IndexCopy.Index s cp (Rows.parts n (2^H)) id)
    (old : Image e ρ C s baseU baseB H hb)
    (count : C.history.length+1<2^b) (cap : C.history.length≤r) (qFit : q<2^b) (rk : r<2^b)
    (J : IndexCopy.RectRoom b q (ReverseRefresh.src g N q r n) rp cp (Rows.stride n q (2^H)) q stage r
      (Rows.parts n (2^H)) (PriorityRows.ids ρ) id)
    (R : Planes.Room b q stage baseB tile H r n)
    (Slo : Bank.top (Bank.raw g N) q r n (2^H)≤stage)
    (Dlo : Bank.top (Bank.raw g N) q r n (2^H)≤baseB)
    (Tlo : Bank.top (Bank.raw g N) q r n (2^H)≤tile)
    (Ulo : Bank.top (Bank.raw g N) q r n (2^H)≤baseU)
    (ID : rp+r≤baseU) (UD : baseU+(r+1)*Start.leftStride q r≤baseB)
    (Bfit : baseB+n*Rows.stride r q (2^H)≤2^b)
    (text : (guarded q g).span<2^b) :
    ∃ t w, Exec (guarded q g) s w t ∧
      RAM.run (compile (guarded q g)) (w+1) (word b 0) s=some t ∧
      w≤regular q g r+(Bank.fires (blockSize r) C.history.length)*rebuildFee q g r n H ∧
      Bank.Suspended e (Bank.afterLimit (C.push o)) t (Nat.two_pow_pos H) hb g N ∧
      Image e ρ (Bank.afterLimit (C.push o)) t baseU baseB H hb ∧
      Bank.Controls s t ∧ GuardFrame s t q r n H baseU baseB stage tile := by
  have text' := text
  simp only [guarded,Cmd.span] at text'
  obtain ⟨v,E,mem,L,regs⟩ := Bank.resume U head
  have head' : Bank.Header v N := (congrFun mem _).trans head
  have J₁ : Position.Forward v rp ρ := by intro i;rw [mem];exact F i
  have J₂ : IndexCopy.Index v cp (Rows.parts n (2^H)) id := by intro i h;rw [mem];exact I i h
  have z₀ : Bank.Controls s v := Bank.controls_resume regs
  have saved (z : Reg) (a : z∉Bank.regs) (b : z≠89) (c : z≠90) (d : z≠185) (f : z≠203) :=
    regs z a b c d f
  have P' : RebasePorts v stage baseB tile H rp cp :=
    ⟨(saved 237 (by decide) (by decide) (by decide) (by decide) (by decide)).trans P.temp,
      (saved 238 (by decide) (by decide) (by decide) (by decide) (by decide)).trans P.target,
      (saved 239 (by decide) (by decide) (by decide) (by decide) (by decide)).trans P.scratch,
      (saved 242 (by decide) (by decide) (by decide) (by decide) (by decide)).trans P.depth,
      (saved 244 (by decide) (by decide) (by decide) (by decide) (by decide)).trans P.map,
      (saved 245 (by decide) (by decide) (by decide) (by decide) (by decide)).trans P.packets⟩
  have S := U.frame (fun a _ _ => congrFun mem a)
  have ds : C.history.length*q≤Start.leftStride q r := by
    unfold Start.leftStride
    exact Nat.mul_le_mul_right q (cap.trans (Nat.le_succ _))
  have ub : baseU+C.history.length*q+r*Start.leftStride q r≤baseU+(r+1)*Start.leftStride q r := by
    rw [Nat.succ_mul];omega
  by_cases full : (C.push o).history.length=blockSize r
  · have zero : (Bank.afterLimit (C.push o)).history.length=0 := by simp [Bank.afterLimit,full]
    have vz : v.reg 85=word b 0 := by simpa only [zero] using L.ready.packed.active
    obtain ⟨t,k,G,_,fee,W,Q,A⟩ := refresh_exec (baseU:=baseU) P' J R S head' J₁ J₂ Slo Dlo Tlo zero (by omega)
    have ex : Exec (guarded q g) s
        ((g+32)+(1+(g+53+PriorityRows.ticks q H r n+k))) t := .seq E (.no vz G)
    refine ⟨t,_,ex,ex.run_compile text,?_,Q,A,?_,?_⟩
    · have hl : C.history.length+1=blockSize r := by simpa [Cache.push] using full
      simp [Bank.fires,hl,regular,rebuildFee]
      omega
    · intro z h
      exact (command_controls S head' (saved_refresh q) G z h).trans (z₀ z h)
    · intro a _ s₁ xB xt
      exact (W a s₁ xB xt).trans (congrFun mem a)
  · have C' : Bank.afterLimit (C.push o)=C.push o := by simp [Bank.afterLimit,full]
    have S' : Bank.Suspended e (C.push o) v (Nat.two_pow_pos H) hb g N := C' ▸ S
    have vz : v.reg 85≠word b 0 := by
      have E := L.ready.packed.active
      rw [C',show (C.push o).history.length=C.history.length+1 by simp [Cache.push]] at E
      rw [E]
      exact wNonzero count (by omega)
    let w := execute useU v
    have wm : w.mem=s.mem := mem
    have P'' : ResidentPorts w baseU rp :=
      ⟨(saved 246 (by decide) (by decide) (by decide) (by decide) (by decide)).trans PU,P'.map⟩
    have O : Image e ρ C w baseU baseB H hb := by
      refine ⟨?_,?_⟩
      · intro i j l hl a;rw [hit,wm];exact old.u i j l hl a
      · intro i j a;rw [hit,wm];exact old.base i j a
    have M : Bank.Suspended e (C.push o) w (Nat.two_pow_pos H) hb g N :=
      S'.frame (fun _ _ _ => rfl)
    have fw : Position.Forward w rp ρ := by intro i;rw [wm];exact F i
    obtain ⟨t,G,_,Q,A,fr⟩ := suspended_append M ((congrFun wm _).trans head) P'' count cap qFit rk Ulo ID
      (ub.trans (UD.trans (Nat.le_add_right _ _ |>.trans Bfit))) fw O Bfit (Or.inr (ub.trans UD)) (by omega)
    have ex : Exec (guarded q g) s ((g+32)+(1+(2+(g+36+appendTicks q r))+1)) t :=
      .seq E (.yes vz (.seq (block_exec _ _) G))
    refine ⟨t,_,ex,ex.run_compile text,by unfold regular;omega,C'.symm ▸ Q,C'.symm ▸ A,?_,?_⟩
    · intro z h
      have h' := control_range z h
      have last : w.reg z=v.reg z := by
        exact (State.put_ne _ _ (by intro eq;subst z;omega)).trans (State.put_ne _ _ (by intro eq;subst z;omega))
      exact (command_controls M ((congrFun wm _).trans head) (saved_append q) G z h).trans (last.trans (z₀ z h))
    · intro a xU _ _ _
      apply Eq.trans (fr a ?_) (congrFun wm a)
      intro i hi
      rcases xU with h|h
      · exact Or.inl (by omega)
      · apply Or.inr
        have s := Nat.mul_le_mul_right (Start.leftStride q r) (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at s
        have d : C.history.length*q+q≤Start.leftStride q r := by
          unfold Start.leftStride
          rw [←Nat.succ_mul]
          exact Nat.mul_le_mul_right q (Nat.succ_le_succ cap)
        rw [Nat.succ_mul] at h
        omega

end WMI.PivotCache.ReverseMirror
