import WMI.PivotReverseMirrorAppend
import WMI.PivotContext

/-! Obtain the mirrored U term from the actual newly appended resident
primal bank, and keep its suspended image untouched. -/
namespace WMI.PivotCache.ReverseMirror
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] {b q r n H dst rp baseB g N : ℕ}
  {e : F ≃ Fin q} {C : Cache F r n} {o : Outer F r n} {s t : State b}
  {hb : 2^H≤b} {ρ : Equiv.Perm (Fin r)}

structure ResidentPorts (s : State b) (dst rp : ℕ) : Prop where
  dest : s.reg 238=word b dst
  rows : s.reg 239=word b rp

def setNative : List Op :=
  [.mov 237 216,.mov 240 213,.lit 245 1,.alu .sub 245 85 245]
def nativeAppend (q : ℕ) := Cmd.seq (block setNative) (appendCode q)
def suspendedAppend (q g : ℕ) := Cmd.seq (block (Bank.restore g)) (nativeAppend q)

private theorem set_native (M : Bank.Live e (C.push o) s (Nat.two_pow_pos H) hb u)
    (P : ResidentPorts s dst rp) (hc : C.history.length+1<2^b) :
    UpdatePorts (execute setNative s) (Mirror.layout b u q r n (2^H)).pL dst rp r C.history.length := by
  let v := execute setNative s
  have H := M.ready.packed.active
  have z : (C.push o).history.length=C.history.length+1 := by simp [Cache.push]
  rw [z] at H
  refine ⟨M.ready.packed.anchors.left,P.dest,P.rows,M.ready.packed.anchors.rows,?_⟩
  change Bin.eval .sub (s.reg 85) (word b 1)=_
  rw [H,wSub hc (by omega)]
  rfl

private theorem actual_u (M : Bank.Live e (C.push o) s (Nat.two_pow_pos H) hb u) :
    NativeTerm e s (Mirror.layout b u q r n (2^H)).pL H C.history.length o.u := by
  intro i l hl
  have kk : C.history.length<(C.push o).history.length := by simp [Cache.push]
  have act := M.ready.packed.factors.left i ⟨C.history.length,kk⟩ l hl
  have old : (C.push o).left i ⟨C.history.length,kk⟩=o.u i := by
    change ((C.history++[o])[C.history.length]'(by simp)).u i=o.u i
    simp only [List.getElem_append_right (Nat.le_refl _),Nat.sub_self,List.getElem_singleton]
  rw [old] at act
  exact act

theorem live_append (M : Bank.Live e (C.push o) s (Nat.two_pow_pos H) hb u)
    (P : ResidentPorts s dst rp) (hc : C.history.length+1<2^b) (cap : C.history.length≤r)
    (R : Pitched.Room b q ((Mirror.layout b u q r n (2^H)).pL+C.history.length*q)
      (dst+C.history.length*q) (Start.leftStride q r) (Start.leftStride q r) rp r (PriorityRows.ids ρ))
    (I : Position.Forward s rp ρ) (old : Image e ρ C s dst baseB H hb)
    (F : baseB+n*Rows.stride r q (2^H)≤2^b)
    (sep : baseB+n*Rows.stride r q (2^H)≤dst ∨
      dst+C.history.length*q+r*Start.leftStride q r≤baseB) :
    ∃ t, Exec (nativeAppend q) s (4+appendTicks q r) t ∧ Image e ρ (C.push o) t dst baseB H hb ∧
      Gather.RectFrame s t (dst+C.history.length*q) (Start.leftStride q r) r q := by
  let v := execute setNative s
  have m : v.mem=s.mem := rfl
  have old' : Image e ρ C v dst baseB H hb := by
    refine ⟨?_,?_⟩
    · intro i j l hl a;rw [hit,m];exact old.u i j l hl a
    · intro i j a;rw [hit,m];exact old.base i j a
  have fresh : NativeTerm e v (Mirror.layout b u q r n (2^H)).pL H C.history.length o.u := by
    intro i l hl a;rw [hit,m];exact actual_u M i l hl a
  have ids : Position.Forward v rp ρ := by
    intro i;rw [m];exact I i
  obtain ⟨t,E,A,fr⟩ := image_append (set_native M P hc) o cap R ids old' fresh F sep
  exact ⟨t,.seq (block_exec _ _) E,A,fr⟩

theorem native_room (M : Bank.Live e (C.push o) s (Nat.two_pow_pos H) hb (Bank.raw g N))
    (cap : C.history.length≤r) (qFit : q<2^b) (rk : r<2^b)
    (hi : Bank.top (Bank.raw g N) q r n (2^H)≤dst) (ids : rp+r≤dst)
    (dfit : dst+C.history.length*q+r*Start.leftStride q r≤2^b) :
    Pitched.Room b q ((Mirror.layout b (Bank.raw g N) q r n (2^H)).pL+C.history.length*q)
      (dst+C.history.length*q) (Start.leftStride q r) (Start.leftStride q r) rp r (PriorityRows.ids ρ) := by
  let G := Mirror.layout b (Bank.raw g N) q r n (2^H)
  let ds := Start.leftStride q r
  have qd : q≤ds := by
    unfold ds Start.leftStride
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  refine ⟨qFit,rk,dfit,qd,ids.trans (Nat.le_add_right _ _),?_⟩
  intro i il
  let a : Fin r := ⟨i,il⟩
  have ix : PriorityRows.ids ρ i=(ρ a).val := by simp [PriorityRows.ids,il,a]
  have nw := Nat.mul_le_mul_right ds (Nat.succ_le_of_lt (ρ a).isLt)
  rw [Nat.succ_mul] at nw
  have hc := Nat.mul_le_mul_right q (Nat.succ_le_succ cap)
  rw [Nat.succ_mul] at hc
  change C.history.length*q+q≤ds at hc
  have A := M.ready.packed.room.leftFit
  change G.pL+r*ds≤G.addr at A
  have bound : G.addr≤dst := by
    unfold Bank.top Start.offset Start.scratch at hi
    change Start.address (Mirror.head (Bank.raw g N) r) q r n≤dst
    omega
  change G.pL+C.history.length*q+PriorityRows.ids ρ i*ds+q≤dst+C.history.length*q
  rw [ix]
  omega

theorem suspended_append (M : Bank.Suspended e (C.push o) s (Nat.two_pow_pos H) hb g N)
    (head : Bank.Header s N) (P : ResidentPorts s dst rp) (hc : C.history.length+1<2^b)
    (cap : C.history.length≤r) (qFit : q<2^b) (rk : r<2^b)
    (hi : Bank.top (Bank.raw g N) q r n (2^H)≤dst) (ids : rp+r≤dst)
    (dfit : dst+C.history.length*q+r*Start.leftStride q r≤2^b)
    (I : Position.Forward s rp ρ) (old : Image e ρ C s dst baseB H hb)
    (F : baseB+n*Rows.stride r q (2^H)≤2^b)
    (sep : baseB+n*Rows.stride r q (2^H)≤dst ∨
      dst+C.history.length*q+r*Start.leftStride q r≤baseB)
    (text : (suspendedAppend q g).span<2^b) :
    ∃ t, Exec (suspendedAppend q g) s (g+36+appendTicks q r) t ∧
      RAM.run (compile (suspendedAppend q g)) (g+37+appendTicks q r) (word b 0) s=some t ∧
      Bank.Suspended e (C.push o) t (Nat.two_pow_pos H) hb g N ∧
      Image e ρ (C.push o) t dst baseB H hb ∧
      Gather.RectFrame s t (dst+C.history.length*q) (Start.leftStride q r) r q := by
  obtain ⟨v,Mach,mem,M',reg⟩ := Bank.resume M head
  have V : ResidentPorts v dst rp := ⟨(reg 238 (by decide) (by decide) (by decide) (by decide) (by decide)).trans P.dest,
    (reg 239 (by decide) (by decide) (by decide) (by decide) (by decide)).trans P.rows⟩
  have J : Position.Forward v rp ρ := by
    intro i
    rw [mem]
    exact I i
  have O : Image e ρ C v dst baseB H hb := by
    refine ⟨?_,?_⟩
    · intro i j l h a;rw [hit,mem];exact old.u i j l h a
    · intro i j a;rw [hit,mem];exact old.base i j a
  have rr := native_room (ρ:=ρ) M' cap qFit rk hi ids dfit
  obtain ⟨t,E,A,W⟩ := live_append M' V hc cap rr J O F sep
  have go : Exec (suspendedAppend q g) s (g+36+appendTicks q r) t := by
    rw [show g+36+appendTicks q r=(g+32)+(4+appendTicks q r) by omega]
    exact .seq Mach E
  have frame : Gather.RectFrame s t (dst+C.history.length*q) (Start.leftStride q r) r q :=
    fun a ha => (W a ha).trans (congrFun mem a)
  refine ⟨t,go,?_,M.frame (fun a _ h => frame a (fun i _ => Or.inl (by omega))), A,frame⟩
  rw [show g+37+appendTicks q r=g+36+appendTicks q r+1 by omega]
  exact go.run_compile text

end WMI.PivotCache.ReverseMirror
