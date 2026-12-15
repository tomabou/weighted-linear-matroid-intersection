import WMI.SearchTallCommand

/-!
# The operand and coefficient witnesses come from live resident banks

The Vᵀ image can be parked while trial headers and the selected-row tape
are overwritten. Reversing a search cut is not a full cache refresh.
-/
namespace WMI.Search.Gather.Tall
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.StepTranspose
variable {b q H k a x y src stride line table d tile buf p : ℕ} {s t u : State b}
variable {K : Type} {enc : K ≃ Fin q} {ids : ℕ → ℕ} {hb : 2^H≤b}
variable {X : Fin a → Fin k → K}
variable [Field K] {r n y₀ lease up bank steps : ℕ} {C : Cache K r n} {R : Fin a → Fin n}
variable {A : Matrix (Fin y) (Fin k) K} {Y : Matrix (Fin k) (Fin a) K}
variable {T : Config} {inner : Cmd} {α time : ℝ} {N space : ℕ}
variable {quota : ℝ}
open WMI.PivotCache.CrossBlock
variable {off before valid base upL raw vt h fee L : ℕ} {W : Numeric.Warp} {M : Meta}
variable {origin : State b}

variable {U : Numeric.Site}

def site (U : Numeric.Site) (raw base vt q r H before : ℕ) : Numeric.Warp :=
  ⟨U.off,U.lease,U.scratch,U.dst,U.up,
    Mirror.head raw r+(before*2^H+U.off)*Start.leftStride q r,Start.leftStride q r,
    vt,Rows.stride r q (2^H),base+before*q,U.table,U.out,ReverseV.stride r q H,H,U.radix⟩

structure Resident (enc : K ≃ Fin q) (C : Cache K r n) (s : State b)
    (H : ℕ) (hb : 2^H≤b) (raw base upL vt h : ℕ) : Prop where
  ready : Mirror.Ready enc C s (Nat.two_pow_pos H) hb raw
  u : ReverseU.Image enc C s upL (2^H) (Nat.two_pow_pos H) hb
  B : BaseTranspose enc C s base (2^H) (Nat.two_pow_pos H) hb
  v : ReverseV.Image enc C s vt H hb
  stop : Start.offset (Mirror.head raw r) q r n (2^H)≤h
  boundU : upL+C.history.length*Rows.stride r q (2^H)≤h
  boundB : base+n*Rows.stride r q (2^H)≤h
  boundV : vt+n*ReverseV.stride r q H≤h
  count : C.history.length≤r+1

theorem v_keep (I : ReverseV.Image enc C origin vt H hb)
    (bound : vt+n*ReverseV.stride r q H≤h)
    (count : C.history.length≤r+1) (fit : h<2^b)
    (fr : Numeric.Held h origin s) :
    ReverseV.Image enc C s vt H hb := by
  intro j i
  have pos : 0<q := (Nat.zero_le (enc 0).val).trans_lt (enc 0).isLt
  have col := Rows.bit_address (j.isLt.trans_le count) (Nat.sub_lt pos (by decide : 0<1))
    (Nat.two_pow_pos H)
  have row := Nat.mul_le_mul_right (ReverseV.stride r q H) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at row
  unfold ReverseV.stride at *
  exact PlaneTerm.enc_keep enc (by omega) (fun z _ _ => fr z (by omega)) (I j i)

structure Budget (inner : Cmd) (enc : K ≃ Fin q) (s : State b)
    (W : Numeric.Warp) (M : Meta) (h d fee a k w y H : ℕ) (ids : ℕ → ℕ) : Prop where
  table : IndexCopy.Index s W.table (max (max y k) (max a w)) id
  table_end : W.table+max (max y k) (max a w)≤h
  bottom : h≤M.spill
  call : 0<a → ∀ p, w=p+1 → ∃ (bank valid : ℕ) (quota : ℝ),
    Bounds b q H bank d a k y p valid M W ids ∧
    Recipe inner enc (lift W M q H) b bank a k y H quota ∧
    quota+(overhead q a k y H w:ℝ)+129 ≤ (fee:ℝ)

theorem Budget.move {w : ℕ}
    (B : Budget inner enc origin W M h d fee a k w y H ids)
    (mem : s.mem=origin.mem) : Budget inner enc s W M h d fee a k w y H ids :=
  ⟨fun i hi => (congrFun mem _).trans (B.table i hi),B.table_end,B.bottom,B.call⟩

theorem live_call {w : ℕ}
    (R : Fin a → Fin n) (map : ∀ i : Fin a, ids i.val=(R i).val)
    (I : Resident enc C origin H hb raw base upL vt h)
    (interval : before*2^H+U.off+y≤r)
    (shape : W=site U raw base vt q r H before)
    (B : Budget inner enc origin W M h d fee a C.history.length w y H ids)
    (ha : 0<a) (hw : 0<w) :
    Numeric.Core (command enc inner) origin M W h d y fee enc
      (Numeric.crop (transposed C) R before U.off (2^H) w y) ids := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  obtain ⟨bank,valid,quota,room,kernel,bill⟩ := B.call ha p rfl
  have e := room.len
  subst y
  have fit : h<2^b :=
    lt_of_le_of_lt B.bottom (by have := room.add.dst;have := room.base.bound;omega)
  intro s was args
  have len : (Numeric.crop (transposed C) R before U.off (2^H) (p+1)
    (p*2^H+valid)).history.length=C.history.length := (pull_length _ _).trans (transposed_length _)
  rw [len] at args
  have table := retained_index B.table B.table_end fit.le was
  have live := Numeric.live I.ready I.stop was
  have img := v_keep I.v I.boundV I.count fit was
  have up := ReverseMove.u_keep I.u (I.boundU.trans fit.le) (fun z _ hz => was z (hz.trans_le I.boundU))
  have baseT := I.B.keep (I.boundB.trans fit.le) (fun z _ hz => was z (hz.trans_le I.boundB))
  have values := suffix_of_reverse (p:=p) up baseT R ids map interval
  have cap := Rows.parts_le (n:=a) (Nat.two_pow_pos H)
  subst W
  have data := current_values (T:=lift (site U raw base vt q r H before) M q H) live img
    args.id map (identity_sub table (by omega)) interval rfl rfl rfl
  obtain ⟨t,j,run,price,out,same,held⟩ := command_run (D:=reverseD C R before U.off (2^H) p valid)
    args room data kernel (identity_sub table (by omega)) values.base (fun i j => by
      dsimp only [site]
      rw [values.baseIndex]
      exact exact_cell C R interval i j)
  exact ⟨t,j,run,Numeric.fee_of price bill,out,same,held⟩

end WMI.Search.Gather.Tall
