import WMI.SearchTallSuffix

/-! # Timed tall query from a physically basis-permuted baseline -/
namespace WMI.Search.Gather.Tall.Fixed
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

variable {D : Cache K a ((p+1)*2^H)} {f : Fin a → ℕ → K}


variable {U : Numeric.Site}

def site (U : Numeric.Site) (raw base vt q r H before : ℕ) : Numeric.Warp :=
  ⟨U.off,U.lease,U.scratch,U.dst,U.up,
    raw+(before*2^H+U.off)*Start.leftStride q r,Start.leftStride q r,
    vt,Rows.stride r q (2^H),base+before*q,U.table,U.out,ReverseV.stride r q H,H,U.radix⟩

structure Resident (enc : K ≃ Fin q) (C : Cache K r n) (s : State b)
    (H : ℕ) (hb : 2^H≤b) (raw base vt h : ℕ) : Prop where
  ready : Broadcast enc C s raw (2^H)
  B : BaseTranspose enc C s base (2^H) (Nat.two_pow_pos H) hb
  v : ReverseV.Image enc C s vt H hb
  stop : raw+r*Start.leftStride q r≤h

  boundB : base+n*Rows.stride r q (2^H)≤h
  boundV : vt+n*ReverseV.stride r q H≤h
  count : C.history.length≤r+1


omit [Field K] in
theorem operands (live : Broadcast enc C s raw (2^H))
    (cache : ReverseV.Image enc C s T.vt H hb)
    (chosen : IndexCopy.Index s T.line a ids) (map : ∀ i : Fin a, ids i.val=(R i).val)
    (uniform : IndexCopy.Index s T.table (max (max y C.history.length) (Rows.parts a (2^H))) id)
    (span : x+y≤r)
    (left : T.left=raw+x*Start.leftStride q r)
    (ls : T.ls=Start.leftStride q r) (vs : T.vs=ReverseV.stride r q H) :
    Values enc T s H ids (slabU C span) (slabV C R) hb := by
  refine ⟨chosen,uniform,?_,?_⟩
  · intro i j lane hl
    rw [left,ls,Nat.add_assoc raw,← Nat.add_mul]
    exact live ⟨x+i.val,by omega⟩ j lane hl
  · rw [vs]
    exact factor cache map

theorem live_call {w : ℕ}
    (R : Fin a → Fin n) (map : ∀ i : Fin a, ids i.val=(R i).val)
    (I : Resident enc C origin H hb raw base vt h)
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
  have live := move I.ready I.count I.stop fit was
  have img := v_keep I.v I.boundV I.count fit was
  have baseT := I.B.keep (I.boundB.trans fit.le) (fun z _ hz => was z (hz.trans_le I.boundB))
  have values := suffix (p:=p) baseT R ids map interval
  have cap := Rows.parts_le (n:=a) (Nat.two_pow_pos H)
  subst W
  have data := operands (T:=lift (site U raw base vt q r H before) M q H) live img
    args.id map (identity_sub table (by omega)) interval rfl rfl rfl
  obtain ⟨t,j,run,price,out,same,held⟩ := command_run (D:=reverseD C R before U.off (2^H) p valid)
    args room data kernel (identity_sub table (by omega)) values.1 (fun i j => by
      dsimp only [site]
      rw [values.2]
      exact exact_cell C R interval i j)
  exact ⟨t,j,run,Numeric.fee_of price bill,out,same,held⟩

end WMI.Search.Gather.Tall.Fixed
