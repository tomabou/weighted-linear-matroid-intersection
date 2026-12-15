import WMI.SearchClinicMeasure

/-! # Each emitted payload stays inside its assigned half; preservation at gaps -/
namespace WMI.Search.Build.Band.Clinic
open WMI.RAM WMI.Packed.Walk WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.PivotCache WMI.GX.Net.Lane
open WMI.Search.Gather
variable {b a p n l k q i j r d w g h o N H out start line target addr amount : ℕ}
variable {s t u v : State b} {side : Bool} {M : Meta} {B : Panel b}
variable {K : Type} [Field K] {enc : K ≃ Fin q} {C : Slots b} {T : Numeric.Warp}
variable {xs : ℕ → Stripe.Item} {charge : ℕ → ℕ → ℕ}

open WMI.PivotCache.Seed
variable {tags selectors prices active bankSrc width : ℕ}

variable {γ γ' io : ℕ} {η time : ℝ} {P : Twin.Engines enc η γ γ'}
variable {Bk : Twin.Book K r n} {perm : Bool → Equiv.Perm (Fin (cols r n))}
variable {hb : 2^H≤b}

open WMI.Search.Build.Rebase.DynamicLayout WMI.PivotCache.TwinDual
variable {E : Type} {D₀ D₁ : Matrix (Fin r) E K} {c : WMI.GX.Scale D₀ D₁}
variable {A : WMI.GX.Net.Priority.Stage c E E}
variable [DecidableEq E] [DecidableEq K]
variable {π : (E ⊕ Fin r) ≃ Fin (cols r n)} {σ : E ≃ Fin (n+r)}
variable {ρ : Equiv.Perm (Fin r)} {X : BandTwin.Shape A n}
variable {G : Grid b} {lo hi : ℕ} {δ : ℝ} {keys : ℕ → ℕ}
noncomputable section

variable {idx : ℕ}
open WMI.Search.Build.Band.Machine


def Coords (b r n addr : ℕ) : Prop :=
  planes r+1≤b ∧ 1<b ∧ addr+headerStride r (cols r n) b<2^b

theorem Coords.room (I : Coords b r n addr) :
    cols r n<2^b ∧ addr+105<2^b := by
  obtain ⟨_,_,le⟩ := I
  unfold headerStride at le
  omega

theorem Coords.panel (I : Coords b r n addr)
    (X : BandTwin.Shape A n) (side : Bool) (enc : K ≃ Fin q) (hb : 2^H≤b)
    (g a line lo hi k : ℕ) (time δ : ℝ) :
    let M := hmeta addr (cols r n) b r (cols r n+b) g line (srcBase a r n side) side
    let B := field enc X side hb g line addr lo hi k time δ
    let y := BandTwin.first X side lo-BandTwin.first X side hi
    Stripe.Geom M B side addr y ∧ addr+beginAt side+48≤B.table ∧
      tail M B≤B.table+half (cols r n) b r := by
  intro M B y
  have S := BandTwin.raw_slot_room (enc:=enc) (src:=srcBase a r n side)
    (line:=Suffix.pointer line (cols r n+b) g side) (N:=cols r n+b) (g:=g)
    (S:=B.slots) (loadCost:=B.loadCost) (y:=y) side rfl rfl
    ((Nat.sub_le _ _).trans (first_small X side lo)) I.1 hb I.2.1 I.2.2
  have low : addr+105≤B.table := S.2.2.1
  have pre : beginAt side≤57 := by cases side <;> decide
  exact ⟨S.1,by omega,S.2.2.2.1⟩

def within (addr r n b : ℕ) (side : Bool) (x : ℕ) :=
  addr+beginAt side≤x ∧ x<addr+beginAt side+48 ∨
    labels addr (cols r n) b r side≤x ∧ x<labels addr (cols r n) b r side+half (cols r n) b r

theorem Foot.preserve
    (F : Foot P Bk perm π ρ X hb g a line addr lo hi time δ side s)
    (I : Coords b r n addr)
    (fr : ∀ z : Word b, within addr r n b side z.val → t.mem z=s.mem z) :
    Foot P Bk perm π ρ X hb g a line addr lo hi time δ side t := by
  obtain ⟨geo,gap,top⟩ := I.panel X side enc hb g a line lo hi (Bk.cache side).history.length time δ
  apply Single.keep F geo.mid gap geo.top
  intro z hz
  apply fr
  rcases hz with h|⟨l,h⟩
  · exact .inl h
  · exact .inr ⟨l,h.trans_le top⟩

theorem within_span {x : ℕ} (W : within addr r n b side x) :
    addr+9≤x ∧ x<addr+headerStride r (cols r n) b := by
  change _ ∧ x<addr+(105+2*half (cols r n) b r)
  cases side <;> simp only [within,beginAt,labels,Bool.toNat_true,Bool.toNat_false,zero_mul,
    one_mul,Nat.add_zero] at W <;> omega

theorem opposite {x : ℕ} (W : within addr r n b false x) :
    ¬within addr r n b true x := by
  intro h
  simp only [within,beginAt,labels,Bool.toNat_true,Bool.toNat_false,zero_mul,
    one_mul,Nat.add_zero] at W h
  omega

def Charge (r H y : ℕ) := Stripe.cost (planes r) y (WMI.Packed.Rows.parts y (2^H))

end
end WMI.Search.Build.Band.Clinic
