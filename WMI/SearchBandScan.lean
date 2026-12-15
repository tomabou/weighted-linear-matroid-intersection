import WMI.SearchBandSelect

/-!
# All Step permutation and mask reads needed in a trial

The immutable physical maps are inverted once. Pivot labels may differ
from those at Step entry, so both selector lookups are deliberately live.
-/
namespace WMI.Search.Build.Band.Machine
open WMI.RAM WMI.Packed WMI.Search.Nested WMI.Search.Nested.Dispatch WMI.PivotCache WMI.PivotCache.Seed
open WMI.Cost.WideOuter.Reduced
variable {b p q d h a k l n r g u v w i j : ℕ} {s t : State b}
variable {X : Fin n → Fin w} {Y : Fin n ≃ Fin n}
variable {r₀ r₁ r₂ r₃ : Reg}

def bank (d r n : ℕ) (i : ℕ) := d+i*cols r n
def endAt (d r n : ℕ) := bank d r n 4+r

structure Ports (s : State b) (d r n active mapL mapR basic fwd inv : ℕ) : Prop where
  rank : s.reg 211=word b r
  free : s.reg 212=word b (n+r)
  size : s.reg 213=word b (cols r n)
  mask : s.reg 214=word b active
  sel : s.reg 215=word b (bank d r n 1)
  bitbuf : s.reg 216=word b (bank d r n 2)
  ltags : s.reg 217=word b d
  rtags : s.reg 218=word b (bank d r n 3)
  rsources : s.reg 219=word b (bank d r n 3+r)
  column : s.reg 226=word b mapL
  basic : s.reg 227=word b basic
  perm : s.reg 228=word b fwd
  lhs : s.reg 229=word b inv
  rhs : s.reg 179=word b mapR

variable {maskBase mapL mapR basic fwd inv : ℕ}

theorem Ports.keep (arg : Ports s d r n maskBase mapL mapR basic fwd inv) (fr : Wrote a h s t) :
    Ports t d r n maskBase mapL mapR basic fwd inv := by
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₀,b₁,b₂,b₃,b₄⟩ := arg
  constructor <;> rw [fr.pins _ (by unfold Machine.keep;decide)] <;> assumption

def scan := Cmd.seq (invert 226 217 213)
  (.seq (pull 229 217 215 213)
   (.seq make_mask
    (.seq (pull 227 228 218 211) (invert 179 219 213))))

def ticks (r n : ℕ) :=
  6+8*cols r n+(8+18*cols r n+(10+5*r+7*(n+r)+(8+18*r+(6+8*cols r n))))

structure Raw (s t : State b) (d r n active basic inv : ℕ)
    (L R : Fin (cols r n) ≃ Fin (cols r n)) (ρ : Equiv.Perm (Fin r)) : Prop where
  tags : Position.Forward t d L
  src : Position.Forward t (bank d r n 3+r) R
  select : ∀ i : Fin (cols r n),
    t.mem (word b (bank d r n 1+i.val))=s.mem (word b (inv+(L i).val))
  right : ∀ i : Fin r,
    t.mem (word b (bank d r n 3+i.val))=s.mem (word b (basic+(ρ i).val))
  zeros : ∀ j<r, t.mem (word b (bank d r n 2+j))=word b 0
  active : ∀ j<n+r,
    t.mem (word b (bank d r n 2+r+j))=s.mem (word b (active+j))
  frame : Wrote d (endAt d r n) s t

structure Space (b d r n active mapL mapR basic fwd inv : ℕ) : Prop where
  mask : active+(n+r+r)≤d
  mapLeft : mapL+cols r n≤d
  mapRight : mapR+cols r n≤d
  labels : basic+r≤d
  basis : fwd+r≤d
  inverse : inv+cols r n≤d
  fit : endAt d r n<2^b
  big : 1<b

variable {L R : Fin (cols r n) ≃ Fin (cols r n)} {ρ : Equiv.Perm (Fin r)}

set_option maxHeartbeats 1200000 in
theorem scan_exec (pins : Ports s d r n maskBase mapL mapR basic fwd inv)
    (room : Space b d r n maskBase mapL mapR basic fwd inv)
    (left : Position.Image s mapL L) (right : Position.Image s mapR R)
    (perm : Position.Forward s fwd ρ) :
    ∃ t, Exec scan s (ticks r n) t ∧ Raw s t d r n maskBase basic inv L R ρ := by
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,fit,big⟩ := room
  unfold endAt bank at fit
  have cc : cols r n = r+(n+r) := rfl
  have e₁ : bank d r n 1=d+cols r n := by unfold bank;omega
  have e₂ : bank d r n 2=bank d r n 1+cols r n := by unfold bank;omega
  have e₃ : bank d r n 3=bank d r n 2+r+(n+r) := by unfold bank;omega
  have e₄ : endAt d r n=bank d r n 3+r+cols r n := by unfold endAt bank;omega
  obtain ⟨s₁,E₁,tape,F₁⟩ := inversion left a₂ (by omega) pins.column pins.ltags pins.size
    (by decide) (by decide)
  have p₁ := pins.keep F₁
  obtain ⟨s₂,E₂,sel,F₂⟩ := pull_data (X:=L) tape p₁.lhs p₁.ltags p₁.sel p₁.size
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) big
  have p₂ := p₁.keep F₂
  obtain ⟨s₃,E₃,zr,mask,F₃⟩ := masked p₂.mask p₂.bitbuf p₂.rank p₂.free (by omega) (by omega)
  have p₃ := p₂.keep F₃
  rw [←e₁] at F₁
  rw [←e₂] at F₂
  rw [←e₃] at F₃
  have F₁₂ := F₁.seq F₂ (by omega) (by omega)
  have F₁₃ := F₁₂.seq F₃ (by omega) (by omega)
  have rTag : Position.Forward s₃ fwd ρ :=
    fun i => (F₁₃.low (by omega) _ (by have := i.isLt;omega)).trans (perm i)
  obtain ⟨s₄,E₄,tag,F₄⟩ := pull_data (X:=ρ) rTag p₃.basic p₃.perm p₃.rtags p₃.rank
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) big
  have p₄ := p₃.keep F₄
  have F₁₄ := F₁₃.seq F₄ (by omega) (by omega)
  have im : Position.Image s₄ mapR R :=
    right.frame (fun _ _ hi => F₁₄.mem _ (.inl (by omega)))
  obtain ⟨t,E₅,src,F₅⟩ := inversion im (by omega) (by omega) p₄.rhs p₄.rsources p₄.size
    (by decide) (by decide)
  rw [←e₄] at F₅
  have F₄₅ := F₄.seq F₅ (by omega) (by omega)
  have F₃₅ := F₃.seq F₄₅ (by omega) (by omega)
  have F₂₅ := F₂.seq F₃₅ (by omega) (by omega)
  refine ⟨t,.seq E₁ (.seq E₂ (.seq E₃ (.seq E₄ E₅))),?_,src,?_,?_,?_,?_,
    F₁.seq F₂₅ (by omega) (by omega)⟩
  · intro i
    rw [F₂₅.low (by omega) _ (by have := i.isLt;omega),tape]
  · intro i
    rw [F₃₅.low (by omega) _ (by have := i.isLt;omega),sel,
      F₁.low (by omega) _ (by have := (L i).isLt;omega)]
  · intro i
    rw [F₅.low (by omega) _ (by have := i.isLt;omega),tag,
      F₁₃.low (by omega) _ (by have := (ρ i).isLt;omega)]
  · intro j hj
    rw [F₄₅.low (by omega) _ (by omega),zr _ hj]
  · intro j hj
    rw [F₄₅.low (by omega) _ (by omega),mask _ hj,F₁₂.low (by omega) _ (by omega)]

end WMI.Search.Build.Band.Machine
