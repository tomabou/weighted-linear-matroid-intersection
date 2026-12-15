import WMI.SearchSeekLaunch

/-! # Native simultaneous endpoint tapes, including repeated and empty intervals -/
namespace WMI.Search.Build.Band.Seek
open WMI.RAM WMI.Search.Cut WMI.GX WMI.GX.Net
variable {E K F₀ F₁ : Type} [Field K] {b r n H k l x j : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
variable [DecidableEq E] [DecidableEq K] {lo : ℕ}
open WMI.Search.Splice WMI.GX.Net.Lane WMI.PivotCache WMI.PivotCache.Seed
variable {side : Bool} {C : Slots b} {π : (E ⊕ Fin r) ≃ Fin (cols r n)}
variable {Z : TwinDual.Layout r n} {ρ : Equiv.Perm (Fin r)}
open WMI.GX.Net.Priority.Stage
variable {w : ℕ} {v₀ v₁ : Node}
variable {a p q h d e u g m cut best here old upper : ℕ} {s t : State b} {X : Axis A side w}
variable {σ : F₀ ≃ Fin (n+r)} {τ : F₁ ≃ Fin (n+r)} {Bk : Twin.Book K r n}
variable {hb : 2^H≤b}
open WMI.Search.Gather

open Machine
variable {count : ℕ} {keys : ℕ → ℕ}
variable {maskBase mapL mapR basic fwd inv dstL dstR : ℕ}

def Endpoints (X : Axis A side w) (s : State b) (dest count : ℕ) (keys : ℕ → ℕ) :=
  ∀ i<count, s.mem (word b (dest+i))=word b (first A side w X.pos (keys i))

theorem Endpoints.keep (data : Endpoints X s g count keys) (fit : e≤2^b)
    (bound : g+count≤e) (fr : ∀ z : Word b, z.val<e → t.mem z=s.mem z) :
    Endpoints X t g count keys := by
  intro i hi
  exact (fr _ (by rw [word_exact (by omega)];omega)).trans (data _ hi)

def pair := Cmd.seq (program false) (program true)

variable {Y : Axis A false (cols r n)} {W : Axis A true r}

theorem both
    (arg : Ports s d r n maskBase mapL mapR basic fwd inv)
    (info : Params s a count u dstL dstR)
    (srcL : Tape Y s d (bank d r n 1) (bank d r n 2) (u+17+false.toNat) e)
    (srcR : Tape W s (bank d r n 3) fwd (maskBase+(n+r)) (u+17+true.toNat) e)
    (left : Ascending A false (cols r n) Y.pos) (right : Ascending A true r W.pos)
    (data : Input s a count keys)
    (early : a+2*count≤e) (low : e≤dstL) (mid : dstL+count≤dstR)
    (fit : dstR+count<2^b) (wide : 1<2^b) :
    ∃ t k, Exec pair s k t ∧ k≤30+52*count+20*(cols r n+r) ∧
      Parser.Frame s t dstL (dstR+count-dstL) ∧ (∀ i : Reg, 33 < i.val → t.reg i=s.reg i) ∧
      Endpoints Y t dstL count keys ∧ Endpoints W t dstR count keys := by
  obtain ⟨v,j,run₁,c₁,fr₁,reg₁,d₁⟩ := call (X:=Y) (dest:=dstL) (armed (side:=false) arg info) srcL left data
    low early (by omega) wide
  have pin : Ports v d r n maskBase mapL mapR basic fwd inv := by
    obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₀,b₁,b₂,b₃,b₄⟩ := arg
    constructor <;> rw [reg₁ _ (by decide)] <;> assumption
  have rhs : Params v a count u dstL dstR := by
    obtain ⟨a₁,a₂,a₃,a₄,a₅⟩ := info
    constructor <;> rw [reg₁ _ (by decide)] <;> assumption
  have pass (z : Word b) (hz : z.val<e) := fr₁ z (.inl (by omega))
  obtain ⟨t,k,run₂,c₂,fr₂,reg₂,d₂⟩ := call (X:=W) (dest:=dstR) (armed (side:=true) pin rhs)
    (srcR.keep (by omega) pass) right (data.keep (by omega) early pass)
    (by omega) early fit wide
  refine ⟨_,_,.seq run₁ run₂,by omega,?_,
    fun i hi => (reg₂ _ hi).trans (reg₁ _ hi),?_,d₂⟩
  · intro z hz
    rw [fr₂ z (by omega),fr₁ z (by omega)]
  · exact Endpoints.keep (e:=dstR) d₁ (by omega) mid (fun z hz => fr₂ z (.inl hz))

end WMI.Search.Build.Band.Seek
