import WMI.CostReducedBootCycle
import WMI.PivotScaleLedger

/-! A physically closed compact digit with one explicit backend
boundary: the same-code frozen-order producer and actual local epoch
operations. All other registers, retained frames, counters, signed
fits, forced flush, and epoch amortization are derived here. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.Cost.Trace WMI.PivotCache WMI.Packed
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.GX.Net.Physical.Book.Link WMI.Search
open WMI.PivotCache.TwinDual WMI.PivotCache.Rebase WMI.PivotCache.Rebase.Register
open WMI.PivotCache.Twin.OuterPins WMI.PivotCache.ScaleLoop
open WMI.Cost (L)
noncomputable section

variable {F : Type} [Field F] {q b r n d i g h cut y j : ℕ} {a : Problem F r n}
variable {o : State b} {e : F ≃ Fin q} {η ρ rate Γ K U V R σ A₀ : ℝ}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
variable {B : Twin.Engines e η g h} {m : Current a keep d (i+1)}
variable {lap arrange : Cmd}
local instance decEqCycle : DecidableEq F := Classical.decEq F

/-- Writes to the numerical work areas cannot confuse the original
prepared objective or the copied ground-address tape. The three
parked register words are a separate exact invariant. -/
def Strand (B : Twin.Engines e η g h) (r k : ℕ) (o s : State b) :=
  ∀ x : Word b, x.val<keybase r k ∨
    (PlaceFixed.slabBase B k 5≤x.val ∧ x.val<B.cell k-2) → s.mem x=o.mem x

def OrderGuard (m : Current a keep d (i+1)) (b : ℕ) :=
  WMI.Cost.Wide.Semantic.Phase m →
    Twin.Book F r keep.card →
    (Bool→Fin (Seed.cols r keep.card) ≃ Fin (Seed.cols r keep.card)) →
    State b → Prop

variable {good : OrderGuard m b}

def Active (B : Twin.Engines e η g h) (m : Current a keep d (i+1))
    (lab : Fin keep.card ≃ Kept keep) (o : State b) (_hb : 1<b) (y j : ℕ) (good : OrderGuard m b)
    (u : WMI.Cost.Wide.Semantic.Phase m) (k : ℕ) (s : State b) :=
  ∃ (book : Twin.Book F r keep.card)
    (perm : Bool→Fin (Seed.cols r keep.card) ≃ Fin (Seed.cols r keep.card))
    (f : WMI.GX.Net.V (Kept keep ⊕ Fin r) r→Bool),
    Rebase.Register.Generic.Page B 0 (show 2^0≤b from Nat.le_of_lt _hb) (seedEquiv lab) (columnEquiv lab)
      perm (lengthBits r n d-(i+1)) y j f u book s ∧
    liveCount book false=k ∧ Image o s (B.cell keep.card) ∧ Strand B r keep.card o s ∧ good u book perm s

def compactCycle (B : Twin.Engines e η g h) (y j : ℕ) (arrange lap : Cmd) :=
  Cmd.seq (bootCompact B y j) (.seq arrange (ScaleLoop.program lap (flushCompact B)))

structure Hooks (B : Twin.Engines e η g h) (m : Current a keep d (i+1))
    (lab : Fin keep.card ≃ Kept keep) (o : State b) (hb : 1<b) (cut y j : ℕ)
    (arrange lap : Cmd) (good : OrderGuard m b) (A₀ Γ K U V R : ℝ) : Prop where
  arrangeFirst : ∀ {s : State b},
    Rebase.Register.Generic.Page B 0 (by omega : 2^0≤b) (seedEquiv lab) (columnEquiv lab)
      (identityOrder r keep.card) (lengthBits r n d-(i+1)) y j (fun _=>false)
      (compactBoot (Wide.next m) lab cut) (compactBook (Wide.next m) lab) s →
    Image o s (B.cell keep.card) → Strand B r keep.card o s →
    ∃ t c, Exec arrange s c t ∧ (c:ℝ)≤A₀ ∧
      Active B m lab o hb y j good (compactBoot (Wide.next m) lab cut) 0 t
  hit : ∀ {u z : WMI.Cost.Wide.Semantic.Phase m} {k s cap es},
    Active B m lab o hb y j good u k s → u.Commit z cap es →
    let l := (Stage.Receipt.left (u,cap,es)).length
    ∃ t c, Exec lap s c t ∧ Active B m lab o hb y j good z ((k+l)%blockSize r) t ∧
      (∀ x, WMI.Search.quantity x (u.liveEntry (s.reg 141).val).tape+
          z.potential (t.reg 141).val x≤u.potential (s.reg 141).val x) ∧
      ((c+2:ℕ):ℝ)≤tariff (keep.card+r) Γ K u s+l*U+((k+l)/blockSize r:ℕ)*V
  miss : ∀ {u z : WMI.Cost.Wide.Semantic.Phase m} {k s cap es},
    Active B m lab o hb y j good u k s → u.Restart z cap es → 0<u.state.deficit →
    ∃ t c, Exec lap s c t ∧ Active B m lab o hb y j good z 0 t ∧
      ((c+2:ℕ):ℝ)≤tariff (keep.card+r) Γ K u s+R

variable {hb : 1<b}

theorem compact_service
    (X : Armed (a:=a) (d:=d) B o (by omega) (Wide.next m) (ProfileMirror.addr B keep.card) lab cut)
    (P : Hooks B m lab o hb cut y j arrange lap good A₀ Γ K U V R)
    (hK : 0≤K) (hV : 0≤V) (fits : B.Fits keep.card b) (width : B.cell keep.card<2^b)
    (txt : (boundary B 8).span<2^b)
    (closeFee : boundaryFee B r keep.card 0 8+(B.reserve+11:ℕ)≤R) :
    Service (keep.card+r) lap (flushCompact B) (Active B m lab o hb y j good)
      (fun z t => ∀ full : z.state.deficit=0,
        Nonempty (CycleEnd B m z full lab (ProfileMirror.addr B keep.card) o t hb))
      Γ K U V R := by
  refine ⟨X.banks.room.old.pos,Nat.le_add_left _ _,hK,hV,?_,P.hit,P.miss,?_⟩
  · intro u k s H
    obtain ⟨Q,p,f,L,_,_,_,_⟩ := H
    exact ⟨L.actual,L.cursor,L.stamp.length,L.stamp.clock.2.1⟩
  · intro u k s H full
    obtain ⟨Q,p,f,L,_,pins,W,_⟩ := H
    obtain ⟨t,c,E,paid,endAt⟩ := flush_compact (hb:=hb) X L pins W full fits width txt
    exact ⟨t,c,E,(fun _=>endAt),paid.trans closeFee⟩

theorem compact_cycle
    (X : Armed (a:=a) (d:=d) B o (by omega) (Wide.next m) (ProfileMirror.addr B keep.card) lab cut)
    (P : Hooks B m lab o hb cut y j arrange lap good A₀ Γ K U V R)
    (Q : ScaleLoop.Rates r (keep.card+r) Γ K U V R ((r:ℝ)^ρ) σ)
    (budget : Budget m) (hK : 0≤K) (hV : 0≤V)
    (fits : B.Fits keep.card b) (width : B.cell keep.card+5+(keep.card+r+r)<2^b)
    (txt : (ScaleLoop.program lap (flushCompact B)).span<2^b)
    (closeFee : boundaryFee B r keep.card 0 8+(B.reserve+11:ℕ)≤R)
    (startFee : (bootCompactTicks B r keep.card y j:ℝ)+A₀ ≤
        3*(σ*(r*light r (keep.card+r) ((r:ℝ)^ρ)))) :
    ∃ (t : State b) (k : ℕ) (R' : Wide.Round m) (out : WMI.Cost.Wide.Semantic.Phase m)
      (full : out.state.deficit=0)
      (tape : List (Stage.Receipt (Wide.next m) (Kept keep ⊕ Fin r) (Kept keep ⊕ Fin r))),
      Exec (compactCycle B y j arrange lap) o k t ∧
      (k:ℝ)≤102*L r*σ*WMI.Cost.ledger R'.buffers ((r:ℝ)^ρ) ∧
      (compactBoot (Wide.next m) lab cut).Paid tape out full (WMI.Cost.Wide.Semantic.charges R') ∧
      Nonempty (CycleEnd B m out full lab (ProfileMirror.addr B keep.card) o t hb) := by
  obtain ⟨s,boot,L₀,pins,W⟩ := boot_compact (hb:=hb) (y:=y) (j:=j) X width budget
  have strand : Strand B r keep.card o s := by
    intro x l
    apply W
    rcases l with h|⟨l,h⟩
    · have g := tape_low r keep.card
      exact .inl (by omega)
    · have J : VBank.top B keep.card≤PlaceFixed.slabBase B keep.card 5 := by
        unfold VBank.top PlaceFixed.slabBase
        omega
      exact .inr ⟨J.trans l,h⟩
  obtain ⟨u,j₀,arr,toll,I⟩ := P.arrangeFirst L₀ pins strand
  have text : (boundary B 8).span<2^b := by
    simp only [ScaleLoop.program,flushCompact,Cmd.span] at txt
    omega
  have S := compact_service X P hK hV fits (by omega) text closeFee
  obtain ⟨tape,z,full,q,paid,t,c,C,_,Done,total⟩ := S.execute Q I txt
  let rnd : Wide.Round m := ⟨q.steps,q.paths,q.aligned,q.buffers⟩
  refine ⟨t,bootCompactTicks B r keep.card y j+(j₀+c),rnd,z,full,tape,.seq boot (.seq arr C),?_,paid,Done full⟩
  change (_:ℝ) ≤ 102*L r*σ*WMI.Cost.ledger q.buffers ((r:ℝ)^ρ)
  push_cast at startFee total ⊢
  linarith only [toll,startFee,total]

end
end WMI.Cost.WideOuter.Reduced.Lifecycle

