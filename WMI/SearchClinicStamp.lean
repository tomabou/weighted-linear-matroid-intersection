import WMI.SearchClinicDeck
import WMI.SearchClinicPhase

/-! # Interior header arithmetic on exactly the selected active interval -/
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


def half (C b r : ℕ) := 2*(C+b)+C*(planes r+1)
def labels (addr C b r : ℕ) (side : Bool) := addr+105+side.toNat*half C b r
def payload (addr C b r : ℕ) (side : Bool) := labels addr C b r side+2*(C+b)

def headFields : List Reg :=
  [60,61,62,63,54,137,51,53,70,64,65,57,135,66,67,145,68,69,71]

def form (q offset₀ : ℕ) (side : Bool) : List Op :=
  [.lit 53 side.toNat,.alu .mul 53 53 140,.alu .add 53 43 53,
   .lit 54 105,.alu .add 54 92 54,.alu .add 55 213 136,.lit 56 2,.alu .mul 55 56 55,
   .lit 59 1,.alu .add 56 135 59,.alu .mul 56 213 56,.alu .add 56 55 56,
   .lit 57 side.toNat,.alu .mul 56 57 56,.alu .add 54 54 56,.alu .add 57 54 55,
   .lit 58 (beginAt side+13),.alu .add 58 92 58,
   .alu .add 60 (if side then 218 else 217) 50,.alu .add 61 (if side then 228 else 215) 50,
   .mov 62 (if side then 238 else 237),
   .lit 70 0,.alu .add 63 (if side then 214 else 216) (if side then 212 else 70),
   .alu .add 64 53 139,.mov 65 (if side then 236 else 235),
   .lit 66 8,.alu .mul 66 66 139,.alu .add 66 53 66,
   .lit 67 9,.alu .mul 67 67 139,.alu .add 67 53 67,
   .lit 68 10,.alu .mul 68 68 139,.alu .add 68 53 68,
   .lit 69 7,.alu .mul 69 69 139,.alu .add 69 53 69,.lit 70 offset₀,.alu .add 69 69 70,
   .lit 70 0,.lit 71 q]

def stamp (q offset₀ : ℕ) (side : Bool) : Cmd :=
  .seq (block (form q offset₀ side)) (block (Trials.store 58 59 headFields))

structure Ports (s : State b) (side : Bool) (tags selectors prices active bankSrc : ℕ) : Prop where
  tag : s.reg (if side then 218 else 217)=word b tags
  sel : s.reg (if side then 228 else 215)=word b selectors
  key : s.reg (if side then 238 else 237)=word b prices
  live : (if side then Bin.eval .add (s.reg 214) (s.reg 212) else s.reg 216)=word b active
  src : s.reg (if side then 236 else 235)=word b bankSrc

structure Mark (s : State b) (addr r width H N g line start amount : ℕ) : Prop where
  mark : s.reg 92=word b addr
  seam : s.reg 43=word b line
  len : s.reg 213=word b width
  bits : s.reg 136=word b b
  cmp : s.reg 145=word b (2^((b-1).log2))
  dyadic : s.reg 137=word b (2^H)
  plane : s.reg 135=word b (planes r)
  slab : s.reg 139=word b (PanelLease.slab N g)
  limit : s.reg 140=word b (PanelLease.extent N g)
  first : s.reg 50=word b start
  size : s.reg 51=word b amount

def hmeta (addr C b r N g line src : ℕ) (side : Bool) :=
  PanelLease.metadata (Suffix.pointer line N g side) N g src (payload addr C b r side)

def panel (enc : K ≃ Fin q) (C : Slots b) (addr width r N g line : ℕ)
    (side : Bool) (charge : ℕ → ℕ → ℕ) :=
  PanelLease.panel enc C (Suffix.pointer line N g side) N g r (labels addr width b r side) charge

theorem form_keep (i : Reg) (ok : survives i) :
    (execute (form q j side) s).reg i=s.reg i := by
  have ne (y : Reg) (lo : 53≤y.val) (hi : y.val≤71) : i≠y := by
    unfold survives at ok;rintro rfl;omega
  apply PivotCache.Move.Preserves.value (block_exec _ _)
  cases side <;> simp only [form,block,ite_true,ite_false,Bool.false_eq_true,
    PivotCache.Move.Preserves]
  all_goals repeat' first | constructor | exact ne _ (by decide) (by decide)

end WMI.Search.Build.Band.Clinic
