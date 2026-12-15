import WMI.SearchNumericReverse

/-!
# One charged API for arbitrary (including empty) selections

The same numerical program is installed for all requests with a
specified orientation. The only arithmetic premise is on matrix
multiplication, separately from the support and search semantics.
-/
namespace WMI.Search.Gather.Numeric
open WMI.RAM WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.Packed WMI.PivotCache WMI.PivotCache.CrossBlock
variable {b h q a p k w d z n m L valid addr amount off fee : ℕ} {s t u origin : State b}
variable {side permute : Bool} {ids : ℕ → ℕ} {ys : List Packet} {f : Frozen}
variable {B : Panel b} {M : Meta} {rows : Node → ℕ}
variable {K : Type} [Field K] {enc : K ≃ Fin q} {op : Cmd}
variable {T : Warp} {N space : ℕ} {α time : ℝ} {inner : Cmd}
variable {D : Cache K n ((p+1)*L)}
open WMI.PivotCache.PlaneFlush
variable {r c raw before base up : ℕ} {C : Cache K r c}
variable {hL : 0<L} {hb : L≤b}
variable {U : Site}

def crop (C : Cache K r c) (R : Fin n → Fin r) (before off L k amount : ℕ) :=
  pull R (fun j : Fin (k*L) =>
    if j.val<amount then targetOrder c (before*L+off+j.val) else none) C

def product (side : Bool) (enc : K ≃ Fin q) (inner : Cmd) :=
  if side then reverseCommand enc inner else compactCommand enc inner

def overhead (side : Bool) (q n m k : ℕ) :=
  if side then reverseOverhead q n m k else compactOverhead q n m k

structure Resources (enc : K ≃ Fin q) (side : Bool) (inner : Cmd)
    (origin : State b) (T : Warp) (M : Meta)
    (h d fee n m k L amount c : ℕ) (ids : ℕ → ℕ) : Prop where
  table : IndexCopy.Index origin T.table (max m (max n k)) id
  budget : 0<n → ∀ p, k=p+1 → ∃ (N space valid : ℕ) (time α : ℝ),
    amount=p*L+valid ∧
    Room b q h d N space T M n m p L valid ids ∧
    (if side then ReverseGather.Room b q c L T.vp T.vs T.radix M.line T.lease n m ids
     else IndexCopy.RectRoom b q T.lp M.line T.table T.ls q T.lease n m ids id) ∧
    Kernel inner enc b N space T n m k time α ∧
    (product side enc inner).span<2^b ∧
    time*(T.up:ℝ)^α+(overhead side q n m k:ℝ)+129≤(fee:ℝ)

theorem Resources.move (res : Resources enc side inner origin T M h d fee n m k L amount c ids)
    (fr : s.mem=origin.mem) : Resources enc side inner s T M h d fee n m k L amount c ids :=
  ⟨fun i hi => (congrFun fr _).trans (res.table i hi),res.budget⟩

theorem Core.move {D : Cache K n (p*L)}
    (ready : Core op s M T h d amount fee enc D ids)
    (fr : s.mem=origin.mem) :
    Core op origin M T h d amount fee enc D ids :=
  fun t keep => ready t (fun z hz => (keep _ hz).trans (congrFun fr.symm z))

theorem parked {g : ℕ} (src : Bank.Suspended enc C origin hL hb g N) :
    ∃ v : State b, v.mem=origin.mem ∧ Mirror.Ready enc C v hL hb (Bank.raw g N) := by
  obtain ⟨z,state,_,frame⟩ := src
  exact ⟨{z with mem:=origin.mem},rfl,(state.frame (t:={z with mem:=origin.mem}) (fun _ _ => rfl) frame).ready⟩

theorem normalCore (R : Fin n → Fin r) (map : ∀ i : Fin n, ids i.val=(R i).val)
    (interval : before*L+U.off+amount≤c)
    (data : Mirror.Ready enc C origin hL hb raw)
    (low : Start.offset (Mirror.head raw r) q r c L≤h)
    (shape : T=U.fwd raw q r c L before)
    (res : Resources enc false inner origin T M h d fee n C.history.length k L amount c ids)
    (hn : 0<n) (hk : 0<k) :
    Core (product false enc inner) origin M T h d amount fee enc
      (crop C R before U.off L k amount) ids := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨N,space,valid,time,α,rfl,room,extra,kern,text,price⟩ := res.budget hn p rfl
  have len : (crop C R before U.off L (p+1) (p*L+valid)).history.length = C.history.length :=
    pull_length _ _
  have table := res.table
  rw [←len] at room extra kern price table
  exact forward R map interval data low shape rfl room extra table kern text price

theorem reverseCore (R : Fin n → Fin c) (map : ∀ i : Fin n, ids i.val=(R i).val)
    (interval : before*L+U.off+amount≤r)
    (data : Mirror.Ready enc C origin hL hb raw)
    (low : Start.offset (Mirror.head raw r) q r c L≤h)
    (copies : Back enc C origin hL hb up base U.radix)
    (ulo : up+C.history.length*Rows.stride r q L≤h)
    (blo : base+c*Rows.stride r q L≤h)
    (top : U.radix+2*c≤h)
    (shape : T=U.rev raw up base q r c L before)
    (res : Resources enc true inner origin T M h d fee n C.history.length k L amount c ids)
    (hn : 0<n) (hk : 0<k) :
    Core (product true enc inner) origin M T h d amount fee enc
      (crop (transposed C) R before U.off L k amount) ids := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨N,space,valid,time,α,rfl,room,extra,kern,text,price⟩ := res.budget hn p rfl
  have len : (crop (transposed C) R before U.off L (p+1) (p*L+valid)).history.length =
      C.history.length := (pull_length _ _).trans (transposed_length C)
  have table := res.table
  rw [←len] at room extra kern price table
  exact backward R map interval data low copies ulo blo top shape rfl room extra table kern text price

end WMI.Search.Gather.Numeric
