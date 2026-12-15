import WMI.PivotAxisCold
import WMI.PivotIndexIota

/-! # Rebuild two identity tapes, either the live inverse or private recode input. -/
namespace WMI.PivotCache.Rebase.Register.Packet
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.Cost.Trace
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.PivotCache.Twin
variable {F : Type} [Field F] {b q r n g h d i k y H Q : ℕ} {s t v : State b}
  {e : F ≃ Fin q} {hb : 2^H ≤ b} {η : ℝ} {P : Engines e η g h}
  {a : Problem F r n} {B : Book F r n} {m : Match a d i}


open WMI.PivotCache.TwinDual (bankTop bankEnd)
set_option maxHeartbeats 1000000



open WMI.Packed.Walk

def here (j r n : ℕ) (live x : Bool) :=
  if live then ptr j n+4+(if x then cols r n+25 else 0)
  else SortedStep.place j n x

def placeAt (live x : Bool) : List Op :=
  [.alu .add 199 102 140] ++
  if live then [.lit 198 4,.alu .add 198 142 198,
    .lit 197 25,.alu .add 197 199 197,.lit 196 x.toNat,.alu .mul 197 196 197,
    .alu .add 198 198 197]
  else [.lit 198 (2+x.toNat),.alu .mul 198 198 142]

def put (j : ℕ) (live x : Bool) :=
  Cmd.seq (Twin.prepare j) (.seq (block (placeAt live x)) IndexCopy.iota)

theorem put_exec {j : ℕ} (hr : s.mem (word b 0)=word b r) (hn : Header s n) (live x : Bool)
    (fit : cols r n<2^b) (endAt : here j r n live x+cols r n≤2^b) :
    ∃ t k, Exec (put j live x) s k t ∧ k≤j+52+6*cols r n ∧
      Position.Forward t (here j r n live x) (Equiv.refl (Fin (cols r n))) ∧
      Gather.Outside s t (here j r n live x) (cols r n) := by
  obtain ⟨v,E,M,Y,_,_⟩ := Twin.header_hooks hr hn j
  let u := execute (placeAt live x) v
  have len : u.reg 199=word b (cols r n) := by
    cases live <;> change Bin.eval .add (v.reg 102) (v.reg 140)=_
    all_goals rw [Y.rows,Y.limit,wAdd]
  have addr : u.reg 198=word b (here j r n live x) := by
    cases live
    · change Bin.eval .mul (word b (2+x.toNat)) (v.reg 142)=_
      rw [Y.dest,wMul];rfl
    · change Bin.eval .add (Bin.eval .add (v.reg 142) (word b 4))
        (Bin.eval .mul (word b x.toNat) (Bin.eval .add (u.reg 199) (word b 25)))=_
      rw [Y.dest,len,wAdd,wAdd,wMul,wAdd]
      cases x <;> simp [here]
  have mem : u.mem=s.mem := by cases live <;> exact M
  obtain ⟨t,go,H,fr⟩ := IndexCopy.iota_exec addr len fit endAt
  refine ⟨t,_,.seq E (.seq (block_exec _ _) go),?_,fun i=>H i.val i.isLt,?_⟩
  · cases live <;> simp [placeAt] <;> omega
  · intro a ha
    exact (fr a ha).trans (congrFun mem a)

def tables (j : ℕ) (live : Bool) := Cmd.seq (put j live false) (put j live true)

theorem tables_exec {j : ℕ} (hr : s.mem (word b 0)=word b r) (hn : Header s n)
    {live : Bool} (one : 1<b) (first : 1<here j r n live false)
    (disjoint : here j r n live false+cols r n ≤ here j r n live true)
    (endAt : here j r n live true+cols r n ≤ 2^b) :
    ∃ t k, Exec (tables j live) s k t ∧ k≤2*(j+52+6*cols r n) ∧
      (∀ x, Position.Forward t (here j r n live x) (ident r n x)) ∧
      (∀ a : Word b, (∀ x, a.val<here j r n live x ∨ here j r n live x+cols r n≤a.val) →
        t.mem a=s.mem a) := by
  have hf : 1<2^b := one.trans Nat.lt_two_pow_self
  have cap : cols r n<2^b := by omega
  obtain ⟨v,k,R,hk,L,fr⟩ := put_exec (j:=j) hr hn live false cap (by omega)
  have a : v.mem (word b 0)=word b r := (fr _ (.inl (by rw [word_exact (by omega)];omega))).trans hr
  have b₁ : Header v n := (fr _ (.inl (by rw [word_exact hf];omega))).trans hn
  obtain ⟨t,l,T,hl,U,ft⟩ := put_exec a b₁ live true cap endAt
  refine ⟨t,_,.seq R T,by omega,?_,fun a h=>(ft _ (h true)).trans (fr _ (h false))⟩
  intro x
  cases x
  · intro i
    exact (ft _ (.inl (by rw [word_exact (by omega)];omega))).trans (L i)
  · exact U

end WMI.PivotCache.Rebase.Register.Packet
