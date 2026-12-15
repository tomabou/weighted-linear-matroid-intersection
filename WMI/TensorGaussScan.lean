import WMI.TensorGaussGuard
import WMI.PackedWalk

/-! Deterministic pivot search down one strided column of the augmented
small matrix. The encoded zero depends on the fixed field, not on an
assumption that Word-RAM word zero encodes field zero. -/
namespace WMI.TensorPrune.GaussScan
open WMI.RAM WMI.Packed.Walk WMI.PivotCache.Word
variable {F : Type} [Field F] {b q : ℕ} {s : State b}

def setup (e : F ≃ Fin q) : List Op := [.lit 154 (e 0).val,.lit 155 1,.lit 158 0]
def probe : List Op := [.load 156 150,.alu .eq 157 156 154]
def skipZero : List Op := [.alu .add 150 150 151,.alu .add 152 152 155,.alu .sub 153 153 155]
def commit : List Op := [.lit 158 1,.lit 153 0]
def step : Cmd := .seq (block probe) (.branch 157 (block skipZero) (block commit))
def loop : Cmd := .loop 153 step
def code (e : F ≃ Fin q) : Cmd := .seq (block (setup e)) loop

structure Args (e : F ≃ Fin q) (s : State b) (src pitch pos n : ℕ) : Prop where
  addr : s.reg 150=word b src
  stride : s.reg 151=word b pitch
  row : s.reg 152=word b pos
  remain : s.reg 153=word b n
  zero : s.reg 154=enc e b 0
  one : s.reg 155=word b 1
  none : s.reg 158=word b 0

def Column (e : F ≃ Fin q) (s : State b) (src pitch : ℕ) : List F → Prop
  | [] => True
  | x::xs => s.mem (word b src)=enc e b x ∧ Column e s (src+pitch) pitch xs

def first [DecidableEq F] : List F → Option ℕ
  | [] => none
  | x::xs => if x=0 then (first xs).map (·+1) else some 0

theorem scan {e : F ≃ Fin q} [DecidableEq F] {src pitch pos : ℕ} {xs : List F}
    (A : Args e s src pitch pos xs.length) (H : Column e s src pitch xs)
    (hf : pos+xs.length<2^b) (hq : q≤2^b) (hp : 1<2^b) :
    ∃ t k, Exec loop s k t ∧ k≤9*xs.length+1 ∧ t.mem=s.mem ∧
      match first xs with
      | none => t.reg 158=word b 0
      | some j => t.reg 158=word b 1 ∧ t.reg 152=word b (pos+j) ∧
          t.reg 150=word b (src+j*pitch) := by
  induction xs generalizing s src pos with
  | nil => exact ⟨s,1,.stop A.remain,by simp,rfl,A.none⟩
  | cons x xs ih =>
    let u := execute probe s
    have hc : xs.length+1<2^b := by simp at hf;omega
    have hNZ : s.reg 153≠word b 0 := A.remain ▸ wNonzero hc (Nat.zero_lt_succ _)
    have hi : (e x).val<2^b := (e x).isLt.trans_le hq
    have hz : (e 0).val<2^b := (e 0).isLt.trans_le hq
    have check : u.reg 157=word b (if x=0 then 1 else 0) := by
      change Bin.eval .eq (s.mem (s.reg 150)) (s.reg 154)=_
      rw [A.addr,H.1,A.zero]
      unfold enc
      rw [Bin.eval,word_exact hi,word_exact hz]
      have eq : (e x).val=(e 0).val ↔ x=0 :=
        ⟨fun e' => e.injective (Fin.ext e'),fun e' => by rw [e']⟩
      by_cases hx : x=0 <;> simp [hx,eq]
    by_cases hx : x=0
    · let v := execute skipZero u
      have hv : Args e v (src+pitch) pitch (pos+1) xs.length := by
        refine ⟨?_,A.stride,?_,?_,A.zero,A.one,A.none⟩
        · change Bin.eval .add (s.reg 150) (s.reg 151)=_
          rw [A.addr,A.stride,wAdd]
        · change Bin.eval .add (s.reg 152) (s.reg 155)=_
          rw [A.row,A.one,wAdd]
        · change Bin.eval .sub (s.reg 153) (s.reg 155)=_
          rw [A.remain,A.one,List.length_cons,wSub hc (by omega : 1≤xs.length+1)]
          rfl
      have hmem : v.mem=s.mem := rfl
      have hCol {ys : List F} {a : ℕ} (T : Column e s a pitch ys) : Column e v a pitch ys := by
        induction ys generalizing a with
        | nil => trivial
        | cons _ _ ih => exact ⟨by rw [hmem]; exact T.1,ih T.2⟩
      obtain ⟨t,k,he,hk,hm,hout⟩ := ih hv (hCol H.2) (by simpa [Nat.add_assoc,Nat.add_comm 1] using hf)
      have hp' : u.reg 157≠word b 0 := by
        rw [check,ite_eq_left hx]
        exact wNonzero hp (by decide)
      have stepE : Exec step s 7 v := .seq (block_exec _ _) (.yes hp' (block_exec _ _))
      refine ⟨t,_,.more hNZ stepE he,by simp only [List.length_cons];omega,hm.trans hmem,?_⟩
      rw [first,ite_eq_left hx]
      cases e' : first xs with
      | none => simpa only [e',Option.map_none] using hout
      | some j =>
        simp only [e',Option.map_some] at hout ⊢
        simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm pitch,Nat.add_comm 1] using hout
    · let t := execute commit u
      have check0 : u.reg 157=word b 0 := by rw [check,ite_eq_right hx]
      have stepE : Exec step s 5 t := .seq (block_exec _ _) (.no check0 (block_exec _ _))
      refine ⟨t,8,.more hNZ stepE (.stop rfl),by simp only [List.length_cons];omega,rfl,?_⟩
      simp only [first,hx,ite_false,Nat.add_zero,Nat.zero_mul]
      exact ⟨rfl,A.row,A.addr⟩

theorem first_spec [DecidableEq F] {xs : List F}
    (hn : ∃ x ∈ xs, x≠0) :
    ∃ j : Fin xs.length, first xs=some j.val ∧ xs.get j≠0 := by
  induction xs with
  | nil => simp at hn
  | cons x xs ih =>
    by_cases hx : x=0
    · have h' : ∃ y ∈ xs, y≠0 := by
        obtain ⟨y,hy,hy'⟩ := hn
        refine ⟨y,?_,hy'⟩
        rcases List.mem_cons.mp hy with he | he
        · exact False.elim (hy' (he.trans hx))
        · exact he
      obtain ⟨j,hj,hv⟩ := ih h'
      exact ⟨j.succ,by simp [first,hx,hj],hv⟩
    · exact ⟨⟨0,by simp⟩,by simp [first,hx],hx⟩

theorem find {e : F ≃ Fin q} [DecidableEq F] {src pitch pos : ℕ} {xs : List F}
    (hA : s.reg 150=word b src) (hP : s.reg 151=word b pitch)
    (hR : s.reg 152=word b pos) (hN : s.reg 153=word b xs.length)
    (H : Column e s src pitch xs) (hn : ∃ x ∈ xs, x≠0)
    (hf : pos+xs.length<2^b) (hq : q≤2^b) (hp : 1<2^b) :
    ∃ (t : State b) (k : ℕ) (j : Fin xs.length), Exec (code e) s k t ∧ k≤9*xs.length+4 ∧
      t.mem=s.mem ∧ xs.get j≠0 ∧ t.reg 158=word b 1 ∧ t.reg 152=word b (pos+j.val) ∧
      t.reg 150=word b (src+j.val*pitch) := by
  let u := execute (setup e) s
  have hn' : Args e u src pitch pos xs.length := ⟨hA,hP,hR,hN,rfl,rfl,rfl⟩
  have go {ys : List F} {a : ℕ} (hh : Column e s a pitch ys) : Column e u a pitch ys := by
    induction ys generalizing a with
    | nil => trivial
    | cons _ _ ih => exact ⟨hh.1,ih hh.2⟩
  obtain ⟨t,k,he,hk,hm,hr⟩ := scan hn' (go H) hf hq hp
  obtain ⟨j,hj,hv⟩ := first_spec hn
  rw [hj] at hr
  have hlen : (setup e).length=3 := rfl
  exact ⟨t,_,j,.seq (block_exec _ _) he,by omega,hm,hv,hr⟩

end WMI.TensorPrune.GaussScan
