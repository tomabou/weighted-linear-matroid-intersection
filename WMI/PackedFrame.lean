import WMI.PackedDriveBoot
import WMI.PackedBilling

/-!
# Memory frame of the generated packed multiply

The entire workspace, including the serialized arithmetic records, ends
at `limit`. The bound concerns arbitrary words, not only valid field
encodings. The frame is an equality between initial and final memories;
it does not assume that unused lanes contain zero.
-/
namespace WMI.Packed.Guard
open WMI.RAM WMI.Packed.Tape WMI.Packed.Tensor WMI.Packed.Arena
open WMI.Packed.Emit WMI.Packed.Walk WMI.Packed.Transfer WMI.Packed.DriveBoot

variable {F : Type} {a u m bank q A B C scratch z r h i j k p l w X Y Z pc b : ℕ}
variable {s t : State b}

private theorem same {cmd : Cmd} {n k : ℕ} {v : State b}
    (he : Exec cmd s n t) (he' : Exec cmd s k v) : t = v := by
  induction he generalizing k v with
  | skip => cases he'; rfl
  | op => cases he'; rfl
  | seq _ _ ih it =>
    cases he' with
    | seq hp hq =>
      cases ih hp
      exact it hq
  | yes h _ ih =>
    cases he' with
    | yes _ he => exact ih he
    | no hz _ => exact False.elim (h hz)
  | no h _ ih =>
    cases he' with
    | no _ he => exact ih he
    | yes hz _ => exact False.elim (hz h)
  | stop h =>
    cases he' with
    | stop => rfl
    | more hz _ _ => exact False.elim (hz h)
  | more h _ _ ih it =>
    cases he' with
    | stop hz => exact False.elim (h hz)
    | more _ hp hq =>
      cases ih hp
      exact it hq

private theorem decoded {c : Codec F} {gs : List (Gate m)}
    (hw : Written c s t pc gs) (hpc : t.reg 94 = word b pc)
    (hb : 2 < b) (fit : pc+4*gs.length < 2^b) :
    (execute Generated.decoder t).reg 7 = word b gs.length := by
  change Bin.eval .shr (Bin.eval .sub (t.reg 20) (t.reg 94)) (word b 2) = _
  rw [hw.cursor,hpc,wSub fit (by omega),show pc+4*gs.length-pc=4*gs.length by omega]
  have ht : 2 < 2^b := hb.trans Nat.lt_two_pow_self
  rw [Bin.eval,word_exact ht,ite_eq_left hb,word_exact (by omega),Nat.shiftRight_eq_div_pow]
  congr 1
  omega

variable [CommSemiring F]

theorem tail (c : Codec F) (enc : F ≃ Fin q) (hcq : c.symbols.length = q)
    (R : Recipe F i j k r)
    (hi : i*k ≤ r) (hj : k*j ≤ r) (hk : i*j ≤ r)
    (h₁ : 0 < i) (h₂ : 0 < j) (h₃ : 0 < k) (h₄ : 2 ≤ r)
    (E : Entry s bank A B C scratch z r h) (T : Targets s X Y Z p l w)
    (hh : s.reg 61 = word b h) (hp : s.reg 20 = word b pc)
    (layout : Layout c m b) (lo : m*c.symbols.length ≤ pc)
    (hb : 2 < b) (fh : h < 2^b) (fs : r^h < 2^b)
    (fit : pc+4*records i j k r h < 2^b)
    (room : Transfer.Room m bank q A B C scratch z r h i j k p l w X Y Z)
    {n : ℕ} (e : Exec (Transfer.code c R enc) s n t) :
    ∀ x : Word b, pc+4*records i j k r h ≤ x.val → t.mem x = s.mem x := by
  obtain ⟨v,_,gs,ev,_,hw,hpc,hg,_⟩ := emit_all room c enc hcq R hi hj hk h₁ h₂ h₃ h₄ E T hh hp
    ((show 1 < b by omega).trans Nat.lt_two_pow_self) fh fs fit.le
  have hf : pc+4*(Transfer.tape room gs).length < 2^b := by rwa [Transfer.length room hg]
  let y := execute Generated.decoder v
  have hv : Loaded c y pc (Transfer.tape room gs) := Producer.moveLoaded (u:=y) (v:=v) rfl hw.data
  obtain ⟨w,et,_,frame,_⟩ := Tape.program_exec (·+·) (·*·) _ layout hv lo hf.le hpc
    (decoded hw hpc hb hf)
  have e' := Exec.seq ev (Exec.seq (block_exec Generated.decoder v) et)
  rw [same e e']
  intro x hx
  exact (frame x (by omega)).trans (hw.frame x (Or.inr (by rwa [Transfer.length room hg])))

def limit (bank q i j k r h : ℕ) := cursor bank q r h + 4*records i j k r h

theorem high (c : Codec F) (R : Recipe F i j k r) (enc : F ≃ Fin q)
    (hcq : c.symbols.length = q)
    (hi : i*k ≤ r) (hj : k*j ≤ r) (hk : i*j ≤ r)
    (h₁ : 0 < i) (h₂ : 0 < j) (h₃ : 0 < k) (h₄ : 2 ≤ r)
    (ha : 2 ≤ a) (hu : 0 < u) (H : Input s bank z u X Y p l w)
    (huFit : a*u ≤ 2^b) (hb : 2 < b) (hh : DepthFits a u h)
    (hx : X+p*l ≤ bank) (hy : Y+l*w ≤ bank) (hz : z < bank+q)
    (hp : p ≤ i^h) (hl : l ≤ k^h) (hw : w ≤ j^h)
    (fit : limit bank q i j k r h < 2^b) (fs : r^h < 2^b)
    (layout : Layout c (physical bank q r h) b)
    {n : ℕ} (e : Exec (DriveBoot.program a c R enc) s n t) :
    ∀ x : Word b, limit bank q i j k r h ≤ x.val → t.mem x = s.mem x := by
  obtain ⟨h',v,hv,ev,hm,hE,hT,hD,hc⟩ := plan_exec q r ha hu H huFit
  have eq : h'=h := by
    rcases lt_trichotomy h' h with e|e|e
    · exact False.elim ((Nat.not_lt.mpr hv.1) (hh.2.2 h' e))
    · exact e
    · exact False.elim ((Nat.not_lt.mpr hh.1) (hv.2.2 h e))
  subst h'
  have fh : h < 2^b := Nat.lt_two_pow_self.trans_le
    ((Nat.pow_le_pow_left ha h).trans (hh.2.1.trans_le huFit).le)
  have lo : physical bank q r h*c.symbols.length ≤ cursor bank q r h := by rw [hcq]; rfl
  have room := Room.plan hx hy hz (m:=physical bank q r h) (Nat.le_refl _) hi hj hk hp hl hw
  obtain ⟨f,n',ef,_,_⟩ := Transfer.exec_all c enc hcq R hi hj hk h₁ h₂ h₃ h₄ hE hT hD hc
    layout lo hb fh fs fit room
  have hf := tail c enc hcq R hi hj hk h₁ h₂ h₃ h₄ hE hT hD hc layout lo hb fh fs fit room ef
  rw [same e (.seq ev ef)]
  exact fun x hx => (hf x hx).trans (congrFun hm x)

end WMI.Packed.Guard
