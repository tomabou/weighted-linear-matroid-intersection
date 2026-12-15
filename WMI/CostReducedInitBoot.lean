import WMI.CostReducedInitClear

/-! First compact digit uses the already computed ORIGINAL bit index and
old prepared weights. Only O(k+r) compact tables are initialized; no
shape admissibility or initial zero contents are assumed. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Contract WMI.Cold WMI.Cost.Wide WMI.Cost.Trace
noncomputable section

variable {F : Type} [Field F] {b q r n d i : ℕ} {a : Problem F r n} {e : F → Fin q}
variable {s t : State b} {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}

def wipeArgs : List Op :=
  [.mov 150 172,.lit 151 10,.alu .mul 151 151 171,.lit 152 1,.lit 153 0]
def kick : Cmd := .seq (block Reset.pointers) (.seq (block wipeArgs) Clear.code)
def boot : Cmd := .seq kick (.seq (.loop 171 Double.body) Slots.code)
def bootTicks (r k : ℕ) := 96*(k+r)+26*r+48

theorem kick_args {k : ℕ} (h₀ : s.mem (word b 0)=word b r)
    (h₁ : s.mem (word b 1)=word b k) (hi : (s.reg 210).val=i) :
    let t := execute wipeArgs (execute Reset.pointers s)
    Clear.Args t (First.layout r k).wt (10*(k+r)) ∧
      Double.Ready t (First.layout r k) i 0 (k+r) ∧ t.mem=s.mem := by
  let u := execute Reset.pointers s
  let t := execute wipeArgs u
  have hm : u.reg 171=word b (k+r) := by
    change Bin.eval .add (s.mem (word b 1)) (s.mem (word b 0))=_
    rw [h₁,h₀,wAdd]
  have hP : u.reg 209=word b (scratch r k) := by
    change Bin.eval .add (Bin.eval .add (Bin.eval .add (word b 2) (s.mem (word b 1)))
      (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1))))
      (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1)))=_
    rw [h₀,h₁,wMul,wAdd,wAdd,wAdd]
    rfl
  have hW : u.reg 172=word b (First.layout r k).wt := by
    change Bin.eval .add (u.reg 209) (u.reg 171)=_
    rw [hP,hm,wAdd];rfl
  have hF : u.reg 173=word b (First.layout r k).flag := by
    change Bin.eval .add (u.reg 172) (u.reg 171)=_
    rw [hW,hm,wAdd];rfl
  have hK : u.reg 174=word b (First.layout r k).key := by
    change Bin.eval .add (u.reg 173) (u.reg 171)=_
    rw [hF,hm,wAdd];rfl
  have hN : t.reg 151=word b (10*(k+r)) := by
    change Bin.eval .mul (word b 10) (u.reg 171)=_
    rw [hm,wMul]
  exact ⟨⟨hW,hN,rfl,rfl⟩,⟨hm,hW,hF,hK,hP,hi,rfl,rfl,rfl⟩,rfl⟩

theorem init_items (D : Prepared s e a d lab) (ha : a.admissible d)
    (hb : 1<b)
    (hTop : 2*First.top r n d+1<2^b)
    (Z : ∀ x, (First.layout r keep.card).wt≤x → x<Slots.base r keep.card →
      s.mem (word b x)=word b 0) {j : ℕ} (hj : j<keep.card+r) :
    Double.Input s (First.layout r keep.card) (First.top r n d).log2 j (item a d lab j) := by
  let X := (item a d lab j).x
  have hp : X.natAbs≤First.top r n d := First.datum_bound ha.1 ha.2.2.1 _
  have hzero : signedPrefix X ((First.top r n d).log2+1)=0 :=
    prefix_top (hp.trans_lt Nat.lt_log2_self)
  have htwo : 2<2^b := (by decide : 2<2^2).trans_le (Nat.pow_le_pow_right (by decide) hb)
  refine ⟨D.datum_word hj,?_,?_,?_,?_,?_,?_,htwo,htwo⟩
  · change _=Signed.enc b (signedPrefix X ((First.top r n d).log2+1))
    rw [hzero,Signed.enc_zero]
    exact Z _ (by simp only [First.layout];omega) (by simp only [First.layout,Slots.base];omega)
  · change _=word b 0
    exact Z _ (by simp only [First.layout];omega) (by simp only [First.layout,Slots.base];omega)
  · change _=Signed.enc b 0
    rw [Signed.enc_zero]
    exact Z _ (by simp only [First.layout];omega) (by simp only [First.layout,Slots.base];omega)
  · change _=Signed.enc b 0
    rw [Signed.enc_zero]
    exact Z _ (by simp only [First.layout];omega) (by simp only [First.layout,Slots.base];omega)
  · change GX.PairOK false (signedPrefix X ((First.top r n d).log2+1)) ⟨0,1,false⟩ ⟨0,0,false⟩
    rw [hzero]
    exact ⟨by change (0:ℤ)-1≤0-0;omega,by decide⟩
  · change Signed.Fits b (signedPrefix X (First.top r n d).log2)
    have hh := Step.signedPrefix_magnitude X (First.top r n d).log2
    unfold Signed.Fits
    omega

omit [Field F] in
private theorem slots_above_scan {k count j : ℕ} {start : State b}
    (pre : Slots.Prefix start s r k j) (room : Slots.base r k+10*r<2^b) (hc : j+count=r) :
    ∃ t, Exec (.loop 171 Slots.body) s (26*count+1) t ∧
      Slots.Prefix start t r k r ∧
      ∀ z : Word b, Slots.base r k+10*r≤z.val → t.mem z=s.mem z := by
  induction count generalizing s j with
  | zero =>
    have eq : j=r := by omega
    subst j
    exact ⟨s,.stop (by rw [pre.ready.remaining,Nat.sub_self]),pre,fun _ _ => rfl⟩
  | succ C ih =>
    have hj : j<r := by omega
    obtain ⟨e,U⟩ := Slots.one pre room hj
    obtain ⟨t,ht,Z,fr⟩ := ih U (by omega)
    have allow : s.reg 171≠word b 0 := pre.ready.remaining ▸ wNonzero (by omega) (by omega)
    have H : 26*(C+1)+1=1+24+1+(26*C+1) := by omega
    refine ⟨t,H.symm ▸ Exec.more allow e ht,Z,?_⟩
    intro z hz
    rw [fr z hz]
    have wr := Slots.write pre room hj z.val z.isLt
    rw [word_round] at wr
    simpa (disch := omega) only [ite_eq_right] using wr

omit [Field F] in
theorem slots_framed {k : ℕ} (h₀ : s.mem (word b 0)=word b r)
    (h₁ : s.mem (word b 1)=word b k) (room : Slots.base r k+10*r<2^b) :
    ∃ t, Exec Slots.code s (26*r+24) t ∧ Slots.Prefix s t r k r ∧
      ∀ z : Word b, z.val<Slots.base r k ∨ Slots.base r k+10*r≤z.val → t.mem z=s.mem z := by
  obtain ⟨t,H,B,F⟩ := slots_above_scan (Slots.begin_pass h₀ h₁) room (Nat.zero_add r)
  have E : Exec Slots.code s (26*r+24) t := by
    rw [show 26*r+24=23+(26*r+1) by omega]
    exact .seq (block_exec _ _) H
  exact ⟨t,E,B,fun z hz => hz.elim (B.frame z) (F z)⟩

structure Raw (s : State b) (e : F → Fin q) (a : Problem F r n) (d : ℕ)
    (lab : Fin keep.card ≃ Kept keep) : Prop where
  input : Prepared s e a d lab
  ordinary : ∀ j<keep.card+r,
    Double.Output s (First.layout r keep.card) (First.top r n d).log2 j (item a d lab j)
  slots : ∀ j<r, Slots.Slot s r keep.card j
  tape : Adjust.Tape s (First.layout r keep.card).key
    (Double.endpoints (item a d lab) 0 (keep.card+r) ++ Slots.endpoints r)

theorem execution (D : Prepared s e a d lab) (ha : a.admissible d)
    (room : Slots.base r keep.card+10*r<2^b) (hb : 1<b)
    (hTop : 2*First.top r n d+1<2^b) (hi : (s.reg 210).val=(First.top r n d).log2) :
    ∃ t, Exec boot s (bootTicks r keep.card) t ∧ Raw t e a d lab ∧
      (∀ z : Word b, z.val<scratch r keep.card+keep.card+r ∨
        Slots.base r keep.card+10*r≤z.val → t.mem z=s.mem z) ∧
      (t.reg 190=s.reg 190 ∧ t.reg 191=s.reg 191 ∧ t.reg 192=s.reg 192) := by
  let i := (First.top r n d).log2
  let u := execute wipeArgs (execute Reset.pointers s)
  have hi' : i<b := by
    apply (Nat.log2_lt (by unfold First.top goalBound; positivity : First.top r n d≠0)).mpr
    omega
  obtain ⟨C,U,um⟩ := kick_args D.h₀ D.h₁ hi
  have endEq : (First.layout r keep.card).wt+10*(keep.card+r)=Slots.base r keep.card := by simp only [First.layout,Slots.base];omega
  have inside : scratch r keep.card+keep.card+r<2^b := by unfold Slots.base at room;omega
  obtain ⟨v,hv,Fv,zero⟩ := Clear.exec C (by rw [←endEq] at room;omega)
    (by rw [endEq];omega)
  have vs (z : Reg) (h : 153<z.val) : v.reg z=u.reg z := Rows.saved hv z (Clear.saved z h)
  have W : Double.Ready v (First.layout r keep.card) i 0 (keep.card+r) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact (vs 171 (by decide)).trans U.remaining
    · exact (vs 172 (by decide)).trans U.weight
    · exact (vs 173 (by decide)).trans U.flag
    · exact (vs 174 (by decide)).trans U.key
    · exact (vs 209 (by decide)).trans U.objective
    · rw [vs 210 (by decide)];exact U.bit
    · exact (vs 175 (by decide)).trans U.one
    · exact (vs 176 (by decide)).trans U.four
    · exact (vs 177 (by decide)).trans U.zero
  have F (z : Word b) (h : z.val<(First.layout r keep.card).wt ∨ Slots.base r keep.card≤z.val) : v.mem z=s.mem z :=
    (Fv z (by rwa [endEq])).trans (congrFun um z)
  have V : Prepared v e a d lab :=
    D.frame inside (fun z h => F z (.inl (by simp only [First.layout];omega)))
  have Z (x : ℕ) (hlo : (First.layout r keep.card).wt≤x) (hhi : x<Slots.base r keep.card) : v.mem (word b x)=word b 0 := by
    have hlen : x-(First.layout r keep.card).wt<10*(keep.card+r) := by omega
    have eq : (First.layout r keep.card).wt+(x-(First.layout r keep.card).wt)=x := by omega
    rw [←eq]
    exact zero _ hlen
  have pref : Double.Prefix v v (First.layout r keep.card) (item a d lab) i 0 (keep.card+r) :=
    ⟨W,fun _ h => False.elim (Nat.not_lt_zero _ h),fun j _ hj => init_items V ha hb hTop Z hj,
      fun _ _ _ _ => rfl⟩
  obtain ⟨w,hw,Y⟩ := Double.scan pref (Reset.room room) hb hi' (Nat.zero_add _)
  have WF (z : Word b) (h : z.val<(First.layout r keep.card).wt ∨ Slots.base r keep.card≤z.val) : w.mem z=s.mem z :=
    (Reset.after Y z h).trans (F z h)
  have WI : Prepared w e a d lab :=
    D.frame inside (fun z h => WF z (.inl (by simp only [First.layout];omega)))
  obtain ⟨t,ht,B,FB⟩ := slots_framed WI.h₀ WI.h₁ room
  have tmem (z : Word b) (h : z.val<(First.layout r keep.card).wt ∨ Slots.base r keep.card+10*r≤z.val) :
      t.mem z=s.mem z := by
    have hF : z.val<Slots.base r keep.card ∨ Slots.base r keep.card+10*r≤z.val := by
      simp only [First.layout,Slots.base] at *;omega
    exact (FB z hF).trans (WF z (by omega))
  have keepOrd (j : ℕ) (hj : j<keep.card+r) : Double.Output t (First.layout r keep.card) i j (item a d lab j) := by
    have Vj := Y.done j hj
    have hold (z : ℕ) (hz : z<Slots.base r keep.card) : t.mem (word b z)=w.mem (word b z) :=
      FB _ (.inl (by rw [word_exact (by omega)];exact hz))
    refine ⟨?_,?_,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,Vj.valid,Vj.fitW⟩
    all_goals
      rw [hold _ (by simp only [First.layout,Slots.base];omega)]
    · exact Vj.weight
    · exact Vj.matched
    · exact Vj.left.price
    · exact Vj.left.priority
    · exact Vj.left.distance
    · exact Vj.left.edited
    · exact Vj.right.price
    · exact Vj.right.priority
    · exact Vj.right.distance
    · exact Vj.right.edited
  have E : Exec boot s _ t := .seq (.seq (block_exec _ _) (.seq (block_exec _ _) hv)) (.seq hw ht)
  have E' : Exec boot s (bootTicks r keep.card) t := by
    have aa : Reset.pointers.length=17 := rfl
    have bb : wipeArgs.length=5 := rfl
    rw [aa,bb] at E
    convert E using 1
    unfold bootTicks
    omega
  have tape := Double.tape keepOrd (Nat.zero_add (keep.card+r))
  have eqT : (First.layout r keep.card).key+8*0+4*(Double.endpoints (item a d lab) 0 (keep.card+r)).length =
      Slots.base r keep.card+8*0 := by
    rw [Double.endpoints_length]
    simp only [First.layout,Slots.base]
    omega
  have tape2 := Slots.tape B.done (Nat.zero_add r)
  have tapeFull := Slots.append_tape tape (eqT.symm ▸ tape2)
  refine ⟨t,E',⟨D.frame inside (fun z hz => tmem z (.inl (by simp only [First.layout];omega))),
    keepOrd,B.done,tapeFull⟩,fun z hz => tmem z (by simp only [First.layout] at *;omega),?_⟩
  exact ⟨Rows.saved E' 190 (by decide),Rows.saved E' 191 (by decide),Rows.saved E' 192 (by decide)⟩

end
end WMI.Cost.WideOuter.Reduced

