import WMI.PivotReverseBroadcast
import WMI.PivotPlaneTerm

/-! Gather a selected column of V as one broadcast row of Vᵀ. -/
namespace WMI.PivotCache.ReverseTerms
open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {F : Type} {b q p d stride n : ℕ} {s t : State b}
  {i : Fin b} {e : F ≃ Fin q} {f : ℕ → F}

def start : List Op := [.mov 150 160,.mov 152 162]
def bump : List Op := [.alu .add 160 160 161,.alu .sub 157 157 154]
def term := Cmd.seq (block start) (.seq ReverseBroadcast.code (block bump))
def code := Cmd.loop 157 term
def ticks (q n : ℕ) := 1+n*(7+10*q)

structure Ready (s : State b) (p d stride q n : ℕ) (i : Fin b) : Prop where
  src : s.reg 160=word b p
  dst : s.reg 151=word b d
  step : s.reg 161=word b stride
  alphabet : s.reg 162=word b q
  left : s.reg 157=word b n
  lane : s.reg 153=word b i.val
  one : s.reg 154=word b 1
  zero : s.reg 155=word b 0

theorem saves (z : Reg) (h : z.val<150 ∨ 160<z.val) :
    Rows.saves z code=true := by
  have ne (r : Reg) (hr : 150≤r.val ∧ r.val≤160) : z≠r := by intro eq;subst z;omega
  simp [code,term,start,bump,block,Rows.saves,Rows.silent,
    ReverseBroadcast.saves z (by omega) (ne 156 (by decide)),
    ne 150 (by decide),ne 152 (by decide),ne 157 (by decide),ne 160 (by decide)]

def Source (e : F ≃ Fin q) (s : State b) (p stride n : ℕ) (i : Fin b) (f : ℕ→F) : Prop :=
  ∀ j<n, Enc (Image.codec e) s (word b (p+j*stride)) i (f j)

def Result (e : F ≃ Fin q) (s : State b) (d n : ℕ) (f : ℕ→F) : Prop :=
  ∀ j<n, ∀ l : Fin b, Enc (Image.codec e) s (word b (d+j*q)) l (f j)

theorem exec (A : Ready s p d stride q n i) (hq : q<2^b) (hn : n<2^b)
    (hi : ∀ j<n, p+j*stride+q≤d) (hf : d+n*q≤2^b)
    (V : Source e s p stride n i f) :
    ∃ t, Exec code s (ticks q n) t ∧ Ready t (p+n*stride) (d+n*q) stride q 0 i ∧
      Gather.Outside s t d (n*q) ∧ Result e t d n f := by
  induction n generalizing s p d f with
  | zero =>
    exact ⟨s,by simpa only [code,ticks,Nat.zero_mul,Nat.add_zero] using (Exec.stop (c:=term) A.left),by simpa using A,fun _ _=>rfl,fun j hj=>False.elim (Nat.not_lt_zero _ hj)⟩
  | succ n ih =>
    let w := execute start s
    have W : ReverseBroadcast.Ready w p d q i := ⟨A.src,A.dst,A.alphabet,A.lane,A.one,A.zero⟩
    have src0 : Enc (Image.codec e) w (word b p) i (f 0) := by
      change Enc (Image.codec e) s (word b p) i (f 0)
      simpa only [Nat.zero_mul,Nat.add_zero] using V 0 (by omega)
    have hl : p+q≤d := by simpa only [Nat.zero_mul,Nat.add_zero] using hi 0 (by omega)
    have hb : d+n*q+q≤2^b := by simpa only [Nat.succ_mul,Nat.add_assoc] using hf
    obtain ⟨u,run,B,fr,new⟩ := ReverseBroadcast.cell_exec W hq hl (by omega) src0
    let v := execute bump u
    have keep (z : Reg) (h : z.val<150 ∨ 152<z.val) (h' : z≠156) : u.reg z=w.reg z :=
      Rows.saved run z (ReverseBroadcast.saves z h h')
    have Q : Ready v (p+stride) (d+q) stride q n i := by
      refine ⟨?_,B.dst,(keep 161 (by decide) (by decide)).trans A.step,
        (keep 162 (by decide) (by decide)).trans A.alphabet,?_,B.lane,B.one,B.zero⟩
      · change Bin.eval .add (u.reg 160) (u.reg 161)=_
        rw [keep 160 (by decide) (by decide),keep 161 (by decide) (by decide)]
        change Bin.eval .add (s.reg 160) (s.reg 161)=_
        rw [A.src,A.step,wAdd]
      · change Bin.eval .sub (u.reg 157) (u.reg 154)=_
        rw [keep 157 (by decide) (by decide),B.one]
        change Bin.eval .sub (s.reg 157) (word b 1)=_
        rw [A.left,wSub hn (by omega)]
        rfl
    have nextLow : ∀ j<n, p+stride+j*stride+q≤d := by
      intro j hj
      have p := hi (j+1) (by omega)
      rw [Nat.succ_mul] at p
      omega
    have V' : Source e v (p+stride) stride n i (fun j => f (j+1)) := by
      intro j hj
      have ph : p+stride+j*stride+q≤d := nextLow j hj
      have he : p+stride+j*stride=p+(j+1)*stride := by rw [Nat.succ_mul];omega
      apply PlaneTerm.enc_keep e (by omega) ?_ (by rw [he]; exact V (j+1) (by omega))
      intro a hlo hhi
      exact fr a (Or.inl (by omega))
    obtain ⟨t,rest,done,more,data⟩ := ih Q (by omega)
      (fun j hj=> (nextLow j hj).trans (Nat.le_add_right _ _)) (by omega) V'
    have full : Exec code s (ticks q (n+1)) t := by
      rw [show ticks q (n+1)=1+(start.length+((1+10*q)+bump.length))+1+ticks q n by
        simp only [ticks,start,bump,List.length_cons,List.length_nil]; ring]
      exact .more (A.left ▸ wNonzero hn (by omega))
        (.seq (block_exec _ _) (.seq run (block_exec _ _))) rest
    refine ⟨t,full,?_,?_,?_⟩
    · rw [Nat.succ_mul n stride,Nat.succ_mul n q,
        show p+(n*stride+stride)=p+stride+n*stride by omega,
        show d+(n*q+q)=d+q+n*q by omega]
      exact done
    · intro a ha
      change a.val<d ∨ d+(n+1)*q≤a.val at ha
      rw [Nat.succ_mul] at ha
      exact (more a (by omega)).trans (fr a (by omega))
    · intro j hj l
      cases j with
      | zero =>
        simp only [Nat.zero_mul,Nat.add_zero]
        apply PlaneTerm.enc_keep e (by omega) ?_ (new l)
        intro a _ hhi; exact more a (Or.inl hhi)
      | succ j =>
        rw [Nat.succ_mul,show d+(j*q+q)=d+q+j*q by omega]
        exact data j (by omega) l

end WMI.PivotCache.ReverseTerms
