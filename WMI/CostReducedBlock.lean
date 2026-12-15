import WMI.CostReducedCopy

/-! Native transposition of the retained paired field codes from gathered
records into compact row-major dictionaries. Prepared objective fields are
not touched here. -/
namespace WMI.Cost.WideOuter.ReducedBlock
open WMI.RAM WMI.Packed WMI.Packed.Walk
open WMI.Cost.Merge (Frame)
variable {b : ℕ} {s : State b}

def left : List Op := [.mov 150 141,.mov 151 142,.mov 152 146,.mov 153 145,.mov 155 147]
def right : List Op :=
  [.alu .add 150 141 147,.mov 151 143,.mov 152 146,.mov 153 145,.mov 155 147]
def next : List Op :=
  [.alu .add 141 141 148,.alu .add 142 142 145,.alu .add 143 143 145,.alu .sub 144 144 147]
def one : Cmd := .seq (block left) (.seq ReducedCopy.code
  (.seq (block right) (.seq ReducedCopy.code (block next))))
def code : Cmd := .loop 144 one

structure Args (s : State b) (src lo hi h k stride : ℕ) : Prop where
  src : s.reg 141=word b src
  low : s.reg 142=word b lo
  high : s.reg 143=word b hi
  count : s.reg 144=word b h
  cols : s.reg 145=word b k
  stride : s.reg 146=word b stride
  one : s.reg 147=word b 1
  two : s.reg 148=word b 2

structure Room (b src lo hi h k stride : ℕ) : Prop where
  srcFit : ∀ i<h, ∀ j<k, src+2*i+j*stride+1<2^b
  hiFit : hi+h*k≤2^b
  source : hi+h*k≤src
  disjoint : lo+h*k≤hi
  hFit : h<2^b
  kFit : k<2^b
  stride : 0<stride

def BothFrame (s t : State b) (lo hi size : ℕ) :=
  ∀ a : Word b, (a.val<lo ∨ lo+size≤a.val) →
    (a.val<hi ∨ hi+size≤a.val) → t.mem a=s.mem a

theorem copy_saved (z : Reg) (hz : z.val<150 ∨ 155<z.val) :
    Rows.saves z ReducedCopy.code=true := by
  have hn (r : Reg) (hr : 150≤r.val ∧ r.val≤155) : z≠r := by intro e;rw [e] at hz;omega
  simp [ReducedCopy.code,ReducedCopy.body,block,Rows.saves,Rows.silent,
    hn 150 (by decide),hn 151 (by decide),hn 153 (by decide),hn 154 (by decide)]

theorem one_exec {src lo hi h k stride : ℕ}
    (A : Args s src lo hi (h+1) k stride) (R : Room b src lo hi (h+1) k stride) :
    ∃ t, Exec one s (16+14*k) t ∧ Args t (src+2) (lo+k) (hi+k) h k stride ∧
      BothFrame s t lo hi k ∧
      ∀ j<k, t.mem (word b (lo+j))=s.mem (word b (src+j*stride)) ∧
        t.mem (word b (hi+j))=s.mem (word b (src+j*stride+1)) := by
  have hf := R.hiFit
  have hs := R.source
  have hsep := R.disjoint
  simp only [Nat.succ_mul] at hf hs hsep
  let a := execute left s
  have AL : ReducedCopy.Args a src lo stride k :=
    ⟨A.src,A.low,A.stride,A.cols,A.one⟩
  have RL : ReducedCopy.Room b src lo stride k := by
    refine ⟨?_,by omega,R.kFit,R.stride,fun j _ => .inr (by have := Nat.zero_le (j*stride);omega)⟩
    intro j hj
    have HH := R.srcFit 0 (by omega) j hj
    simp only [Nat.mul_zero,Nat.add_zero] at HH
    omega
  obtain ⟨u,L,LF,_,LX⟩ := ReducedCopy.copy AL RL
  have uR (z : Reg) (h : z.val≤148) : u.reg z=s.reg z := by
    rw [Rows.saved L z (copy_saved z (.inl (by omega)))]
    have ne (r : Reg) (hr : 150≤r.val) : z≠r := by intro e;rw [e] at h;omega
    simp [a,left,Op.exec,State.put,ne 150 (by decide),ne 151 (by decide),
      ne 152 (by decide),ne 153 (by decide),ne 155 (by decide)]
  let v := execute right u
  have AR : ReducedCopy.Args v (src+1) hi stride k := by
    refine ⟨?_,(uR _ (by decide)).trans A.high,(uR _ (by decide)).trans A.stride,
      (uR _ (by decide)).trans A.cols,(uR _ (by decide)).trans A.one⟩
    change Bin.eval .add (u.reg 141) (u.reg 147)=_
    rw [uR _ (by decide),uR _ (by decide),A.src,A.one,wAdd]
  have RR : ReducedCopy.Room b (src+1) hi stride k := by
    refine ⟨?_,by omega,R.kFit,R.stride,fun j _ => .inr (by have := Nat.zero_le (j*stride);omega)⟩
    intro j hj
    have HH := R.srcFit 0 (by omega) j hj
    simpa [Nat.add_assoc,Nat.add_comm 1] using HH
  obtain ⟨w,E,RF,_,RX⟩ := ReducedCopy.copy AR RR
  have wR (z : Reg) (h : z.val≤148) : w.reg z=s.reg z := by
    rw [Rows.saved E z (copy_saved z (.inl (by omega)))]
    have ne (r : Reg) (hr : 150≤r.val) : z≠r := by intro e;rw [e] at h;omega
    rw [show v.reg z=u.reg z by simp [v,right,Op.exec,State.put,ne 150 (by decide),
      ne 151 (by decide),ne 152 (by decide),ne 153 (by decide),ne 155 (by decide)]]
    exact uR z h
  let t := execute next w
  have T : Args t (src+2) (lo+k) (hi+k) h k stride := by
    refine ⟨?_,?_,?_,?_,(wR _ (by decide)).trans A.cols,(wR _ (by decide)).trans A.stride,
      (wR _ (by decide)).trans A.one,(wR _ (by decide)).trans A.two⟩
    · change Bin.eval .add (w.reg 141) (w.reg 148)=_
      rw [wR _ (by decide),wR _ (by decide),A.src,A.two,wAdd]
    · change Bin.eval .add (w.reg 142) (w.reg 145)=_
      rw [wR _ (by decide),wR _ (by decide),A.low,A.cols,wAdd]
    · change Bin.eval .add (w.reg 143) (w.reg 145)=_
      rw [wR _ (by decide),wR _ (by decide),A.high,A.cols,wAdd]
    · change Bin.eval .sub (w.reg 144) (w.reg 147)=_
      rw [wR _ (by decide),wR _ (by decide),A.count,A.one,wSub R.hFit (by omega)]
      rfl
  have tm : t.mem=w.mem := rfl
  have vm : v.mem=u.mem := rfl
  have am : a.mem=s.mem := rfl
  refine ⟨t,?_,T,?_,?_⟩
  · have E' : Exec one s (left.length+((1+7*k)+(right.length+((1+7*k)+next.length)))) t :=
      .seq (block_exec _ _) (.seq L (.seq (block_exec _ _) (.seq E (block_exec _ _))))
    rw [show left.length=5 from rfl,show right.length=5 from rfl,show next.length=4 from rfl,
        show 5+((1+7*k)+(5+((1+7*k)+4)))=16+14*k by omega] at E'
    exact E'
  · intro a hl hh
    rw [tm,RF a hh,vm,LF a hl,am]
  · intro j hj
    refine ⟨?_,?_⟩
    · rw [tm,RF _ (.inl (by rw [word_exact (by omega)];omega)),vm,LX j hj,am]
    · have hh := R.srcFit 0 (by omega) j hj
      simp only [Nat.mul_zero,Nat.add_zero] at hh
      rw [tm,RX j hj,vm,LF _ (.inr (by rw [word_exact (by omega)];omega)),am]
      congr 1
      apply Fin.ext
      simp only [word_val]
      congr 1
      omega

theorem run {src lo hi h k stride : ℕ}
    (A : Args s src lo hi h k stride) (R : Room b src lo hi h k stride) :
    ∃ t, Exec code s (1+h*(18+14*k)) t ∧ BothFrame s t lo hi (h*k) ∧
      ∀ i<h, ∀ j<k,
        t.mem (word b (lo+i*k+j))=s.mem (word b (src+2*i+j*stride)) ∧
        t.mem (word b (hi+i*k+j))=s.mem (word b (src+2*i+j*stride+1)) := by
  induction h generalizing s src lo hi with
  | zero =>
    exact ⟨s,by simpa only [code,Nat.zero_mul,Nat.add_zero] using (Exec.stop A.count : Exec code s 1 s),fun _ _ _ =>rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ h ih =>
    obtain ⟨u,hu,hA,hF,hO⟩ := one_exec A R
    have hfit := R.hiFit
    have hs := R.source
    have hd := R.disjoint
    have hh := R.hFit
    simp only [Nat.succ_mul] at hfit hs hd
    have lr (i : ℕ) : lo+(i+1)*k=lo+k+i*k := by rw [Nat.add_mul,Nat.one_mul];omega
    have rr (i : ℕ) : hi+(i+1)*k=hi+k+i*k := by rw [Nat.add_mul,Nat.one_mul];omega
    have ir (i : ℕ) : src+2*(i+1)=src+2+2*i := by rw [Nat.mul_add,Nat.mul_one];omega
    have Rn : Room b (src+2) (lo+k) (hi+k) h k stride := by
      refine ⟨?_,by omega,by omega,by omega,by omega,R.kFit,R.stride⟩
      intro i hi j hj
      rw [←ir]
      exact R.srcFit (i+1) (by omega) j hj
    obtain ⟨t,ht,hT,vals⟩ := ih hA Rn
    have he : Exec code s (1+(h+1)*(18+14*k)) t := by
      rw [show 1+(h+1)*(18+14*k)=1+(16+14*k)+1+(1+h*(18+14*k)) by rw [Nat.succ_mul]; omega]
      exact .more (A.count ▸ wNonzero hh (by omega)) hu ht
    refine ⟨t,he,?_,?_⟩
    · intro a ha hb
      simp only [Nat.succ_mul] at ha hb
      exact (hT a (by omega) (by omega)).trans (hF a (by omega) (by omega))
    · intro i hi₀ j hj
      cases i with
      | zero =>
        simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
        rw [hT _ (.inl (by rw [word_exact (by omega)];omega))
          (.inl (by rw [word_exact (by omega)];omega)),
          hT _ (.inr (by rw [word_exact (by omega)];omega))
            (.inl (by rw [word_exact (by omega)];omega))]
        exact hO _ hj
      | succ i =>
        rw [lr,rr,ir]
        obtain ⟨hL,hR⟩ := vals i (by omega) j hj
        rw [hL,hR]
        have srcfit := R.srcFit (i+1) hi₀ j hj
        rw [ir] at srcfit
        have hs₁ : hi+k≤src+2+2*i+j*stride := by omega
        have hs₂ : lo+k≤src+2+2*i+j*stride := by omega
        rw [hF _ (.inr (by rw [word_exact (by omega)];omega))
          (.inr (by rw [word_exact (by omega)];omega)),
          hF _ (.inr (by rw [word_exact srcfit];omega))
            (.inr (by rw [word_exact srcfit];omega))]
        exact ⟨rfl,rfl⟩

theorem saves (z : Reg) (hz : z.val<141 ∨ 155<z.val) : Rows.saves z code=true := by
  have hn (r : Reg) (hr : 141≤r.val ∧ r.val≤155) : z≠r := by intro E;rw [E] at hz;omega
  simp [code,one,left,right,next,block,Rows.saves,Rows.silent,copy_saved z (by omega),
    hn 141 (by decide),hn 142 (by decide),hn 143 (by decide),hn 144 (by decide),
    hn 150 (by decide),hn 151 (by decide),hn 152 (by decide),hn 153 (by decide),hn 155 (by decide)]

theorem stride_saves : Rows.saves (146 : Reg) code = true := by decide

end WMI.Cost.WideOuter.ReducedBlock
