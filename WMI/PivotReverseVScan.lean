import WMI.PivotReverseVCell

namespace WMI.PivotCache.ReverseV
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
variable {b q r n H p d ds i k u v : ℕ} {s t : State b}

theorem quotient_word {a H : ℕ} (ha : a<2^b) (hb : 2^H≤b) :
    Bin.eval .shr (word b a) (word b H)=word b (a/(2^H)) := by
  have hd := (Nat.lt_two_pow_self (n:=H)).trans_le hb
  rw [Bin.eval,word_exact (hd.trans Nat.lt_two_pow_self),word_exact ha,ite_eq_left hd,Nat.shiftRight_eq_div_pow]

theorem remain_word {a H : ℕ} (ha : a<2^b) (hb : 2^H≤b) :
    Bin.eval .band (word b a) (word b (2^H-1))=word b (a%(2^H)) := by
  have f : 2^H-1<2^b := (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos H) (by decide)) hb).trans Nat.lt_two_pow_self
  rw [Bin.eval,word_exact ha,word_exact f,Nat.and_two_pow_sub_one_eq_mod]

structure Cursor (s : State b) (p d ds i n q H bit : ℕ) : Prop where
  src : s.reg 120=word b p
  dest : s.reg 121=word b d
  stride : s.reg 122=word b ds
  depth : s.reg 123=word b H
  mask : s.reg 124=word b (2^H-1)
  current : s.reg 125=word b i
  left : s.reg 126=word b n
  planes : s.reg 127=word b q
  lane : s.reg 118=word b bit
  one : s.reg 119=word b 1

structure ScanRoom (b q p d ds i n H : ℕ) : Prop where
  lanes : 2^H≤b
  cursor : i+n<2^b
  stride : q≤ds
  out : d+n*ds≤2^b
  source : ∀ j<n, p+((i+j)/(2^H))*q+q≤d

def beforeRow : List Op :=
  [.alu .shr 108 125 123,.alu .mul 108 108 127,.alu .add 108 120 108,.mov 109 121,
    .alu .band 116 125 124]
def afterRow : List Op :=
  [.alu .add 121 121 122,.alu .add 125 125 119,.alu .sub 126 126 119]

def scanCode (q : ℕ) := Cmd.loop 126
  (.seq (block beforeRow) (.seq (planeCode 0 q) (block afterRow)))

def ScanEffect (s t : State b) (p d ds i n q H c : ℕ) :=
  ∀ j<n, ∀ z<q,
    t.mem (word b (d+j*ds+z))=changeBit (s.mem (word b (d+j*ds+z)))
      (s.mem (word b (p+((i+j)/(2^H))*q+z))) ((i+j)%(2^H)) c

private theorem bump (d ds j : ℕ) : d+(j+1)*ds=d+ds+j*ds := by rw [Nat.succ_mul];omega

theorem scan (A : Cursor s p d ds i n q H k) (R : ScanRoom b q p d ds i n H) :
    ∃ t, Exec (scanCode q) s (1+(12*q+10)*n) t ∧
      ScanEffect s t p d ds i n q H k ∧ Gather.RectFrame s t d ds n q := by
  induction n generalizing s d i with
  | zero =>
    exact ⟨s,.stop A.left,fun j h => False.elim (Nat.not_lt_zero j h),fun _ _ => rfl⟩
  | succ n ih =>
    let a := execute beforeRow s
    have hi : i<2^b := (Nat.le_add_right _ _).trans_lt R.cursor
    have R₀ := R.source 0 (by omega)
    simp only [Nat.add_zero] at R₀
    let p₀ := p+(i/(2^H))*q
    have pFit : p₀+q≤2^b := by unfold p₀;have := R.out;omega
    have dFit : d+q≤2^b := by have h := R.out;rw [Nat.succ_mul] at h;have := R.stride;omega
    have J : Args a p₀ d (i%(2^H)) k := by
      refine ⟨?_,A.dest,?_,A.lane,A.one⟩
      · change Bin.eval .add (s.reg 120) (Bin.eval .mul (Bin.eval .shr (s.reg 125) (s.reg 123)) (s.reg 127))=_
        rw [A.src,A.current,A.depth,A.planes,quotient_word hi R.lanes,wMul,wAdd]
      · change Bin.eval .band (s.reg 125) (s.reg 124)=_
        rw [A.current,A.mask,remain_word hi R.lanes]
    obtain ⟨u,ex,ef,fr⟩ := planes J (j:=0) (q:=q) (by simpa using pFit) (by simpa using dFit)
      (Or.inl (by simpa [p₀] using R₀))
    let v := execute afterRow u
    have kept (j : Reg) (hj : 118≤j.val) : u.reg j=s.reg j := by
      rw [Rows.saved ex _ (plane_saves _ _ _ (Or.inr (Or.inr hj)))]
      change (execute beforeRow s).reg j=s.reg j
      have ne (x : Reg) (hx : x.val<118) : j≠x := by intro eq;subst x;omega
      simp [beforeRow,execute_cons,Op.exec,ne 108 (by decide),ne 109 (by decide),ne 116 (by decide)]
    have cFit : n+1<2^b := (Nat.le_add_left _ _).trans_lt R.cursor
    have T : Cursor v p (d+ds) ds (i+1) n q H k := by
      refine ⟨(kept 120 (by decide)).trans A.src,?_,(kept 122 (by decide)).trans A.stride,
        (kept 123 (by decide)).trans A.depth,(kept 124 (by decide)).trans A.mask,?_,?_,
        (kept 127 (by decide)).trans A.planes,(kept 118 (by decide)).trans A.lane,(kept 119 (by decide)).trans A.one⟩
      · change Bin.eval .add (u.reg 121) (u.reg 122)=_
        rw [kept 121 (by decide),kept 122 (by decide),A.dest,A.stride,wAdd]
      · change Bin.eval .add (u.reg 125) (u.reg 119)=_
        rw [kept 125 (by decide),kept 119 (by decide),A.current,A.one,wAdd]
      · change Bin.eval .sub (u.reg 126) (u.reg 119)=_
        rw [kept 126 (by decide),kept 119 (by decide),A.left,A.one,wSub cFit (by omega)]
        rfl
    have S : ScanRoom b q p (d+ds) ds (i+1) n H := by
      refine ⟨R.lanes,by have := R.cursor;omega,R.stride,?_,?_⟩
      · have h := R.out
        rw [Nat.succ_mul] at h
        omega
      · intro j hj
        have g := R.source (j+1) (by omega)
        rw [show i+1+j=i+(j+1) by omega]
        exact g.trans (Nat.le_add_right _ _)
    obtain ⟨t,tr,tf,tm⟩ := ih T S
    have vm : v.mem=u.mem := rfl
    have am : a.mem=s.mem := rfl
    have first (z : Word b) (hz : z.val<d ∨ d+q≤z.val) : v.mem z=s.mem z :=
      (congrFun vm z).trans ((fr z (by omega)).trans (congrFun am z))
    have step : Exec (scanCode q) s (1+(12*q+10)*(n+1)) t := by
      rw [show 1+(12*q+10)*(n+1)=1+(5+(12*q+3))+1+(1+(12*q+10)*n) by ring]
      exact .more (A.left ▸ wNonzero cFit (by omega)) (.seq (block_exec _ _) (.seq ex (block_exec _ _))) tr
    refine ⟨t,step,?_,?_⟩
    · intro j hj z hz
      by_cases j0 : j=0
      · subst j
        simp only [Nat.zero_mul,Nat.add_zero]
        have h := ef z (by omega) (by omega)
        have slot := word_exact (b:=b) (show d+z<2^b by omega)
        rw [tm _ (fun j _ => Or.inl (by rw [slot];have := R.stride;omega)),vm,h,am]
      · have jn : j-1<n := by omega
        have slide : d+j*ds=d+ds+(j-1)*ds:= by nth_rw 1 [show j=(j-1)+1 by omega];exact bump d ds (j-1)
        rw [slide,tf (j-1) jn z hz,← slide,show i+1+(j-1)=i+j by omega]
        have hd : d+j*ds+z<2^b := by
          have h := Nat.mul_le_mul_right ds (Nat.succ_le_of_lt hj)
          rw [Nat.succ_mul] at h
          have := R.out;have := R.stride;omega
        have hs : p+((i+j)/(2^H))*q+z<2^b := by
          have := R.source j hj;have := R.out;omega
        have h := Nat.mul_le_mul_right ds (show 1≤j by omega)
        rw [Nat.one_mul] at h
        rw [first _ (Or.inr (by rw [word_exact hd];have := R.stride;omega)),
          first _ (Or.inl (by rw [word_exact hs];have := R.source j hj;omega))]
    · intro a ha
      have h := ha 0 (by omega)
      simp only [Nat.zero_mul,Nat.add_zero] at h
      exact (tm a (fun j hj => by simpa only [bump] using ha (j+1) (by omega))).trans (first a h)

def prep (q : ℕ) : List Op :=
  [.lit 119 1,.lit 127 q,.lit 125 0,.alu .sub 124 252 119,
    .alu .band 118 128 124,.alu .shr 128 128 123,.alu .mul 128 128 127,
    .alu .add 121 121 128]

def code (q : ℕ) := Cmd.seq (block (prep q)) (scanCode q)

structure Port (s : State b) (p d ds n k H : ℕ) : Prop where
  src : s.reg 120=word b p
  dest : s.reg 121=word b d
  stride : s.reg 122=word b ds
  depth : s.reg 123=word b H
  count : s.reg 126=word b n
  kSlot : s.reg 128=word b k
  lanes : s.reg 252=word b (2^H)

def ticks (q n : ℕ) := 9+(12*q+10)*n

theorem packed (A : Port s p d ds n k H) (hK : k<2^b)
    (R : ScanRoom b q p (d+(k/(2^H))*q) ds 0 n H) :
    ∃ t, Exec (code q) s (ticks q n) t ∧
      ScanEffect s t p (d+(k/(2^H))*q) ds 0 n q H (k%(2^H)) ∧
      Gather.RectFrame s t (d+(k/(2^H))*q) ds n q := by
  let v := execute (prep q) s
  have lg : 2^H<2^b := R.lanes.trans_lt Nat.lt_two_pow_self
  have lo : v.reg 124=word b (2^H-1) := by
    change Bin.eval .sub (s.reg 252) (word b 1)=_
    rw [A.lanes,wSub lg (Nat.two_pow_pos _)]
  have bit : v.reg 118=word b (k%(2^H)) := by
    change Bin.eval .band (s.reg 128) (v.reg 124)=_
    rw [A.kSlot,lo,remain_word hK R.lanes]
  have ds' : v.reg 121=word b (d+(k/(2^H))*q) := by
    change Bin.eval .add (s.reg 121)
      (Bin.eval .mul (Bin.eval .shr (s.reg 128) (s.reg 123)) (word b q))=_
    rw [A.dest,A.kSlot,A.depth,quotient_word hK R.lanes,wMul,wAdd]
  obtain ⟨t,E,O,F⟩ := scan (show Cursor v p (d+(k/(2^H))*q) ds 0 n q H (k%(2^H)) from
    ⟨A.src,ds',A.stride,A.depth,lo,rfl,A.count,rfl,bit,rfl⟩) R
  refine ⟨t,?_,O,F⟩
  rw [show ticks q n=8+(1+(12*q+10)*n) by unfold ticks;omega]
  exact .seq (block_exec _ _) E

end WMI.PivotCache.ReverseV
