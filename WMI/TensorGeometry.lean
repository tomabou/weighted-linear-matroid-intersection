import WMI.TensorInput
import WMI.CostRadixSort

/-! Runtime geometry for the wide-branch tensor constructor. -/
namespace WMI.TensorPrune.Setup
open WMI.RAM WMI.Packed WMI.Packed.Walk

variable {b : ℕ}

def trySquare : List Op :=
  [.alu .add 244 237 246,.alu .mul 245 244 244,.alu .lt 243 236 245]

def tryStep : Cmd :=
  .seq (block trySquare) (.branch 243 (.op (.lit 239 0)) (.op (.mov 237 244)))

def root : Cmd :=
  .seq (block [.lit 237 0,.lit 239 1,.lit 246 1]) (.loop 239 tryStep)

structure Root (s : State b) (r guess : ℕ) : Prop where
  rank : s.reg 236 = word b r
  pos : s.reg 237 = word b guess
  flag : s.reg 239 = word b 1
  one : s.reg 246 = word b 1

theorem root_loop {r n : ℕ} {s : State b} (h : Root s r (r.sqrt-n))
    (hn : n≤r.sqrt) (hFit : (r+1)*(r+1)<2^b) :
    ∃ t, Exec (.loop 239 tryStep) s (7*n+9) t ∧
      t.reg 237 = word b r.sqrt ∧ t.mem=s.mem ∧
      (∀ z : Reg, z.val < 237 ∨ (237<z.val ∧ z.val<239) ∨
        (239<z.val ∧ z.val<243) ∨ 245<z.val → t.reg z = s.reg z) := by
  have hr := Nat.sqrt_le_self r
  have hpow : 1<2^b := by nlinarith
  induction n generalizing s with
  | zero =>
    let u := execute trySquare s
    have hs : r<(r.sqrt+1)*(r.sqrt+1) := Nat.lt_succ_sqrt _
    have hsq : (r.sqrt+1)*(r.sqrt+1)<2^b :=
      lt_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) hFit
    have hu : u.reg 243 = word b 1 := by
      change Bin.eval .lt (s.reg 236)
        (Bin.eval .mul (Bin.eval .add (s.reg 237) (s.reg 246)) (Bin.eval .add (s.reg 237) (s.reg 246))) = _
      rw [h.rank,h.pos,h.one,Nat.sub_zero,wAdd,wMul,Bin.eval,
        word_exact (by nlinarith : r<2^b),word_exact hsq,ite_eq_left hs]
    let t := u.put 239 (word b 0)
    have hbr : Exec tryStep s 6 t :=
      .seq (block_exec _ _) (.yes (hu ▸ wNonzero hpow (by decide)) .op)
    have hsave (z : Reg) (hz : z.val < 237 ∨ (237<z.val ∧ z.val<239) ∨
        (239<z.val ∧ z.val<243) ∨ 245<z.val) : t.reg z = s.reg z := by
      have ne (a : Reg) (ha : a = 239 ∨ a = 243 ∨ a = 244 ∨ a = 245) : z≠a :=
        fun eq => by rw [eq] at hz; rcases ha with rfl | rfl | rfl | rfl <;> omega
      simp [t,u,trySquare,Op.exec,State.put,ne 239 (by simp),ne 243 (by simp),
        ne 244 (by simp),ne 245 (by simp)]
    refine ⟨t,?_,h.pos,rfl,hsave⟩
    exact .more (h.flag ▸ wNonzero hpow (by decide)) hbr (.stop (by simp [t]))
  | succ n ih =>
    let p := r.sqrt-(n+1)+1
    have hp : p = r.sqrt-n := by dsimp [p]; omega
    have hps : p≤r.sqrt := by omega
    have hpp : p*p≤r := (Nat.mul_le_mul hps hps).trans (by simpa [pow_two] using Nat.sqrt_le' r)
    have hpf : p*p<2^b := by nlinarith
    let u := execute trySquare s
    have hu : u.reg 243 = word b 0 := by
      change Bin.eval .lt (s.reg 236)
        (Bin.eval .mul (Bin.eval .add (s.reg 237) (s.reg 246)) (Bin.eval .add (s.reg 237) (s.reg 246))) = _
      rw [h.rank,h.pos,h.one,wAdd,wMul]
      change Bin.eval .lt (word b r) (word b (p*p)) = _
      rw [Bin.eval,word_exact (by nlinarith : r<2^b),word_exact hpf,ite_eq_right (by omega)]
    let v := u.put 237 (u.reg 244)
    have hbr : Exec tryStep s 5 v := .seq (block_exec _ _) (.no hu .op)
    have hpos : v.reg 237 = word b (r.sqrt-n) := by
      change Bin.eval .add (s.reg 237) (s.reg 246) = _
      rw [h.pos,h.one,wAdd]
      exact congrArg (word b) hp
    have hV : Root v r (r.sqrt-n) := ⟨h.rank,hpos,h.flag,h.one⟩
    obtain ⟨t,ht,hp',hf,hsave⟩ := ih hV (by omega)
    have he : Exec (.loop 239 tryStep) s (7*(n+1)+9) t := by
      rw [show 7*(n+1)+9 = 1+5+1+(7*n+9) by omega]
      exact .more (h.flag ▸ wNonzero hpow (by decide)) hbr ht
    refine ⟨t,he,hp',hf,?_⟩
    intro z hz
    rw [hsave _ hz]
    have ne (a : Reg) (ha : a = 237 ∨ a = 243 ∨ a = 244 ∨ a = 245) : z≠a :=
      fun eq => by rw [eq] at hz; rcases ha with rfl | rfl | rfl | rfl <;> omega
    simp [v,u,trySquare,Op.exec,State.put,ne 237 (by simp),ne 243 (by simp),
      ne 244 (by simp),ne 245 (by simp)]

theorem root_exec {r : ℕ} {s : State b} (h : s.reg 236=word b r)
    (hFit : (r+1)*(r+1)<2^b) :
    ∃ t, Exec root s (7*r.sqrt+12) t ∧ t.reg 237=word b r.sqrt ∧ t.mem=s.mem ∧
      (∀ z : Reg, z.val < 237 ∨ (237<z.val ∧ z.val<239) ∨
        (239<z.val ∧ z.val<243) ∨ 246<z.val → t.reg z = s.reg z) := by
  let u := execute [.lit 237 0,.lit 239 1,.lit 246 1] s
  have hu : Root u r (r.sqrt-r.sqrt) := ⟨h,by rw [Nat.sub_self];rfl,rfl,rfl⟩
  obtain ⟨t,ht,hp,hf,hs⟩ := root_loop hu (by omega) hFit
  refine ⟨t,?_,hp,hf,?_⟩
  · rw [show 7*r.sqrt+12 = 3+(7*r.sqrt+9) by omega]
    exact .seq (block_exec _ _) ht
  · intro z hz
    rw [hs _ (by omega)]
    have n₀ : z ≠ 237 := fun eq => by rw [eq] at hz; omega
    have n₁ : z ≠ 239 := fun eq => by rw [eq] at hz; omega
    have n₂ : z ≠ 246 := fun eq => by rw [eq] at hz; omega
    simp [u,Op.exec,State.put,n₀,n₁,n₂]


def countProbe : List Op := [.alu .add 238 238 246,.alu .lt 243 237 239]
def packetStep : Cmd :=
  .seq (block countProbe) (.branch 243 (.op (.alu .sub 239 239 237)) (.op (.lit 239 0)))
def packetCount : Cmd :=
  .seq (block [.lit 238 0,.mov 239 235,.lit 246 1]) (.loop 239 packetStep)

structure PacketArgs (s : State b) (L n started : ℕ) : Prop where
  lanes : s.reg 237 = word b L
  count : s.reg 238 = word b started
  remaining : s.reg 239 = word b n
  one : s.reg 246 = word b 1

private theorem pack_loop {L n c : ℕ} {s : State b} (h : PacketArgs s L n c)
    (hL : 0<L) (hLf : L<2^b) (hn : n<2^b) (hcap : c+Rows.parts n L<2^b) :
    ∃ k t, Exec (.loop 239 packetStep) s k t ∧ k≤7*Rows.parts n L+1 ∧
      t.reg 238=word b (c+Rows.parts n L) ∧ t.mem=s.mem ∧
      (∀ z : Reg, z≠238 → z≠239 → z≠243 → t.reg z=s.reg z) := by
  induction n using Nat.strong_induction_on generalizing c s with
  | h n ih =>
    have oneFits : 1<2^b := by omega
    by_cases hn₀ : n=0
    · subst n
      rw [Rows.parts_zero hL]
      exact ⟨1,s,.stop h.remaining,by omega,by simpa using h.count,rfl,fun _ _ _ _ => rfl⟩
    have npos : 0<n := by omega
    have nstep := Rows.parts_step npos hL
    let u := execute countProbe s
    have hp : u.reg 243=word b (if L<n then 1 else 0) := by
      change Bin.eval .lt (s.reg 237) (s.reg 239) = _
      rw [h.lanes,h.remaining,Bin.eval,word_exact hLf,word_exact hn]
    have hcnt : u.reg 238=word b (c+1) := by
      change Bin.eval .add (s.reg 238) (s.reg 246) = _
      rw [h.count,h.one,wAdd]
    have hstop := h.remaining ▸ wNonzero hn npos
    by_cases hmn : L<n
    · rw [ite_eq_left hmn] at hp
      rw [min_eq_right hmn.le] at nstep
      let v := u.put 239 (Bin.eval .sub (u.reg 239) (u.reg 237))
      have hbody : Exec packetStep s 5 v :=
        .seq (block_exec _ _) (.yes (hp ▸ wNonzero oneFits (by decide)) .op)
      have hv : PacketArgs v L (n-L) (c+1) := by
        refine ⟨h.lanes,hcnt,?_,h.one⟩
        change Bin.eval .sub (s.reg 239) (s.reg 237) = _
        rw [h.remaining,h.lanes,wSub hn hmn.le]
      obtain ⟨k,t,ht,hk,hcnt',hf,hregs⟩ := ih (n-L) (by omega) hv (by omega) (by omega)
      have kbound : 7+k≤7*Rows.parts n L+1 := by omega
      refine ⟨7+k,t,.more hstop hbody ht,kbound,?_,hf,?_⟩
      · rw [hcnt',nstep]
        congr 1
        omega
      · intro z h₀ h₁ h₂
        rw [hregs _ h₀ h₁ h₂]
        simp [v,u,countProbe,Op.exec,State.put,h₀,h₁,h₂]
    · rw [ite_eq_right hmn] at hp
      let v := u.put 239 (word b 0)
      have hbody : Exec packetStep s 4 v := .seq (block_exec _ _) (.no hp .op)
      have hz : n-L=0 := by omega
      rw [min_eq_left (by omega : n≤L),Nat.sub_self,Rows.parts_zero hL] at nstep
      refine ⟨7,v,.more hstop hbody (.stop (by simp [v])),by omega,?_,rfl,?_⟩
      · change u.reg 238 = _
        rw [hcnt,nstep]
      · intro z h₀ h₁ h₂
        simp [v,u,countProbe,Op.exec,State.put,h₀,h₁,h₂]

theorem packet_exec {L n : ℕ} {s : State b}
    (hL : 0<L) (hLf : L<2^b) (hn : n<2^b)
    (h₀ : s.reg 235=word b n) (h₁ : s.reg 237=word b L) :
    ∃ k t, Exec packetCount s k t ∧ k≤7*Rows.parts n L+4 ∧
      t.reg 238=word b (Rows.parts n L) ∧ t.mem=s.mem ∧
      (∀ z : Reg, z≠238 → z≠239 → z≠243 → z≠246 → t.reg z=s.reg z) := by
  let u := execute [.lit 238 0,.mov 239 235,.lit 246 1] s
  have hu : PacketArgs u L n 0 := ⟨h₁,rfl,h₀,rfl⟩
  obtain ⟨k,t,ht,hk,hval,hmem,hreg⟩ := pack_loop hu hL hLf hn
    (by simpa using (Rows.parts_le (n := n) hL).trans_lt hn)
  refine ⟨3+k,t,.seq (block_exec _ _) ht,by omega,by simpa using hval,hmem,?_⟩
  intro z hn₀ hn₁ hn₂ hn₃
  rw [hreg _ hn₀ hn₁ hn₂]
  simp [u,Op.exec,State.put,hn₀,hn₁,hn₃]


def init : List Op :=
  [.lit 229 0,.load 236 229,.lit 229 1,.load 235 229,.mov 231 132]

def placement (q : ℕ) : List Op :=
  [.lit 244 2,.alu .add 230 235 244,.alu .add 232 231 235,
   .alu .mul 243 236 244,.alu .mul 245 243 235,.alu .add 233 232 245,
   .lit 247 q,.alu .mul 245 238 247,.alu .mul 245 245 243,
   .alu .add 234 233 245]

def code (q : ℕ) : Cmd :=
  .seq (block init) (.seq root (.seq packetCount (block (placement q))))

def layout (q r n : ℕ) : Input.Geometry :=
  let order := (WMI.Cost.Radix.layout r n).src
  let sorted := order+n
  let packed := sorted+2*r*n
  ⟨WMI.Cold.left n, order, sorted, packed, packed+2*r*(Rows.parts n r.sqrt*q), r.sqrt⟩

theorem size_upper {q r n : ℕ} (hr : 0<r) (hRn : r≤n) :
    let g := layout q r n
    g.tensor+r*(r*(Input.packets g n*q)) ≤ (q+8)*(n+2)^3 := by
  have hn : 0<n := hr.trans_le hRn
  have hl : 0<r.sqrt := Nat.sqrt_pos.mpr hr
  have hp := Rows.parts_le (n := n) hl
  dsimp [layout,Input.packets,WMI.Cost.Radix.layout,WMI.Cold.scratch,
    WMI.Cold.left,WMI.Cold.right]
  have hpr := Nat.mul_le_mul hp (show q≤q by omega)
  have hb := Nat.mul_le_mul (show 2*r≤2*n by omega) hpr
  have hn2 := Nat.mul_le_mul hRn (Nat.mul_le_mul hRn hpr)
  have hnr := Nat.mul_le_mul hRn (show n≤n by omega)
  have hq2 : 2*n*(n*q)≤n*(n*(n*q))+n*(n*(n*q)) := by
    have := Nat.mul_le_mul_right (n*(n*q)) (Nat.le_of_lt_succ (by omega : 1<n+1))
    nlinarith
  nlinarith

theorem setup_exec {q r n : ℕ} {s : State b}
    (hr : 0<r) (hRn : r≤n)
    (hR : s.mem (word b 0) = word b r) (hN : s.mem (word b 1) = word b n)
    (hO : s.reg 132=word b (WMI.Cost.Radix.layout r n).src)
    (hfit : (n+1)*(n+1)<2^b) (_hq : q<2^b) :
    ∃ k t, Exec (code q) s k t ∧ k≤7*r.sqrt+7*Rows.parts n r.sqrt+31 ∧
      Input.ABI t (layout q r n) r n ∧ t.mem=s.mem := by
  let a := execute init s
  have haR : a.reg 236=word b r := hR
  have haN : a.reg 235=word b n := hN
  have haO : a.reg 231=word b (WMI.Cost.Radix.layout r n).src := hO
  have hf : (r+1)*(r+1)<2^b :=
    lt_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) hfit
  obtain ⟨u,hu,hrL,hm,hs⟩ := root_exec haR hf
  have hU (z : Reg) (h : z.val<237) : u.reg z = a.reg z := hs _ (by omega)
  obtain ⟨k,v,hv,hk,hP,hvm,hvp⟩ := packet_exec (Nat.sqrt_pos.mpr hr)
    (by have := Nat.sqrt_le_self r; nlinarith) (by nlinarith)
    ((hU 235 (by decide)).trans haN) hrL
  have keep (z : Reg) (hz : z ∈ ([231,235,236,237] : List Reg)) : v.reg z=u.reg z := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> exact hvp _ (by decide) (by decide) (by decide) (by decide)
  have vO : v.reg 231=word b (WMI.Cost.Radix.layout r n).src := by
    rw [keep _ (by simp),hU 231 (by decide),haO]
  have vN : v.reg 235=word b n := by rw [keep _ (by simp),hU 235 (by decide),haN]
  have vR : v.reg 236=word b r := by rw [keep _ (by simp),hU 236 (by decide),haR]
  have vL : v.reg 237=word b r.sqrt := by rw [keep _ (by simp),hrL]
  let z := execute (placement q) v
  have hAbi : Input.ABI z (layout q r n) r n := by
    refine ⟨?_,vO,?_,?_,?_,vN,vR,vL,hP⟩
    · change Bin.eval .add (v.reg 235) (word b 2) = word b (WMI.Cold.left n)
      rw [vN,wAdd,WMI.Cold.left,Nat.add_comm]
    · change Bin.eval .add (v.reg 231) (v.reg 235) =
        word b ((WMI.Cost.Radix.layout r n).src+n)
      rw [vO,vN,wAdd]
    · change Bin.eval .add (Bin.eval .add (v.reg 231) (v.reg 235))
        (Bin.eval .mul (Bin.eval .mul (v.reg 236) (word b 2)) (v.reg 235)) = _
      rw [vO,vN,vR,wAdd,wMul,wMul,wAdd]
      simp [layout,Nat.mul_comm r 2]
    · change Bin.eval .add (z.reg 233)
        (Bin.eval .mul (Bin.eval .mul (v.reg 238) (word b q))
          (Bin.eval .mul (v.reg 236) (word b 2))) = _
      have hpc := hP
      rw [hpc,wMul,vR,wMul,wMul]
      have h233 : z.reg 233 = word b ((layout q r n).packed) := by
        change Bin.eval .add (Bin.eval .add (v.reg 231) (v.reg 235))
          (Bin.eval .mul (Bin.eval .mul (v.reg 236) (word b 2)) (v.reg 235)) = _
        rw [vO,vN,vR,wAdd,wMul,wMul,wAdd]
        simp [layout,Nat.mul_comm r 2]
      rw [h233,wAdd]
      congr 1
      dsimp [layout]
      ring
  have he : Exec (code q) s (5+(7*r.sqrt+12+(k+10))) z :=
    .seq (block_exec _ _) (.seq hu (.seq hv (block_exec _ _)))
  exact ⟨_,z,he,by omega,hAbi,hvm.trans hm⟩

end WMI.TensorPrune.Setup
