import WMI.PackedTransform

/-!
# A full generated tensor layer
The fixed coefficient map is repeated on all the nodes of a level. The
node counter, chunk width, base addresses and total length are runtime
words. The output tape can be consumed only once at the end.
-/
namespace WMI.Packed.Layer
open WMI.RAM WMI.Packed.Tape WMI.Packed.Emit WMI.Packed.Form WMI.Packed.Walk WMI.Packed.Transform

variable {F : Type} {m n b pc bank src dst scratch z0 terms N : ℕ}
variable {s t : State b} {rows : List (List ℕ)}

structure Parameters (s : State b) (bank src dst scratch z0 n : ℕ) : Prop where
  coeff : s.reg 50 = word b bank
  zConst : s.reg 56 = word b z0
  sourceAddr : s.reg 84 = word b src
  destAddr : s.reg 85 = word b dst
  heap : s.reg 86 = word b scratch
  width : s.reg 87 = word b n

def ready (terms outs : ℕ) : List Op :=
  [.mov 55 87,.mov 78 86,.lit 88 terms,.alu .mul 88 88 55,.alu .mul 88 88 74,.alu .add 76 84 88,
   .lit 88 outs,.alu .mul 88 88 55,.alu .mul 88 88 74,.alu .add 77 85 88]

def node (q terms : ℕ) (rows : List (List ℕ)) : Cmd :=
  .seq (block (ready terms rows.length)) (mapCode q rows)

def layer (q terms : ℕ) (rows : List (List ℕ)) : Cmd := nodes (node q terms rows)

def eachCost (outs terms n : ℕ) : ℕ := 10 + mapCost outs terms n

def toll (N outs terms n : ℕ) : ℕ := 3+(eachCost outs terms n+4)*N

private theorem map_saves (q : ℕ) (z : Reg) (rz : List (List ℕ))
    (hz : z.val < 20 ∨ (31 < z.val ∧ z.val < 51) ∨ 54 < z.val)
    (hne : z ≠ 51 ∧ z ≠ 52 ∧ z ≠ 53 ∧ z ≠ 54 ∧ z ≠ 57 ∧ z ≠ 77) :
    Rows.saves z (mapCode q rz) = true := by
  induction rz with
  | nil => rfl
  | cons row rows ih =>
    have hp := compact_preserves q row z hz
    obtain ⟨h0,h1,h2,h3,h4,h5⟩ := hne
    simp [mapCode,mapRow,prepMap,block,Rows.saves,Rows.silent,ih,hp,h0,h1,h2,h3,h4,h5]

private theorem node_saves (q terms : ℕ) (z : Reg) (rows : List (List ℕ))
    (hz : z.val < 20 ∨ (31 < z.val ∧ z.val < 51) ∨ 54 < z.val)
    (hne : z ≠ 51 ∧ z ≠ 52 ∧ z ≠ 53 ∧ z ≠ 54 ∧ z ≠ 55 ∧ z ≠ 57 ∧
      z ≠ 76 ∧ z ≠ 77 ∧ z ≠ 78 ∧ z ≠ 88) :
    Rows.saves z (node q terms rows) = true := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hne
  have hm := map_saves q z rows hz ⟨h0,h1,h2,h3,h5,h7⟩
  simp [node,ready,block,Rows.saves,Rows.silent,hm,h4,h6,h7,h8,h9]

theorem layer_saves (q terms : ℕ) (z : Reg) (rows : List (List ℕ))
    (hz : z.val < 20 ∨ (31 < z.val ∧ z.val < 51) ∨ 54 < z.val)
    (hne : z ≠ 51 ∧ z ≠ 52 ∧ z ≠ 53 ∧ z ≠ 54 ∧ z ≠ 55 ∧ z ≠ 57 ∧
      z ≠ 76 ∧ z ≠ 77 ∧ z ≠ 78 ∧ z ≠ 88)
    (hs : z ≠ 70 ∧ z ≠ 74 ∧ z ≠ 75) : Rows.saves z (layer q terms rows) = true := by
  obtain ⟨h0,h1,h2⟩ := hs
  have h := node_saves q terms z rows hz hne
  simp [layer,nodes,nodesLoop,advanceNode,block,Rows.saves,Rows.silent,h,h0,h1,h2]

private theorem node_preserves (q terms : ℕ) (rows : List (List ℕ)) :
    NodePreserves (node q terms rows) := ⟨
  node_saves _ _ 70 _ (by decide) (by decide),
  node_saves _ _ 74 _ (by decide) (by decide),
  node_saves _ _ 75 _ (by decide) (by decide)⟩

private theorem prepared (outs terms i : ℕ) (h : Parameters s bank src dst scratch z0 n)
    (hp : s.reg 20 = word b pc) (hi : s.reg 74 = word b i) :
    ReadyMap (execute (ready terms outs) s) pc bank (src+i*(terms*n)) (dst+i*(outs*n))
      scratch z0 n := by
  refine ⟨hp,h.coeff,?_,?_,h.heap,h.zConst,h.width⟩
  · change Bin.eval .add (s.reg 84)
      (Bin.eval .mul (Bin.eval .mul (word b terms) (s.reg 87)) (s.reg 74)) = _
    rw [h.sourceAddr,h.width,hi,wMul,wMul,wAdd,Nat.mul_comm (terms*n)]
  · change Bin.eval .add (s.reg 85)
      (Bin.eval .mul (Bin.eval .mul (word b outs) (s.reg 87)) (s.reg 74)) = _
    rw [h.destAddr,h.width,hi,wMul,wMul,wAdd,Nat.mul_comm (outs*n)]

private theorem parameters_frame {q H : ℕ} (h : Parameters s bank src dst scratch z0 n)
    (ex : Exec (node q terms rows) s H t) :
    Parameters t bank src dst scratch z0 n := ⟨
  (Rows.saved ex 50 (node_saves _ _ _ _ (by decide) (by decide))).trans h.coeff,
  (Rows.saved ex 56 (node_saves _ _ _ _ (by decide) (by decide))).trans h.zConst,
  (Rows.saved ex 84 (node_saves _ _ _ _ (by decide) (by decide))).trans h.sourceAddr,
  (Rows.saved ex 85 (node_saves _ _ _ _ (by decide) (by decide))).trans h.destAddr,
  (Rows.saved ex 86 (node_saves _ _ _ _ (by decide) (by decide))).trans h.heap,
  (Rows.saved ex 87 (node_saves _ _ _ _ (by decide) (by decide))).trans h.width⟩

structure Layout (m N n terms bank src dst scratch z0 : ℕ) (rows : List (List ℕ)) : Prop where
  width : ∀ row ∈ rows, row.length = terms
  coeff : ∀ row ∈ rows, ∀ a ∈ row, bank+a < dst
  sourceFit : src+N*(terms*n) ≤ scratch
  targetFit : dst+N*(rows.length*n) ≤ scratch
  sep : src+N*(terms*n) ≤ dst ∨ dst+N*(rows.length*n) ≤ src
  temp : scratch+terms*(n+n) ≤ m
  zeroFit : z0 < dst

private theorem Layout.localRoom (h : Layout m N n terms bank src dst scratch z0 rows)
    {i : ℕ} (hi : i < N) :
    Room m n terms bank (src+i*(terms*n)) (dst+i*(rows.length*n)) scratch z0 rows := by
  have hs := Nat.mul_le_mul_right (terms*n) (Nat.succ_le_of_lt hi)
  have ht := Nat.mul_le_mul_right (rows.length*n) (Nat.succ_le_of_lt hi)
  simp only [Nat.succ_mul] at hs ht
  exact ⟨h.width,fun row hr a ha => (h.coeff row hr a ha).trans_le (by omega),
    by have := h.sourceFit; omega,by have := h.targetFit; omega,
    by have := h.sep; omega,h.temp,by have := h.zeroFit; omega⟩

private theorem moveLoaded {c : Codec F} {gs : List (Gate m)} {u : State b}
    (hm : u.mem = s.mem) (h : Loaded c s pc gs) : Loaded c u pc gs := by
  induction gs generalizing pc with
  | nil => trivial
  | cons g gs ih =>
    rw [Loaded,hm]
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,ih h.2.2.2.2⟩

private theorem moveWritten {c : Codec F} {gs : List (Gate m)} {u v : State b}
    (h : Written c s u pc gs) (hm : v.mem = u.mem) (hr : v.reg 20 = u.reg 20) :
    Written c s v pc gs :=
  ⟨h.fit,moveLoaded hm h.data,fun z hz => (congrFun hm z).trans (h.frame z hz),hr.trans h.cursor⟩

variable [Semiring F]

/-- Semantics of a prefix of a level, including the frame outside output. -/
def Effect (v : Values F m) (gs : List (Gate m)) (rows : List (List ℕ))
    (done n dst scratch : ℕ) (coeff : ℕ → F) (X : ℕ → ℕ → Fin n → F) : Prop :=
  let u := exec gs v
  (∀ w : Fin m, w.val < scratch → w.val < dst ∨ dst+done*(rows.length*n) ≤ w.val → u w = v w) ∧
    ∀ j < done, ∀ z : Fin rows.length, ∀ i : Fin n,
      At u (dst+j*(rows.length*n)+z.val*n+i.val) (dot coeff (X j) (fun _ => 0) (rows.get z) i)

theorem layer_exec (c : Codec F) (h : Layout m N n terms bank src dst scratch z0 rows)
    (H : Parameters s bank src dst scratch z0 n)
    (hp : s.reg 20 = word b pc) (hc : s.reg 70 = word b N) (hn : N < 2^b)
    (fit : pc+4*(N*mapGateCount rows.length terms n) ≤ 2^b) :
    ∃ t steps gs, Exec (layer c.symbols.length terms rows) s steps t ∧
      steps ≤ toll N rows.length terms n ∧
      gs.length = N*mapGateCount rows.length terms n ∧ Written c s t pc gs ∧
      Parameters t bank src dst scratch z0 n ∧
      ∀ (v : Values F m) (coeff : ℕ → F) (X : ℕ → ℕ → Fin n → F),
        (∀ row ∈ rows, ∀ a ∈ row, At v (bank+a) (coeff a)) →
        (∀ j < N, ∀ k < terms, ∀ i : Fin n, At v (src+j*(terms*n)+k*n+i.val) (X j k i)) →
        At v z0 0 → Effect v gs rows N n dst scratch coeff X := by
  let g := mapGateCount rows.length terms n
  let P (i : ℕ) (w : State b) : Prop :=
    Parameters w bank src dst scratch z0 n ∧ ∃ gs : List (Gate m), gs.length = i*g ∧
      Written c s w pc gs ∧
      ∀ (v : Values F m) (coeff : ℕ → F) (X : ℕ → ℕ → Fin n → F),
        (∀ row ∈ rows, ∀ a ∈ row, At v (bank+a) (coeff a)) →
        (∀ j < N, ∀ k < terms, ∀ u : Fin n, At v (src+j*(terms*n)+k*n+u.val) (X j k u)) →
        At v z0 0 → Effect v gs rows i n dst scratch coeff X
  have stable : NodeStable P := by
    intro i u v hm hr hh
    obtain ⟨A,gs,hlen,hw,he⟩ := hh
    exact ⟨⟨(hr 50 (by decide) (by decide) (by decide)).symm.trans A.coeff,
      (hr 56 (by decide) (by decide) (by decide)).symm.trans A.zConst,
      (hr 84 (by decide) (by decide) (by decide)).symm.trans A.sourceAddr,
      (hr 85 (by decide) (by decide) (by decide)).symm.trans A.destAddr,
      (hr 86 (by decide) (by decide) (by decide)).symm.trans A.heap,
      (hr 87 (by decide) (by decide) (by decide)).symm.trans A.width⟩,
      gs,hlen,moveWritten hw hm.symm (hr 20 (by decide) (by decide) (by decide)).symm,he⟩
  have base : P 0 s := by
    refine ⟨H,[],by simp,⟨by simpa using (show pc ≤ 2^b by omega),trivial,fun _ _ => rfl,by simpa using hp⟩,?_⟩
    exact fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl,fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  let cost : ℕ → ℕ := fun _ => eachCost rows.length terms n
  have next : ∀ i v rem, i+rem = N → i+rem < 2^b → 0 < rem →
      NodeCursor v i rem → P i v →
        ∃ w k, Exec (node c.symbols.length terms rows) v k w ∧ k ≤ cost i ∧ P (i+1) w := by
    intro i v rem htot _ hrem hcursor hP
    have hi : i < N := by omega
    obtain ⟨S,gs,hgl,hsg,hsgSem⟩ := hP
    have space : pc+4*gs.length+4*g ≤ 2^b := by
      have hh := Nat.mul_le_mul_right g (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul,← hgl] at hh
      change pc+4*(N*g) ≤ 2^b at fit
      omega
    let in' := src+i*(terms*n)
    let out' := dst+i*(rows.length*n)
    have hloc : Room m n terms bank in' out' scratch z0 rows := h.localRoom hi
    obtain ⟨w,ts,hwm,htl,hw,_hreg,hwsem⟩ := map_exec c hloc
      (prepared rows.length terms i S hsg.cursor hcursor.index) space
    have ex : Exec (node c.symbols.length terms rows) v (cost i) w := .seq (block_exec _ _) hwm
    have hwa : Written c v w (pc+4*gs.length) ts :=
      ⟨hw.fit,hw.data,fun a ha => hw.frame a ha,hw.cursor⟩
    refine ⟨w,cost i,ex,Nat.le_refl _,parameters_frame S ex,gs++ts,?_,hsg.append hwa,?_⟩
    · rw [List.length_append,hgl,Nat.succ_mul,htl]
    · intro A C X hC hX hZ
      let B := exec gs A
      obtain ⟨hpref,hvals⟩ := hsgSem A C X hC hX hZ
      have hEnd : dst+i*(rows.length*n) ≤ scratch := by
        have h1 := Nat.mul_le_mul_right (rows.length*n) hi.le
        have := h.targetFit
        omega
      have low (i' : ℕ) (x : F) (hit : i' < scratch)
          (sep : i'<dst ∨ dst+i*(rows.length*n) ≤ i') (hh : At A i' x) : At B i' x :=
        fun a ha => (hpref a (ha ▸ hit) (ha ▸ sep)).trans (hh a ha)
      obtain ⟨hframe,hnew⟩ := hwsem B C (X i)
        (fun row hr l hl => low _ _ (by have := h.coeff row hr l hl; omega)
          (Or.inl (h.coeff row hr l hl)) (hC row hr l hl))
        (fun k hk u => by
          have hku := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hk)
          have hsub := u.isLt
          rw [Nat.succ_mul] at hku
          have hlim := Nat.mul_le_mul_right (terms*n) (Nat.succ_le_of_lt hi)
          rw [Nat.succ_mul] at hlim
          refine low _ _ ?_ ?_ (hX i hi k hk u)
          · have := h.sourceFit; omega
          · have hsep := h.sep
            have hsm := Nat.mul_le_mul_right (rows.length*n) hi.le
            omega)
        (low _ _ (by have := h.zeroFit; omega) (Or.inl h.zeroFit) hZ)
      unfold Effect
      rw [show exec (gs++ts) A = exec ts B by simp [exec,eval,B]]
      refine ⟨?_,?_⟩
      · intro j hj hj'
        rw [Nat.succ_mul] at hj'
        exact (hframe j hj (by unfold out'; omega)).trans (hpref j hj (by omega))
      · intro j hj z u
        have hu := u.isLt
        have hzn := Nat.mul_le_mul_right n (Nat.succ_le_of_lt z.isLt)
        rw [Nat.succ_mul] at hzn
        by_cases he : j = i
        · subst j
          exact hnew z u
        have hji : j < i := by omega
        have hjn := Nat.mul_le_mul_right (rows.length*n) (Nat.succ_le_of_lt hji)
        rw [Nat.succ_mul] at hjn
        intro a ha
        exact (hframe a (by omega) (Or.inl (by unfold out'; omega))).trans (hvals j hji z u a ha)
  obtain ⟨t,steps,ht,htc,_,hout⟩ := boundedNodes_exec (node c.symbols.length terms rows)
    (node_preserves _ _ _) cost P stable N next hc base hn rfl
  obtain ⟨W,gs,hlen,hw,he⟩ := hout
  have hcost := nodeToll_le cost (eachCost rows.length terms n) 0 N (by intros; exact Nat.le_refl _)
  exact ⟨t,steps,gs,ht,by unfold toll; omega,hlen,hw,W,he⟩

end WMI.Packed.Layer

