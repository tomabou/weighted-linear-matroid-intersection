import WMI.PackedCompact
import WMI.PackedNodes

/-!
# Fixed coefficient matrices executed on runtime-size contiguous vectors

The width (suffix length), two vector-bank addresses, reusable scratch
interval, literal z0 and tape cursor are runtime values. Only the
finite coefficient matrix contributes to the code. The output has
consecutive vectors and can directly feed the next tensor layer.
-/
namespace WMI.Packed.Transform
open WMI.RAM WMI.Packed.Tape WMI.Packed.Emit WMI.Packed.Form WMI.Packed.Walk
variable {F : Type} [Semiring F] {m n b pc bank src dst scratch z0 terms : ℕ}
variable {s : State b} {rows : List (List ℕ)}

def prepMap : List Op :=
  [.mov 51 76,.mov 52 78,.mov 53 56,.lit 54 0,.mov 57 77]

def mapRow (q : ℕ) (row : List ℕ) : Cmd :=
  .seq (block prepMap) (.seq (compactCode q row) (.op (.alu .add 77 77 55)))

def mapCode (q : ℕ) : List (List ℕ) → Cmd
  | [] => .skip
  | row::rows => .seq (mapRow q row) (mapCode q rows)

structure ReadyMap (s : State b) (pc bank src dst scratch z0 n : ℕ) : Prop where
  tape : s.reg 20 = word b pc
  bank : s.reg 50 = word b bank
  src : s.reg 76 = word b src
  dst : s.reg 77 = word b dst
  scratch : s.reg 78 = word b scratch
  z0 : s.reg 56 = word b z0
  length : s.reg 55 = word b n

structure Room (m n terms bank src dst scratch z0 : ℕ) (rows : List (List ℕ)) : Prop where
  width : ∀ row ∈ rows, row.length = terms
  coeff : ∀ row ∈ rows, ∀ a ∈ row, bank+a < dst
  sourceFit : src+terms*n ≤ scratch
  targetFit : dst+rows.length*n ≤ scratch
  sep : src+terms*n ≤ dst ∨ dst+rows.length*n ≤ src
  temp : scratch+terms*(n+n) ≤ m
  zeroFit : z0 < dst

private theorem Prepared (h : ReadyMap s pc bank src dst scratch z0 n) :
    Ready (execute prepMap s) ⟨bank,src,scratch,z0,0⟩ pc n ∧
      (execute prepMap s).reg 56 = word b z0 ∧
      (execute prepMap s).reg 57 = word b dst :=
  ⟨⟨h.tape,h.bank,h.src,h.scratch,h.z0,rfl,h.length⟩,h.z0,h.dst⟩

private theorem Room.tail {row : List ℕ} (R : Room m n terms bank src dst scratch z0 (row::rows)) :
    Room m n terms bank src (dst+n) scratch z0 rows := by
  have h := R.targetFit
  have ht := R.sep
  simp only [List.length_cons,Nat.succ_mul] at h ht
  exact ⟨fun x hx => R.width x (List.mem_cons_of_mem _ hx),
    fun x hx a ha => (R.coeff x (List.mem_cons_of_mem _ hx) a ha).trans_le (by omega),
    R.sourceFit,by omega,by omega,R.temp,by have := R.zeroFit; omega⟩

omit [Semiring F] in
private theorem loaded_mem {c : Codec F} {gs : List (Gate m)} {v u : State b}
    (hm : u.mem = v.mem) (h : Loaded c v pc gs) : Loaded c u pc gs := by
  induction gs generalizing pc with
  | nil => trivial
  | cons g gs ih =>
    rw [Loaded,hm]
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,ih h.2.2.2.2⟩

def mapGateCount (rows terms n : ℕ) := rows*(terms*(n+n)+n)
def mapCost (rows terms n : ℕ) := rows*(15+terms*(23+38*n)+19*n)

/-- Fixed code for a full matrix of coefficient streams. Only its final
output slab changes below scratch. The values of unoccupied words are
unconstrained, and the scratch may carry arbitrary data. -/
theorem map_exec (c : Codec F) (R : Room m n terms bank src dst scratch z0 rows)
    (h : ReadyMap s pc bank src dst scratch z0 n) (fit : pc+4*mapGateCount rows.length terms n ≤ 2^b) :
    ∃ t gs, Exec (mapCode c.symbols.length rows) s (mapCost rows.length terms n) t ∧
      gs.length = mapGateCount rows.length terms n ∧ Written c s t pc gs ∧
      ReadyMap t (pc+4*gs.length) bank src (dst+rows.length*n) scratch z0 n ∧
      ∀ (v : Values F m) (coeff : ℕ → F) (X : ℕ → Fin n → F),
        (∀ row ∈ rows, ∀ a ∈ row, At v (bank+a) (coeff a)) →
        (∀ j < terms, ∀ i : Fin n, At v (src+j*n+i.val) (X j i)) →
        At v z0 0 →
        let u := exec gs v
        (∀ j : Fin m, j.val < scratch → j.val < dst ∨ dst+rows.length*n ≤ j.val → u j = v j) ∧
        ∀ (j : Fin rows.length) (i : Fin n),
          At u (dst+j.val*n+i.val) (dot coeff X (fun _ => 0) (rows.get j) i) := by
  induction rows generalizing s dst pc with
  | nil =>
    simp only [mapCode,List.length_nil,mapCost,mapGateCount,Nat.zero_mul,Nat.add_zero]
    exact ⟨s,[],.skip,rfl,⟨by simpa [mapGateCount] using fit,trivial,fun _ _ => rfl,h.tape⟩,h,
      fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl,fun j => Fin.elim0 j⟩⟩
  | cons row rows ih =>
    let p : Pos := ⟨bank,src,scratch,z0,0⟩
    have len := R.width row List.mem_cons_self
    have lo := R.zeroFit
    have bounds := R.targetFit
    simp only [List.length_cons,Nat.succ_mul] at bounds
    have hs := valid_of_space (p:=p) (as:=row) (m:=m) (n:=n)
      (fun i hi => (R.coeff row List.mem_cons_self i hi).trans_le (by change dst ≤ scratch; omega))
      (by simpa [p,len] using R.sourceFit)
      (by intro i; simp [p]; omega)
      (by simpa [p,len] using R.temp)
    have ho : Output m n (finish n p row) z0 dst :=
      output_of_space (p:=p) lo (by change dst+n ≤ scratch; omega)
        (by simpa [p,len] using R.temp)
        (by intro i; simp [p]; omega)
        (by intro _ i j; simp [p]; omega)
    have fit' : pc+4*(row.length*(n+n)+n) ≤ 2^b := by
      simp only [mapGateCount,List.length_cons,Nat.succ_mul] at fit
      rw [len]
      omega
    obtain ⟨a,he,ha⟩ := compactCode_exec c hs ho (Prepared h).1 (Prepared h).2.1 (Prepared h).2.2 fit'
    let gs := compactTape hs ho
    have gl : gs.length = terms*(n+n)+n := by rw [compact_length,len]
    let u := (Op.alu .add 77 77 55).exec a
    have hsav (z : Reg) (hc : z.val < 20 ∨ (31 < z.val ∧ z.val < 51) ∨ 54 < z.val) :
        a.reg z = (execute prepMap s).reg z :=
      Rows.saved he z (compact_preserves _ _ z hc)
    have hj : ReadyMap u (pc+4*gs.length) bank src (dst+n) scratch z0 n := by
      refine ⟨ha.cursor,?_,?_,?_,?_,?_,?_⟩
      · exact (hsav 50 (by decide)).trans h.bank
      · exact (hsav 76 (by decide)).trans h.src
      · change Bin.eval .add (a.reg 77) (a.reg 55) = _
        rw [(hsav 77 (by decide)).trans h.dst,(hsav 55 (by decide)).trans h.length,wAdd]
      · exact (hsav 78 (by decide)).trans h.scratch
      · exact (hsav 56 (by decide)).trans h.z0
      · exact (hsav 55 (by decide)).trans h.length
    have hw : Written c s u pc gs := ⟨ha.fit,loaded_mem (v:=a) (u:=u) (gs:=gs) rfl ha.data,fun k hk => ha.frame k hk,ha.cursor⟩
    obtain ⟨t,ts,hte,htl,htw,htr,htsem⟩ := ih R.tail hj (by
      simp only [gl,mapGateCount,List.length_cons,Nat.succ_mul] at fit ⊢; omega)
    have exe : Exec (mapCode c.symbols.length (row::rows)) s
        (mapCost (row::rows).length terms n) t := by
      have hb : Exec (mapRow c.symbols.length row) s
        (prepMap.length+(row.length*(23+38*n)+(9+19*n)+1)) u :=
        .seq (block_exec _ _) (.seq he .op)
      refine show Exec (.seq (mapRow _ _) (mapCode _ _)) _ _ _ from ?_
      rw [show mapCost (row::rows).length terms n =
        (prepMap.length+(row.length*(23+38*n)+(9+19*n)+1))+mapCost rows.length terms n by
          simp only [mapCost,prepMap,List.length_cons,List.length_nil,len,Nat.succ_mul]; omega]
      exact .seq hb hte
    have hall : (gs++ts).length = mapGateCount (row::rows).length terms n := by
      simp only [List.length_append,gl,htl,mapGateCount,List.length_cons,Nat.succ_mul]
      omega
    refine ⟨t,gs++ts,exe,hall,hw.append htw,?_,?_⟩
    · rw [List.length_append]
      convert htr using 1 <;> simp only [List.length_cons,Nat.succ_mul] <;> omega
    · intro v coeff X hc hx hz
      let w := exec gs v
      have hin : Inputs v p row coeff X (fun _ => 0) := ⟨
        by simpa [p,len] using R.sourceFit,fun a hva => ⟨
          (R.coeff row List.mem_cons_self a hva).trans_le (by change dst ≤ scratch; omega),hc row List.mem_cons_self a hva⟩,
        by intro j hj i; exact hx j (by rwa [len] at hj) i, by simpa [p] using fun _ : Fin n => hz⟩
      obtain ⟨hf,hy⟩ := compact_effect hs ho hin (by change z0 < scratch; omega) hz
      have hre (pos : ℕ) (val : F) (hlo : pos < scratch)
          (hsep : pos < dst ∨ dst+n ≤ pos) (hv : At v pos val) : At w pos val :=
        fun i hi => (hf i (hi ▸ hlo) (hi ▸ hsep)).trans (hv i hi)
      obtain ⟨htf,hto⟩ := htsem w coeff X
        (fun r rr a aa => hre _ _
          ((R.coeff r (List.mem_cons_of_mem _ rr) a aa).trans_le (by omega))
          (Or.inl (R.coeff r (List.mem_cons_of_mem _ rr) a aa))
          (hc r (List.mem_cons_of_mem _ rr) a aa))
        (fun j hj i => by
          have hi := i.isLt
          have ht : j*n+n ≤ terms*n := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right n (by omega)
          exact hre _ _ (by have := R.sourceFit; omega)
            (by
              have := R.sep
              simp only [List.length_cons,Nat.succ_mul] at this
              omega) (hx j hj i))
        (hre _ _ (by omega) (Or.inl lo) hz)
      rw [show exec (gs++ts) v = exec ts w by simp [exec,eval,w]]
      refine ⟨?_,?_⟩
      · intro j hj hh
        simp only [List.length_cons,Nat.succ_mul] at hh
        exact (htf j hj (by omega)).trans (hf j hj (by omega))
      · intro j
        refine Fin.cases ?_ (fun r => ?_) j
        · intro i
          change At (exec ts w) (dst+0*n+i.val) (dot coeff X (fun _ => 0) row i)
          simp only [Nat.zero_mul,Nat.add_zero]
          intro a ha
          have hi := i.isLt
          exact (htf a (by omega) (Or.inl (by omega))).trans (hy i a ha)
        · intro i
          have he : dst+(Fin.succ r).val*n+i.val = dst+n+r.val*n+i.val := by
            rw [Fin.val_succ,Nat.succ_mul]; omega
          rw [he]
          exact hto r i

end WMI.Packed.Transform

