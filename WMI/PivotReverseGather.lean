import WMI.PivotReverseTerms
import WMI.PackedSliceRadix

/-! # Selected transpose-factor rows, directly in the multiplication arena
The row tape is chronological, may repeat identifiers, and names the
physical lanes frozen for this Step. Radix decoding uses its actual table,
and a whole Vᵀ or a dense scalar exchange graph is never materialized.
-/
namespace WMI.PivotCache.ReverseGather
open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {F : Type} {b q n L p st rd sel dst rows k : ℕ} {s t : State b}
  {f : ℕ → ℕ → F} {ids : ℕ → ℕ} {e : F ≃ Fin q}

def setup : List Op :=
  [.load 174 167,.alu .add 174 174 174,.alu .add 174 168 174,
   .alu .add 175 174 173,.load 153 175,.load 174 174,
   .alu .mul 174 174 172,.alu .add 160 169 174,
   .mov 161 170,.mov 162 172,.mov 157 171,.mov 154 173,.lit 155 0]

def bump : List Op := [.alu .add 167 167 173,.alu .sub 166 166 173]
def row := Cmd.seq (block setup) (.seq ReverseTerms.code (block bump))
def code := Cmd.loop 166 row
def ticks (q rows k : ℕ) := 1+rows*(17+ReverseTerms.ticks q k)

structure Args (s : State b) (q p st rd sel dst rows k : ℕ) : Prop where
  v : s.reg 169=word b p
  stride : s.reg 170=word b st
  radix : s.reg 168=word b rd
  ids : s.reg 167=word b sel
  dest : s.reg 151=word b dst
  rows : s.reg 166=word b rows
  terms : s.reg 171=word b k
  alphabet : s.reg 172=word b q
  one : s.reg 173=word b 1

structure Room (b q n L p st rd sel dst rows k : ℕ) (ids : ℕ→ℕ) : Prop where
  alphabet : q<2^b
  rowFit : rows<2^b
  terms : k<2^b
  inputIds : sel+rows≤dst
  coords : rd+2*n≤dst
  fit : dst+rows*(k*q)≤2^b
  legal : ∀ i<rows, ids i<n
  source : ∀ i<n, ∀ j<k, p+(i/L)*q+j*st+q≤dst

def VImage (e : F ≃ Fin q) (s : State b) (n L p st k : ℕ)
    (hL : 0<L) (hb : L≤b) (f : ℕ→ℕ→F) : Prop :=
  ∀ i<n, ∀ j<k,
    Enc (Image.codec e) s (word b (p+j*st+(i/L)*q))
      (⟨i%L,(Nat.mod_lt _ hL).trans_le hb⟩ : Fin b) (f i j)

def LeftImage (e : F ≃ Fin q) (s : State b) (dst rows k : ℕ) (f : ℕ→ℕ→F) : Prop :=
  ∀ i<rows, ∀ j<k, ∀ l : Fin b,
    Enc (Image.codec e) s (word b (dst+i*(k*q)+j*q)) l (f i j)

theorem saves (z : Reg) (h : z.val<150 ∨ 175<z.val) :
    Rows.saves z code=true := by
  have ne (r : Reg) (hr : 150≤r.val ∧ r.val≤175) : z≠r := by intro eq; subst z; omega
  simp [code,row,setup,bump,block,Rows.saves,Rows.silent,ReverseTerms.saves z (by omega),
    ne 153 (by decide),ne 154 (by decide),ne 155 (by decide),ne 157 (by decide),
    ne 160 (by decide),ne 161 (by decide),ne 162 (by decide),ne 166 (by decide),
    ne 167 (by decide),ne 174 (by decide),ne 175 (by decide)]

theorem exec (A : Args s q p st rd sel dst rows k) (R : Room b q n L p st rd sel dst rows k ids)
    (hL : 0<L) (hb : L≤b) (I : IndexCopy.Index s sel rows ids)
    (Y : Slice.Coordinate s rd n L 0) (V : VImage e s n L p st k hL hb f) :
    ∃ t, Exec code s (ticks q rows k) t ∧ Gather.Outside s t dst (rows*(k*q)) ∧
      LeftImage e t dst rows k (fun i j => f (ids i) j) := by
  induction rows generalizing s sel dst ids with
  | zero =>
    exact ⟨s,by simpa only [code,ticks,Nat.zero_mul,Nat.add_zero] using (Exec.stop (c:=row) A.rows),fun _ _=>rfl,fun j hj=>False.elim (Nat.not_lt_zero _ hj)⟩
  | succ rows ih =>
    let w := execute setup s
    let i : Fin b := ⟨ids 0%L,(Nat.mod_lt _ hL).trans_le hb⟩
    let native := p+(ids 0/L)*q
    have seek : s.mem (word b sel)=word b (ids 0) := by simpa using I 0 (by omega)
    have id0 := R.legal 0 (by omega)
    obtain ⟨hQ,hR⟩ := Y (ids 0) id0
    simp only [Nat.zero_add] at hQ hR
    have addr : w.reg 160=word b native := by
      change Bin.eval .add (s.reg 169)
        (Bin.eval .mul (s.mem (Bin.eval .add (s.reg 168)
          (Bin.eval .add (s.mem (s.reg 167)) (s.mem (s.reg 167))))) (s.reg 172))=_
      rw [A.ids,seek,A.radix,A.v,A.alphabet,wAdd,wAdd,show rd+(ids 0+ids 0)=rd+2*ids 0 by omega,
        hQ,wMul,wAdd]
    have lane : w.reg 153=word b i.val := by
      change s.mem (Bin.eval .add (Bin.eval .add (s.reg 168)
        (Bin.eval .add (s.mem (s.reg 167)) (s.mem (s.reg 167)))) (s.reg 173))=_
      rw [A.ids,seek,A.radix,A.one,wAdd,wAdd,wAdd,show rd+(ids 0+ids 0)=rd+2*ids 0 by omega,hR]
    have W : ReverseTerms.Ready w native dst st q k i :=
      ⟨addr,A.dest,A.stride,A.alphabet,A.terms,lane,A.one,rfl⟩
    have S : ReverseTerms.Source e w native st k i (f (ids 0)) := by
      intro j hj
      change Enc (Image.codec e) s (word b (native+j*st)) i (f (ids 0) j)
      have eq : native+j*st=p+j*st+(ids 0/L)*q := by unfold native;omega
      rw [eq]
      exact V (ids 0) id0 j hj
    have low : ∀ j<k, native+j*st+q≤dst := R.source (ids 0) id0
    have fit := R.fit
    rw [Nat.succ_mul] at fit
    obtain ⟨v,run,D,fr,got⟩ := ReverseTerms.exec W R.alphabet R.terms low (by omega) S
    let u := execute bump v
    have kee (z : Reg) (hz : 160<z.val) : v.reg z=w.reg z :=
      Rows.saved run z (ReverseTerms.saves z (Or.inr hz))
    have B : Args u q p st rd (sel+1) (dst+k*q) rows k := by
      refine ⟨(kee 169 (by decide)).trans A.v,(kee 170 (by decide)).trans A.stride,
        (kee 168 (by decide)).trans A.radix,?_,D.dst,?_,
        (kee 171 (by decide)).trans A.terms,(kee 172 (by decide)).trans A.alphabet,
        (kee 173 (by decide)).trans A.one⟩
      · change Bin.eval .add (v.reg 167) (v.reg 173)=_
        rw [kee 167 (by decide),kee 173 (by decide)]
        change Bin.eval .add (s.reg 167) (s.reg 173)=_
        rw [A.ids,A.one,wAdd]
      · change Bin.eval .sub (v.reg 166) (v.reg 173)=_
        rw [kee 166 (by decide),kee 173 (by decide)]
        change Bin.eval .sub (s.reg 166) (s.reg 173)=_
        rw [A.rows,A.one,wSub R.rowFit (by omega)]
        rfl
    let next := IndexCopy.skipIds ids 1
    have rb : Room b q n L p st rd (sel+1) (dst+k*q) rows k next :=
      ⟨R.alphabet,by have := R.rowFit;omega,R.terms,by have := R.inputIds;omega,
        R.coords.trans (Nat.le_add_right _ _),by omega,
        fun j hj => R.legal (1+j) (by omega),
        fun j hj l hl => (R.source j hj l hl).trans (Nat.le_add_right _ _)⟩
    have preserved (p' : ℕ) (h' : p'<dst) : u.mem (word b p')=s.mem (word b p') :=
      fr _ (Or.inl (by rw [word_exact (by omega)];exact h'))
    have ib : IndexCopy.Index u (sel+1) rows next := by
      intro j hj
      rw [preserved _ (by have := R.inputIds;omega)]
      simpa only [next,IndexCopy.skipIds,Nat.add_assoc] using I (1+j) (by omega)
    have yb : Slice.Coordinate u rd n L 0 := by
      intro j hj
      rw [preserved _ (by have := R.coords;omega),preserved _ (by have := R.coords;omega)]
      exact Y j hj
    have vb : VImage e u n L p st k hL hb f := by
      intro j hj l hl
      have bound := R.source j hj l hl
      apply PlaneTerm.enc_keep e (by omega) ?_ (V j hj l hl)
      intro a ha hb
      exact fr _ (Or.inl (by omega))
    obtain ⟨t,rest,last,res⟩ := ih B rb ib yb vb
    have ex : Exec code s (ticks q (rows+1) k) t := by
      rw [show ticks q (rows+1) k=1+(setup.length+(ReverseTerms.ticks q k+bump.length))+1+
        ticks q rows k by simp only [ticks,setup,bump,List.length_cons,List.length_nil];ring]
      exact .more (A.rows ▸ wNonzero R.rowFit (by omega))
        (.seq (block_exec _ _) (.seq run (block_exec _ _))) rest
    refine ⟨t,ex,?_,?_⟩
    · intro a ha
      change a.val<dst ∨ dst+(rows+1)*(k*q)≤a.val at ha
      rw [Nat.succ_mul] at ha
      exact (last a (by omega)).trans (fr a (by omega))
    · intro j hj l hl lane
      cases j with
      | zero =>
        simp only [Nat.zero_mul,Nat.add_zero]
        have ht := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hl)
        rw [Nat.succ_mul] at ht
        apply PlaneTerm.enc_keep e (by omega) ?_ (got l hl lane)
        intro a ha hb
        exact last _ (Or.inl (by omega))
      | succ j =>
        rw [Nat.succ_mul,show dst+(j*(k*q)+k*q)=dst+k*q+j*(k*q) by omega]
        simpa only [next,IndexCopy.skipIds,Nat.add_comm 1 j] using res j (by omega) l hl lane

end WMI.PivotCache.ReverseGather
