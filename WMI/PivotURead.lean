import WMI.PackedPeek
import WMI.PivotGather
import WMI.PivotWord

/-!
# Read one entering lane down a resident factor panel

The same packet index and lane are used in every row. The output is just
one scalar per row; in particular the command never unpacks the whole
right factor or the baseline. It reads and allocates no pivot lookahead.
-/
namespace WMI.PivotCache.URead

open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {F : Type} {b q p d m step packet stride : Nat} {s : State b}
variable {e : F ≃ Fin q} {lane : Fin b}

def increment : List Op :=
  [.store 225 234,.alu .add 230 230 223,.alu .add 225 225 227,.alu .sub 226 226 227]

def body (q : Nat) : Cmd := .seq (Peek.code q) (block increment)
def code (q : Nat) : Cmd := .loop 226 (body q)

structure Ready (s : State b) (p d m step packet stride : Nat) (lane : Fin b) : Prop where
  peek : Peek.Input s p packet stride lane
  stride : s.reg 223 = word b step
  dest : s.reg 225 = word b d
  count : s.reg 226 = word b m
  one : s.reg 227 = word b 1

structure Room (b q p d m step packet stride : Nat) : Prop where
  fits : ∀ i < m, p+i*step+packet*stride+q ≤ 2^b
  dest : d+m ≤ 2^b
  steps : m < 2^b
  disjoint : ∀ i < m, p+i*step+packet*stride+q ≤ d ∨ d+m ≤ p+i*step+packet*stride

/-- One physical word per extracted lane, remaining words untouched. -/
def ticks (q m : Nat) := 1+(10+7*q)*m

theorem saves (q : Nat) (z : Reg)
    (h : z ≠ 225 ∧ z ≠ 226 ∧ z ≠ 230 ∧ (z.val < 234 ∨ 238 < z.val)) :
    Rows.saves z (code q) = true := by
  simp [code,body,increment,Rows.saves,Rows.silent,block,h.1,h.2.1,h.2.2.1,Peek.saves q z h.2.2.2]


theorem exec (R : Ready s p d m step packet stride lane) (W : Room b q p d m step packet stride)
    (v : Fin m → F)
    (img : ∀ i, Enc (Image.codec e) s (word b (p+i.val*step+packet*stride)) lane (v i)) :
    ∃ t, Exec (code q) s (ticks q m) t ∧
      (∀ i, t.mem (word b (d+i.val)) = PivotCache.Word.enc e b (v i)) ∧
      Gather.Outside s t d m := by
  induction m generalizing s p d with
  | zero =>
    refine ⟨s,?_,fun i => Fin.elim0 i,fun _ _ => rfl⟩
    simpa [code,ticks] using (Exec.stop R.count : Exec (.loop 226 _) s 1 s)
  | succ m ih =>
    have hi : p+packet*stride+q ≤ 2^b := by simpa using W.fits 0 (by omega)
    have p0 : Enc (Image.codec e) s (word b (p+packet*stride)) lane (v 0) := by simpa using img 0
    obtain ⟨u,hp,val,mem,_⟩ := Peek.peek_exec e R.peek p0 hi
    let w := execute increment u
    have save (z : Reg) (hz : z.val<234 ∨ 238<z.val) : u.reg z = s.reg z :=
      Rows.saved hp z (Peek.saves q z hz)
    have wmem : w.mem = (s.write (word b d) (PivotCache.Word.enc e b (v 0))).mem := by
      change (u.write (u.reg 225) (u.reg 234)).mem = _
      rw [(save 225 (by decide)).trans R.dest,val]
      funext x; simp [State.write,mem,PivotCache.Word.enc]
    have R' : Ready w (p+step) (d+1) m step packet stride lane := by
      refine ⟨⟨?_,(save 231 (by decide)).trans R.peek.packet,(save 232 (by decide)).trans R.peek.stride,
        (save 233 (by decide)).trans R.peek.lane⟩,(save 223 (by decide)).trans R.stride,?_,?_,
        (save 227 (by decide)).trans R.one⟩
      · change Bin.eval .add (u.reg 230) (u.reg 223) = _
        rw [(save 230 (by decide)).trans R.peek.base,(save 223 (by decide)).trans R.stride,wAdd]
      · change Bin.eval .add (u.reg 225) (u.reg 227) = _
        rw [(save 225 (by decide)).trans R.dest,(save 227 (by decide)).trans R.one,wAdd]
      · change Bin.eval .sub (u.reg 226) (u.reg 227) = _
        rw [(save 226 (by decide)).trans R.count,(save 227 (by decide)).trans R.one,
          wSub W.steps (by omega)]; rfl
    have room := W.dest
    have hD (i : ℕ) : p+(i+1)*step = p+step+i*step := by rw [Nat.succ_mul]; omega
    have W' : Room b q (p+step) (d+1) m step packet stride := by
      refine ⟨?_,by omega,by have := W.steps; omega,?_⟩
      · intro i hi; simpa [hD] using W.fits (i+1) (by omega)
      · intro i hi
        rw [← hD]
        have := W.disjoint (i+1) (by omega)
        omega
    have img' (i : Fin m) : Enc (Image.codec e) w (word b (p+step+i.val*step+packet*stride))
        lane (v i.succ) := by
      have hh := W.disjoint (i.val+1) (by have := i.isLt; omega)
      have hb := W.fits (i.val+1) (by have := i.isLt; omega)
      rw [hD] at hh hb
      intro x
      rw [hit,show slot (Image.codec e) (word b (p+step+i.val*step+packet*stride)) x =
        word b (p+step+i.val*step+packet*stride+(e x).val) from wAdd _ _,wmem]
      have hn : word b (p+step+i.val*step+packet*stride+(e x).val) ≠ word b d := by
        intro h
        have h := congrArg Fin.val h
        have := (e x).isLt
        rw [word_exact (by omega),word_exact (by omega)] at h
        omega
      rw [State.write_ne _ _ hn,← hD,← show slot (Image.codec e)
        (word b (p+(i.val+1)*step+packet*stride)) x =
          word b (p+(i.val+1)*step+packet*stride+(e x).val) from wAdd _ _]
      exact img i.succ x
    obtain ⟨t,rest,hT,frame⟩ := ih R' W' (fun i => v i.succ) img'
    have hx : Exec (code q) s (ticks q (m+1)) t := by
      rw [show ticks q (m+1) = 1+((4+7*q)+increment.length)+1+ticks q m by
        simp only [ticks,increment,List.length_cons,List.length_nil]; ring]
      exact .more (R.count ▸ wNonzero W.steps (by omega)) (.seq hp (block_exec _ _)) rest
    refine ⟨t,hx,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.val_zero,Nat.add_zero]
        rw [frame _ (Or.inl (by rw [word_exact (by omega)]; omega)),wmem,State.write_eq]
      | succ k =>
        rw [show d+k.succ.val = d+1+k.val by rw [Fin.val_succ]; omega]
        exact hT k
    · intro x hx
      rw [frame x (by omega),wmem]
      apply State.write_ne
      intro he
      rw [he,word_exact (by omega)] at hx
      omega

end WMI.PivotCache.URead
