import WMI.GXRankRead

/-!
# Stable machine sorting of the post-adjustment priorities

The source order and unsigned keys are extracted, not assumed.
The result is a bijection on the physical records.  The original
four-word tape is framed; the new order lives entirely in scratch.
-/
namespace WMI.GX.Net.Physical.Book.Link.Rank
open WMI.RAM WMI.Cost WMI.Cost.Radix

variable {b p a q n i : ℕ} {s t : State b} {es : List Adjust.Entry}

def initSort := Cmd.seq initCode stage
def sortCode := Cmd.seq initSort (schedule 8)
def initTicks (n : ℕ) := (4*n.log2+15) + (7+(11*n+1))
def sortTicks (n : ℕ) := initTicks n + (clocks n (base n)+4)*8

theorem load (h : Bounds b a p es.length) (tape : Adjust.Tape s a es)
    (keys : s.reg 240 = word b a) (count : s.reg 241 = word b es.length)
    (loc : s.reg 242 = word b p) :
    ∃ t, Exec initSort s (initTicks es.length) t ∧
      ABI t (region p es.length) es.length (base es.length) 0 (base es.length-1) ∧
      t.reg 190 = word b (baseBits es.length) ∧
      Fields t p (region p es.length).keys 0 es ∧
      (∀ x : Word b, x.val < p ∨ last p es.length ≤ x.val → t.mem x = s.mem x) := by
  obtain ⟨u,e,abi,hw,mem⟩ := start_run h count loc
  have room := h.cells
  have args : Reading (execute openTape u) a es.length p (region p es.length).keys 0 :=
    ⟨(preserved e (j:=240) (by decide)).trans keys,
     (preserved e (j:=241) (by decide)).trans count,abi.src,abi.keys,rfl,rfl,rfl⟩
  have hm : (execute openTape u).mem = s.mem := mem
  have tp : Adjust.Tape (execute openTape u) a es :=
    tape_below tape (h.above.trans_lt (by omega)) (fun x _ => congrFun hm x)
  obtain ⟨t,et,filled,fr⟩ := read_all args tp h.above
    (by change p+es.length ≤ p+es.length+es.length+base es.length;omega) h.fits
  have ex : Exec stage u (7+(11*es.length+1)) t := .seq (block_exec _ _) et
  refine ⟨t,.seq e ex,?_,(preserved ex (j:=190) (by decide)).trans hw,filled,?_⟩
  · exact ⟨(preserved ex (j:=130) (by decide)).trans abi.radix,
      (preserved ex (j:=131) (by decide)).trans abi.rows,
      (preserved ex (j:=132) (by decide)).trans abi.src,
      (preserved ex (j:=133) (by decide)).trans abi.dst,
      (preserved ex (j:=134) (by decide)).trans abi.count,
      (preserved ex (j:=135) (by decide)).trans abi.keys,
      (preserved ex (j:=136) (by decide)).trans abi.shift,
      (preserved ex (j:=137) (by decide)).trans abi.mask,
      (preserved ex (j:=138) (by decide)).trans abi.one,
      (preserved ex (j:=139) (by decide)).trans abi.zero⟩
  · intro x hx
    change x.val < p ∨ p+es.length+es.length+base es.length+es.length ≤ x.val at hx
    have hb : (region p es.length).keys = p+es.length+es.length+base es.length := rfl
    rw [fr _ (by omega) (by omega),hm]

def rawAt (es : List Adjust.Entry) (j : Fin es.length) := es[j].key.t
def Small (es : List Adjust.Entry) := ∀ j, rawAt es j < (base es.length)^8

structure ListOrder (s : State b) (p : ℕ) (es : List Adjust.Entry)
    (ord : Equiv.Perm (Fin es.length)) : Prop where
  sorted : Monotone (rawAt es ∘ ord)
  data : ∀ j : Fin es.length, s.mem (word b (p+j.val)) = word b (ord j).val
  keys : ∀ j : Fin es.length, s.mem (word b ((region p es.length).keys+j.val)) = word b (rawAt es j)

theorem sort (h : Bounds b a p es.length) (tape : Adjust.Tape s a es)
    (keys : s.reg 240 = word b a) (count : s.reg 241 = word b es.length)
    (loc : s.reg 242 = word b p) (small : Small es) :
    ∃ t ord, Exec sortCode s (sortTicks es.length) t ∧
      ListOrder t p es ord ∧ Adjust.Tape t a es ∧
      t.reg 135 = word b (region p es.length).keys ∧
      (∀ x : Word b, x.val < p ∨ last p es.length ≤ x.val → t.mem x = s.mem x) := by
  obtain ⟨u,e,abi,hw,filled,fr⟩ := load h tape keys count loc
  let n := es.length
  let key (j : Fin es.length) := word b (rawAt es j)
  have high (j : Fin es.length) : rawAt es j < 2^b := by
    have hl := small j
    rw [base,←Nat.pow_mul] at hl
    exact hl.trans_le (Nat.pow_le_pow_right (by decide) h.span)
  have hres : StableResidue key id (base n) 0 := by intro i j hij;simp [Nat.mod_one]
  have htie : StableTies key id := fun _ _ h _ => h
  have hsp : baseBits es.length*(0+8) ≤ b := by rw [Nat.zero_add]; exact h.span
  have ha : ABI u (region p n) n (2^baseBits n) (baseBits n*0) (2^baseBits n-1) := by
    rw [Nat.mul_zero];exact abi
  have hs (j : Fin n) : u.mem (word b ((region p n).src+j.val)) = word b (id j).val := by
    have hval := (filled j).1
    rw [Nat.zero_add] at hval
    exact hval
  obtain ⟨t,y,et,abt,_,ord,ks,mon,_,bij,frm⟩ :=
    schedule_exec (j:=0) (h:=baseBits n) (xs:=id) (key:=key) ha hw h.room
      (by unfold baseBits;omega) hsp hs (fun j => (filled j).2) hres htie Function.bijective_id
  have keep (x : Word b) (hx : x.val < p ∨ last p es.length ≤ x.val) : t.mem x = s.mem x := by
    have := Nat.two_pow_pos (baseBits es.length)
    apply (frm x ?_ ?_ ?_).trans (fr _ hx)
    all_goals
      simp only [region,n,last,base] at hx ⊢
      omega
  have ht := h.cells
  have tape' : Adjust.Tape t a es := tape_below tape (h.above.trans_lt (by omega))
    (fun x hx => keep _ (.inl (hx.trans_le h.above)))
  refine ⟨t,Equiv.ofBijective y bij,.seq e et,⟨?_,ord,ks⟩,tape',abt.keys,keep⟩
  intro i j hij
  have hh := mon hij
  change (word b (rawAt es (y i))).val % (base es.length)^8 ≤
    (word b (rawAt es (y j))).val % (base es.length)^8 at hh
  rw [word_exact (high _),word_exact (high _),Nat.mod_eq_of_lt (small _),
    Nat.mod_eq_of_lt (small _)] at hh
  exact hh

end WMI.GX.Net.Physical.Book.Link.Rank
