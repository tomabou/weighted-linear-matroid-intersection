import WMI.SearchSpliceRows

/-! # Chronological stream to mixed low-call tape, one upper packet at a time -/
namespace WMI.Search.Splice
open WMI.RAM WMI.Search.Cross

variable {b k n L j i p a u d v q : ℕ} {s t y : State b} {xs ys : List ℕ} {rs : Parts}
variable {C : Slots b} {src out ptr count tableBase limit : ℕ}
variable {packets : List Packet} {tokens : List Token}

def emitHead (C : Slots b) (rs : Parts) : Packet → List Token
  | .frame e => [.keep e]
  | .seed v => [.plain v]
  | .row _ => cross C 0 (rs.take C.k)

def tail (C : Slots b) (rs : Parts) : Packet → Parts
  | .frame _ | .seed _ => rs
  | .row _ => rs.drop C.k

theorem split {x : Packet} (aligned : Aligned C rs (x::packets)) :
    assemble C rs (x::packets) = emitHead C rs x ++ assemble C (tail C rs x) packets ∧
    Aligned C (tail C rs x) packets := by
  cases x with
  | frame | seed => exact ⟨rfl,aligned⟩
  | row => exact ⟨rfl,aligned.2.2⟩

def fee (rs : Parts) := 7*rs.length + 15*bits rs

theorem fee_add (us vs : Parts) : fee (us++vs) = fee us + fee vs := by
  rw [fee,fee,fee,List.length_append,bits_append];omega

def Progress (C : Slots b) (s : State b) (tableBase src n out _ptr count : ℕ)
    (rs : Parts) (x : Packet) :=
  let calls := emitHead C rs x
  let rem := tail C rs x
  ∃ t clocks p', Exec (.branch 86 expand (block push)) s clocks t ∧
    clocks+fee rem ≤ 6+fee rs ∧
    Done s t out calls ∧ Ready C t tableBase src n
      (out+2*calls.length) p' (count+calls.length) (encode rem)

theorem pass {x : Packet} {e : Token}
    (h : Ready C s tableBase src n out ptr count (encode rs))
    (frame : emitHead C rs x = [e]) (same : tail C rs x = rs)
    (arg : s.reg 84 = word b (tag e).1) (name : s.reg 85 = word b (tag e).2)
    (flag : s.reg 86 = word b 0)
    (fit : out+2*(emitHead C rs x).length < 2^b) :
    Progress C s tableBase src n out ptr count rs x := by
  rw [frame,List.length_singleton] at fit
  obtain ⟨done,post⟩ := h.push (tok:=e) fit arg name
  unfold Progress
  rw [frame,same]
  exact ⟨_,_,_,.no flag (block_exec _ _),le_rfl,done,post⟩

theorem execute_head {x : Packet}
    (h : Ready C s tableBase src n out ptr count (encode rs))
    (aligned : Aligned C rs (x::packets))
    (kind : s.reg 84 = word b (request x).1) (name : s.reg 85 = word b (request x).2)
    (flag : s.reg 86 = Bin.eval .eq (s.reg 84) (word b 20))
    (fit : out+2*(emitHead C rs x).length < 2^b) (width : 30 < 2^b) :
    Progress C s tableBase src n out ptr count rs x := by
  cases x with
  | frame e =>
    apply pass (e:=.keep e) h rfl rfl kind name _ fit
    have low : (request (.frame e)).1 ≤ 11 := Parser.kind_le e
    rw [flag,kind,Bin.eval,word_exact (by omega),word_exact (by omega),ite_eq_right (by omega)]
  | seed v =>
    apply pass (e:=.plain v) h rfl rfl kind name _ fit
    have low : (request (.seed v)).1 < 20 := by
      rcases v with ⟨_|_,g⟩|⟨_|_,g⟩ <;> simp [request,tag,Emit.knd]
    rw [flag,kind,Bin.eval,word_exact (by omega),word_exact (by omega),ite_eq_right (by omega)]
  | row v =>
    have nz : s.reg 86 ≠ word b 0 := by
      rw [flag,kind,show (request (.row v)).1=20 from rfl,Bin.eval,ite_eq_left rfl]
      exact Emit.nz (by decide) (by omega)
    obtain ⟨le,clean,_⟩ := aligned
    let left := rs.take C.k
    let right := rs.drop C.k
    have len : left.length=C.k := by unfold left;rw [List.length_take,min_eq_left le]
    have total : left++right=rs := List.take_append_drop _ _
    have eq : encode rs=encode left++encode right := by
      simpa [encode] using congrArg encode total.symm
    rw [eq] at h
    rw [emitHead,cross_length] at fit
    obtain ⟨t,run,done,ready⟩ := consume h len clean fit
    unfold Progress
    dsimp only [emitHead,tail]
    rw [cross_length]
    refine ⟨t,_,_,.yes nz run,?_,done,ready⟩
    have price : fee rs = fee left + fee right := by rw [←fee_add,total]
    rw [price,show fee left = 7*C.k+15*bits left by rw [fee,len]]
    change 1+(7*C.k+15*bits left+3)+1+fee right ≤ _
    omega

structure Input (C : Slots b) (s : State b) (tableBase src out ptr count : ℕ)
    (rs : Parts) (packets : List Packet) : Prop extends
    Ready C s tableBase src packets.length out ptr count (encode rs) where
  stream : Lanes.Written s src (words request packets)
  room : src+2*packets.length ≤ out
  ordered : Aligned C rs packets
  widthOK : 30 < 2^b

theorem jump {x : Packet}
    (h : Input C s tableBase src out ptr count rs (x::packets))
    (fit : out+2*(emitHead C rs x).length < 2^b) :
    let calls := emitHead C rs x
    let rem := tail C rs x
    ∃ t clocks p', Exec next s clocks t ∧ clocks+fee rem ≤ 13+fee rs ∧
      Done s t out calls ∧ Input C t tableBase (src+2)
      (out+2*calls.length) p' (count+calls.length) rem packets := by
  intro calls rem
  let u := execute ahead s
  have gap := h.room
  rw [List.length_cons] at gap
  have width := h.widthOK
  have hh := h.fit
  have src' : u.reg 72 = word b (src+2) := by
    change Bin.eval .add (Bin.eval .add (s.reg 72) (s.reg 79)) (s.reg 79) = _
    rw [h.upper,h.one,Parser.add,Parser.add]
  have rem' : u.reg 73 = word b packets.length := by
    change Bin.eval .sub (s.reg 73) (s.reg 79) = _
    rw [h.left,h.one,List.length_cons,Parser.sub (by omega) (by omega),Nat.add_sub_cancel]
  have now : Ready C u tableBase (src+2) packets.length out ptr count (encode rs) :=
    transfer (ys:=[]) h.toReady rfl rfl
      ⟨src',rem',h.dest,h.base,h.k,h.width,h.input,h.one,h.written⟩
  have k : u.reg 84 = word b (request x).1 := by
    change s.mem (s.reg 72) = _
    rw [h.upper];exact h.stream.1
  have d : u.reg 85 = word b (request x).2 := by
    change s.mem (Bin.eval .add (s.reg 72) (s.reg 79)) = _
    rw [h.upper,h.one,Parser.add];exact h.stream.2.1
  obtain ⟨t,cpu,p',he,price,done,post⟩ := execute_head now h.ordered k d rfl fit width
  refine ⟨t,_,p',.seq (block_exec _ _) he,?_,done_pre (t:=u) rfl done,
    ⟨post,?_,by omega,(split h.ordered).2,width⟩⟩
  · rw [show ahead.length=7 from rfl]
    unfold rem;omega
  · have stream : Lanes.Written u (src+2) (words request packets) :=
      written_same (s:=s) rfl h.stream.2.2
    apply write_frame stream (by rw [words_length];omega)
    intro i _ hi
    rw [words_length] at hi
    exact done.2 i (.inl (by omega))

end WMI.Search.Splice
