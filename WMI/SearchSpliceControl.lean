import WMI.SearchSpliceHead

/-! # Assembly proof for arbitrary interleaving of markers and callers -/
namespace WMI.Search.Splice
open WMI.RAM WMI.Search.Cross

variable {b k n L j i p a u d v q : ℕ} {s t y : State b} {xs ys : List ℕ} {rs : Parts}
variable {C : Slots b} {src out ptr count tableBase limit : ℕ}
variable {packets : List Packet} {tokens : List Token}

theorem run_scan (h : Input C s tableBase src out ptr count rs packets)
    (fit : out+2*(assemble C rs packets).length < 2^b) :
    let calls := assemble C rs packets
    ∃ t cpu, Exec scan s cpu t ∧ cpu ≤ 15*packets.length + fee rs + 1 ∧
      Done s t out calls ∧ t.reg 80 = word b (count+calls.length) := by
  induction packets generalizing s src out ptr count rs with
  | nil => exact ⟨s,1,.stop h.left,by omega,⟨trivial,fun _ _ => rfl⟩,h.written⟩
  | cons x xs ih =>
    have gap := h.room;have old := h.fit
    rw [List.length_cons] at gap
    have flag : s.reg 73 ≠ word b 0 := by
      rw [h.left,List.length_cons]
      exact Emit.nz (by omega) (by omega)
    rw [(split h.ordered).1,List.length_append] at fit
    obtain ⟨y,cpu,p',he,hc,done,post⟩ := jump h (by omega)
    obtain ⟨t,n,run,hk,rest,ct⟩ := ih post (by omega)
    dsimp only
    rw [(split h.ordered).1,List.length_append,List.length_cons]
    exact ⟨t,_,.more flag he run,by omega,done.join rest post.fit,by rw [ct,Nat.add_assoc]⟩

structure Args (C : Slots b) (s : State b) (tableBase src out ptr : ℕ)
    (rs : Parts) (packets : List Packet) : Prop where
  upper : s.reg 72 = word b src
  left : s.reg 73 = word b packets.length
  dest : s.reg 74 = word b out
  base : s.reg 75 = word b tableBase
  k : s.reg 76 = word b C.k
  width : s.reg 77 = word b (2*C.L)
  input : s.reg 44 = word b ptr
  data : Lanes.Written s ptr (encode rs)
  table : columns C s tableBase
  low : tableBase+2*(C.k*C.L) ≤ out
  gap : ptr+(encode rs).length ≤ out
  stripes : C.k < 2^b
  stream : Lanes.Written s src (words request packets)
  room : src+2*packets.length ≤ out
  ordered : Aligned C rs packets
  widthOK : 30 < 2^b

theorem exec (h : Args C s tableBase src out ptr rs packets)
    (fit : out+2*(interpret C.chunk C.lane C.cols C.k rs packets).length < 2^b) :
    let calls := interpret C.chunk C.lane C.cols C.k rs packets
    ∃ t cpu, Exec code s cpu t ∧ cpu ≤ 15*packets.length+fee rs+4 ∧
      Done s t out calls ∧ (t.reg 80).val = calls.length := by
  rw [← aligned h.ordered] at fit ⊢
  let u := execute init s
  have start : Input C u tableBase src out ptr 0 rs packets :=
    ⟨⟨⟨h.upper,h.left,h.dest,h.base,h.k,h.width,h.input,rfl,rfl⟩,
       written_same (s:=s) rfl h.data,h.table.same rfl,h.low,h.gap,by omega,h.stripes⟩,
     written_same (s:=s) rfl h.stream,h.room,h.ordered,h.widthOK⟩
  obtain ⟨t,cpu,run,hc,done,ct⟩ := run_scan start fit
  refine ⟨t,_,.seq (block_exec _ _) run,?_,done_pre (t:=u) rfl done,?_⟩
  · rw [show init.length=3 from rfl];omega
  · rw [ct,Nat.zero_add,word_exact (by omega)]

theorem script_bound (C : Slots b) (rs : Parts) (xs : List Packet)
    (h : Aligned C rs xs) : (assemble C rs xs).length ≤ xs.length+bits rs := by
  induction xs generalizing rs with
  | nil => simp [assemble]
  | cons x xs ih =>
    obtain ⟨eq,tail⟩ := split h
    rw [eq,List.length_append,List.length_cons]
    have rest := ih _ tail
    cases x with
    | frame | seed =>
      simp only [emitHead,List.length_singleton,Splice.tail] at rest ⊢
      omega
    | row =>
      simp only [emitHead,cross_length,Splice.tail] at rest ⊢
      have sum : bits (rs.take C.k)+bits (rs.drop C.k)=bits rs := by
        rw [←bits_append,List.take_append_drop]
      omega

end WMI.Search.Splice
