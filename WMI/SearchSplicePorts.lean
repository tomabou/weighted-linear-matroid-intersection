import WMI.SearchSplicePadding

/-!
# One ISA program from packed operands to all mixed calls

The cap-dependent high stream is an input to this cut, not an
assumption about the accepted epoch. The crossing lists and all their
sizes are computed by the command. The lower stream has exactly one
copy of every inherited marker in order, and at most one crossing
per target.
-/
namespace WMI.Search.Splice
open WMI.RAM WMI.Search.Cross

variable {b k n L j i p a u d v q : ℕ} {s t y : State b} {xs ys : List ℕ} {rs : Parts}
variable {C : Slots b} {src out ptr count tableBase limit : ℕ}
variable {packets : List Packet} {tokens : List Token}

variable {z c da w : ℕ}

def command := Cmd.seq Cross.Filter.command code

def cost (b d n k w count : ℕ) :=
  Cross.Filter.cost b d n k w + 15*count+7*(n*k)+15*(k*b)+4

structure Work (C : Slots b) (s : State b) (p a tableBase src out : ℕ)
    (packets : List Packet) : Prop where
  upper : s.reg 72 = word b src
  left : s.reg 73 = word b packets.length
  dest : s.reg 74 = word b out
  base : s.reg 75 = word b tableBase
  k : s.reg 76 = word b C.k
  width : s.reg 77 = word b (2*C.L)
  table : columns C s tableBase
  low : tableBase+2*(C.k*C.L) ≤ p
  stream : Lanes.Written s src (words request packets)
  room : src+2*packets.length ≤ p
  widthOK : 30 < 2^b
  gap : a+((Mask.queries packets).length*C.k+C.k*b) ≤ out
  capacity : out+2*(packets.length+C.k*b) < 2^b

theorem kept {clocks : ℕ} (run : Exec Cross.code s clocks t)
    (j : Reg) (which : j = 44 ∨ 72 ≤ j.val) : t.reg j=s.reg j := by
  have ne (u : Reg) (le : u < 44 ∨ (44 < u ∧ u < 72)) : j ≠ u := by
    rintro rfl
    rcases which with rfl|h
    · revert le;decide
    · have : (72:Reg).val ≤ j.val := h
      have sm : j < (72:Reg) := by
        rcases le with e|e
        · exact lt_trans e (by decide)
        · exact e.2
      exact Nat.not_lt_of_ge this sm
  apply PivotCache.Move.Preserves.value run
  simp only [Cross.code,remember,Mask.rectangle,Mask.stripe,Mask.code,Mask.body,prepare,allRows,
    row,Cross.setup,Cross.walk,across,Cross.start,Lanes.enumerate,Lanes.extract,Lanes.setup,
    Lanes.bisect,Lanes.emit,finish,Cross.step,block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)

theorem Work.after (h : Work C s p a tableBase src out packets)
    (inp : Cross.Filter.Inputs s p (Mask.queries packets).length C.k a d z c da w)
    (clear : Padding C s (Mask.queries packets).length c w) :
    let n := (Mask.queries packets).length
    ∃ t cpu rs, Exec Cross.Filter.command s cpu t ∧
      cpu+1 ≤ Cross.Filter.cost b d n C.k w ∧
      Args C t tableBase src out a rs packets ∧ rs.length=n*C.k ∧ bits rs ≤ C.k*b ∧
      (∀ z : Word b, z.val < p → t.mem z=s.mem z) ∧
      rs = rows t p n C.k n ∧
      ∃ u : State b, (∀ j < C.k*n, u.mem (word b (p+j)) =
        Cross.Filter.available s z c da w j) ∧
        (∀ j < C.k, ∀ i : Fin b, Mask.samples t i (p+j*n) n =
          Mask.hits false (Mask.samples u i (p+j*n) n)) := by
  intro n
  obtain ⟨u,filterRun,args,fr,ans⟩ := Cross.Filter.run_filter inp
  obtain ⟨t,cpu,go,hc,ptr,written,masks,post⟩ := Cross.exec args
  let rs := rows t p n C.k n
  have limited : bits rs ≤ C.k*b := bits_le (Cross.limited masks)
  have order : Aligned C rs packets := ((clear.valid ans).sweep masks).ordered
  have size : rs.length=n*C.k := rows_length _ _ _ _ _
  have register (j : Reg) (hj : j=44 ∨ 72 ≤ j.val) : t.reg j=s.reg j := by
    rw [kept go _ hj,Cross.Filter.preserve filterRun _ (by rcases hj with rfl|h;decide;omega)]
  have sep := inp.separate
  have gap := h.gap
  have cap := h.capacity
  have frame (z : Word b) (hz : z.val < p) : t.mem z=s.mem z :=
    (post z (.inl hz) (.inl (by omega))).trans (fr z (.inl hz))
  have widthK : C.k < 2^b := inp.stripes ▸ (s.reg 6).isLt
  have hi : p < 2^b := by omega
  have low := h.low
  have room := h.room
  refine ⟨t,_,rs,.seq filterRun go,?_,?_,size,limited,frame,rfl,?_⟩
  · unfold Cross.Filter.cost
    unfold n at *
    omega
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,written,h.table.keep low hi frame,
      by omega,?_,widthK,?_,by omega,order,h.widthOK⟩
    · rw [register _ (by decide),h.upper]
    · rw [register _ (by decide),h.left]
    · rw [register _ (by decide),h.dest]
    · rw [register _ (by decide),h.base]
    · rw [register _ (by decide),h.k]
    · rw [register _ (by decide),h.width]
    · rw [register _ (by decide),inp.dest]
    · rw [encode_length,size]
      change a+(n*C.k+C.k*b) ≤ out at gap
      omega
    · apply write_frame h.stream (by rw [words_length];omega)
      intro i _ hh
      rw [words_length] at hh
      exact frame i (by omega)
  · exact ⟨u,ans,masks⟩

end WMI.Search.Splice
