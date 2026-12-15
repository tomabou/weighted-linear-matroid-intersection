import WMI.SearchCrossLayout

/-! # Scattering row-major stripe lengths and indices -/
namespace WMI.Search.Cross
open WMI.RAM WMI.Search.Lanes

variable {b n p a k q d u : ℕ} {s t y : State b} {xs ys : List ℕ}

structure Window (s : State b) (d n p k a : ℕ) : Prop where
  stride : (s.reg 1).val = 2^d
  dest : s.reg 2 = word b a
  size : s.reg 7 = word b n
  ptr : s.reg 45 = word b p
  rem : s.reg 46 = word b k

structure Scale (b d : ℕ) : Prop where
  width : 1 < b
  fit : 2^d < b
  span : b ≤ 2^d*2

theorem one (h : Window s d n p (k+1) a) (scale : Scale b d)
    (todo : k+1 < 2^b)
    (space : a+1+(indices (s.mem (word b p))).length < 2^b) :
    let js := indices (s.mem (word b p))
    ∃ t, Exec across s (js.length * rate d + 10) t ∧
      Record s t a (js.length :: js) ∧ Window t d n (p+n) k (a+1+js.length) := by
  intro js
  change a+1+js.length < 2^b at space
  let y := execute start s
  have addr : y.reg 2 = word b (a+1) := by
    change Bin.eval .add (s.reg 2) (word b 1) = _
    rw [h.dest,Parser.add]
  have inptr : (y.reg 2).val = a+1 := by rw [addr,word_exact (by omega)]
  have mask : y.reg 0 = s.mem (word b p) := by
    change s.mem (s.reg 45) = _
    rw [h.ptr]
  have flags : Occupied (y.reg 0) js := by rw [mask];exact full _
  obtain ⟨z,run,_,stride,out,wrote,fr⟩ :=
    enumerate_exact y js d scale.width flags h.stride scale.fit scale.span (by rw [inptr];exact space)
  rw [inptr] at out wrote fr
  let t := execute finish z
  have a2 : z.reg 2 = word b (a+1+js.length) := by rw [← out,word_round]
  have dest : z.reg 47 = word b a := (enumerate_keeps run _ (by decide)).trans h.dest
  have inc : z.reg 48 = word b 1 := enumerate_keeps run _ (by decide)
  have diff : t.reg 49 = word b js.length := by
    change Bin.eval .sub (Bin.eval .sub (z.reg 2) (z.reg 47)) (z.reg 48) = _
    rw [a2,dest,inc,Parser.sub (by omega) space,Parser.sub (by omega) (by omega)]
    congr 1;omega
  have mem : t.mem = (z.write (word b a) (word b js.length)).mem := by
    change (z.write (z.reg 47) (t.reg 49)).mem = _
    rw [dest,diff]
  have set (i : Word b) (ne : i.val ≠ a) : t.mem i = z.mem i := by
    rw [mem,State.write_ne]
    intro e; apply ne
    rw [e,word_exact (by omega)]
  have slots : z.reg 7 = word b n := (enumerate_keeps run _ (by decide)).trans h.size
  refine ⟨t,?_,⟨?_,?_,?_⟩,⟨?_,a2,slots,?_,?_⟩⟩
  · rw [show js.length * rate d + 10 =
      start.length + ((js.length * (9*(d+1)+11)+1)+finish.length) by
      simp [rate,start,finish];omega]
    exact .seq (block_exec _ _) (.seq run (block_exec _ _))
  · rw [List.length_cons,show a+(js.length+1) = a+1+js.length by omega];exact a2
  · exact ⟨by rw [mem,State.write_eq],write_frame wrote space (fun i hi _ => set _ (by omega))⟩
  · intro i hi
    rw [List.length_cons] at hi
    exact (set i (by omega)).trans (fr i (by omega))
  · exact (congrArg Fin.val stride).trans h.stride
  · change Bin.eval .add (z.reg 45) (z.reg 7) = _
    rw [slots,(enumerate_keeps run 45 (by decide)).trans h.ptr,Parser.add]
  · change Bin.eval .sub (z.reg 46) (z.reg 48) = _
    rw [inc,(enumerate_keeps run 46 (by decide)).trans h.rem,Parser.sub (by omega) todo,
      Nat.add_sub_cancel]

theorem stripes (h : Window s d n p k a) (scale : Scale b d) (todo : k < 2^b)
    (sep : p+k*n < a+n) (space : a+(encode (chunks s p n k)).length < 2^b) :
    let rs := chunks s p n k
    ∃ t, Exec walk s (12*k+bits rs*rate d+1) t ∧
      Record s t a (encode rs) ∧ (t.reg 1).val=2^d := by
  induction k generalizing s p a with
  | zero =>
    simp only [chunks,bits,List.map_nil,List.sum_nil,Nat.zero_mul,Nat.mul_zero]
    exact ⟨s,.stop h.rem,⟨h.dest,trivial,fun _ _ => rfl⟩,h.stride⟩
  | succ k ih =>
    let js := indices (s.mem (word b p))
    let rs := chunks s (p+n) n k
    change a+((js.length::js)++encode rs).length < 2^b at space
    rw [List.length_append,List.length_cons] at space
    rw [Nat.succ_mul] at sep
    have flag : s.reg 46 ≠ word b 0 := by rw [h.rem];exact Emit.nz (by omega) todo
    obtain ⟨y,run,written,next⟩ := one h scale todo (by change a+1+js.length < _;omega)
    change Record s y a (js.length :: js) at written
    change Window y d n (p+n) k (a+1+js.length) at next
    have rem : chunks y (p+n) n k = rs :=
      chunks_frame (a:=a) (by omega) (by omega) (fun z hz => written.2.2 z (.inl hz))
    have recur := ih next (by omega) (by omega) (by rw [rem];omega)
    dsimp only at recur
    rw [rem] at recur
    obtain ⟨t,loop,rest,stride⟩ := recur
    change ∃ t, Exec walk s (12*(k+1)+bits (js::rs)*rate d+1) t ∧
      Record s t a ((js.length::js) ++ encode rs) ∧ _
    have sum : bits (js::rs) = js.length+bits rs := rfl
    refine ⟨t,?_,written.append ?_ ?_,stride⟩
    · rw [sum,Nat.add_mul,show 12*(k+1)+(js.length*rate d+bits rs*rate d)+1 =
        1+(js.length*rate d+10)+1+(12*k+bits rs*rate d+1) by omega]
      exact .more flag run loop
    · rw [List.length_cons,show a+(js.length+1)=a+1+js.length by omega];exact rest
    · rw [List.length_cons];omega

end WMI.Search.Cross
