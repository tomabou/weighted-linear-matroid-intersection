import WMI.SearchSpliceLanes

/-! # Gathering all emitted stripes of one caller -/
namespace WMI.Search.Splice
open WMI.RAM WMI.Search.Cross

variable {b k n L j i p a u d v q : ℕ} {s t y : State b} {xs ys : List ℕ} {rs : Parts}
variable {C : Slots b} {src out ptr count tableBase limit : ℕ}
variable {packets : List Packet} {tokens : List Token}

def NamedRows (C : Slots b) (j : ℕ) (rs : Parts) :=
  ∀ h i, Lane rs h i → ∃ x ∈ C.cols, C.chunk x = j+h ∧ (C.lane x).val = i

def cross (C : Slots b) (j : ℕ) (rs : Parts) :=
  (positions C.L j rs).map (fun m => Token.cross (C.node m))

theorem cross_length (C : Slots b) (j : ℕ) (rs : Parts) :
    (cross C j rs).length = bits rs := by rw [cross,List.length_map,pos_length]

theorem one_stripe
    (h : Ready C s tableBase src n out ptr count ((xs.length::xs)++ys))
    (whereAt : Stripe C s tableBase j (k+1)) (named : Named C j xs)
    (small : k+1 < 2^b) (fit : out+2*xs.length < 2^b) :
    ∃ t, Exec stripe s (15*xs.length+5) t ∧ Done s t out (names C j xs) ∧
      Ready C t tableBase src n (out+2*xs.length) (ptr+1+xs.length) (count+xs.length) ys ∧
      Stripe C t tableBase (j+1) k := by
  let u := execute header s
  have num : u.reg 83 = word b xs.length := by
    change s.mem (s.reg 78) = _
    rw [h.input,h.data.1]
  have input : u.reg 78 = word b (ptr+1) := by
    change Bin.eval .add (s.reg 78) (s.reg 79) = _
    rw [h.input,h.one,Parser.add]
  have next : Ready C u tableBase src n out (ptr+1) count (xs++ys) :=
    transfer (ys:=[xs.length]) h rfl rfl
      ⟨h.upper,h.left,h.dest,h.base,h.k,h.width,input,h.one,h.written⟩
  obtain ⟨v,he,written,ready,place⟩ :=
    fill next (k:=k+1) ⟨whereAt.base,whereAt.todo⟩ named num fit
  let t := execute bump v
  refine ⟨t,?_,done_pre (t:=u) rfl (done_same (s:=v) rfl written),?_,⟨?_,?_⟩⟩
  · rw [show 15*xs.length+5=header.length+(15*xs.length+1+bump.length) by
      simp [header,bump];omega]
    exact .seq (block_exec _ _) (.seq he (block_exec _ _))
  · exact ⟨⟨ready.upper,ready.left,ready.dest,ready.base,ready.k,ready.width,
      ready.input,ready.one,ready.written⟩,written_same (s:=v) rfl ready.data,
      ready.table.same rfl,ready.low,ready.gap,ready.fit,ready.stripes⟩
  · change Bin.eval .add (v.reg 81) (v.reg 77) = _
    rw [place.base,ready.width,Parser.add,Nat.succ_mul j];congr 1;omega
  · change Bin.eval .sub (v.reg 82) (v.reg 79) = _
    rw [place.todo,ready.one,Parser.sub (by omega) small,Nat.add_sub_cancel]

theorem gather (h : Ready C s tableBase src n out ptr count (encode rs++ys))
    (whereAt : Stripe C s tableBase j rs.length)
    (named : NamedRows C j rs)
    (small : rs.length < 2^b) (fit : out+2*bits rs < 2^b) :
    ∃ t, Exec stripes s (7*rs.length+15*bits rs+1) t ∧ Done s t out (cross C j rs) ∧
      Ready C t tableBase src n (out+2*bits rs) (ptr+(encode rs).length) (count+bits rs) ys := by
  induction rs generalizing s j out ptr count with
  | nil => exact ⟨s,.stop whereAt.todo,⟨trivial,fun _ _ => rfl⟩,h⟩
  | cons js rs ih =>
    rw [bits_cons] at fit
    rw [List.length_cons] at small whereAt
    have flag : s.reg 82 ≠ word b 0 := by rw [whereAt.todo];exact Emit.nz (by omega) small
    have data : encode (js::rs)++ys = (js.length::js)++(encode rs++ys) := by
      rw [encode,List.flatMap_cons,List.append_assoc];rfl
    rw [data] at h
    obtain ⟨y,run,done,now,place⟩ :=
      one_stripe h whereAt (fun i hi => named 0 i hi) small (by omega)
    have more : NamedRows C (j+1) rs := by
      intro l i hi
      rw [show j+1+l = j+(l+1) by omega]
      exact named (l+1) i hi
    obtain ⟨t,loop,rest,last⟩ := ih now place more (by omega) (by omega)
    rw [bits_cons,List.length_cons]
    refine ⟨t,?_,?_,?_⟩
    · rw [show 7*(rs.length+1)+15*(js.length+bits rs)+1 =
        1+(15*js.length+5)+1+(7*rs.length+15*bits rs+1) by omega]
      exact .more flag run loop
    · rw [cross,positions,List.map_append,List.map_map]
      have eq : (names C j js).length=js.length := by simp [names]
      exact done.join (by rw [eq];exact rest) (by rw [eq];omega)
    · rw [show out+2*(js.length+bits rs)=out+2*js.length+2*bits rs by omega,
        show count+(js.length+bits rs)=count+js.length+bits rs by omega]
      have enc : (encode (js::rs)).length=1+js.length+(encode rs).length := by
        rw [encode_length,encode_length,List.length_cons,bits_cons];omega
      rw [enc,show ptr+(1+js.length+(encode rs).length)=ptr+1+js.length+(encode rs).length by omega]
      exact last

theorem consume (h : Ready C s tableBase src n out ptr count (encode rs++ys))
    (len : rs.length = C.k) (clean : C.Clean rs)
    (fit : out+2*bits rs < 2^b) :
    ∃ t, Exec expand s (7*C.k+15*bits rs+3) t ∧ Done s t out (cross C 0 rs) ∧
      Ready C t tableBase src n (out+2*bits rs) (ptr+(encode rs).length) (count+bits rs) ys := by
  let u := execute setup s
  have init : Stripe C u tableBase 0 rs.length := by
    rw [len]
    exact ⟨by rw [Nat.zero_mul,Nat.mul_zero,Nat.add_zero];exact h.base,h.k⟩
  have ready : Ready C u tableBase src n out ptr count (encode rs++ys) :=
    transfer (ys:=[]) h rfl rfl
      ⟨h.upper,h.left,h.dest,h.base,h.k,h.width,h.input,h.one,h.written⟩
  have order : NamedRows C 0 rs := by
    intro j i hi; rw [Nat.zero_add];exact clean.2 j i hi
  obtain ⟨t,he,done,post⟩ := gather ready init order (by rw [len];exact h.stripes) fit
  refine ⟨t,?_,done_pre (t:=u) rfl done,post⟩
  rw [show 7*C.k+15*bits rs+3 = setup.length+(7*rs.length+15*bits rs+1) by simp [setup,len];omega]
  exact .seq (block_exec _ _) he

end WMI.Search.Splice
