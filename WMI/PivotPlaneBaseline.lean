import WMI.PivotPlaneFlush

/-!
# Once-only cold initialization of a resident packed dictionary
The packed row stride is computed on the machine by a charged count of
chunks. The scalar image is read only at initialization, not at every
flush. Arbitrary dirty destination and scratch are allowed.
-/
namespace WMI.PivotCache.PlaneBaseline
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Packed.Load WMI.PivotCache.PlaneFlush
variable {F : Type} [Field F] {b q r n L dst : ℕ} {s : State b}
variable (enc : F ≃ Fin q) (cache : Cache F r n)

def countBody : Cmd := .seq (.op (.alu .lt 204 200 201))
  (.seq (.branch 204 (.op (.lit 200 0))
    (block [.alu .sub 200 200 201,.mov 200 200])) (.op (.alu .add 202 202 203)))

def countChunks : Cmd := .loop 200 countBody

def stage : List Op :=
  [.mov 140 12,.mov 200 13,.mov 201 17,.mov 203 16,.lit 202 0]

def setStride (q : ℕ) : List Op := [.lit 204 q,.alu .mul 142 202 204]

def code (q : ℕ) : Cmd :=
  .seq (block stage) (.seq countChunks (.seq (block (setStride q)) Rows.table))

private theorem count_exec {a : ℕ}
    (h₀ : s.reg 200 = word b n) (h₁ : s.reg 201 = word b L)
    (h₂ : s.reg 202 = word b a) (h₃ : s.reg 203 = word b 1)
    (hl : 0 < L) (hL : L < 2^b) (hn : n < 2^b) :
    ∃ t, Exec countChunks s (1+7*Rows.parts n L) t ∧
      t.reg 202 = word b (a+Rows.parts n L) ∧ t.mem = s.mem := by
  induction n using Nat.strong_induction_on generalizing a s with
  | h n ih =>
    by_cases hn' : n=0
    · subst n
      rw [Rows.parts_zero hl]
      exact ⟨s,.stop h₀,by simpa using h₂,rfl⟩
    let v := (Op.alu .lt 204 200 201).exec s
    have hv : v.reg 204 = word b (if n<L then 1 else 0) := by
      change Bin.eval .lt (s.reg 200) (s.reg 201) = _
      rw [h₀,h₁,Bin.eval,word_exact hn,word_exact hL]
    obtain ⟨u,hu,hrem,ha,hl',h1',hmem⟩ : ∃ u,
        Exec (.branch 204 (.op (.lit 200 0)) (block [.alu .sub 200 200 201,.mov 200 200])) v 3 u ∧
        u.reg 200 = word b (n-min n L) ∧ u.reg 202 = word b a ∧ u.reg 201 = word b L ∧
        u.reg 203 = word b 1 ∧ u.mem = s.mem := by
      by_cases H : n<L
      · have hNZ := wNonzero (show 1 < 2^b by omega) (by decide : 0<(1:ℕ))
        rw [ite_eq_left H] at hv
        exact ⟨_,.yes (hv ▸ hNZ) .op,by simp [Nat.min_eq_left H.le,Op.exec],h₂,h₁,h₃,rfl⟩
      · rw [ite_eq_right H] at hv
        refine ⟨_,.no hv (block_exec _ _),?_,h₂,h₁,h₃,rfl⟩
        change Bin.eval .sub (s.reg 200) (s.reg 201) = _
        rw [h₀,h₁,wSub hn (by omega),Nat.min_eq_right (by omega)]
    let w := (Op.alu .add 202 202 203).exec u
    have hcount : w.reg 202 = word b (a+1) := by
      change Bin.eval .add (u.reg 202) (u.reg 203) = _
      rw [ha,h1',wAdd]
    have hs : n-min n L<n := by omega
    obtain ⟨t,he,hR,hM⟩ := ih _ hs (s:=w) (a:=a+1) hrem hl' hcount h1' (hs.trans hn)
    have ex : Exec countChunks s (1+7*Rows.parts n L) t := by
      rw [Rows.parts_step (Nat.pos_of_ne_zero hn') hl,
        show 1+7*(Rows.parts (n-min n L) L+1)=1+(1+(3+1))+1+(1+7*Rows.parts (n-min n L) L) by omega]
      exact .more (h₀ ▸ wNonzero hn (Nat.pos_of_ne_zero hn')) (.seq .op (.seq hu .op)) he
    exact ⟨t,ex,by simpa [Rows.parts_step (Nat.pos_of_ne_zero hn') hl,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hR,
      hM.trans hmem⟩

theorem initialize_base {src : ℕ}
    (raw : ∀ i j, s.mem (word b (src+i.val*n+j.val)) = Word.enc enc b (cache.base i j))
    (args : Rows.Ready s src dst n r q L)
    (hq : q < 2^b) (hL : 0 < L) (hb : L ≤ b)
    (hfit : dst+r*Rows.stride n q L ≤ 2^b) (hsep : src+r*n ≤ dst)
    (hn : n < 2^b) (hr : r < 2^b) :
    ∃ t, Exec (code q) s (8+7*Rows.parts n L+Rows.ticks r n q L) t ∧
      Outside s t dst (r*Rows.stride n q L) ∧
      t.reg 140 = word b dst ∧ t.reg 142 = word b (Rows.stride n q L) ∧
      t.reg 202 = word b (Rows.parts n L) ∧
    StateOf enc cache t hL hb dst (Rows.stride n q L) 0 := by
  let v := execute stage s
  obtain ⟨u,he,hCount,hm⟩ := count_exec (s:=v) (a:=0) args.width args.lanes rfl args.one hL
    (hb.trans_lt Nat.lt_two_pow_self) hn
  let w := execute (setStride q) u
  have hReady : Rows.Ready w src dst n r q L :=
    ⟨(Rows.saved he 11 rfl).trans args.ptr,(Rows.saved he 12 rfl).trans args.out,
      (Rows.saved he 13 rfl).trans args.width,(Rows.saved he 14 rfl).trans args.alphabet,
      (Rows.saved he 15 rfl).trans args.count,(Rows.saved he 16 rfl).trans args.one,
      (Rows.saved he 17 rfl).trans args.lanes⟩
  obtain ⟨t,ht,hFrame,hBit⟩ := Rows.table_exec hReady hq hL hb hsep hfit hn hr
  have hStride : w.reg 142 = word b (Rows.stride n q L) := by
    change Bin.eval .mul (u.reg 202) (word b q) = _
    rw [hCount,Nat.zero_add,wMul]
    rfl
  have hex : Exec (code q) s (8+7*Rows.parts n L+Rows.ticks r n q L) t := by
    rw [show 8+7*Rows.parts n L+Rows.ticks r n q L =
      stage.length+((1+7*Rows.parts n L)+((setStride q).length+Rows.ticks r n q L)) by simp [stage,setStride]; omega]
    exact .seq (block_exec _ _) (.seq he (.seq (block_exec _ _) ht))
  refine ⟨t,hex,fun p hp => (hFrame p hp).trans (congrFun hm p),
    (Rows.saved ht 140 rfl).trans ((Rows.saved he 140 rfl).trans args.out),
    (Rows.saved ht 142 rfl).trans hStride,?_,?_⟩
  · exact (Rows.saved ht 202 rfl).trans (by change u.reg 202 = _; simpa using hCount)
  intro i j
  rw [ite_eq_right (Nat.not_lt_zero _)]
  intro x
  unfold hit
  rw [show slot (Image.codec enc) (word b (dst+i.val*Rows.stride n q L+(j.val/L)*q)) x =
    word b (dst+i.val*Rows.stride n q L+(j.val/L)*q+(enc x).val) from wAdd _ _]
  change (t.mem (word b (dst+i.val*Rows.stride n q L+(j.val/L)*q+(enc x).val))).val.testBit (j.val%L) =
    true ↔ x=cache.base i j
  rw [hBit i.val i.isLt j.val j.isLt (enc x).val (enc x).isLt]
  have hOld : w.mem (word b (src+i.val*n+j.val)) = Word.enc enc b (cache.base i j) :=
    (congrFun hm _).trans (raw i j)
  rw [hOld]
  unfold Word.enc
  constructor
  · intro he
    have hh := congrArg Fin.val he
    rw [word_exact ((enc _).isLt.trans hq),word_exact ((enc x).isLt.trans hq)] at hh
    exact (enc.injective (Fin.ext hh)).symm
  · intro he
    subst x
    rfl

theorem initialize_exec {raw : Layout.Region} (rawImage : Layout.Image enc s raw cache)
    (args : Rows.Ready s raw.a dst n r q L)
    (hq : q < 2^b) (hL : 0 < L) (hb : L ≤ b)
    (hfit : dst+r*Rows.stride n q L ≤ 2^b) (hsep : raw.a+r*n ≤ dst)
    (hn : n < 2^b) (hr : r < 2^b) :
    ∃ t, Exec (code q) s (8+7*Rows.parts n L+Rows.ticks r n q L) t ∧
      Outside s t dst (r*Rows.stride n q L) ∧
      t.reg 140 = word b dst ∧ t.reg 142 = word b (Rows.stride n q L) ∧
      StateOf enc cache t hL hb dst (Rows.stride n q L) 0 := by
  obtain ⟨t,he,hf,h₁,h₂,_,hs⟩ := initialize_base enc cache (src:=raw.a) rawImage.base
    args hq hL hb hfit hsep hn hr
  exact ⟨t,he,hf,h₁,h₂,hs⟩

end WMI.PivotCache.PlaneBaseline

