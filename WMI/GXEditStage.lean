import WMI.GXEditIndex

/-!
# Editing all signed keys from a parser result, in time proportional to events

The precondition and postcondition are on the same 8-word-per-tag
permanent storage as the normalized Hungarian command. Neither the
unvisited records nor the omitted singleton roots incur a scan.
-/
namespace WMI.GX.Net.Physical.Book.Link.Edit
open WMI.RAM WMI.Search WMI.GX.Net.Priority

variable {E K F₀ F₁ : Type} [Field K] {r n b a j cap lo p top M : ℕ} {es : List Event}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {u : Stage c F₀ F₁} {v : V E r} {s t : State b} {f : V E r → Bool}
variable [DecidableEq E]

theorem signed_fit (small : u.Small M) (fit : 2*(M+1) < 2^b)
    (v : V E r) (top : ℕ) (es : List Event) (f : V E r → Bool) :
    Signed.Fits b (revised u f es top v).key.p := by
  have hx := (Stage.editedLeft_le (p:=u.p) (es:=es) (s:=u.state) u.x v.2).trans
    (Nat.add_le_add_right (small v.2).1 1)
  have hy := (Stage.editedRight_le (p:=u.p) (es:=es) (s:=u.state) u.y v.2).trans
    (Nat.add_le_add_right (small v.2).2 1)
  simp only [Signed.Fits,revised,record]
  split <;> omega

def Initial (u : Stage c F₀ F₁) (s : State b) (a : ℕ) (f : V E r → Bool) :=
  Emit.Old s a ((ordered u.p u.q.labels).map (old u f))

def Updated (u : Stage c F₀ F₁) (s : State b) (a : ℕ) (f : V E r → Bool)
    (top : ℕ) (es : List Event) :=
  Emit.Old s a ((ordered u.p u.q.labels).map (revised u f es top))

theorem updated (aligned : Aligned u.p u.q.labels) (h : Returns u es)
    (input : Initial u s a f)
    (small : u.Small M) (fit : 2*(M+1) < 2^b)
    (clock : ∀ i z, u.p.t i (u.p.tag z) ≤ top) (hf : top+es.length < 2^b)
    (write : ∀ j < 2*(u.q.labels.length+r), slot t a j =
      applied u.q.labels.length j top (slot s a j) es) : Updated u t a f top es := by
  intro i e he
  rw [List.getElem?_map] at he
  cases hv : (ordered u.p u.q.labels)[i]? with
  | none => rw [hv] at he;contradiction
  | some v =>
    rw [hv,Option.map_some,Option.some.injEq] at he
    subst e
    have id : index u v = i := aligned.loc hv
    have hi : i < (ordered u.p u.q.labels).length := by
      by_contra! hh;rw [List.getElem?_eq_none hh] at hv;contradiction
    rw [size] at hi
    have resp := encode_slot (input i (old u f v) (by rw [List.getElem?_map,hv];rfl))
    apply decode_slot _ (signed_fit small fit _ _ _ _)
      ((valid_key u es top clock f v).trans_lt hf) (by omega)
    rw [write i hi,resp,←id,h.slot_after aligned.normal]

structure Args (u : Stage c F₀ F₁) (s : State b) (p a top : ℕ) (es : List Event) : Prop where
  tape : Parser.Tape s p es
  wide : 11 < 2^b
  room : top+es.length < 2^b
  apart : Separate p es.length a u.q.labels.length
  events : p+2*es.length ≤ 2^b
  keys : a+8*(u.q.labels.length+r) ≤ 2^b
  source : s.reg 35 = word b p
  count : (s.reg 24).val = es.length
  tags : s.reg 140 = word b u.q.labels.length
  clock : s.reg 226 = word b top
  base : s.reg 230 = word b a

def Saved (s t : State b) : Prop :=
  ∀ i : Reg, (i.val < 46 ∨ 60 < i.val) → i ≠ 226 → t.reg i = s.reg i

theorem Saved.controls (h : Saved s t) : WMI.PivotCache.Bank.Controls s t := by
  intro j hj
  apply h <;> simp only [WMI.PivotCache.Bank.Control,List.mem_cons,List.not_mem_nil,or_false] at hj
  all_goals rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem update_keys (aligned : Aligned u.p u.q.labels) (h : Returns u es)
    (input : Initial u s a f) (args : Args u s p a top es)
    (small : u.Small M) (fit : 2*(M+1) < 2^b)
    (clock : ∀ i z, u.p.t i (u.p.tag z) ≤ top) :
    ∃ k t, Exec code s k t ∧ k ≤ 28*es.length+10 ∧
      t.reg 226 = word b (top+es.length) ∧ Parser.Frame s t a (8*u.q.labels.length) ∧
      Updated u t a f top es ∧ Saved s t := by
  have hi := args.keys
  obtain ⟨k,t,e,hk,clk,fr,slots,save⟩ :=
    run (count:=2*(u.q.labels.length+r)) args.tape args.wide
      (h.safe aligned.normal (by omega)) args.apart args.events (by omega) (by omega)
      args.source args.count args.tags args.clock args.base
  exact ⟨k,t,e,hk,clk,fr,updated aligned h input small fit clock args.room slots,save⟩

variable [DecidableEq K]
def After (u : Stage c F₀ F₁) (s : State b) (a : ℕ) (es : List Event) (g : V E r → Bool) :=
  Emit.Old s a ((ordered u.p u.q.labels).map
    (record (u.p.editedPriority u.q.top es)
      (u.p.editedLeft u.state es u.x) (u.p.editedRight u.state es u.y) g (fun _ => 0)))

theorem accepted (hr : 0 < r) (dispatch : u.dispatch = some (cap,es))
    (cur : u.q.Cursor lo) (aligned : Aligned u.p u.q.labels)
    (input : Initial u s a f) (small : u.Small M) (fit : 2*(M+1) < 2^b) :
    let live := answer (u.liveEntry lo).tape
    Args u s p a (u.q.liveTop lo) live →
    ∃ k t, Exec code s k t ∧ k ≤ 28*live.length+10 ∧
      t.reg 226 = word b (u.q.top+es.length) ∧ Parser.Frame s t a (8*u.q.labels.length) ∧
      After u t a es (flag u f live) ∧ Saved s t := by
  intro live args
  have top (i z) : u.p.t i (u.p.tag z) ≤ u.q.liveTop lo :=
    (u.bound i z).trans (Nat.le_add_right _ _)
  obtain ⟨k,t,e,hk,clk,fr,out,save⟩ :=
    update_keys aligned (live_returns hr dispatch cur) input args small fit top
  obtain ⟨_,_,eq⟩ := u.live_total hr cur dispatch
  change es = u.q.omissions lo ++ live at eq
  refine ⟨k,t,e,hk,?_,fr,?_,save⟩
  · rw [eq,List.length_append,←Nat.add_assoc,←u.q.liveTop_eq]
    exact clk
  · rw [After,eq,u.q.clocks_kept,(u.q.prices_kept lo live).1,(u.q.prices_kept lo live).2]
    exact out

end WMI.GX.Net.Physical.Book.Link.Edit
