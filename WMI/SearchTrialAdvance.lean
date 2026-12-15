import WMI.SearchTrialLease

/-! # Exact acceptance, cleanup and successor-lease transfer -/
namespace WMI.Search.Trials
open WMI.RAM WMI.Search.Cut WMI.Search.Nested.Dispatch
variable {b r n h i f a d p q x y z j k l : ℕ} {s t u : State b}
variable {g : Frozen} {ss : List Seed} {run : Cmd} {origin : State b}
variable {J : Job} {ts : List Tick}

theorem Safe.headroom (ok : Safe J b ts) (pos : 0 < h) (hi : h ≤ J.r) :
    J.base ≤ J.beginAt h ∧ J.beginAt h < 2^b := by
  have base : J.base ≤ J.beginAt h := ok.head.trans (ok.order pos)
  have := ok.high
  obtain ⟨low,high⟩ := ok.space h pos hi
  exact ⟨base,by omega⟩

theorem complete (ok : Safe J b ts) (head : Header origin J.header J.r J.n J.top)
    (queue : origin.reg 163=word b J.queue)
    (pos : 0 < h) (hi : h ≤ J.r) (live : Live J origin s h)
    (done : deliver t (J.output h) (some (answer ts)))
    (rc : t.reg 170=s.reg 170) (rq : t.reg 163=s.reg 163) (ra : t.reg 165=s.reg 165)
    (fr : ∀ z : Word b, z.val<J.beginAt h → t.mem z=s.mem z) :
    let u := t.put 171 (word b 0)
    Exec decideNext t 3 u ∧ u.reg 171=word b 0 ∧ Complete J origin u h ts := by
  intro u
  obtain ⟨⟨flag,count,tape⟩,ptr,len⟩ := done
  have nz : t.reg 27≠word b 0 := by
    intro eq;rw [eq,word_val,Nat.zero_mod] at flag;contradiction
  obtain ⟨base,fit⟩ := ok.headroom pos hi
  have low := ok.low
  have mem (z : Word b) (hz : z.val<J.base) : u.mem z=origin.mem z :=
    (fr z (hz.trans_le base)).trans (live.1.mem z (.inl hz))
  have eq (i : ℕ) (lt : i<J.base) : u.mem (word b i) = origin.mem (word b i) :=
    mem _ (by rw [word_exact (by omega)];exact lt)
  have q : t.reg 163=word b J.queue :=
    (rq.trans (live.1.keep _ (by decide) ⟨Or.inr (Or.inl rfl),by decide⟩)).trans queue
  have a : t.reg 165=word b J.header := ra.trans (live.header ok head).ptr
  refine ⟨.yes nz .op,rfl,⟨?_,ptr,q,?_,(ok.space h pos hi).2,ok.high,
    by have := ok.width;omega⟩,⟨a,(eq _ (by omega)).trans head.size,
    (eq _ (by omega)).trans head.count,(eq _ (by omega)).trans head.top⟩,rc.trans live.2,mem⟩
  · exact tape.frame (fun _ _ => rfl) (ok.space h pos hi).2
      ((Nat.le_add_right _ _).trans_lt ok.high)
  · change t.reg 164=_
    rw [len,←count,word_round]

theorem advance (ok : Safe J b ts) (head : Header origin J.header J.r J.n J.top)
    (pos : 0 < h) (hi : h < J.r) (live : Live J origin s h)
    (done : deliver t (J.output h) none)
    (rc : t.reg 170=s.reg 170) (ra : t.reg 165=s.reg 165)
    (z : Zone (fun i => shield i ∧ i ≠ 170) (J.beginAt h) (boundary J h) s t) :
    ∃ u k, Exec decideNext t k u ∧ k ≤ 8 ∧
      Live J origin u (min (2*h) J.r) ∧ u.reg 171=word b 1 := by
  obtain ⟨base,fit⟩ := ok.headroom pos hi.le
  have low := ok.low
  have eq (i : ℕ) (lt : i<J.base) : t.mem (word b i)=origin.mem (word b i) := by
    have hl : (word b i).val<J.base := by rw [word_exact (by omega)];exact lt
    exact (z.mem _ (.inl (hl.trans_le base))).trans (live.1.mem _ (.inl hl))
  have hdr : Header t J.header J.r J.n J.top :=
    ⟨ra.trans (live.header ok head).ptr,(eq _ (by omega)).trans head.size,
      (eq _ (by omega)).trans head.count,(eq _ (by omega)).trans head.top⟩
  obtain ⟨u,k,next,hk,mem,cap,go,fr⟩ := onReject hdr done.1 (rc.trans live.2) hi.le
    (by have := ok.bound;omega)
  have merged := live.1.seq z base (ok.order (by omega))
  refine ⟨u,k,next,hk,⟨⟨?_,?_⟩,cap⟩,go⟩
  · exact fun z hz => (congrFun mem z).trans (merged.mem z hz)
  · rintro r hr ⟨pass,ne⟩
    have no : r ≠ 171 := by rintro rfl;revert pass;unfold shield;decide
    exact (fr _ hr ne no).trans (merged.keep r hr ⟨pass,ne⟩)

end WMI.Search.Trials
