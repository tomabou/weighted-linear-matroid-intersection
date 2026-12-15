import WMI.SearchCSRLayout

/-! # The two permitted writes of the resident row iterator -/
namespace WMI.Search.Emit.CSR
open Cut Cut.Frozen Stack WMI.RAM

variable {b r n p k a : ℕ} {f : Frozen} {v w : Node} {m : Marks} {s t : State b}
variable {x y : Word b → Word b} {xs ys : Seen} {R : Node → Seen}
variable {C : Chart b f}

def Frame (C : Chart b f) (s t : State b) :=
  ∀ z : Word b, z.val < C.first ∨ C.stop ≤ z.val → t.mem z=s.mem z

theorem Frame.trans {u : State b} (h : Frame C s t) (d : Frame C t u) :
    Frame C s u := fun z hz => (d z hz).trans (h z hz)

theorem Frame.same (h : t.mem=s.mem) : Frame C s t := fun _ _ => by rw [h]

theorem write {p d : ℕ} (h : t.mem = (s.write (word b p) (word b d)).mem)
    (low : C.first ≤ p) (high : p < C.mid) :
    Frame C s t ∧ t.mem (word b p) = word b d ∧
    (∀ i : ℕ, i < C.mid → i ≠ p → t.mem (word b i) = s.mem (word b i)) ∧
    (∀ i : Word b, C.mid ≤ i.val → t.mem i = s.mem i) := by
  have bound := C.endBound.trans_lt C.fits
  have fr (i : Word b) (diff : i.val ≠ p) : t.mem i=s.mem i := by
    rw [h,State.write_ne]
    intro he;apply diff
    rw [he,word_exact (high.trans bound)]
  refine ⟨fun i hi => fr i (by have := C.endBound;omega),by rw [h,State.write_eq],?_,
    fun i hi => fr i (by omega)⟩
  intro i hi ne
  apply fr
  rwa [word_exact (hi.trans bound)]

theorem Chart.Image.advance (g : C.Image s.mem m R) (hv : v ∈ C.nodes)
    (seen : f.Was m v) (split : R v = xs ++ ys) (skip : ∀ z ∈ xs, f.Was m z)
    (lo : C.mid ≤ p) (hi : p+ys.length < C.stop) (tape : C.Row s.mem p ys)
    (mem : t.mem = (s.write (word b (C.ptr v+1)) (word b p)).mem) :
    C.Image t.mem m (Function.update R v ys) ∧ Frame C s t ∧
    C.balance m (Function.update R v ys)+7*xs.length = C.balance m R := by
  have bottom := C.pos
  have low := C.lower v
  have high : C.ptr v + 4 < C.mid := C.inRange _ hv
  obtain ⟨fr,atv,keep,rows⟩ := write (C:=C) mem (by omega) (by omega)
  refine ⟨⟨?_,?_,?_,?_,?_⟩,fr,C.spend seen hv split⟩
  · rw [keep _ (by omega) (by omega),g.rank]
  · rw [keep _ (by omega) (by omega),g.width]
  · intro z hz
    have top : C.ptr z+4 < C.mid := C.inRange _ hz
    rw [keep _ (by omega) _,g.mark z hz]
    by_cases he : z=v
    · subst z;omega
    · have := C.sep he;omega
  · intro z hz
    have top : C.ptr z+4 < C.mid := C.inRange _ hz
    obtain ⟨a,d,e,p',addr,l,r,t'⟩ := g.rows _ hz
    have sep : C.ptr z = C.ptr v ∨ C.ptr z+4 < C.ptr v ∨ C.ptr v+4 < C.ptr z :=
      (eq_or_ne z v).imp (congrArg C.ptr) C.sep
    refine ⟨?_,?_,?_,?_⟩
    · rw [keep _ (by omega) (by omega),a]
    · rw [keep _ (by omega) (by omega),d]
    · rw [keep _ (by omega) (by omega),e]
    by_cases he : z=v
    · subst z
      rw [Function.update_self]
      exact ⟨p,atv,lo,hi,tape.frame lo hi (fun i hl _ => rows i hl)⟩
    · have := C.sep he
      rw [Function.update_of_ne he]
      exact ⟨p',by rw [keep _ (by omega) (by omega),addr],l,r,
        t'.frame l r (fun i hl _ => rows i hl)⟩
  · intro z hz
    by_cases he : z=v
    · subst z
      obtain ⟨pre,h,old⟩ := g.prefixSeen _ hz
      rw [split,← List.append_assoc] at h
      rw [Function.update_self]
      exact ⟨_,h,fun y hy => (List.mem_append.mp hy).elim (old y) (skip y)⟩
    · rw [Function.update_of_ne he]
      exact g.prefixSeen _ hz

theorem Chart.Image.marked (g : C.Image s.mem m R) (hv : v ∈ C.nodes)
    (mem : t.mem = (s.write (word b (C.ptr v)) (word b 1)).mem) :
    C.Image t.mem (f.mark m v) R ∧ Frame C s t := by
  have bottom := C.pos
  have low := C.lower v
  have high : C.ptr v + 4 < C.mid := C.inRange _ hv
  obtain ⟨fr,atv,keep,rows⟩ := write (C:=C) mem low (by omega)
  refine ⟨⟨?_,?_,?_,?_,?_⟩,fr⟩
  · rw [keep _ (by omega) (by omega),g.rank]
  · rw [keep _ (by omega) (by omega),g.width]
  · intro z hz
    have top : C.ptr z+4 < C.mid := C.inRange _ hz
    by_cases he : z=v
    · subst z;simp [atv,bit,was_mark]
    · have := C.sep he
      rw [keep _ (by omega) (by omega),g.mark z hz]
      simp [bit,was_mark,he]
  · intro z hz
    have top : C.ptr z+4 < C.mid := C.inRange _ hz
    obtain ⟨a,d,e,p',addr,l,r,t'⟩ := g.rows _ hz
    have sep : C.ptr z = C.ptr v ∨ C.ptr z+4 < C.ptr v ∨ C.ptr v+4 < C.ptr z :=
      (eq_or_ne z v).imp (congrArg C.ptr) C.sep
    refine ⟨?_,?_,?_,p',?_,l,r,t'.frame l r (fun i hl _ => rows i hl)⟩ <;>
      rw [keep _ (by omega) (by omega)] <;> assumption
  · intro z hz
    obtain ⟨pre,h,old⟩ := g.prefixSeen _ hz
    exact ⟨pre,h,fun y hy => (f.was_mark ..).mpr (.inr (old y hy))⟩

end WMI.Search.Emit.CSR
