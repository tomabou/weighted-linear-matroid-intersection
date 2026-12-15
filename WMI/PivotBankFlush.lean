import WMI.PivotBankPivot

/-! # Reusable packed flush in a suspended two-bank machine
The eleven caller control words are saved in persistent registers that
the product workspace and callback provably never clobber.
-/
namespace WMI.PivotCache.Bank
open WMI.RAM WMI.Packed WMI.PivotCache.FlushBoot
variable {F : Type} [Field F] {b q r n L N g : ℕ} {s t v : State b}
  {e : F ≃ Fin q} {hL : 0<L} {hb : L≤b} {C : Cache F r n}

def spillSlots : List (Reg × Reg) :=
  [(100,223),(101,224),(102,225),(103,226),(104,227),(141,228),
   (163,229),(165,230),(170,231),(178,232),(179,233)]

def spill : List Op := spillSlots.map (fun p => .mov p.2 p.1)
def recover : List Op := spillSlots.map (fun p => .mov p.1 p.2)

theorem spill_mem (s : State b) : (execute spill s).mem=s.mem := rfl
theorem recover_mem (s : State b) : (execute recover s).mem=s.mem := rfl

theorem spill_slot (x y : Reg) (h : (x,y)∈spillSlots) :
    (execute spill s).reg y=s.reg x := by
  simp only [spillSlots,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h <;> cases h <;> rfl

theorem restore_slot (x y : Reg) (h : (x,y)∈spillSlots) :
    (execute recover s).reg x=s.reg y := by
  simp only [spillSlots,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h <;> cases h <;> rfl

theorem slots_high (x y : Reg) (h : (x,y)∈spillSlots) : registers y := by
  unfold registers
  simp only [spillSlots,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h <;> cases h <;> decide

theorem slot_for (x : Reg) (h : Control x) : ∃ y, (x,y)∈spillSlots := by
  simp only [Control,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h <;> subst x
  all_goals first
    | exact ⟨223,by decide⟩ | exact ⟨224,by decide⟩ | exact ⟨225,by decide⟩
    | exact ⟨226,by decide⟩ | exact ⟨227,by decide⟩ | exact ⟨228,by decide⟩
    | exact ⟨229,by decide⟩ | exact ⟨230,by decide⟩ | exact ⟨231,by decide⟩
    | exact ⟨232,by decide⟩ | exact ⟨233,by decide⟩

theorem recovered {inner : Cmd} {k : ℕ} (h : Exec inner (execute spill s) k v)
    (keep : Keeps inner) : Controls s (execute recover v) := by
  intro x hx
  obtain ⟨y,hy⟩ := slot_for x hx
  rw [restore_slot _ _ hy,Rows.saved h _ (keep _ (slots_high _ _ hy)),spill_slot _ _ hy]

theorem spill_saves (x : Reg) (h : x∈regs) :
    Rows.saves x (block spill)=true := by
  simp only [regs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst x <;> decide

theorem recover_saves (x : Reg) (h : x∈regs) :
    Rows.saves x (block recover)=true := by
  simp only [regs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst x <;> decide

def flush (inner : Cmd) (g : ℕ) : Cmd :=
  .seq (block (restore g)) (.seq (block spill)
    (.seq inner (.seq (block recover) (block (save g)))))

def flushBill (g k : ℕ) := (g+32)+(11+(k+(11+(g+32))))

def FlushFrame (s t : State b) (u stop : ℕ) : Prop :=
  ∀ a : Word b, a.val<u ∨ stop≤a.val → t.mem a=s.mem a

theorem flush_exec {inner : Cmd} {grid cw lease : ℕ} {η D : ℝ}
    (keep : Keeps inner) (pass : FlushBoot.Pass e grid η inner cw lease D)
    (H : Suspended e C s hL hb g N) (head : Header s N)
    (hw : Contract.wordBits cw N ≤ b)
    (hr : 0<r) (hrn : r≤n) (hrN : r≤N+1) (hn : n≤(N+2)^grid)
    (hk : C.history.length≤Cost.blockSize r) (hl : L≤logUnit n)
    (hoff : top (raw g N) q r n L ≤ (N+2)^grid)
    (headLeft : 1<ptr g N) :
    ∃ t k, Exec (flush inner g) s (flushBill g k) t ∧
      ((k+1:ℕ):ℝ) ≤ D*n*(r:ℝ)^(1+η)/L ∧ Suspended e C.flush t hL hb g N ∧
      FlushFrame s t (ptr g N) (top (raw g N) q r n L + (N+2)^lease) ∧
      Header t N ∧ Controls s t := by
  obtain ⟨v,hres,hm,M,saved⟩ := resume H head
  let u := execute spill v
  have hu : Exec (block spill) v 11 u := block_exec _ _
  have U := M.frame (t:=u) (fun x hx => Rows.saved hu _ (spill_saves _ hx))
    (fun a _ _ => congrFun (spill_mem v) a)
  let G := Mirror.layout b (raw g N) q r n L
  have hOff : G.offset.val=top (raw g N) q r n L := word_exact U.ready.fit
  have hO : G.offset.val≤(N+2)^grid := hOff.trans_le hoff
  obtain ⟨w,k,he,_,hBill,fr,P⟩ := (pass N b r n L C hw hr hrn hrN hn hk hL hb hl).2 u G hO U.ready.packed
  let y := execute recover w
  have hy : Exec (block recover) w 11 y := block_exec _ _
  have good := U.ready.flushed P fr
  have columns : w.reg 251=word b n :=
    (Rows.saved he _ (keep _ (by unfold registers; decide))).trans U.columns
  have lanes : w.reg 252=word b L :=
    (Rows.saved he _ (keep _ (by unfold registers; decide))).trans U.lanes
  have liveW : Live e C.flush w hL hb (raw g N) := ⟨good,by simp,columns,lanes⟩
  have liveY := liveW.frame (t:=y) (fun x hx => Rows.saved hy _ (recover_saves _ hx))
    (fun a _ _ => congrFun (recover_mem w) a)
  have lo : ptr g N≤G.addr := by
    change ptr g N≤Start.address (Mirror.head (raw g N) r) q r n
    unfold Start.address Start.right Mirror.head raw
    omega
  have hRoom := U.ready.packed.room
  have hd : G.addr+G.ds+r*G.ds≤G.scratch := hRoom.dstFit
  have hs : G.scratch+q≤G.offset.val := hRoom.scratchFit
  have hOuter (a : Word b) (h : a.val<ptr g N ∨ top (raw g N) q r n L+(N+2)^lease≤a.val) :
      w.mem a=u.mem a := by
    rcases h with h|h
    · exact fr a (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    · rw [← hOff] at h
      exact fr a (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr h)
  have oneFit : 1<2^b := by have : b<2^b := Nat.lt_two_pow_self; omega
  have headY : Header y N := by
    unfold Header at *
    rw [recover_mem,hOuter _ (Or.inl (by rw [word_exact oneFit]; exact headLeft)),spill_mem,hm]
    exact head
  obtain ⟨t,hsave,fs,halt⟩ := suspend liveY headY
  have fr' : FlushFrame s t (ptr g N) (top (raw g N) q r n L+(N+2)^lease) := by
    intro a ha
    rw [fs _ (ha.imp id (fun h => (raw_le (raw g N) q r n L).trans (by omega))),recover_mem,
      hOuter _ ha,spill_mem,hm]
  have headT : Header t N := by
    unfold Header at *
    rw [fr' _ (Or.inl (by rw [word_exact oneFit]; exact headLeft))]
    exact head
  refine ⟨t,k,.seq hres (.seq hu (.seq he (.seq hy hsave))),hBill,halt,fr',headT,?_⟩
  intro x hx
  exact ((controls_save hsave) x hx).trans (((recovered he keep) x hx).trans
    ((controls_resume saved) x hx))

end WMI.PivotCache.Bank

