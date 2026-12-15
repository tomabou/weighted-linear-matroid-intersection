import WMI.PivotRebaseRow

/-!
# Restore and replace the empty numerical bank at a change of digit

Every register needed by a packed cache is reconstructed from its
suspended image. Only the singleton bits are rewritten. There is no
recalculation of a matrix inverse at the next scale.
-/
namespace WMI.PivotCache.Rebase
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.GX.Bits WMI.PivotCache.FlushBoot
variable {F : Type} [Field F] {b q r n g h L d i j k p m ds a u N : ℕ}
  {s t v z : State b} {e : F ≃ Fin q}
  {C : Cache F r (cols r n)} {M : Matrix (Fin r) (Fin (cols r n)) F}
  {hL : 0<L} {hb : L≤b}

theorem saves (e : F ≃ Fin q) (x : Reg) (hx : x ∈ Bank.regs) :
    Rows.saves x (code e) = true := by
  have gap : (x.val < 88 ∨ 121 < x.val) ∧ (x.val < 239 ∨ 243 < x.val) := by
    simp only [Bank.regs,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with _|_|_|_|_|_|_|_|_|_|_|_|_ <;> subst x <;> decide
  have ne (y : Reg) (hy : 88≤y.val ∧ y.val≤121) : x ≠ y := by
    intro eq;subst x;omega
  have tail := Index.untouched x (by omega)
  have loc := Locate.saves x gap.2
  simp [code,scan,line,sweep,cell,put,select,setupRows,beginRow,finishRow,next,setup,
    block,Rows.saves,Rows.silent,tail,loc,ne 88 (by decide),ne 89 (by decide),ne 90 (by decide),
    ne 91 (by decide),ne 92 (by decide),ne 93 (by decide),ne 94 (by decide),ne 95 (by decide),
    ne 96 (by decide),ne 97 (by decide),ne 98 (by decide),ne 99 (by decide),
    ne 110 (by decide),ne 111 (by decide),ne 112 (by decide),ne 113 (by decide),ne 114 (by decide)]

def Seeded (C : Cache F r (cols r n)) (M : Matrix (Fin r) (Fin (cols r n)) F) :=
  C.history = [] ∧ ∀ i j, j.val < n+r → C.base i j=M i j

def empty (M : Matrix (Fin r) (Fin (cols r n)) F) : Cache F r (cols r n) := ⟨M,[]⟩

theorem shape (H : Live e C s hL hb u) (hq : q≤b) (hb' : 1<b) (fit : cols r n<2^b) :
    let G := Mirror.layout b u q r (cols r n) L
    Shape b q r n L G.addr G.ds := by
  intro G
  have R := H.ready.packed.room
  have h₀ : G.offset.val ≤ 2^b := G.offset.isLt.le
  have h₁ : G.scratch+q ≤ G.offset.val := R.scratchFit
  have h₂ : G.addr+G.ds+r*G.ds≤G.scratch := R.dstFit
  have h₃ := (e 0).isLt
  exact ⟨hb',hq,hL,hb,fit,R.dstStride,by omega⟩

theorem live (H : Live e C s hL hb u) (hq : q≤b) (hb' : 1<b) (fit : cols r n<2^b)
    (id : Identity M) (old : Seeded C M) :
    ∃ t, Exec (code e) s (ticks q r n L) t ∧ Live e (empty M) t hL hb u ∧
      ∀ z : Word b, z.val < u ∨ top u q r (cols r n) L ≤ z.val → t.mem z=s.mem z := by
  let G := Mirror.layout b u q r (cols r n) L
  have R := H.ready.packed.room
  have E := shape H hq hb' fit
  have args : Args s r n L G.addr G.ds :=
    ⟨H.ready.packed.anchors.dest,H.ready.packed.anchors.rows,H.ready.packed.anchors.dst_stride,
      H.columns,H.lanes⟩
  have initial : Through E e M s s 0 0 := by
    refine ⟨fun _ _ => rfl,?_⟩
    intro i j hj
    have cell := H.ready.packed.base i j
    rw [ite_eq_right (Nat.not_lt_zero _),old.2 i j (by omega)] at cell
    exact cell
  obtain ⟨t,run,post⟩ := exec args initial id
  have reg (x : Reg) (hx : x ∈ Bank.regs) := Rows.saved run x (saves e x hx)
  have anc := H.ready.packed.anchors
  have anchors : Anchors t G r (Rows.parts (cols r n) L) := by
    constructor
    all_goals
      rw [reg _ (by unfold Bank.regs;decide)]
      first | exact anc.offset | exact anc.left | exact anc.left_stride | exact anc.right |
        exact anc.right_stride | exact anc.dest | exact anc.rows | exact anc.scratch |
        exact anc.dst_stride | exact anc.count
  have active : t.reg 85 = word b 0 := by
    rw [reg _ (by unfold Bank.regs;decide),H.ready.packed.active,old.1];rfl
  have before : u ≤ G.addr := by
    change u ≤ Start.address (Mirror.head u r) q r (cols r n)
    unfold Start.address Start.right Mirror.head
    omega
  have middle : G.addr+r*G.ds ≤ Mirror.table u q r (cols r n) L := by
    have h₁ : G.addr+G.ds+r*G.ds ≤ G.scratch := R.dstFit
    have h₂ : G.scratch ≤ Mirror.table u q r (cols r n) L := by
      unfold Mirror.table
      change G.scratch ≤ G.scratch+2*q+(r+1)+(r+1)
      omega
    omega
  have after : Mirror.table u q r (cols r n) L+FieldInit.span q ≤ top u q r (cols r n) L :=
    Mirror.table_end _ _ _ _ _
  have frame : Load.Outside s t G.addr (r*G.ds) := post.frame
  have newtables := H.ready.tables.frame (after.trans H.ready.fit.le)
    (t:=t) (fun a ha _ => frame a (Or.inr (middle.trans ha)))
  have room := R
  rw [old.1] at room
  refine ⟨t,run,⟨⟨⟨anchors,active,room,?_,⟨?_,?_⟩⟩,H.ready.fit,fun _ => trivial,newtables⟩,
    Nat.zero_le _,(reg _ (by unfold Bank.regs;decide)).trans H.columns,
    (reg _ (by unfold Bank.regs;decide)).trans H.lanes⟩,fun z hz => frame z (by omega)⟩
  · intro i j
    rw [ite_eq_right (Nat.not_lt_zero _)]
    exact post.data i j (Or.inr (Or.inl i.isLt))
  · intro _ i;exact Fin.elim0 i
  · intro i;exact Fin.elim0 i


def bank (e : F ≃ Fin q) (g : ℕ) :=
  Cmd.seq (block (Bank.restore g)) (.seq (code e) (block (Bank.save g)))

def bankTicks (q r n L g : ℕ) := (g+32)+(ticks q r n L+(g+32))

theorem rebased (H : Suspended e C s hL hb g n) (hd : Header s n)
    (hq : q≤b) (hb' : 1<b) (fit : cols r n<2^b) (id : Identity M) (old : Seeded C M) :
    ∃ t, Exec (bank e g) s (bankTicks q r n L g) t ∧
      Suspended e (empty M) t hL hb g n ∧
      ∀ z : Word b, z.val < ptr g n ∨ top (raw g n) q r (cols r n) L ≤ z.val → t.mem z=s.mem z := by
  obtain ⟨v,go,mem,V,_⟩ := resume H hd
  obtain ⟨u,step,U,frame⟩ := live V hq hb' fit id old
  have low : 1 < raw g n := by unfold raw;omega
  have hd' : Header u n := by
    unfold Header
    rw [frame _ (Or.inl (by rw [word_exact (hb'.trans Nat.lt_two_pow_self)]; exact low)),mem]
    exact hd
  obtain ⟨t,save,fr,T⟩ := suspend U hd'
  refine ⟨t,.seq go (.seq step save),T,?_⟩
  intro z hz
  have he : ptr g n + 13 ≤ top (raw g n) q r (cols r n) L := Bank.raw_le _ _ _ _ _
  rw [fr _ (by omega),frame _ (by unfold raw at *;omega),mem]

theorem bound (q g : ℕ) (hr : 0<r) (hn : r≤n) (L : ℕ) :
    bankTicks q r n L g ≤ (117+14*q+2*g)*(r*n) := by
  have h := small q hr hn L
  have pos := Nat.mul_pos hr (hr.trans_le hn)
  have cg := Nat.le_mul_of_pos_right (2*g+64) pos
  unfold bankTicks
  linarith only [h,cg]

end WMI.PivotCache.Rebase
