import WMI.StepColumnCommit
import WMI.PivotContext

/-! # Re-installing an empty suspended cache in a new column order

The ambient cache controller need not load or save an unchanged archive:
the register words in the archive, inactive correction factors, and
resident field ROM are not part of the compact baseline write. -/
namespace WMI.StepTranspose.ColumnBank
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache
variable {F : Type} [Field F] {b q H r n G N : ℕ}
  {s t : State b} {e : F ≃ Fin q} {C : Cache F r n} {hb : 2^H≤b}

def slab (G N q r n : ℕ) :=
  Start.address (Mirror.head (Bank.raw G N) r) q r n

omit [Field F] in
theorem numerical {p : ℕ} {X : Fin r → Fin n → F}
    (I : Planes.FieldImage e s p H r n hb X)
    (fit : p+ColumnCommit.words q H r n≤2^b)
    (fr : ∀ z : Word b, p≤z.val → z.val<p+ColumnCommit.words q H r n → t.mem z=s.mem z) :
    Planes.FieldImage e t p H r n hb X := by
  intro i j a
  let k := j.val/(2^H)
  have hK : k<Rows.parts n (2^H) := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos H)).mpr
    (j.isLt.trans_le (Rect.cover n _ (Nat.two_pow_pos H)))
  have h := Nat.mul_le_mul_right (Rows.parts n (2^H)) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at h
  have u : i.val*Rows.parts n (2^H)+k+1≤r*Rows.parts n (2^H) := by omega
  have v := Nat.mul_le_mul_right q u
  rw [Nat.succ_mul] at v
  have E : slot (Image.codec e) (Rect.slot b p q (Planes.Z n H) i.val k) a =
      word b (p+(i.val*(Rows.parts n (2^H))+k)*q+(e a).val) := by
    unfold slot Rect.slot
    exact wAdd _ _
  have w : p+(i.val*(Rows.parts n (2^H))+k)*q+(e a).val<p+ColumnCommit.words q H r n := by
    have al := (e a).isLt
    unfold ColumnCommit.words Rows.stride
    rw [←Nat.mul_assoc]
    omega
  have eq : (slot (Image.codec e) (Rect.slot b p q (Planes.Z n H) i.val k) a).val =
      p+(i.val*(Rows.parts n (2^H))+k)*q+(e a).val := by
    rw [E,word_exact (w.trans_le fit)]
  unfold hit
  rw [fr _ (by rw [eq];omega) (eq ▸ w)]
  exact I i j a

theorem slab_low : Bank.raw G N≤slab G N q r n := by
  unfold slab Start.address Start.right Mirror.head
  omega

theorem slab_hi :
    slab G N q r n+ColumnCommit.words q H r n≤Start.scratch
      (Mirror.head (Bank.raw G N) r) q r n (2^H) := by
  unfold ColumnCommit.words slab Start.scratch
  rw [Nat.succ_mul]
  omega

theorem input (P : Fin n ≃ Fin n)
    (S : Bank.Suspended e (CrossBlock.permute P C) s (Nat.two_pow_pos H) hb G N) :
    Planes.FieldImage e s (slab G N q r n) H r n hb (fun i j => C.base i (P j)) := by
  obtain ⟨w,L,_,frame⟩ := S
  have off := L.ready.fit
  have hi := slab_hi (G:=G) (N:=N) (q:=q) (H:=H) (r:=r) (n:=n)
  have hh : Start.scratch (Mirror.head (Bank.raw G N) r) q r n (2^H)≤
      Bank.top (Bank.raw G N) q r n (2^H) := Nat.le_add_right _ _
  exact numerical (CrossBlock.base_image hb L.ready.packed.base) ((hi.trans hh).trans off.le)
    (fun a lo lim => frame a (slab_low.trans lo) (lim.trans_le (hi.trans hh)))

theorem stateOf (P : Fin n ≃ Fin n)
    (I : Planes.FieldImage e t (slab G N q r n) H r n hb (fun i j => C.base i (P j))) :
    PlaneFlush.StateOf e (CrossBlock.permute P C) t (Nat.two_pow_pos H) hb
      (slab G N q r n) (Rows.stride n q (2^H)) 0 := by
  intro i j
  rw [ite_eq_right (Nat.not_lt_zero _)]
  have addr : Rect.slot b (slab G N q r n) q (Planes.Z n H) i.val (j.val/(2^H)) =
      word b (slab G N q r n+i.val*Rows.stride n q (2^H)+(j.val/(2^H))*q) := by
    unfold Rect.slot Rows.stride
    congr 1
    ring
  rw [←addr]
  exact I i j

def Other (s t : State b) (G N q r n H : ℕ) : Prop :=
  ∀ a : Word b, Bank.ptr G N≤a.val → a.val<Bank.top (Bank.raw G N) q r n (2^H) →
    (a.val<slab G N q r n ∨
      slab G N q r n+ColumnCommit.words q H r n≤a.val) → t.mem a=s.mem a

theorem output (P Q : Fin n ≃ Fin n) (empty : C.history.length=0)
    (S : Bank.Suspended e (CrossBlock.permute P C) s (Nat.two_pow_pos H) hb G N)
    (I : Planes.FieldImage e t (slab G N q r n) H r n hb (fun i j => C.base i (Q j)))
    (K : Other s t G N q r n H) :
    Bank.Suspended e (CrossBlock.permute Q C) t (Nat.two_pow_pos H) hb G N := by
  obtain ⟨v,L,arc,fr⟩ := S
  let w : State b := ⟨v.reg,t.mem⟩
  have old0 : (CrossBlock.permute P C).history.length=0 := by simp [empty]
  have new0 : (CrossBlock.permute Q C).history.length=0 := by simp [empty]
  have low := slab_low (G:=G) (N:=N) (q:=q) (r:=r) (n:=n)
  have high := slab_hi (G:=G) (N:=N) (q:=q) (r:=r) (n:=n) (H:=H)
  have upto : Bank.raw G N<2^b := (Bank.raw_le _ _ _ _ _).trans_lt L.ready.fit
  have rom := Mirror.table_end (Bank.raw G N) q r n (2^H)
  have ago : (Bank.ptr G N)+Bank.regs.length≤slab G N q r n := by
    change Bank.raw G N≤_
    exact low
  have ARC : Bank.Archive v t (Bank.ptr G N) Bank.regs := arc.frame upto.le
    (fun x lo hi => K x lo (hi.trans_le (Bank.raw_le _ _ _ _ _)) (.inl (hi.trans_le ago)))
  have A' : FlushBoot.Anchors w (Mirror.layout b (Bank.raw G N) q r n (2^H)) r
      (Rows.parts n (2^H)) := by
    have a := L.ready.packed.anchors
    exact ⟨a.offset,a.left,a.left_stride,a.right,a.right_stride,a.dest,a.rows,a.scratch,
      a.dst_stride,a.count⟩
  have geom : FlushBoot.Resident e (CrossBlock.permute Q C) w (Nat.two_pow_pos H) hb
      (Mirror.layout b (Bank.raw G N) q r n (2^H)) := by
    refine ⟨A',?_,?_,stateOf Q (show Planes.FieldImage e w (slab G N q r n) H r n hb _ from I),?_⟩
    · rw [new0]
      exact L.ready.packed.active.trans (congrArg (word b) old0)
    · have R := L.ready.packed.room
      rwa [old0,←new0] at R
    · constructor
      · intro _ j
        exact Fin.elim0 (Fin.cast new0 j)
      · intro j
        exact Fin.elim0 (Fin.cast new0 j)
  have oldEmpty : (CrossBlock.permute Q C).history=[] := List.length_eq_zero_iff.mp new0
  have fieldROM : Mirror.Tables e (Mirror.area (Bank.raw G N) q r n (2^H)) w := by
    apply Mirror.Tables.frame L.ready.tables (rom.trans L.ready.fit.le)
    intro x lo hi
    have upper : x.val<Bank.top (Bank.raw G N) q r n (2^H) := hi.trans_le rom
    have middle : slab G N q r n+ColumnCommit.words q H r n≤x.val := high.trans
      ((show Start.scratch (Mirror.head (Bank.raw G N) r) q r n (2^H)≤
        Mirror.table (Bank.raw G N) q r n (2^H) by unfold Mirror.table;omega).trans lo)
    have xlo : Bank.raw G N≤x.val := low.trans ((Nat.le_add_right _ _).trans middle)
    exact (K x ((Nat.le_add_right _ _).trans xlo) upper (.inr middle)).trans (fr x xlo upper)
  have W : Bank.Live e (CrossBlock.permute Q C) w (Nat.two_pow_pos H) hb (Bank.raw G N) := by
    refine ⟨⟨geom,L.ready.fit,?_,fieldROM⟩,by rw [new0];omega,L.columns,L.lanes⟩
    intro i
    rw [oldEmpty,List.map_nil]
    trivial
  exact ⟨w,W,ARC,fun _ _ _ => rfl⟩

end WMI.StepTranspose.ColumnBank
