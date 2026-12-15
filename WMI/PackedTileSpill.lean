import WMI.PackedTileAlgebra
import WMI.PivotBankSave

/-! Place the final result, caller register archive, packet accumulator
scratch and inner lease after the original operands. Restore every packed
caller's preserved register from actual memory before returning. -/
namespace WMI.Packed.Tile.Spill
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open WMI.RAM WMI.Packed.Walk WMI.PivotCache
variable {b q bank p k w X Y : ℕ} {s t : State b} {off : Word b}

def slot (j : Fin 117) : Reg := ⟨139+j.val,by have := j.isLt;omega⟩
def keep (j : Reg) : Bool := j != 149 && j != 150 && j != 254
def regs : List Reg := (List.ofFn slot).filter keep

theorem lower (z : Reg) (hz : z∈regs) : 139≤z.val := by
  have hx := (List.mem_filter.mp hz).1
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact Nat.le_add_right _ _

theorem good : Bank.Safe regs := by
  intro z h
  have lo := lower z h
  constructor
  · rintro rfl; change 139≤89 at lo; omega
  · rintro rfl; change 139≤90 at lo; omega

theorem nd : regs.Nodup := by
  apply List.Nodup.filter
  apply List.nodup_ofFn.mpr
  intro i j h
  apply Fin.ext
  have eq := congrArg Fin.val h
  change 139+i.val=139+j.val at eq
  omega

theorem registered (z : Reg) (lo : 139≤z.val) (a : z≠149) (c : z≠150) (d : z≠254) :
    z∈regs := by
  refine List.mem_filter.mpr ⟨?_,by simp [keep,a,c,d]⟩
  apply List.mem_ofFn.mpr
  refine ⟨⟨z.val-139,by have := z.isLt;omega⟩,Fin.ext ?_⟩
  change 139+(z.val-139)=z.val
  omega

def resultBase (off bank q : ℕ) := off+bank*q
def archiveBase (off bank p w q : ℕ) := resultBase off bank q+(p+1)*w*q
def tempBase (off bank p w q : ℕ) := archiveBase off bank p w q+regs.length
def leaseBase (off bank p w q : ℕ) := tempBase off bank p w q+q

def find (q : ℕ) : List Op :=
  [.lit 89 1,.lit 91 q,.alu .mul 93 50 91,.alu .add 93 255 93,
    .alu .add 90 127 89,.alu .mul 90 90 129,.alu .mul 90 90 91,.alu .add 90 93 90]
def adoptFor (q saved : ℕ) : List Op :=
  [.lit 91 saved,.alu .sub 248 90 91,.lit 91 q,
    .alu .mul 243 124 91,.alu .add 243 255 243,
    .alu .mul 244 125 91,.alu .add 244 255 244,
    .mov 245 93,.mov 246 90,.alu .add 247 246 91]
def saveFor (q : ℕ) (rs : List Reg) : Cmd :=
  .seq (block (find q)) (.seq (block (Bank.dump rs)) (block (adoptFor q rs.length)))
def save (q : ℕ) : Cmd := saveFor q regs
def retrieve : List Op := [.lit 89 1,.mov 90 248]
def restoreFor (rs : List Reg) : Cmd := .seq (block retrieve) (block (Bank.fill rs))
def restore : Cmd := restoreFor regs

private theorem dump_len (xs : List Reg) : (Bank.dump xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Bank.dump,ih];omega

private theorem fill_len (xs : List Reg) : (Bank.fill xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Bank.fill,ih];omega

theorem address (H : Call.Args s off bank u X Y p k w) :
    Bank.At (execute (find q) s) (archiveBase off.val bank p w q) ∧
      (execute (find q) s).reg 93=word b (resultBase off.val bank q) := by
  have x : (execute (find q) s).reg 93=word b (resultBase off.val bank q) := by
    change Bin.eval .add (s.reg 255) (Bin.eval .mul (s.reg 50) (word b q))=_
    rw [H.offset,H.alphabet,wMul]
    have he := wAdd (b:=b) off.val (bank*q)
    rw [word_round] at he
    exact he
  refine ⟨⟨rfl,?_⟩,x⟩
  change Bin.eval .add ((execute (find q) s).reg 93)
    (Bin.eval .mul (Bin.eval .mul (Bin.eval .add (s.reg 127) (word b 1)) (s.reg 129)) (word b q))=_
  rw [x,H.rows,H.columns,wAdd,wMul,wMul,wAdd]
  rfl

theorem dump_keeps {z : Reg} (hz : z≠90) (xs : List Reg) :
    Rows.saves z (block (Bank.dump xs))=true := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [Bank.dump,block,Rows.saves,Rows.silent,hz,ih]

theorem dump_after {x : ℕ} (H : Bank.At s x) (rs : List Reg) :
    (execute (Bank.dump rs) s).reg 90=word b (x+rs.length) := by
  induction rs generalizing x s with
  | nil => simpa [Bank.dump] using H.2
  | cons a as ih =>
    let v := (s.write (s.reg 90) (s.reg a)).put 90 (Bin.eval .add (s.reg 90) (s.reg 89))
    have hv : Bank.At v (x+1) := by
      refine ⟨H.1,?_⟩
      change Bin.eval .add (s.reg 90) (s.reg 89)=_
      rw [H.2,H.1,wAdd]
    change (execute (Bank.dump as) v).reg 90=_
    rw [ih hv]
    congr 1
    simp
    omega

private theorem saveFor_exec (rs : List Reg) (allowed : Bank.Safe rs)
    (above : ∀ z∈rs, 139≤z.val) (H : Call.Args s off bank u X Y p k w)
    (room : (archiveBase off.val bank p w q+rs.length+q)<2^b) :
    ∃ t, Exec (saveFor q rs) s (18+2*rs.length) t ∧
      Bank.Archive s t (archiveBase off.val bank p w q) rs ∧
      Load.Outside s t (archiveBase off.val bank p w q) rs.length ∧
      t.reg 248=word b (archiveBase off.val bank p w q) ∧
      t.reg 243=word b (off.val+X*q) ∧ t.reg 244=word b (off.val+Y*q) ∧
      t.reg 245=word b (resultBase off.val bank q) ∧
      t.reg 246=word b ((archiveBase off.val bank p w q+rs.length)) ∧
      t.reg 247=word b ((archiveBase off.val bank p w q+rs.length+q)) ∧
      t.reg 127=word b p ∧ t.reg 128=word b k ∧ t.reg 129=word b w := by
  let v := execute (find q) s
  let z := execute (Bank.dump rs) v
  have v0 := (address (q:=q) H).1
  have v1 := (address (q:=q) H).2
  have vreg (y : Reg) (hy : 93<y.val) : v.reg y=s.reg y := by
    apply Rows.saved (block_exec _ _)
    have ne (h : Reg) (hh : h.val≤93) : y≠h := by rintro rfl;omega
    simp [find,block,Rows.saves,Rows.silent,ne 89 (by decide),ne 90 (by decide),
      ne 91 (by decide),ne 93 (by decide)]
  have fit : archiveBase off.val bank p w q+rs.length≤2^b := by
    omega
  obtain ⟨A,F⟩ := Bank.dump_exec rs allowed v0 fit (fun y h => vreg y (by have := above y h;omega))
  have zz := dump_after v0 rs
  have Z (r : Reg) (h : 93<r.val) : z.reg r=s.reg r :=
    (Rows.saved (block_exec (Bank.dump rs) v) r (dump_keeps (by rintro rfl;omega) rs)).trans (vreg r h)
  have R : z.reg 93=word b (resultBase off.val bank q) :=
    (Rows.saved (block_exec (Bank.dump rs) v) 93 (dump_keeps (by decide) rs)).trans v1
  let t := execute (adoptFor q rs.length) z
  have mz : t.mem=z.mem := rfl
  have EA : Bank.Archive s t (archiveBase off.val bank p w q) rs := A.equal mz
  have EF : Load.Outside s t (archiveBase off.val bank p w q) rs.length := by
    intro x h
    exact (congrFun mz x).trans (F x h)
  have E : Exec (saveFor q rs) s ((find q).length+((Bank.dump rs).length+(adoptFor q rs.length).length)) t :=
    .seq (block_exec (find q) s) (.seq (block_exec (Bank.dump rs) v) (block_exec (adoptFor q rs.length) z))
  refine ⟨t,?_,EA,EF,?_,?_,?_,R,zz,?_,(Z 127 (by decide)).trans H.rows,
    (Z 128 (by decide)).trans H.inner,(Z 129 (by decide)).trans H.columns⟩
  · have l : (find q).length=8 := rfl
    have r : (adoptFor q rs.length).length=10 := rfl
    have len : (find q).length+((Bank.dump rs).length+(adoptFor q rs.length).length)=18+2*rs.length := by
      rw [l,r,dump_len];omega
    exact len ▸ E
  · change Bin.eval .sub (z.reg 90) (word b rs.length)=_
    rw [zz,wSub (by omega) (by omega),Nat.add_sub_cancel]
  · change Bin.eval .add (z.reg 255) (Bin.eval .mul (z.reg 124) (word b q))=_
    rw [Z 255 (by decide),Z 124 (by decide),H.offset,H.left,wMul]
    have he := wAdd (b:=b) off.val (X*q)
    rwa [word_round] at he
  · change Bin.eval .add (z.reg 255) (Bin.eval .mul (z.reg 125) (word b q))=_
    rw [Z 255 (by decide),Z 125 (by decide),H.offset,H.right,wMul]
    have he := wAdd (b:=b) off.val (Y*q)
    rwa [word_round] at he
  · change Bin.eval .add (z.reg 90) (word b q)=_
    rw [zz,wAdd]

theorem save_exec (H : Call.Args s off bank u X Y p k w)
    (room : leaseBase off.val bank p w q<2^b) :
    ∃ t, Exec (save q) s (18+2*regs.length) t ∧
      Bank.Archive s t (archiveBase off.val bank p w q) regs ∧
      Load.Outside s t (archiveBase off.val bank p w q) regs.length ∧
      t.reg 248=word b (archiveBase off.val bank p w q) ∧
      t.reg 243=word b (off.val+X*q) ∧ t.reg 244=word b (off.val+Y*q) ∧
      t.reg 245=word b (resultBase off.val bank q) ∧
      t.reg 246=word b (tempBase off.val bank p w q) ∧
      t.reg 247=word b (leaseBase off.val bank p w q) ∧
      t.reg 127=word b p ∧ t.reg 128=word b k ∧ t.reg 129=word b w :=
  saveFor_exec regs good lower H room

private theorem restoreFor_exec {start : State b} {base : ℕ} (rs : List Reg)
    (safe : Bank.Safe rs) (nodup : rs.Nodup)
    (p : s.reg 248=word b base) (H : Bank.Archive start s base rs) :
    ∃ t, Exec (restoreFor rs) s (2+2*rs.length) t ∧ t.mem=s.mem ∧
      ∀ j : Reg, 91 < j.val → t.reg j = if j∈rs then start.reg j else s.reg j := by
  let u := execute retrieve s
  have hu : Bank.At u base := ⟨rfl,p⟩
  have mem : u.mem=s.mem := rfl
  obtain ⟨m,R⟩ := Bank.fill_exec rs safe nodup hu (H.equal mem)
  refine ⟨execute (Bank.fill rs) u,?_,m.trans mem,?_⟩
  · rw [← fill_len]
    exact .seq (block_exec _ _) (block_exec _ _)
  · intro j h
    have a : j≠89 := by rintro rfl;change 91<89 at h;omega
    have b : j≠90 := by rintro rfl;change 91<90 at h;omega
    have moved : u.reg j=s.reg j :=
      Rows.saved (block_exec retrieve s) _ (by simp [retrieve,block,Rows.saves,Rows.silent,a,b])
    rw [R j b,moved]

theorem restore_exec {start : State b} {base : ℕ}
    (p : s.reg 248=word b base) (H : Bank.Archive start s base regs) :
    ∃ t, Exec restore s (2+2*regs.length) t ∧ Call.saved start t ∧ t.mem=s.mem ∧
      t.reg 149=s.reg 149 ∧ t.reg 150=s.reg 150 := by
  obtain ⟨t,E,M,R⟩ := restoreFor_exec regs good nd p H
  have h149 : (149 : Reg)∉regs := fun h => by have := (List.mem_filter.mp h).2; simp [keep] at this
  have h150 : (150 : Reg)∉regs := fun h => by have := (List.mem_filter.mp h).2; simp [keep] at this
  refine ⟨t,E,?_,M,?_,?_⟩
  · intro z lo a c d
    rw [R z (by omega),ite_eq_left (registered z lo a c d)]
  · rw [R 149 (by decide),ite_eq_right h149]
  · rw [R 150 (by decide),ite_eq_right h150]

end WMI.Packed.Tile.Spill
