import WMI.CostProfileHandoff

/-! Build the packed tensor from an existing radix permutation. This
selector branch does not sort or re-read objective keys. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Contract WMI.Cold WMI.Packed WMI.Packed.Walk
open WMI.TensorPrune
variable {F : Type} [Field F] {b q r n d : ℕ} {a : Problem F r n}

theorem input_saves (e : F ≃ Fin q) (j : Reg) (H : 230≤j.val) :
    Rows.saves j (Input.code e) = true := by
  have neq (k : Reg) (h : k.val<230) : j≠k := fun E => by rw [E] at H;omega
  simp [Input.code,Input.reorder,Input.pack,Input.product,OrderCopy.table,OrderCopy.tableBody,
    OrderCopy.tableHead,OrderCopy.tableBump,OrderCopy.row_saves j (by omega),
    Table.grid,Table.gridBody,Table.gridHead,Table.gridBump,Table.line_saved e j (by omega),
    Rows.table,Rows.row,Rows.line,Rows.chunk,Rows.prep,Rows.choose,Rows.advance,
    Load.packer,Load.init,Load.body,Load.setup,Load.read,Load.finish,
    block,Rows.saves,Rows.silent,
    neq 0 (by decide),neq 1 (by decide),neq 2 (by decide),neq 3 (by decide),
    neq 4 (by decide),neq 5 (by decide),neq 6 (by decide),neq 7 (by decide),neq 8 (by decide),
    neq 9 (by decide),neq 10 (by decide),neq 11 (by decide),neq 12 (by decide),neq 13 (by decide),
    neq 14 (by decide),neq 15 (by decide),neq 16 (by decide),neq 17 (by decide),neq 19 (by decide),neq 23 (by decide),
    neq 170 (by decide),neq 171 (by decide),neq 172 (by decide),neq 173 (by decide),neq 174 (by decide),
    neq 180 (by decide),neq 181 (by decide),neq 182 (by decide),neq 183 (by decide),neq 184 (by decide),
    neq 185 (by decide),neq 186 (by decide),neq 190 (by decide),neq 191 (by decide),neq 192 (by decide),
    neq 193 (by decide),neq 194 (by decide),neq 195 (by decide)]

theorem abi_saves (e : F ≃ Fin q) {s t : State b} {v : Input.Geometry} {k : ℕ}
    (H : Input.ABI s v r n) (G : Exec (Input.code e) s k t) :
    Input.ABI t v r n := by
  have kept (j : Reg) (hj : 230≤j.val) := Rows.saved G j (input_saves e j hj)
  exact ⟨(kept 230 (by decide)).trans H.src,(kept 231 (by decide)).trans H.order,
    (kept 232 (by decide)).trans H.sorted,(kept 233 (by decide)).trans H.packed,
    (kept 234 (by decide)).trans H.tensor,(kept 235 (by decide)).trans H.width,
    (kept 236 (by decide)).trans H.rank,(kept 237 (by decide)).trans H.lanes,
    (kept 238 (by decide)).trans H.numPackets⟩

def fromSorted (e : F ≃ Fin q) := Cmd.seq (Setup.code q) (Input.code e)

structure TensorRoom (b q r n : ℕ) : Prop where
  rank : 2*r<2^b
  width : n<2^b
  fields : q<2^b
  lanes : r.sqrt≤b
  square : (n+1)*(n+1)<2^b
  tensor : (q+8)*(n+2)^3<2^b

theorem fromSorted_exec (e : F ≃ Fin q) {start s : State b}
    {ord : Equiv.Perm (Fin n)} (ha : a.admissible d)
    (H : Prepare.Inv e a d (n+r) start) (ho : Radix.SortOutput start s a ord)
    (R : TensorRoom b q r n) :
    ∃ t k, Exec (fromSorted e) s k t ∧
      k≤(155+40*q+12*(35+Tape.cost (Image.codec e)))*n*r*Nat.sqrt r ∧
      Input.ABI t (Setup.layout q r n) r n ∧ WMI.TensorPrune.SortedInput.Result e a start t ord := by
  have hn : 0<n := ha.1.trans_le ha.2.1
  have big := (Setup.size_upper (q:=q) ha.1 ha.2.1).trans_lt R.tensor
  have hsq : scratch r n<2^b := by
    dsimp [Setup.layout,Radix.layout] at big
    omega
  have cold (p : ℕ) (hp : p<scratch r n) :
      s.mem (word b p) = (initial (b := b) (inputWords e a)).mem (word b p) := by
    have hp' : (word b p).val < scratch r n := by rw [word_exact (hp.trans hsq)]; exact hp
    exact (ho.frame _ (by unfold Radix.frameEnd;omega)).trans (H.frame _ (Or.inl hp'))
  have hraw (p : ℕ) (hp : p<scratch r n) (x : ℕ) (hx : (inputWords e a)[p]? = some x) :
      s.mem (word b p) = word b x := by
    rw [cold p hp]
    change word b ((inputWords e a)[(word b p).val]?.getD 0) = _
    rw [word_exact (hp.trans hsq),hx]
    rfl
  have hRows := hraw 0 (by unfold scratch Cold.right left;omega) r (header e a).1
  have hCols := hraw 1 (by unfold scratch Cold.right left;omega) n (header e a).2
  obtain ⟨k,v,hv,hk,gABI,hvMem⟩ :=
    Setup.setup_exec ha.1 ha.2.1 hRows hCols ho.pointer R.square R.fields
  let g := Setup.layout q r n
  have hleft (i : Fin r) (j : Fin n) :
      v.mem (word b (g.src+i.val*n+j.val)) = word b (e (a.left i j)).val := by
    rw [hvMem]
    have hc := cell_lt i j
    have hh : left n + cell i j < scratch r n := by unfold scratch Cold.right;omega
    simpa [g,Setup.layout,cell,Nat.add_assoc] using hraw _ hh _ (left_cell e a i j)
  have hright (i : Fin r) (j : Fin n) :
      v.mem (word b (g.src+(r+i.val)*n+j.val)) = word b (e (a.right i j)).val := by
    rw [hvMem]
    have hc := cell_lt i j
    change s.mem (word b (left n+(r+i.val)*n+j.val)) = _
    rw [Nat.add_mul]
    have hh : Cold.right r n + cell i j < scratch r n := by unfold scratch;omega
    simpa [Cold.right,cell,Nat.add_assoc] using hraw _ hh _ (right_cell e a i j)
  have hroom : Input.Room b q r n g := by
    refine ⟨?_,by rfl,by rfl,by rfl,(Setup.size_upper (q := q) ha.1 ha.2.1).trans R.tensor.le,
      R.width,R.rank,R.fields,Nat.sqrt_pos.mpr ha.1,R.lanes⟩
    dsimp [g,Setup.layout,Input.packets,Radix.layout]
    unfold scratch Cold.right
    rw [Nat.two_mul,Nat.add_mul]
    omega
  obtain ⟨t,ht,hf,hT⟩ :=
    Input.construct_exec e a g v ord gABI hroom
      (fun j => hvMem ▸ ho.order j) hleft hright
  refine ⟨t,k+(Input.bill e g r n-1),.seq hv ht,?_,
    abi_saves e gABI ht,⟨ho.antitone,ho.stable,?_,?_,hT⟩⟩
  · have hparts := Rows.parts_le (n := n) (Nat.sqrt_pos.mpr ha.1)
    have hsqrt := (Nat.sqrt_le_self r).trans ha.2.1
    have hK : k≤45*n := by omega
    have hI := Input.wide_bill e (g := g) ha.1 ha.2.1 rfl
    have hbase : n≤n*r*Nat.sqrt r :=
      (Nat.le_mul_of_pos_right _ ha.1).trans (Nat.le_mul_of_pos_right _ (Nat.sqrt_pos.mpr ha.1))
    have hbase' := Nat.mul_le_mul_left 45 hbase
    calc
      _ ≤ 45*(n*r*Nat.sqrt r)+(110+40*q+12*(35+Tape.cost (Image.codec e)))*n*r*Nat.sqrt r := by omega
      _ = _ := by ring
  · intro j
    rw [hf _ (Or.inl ?_),hvMem,ho.order]
    dsimp [g,Setup.layout]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by have := j.isLt;omega)
  · intro z hz
    rw [hf _ (Or.inl ?_),hvMem,ho.frame _ hz]
    dsimp [g,Setup.layout,Radix.frameEnd,Radix.layout] at *
    omega

end WMI.Cost.ProfileDriver

