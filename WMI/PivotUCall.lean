import WMI.PivotUAppend
import WMI.PivotMirror

/-!
# Packed U append against the persistent resident geometry

Restore all low arguments from the common cache anchors. The caller only
supplies the accepted basis row and the selected physical packet/lane.
Their identity as quotient and remainder of the permanent entering label
is stated in the theorem. The active count and both slot maps remain
unchanged by this left-factor write.
-/
namespace WMI.PivotCache.UCall

open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.FlushBoot
variable {F : Type} [Field F] {b q r n raw L : Nat} {s : State b} {e : F ≃ Fin q}
variable {C : Cache F r n} {i : Fin r} {j : Fin n}

abbrev head := Mirror.head
abbrev geom := Mirror.layout
abbrev area := Mirror.area

/-- All relative region addresses are derived using word arithmetic. -/
def setup (e : F ≃ Fin q) : List Op :=
  [.lit 195 1,.mov 199 213,.alu .add 182 213 195,.alu .mul 166 213 182,
   .alu .sub 180 216 166,.mov 183 216,.mov 184 217,.mov 185 85,
   .lit 166 (2*q),.alu .add 186 214 166,.alu .add 187 186 182,.alu .add 188 187 182,
   .lit 166 (q*q),.alu .add 189 188 166,.alu .add 190 189 166,.alu .add 191 190 166,
   .mov 193 103,.lit 196 (e 0).val,.lit 197 (e 1).val]

def code (e : F ≃ Fin q) := Cmd.seq (block (setup e)) (UAppend.code q)
def ticks (q r k : Nat) := 19+UAppend.ticks q r k

private theorem setup_saves (e : F ≃ Fin q) (z : Reg) (hz : 200 ≤ z.val ∨ z.val<166) :
    Rows.saves z (block (setup e)) = true := by
  have hn (a : Reg) (ha : 166≤a.val) (hb : a.val<200) : z≠a := by intro he; subst z; omega
  simp [setup,block,Rows.saves,Rows.silent,hn 195 (by decide) (by decide),
    hn 199 (by decide) (by decide),hn 182 (by decide) (by decide),hn 166 (by decide) (by decide),
    hn 180 (by decide) (by decide),hn 183 (by decide) (by decide),hn 184 (by decide) (by decide),
    hn 185 (by decide) (by decide),hn 186 (by decide) (by decide),hn 187 (by decide) (by decide),
    hn 188 (by decide) (by decide),hn 189 (by decide) (by decide),hn 190 (by decide) (by decide),
    hn 191 (by decide) (by decide),hn 193 (by decide) (by decide),hn 196 (by decide) (by decide),
    hn 197 (by decide) (by decide)]

private theorem initializeArgs (H : Anchors s (geom b raw q r n L) r (Rows.parts n L))
    (k : s.reg 85 = word b C.history.length) (leave : s.reg 103 = word b i.val)
    (he : s.reg 239 = word b (j.val/L)) (hl : s.reg 240 = word b (j.val%L))
    (hfit : Start.offset (head raw r) q r n L < 2^b) :
    let t := execute (setup e) s
    Exec (block (setup e)) s 19 t ∧ UWrite.Args e (area raw q r n L) t C i ∧
    UAppend.PackedArgs t (geom b raw q r n L).addr (geom b raw q r n L).ds
      (geom b raw q r n L).pR (geom b raw q r n L).sR (j.val/L) (j.val%L) ∧ t.mem=s.mem := by
  intro t
  have cap : t.reg 182 = word b (r+1) := by
    change Bin.eval .add (s.reg 213) (word b 1) = _
    rw [H.rows,wAdd]
  have rawPtr : t.reg 180 = word b raw := by
    have hr : head raw r < 2^b := by
      unfold Start.offset Start.spare Start.scratch Start.address Start.right at hfit
      omega
    change Bin.eval .sub (s.reg 216) (Bin.eval .mul (s.reg 213) (t.reg 182)) = _
    rw [H.left,H.rows,cap,wMul]
    change Bin.eval .sub (word b (head raw r)) (word b (r*(r+1))) = _
    rw [wSub hr (by unfold head Mirror.head; omega)]
    rw [head,Mirror.head,Nat.add_sub_cancel]
  have bPtr : t.reg 186 = word b (area raw q r n L).base := by
    change Bin.eval .add (s.reg 214) (word b (2*q)) = _
    rw [H.scratch,wAdd]
    rfl
  have vPtr : t.reg 187 = word b (area raw q r n L).v := by
    change Bin.eval .add (t.reg 186) (t.reg 182) = _
    rw [bPtr,cap,wAdd]; rfl
  have sPtr : t.reg 188 = word b (area raw q r n L).sub := by
    change Bin.eval .add (t.reg 187) (t.reg 182) = _
    rw [vPtr,cap,wAdd]; rfl
  have aPtr : t.reg 189 = word b (area raw q r n L).add := by
    change Bin.eval .add (t.reg 188) (word b (q*q)) = _
    rw [sPtr,wAdd]; rfl
  have mPtr : t.reg 190 = word b (area raw q r n L).mul := by
    change Bin.eval .add (t.reg 189) (word b (q*q)) = _
    rw [aPtr,wAdd]; congr 1; simp only [area,Mirror.area,FieldInit.plus,FieldInit.times]; omega
  have iPtr : t.reg 191 = word b (area raw q r n L).inv := by
    change Bin.eval .add (t.reg 190) (word b (q*q)) = _
    rw [mPtr,wAdd]; congr 1; simp only [area,Mirror.area,FieldInit.times,FieldInit.inverse]; omega
  exact ⟨block_exec _ _,
    ⟨⟨rawPtr,cap,bPtr,vPtr,aPtr,mPtr,iPtr,k⟩,H.left,H.left_stride,sPtr,leave,rfl,rfl,rfl,H.rows⟩,
    ⟨H.dest,H.dst_stride,H.right,H.right_stride,he,hl⟩,rfl⟩

theorem exec {hL : 0 < L} {hb : L ≤ b}
    (H : Resident e C s hL hb (geom b raw q r n L))
    (Hraw : UAppend.ScalarInputs e s (area raw q r n L) C)
    (leave : s.reg 103 = word b i.val)
    (he : s.reg 239 = word b (j.val/L)) (hi : s.reg 240 = word b (j.val%L))
    (hfit : Start.offset (head raw r) q r n L < 2^b)
    (hk : C.history.length ≤ r) :
    ∃ t, Exec (code e) s (ticks q r C.history.length) t ∧
      UWrite.RawPrefix e t C i j (area raw q r n L) r ∧
      UWrite.PlanePrefix e t C i j (area raw q r n L) r ∧
      (∀ a : Word b,
        (∀ f<r, a.val ≠ UWrite.raw (area raw q r n L) f C.history.length) →
        (∀ f<r, a.val < UWrite.packed (area raw q r n L) q f C.history.length ∨
          UWrite.packed (area raw q r n L) q f C.history.length+q ≤ a.val) →
        (a.val<(area raw q r n L).base ∨ (area raw q r n L).v+C.history.length ≤ a.val) →
        t.mem a=s.mem a) := by
  let v := execute (setup e) s
  let A := area raw q r n L
  let G := geom b raw q r n L
  have R := Mirror.bounds hfit hk
  obtain ⟨run,args,packed,mem⟩ := initializeArgs (i := i) H.anchors H.active leave he hi hfit
  have hpack : j.val/L < Rows.parts n L := by
    unfold Rows.parts
    rw [Nat.lt_div_iff_mul_lt hL]
    have h := Nat.div_mul_le_self j.val L
    have := j.isLt
    omega
  have qpack := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hpack)
  rw [Nat.succ_mul] at qpack
  have hcap : C.history.length < 2^b := R.count
  have hB (i : Nat) (hi : i < r) : G.addr+i*G.ds+(j.val/L)*q+q ≤ A.base := by
    have hh := Nat.mul_le_mul_right G.ds (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hh
    have hq' : Rows.parts n L*q = G.ds := rfl
    change G.addr+i*G.ds+(j.val/L)*q+q ≤ G.scratch+2*q
    have hs : G.scratch = G.addr+(r+1)*G.ds := rfl
    rw [hs,Nat.succ_mul]
    omega
  have hV (k : Nat) (hk' : k < C.history.length) :
      G.pR+k*G.sR+(j.val/L)*q+q ≤ A.base := by
    have hh := Nat.mul_le_mul_right G.sR (Nat.succ_le_of_lt (hk'.trans_le hk))
    rw [Nat.succ_mul] at hh
    have hq' : Rows.parts n L*q = G.sR := rfl
    have hs : G.addr = G.pR+(r+1)*(n*q) := rfl
    have hsq : G.sR ≤ n*q := Nat.mul_le_mul_right q (Rows.parts_le hL)
    change G.pR+k*G.sR+(j.val/L)*q+q ≤ G.scratch+2*q
    have ht : G.scratch = G.addr+(r+1)*G.ds := rfl
    calc
      _ ≤ G.pR+r*G.sR := by omega
      _ ≤ G.pR+r*(n*q) := Nat.add_le_add_left (Nat.mul_le_mul_left r hsq) _
      _ ≤ G.addr := by rw [hs,Nat.succ_mul]; omega
      _ ≤ _ := by rw [ht]; omega
  have hdV : A.v+C.history.length ≤ 2^b := by
    have h : A.v+C.history.length ≤ A.sub := R.fourth
    have h1 : A.sub+q*q ≤ A.add := R.fifth
    have h2 : A.add+q*q ≤ A.mul := R.sixth
    have h3 : A.mul+q*q ≤ A.inv := R.seventh
    have h4 : A.inv+q ≤ 2^b := R.last
    omega
  have order : A.base+r ≤ A.v := R.third
  have hdB : A.base+r ≤ 2^b := by omega
  have RB : URead.Room b q G.addr A.base r G.ds (j.val/L) q :=
    ⟨fun i hi => (hB i hi).trans ((Nat.le_add_right _ _).trans hdB),hdB,R.rows,fun i hi => Or.inl (hB i hi)⟩
  have RV : URead.Room b q G.pR A.v C.history.length G.sR (j.val/L) q :=
    ⟨fun k hk => (hV k hk).trans ((Nat.le_add_right _ _).trans hdB),hdV,hcap,
      fun k hk => Or.inl ((hV k hk).trans (by omega))⟩
  have ph : ∀ h : Fin C.history.length, Enc (Image.codec e) v
      (word b (G.pR+h.val*G.sR+(j.val/L)*q)) (PlaneFlush.lane j hL hb) (C.right h j) := by
    intro k
    let p : Fin (Rows.parts n L) := ⟨_,hpack⟩
    have g := H.factors.right k p (PlaneFlush.lane j hL hb) (Nat.mod_lt _ hL)
    have hg : Gather.rightOperand C 0 L (Rows.parts n L) (PlaneFlush.lane j hL hb) k p =
        C.right k j := by
      have ht : Gather.packetIndex 0 L p.val (PlaneFlush.lane j hL hb).val = j.val := by
        change (0+j.val/L)*L+j.val%L = j.val
        rw [Nat.zero_add,Nat.mul_comm,Nat.div_add_mod]
      unfold Gather.rightOperand
      simp only [Matrix.of_apply]
      rw [dite_eq_left (by rw [ht]; exact j.isLt)]
      exact congrArg (C.right k) (Fin.ext ht)
    rw [hg] at g
    exact g
  obtain ⟨t,append,rw',pw',frame⟩ := UAppend.exec args packed
    (⟨fun i => (Hraw.old i).congr mem.symm,Hraw.sub,Hraw.add,Hraw.mul,Hraw.inv⟩)
    R hL hb RB RV hV H.base ph
  exact ⟨t,.seq run append,rw',pw',fun a ha hb hc => (frame a ha hb hc).trans (congrFun mem a)⟩


theorem saves (e : F ≃ Fin q) (z : Reg)
    (h : (211 ≤ z.val ∧ z.val < 223) ∨ 239 ≤ z.val) : Rows.saves z (code e) = true := by
  have h₂ : 200 ≤ z.val := by omega
  have hn (x : Reg) (hx : x.val<200) : z ≠ x := by intro he; subst z; omega
  simp [code,Rows.saves,setup_saves e z (Or.inl h₂),UAppend.code,
    UAppend.stage_saves _ _ (by omega : z.val<223 ∨ 238<z.val),UWrite.code,
    UDot.inverse_saves _ _ ⟨Or.inr (by omega),hn 167 (by decide),hn 169 (by decide),
      hn 168 (by decide),hn 198 (by decide)⟩,UWrite.sweep,UWrite.start,block,Rows.silent,
    hn 192 (by decide),hn 194 (by decide),UWrite.row_saves _ _ (by omega) (hn 192 (by decide))
      (hn 194 (by decide))]

theorem keeps_count (e : F ≃ Fin q) : Rows.saves 85 (code e) = true := by
  simp only [code,Rows.saves,setup_saves e 85 (by decide),UAppend.code,
    UAppend.stage_saves _ _ (by decide : (85:Reg).val<223 ∨ 238<(85:Reg).val)]
  rfl

theorem keeps_leaving (e : F ≃ Fin q) : Rows.saves 103 (code e) = true := by
  simp only [code,Rows.saves,setup_saves e 103 (by decide),UAppend.code,
    UAppend.stage_saves _ _ (by decide : (103:Reg).val<223 ∨ 238<(103:Reg).val)]
  rfl

/-- Ready geometry and tables from Mirror are sufficient to call the
subroutine; no scalar copy of the old baseline or V is supplied. -/
theorem ready {hL : 0 < L} {hb : L ≤ b} (H : Mirror.Ready e C s hL hb raw)
    (leave : s.reg 103 = word b i.val)
    (he : s.reg 239 = word b (j.val/L)) (hi : s.reg 240 = word b (j.val%L))
    (hk : C.history.length ≤ r) :
    ∃ t, Exec (code e) s (ticks q r C.history.length) t ∧
      UWrite.RawPrefix e t C i j (area raw q r n L) r ∧
      UWrite.PlanePrefix e t C i j (area raw q r n L) r ∧
      (∀ a : Word b,
        (∀ f<r, a.val ≠ UWrite.raw (area raw q r n L) f C.history.length) →
        (∀ f<r, a.val < UWrite.packed (area raw q r n L) q f C.history.length ∨
          UWrite.packed (area raw q r n L) q f C.history.length+q ≤ a.val) →
        (a.val<(area raw q r n L).base ∨ (area raw q r n L).v+C.history.length ≤ a.val) →
        t.mem a=s.mem a) ∧
      t.reg 85 = word b C.history.length ∧ t.reg 103 = word b i.val ∧
      ∀ z : Reg, (211 ≤ z.val ∧ z.val < 223) ∨ 239 ≤ z.val → t.reg z = s.reg z := by
  obtain ⟨t,h,hr,hp,hf⟩ := exec H.packed ⟨H.old,H.tables.sub,H.tables.add,H.tables.mul,H.tables.inv⟩
    leave he hi H.fit hk
  exact ⟨t,h,hr,hp,hf,(Rows.saved h _ (keeps_count e)).trans H.packed.active,
    (Rows.saved h _ (keeps_leaving e)).trans leave,fun z hz => Rows.saved h z (saves e z hz)⟩

theorem cost_bound (q r k : Nat) (hr : 0 < r) :
    ticks q r k ≤ (115+15*q)*r*(k+1) := by
  unfold ticks UAppend.ticks UAppend.stageTicks UWrite.ticks UWrite.perRow
  have hko : k ≤ r*k := by simpa using Nat.mul_le_mul_right k hr
  have hq : q*k ≤ q*(r*k) := Nat.mul_le_mul_left _ hko
  have ht : 50 ≤ 50*r := by simpa using Nat.mul_le_mul_left 50 hr
  have he : 25*k ≤ 25*(r*k) := Nat.mul_le_mul_left _ hko
  calc
    _ ≤ 113*r+15*q*r+40*(r*k)+7*(q*(r*k)) := by
      rw [show 19+(14+(10+7*q)*(r+k)+(17+15*k+r*(53+8*q+15*k))) =
          50+63*r+15*q*r+25*k+15*(r*k)+7*(q*k) by ring]
      omega
    _ ≤ _ := by
      rw [show (115+15*q)*r*(k+1) = (113*r+15*q*r+40*(r*k)+7*(q*(r*k))) +
          (2*r+75*(r*k)+8*(q*(r*k))) by ring]
      exact Nat.le_add_right _ _

end WMI.PivotCache.UCall
