import WMI.StepColumnPairLease

/-! Actual geometry descriptor initializer for two native Step recoders.
It reads the existing slot-independent primal base from each archived
bank header, the inverse-map pointer from the existing low metadata,
and the dimensions from cold input cells 0 and 1. It computes all other
addresses from one fixed-power frame, then writes two 16-word records. -/
namespace WMI.PivotCache.TwinDual.Recode.Place
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side Book)
variable {F : Type} [Field F] {b q r n H g h J : ℕ}
  {s t : State b} {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h}
  {B : Book F r n} {π : Bool → Fin (cols r n) ≃ Fin (cols r n)} {hb : 2^H≤b}

def dimension (q : ℕ) : List Op :=
  [.lit 63 0,.load 72 63,.lit 63 1,.load 73 63,.alu .add 73 73 72,.alu .add 73 73 72,
   .lit 69 q,.mov 70 246,.mov 71 247,.mov 241 73]

def bankAnchor : List Op := [.alu .add 90 90 89,.load 64 90]
def mapAnchor (x : Bool) : List Op :=
  [.lit 63 (if x then 2 else 0),.alu .add 90 90 63,.load 243 90]

def compute (x : Bool) : List Op :=
  [.mov 129 90,.lit 244 (if x then 3 else 2),.alu .mul 244 244 129,
   .lit 245 4,.alu .mul 245 245 129,.mov 74 245,
   .lit 75 5,.alu .mul 75 75 129,.lit 66 6,.alu .mul 66 66 129,
   .lit 67 7,.alu .mul 67 67 129,.lit 65 8,.alu .mul 65 65 129,
   .lit 68 9,.alu .mul 68 68 129]

def setup (J q g h : ℕ) (x : Bool) : List Op :=
  Bank.position (side g h x) ++ bankAnchor ++ Bank.position 8 ++ mapAnchor x ++
    Bank.position J ++ dimension q ++ compute x

def store (x : Bool) : List Op :=
  [.lit 90 (16*x.toNat),.alu .add 90 129 90] ++ Bank.dump fields

def emit (J q g h : ℕ) (x : Bool) : Cmd :=
  .seq (block (setup J q g h x)) (block (store x))

def descriptorCode (J q g h : ℕ) : Cmd := .seq (emit J q g h false) (emit J q g h true)

theorem descriptorTicks (J q g h : ℕ) (x : Bool) :
    (setup J q g h x).length+(store x).length=side g h x+J+91 := by
  have hf : (Bank.dump fields).length=32 := rfl
  simp [setup,store,Bank.position_length,bankAnchor,mapAnchor,dimension,compute,hf]
  omega

private theorem archived {x : Bool}
    (C : Bank.Suspended e (CrossBlock.permute (π x) (B.cache x)) s (Nat.two_pow_pos H) hb (side g h x) n) :
    s.mem (word b (Bank.ptr (side g h x) n+1))=
      word b (ColumnBank.slab (side g h x) n q r (cols r n)) := by
  obtain ⟨z,U,ar,_⟩ := C
  exact ar.2.1.trans U.ready.packed.anchors.dest

private theorem setup_exec {x : Bool}
    (C : Cold.Primal P (PlaceFixed.layout P r n H π) B s H hb)
    (L : s.reg 247=word b (2^H)) (D : s.reg 246=word b H) :
    let A := Bank.ptr J n
    let v := execute (setup J q g h x) s
    v.mem=s.mem ∧ v.reg 129=word b A ∧ v.reg 89=word b 1 ∧
      v.reg 246=s.reg 246 ∧ v.reg 247=s.reg 247 ∧
      SideArgs (PlaceFixed.layout P r n H π) x (slabs A x) v q H g h := by
  intro A v
  let z₀ := execute (Bank.position (side g h x)) s
  obtain ⟨P₀,M₀,C₀⟩ := Bank.position_exec (side g h x) C.cols
  let z₁ := execute bankAnchor z₀
  have source : z₁.reg 64=word b (ColumnBank.slab (side g h x) n q r (cols r n)) := by
    change z₀.mem (Bin.eval .add (z₀.reg 90) (z₀.reg 89))=_
    rw [P₀.2,P₀.1,wAdd,M₀]
    exact archived (x:=x) (C.one x).packed
  have M₁ : z₁.mem=s.mem := M₀
  have C₁ : Bank.Header z₁ n := (congrFun M₁ _).trans C.cols
  let z₂ := execute (Bank.position 8) z₁
  obtain ⟨P₂,M₂,K₂⟩ := Bank.position_exec 8 C₁
  let z₃ := execute (mapAnchor x) z₂
  have mp : z₃.reg 243=word b ((PlaceFixed.layout P r n H π).data x).map := by
    change z₂.mem (Bin.eval .add (z₂.reg 90) (word b (if x then 2 else 0)))=_
    rw [P₂.2,wAdd,M₂,M₁]
    exact (C.keys x).1
  have M₃ : z₃.mem=s.mem := M₂.trans M₁
  have C₃ : Bank.Header z₃ n := (congrFun M₃ _).trans C.cols
  let z₄ := execute (Bank.position J) z₃
  obtain ⟨P₄,M₄,K₄⟩ := Bank.position_exec J C₃
  let z₅ := execute (dimension q) z₄
  have M₅ : z₅.mem=s.mem := M₄.trans M₃
  have rW : z₅.reg 72=word b r := by
    change z₄.mem (word b 0)=_
    rw [M₄,M₃]
    exact C.rows
  have nW : z₅.reg 73=word b (cols r n) := by
    change Bin.eval .add (Bin.eval .add (z₄.mem (word b 1)) (z₄.mem (word b 0))) (z₄.mem (word b 0))=_
    rw [M₄,M₃,show s.mem (word b 1)=_ from C.cols,C.rows,wAdd,wAdd]
    unfold cols
    congr 1
    omega
  have mW : z₅.reg 243=word b ((PlaceFixed.layout P r n H π).data x).map :=
    (K₄ _ (by decide) (by decide) (by decide) (by decide)).trans mp
  have sW : z₅.reg 64=word b (ColumnBank.slab (side g h x) n q r (cols r n)) := by
    have same : z₃.reg 64=z₂.reg 64 := by cases x <;> rfl
    exact (K₄ 64 (by decide) (by decide) (by decide) (by decide)).trans
      (same.trans ((K₂ 64 (by decide) (by decide) (by decide) (by decide)).trans source))
  have HS (z : Reg) (h₀ : z≠89) (h₁ : z≠90) (h₂ : z≠185) (h₃ : z≠203)
      (h₄ : z=246 ∨ z=247) : z₄.reg z=s.reg z := by
    have e₁ : z₁.reg z=z₀.reg z := by rcases h₄ with rfl|rfl <;> rfl
    have e₃ : z₃.reg z=z₂.reg z := by rcases h₄ with rfl|rfl <;> cases x <;> rfl
    exact (K₄ _ h₀ h₁ h₂ h₃).trans (e₃.trans ((K₂ _ h₀ h₁ h₂ h₃).trans (e₁.trans (C₀ _ h₀ h₁ h₂ h₃))))
  have result : v=execute (compute x) z₅ := by simp only [v,setup,execute_append];rfl
  rw [result]
  refine ⟨M₅,P₄.2,P₄.1,HS 246 (by decide) (by decide) (by decide) (by decide) (.inl rfl),
    HS 247 (by decide) (by decide) (by decide) (by decide) (.inr rfl),⟨⟨mW,?_,?_,nW⟩,
      ⟨sW,?_,?_,?_,?_,rfl,?_,?_,rW,nW,?_,?_⟩⟩⟩
  · change Bin.eval .mul (word b (if x then 3 else 2)) (z₄.reg 90)=_
    rw [P₄.2,wMul]
    rfl
  · change Bin.eval .mul (word b 4) (z₄.reg 90)=_
    rw [P₄.2,wMul]
    rfl
  · change Bin.eval .mul (word b 8) (z₄.reg 90)=_
    rw [P₄.2,wMul]
    rfl
  · change Bin.eval .mul (word b 6) (z₄.reg 90)=_
    rw [P₄.2,wMul]
    rfl
  · change Bin.eval .mul (word b 7) (z₄.reg 90)=_
    rw [P₄.2,wMul]
    rfl
  · change Bin.eval .mul (word b 9) (z₄.reg 90)=_
    rw [P₄.2,wMul]
    rfl
  · exact (HS 246 (by decide) (by decide) (by decide) (by decide) (.inl rfl)).trans D
  · exact (HS 247 (by decide) (by decide) (by decide) (by decide) (.inr rfl)).trans L
  · change Bin.eval .mul (word b 4) (z₄.reg 90)=_
    rw [P₄.2,wMul]
    rfl
  · change Bin.eval .mul (word b 5) (z₄.reg 90)=_
    rw [P₄.2,wMul]
    rfl

private theorem store_saves (x : Bool) (r : Reg) (h : r≠90) :
    Rows.saves r (block (store x))=true := by
  simp [store,fields,Bank.dump,Rows.saves,Rows.silent,block,h]

theorem emit_exec {x : Bool}
    (C : Cold.Primal P (PlaceFixed.layout P r n H π) B s H hb)
    (L : s.reg 247=word b (2^H)) (D : s.reg 246=word b H)
    (fit : Bank.ptr J n+32≤2^b) :
    ∃ t, Exec (emit J q g h x) s (side g h x+J+91) t ∧
      Descriptor (PlaceFixed.layout P r n H π) (slabs (Bank.ptr J n) x) t (Bank.ptr J n) x q H g h ∧
      t.reg 129=word b (Bank.ptr J n) ∧ t.reg 246=s.reg 246 ∧ t.reg 247=s.reg 247 ∧
      Load.Outside s t (pointer (Bank.ptr J n) x) fields.length := by
  let v := execute (setup J q g h x) s
  obtain ⟨mem,bp,one,baseD,baseL,R⟩ := setup_exec (J:=J) (x:=x) C L D
  let u := execute [.lit 90 (16*x.toNat),.alu .add 90 129 90] v
  have IU : Bank.At u (pointer (Bank.ptr J n) x) := by
    refine ⟨one,?_⟩
    change Bin.eval .add (v.reg 129) (word b (16*x.toNat))=_
    rw [bp,wAdd]
    rfl
  have es : ∀ r ∈ fields,u.reg r=v.reg r := by
    intro a h
    have hn : a≠90 := (show Bank.Safe fields from by unfold Bank.Safe fields;decide) a h |>.2
    exact (State.put_ne _ _ hn).trans (State.put_ne _ _ hn)
  have gf : pointer (Bank.ptr J n) x+fields.length≤2^b := by
    cases x
    · change Bank.ptr J n+0+16≤2^b;omega
    · change Bank.ptr J n+16+16≤2^b;omega
  obtain ⟨A,fr⟩ := Bank.dump_exec fields (by unfold Bank.Safe fields;decide) IU gf es
  let t := execute (store x) v
  have E : Exec (block (store x)) v (store x).length t := block_exec _ _
  have Ka (r : Reg) (h : r≠90) := Rows.saved E r (store_saves x r h)
  refine ⟨t,?_,⟨v,?_,R⟩,(Ka 129 (by decide)).trans bp,(Ka 246 (by decide)).trans baseD,
    (Ka 247 (by decide)).trans baseL,?_⟩
  · rw [←descriptorTicks]
    exact .seq (block_exec _ _) E
  · change Bank.Archive v (execute (store x) v) _ _
    rw [store,execute_append]
    exact A
  · intro a ha
    have eq : t=execute (Bank.dump fields) u := by simp only [t,store,execute_append];rfl
    rw [eq]
    exact (fr a ha).trans (congrFun mem a)

theorem descriptor_exec
    (C : Cold.Primal P (PlaceFixed.layout P r n H π) B s H hb)
    (L : s.reg 247=word b (2^H)) (D : s.reg 246=word b H)
    (space : stop (PlaceFixed.layout P r n H π) q H≤Bank.ptr J n)
    (fit : Bank.ptr J n+32≤2^b) :
    ∃ t, Exec (descriptorCode J q g h) s (g+h+2*J+182) t ∧
      (∀ x, Descriptor (PlaceFixed.layout P r n H π) (slabs (Bank.ptr J n) x) t
        (Bank.ptr J n) x q H g h) ∧ t.reg 129=word b (Bank.ptr J n) ∧
      t.reg 246=s.reg 246 ∧ t.reg 247=s.reg 247 ∧
      Load.Outside s t (Bank.ptr J n) 32 := by
  let Z := PlaceFixed.layout P r n H π
  let A := Bank.ptr J n
  obtain ⟨v,run₀,K₀,_,D₀,L₀,F₀⟩ := emit_exec (J:=J) (x:=false) C L D fit
  have hi : (Z.data false).scan≤A :=
    (C.room.scanOrder false).trans ((C.room.revStop false).trans space)
  have C₁ : Cold.Primal P Z B v H hb :=
    C.keep (fun a ha => F₀ a (.inl (ha.trans_le hi)))
  obtain ⟨t,run₁,K₁,J',D₁,L₁,F₁⟩ := emit_exec (J:=J) (x:=true) C₁ (L₀.trans L) (D₀.trans D) fit
  have previous : Descriptor Z (slabs A false) t A false q H g h := by
    obtain ⟨z,arc,Pins⟩ := K₀
    have strict : pointer A false+fields.length≤2^b := by change A+0+16≤2^b;omega
    have oldFrame (a : Word b) (_ : pointer A false≤a.val)
        (h : a.val<pointer A false+fields.length) : t.mem a=v.mem a :=
      F₁ a (.inl (by change a.val<A+16;change a.val<A+0+16 at h;omega))
    exact ⟨z,arc.frame strict oldFrame,Pins⟩
  refine ⟨t,?_,fun x => ?_,J',D₁.trans D₀,L₁.trans L₀,?_⟩
  · rw [show g+h+2*J+182=(side g h false+J+91)+(side g h true+J+91) by simp [side];omega]
    exact .seq run₀ run₁
  · cases x
    · exact previous
    · exact K₁
  · intro a ha
    change a.val<A ∨ A+32≤a.val at ha
    exact (F₁ a (by change a.val<A+16 ∨ A+16+16≤a.val;omega)).trans
      (F₀ a (by change a.val<A+0 ∨ A+0+16≤a.val;omega))

end WMI.PivotCache.TwinDual.Recode.Place
