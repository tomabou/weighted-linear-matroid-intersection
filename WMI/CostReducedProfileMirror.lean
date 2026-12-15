import WMI.GXCompactMargin
import WMI.CostReducedArmed
import WMI.CostReducedPeriod

/-! Move the actual original identifier tape once inside compact
lifecycle storage. The protected window stops before all three pinned
outer words. Returning digits take the same bytecode, but skip the
copy once the profile pointer equals its mirror. -/
namespace WMI.Cost.WideOuter.Reduced.ProfileMirror
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Contract WMI.Cost.Wide WMI.Cost.Trace WMI.PivotCache
open WMI.PivotCache.TwinDual WMI.PivotCache.Twin.Journal WMI.GX WMI.GX.Net WMI.GX.Net.Priority
noncomputable section

variable {F : Type} [Field F] {q b r k n g h P : ℕ} {s t : State b}
variable {e : F ≃ Fin q} {η : ℝ} {B : Twin.Engines e η g h}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}

def addr (B : Twin.Engines e η g h) (k : ℕ) := B.cell k-3-k
def tail : List Op :=
  [.lit 150 1,.lit 151 3,.lit 152 1,.load 153 152,
    .alu .sub 151 90 151,.alu .sub 151 151 153,.mov 156 151,
    .alu .add 153 153 150,.mov 152 150,.mov 155 150,.mov 150 191,
    .alu .eq 157 151 150]
def setup (j : ℕ) := Bank.position j ++ tail

def copy : Cmd := .seq ReducedCopy.code (block [.mov 191 156])

def ensure (j : ℕ) : Cmd := .seq (block (setup j)) (.branch 157 (block []) copy)

def ticks (j k : ℕ) : ℕ := j+23+7*(k+1)

theorem move (I : Profile s P lab)
    (hd : Bank.Header s keep.card) (S : Twin.Space q r keep.card g h)
    (width : B.cell keep.card<2^b)
    (sourceRoom : P=addr B keep.card ∨ B.cell keep.card≤P) :
    ∃ t toll, Exec (ensure B.reserve) s toll t ∧ toll≤ticks B.reserve keep.card ∧
      Profile t (addr B keep.card) lab ∧ t.reg 190=s.reg 190 ∧ t.reg 192=s.reg 192 ∧
      ∀ z : Word b, z.val<addr B keep.card ∨ addr B keep.card+(keep.card+1)≤z.val →
        t.mem z=s.mem z := by
  let k := keep.card
  let dst := addr B k
  let p := B.cell k
  have wide : p<2^b := width
  have R := PlaceFixed.slab_entry B S
  have hp : dst+(k+1)=p-2 := R.2.2
  have lo : 3+k≤p := by
    have h := R.1
    change PlaceFixed.slabBase B k 5≤dst at h
    have h' : 1≤PlaceFixed.slabBase B k 5 := by
      unfold PlaceFixed.slabBase
      have H : 0<PlaceFixed.X B k := Nat.pow_pos (by omega)
      omega
    unfold dst addr at *
    omega
  have fitK : k+1<2^b := by omega
  have fitD : dst<2^b := by omega
  have fitP : P<2^b := by have := I.fit;omega
  let x := execute (Bank.position B.reserve) s
  obtain ⟨A,mm,rr⟩ := Bank.position_exec B.reserve hd
  let u := execute tail x
  have loaded : x.mem (word b 1)=word b k := by rw [mm];exact hd
  have dAddr : Bin.eval .sub (Bin.eval .sub (x.reg 90) (word b 3)) (x.mem (word b 1))=word b dst := by
    have ap : x.reg 90=word b p := A.2
    rw [ap,loaded,wSub wide (by omega),wSub (by omega : p-3<2^b) (by omega : k≤p-3)]
    rfl
  have h₀ : u.reg 150=word b P :=
    (show x.reg 191=_ from (rr 191 (by decide) (by decide) (by decide) (by decide)).trans I.load)
  have h₁ : u.reg 151=word b dst := dAddr
  have h₃ : u.reg 153=word b (k+1) := by
    change Bin.eval .add (x.mem (word b 1)) (word b 1)=_
    rw [loaded,wAdd]
  have T : ReducedCopy.Args u P dst 1 (k+1) := ⟨h₀,h₁,rfl,h₃,rfl⟩
  have h₆ : u.reg 156=word b dst := dAddr
  have h₇ : u.reg 157=Bin.eval .eq (word b dst) (word b P) := by
    change Bin.eval .eq (u.reg 151) (u.reg 150)=_
    rw [h₁,h₀]
  have S₀ : Exec (block (setup B.reserve)) s (B.reserve+18) u := by
    unfold setup
    have ex : execute (Bank.position B.reserve ++ tail) s=u := by rw [execute_append]
    rw [←ex]
    have len : (Bank.position B.reserve ++ tail).length=B.reserve+18 := by
      rw [List.length_append,Twin.Spill.position_length]
      rfl
    rw [←len]
    exact block_exec _ _
  have mem : u.mem=s.mem := mm
  have cnt : u.reg 190=s.reg 190 := rr 190 (by decide) (by decide) (by decide) (by decide)
  have source : u.reg 191=s.reg 191 := rr 191 (by decide) (by decide) (by decide) (by decide)
  have out : u.reg 192=s.reg 192 := rr 192 (by decide) (by decide) (by decide) (by decide)
  rcases sourceRoom with R₀|R₁
  · have on : u.reg 157≠word b 0 := by
      rw [h₇,R₀]
      change word b (if (word b dst).val=(word b dst).val then 1 else 0)≠_
      split
      · exact wNonzero (by omega : 1<2^b) (by decide)
      · contradiction
    have E : Exec (ensure B.reserve) s (B.reserve+18+(1+0+1)) u :=
      .seq S₀ (.yes on (block_exec [] u))
    have J : Profile u dst lab := by
      rw [show dst=P from R₀.symm]
      exact I.preserve (lo:=0) (by omega) source (fun z _=>congrFun mem z)
    exact ⟨u,_,E,by unfold ticks;omega,J,cnt,out,fun z _=>congrFun mem z⟩
  · have rp : p≤P := R₁
    have off : u.reg 157=word b 0 := by
      rw [h₇]
      have ne : word b dst≠word b P := by
        intro H
        have H := congrArg Fin.val H
        rw [word_exact fitD,word_exact fitP] at H
        omega
      change word b (if (word b dst).val=(word b P).val then 1 else 0)=_
      have f : (word b dst).val≠(word b P).val := fun H=>ne (Fin.ext H)
      split
      · contradiction
      · rfl
    have Iwidth : P+1+k≤2^b := I.fit
    obtain ⟨v,E,V,_,outVals⟩ := ReducedCopy.copy T
      ⟨fun j h=>by simp only [Nat.mul_one];omega,by omega,fitK,by decide,
        fun j _=>.inr (by simp only [Nat.mul_one];omega)⟩
    let w := execute [.mov 191 156] v
    have pl : w.reg 191=word b dst :=
      (Rows.saved E 156 (by decide)).trans h₆
    have run : Exec (ensure B.reserve) s (B.reserve+18+(1+((1+7*(k+1))+1))) w :=
      .seq S₀ (.no off (.seq E (block_exec _ _)))
    have J : Profile w dst lab := by
      refine ⟨pl,?_,?_,by omega⟩
      · change v.mem (word b dst)=_
        rw [←Nat.add_zero dst,outVals 0 (by omega),Nat.zero_mul,Nat.add_zero,mem]
        exact I.count
      · intro j
        change v.mem (word b (Gather.selected dst j.val))=_
        rw [show Gather.selected dst j.val=dst+(j.val+1) by unfold Gather.selected;omega,
          outVals (j.val+1) (by have := j.isLt;omega),Nat.mul_one,mem]
        simpa only [Gather.selected,Nat.add_comm 1,Nat.add_assoc] using I.labels j
    exact ⟨w,_,run,by unfold ticks;omega,J,
      (Rows.saved E 190 (by decide)).trans cnt,(Rows.saved E 192 (by decide)).trans out,
      fun z hz=>(V z hz).trans (congrFun mem z)⟩

theorem retained {E : Type} [DecidableEq E] [DecidableEq F] {D₀ D₁ : Matrix (Fin r) E F}
    {c : GX.Scale D₀ D₁} {u : Stage c E E} {cmd : Cmd}
    {D : Delivery (n:=keep.card) B cmd s u} (S : Twin.Space q r keep.card g h)
    (A : VBank.Generic.RetainedAbove D t) (guard : B.cell keep.card<D.first)
    (pins : t.reg 191=s.reg 191) (I : Profile s (addr B keep.card) lab) :
    Profile t (addr B keep.card) lab := by
  have h := PlaceFixed.slab_entry B S
  have eq : addr B keep.card+(keep.card+1)=B.cell keep.card-2 := h.2.2
  have upper := I.fit
  have fit₀ : addr B keep.card<2^b := by omega
  have low z (a : addr B keep.card≤(z:Word b).val)
      (v : z.val<addr B keep.card+(keep.card+1)) : t.mem z=s.mem z := by
    have up : z.val≤B.cell keep.card := by omega
    exact A.2 _ (h.2.1.trans a) (up.trans_lt guard) (.inl up)
      (.inl (by unfold maskStart;omega))
  refine ⟨pins.trans I.load,?_,?_,I.fit⟩
  · rw [low _ (word_exact fit₀).ge (by rw [word_exact fit₀];omega)]
    exact I.count
  · intro j
    have hj := j.isLt
    have a : Gather.selected (addr B keep.card) j.val<2^b := by unfold Gather.selected;omega
    rw [low _ (by rw [word_exact a];unfold Gather.selected;omega)
      (by rw [word_exact a];unfold Gather.selected;omega)]
    exact I.labels j

end
end WMI.Cost.WideOuter.Reduced.ProfileMirror

