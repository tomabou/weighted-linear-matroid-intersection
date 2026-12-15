import WMI.SearchTallPins

/-!
# Producing both input operands in the transposed orientation

`leftCode` copies the short broadcast slab. `code` then transposes
only the selected columns of V from the live, padded transposed image.
A single contiguous lease is used for the two runtime operands.
-/
namespace WMI.Search.Gather.Tall
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.StepTranspose
variable {b q H k a x y src stride line table d tile buf p : ℕ} {s t u : State b}
variable {K : Type} {enc : K ≃ Fin q} {ids : ℕ → ℕ} {hb : 2^H≤b}
variable {X : Fin a → Fin k → K}
variable [Field K] {r n y₀ lease up bank steps : ℕ} {C : Cache K r n} {R : Fin a → Fin n}
variable {A : Matrix (Fin y) (Fin k) K} {Y : Matrix (Fin k) (Fin a) K}
variable {T : Config} {inner : Cmd} {α time : ℝ} {N space : ℕ}

structure Room (T : Config) (b q H a k y bank : ℕ) (ids : ℕ → ℕ) : Prop where
  lcopy : IndexCopy.RectRoom b q T.left T.table T.table T.ls q T.lease y k id id
  rcopy : IndexCopy.RectRoom b q T.vt T.line T.table T.vs q T.first a (Rows.parts k (2^H)) ids id
  fwd : Planes.Room b q T.first (T.lease+y*k*q) T.tile H a k
  rev : Planes.Room b q T.second T.dst T.tile H y a
  ids : T.line+a≤T.first
  ord : T.table+max (max y k) (Rows.parts a (2^H))≤T.first
  ordTile : T.table+max (max y k) (Rows.parts a (2^H))≤T.tile
  cold : T.first+a*Rows.stride k q (2^H)≤T.lease
  work : T.tile+2^H ≤ T.lease
  upper : Planes.endDst (T.lease+y*k*q) q H a k≤T.lease+bank
  slab : T.lease+bank≤T.second
  fit : T.lease<2^b
  height : 0<a
  width : 0<y

def Values (enc : K ≃ Fin q) (T : Config) (s : State b) (H : ℕ)
    (ids : ℕ → ℕ) (A : Matrix (Fin y) (Fin k) K) (Y : Matrix (Fin k) (Fin a) K)
    (hb : 2^H≤b) :=
  IndexCopy.Index s T.line a ids ∧
  IndexCopy.Index s T.table (max (max y k) (Rows.parts a (2^H))) id ∧
  (∀ i : Fin y, ∀ j : Fin k, ∀ l : Fin b, l.val<2^H →
    Enc (Image.codec enc) s (word b (T.left+i.val*T.ls+j.val*q)) l (A i j)) ∧
  source enc s T.vt T.vs H hb ids (fun i j => Y j i)

def start (enc : K ≃ Fin q) := Cmd.seq (leftCode q) (code enc)
def initCost (q a k y H : ℕ) := 10 + IndexCopy.rectCost q y k + ticks q a k H

def region (T : Config) (bank q H a k : ℕ) (s t : State b) :=
  ∀ z : Word b, (z.val<T.lease ∨ T.lease+bank≤z.val) →
    (z.val<T.first ∨ T.first+a*Rows.stride k q (2^H)≤z.val) →
    (z.val<T.tile ∨ T.tile+2^H≤z.val) → t.mem z=s.mem z

theorem identity_sub (I : IndexCopy.Index s table a id) (len : k≤a) : IndexCopy.Index s table k id :=
  fun j hj => I j (hj.trans_le len)

theorem inputs (pins : Regs T q a k y H s)
    (room : Room T b q H a k y bank ids)
    (data : Values enc T s H ids A Y room.fwd.lanes) :
    ∃ t steps, Exec (start enc) s steps t ∧ steps ≤ initCost q a k y H ∧
      region T bank q H a k s t ∧ keep s t ∧ Regs T q a k y H t ∧
      (∀ l : Fin b, l.val<2^H → Call.InMatrix enc t (word b T.lease) l 0 A) ∧
      Full enc t (T.lease+y*k*q) H (fun i j => Y j i) := by
  obtain ⟨ri,ci,src,vt⟩ := data
  have lo := room.cold
  have order := room.ord
  have line := room.ids
  have fit := room.fit
  have step := room.lcopy.endFit
  obtain ⟨u,run,_,mem,out⟩ := IndexCopy.rect_exec (left_ready pins) room.lcopy
    (identity_sub ci (by omega)) (identity_sub ci (by omega))
  have left : Exec (leftCode q) s (10+IndexCopy.rectCost q y k) u := .seq (block_exec _ _) run
  have hold : keep s u := fun i hi _ => Rows.saved left i (left_saves q i hi)
  have fr (z : Word b) (hz : z.val<T.first) : u.mem z=s.mem z := mem _ (.inl (by omega))
  have ri' : IndexCopy.Index u T.line a ids :=
    fun i hi => (fr _ (by rw [word_exact (by omega)];omega)).trans (ri _ hi)
  have ci' : IndexCopy.Index u T.table (Rows.parts k (2^H)) id := by
    have cap := Rows.parts_le (n:=k) (Nat.two_pow_pos H)
    intro i hi
    exact (fr _ (by rw [word_exact (by omega)];omega)).trans (ci i (by omega))
  have vt' : source enc u T.vt T.vs H room.fwd.lanes ids (fun i j => Y j i) := by
    intro i j
    have range := room.rcopy.sourceLow _ i.isLt _ (PanelWalk.covers (Nat.two_pow_pos H) j)
    simp only [id_eq] at range
    exact PlaneTerm.enc_keep enc (by omega) (fun z _ _ => fr _ (by omega)) (vt i j)
  obtain ⟨t,l,second,price,frame,full,save⟩ :=
    execute_code (pins.stable hold).input room.fwd room.rcopy ri' ci' vt' room.height
  have saved : keep s t := fun i hi h => (save i hi h).trans (hold i hi h)
  refine ⟨_,_,.seq left second,by unfold initCost;omega,?_,saved,pins.stable saved,?_,full⟩
  · intro z hz hz' hw
    have high := room.upper
    have eq : y*(k*q)=y*k*q := by ring
    have len := output_size (T.lease+y*k*q) q H a k
    exact (frame _ hz' (by omega) hw).trans (mem _ (by omega))
  intro l hl i j
  rw [word_exact fit,Nat.zero_mul,Nat.add_zero]
  have hi := Nat.mul_le_mul_right (k*q) (Nat.succ_le_of_lt i.isLt)
  have hj := Nat.mul_le_mul_right q (Nat.succ_le_of_lt j.isLt)
  rw [Nat.succ_mul] at hi hj
  have eq : y*(k*q)=y*k*q := by ring
  have work := room.work
  apply PlaneTerm.enc_keep enc (by omega) (fun z _ _ => frame _ (by omega) (.inl (by omega)) (by omega))
  exact WMI.PivotCache.Gather.copy_enc enc l
    (fun z hz => out _ i.isLt _ j.isLt z hz) (src _ _ l hl)

end WMI.Search.Gather.Tall
