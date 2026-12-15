import WMI.SearchStripeSlots
import WMI.GXBroadcast

/-! # One serial broadcast per Step-native source slot -/
namespace WMI.Search.Stripe.SourceRows
open WMI.RAM WMI.GX.Bits
variable {b a p n l k q i j r d w g h : ℕ} {s t u : State b} {side : Bool}
variable {x : Item} {xs : ℕ → Item}

structure Pins (s : State b) (a q d w n : ℕ) : Prop where
  tags : s.reg 93=word b a
  serial : s.reg 95=word b q
  out : s.reg 96=word b d
  width : s.reg 98=word b w
  one : s.reg 99=word b 1
  size : s.reg 103=word b n

structure Cell (s : State b) (a q d w : ℕ) (x : Item) : Prop where
  tag : s.mem (word b a)=word b x.label
  serial : s.mem (word b (q+x.label))=word b x.price
  tLow : a<d
  sLow : q+x.label<d
  bound : x.price<2^w

def Tape (s : State b) (a q d w n : ℕ) (xs : ℕ → Item) :=
  ∀ i<n, Cell s (a+i) q d w (xs i)

def prep : List Op :=
  [.load 105 93,.alu .add 105 95 105,.load 114 105,.mov 110 96,.mov 113 98,
   .alu .add 93 93 99,.alu .add 96 96 98,.alu .sub 103 103 99]
def body := Cmd.seq (block prep) Broadcast.code
def code := Cmd.loop 103 body

theorem one (pins : Pins s a q d w (n+1)) (cell : Cell s a q d w x)
    (small : w≤b) (big : 1<b) (len : n+1<2^b) (fit : d+w<2^b) :
    ∃ t, Exec body s (10*w+9) t ∧ Pins t (a+1) q (d+w) w n ∧
      Parser.Frame s t d w ∧ ∀ i : Fin b, Lane t d w i x.price := by
  let v := execute prep s
  have ready : Broadcast.Ready v d w x.price := by
    refine ⟨?_,?_,?_,fit,big⟩
    · change (s.reg 96).val=_
      rw [pins.out,word_exact (by omega)]
    · change (s.reg 98).val=_
      rw [pins.width,word_exact (by omega)]
    · change (s.mem (Bin.eval .add (s.reg 95) (s.mem (s.reg 93)))).val=_
      rw [pins.serial,pins.tags,cell.tag,Parser.add,cell.serial,
        word_exact (cell.bound.trans_le (Nat.pow_le_pow_right (by decide) small))]
  have next : Pins v (a+1) q (d+w) w n := by
    refine ⟨?_,pins.serial,?_,pins.width,pins.one,?_⟩
    · change Bin.eval .add (s.reg 93) (s.reg 99)=_
      rw [pins.tags,pins.one,Parser.add]
    · change Bin.eval .add (s.reg 96) (s.reg 98)=_
      rw [pins.out,pins.width,Parser.add]
    · change Bin.eval .sub (s.reg 103) (s.reg 99)=_
      rw [pins.size,pins.one,Parser.sub (by omega) len,Nat.add_sub_cancel]
  obtain ⟨t,go,fr,lanes⟩ := Broadcast.run ready cell.bound
  rw [show 10*w+9=prep.length+(10*w+1) by rw [show prep.length=8 by rfl];omega]
  exact ⟨t,.seq (block_exec _ _) go,
    ⟨(fr.reg _ (by decide)).trans next.tags,(fr.reg _ (by decide)).trans next.serial,
     (fr.reg _ (by decide)).trans next.out,(fr.reg _ (by decide)).trans next.width,
     (fr.reg _ (by decide)).trans next.one,(fr.reg _ (by decide)).trans next.size⟩,
    fun z hz => fr.mem _ hz,fun i => lanes i⟩

theorem run (pins : Pins s a q d w n) (data : Tape s a q d w n xs)
    (small : w≤b) (big : 1<b) (len : n<2^b) (fit : d+n*w<2^b) :
    ∃ t, Exec code s (n*(10*w+11)+1) t ∧ Parser.Frame s t d (n*w) ∧
      ∀ j<n, ∀ i : Fin b, Lane t (d+j*w) w i (xs j).price := by
  induction n generalizing d s a xs with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add]
    exact ⟨s,.stop pins.size,fun _ _ => rfl,by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul n] at fit
    obtain ⟨v,go,next,fr,head⟩ := one pins (data 0 (by omega)) small big len (by omega)
    have tail : Tape v (a+1) q (d+w) w n (fun j => xs (j+1)) := by
      intro j hj
      obtain ⟨tag,ser,lo,hi,le⟩ := data (j+1) (by omega)
      change Cell v (a+1+j) q (d+w) w (xs (j+1))
      rw [show a+1+j=a+(j+1) by omega]
      exact ⟨(fr _ (.inl (by rw [word_exact (by omega)];omega))).trans tag,
        (fr _ (.inl (by rw [word_exact (by omega)];omega))).trans ser,by omega,by omega,le⟩
    obtain ⟨t,rest,frame,body⟩ := ih next tail (by omega) (by omega)
    have nz : s.reg 103≠word b 0 := by rw [pins.size];exact Emit.nz (by omega) len
    rw [show (n+1)*(10*w+11)+1=1+(10*w+9)+1+(n*(10*w+11)+1) by
      rw [Nat.succ_mul n];omega,Nat.succ_mul n w]
    refine ⟨t,.more nz go rest,fun z hz => (frame z (by omega)).trans (fr z (by omega)),?_⟩
    intro j hj lane
    cases j with
    | zero =>
      rw [Nat.zero_mul,Nat.add_zero]
      exact Gather.lane_keep (head lane) le_rfl (by omega)
        (fun z hz => frame _ (.inl hz))
    | succ j =>
      rw [show d+(j+1)*w=d+w+j*w by rw [Nat.succ_mul];omega]
      exact body j (by omega) lane

theorem saved (go : Exec code s k t) (j : Reg)
    (hj : j.val<93 ∨ 121<j.val) : t.reg j=s.reg j := by
  have ne (i : Reg) (p : 93 ≤ i.val ∧ i.val ≤ 121) : j≠i := by rintro rfl;omega
  apply PivotCache.Move.Preserves.value go
  simp only [code,body,prep,Broadcast.code,Broadcast.line,block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)

end WMI.Search.Stripe.SourceRows
