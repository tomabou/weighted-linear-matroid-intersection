import WMI.SearchGatherLoad
import WMI.GXWriteLane

/-!
# Constructing target stripes from the Step order and physical live slots

One serial is read per physical target, including an old consumed slot.
Its value only matters on the unconsumed ones. The live bit is placed
as the additional low bit in the same scatter while the tag pair is
copied to the adjacent merge table. Neither field rows nor a predicted
list of hits are consulted.
-/
namespace WMI.Search.Stripe
open WMI.RAM WMI.GX.Bits WMI.Search.Splice
variable {b a p n l k q i j r d w g h : ℕ} {s t u : State b} {side : Bool}

structure Item where
  label : ℕ
  active : Bool
  price : ℕ

variable {x : Item} {xs : ℕ → Item}

def Item.code (x : Item) := x.price+x.price+x.active.toNat

theorem Item.bound (small : x.price<2^w) : x.code<2^(w+1) := by
  rw [Item.code,Nat.pow_succ]
  cases he : x.active <;> simp <;> omega

theorem Item.low (x : Item) : x.code.testBit 0=x.active := by
  rw [Nat.testBit_zero,Item.code]
  cases he : x.active <;> simp <;> omega

theorem Item.high (x : Item) (i : ℕ) : x.code.testBit (1+i)=x.price.testBit i := by
  rw [Nat.add_comm,←Nat.testBit_div_two,show x.code/2=x.price by
    rw [Item.code];cases he : x.active <;> simp <;> omega]

def kind (side : Bool) := 29+side.toNat

structure Source (s : State b) (a p q h d w : ℕ) (x : Item) : Prop where
  tag : s.mem (word b a)=word b x.label
  live : ∃ j, s.mem (word b p)=word b j ∧ h+j<d ∧ s.mem (word b (h+j))=word b x.active.toNat
  serial : s.mem (word b (q+x.label))=word b x.price
  tLow : a<d
  lLow : p<d
  sLow : q+x.label<d
  bound : x.price<2^w

structure Pins (s : State b) (side : Bool) (a p q h d g w i n : ℕ) : Prop where
  active : s.reg 108=word b h
  tags : s.reg 93=word b a
  live : s.reg 94=word b p
  serial : s.reg 95=word b q
  out : s.reg 96=word b d
  planes : s.reg 97=word b g
  width : s.reg 98=word b (w+1)
  one : s.reg 99=word b 1
  kind : s.reg 100=word b (kind side)
  lane : s.reg 101=word b i
  rem : s.reg 102=word b n

def Pair (s : State b) (side : Bool) (d : ℕ) (x : Item) :=
  s.mem (word b d)=word b (kind side) ∧ s.mem (word b (d+1))=word b x.label

def fetch : List Op :=
  [.load 105 93,.load 106 94,.alu .add 106 108 106,.load 106 106,.alu .add 107 95 105,.load 114 107,
   .alu .add 114 114 114,.alu .add 114 114 106,.mov 110 97,.mov 111 101,.mov 113 98]
def table : List Op := Trials.store 96 99 [100,105]
def step : List Op :=
  [.alu .add 93 93 99,.alu .add 94 94 99,.alu .add 101 101 99,.alu .sub 102 102 99]

def tick := Cmd.seq (block fetch) (.seq (block table) (.seq (block step) Index.scatter))
def loop := Cmd.loop 102 tick

theorem prepare (pins : Pins s side a p q h d g w i (n+1))
    (src : Source s a p q h d w x) (bound : w+1≤b) :
    let t := execute fetch s
    t.reg 105=word b x.label ∧ (t.reg 114).val=x.code ∧
    t.reg 110=word b g ∧ t.reg 111=word b i ∧ t.reg 113=word b (w+1) := by
  intro t
  refine ⟨by change s.mem (s.reg 93)=_;rw [pins.tags,src.tag],?_,
    pins.planes,pins.lane,pins.width⟩
  let u := s.mem (Bin.eval .add (s.reg 95) (s.mem (s.reg 93)))
  have val : u=word b x.price := by
    unfold u;rw [pins.serial,pins.tags,src.tag,Parser.add,src.serial]
  obtain ⟨j,read,_,hit⟩ := src.live
  change (Bin.eval .add (Bin.eval .add u u) (s.mem (Bin.eval .add (s.reg 108) (s.mem (s.reg 94))))).val=_
  rw [val,pins.live,pins.active,read,Parser.add,Parser.add,hit,Parser.add]
  exact word_exact ((Item.bound src.bound).trans_le (Nat.pow_le_pow_right (by decide) bound))

theorem next (pins : Pins s side a p q h d g w i (n+1)) (fit : d+2<2^b)
    (size : n+1<2^b) (tag : s.reg 105=word b x.label) :
    let t := execute step (execute table s)
    Pins t side (a+1) (p+1) q h (d+2) g w (i+1) n ∧ Pair t side d x ∧
    Parser.Frame s t d 2 := by
  intro t
  have values : Trials.Values s [100,105] [kind side,x.label] :=
    ⟨pins.kind,tag,trivial⟩
  obtain ⟨written,fr,last,keep⟩ := Trials.store_exec values pins.out pins.one (by decide)
    (by decide) fit
  refine ⟨⟨pins.active,?_,?_,pins.serial,last,pins.planes,pins.width,pins.one,pins.kind,?_,?_⟩,
    ⟨written.1,written.2.1⟩,fr⟩
  · change Bin.eval .add (s.reg 93) (s.reg 99)=_
    rw [pins.tags,pins.one,Parser.add]
  · change Bin.eval .add (s.reg 94) (s.reg 99)=_
    rw [pins.live,pins.one,Parser.add]
  · change Bin.eval .add (s.reg 101) (s.reg 99)=_
    rw [pins.lane,pins.one,Parser.add]
  · change Bin.eval .sub (s.reg 102) (s.reg 99)=_
    rw [pins.rem,pins.one,Parser.sub (by omega) size,Nat.add_sub_cancel]

def Outside (s t : State b) (d k g m : ℕ) :=
  ∀ z : Word b, (z.val<d ∨ d+k≤z.val) → (z.val<g ∨ g+m≤z.val) → t.mem z=s.mem z

theorem tick_exec (pins : Pins s side a p q h d g w i (n+1))
    (src : Source s a p q h d w x) (bound : w+1≤b) (big : 1<b)
    (low : d+2 ≤ g) (fit : g+(w+1)<2^b) (size : n+1<2^b) (hi : i<b) :
    ∃ t, Exec tick s (14*(w+1)+20) t ∧ Pins t side (a+1) (p+1) q h (d+2) g w (i+1) n ∧
      Pair t side d x ∧ Outside s t d 2 g (w+1) ∧
      Index.Points s t g (w+1) ⟨i,hi⟩ x.code := by
  let v := execute fetch s
  let y := execute step (execute table v)
  have inV : Pins v side a p q h d g w i (n+1) :=
    ⟨pins.active,pins.tags,pins.live,pins.serial,pins.out,pins.planes,pins.width,pins.one,pins.kind,
     pins.lane,pins.rem⟩
  obtain ⟨tag,val,addr,lane,width⟩ := prepare pins src bound
  obtain ⟨post,pair,fr⟩ := next inV (by omega) size tag
  have H : Index.At y g (w+1) ⟨i,hi⟩ := by
    refine ⟨?_,?_,?_,fit,big⟩
    · change (v.reg 110).val=g
      rw [addr,word_exact (by omega)]
    · change (v.reg 111).val=i
      rw [lane,word_exact (hi.trans Nat.lt_two_pow_self)]
    · change (v.reg 113).val=w+1
      rw [width,word_exact (by omega)]
  obtain ⟨t,go,frame,points⟩ := Index.write H val
  have save (j : Reg) (hj : j.val<110) : t.reg j=y.reg j := frame.reg j (.inl hj)
  have pass (j : ℕ) (hj : j<g) : t.mem (word b j)=y.mem (word b j) :=
    frame.mem _ (.inl (by rw [word_exact (by omega)];exact hj))
  rw [show 14*(w+1)+20=fetch.length+(table.length+(step.length+(14*(w+1)+1))) by
     rw [show fetch.length=11 by rfl,show table.length=4 by rfl,show step.length=4 by rfl];omega]
  refine ⟨t,.seq (block_exec _ _) (.seq (block_exec _ _) (.seq (block_exec _ _) go)),
    ⟨(save _ (by decide)).trans post.active,(save _ (by decide)).trans post.tags,(save _ (by decide)).trans post.live,
      (save _ (by decide)).trans post.serial,(save _ (by decide)).trans post.out,
      (save _ (by decide)).trans post.planes,(save _ (by decide)).trans post.width,
      (save _ (by decide)).trans post.one,(save _ (by decide)).trans post.kind,
      (save _ (by decide)).trans post.lane,(save _ (by decide)).trans post.rem⟩,
    ⟨(pass _ (by omega)).trans pair.1,(pass _ (by omega)).trans pair.2⟩,
    fun z hz hy => (frame.mem _ hy).trans (fr _ hz),?_⟩
  intro j hj lane
  rw [points j hj lane,show y.mem (word b (g+j))=s.mem (word b (g+j)) from
    fr _ (.inr (by rw [word_exact (by omega)];omega))]

end WMI.Search.Stripe
