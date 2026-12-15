import WMI.SearchStripeLoop

/-! # A nonempty stripe: take at most L targets and clear the unused active bits -/
namespace WMI.Search.Stripe
open WMI.RAM WMI.GX.Bits WMI.Search.Splice
variable {b a p n l k q i j r d w g h : ℕ} {s t u : State b} {side : Bool}
variable {x : Item} {xs : ℕ → Item}

structure Bank (s : State b) (side : Bool) (a p q h d g w l n k : ℕ) : Prop where
  active : s.reg 108=word b h
  tags : s.reg 93=word b a
  live : s.reg 94=word b p
  serial : s.reg 95=word b q
  out : s.reg 96=word b d
  planes : s.reg 97=word b g
  width : s.reg 98=word b (w+1)
  one : s.reg 99=word b 1
  kind : s.reg 100=word b (kind side)
  size : s.reg 103=word b n
  cap : s.reg 104=word b l
  done : s.reg 109=word b k

def select : Cmd := .seq (.op (.alu .lt 106 103 104))
  (.branch 106 (.op (.mov 102 103)) (.op (.mov 102 104)))
def clear : List Op :=
  [.lit 101 0,.store 97 101,.alu .sub 103 103 102]
def bump : List Op := [.alu .add 97 97 98,.alu .add 109 109 99]
def body := Cmd.seq select (.seq (block clear) (.seq loop (block bump)))
def code := Cmd.loop 103 body

theorem pick (pre : Bank s side a p q h d g w l n k) (len : n<2^b) (small : l≤b) :
    ∃ v j, Exec select s j v ∧ j≤4 ∧ Bank v side a p q h d g w l n k ∧
      v.reg 102=word b (min n l) ∧ v.mem=s.mem := by
  let t := (Op.alu .lt 106 103 104).exec s
  have test : t.reg 106=word b (if n < l then 1 else 0) := by
    change Bin.eval .lt (s.reg 103) (s.reg 104)=_
    rw [pre.size,pre.cap,Trials.lt len (small.trans_lt Nat.lt_two_pow_self)]
  by_cases hi : n < l
  · rw [ite_eq_left hi] at test
    have nz : t.reg 106≠word b 0 := by rw [test];exact Trials.nz ((show 1≤b by omega).trans_lt Nat.lt_two_pow_self)
    rw [min_eq_left hi.le]
    exact ⟨_,_,.seq .op (.yes nz .op),by decide,
      ⟨pre.active,pre.tags,pre.live,pre.serial,pre.out,pre.planes,pre.width,pre.one,
       pre.kind,pre.size,pre.cap,pre.done⟩,pre.size,rfl⟩
  · rw [ite_eq_right hi] at test
    rw [min_eq_right (by omega : l≤n)]
    exact ⟨_,_,.seq .op (.no test .op),by decide,
      ⟨pre.active,pre.tags,pre.live,pre.serial,pre.out,pre.planes,pre.width,pre.one,
       pre.kind,pre.size,pre.cap,pre.done⟩,pre.cap,rfl⟩

def Row (s : State b) (side : Bool) (d g w n : ℕ) (xs : ℕ → Item) :=
  Filled s side d g w 0 n xs ∧ ∀ i : Fin b, n≤ i.val → bit (s.mem (word b g)) i=false

theorem stripe (pre : Bank s side a p q h d g w l n k) (src : Tape s a p q h d w n xs)
    (bound : w+1≤b) (big : 1<b) (small : l≤b) (len : n<2^b)
    (low : d+2*n≤g) (fit : g+(w+1)<2^b) :
    let m := min n l
    ∃ t j, Exec body s j t ∧ j≤m*(14*(w+1)+22)+10 ∧
      Bank t side (a+m) (p+m) q h (d+2*m) (g+(w+1)) w l (n-m) (k+1) ∧
      Outside s t d (2*m) g (w+1) ∧ Row t side d g w m xs := by
  intro m
  have le : m≤n := min_le_left _ _
  have cap : m≤l := min_le_right _ _
  obtain ⟨v,j,go,price,vp,count,mem⟩ := pick pre len small
  let y := execute clear v
  have registers : Pins y side a p q h d g w 0 m :=
    ⟨vp.active,vp.tags,vp.live,vp.serial,vp.out,vp.planes,vp.width,vp.one,vp.kind,rfl,count⟩
  have set : y.mem=(s.write (word b g) (word b 0)).mem := by
    change (v.write (v.reg 97) (word b 0)).mem=_
    rw [vp.planes]
    simp [State.write,mem]
  have same (z : Word b) (hz : z.val≠g) : y.mem z=s.mem z := by
    rw [set,State.write_ne];intro he;rw [he,word_exact (by omega)] at hz;contradiction
  have data : Tape y a p q h d w m xs := fun i hi =>
    (src i (by omega)).keep le_rfl (by omega) (fun z hz => same _ (by omega))
  obtain ⟨u,rows,post,fr,full,unused⟩ := loop_exec registers data bound big (by omega) fit (by omega)
  let t := execute bump u
  have todo : y.reg 103=word b (n-m) := by
    change Bin.eval .sub (v.reg 103) (v.reg 102)=_
    rw [vp.size,count,Parser.sub le len]
  have last : u.reg 109=word b k := (loop_saved rows _ (by decide)).trans vp.done
  refine ⟨t,_,.seq go (.seq (block_exec _ _) (.seq rows (block_exec _ _))),
    by rw [show clear.length=3 by rfl,show bump.length=2 by rfl];omega,
    ⟨post.active,post.tags,post.live,post.serial,post.out,?_,post.width,post.one,
      post.kind,(loop_saved rows _ (by decide)).trans todo,
      (loop_saved rows _ (by decide)).trans vp.cap,?_⟩,
    fun z hz ht => (fr _ hz ht).trans (same z (by omega)),?_,?_⟩
  · change Bin.eval .add (u.reg 97) (u.reg 98)=_
    rw [post.planes,post.width,Parser.add]
  · change Bin.eval .add (u.reg 109) (u.reg 99)=_
    rw [last,post.one,Parser.add]
  · intro i hi
    obtain ⟨a,b⟩ := full i hi
    exact ⟨a,b⟩
  · intro lane hl
    change bit (u.mem (word b g)) lane=_
    rw [←Nat.add_zero g,unused 0 (by omega) _ (by omega),Nat.add_zero,set,State.write_eq]
    simp [bit]

end WMI.Search.Stripe
