import WMI.SearchCutoffPad

/-! # The actual dyadic separator directory, with a strict sparse size bound -/
namespace WMI.Search.Cuts
open WMI.RAM
variable {b a p n l k q i j r d w g h u v m z : ℕ} {s t y : State b}
variable {xs : List Key}

def cuts (r : ℕ) (xs : List Key) := List.replicate (count r) 0 ++ selected r xs

theorem length (exactCount : (selected r xs).length=r*2) : (cuts r xs).length=total r := by
  rw [cuts,List.length_append,List.length_replicate,exactCount,count]
  have := enough r;omega

structure Args (s : State b) (p n a u v r d q w : ℕ) : Prop where
  src : s.reg 60=word b p
  rem : s.reg 61=word b n
  base : s.reg 62=word b a
  left : s.reg 63=word b u
  right : s.reg 64=word b v
  rows : s.reg 65=word b r
  out : s.reg 66=word b d
  header : s.reg 67=word b q
  stride : s.reg 68=word b w

def prefixCode := Cmd.seq (block init) (.seq grow (.op finish))

theorem prepare_exec (args : Args s p n a u v r d q w)
    (hr : 0<r) (fit : total r<2^b) :
    ∃ t, Exec prefixCode s (4*height r+9) t ∧ Pins t p n a u v r d q w ∧
      t.reg 76=word b (count r) ∧ t.reg 73=word b 0 ∧
      t.reg 52=word b (total r) ∧ t.mem=s.mem := by
  have cap := enough r
  have start : Growth (execute init s) r 0 := by
    have val : Bin.eval .add (s.reg 65) (s.reg 65)=word b (r*2) := by
      rw [args.rows,Parser.add,Nat.mul_two]
    have lim : Bin.eval .add (Bin.eval .add (s.reg 65) (s.reg 65)) (word b 1)=
        word b (r*2+1) := by rw [val,Parser.add]
    refine ⟨rfl,val,lim,?_⟩
    change Bin.eval .lt (word b 1) (Bin.eval .add (Bin.eval .add (s.reg 65) (s.reg 65))
      (word b 1))=_
    rw [lim,Trials.lt (by omega) (by omega),pow_zero]
  obtain ⟨y,go,cur,last,mem,save⟩ := grow_exec start (Nat.zero_le _) hr fit
  rw [Nat.sub_zero] at go
  rw [show 4*height r+9=init.length+(4*height r+1+1) by rw [show init.length=7 by rfl];omega]
  refine ⟨_,.seq (block_exec _ _) (.seq go .op),
    ⟨(save _ (by decide) (by decide)).trans args.src,(save _ (by decide) (by decide)).trans args.rem,
     (save _ (by decide) (by decide)).trans args.base,(save _ (by decide) (by decide)).trans args.left,
     (save _ (by decide) (by decide)).trans args.right,(save _ (by decide) (by decide)).trans args.rows,
     (save _ (by decide) (by decide)).trans args.out,(save _ (by decide) (by decide)).trans args.header,
     (save _ (by decide) (by decide)).trans args.stride,save _ (by decide) (by decide),
     save _ (by decide) (by decide)⟩,?_,save _ (by decide) (by decide),cur,mem⟩
  change Bin.eval .sub (y.reg 52) (y.reg 77)=_
  rw [cur,last,Parser.sub cap.le fit,count]

theorem keep52 (go : Exec (.seq pad code) s k t) : t.reg 52=s.reg 52 := by
  apply PivotCache.Move.Preserves.value go
  decide

theorem saved (go : Exec algorithm s k t) (i : Reg) (hi : i.val<52 ∨ 79 < i.val) :
    t.reg i=s.reg i := by
  have ne (j : Reg) (hj : 52≤j.val ∧ j.val≤79) : i≠j := by rintro rfl;omega
  apply PivotCache.Move.Preserves.value go
  simp only [algorithm,init,grow,double,finish,pad,code,step,fetch,orient,inspect,emit,
    block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)

def work (r n : ℕ) := 4*height r+8*count r+26*n+11

theorem run (args : Args s p xs.length a u v r d q w) (source : Input s p a u v d xs)
    (exactCount : (selected r xs).length=r*2)
    (hr : 0<r) (size : xs.length<2^b) (fit : d+2*total r<2^b) :
    ∃ t k, Exec algorithm s k t ∧ k≤work r xs.length ∧
      t.reg 52=word b (total r) ∧ Parser.Frame s t d (2*total r) ∧
      Image t d q w (cuts r xs) := by
  have more := enough r
  have cnt : count r+r*2=total r := by unfold count;omega
  have big : 1<b := by by_contra! h;have h₂ := Nat.pow_le_pow_right (by decide : 0<2) h;omega
  obtain ⟨t,pre,pins,m,zero,top,mem⟩ := prepare_exec args hr (by omega)
  obtain ⟨y,padRun,next,fr,left⟩ := pad_exec pins m zero (by omega)
  have input := source.keep (z:=d+2*count r) (t:=y) (by omega) (by omega)
    (fun i hi => (fr _ (.inl hi)).trans (congrFun mem i))
  obtain ⟨z,k,go,price,frame,right⟩ := scan next input big size (by omega) (by omega)
  have front : Image z d q w (cuts r xs) := left.append
    (by rw [List.length_replicate];exact right)
    (by rw [List.length_replicate];omega)
    (fun i hi => frame _ (.inl (by rwa [List.length_replicate] at hi)))
  have post := (keep52 (.seq padRun go)).trans top
  have compose {s t y : State b} {x k : ℕ}
      (p : Exec prefixCode s x t) (q : Exec (.seq pad code) t k y) :
      ∃ j, Exec algorithm s j y ∧ j=x+k := by
    cases p with | seq a h =>
      cases h with | seq b c =>
        exact ⟨_,.seq a (.seq b (.seq c q)),by omega⟩
  obtain ⟨j,exec,eq⟩ := compose pre (.seq padRun go)
  exact ⟨_,_,exec,by unfold work;omega,post,
    fun i hi => (frame _ (by omega)).trans ((fr _ (by omega)).trans (congrFun mem i)),front⟩

end WMI.Search.Cuts
