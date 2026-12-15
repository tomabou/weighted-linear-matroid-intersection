import WMI.SearchBuildGrid

/-! # A stream of eight-word records with composable frame guarantees -/
namespace WMI.Search.Build
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials
variable {b r n h i j k l a p q d m pc z : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {shield' : Reg → Prop}
variable {G : Grid b}
variable {ls rs : List Line} {up : Bool} {w : Reg} {regs : List Reg}

def encode (ls : List Line) := ls.flatMap Line.encode

theorem encode_length (ls : List Line) : (encode ls).length=8*ls.length := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    change (x.encode++encode xs).length=_
    rw [List.length_append,ih,List.length_cons,show x.encode.length=8 from rfl];omega

theorem as_image (h : Lanes.Written s pc (encode ls)) : image s pc ls := by
  induction ls generalizing pc with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,trivial⟩,ih h.2.2.2.2.2.2.2.2⟩

def Care (r : Reg) := (40 ≤ r.val ∧ r.val ≤ 49) ∨ r=52 ∨ r=56 ∨ 87 ≤ r.val
def Same (s t : State b) := ∀ r : Reg, Care r → t.reg r=s.reg r

structure Emitted (s t : State b) (pc : ℕ) (ls : List Line) : Prop where
  records : image t pc ls
  memory : Parser.Frame s t pc (8*ls.length)
  pins : Same s t

theorem Emitted.seq (out : Emitted s t pc ls)
    (tail : Emitted t u (pc+8*ls.length) rs)
    (fit : pc+8*ls.length < 2^b) : Emitted s u pc (ls++rs) := by
  refine ⟨image_cat.mpr ⟨image_low out.records le_rfl fit (fun _ hz => tail.memory _ (.inl hz)),
    tail.records⟩,?_,fun r hr => (tail.pins _ hr).trans (out.pins _ hr)⟩
  intro z hz
  rw [List.length_append] at hz
  exact (tail.memory _ (by omega)).trans (out.memory _ (by omega))

structure Fixed (G : Grid b) (s : State b) : Prop where
  step : s.reg 40=word b G.step
  offset : s.reg 41=word b G.offset
  marks : s.reg 42=word b (8*G.n)
  atoms : s.reg 43=word b G.atoms
  ranks : s.reg 44=word b G.ranks
  geometry : s.reg 45=word b G.geometry
  zero : s.reg 46=word b 0
  unit : s.reg 47=word b 1
  six : s.reg 48=word b 6
  four : s.reg 49=word b 4
  total : s.reg 52=word b (2^G.height)
  busy : s.reg 56=word b 1
  bits : 1 < b
  fit : 6*2^G.height < 2^b
  gap : 8*G.n ≤ G.step

theorem Fixed.keep (fix : Fixed G s) (fr : Same s t) : Fixed G t := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,fix.bits,fix.fit,fix.gap⟩
  all_goals rw [fr _ (by unfold Care;decide)]
  all_goals first | exact fix.step | exact fix.offset | exact fix.marks | exact fix.atoms | exact fix.ranks | exact fix.geometry | exact fix.zero | exact fix.unit | exact fix.six | exact fix.four | exact fix.total | exact fix.busy

structure Cursor (s : State b) (p pc j h : ℕ) (up : Bool) : Prop where
  pos : s.reg 50=word b p
  out : s.reg 51=word b pc
  idx : s.reg 53=word b j
  width : s.reg 54=word b (2^h)
  back : s.reg 55=word b up.toNat

structure Args (G : Grid b) (s : State b) (p pc j h : ℕ) (up : Bool) : Prop
    extends Fixed G s, Cursor s p pc j h up where
  low : G.geometry+2*2^G.height ≤ pc
  dir : ∀ i < 2^G.height, s.mem (word b (G.geometry+2*i))=word b (G.cut i) ∧
    s.mem (word b (G.geometry+2*i+1))=word b (G.twin i).addr

def emit (regs : List Reg) := Trials.store 51 47 regs

theorem written (args : Args G s p pc j h up) (avoid : (51 : Reg) ∉ regs)
    (data : Trials.Values s regs (encode ls)) (fit : pc+8*ls.length < 2^b) :
    let t := execute (emit regs) s
    Emitted s t pc ls ∧ Args G t p (pc+8*ls.length) j h up := by
  intro t
  obtain ⟨w,m,next,keep⟩ := store_exec data args.out args.unit (by decide) avoid
    (by rw [encode_length];exact fit)
  rw [encode_length] at m next
  have same : Same s t := by
    intro r hr
    exact keep _ (by rintro rfl;revert hr;unfold Care;decide)
  have low := args.low
  refine ⟨⟨as_image w,m,same⟩,args.toFixed.keep same,
    ⟨(keep _ (by decide)).trans args.pos,next,(keep _ (by decide)).trans args.idx,
      (keep _ (by decide)).trans args.toCursor.width,(keep _ (by decide)).trans args.back⟩,
      by omega,?_⟩
  intro i hi
  have fr (x : ℕ) (hx : x<pc) : t.mem (word b x)=s.mem (word b x) :=
    m _ (.inl (by rw [word_exact (by omega)];exact hx))
  exact ⟨(fr _ (by omega)).trans (args.dir _ hi).1,(fr _ (by omega)).trans (args.dir _ hi).2⟩

end WMI.Search.Build
