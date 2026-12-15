import WMI.SearchBuildWalk

/-! # Actual schedule image and trailer produced without static-script advice -/
namespace WMI.Search.Build
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials
variable {b r n h i j k l a p q d m pc z : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {shield' : Reg → Prop}
variable {G : Grid b}
variable {ls rs : List Line} {up : Bool} {w : Reg} {regs : List Reg}

def init : List Op :=
  [.lit 46 0,.lit 47 1,.lit 48 6,.lit 49 4,.lit 53 0,.mov 54 52,.lit 55 0,.lit 56 1,
   .mov 87 51,.mov 88 40,.alu .mul 89 48 52,.lit 58 5,.alu .sub 89 89 58]
def tail : List Op :=
  [.lit 47 1,.alu .add 58 50 88,.alu .mul 4 89 88,.alu .sub 4 50 4]
def generate := Cmd.seq (block init) (.seq loop (.seq (block tail) (block (emit [50,58]))))

structure Source (G : Grid b) (s : State b) (p pc : ℕ) : Prop where
  step : s.reg 40=word b G.step
  offset : s.reg 41=word b G.offset
  marks : s.reg 42=word b (8*G.n)
  atoms : s.reg 43=word b G.atoms
  ranks : s.reg 44=word b G.ranks
  geometry : s.reg 45=word b G.geometry
  total : s.reg 52=word b (2^G.height)
  pos : s.reg 50=word b p
  out : s.reg 51=word b pc
  bits : 1 < b
  fit : 6*2^G.height < 2^b
  gap : 8*G.n ≤ G.step
  low : G.geometry+2*2^G.height ≤ pc
  dir : ∀ i < 2^G.height, s.mem (word b (G.geometry+2*i))=word b (G.cut i) ∧
    s.mem (word b (G.geometry+2*i+1))=word b (G.twin i).addr
  space : pc+8*span G.height+2 ≤ p
  limit : atEnd G p G.height + G.step < 2^b

theorem Source.init (src : Source G s p pc) :
    let t := execute Build.init s
    Args G t p pc 0 G.height false ∧ t.reg 87=word b pc ∧ t.reg 88=word b G.step ∧
      t.reg 89=word b (span G.height) ∧ ∀ r : Reg, 90 ≤ r.val → t.reg r=s.reg r := by
  intro t
  refine ⟨⟨⟨src.step,src.offset,src.marks,src.atoms,src.ranks,src.geometry,rfl,rfl,rfl,rfl,
      src.total,rfl,src.bits,src.fit,src.gap⟩,⟨src.pos,src.out,rfl,src.total,rfl⟩,
        src.low,src.dir⟩,src.out,src.step,?_,?_⟩
  · change Bin.eval .sub (Bin.eval .mul (word b 6) (s.reg 52)) (word b 5)=_
    have hx : 0 < (2:ℕ)^G.height := Nat.pow_pos (by decide)
    rw [src.total,Trials.mul,Parser.sub (by omega) src.fit];rfl
  · intro r hr
    apply PivotCache.Move.Preserves.value (block_exec _ _)
    simp only [Build.init,block,PivotCache.Move.Preserves]
    repeat' first | constructor | rintro rfl;revert hr;decide

structure Generated (G : Grid b) (s t : State b) (p pc : ℕ) : Prop where
  ptr : t.reg 87=word b pc
  count : t.reg 89=word b (span G.height)
  root : t.reg 4=word b p
  data : image t pc (calls G G.height 0 p)
  last : Lanes.Written t (pc+8*span G.height) [atEnd G p G.height,atEnd G p G.height+G.step]
  memory : Parser.Frame s t pc (8*span G.height+2)
  pins : ∀ r : Reg, 90 ≤ r.val → t.reg r=s.reg r

theorem generate_exec (src : Source G s p pc) :
    ∃ t cpu, Exec generate s cpu t ∧ cpu ≤ 102*span G.height+33 ∧ Generated G s t p pc := by
  have bound := src.limit
  have pos : p ≤ atEnd G p G.height := Nat.le_add_right _ _
  have room := src.space
  obtain ⟨args,base,step,count,kept⟩ := src.init
  obtain ⟨u,path,back⟩ := subtree args (by omega) (dvd_zero _) (by omega) (by omega)
  obtain ⟨v,k,endRun,hk,mem,atPos,atPc,pins⟩ := Build.finish back
  obtain ⟨n,go,le⟩ := path.2 v k endRun
  let w := execute tail v
  have same (r : Reg) (hr : 87 ≤ r.val) : v.reg r=(execute init s).reg r :=
    (pins _ hr).trans (path.1.pins _ (.inr (.inr (.inr hr))))
  have cursor := atPos.trans back.pos
  have out := atPc.trans back.out
  have dst : w.reg 58=word b (atEnd G p G.height+G.step) := by
    change Bin.eval .add (v.reg 50) (v.reg 88)=_
    rw [cursor,same _ (by decide),step,Parser.add]
  have root : w.reg 4=word b p := by
    change Bin.eval .sub (v.reg 50) (Bin.eval .mul (v.reg 89) (v.reg 88))=_
    rw [cursor,same 89 (by decide),same 88 (by decide),count,step,Trials.mul,atEnd,
      Parser.sub (by omega) (by unfold atEnd at *;omega),Nat.add_sub_cancel]
  have high (r : Reg) (hr : 87 ≤ r.val) : w.reg r=(execute init s).reg r := by
    refine Eq.trans ?_ (same _ hr)
    apply PivotCache.Move.Preserves.value (block_exec _ _)
    simp only [tail,block,PivotCache.Move.Preserves]
    repeat' first | constructor | rintro rfl;revert hr;decide
  have data : Values w [50,58] [atEnd G p G.height,atEnd G p G.height+G.step] :=
    ⟨cursor,dst,trivial⟩
  obtain ⟨written,fr,_,after⟩ := store_exec (unit:=47) (w:=51) data out rfl
    (by decide) (by decide) (by change _+2 < _;omega)
  rw [calls_length] at le
  have ledger := path.1.memory
  rw [calls_length] at ledger
  refine ⟨_,_,.seq (block_exec _ _) (.seq go (.seq (block_exec _ _) (block_exec _ _))),
    ?_,⟨(after _ (by decide)).trans ((high _ (by decide)).trans base),
      (after _ (by decide)).trans ((high _ (by decide)).trans count),
      (after _ (by decide)).trans root,?_,written,?_,?_⟩⟩
  · change 13+(n+(4+4)) ≤ _
    omega
  · exact image_low path.1.records (by rw [calls_length]) (by omega : pc+8*span G.height < 2^b)
      (fun z hz => (fr _ (.inl hz)).trans (congrFun mem _))
  · intro z hz
    exact (fr z (by change _ ∨ _+2 ≤ _;omega)).trans ((congrFun mem z).trans (ledger _ (by omega)))
  · intro r hr
    have ne : r≠51 := by rintro rfl;revert hr;decide
    exact (after _ ne).trans ((high _ (by omega)).trans (kept _ hr))

end WMI.Search.Build
