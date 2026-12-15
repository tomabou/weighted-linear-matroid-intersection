import WMI.SearchDualShape
import WMI.SearchQueryIDs

/-! # Side-filtered request IDs from a single immutable chronology -/
namespace WMI.Search.Dual.IDs
open WMI.RAM WMI.Search.Splice WMI.Search.Cross WMI.Search.QueryIDs
variable {b p n a d u k : ℕ} {s t y : State b} {v : Node} {xs : List Packet} {x : Packet}
variable {rows : Node → ℕ} {permute i : Bool}

def inv (i : Bool) : Reg := if i then 179 else 178

def setup : List Op :=
 [.mov 11 34,.mov 12 24,.mov 13 223,.lit 14 1,.lit 15 20]

def probe (i : Bool) : List Op :=
 [.load 18 11,.lit 19 (7+i.toNat),.alu .eq 18 18 19]

def emit (i permute : Bool) : List Op :=
 [.alu .add 19 (inv i) 17,.load 19 19] ++
 (if permute then [.alu .add 19 35 19,.load 19 19] else []) ++
 [.store 13 19,.alu .add 13 13 14]

def tick (i permute : Bool) := Cmd.seq (block fetch) (.branch 18
  (.seq (block (probe i)) (.branch 18 (block (emit i permute)) .skip)) .skip)
def loop (i permute : Bool) := Cmd.loop 12 (tick i permute)
def code (i permute : Bool) := Cmd.seq (block setup) (.seq (loop i permute)
  (.op (.alu .sub 224 13 223)))

structure Ports (i : Bool) (s : State b) (p n a u d : ℕ) : Prop where
  src : s.reg 11 = word b p
  count : s.reg 12 = word b n
  dest : s.reg 13 = word b d
  unit : s.reg 14 = word b 1
  code : s.reg 15 = word b 20
  table : s.reg (inv i) = word b a
  index : s.reg 35 = word b u

structure Ready (i permute : Bool) (s : State b) (p a u d : ℕ)
    (xs : List Packet) (rows : Node → ℕ) : Prop extends Ports i s p xs.length a u d where
  paired : Paired xs
  tape : Lanes.Written s p (words request xs)
  width : 20 < 2^b
  data : ∀ v ∈ inputs i xs, Slot permute s a u d v (rows v)
  room : p+2*xs.length ≤ d
  fit : d+(inputs i xs).length < 2^b

theorem read (h : Ready i permute s p a u d (x::xs) rows) :
    let t := execute fetch s
    Ports i t (p+2) xs.length a u d ∧
      t.reg 17 = word b (request x).2 ∧
      t.reg 18 = word b (Trim.delta x) := by
  intro t
  have width := h.width
  have fit := h.fit
  have room := h.room
  rw [List.length_cons] at room
  refine ⟨⟨?_,?_,h.dest,h.unit,h.code,(by cases i <;> exact h.table),h.index⟩,?_,?_⟩
  · change Bin.eval .add (Bin.eval .add (s.reg 11) (s.reg 14)) (s.reg 14) = _
    rw [h.src,h.unit,Parser.add,Parser.add]
  · change Bin.eval .sub (s.reg 12) (s.reg 14) = _
    rw [h.count,h.unit,List.length_cons,Parser.sub (by omega) (by omega),Nat.add_sub_cancel]
  · change s.mem (Bin.eval .add (s.reg 11) (s.reg 14)) = _
    rw [h.src,h.unit,Parser.add];exact h.tape.2.1
  · change Bin.eval .eq (s.mem (s.reg 11)) (s.reg 15) = _
    obtain ⟨le,_,_,_,row⟩ := Trim.decode x
    rw [h.src,h.code,h.tape.1,Bin.eval,word_exact (le.trans_lt width),word_exact width,row]

theorem Ports.write (h : Ports i s p n a u d)
    (label : s.reg 17 = word b (Parser.label v)) (entry : Slot permute s a u d v k) :
    let t := execute (emit i permute) s
    Ports i t p n a u (d+1) ∧ t.mem=(s.write (word b d) (word b k)).mem := by
  intro t
  obtain ⟨_,slot,read,hit⟩ := entry
  cases permute
  · change slot=k at hit
    refine ⟨⟨h.src,h.count,?_,h.unit,h.code,(by cases i <;> exact h.table),h.index⟩,?_⟩
    · change Bin.eval .add (s.reg 13) (s.reg 14) = _
      rw [h.dest,h.unit,Parser.add]
    · change (s.write (s.reg 13) (s.mem (Bin.eval .add (s.reg (inv i)) (s.reg 17)))).mem = _
      rw [h.dest,h.table,label,Parser.add,read,hit]
  · change u+slot < d ∧ s.mem (word b (u+slot))=word b k at hit
    refine ⟨⟨h.src,h.count,?_,h.unit,h.code,(by cases i <;> exact h.table),h.index⟩,?_⟩
    · change Bin.eval .add (s.reg 13) (s.reg 14) = _
      rw [h.dest,h.unit,Parser.add]
    · change (s.write (s.reg 13) (s.mem (Bin.eval .add (s.reg 35)
        (s.mem (Bin.eval .add (s.reg (inv i)) (s.reg 17)))))).mem = _
      rw [h.dest,h.table,label,h.index,Parser.add,read,Parser.add,hit.2]



theorem Ready.tail (h : Ready i permute s p a u d (x::xs) rows) {q : ℕ}
    (len : (inputs i (x::xs)).length = q+(inputs i xs).length)
    (tgt : Ports i t (p+2) xs.length a u (d+q))
    (fr : ∀ z : Word b, z.val < d → t.mem z = s.mem z) :
    Ready i permute t (p+2) a u (d+q) xs rows := by
  have fit := h.fit
  have room := h.room
  rw [len] at fit
  rw [List.length_cons] at room
  refine ⟨tgt,h.paired.2,write_frame (s:=s) h.tape.2.2 (by rw [words_length];omega)
    (fun z _ hi => fr z (by rw [words_length] at hi;omega)),h.width,?_,by omega,by omega⟩
  intro v hv
  refine Slot.keep (h.data v ?_) (by omega) (by omega) fr
  obtain ⟨haveV,eq⟩ := List.mem_filter.mp hv
  apply List.mem_filter.mpr
  exact ⟨by cases x <;> simp [Mask.queries,haveV],eq⟩

theorem ahead (h : Ready i permute s p a u d (x::xs) rows) (skip : Trim.delta x=0)
    (same : inputs i (x::xs)=inputs i xs) :
    ∃ t, Exec (tick i permute) s 7 t ∧
      Ready i permute t (p+2) a u d xs rows ∧ t.mem=s.mem := by
  obtain ⟨ports,_,flag⟩ := read h
  rw [skip] at flag
  exact ⟨_,.seq (block_exec _ _) (.no flag .skip),
    h.tail (q:=0) (by rw [same,Nat.zero_add]) ports (fun _ _ => rfl),rfl⟩

theorem inspect (h : Ready i permute s p a u d (.row v::xs) rows) :
    let t := execute (probe i) (execute fetch s)
    Ports i t (p+2) xs.length a u d ∧
    t.reg 17=word b (Parser.label v) ∧
    (execute fetch s).reg 18 ≠ word b 0 ∧
    t.reg 18=word b (if side v=i then 1 else 0) := by
  obtain ⟨ports,label,flag⟩ := read h
  have width := h.width
  refine ⟨⟨ports.src,ports.count,ports.dest,ports.unit,ports.code,
    by cases i <;> exact ports.table,ports.index⟩,label,?_,?_⟩
  · rw [flag]
    exact Emit.nz (by change 0 < 1;decide) (by change 1 < 2^b;omega)
  · have pair := h.paired.1
    cases v with
    | target => contradiction
    | source j g =>
      obtain ⟨zs,rfl⟩ := pair
      change Bin.eval .eq (s.mem ((execute fetch s).reg 11)) (word b (7+i.toNat)) = _
      rw [ports.src,h.tape.2.2.1]
      change Bin.eval .eq (word b (7+j.toNat)) (word b (7+i.toNat)) = _
      rw [Bin.eval,word_exact (by cases j <;> simp <;> omega),
        word_exact (by cases i <;> simp <;> omega)]
      cases i <;> cases j <;> rfl

theorem rejected (h : Ready i permute s p a u d (.row v::xs) rows)
    (opp : side v ≠ i) :
    ∃ t, Exec (tick i permute) s 12 t ∧ Ready i permute t (p+2) a u d xs rows ∧ t.mem=s.mem := by
  obtain ⟨ports,_,nz,skip⟩ := inspect h
  rw [ite_eq_right opp] at skip
  exact ⟨_,.seq (block_exec _ _) (.yes nz (.seq (block_exec _ _) (.no skip .skip))),
    h.tail (q:=0) (by simp [inputs,Mask.queries,opp]) ports (fun _ _ => rfl),rfl⟩

theorem caller (h : Ready i permute s p a u d (.row v::xs) rows)
    (hit : side v = i) :
    ∃ t clocks, Exec (tick i permute) s clocks t ∧ clocks ≤ 19 ∧
      Ready i permute t (p+2) a u (d+1) xs rows ∧
      t.mem=(s.write (word b d) (word b (rows v))).mem := by
  obtain ⟨ports,label,nz,flag⟩ := inspect h
  have fit := h.fit
  have eqn : inputs i (.row v::xs)=v::inputs i xs := by simp [inputs,Mask.queries,hit]
  have addr := h.data v (by rw [eqn];exact List.mem_cons_self ..)
  have now := addr.keep (t:=execute (probe i) (execute fetch s)) (by omega) le_rfl (fun _ _ => rfl)
  obtain ⟨next,eq⟩ := ports.write label now
  rw [ite_eq_left hit] at flag
  have more : (execute (probe i) (execute fetch s)).reg 18 ≠ word b 0 := by
    rw [flag]; exact Emit.nz (by decide) (by have := h.width;omega)
  refine ⟨_,_,.seq (block_exec _ _) (.yes nz (.seq (block_exec _ _) (.yes more (block_exec _ _)))),
    ?_,h.tail (by rw [eqn,List.length_cons];omega) next ?_,eq⟩
  · cases permute <;> cases i <;> decide
  · intro z hz
    rw [eq,State.write_ne]
    · rfl
    · intro e;rw [e,word_exact (by omega)] at hz;omega


theorem run_loop (h : Ready i permute s p a u d xs rows) :
    let vs := inputs i xs
    ∃ t k, Exec (loop i permute) s k t ∧ k ≤ 21*xs.length+1 ∧
      Lanes.Written t d (vs.map rows) ∧ Parser.Frame s t d vs.length ∧
      t.reg 13=word b (d+vs.length) := by
  induction xs generalizing s p d with
  | nil => exact ⟨s,_,.stop h.count,by simp,trivial,fun _ _ => rfl,h.dest⟩
  | cons x xs ih =>
    have fit := h.fit
    have room := h.room
    rw [List.length_cons] at room
    have more : s.reg 12 ≠ word b 0 := by
      rw [h.count,List.length_cons];exact Emit.nz (by omega) (by omega)
    cases x with
    | frame e | seed e =>
      obtain ⟨t,go,post,mem⟩ := ahead h rfl rfl
      obtain ⟨y,k,ex,cost,written,fr,ptr⟩ := ih post
      exact ⟨y,_,.more more go ex,by rw [List.length_cons];omega,
        written,fun z hz => (fr z hz).trans (congrFun mem _),ptr⟩
    | row v =>
      by_cases hit : side v=i
      · have eq : inputs i (.row v::xs)=v::inputs i xs := by simp [inputs,Mask.queries,hit]
        obtain ⟨t,k,go,hk,post,mem⟩ := caller h hit
        obtain ⟨y,j,ex,cost,written,fr,ptr⟩ := ih post
        rw [eq,List.length_cons] at fit
        rw [eq,List.length_cons]
        refine ⟨y,_,.more more go ex,by omega,⟨?_,written⟩,?_,?_⟩
        · rw [fr _ (.inl (by rw [word_exact (by omega)];omega)),mem,State.write_eq]
        · intro z hz
          rw [List.length_cons] at hz
          rw [fr _ (by omega),mem,State.write_ne]
          intro e;rw [e,word_exact (by omega)] at hz;omega
        · rw [ptr,List.length_cons,show d+1+(inputs i xs).length=d+((inputs i xs).length+1) by omega]
      · obtain ⟨t,go,post,mem⟩ := rejected h hit
        obtain ⟨y,k,ex,cost,written,fr,ptr⟩ := ih post
        rw [show inputs i (.row v::xs)=inputs i xs by simp [inputs,Mask.queries,hit]]
        exact ⟨y,_,.more more go ex,by rw [List.length_cons];omega,
          written,fun z hz => (fr z hz).trans (congrFun mem _),ptr⟩

theorem preserve {j : Reg} (run : Exec (code i permute) s k t)
    (safe : j.val < 11 ∨ (19 < j.val ∧ j ≠ 224)) : t.reg j = s.reg j := by
  have ne (r : Reg) (ok : 11 ≤ r.val ∧ r.val ≤ 19 ∨ r=224) : j ≠ r := by
    rintro rfl
    rcases ok with h|h
    · omega
    · subst j;revert safe;decide
  apply PivotCache.Move.Preserves.value run
  cases permute <;>
    simp only [code,setup,loop,tick,fetch,probe,emit,ite_true,ite_false,Bool.false_eq_true,
      List.cons_append,List.nil_append,block,PivotCache.Move.Preserves]
  all_goals repeat' first | constructor | exact ne _ (by decide)

structure Args (i permute : Bool) (s : State b) (p a u d : ℕ)
    (xs : List Packet) (rows : Node → ℕ) : Prop where
  raw : Atom.Prepared s p xs
  paired : Paired xs
  src : s.reg 34 = word b p
  table : s.reg (inv i) = word b a
  index : s.reg 35 = word b u
  dest : s.reg 223 = word b d
  width : 20 < 2^b
  data : ∀ v ∈ inputs i xs, Slot permute s a u d v (rows v)
  room : p+2*xs.length ≤ d
  fit : d+(inputs i xs).length < 2^b

theorem exec (h : Args i permute s p a u d xs rows) :
    let vs := inputs i xs
    ∃ t k, Exec (code i permute) s k t ∧ k ≤ 21*xs.length+7 ∧
      Lanes.Written t d (vs.map rows) ∧ Parser.Frame s t d vs.length ∧
      (t.reg 224).val=vs.length ∧ t.reg 223=word b d := by
  let y := execute setup s
  have ready : Ready i permute y p a u d xs rows := by
    refine ⟨⟨h.src,?_,h.dest,rfl,rfl,by cases i <;> exact h.table,h.index⟩,
      h.paired,written_same (s:=s) rfl h.raw.1,
      h.width,fun v hv => (h.data v hv).keep (by have := h.fit;omega) le_rfl
        (fun _ _ => rfl),h.room,h.fit⟩
    change s.reg 24 = _
    rw [←h.raw.2.1,word_round]
  obtain ⟨t,k,go,le,tape,fr,ptr⟩ := run_loop ready
  have n : t.reg 223=y.reg 223 := by
    apply PivotCache.Move.Preserves.value go
    cases i <;> cases permute <;> decide
  have base := n.trans h.dest
  have fit := h.fit
  refine ⟨_,_,.seq (block_exec _ _) (.seq go .op),?_,
    written_same (s:=t) rfl tape,fun z hz => fr z hz,?_,base⟩
  · change 5+(k+1) ≤ _;omega
  · change (Bin.eval .sub (t.reg 13) (t.reg 223)).val=_
    rw [ptr,base,Parser.sub (by omega) fit,Nat.add_sub_cancel_left,word_exact (by omega)]

end WMI.Search.Dual.IDs
