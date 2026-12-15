import WMI.SearchAtomStage

/-!
# Chronological row-ID production in the upper atomic cut

The packet producer writes row tag 20 and the permanent label.
The loader below dereferences the live inverse label array; the
optional second indirection converts that basis slot into a physical
step row. Every packet is read once. r223 addresses the resulting
array; r224 counts the rows. The command has no row oracle.
-/
namespace WMI.Search.QueryIDs
open WMI.RAM WMI.Search.Splice WMI.Search.Cross
variable {b p n a d u k : ℕ} {s t y : State b} {v : Node} {xs : List Packet} {x : Packet}
variable {rows : Node → ℕ} {permute : Bool}


def setup : List Op :=
 [.mov 11 34,.mov 12 24,.mov 13 223,.lit 14 1,.lit 15 20,.mov 224 28]

def fetch : List Op :=
 [.load 16 11,.alu .add 11 11 14,.load 17 11,.alu .add 11 11 14,
  .alu .eq 18 16 15,.alu .sub 12 12 14]

def emit (permute : Bool) : List Op :=
 [.alu .add 19 178 17,.load 19 19] ++
 (if permute then [.alu .add 19 35 19,.load 19 19] else []) ++
 [.store 13 19,.alu .add 13 13 14]

def tick (permute : Bool) := Cmd.seq (block fetch) (.branch 18 (block (emit permute)) .skip)
def loop (permute : Bool) := Cmd.loop 12 (tick permute)
def code (permute : Bool) := Cmd.seq (block setup) (loop permute)

def Slot (permute : Bool) (s : State b) (a u d : ℕ) (v : Node) (value : ℕ) :=
  a + Parser.label v < d ∧
    ∃ slot, s.mem (word b (a+Parser.label v))=word b slot ∧
      (if permute then u+slot < d ∧ s.mem (word b (u+slot))=word b value else slot=value)

theorem Slot.keep {d' : ℕ} (h : Slot permute s a u d v k)
    (fit : d < 2^b) (le : d ≤ d')
    (fr : ∀ z : Word b, z.val < d → t.mem z=s.mem z) :
    Slot permute t a u d' v k := by
  obtain ⟨low,i,read,hit⟩ := h
  refine ⟨by omega,i,?_,?_⟩
  · rwa [fr _ (by rw [word_exact (by omega)];omega)]
  split at hit
  · rename_i yes;obtain ⟨gap,eq⟩ := hit
    rw [ite_eq_left yes,fr _ (by rw [word_exact (by omega)];omega)]
    exact ⟨by omega,eq⟩
  · rename_i no
    rw [ite_eq_right no];exact hit

structure Ports (s : State b) (p n a u d : ℕ) : Prop where
  src : s.reg 11 = word b p
  count : s.reg 12 = word b n
  dest : s.reg 13 = word b d
  unit : s.reg 14 = word b 1
  code : s.reg 15 = word b 20
  inv : s.reg 178 = word b a
  index : s.reg 35 = word b u

structure Ready (permute : Bool) (s : State b) (p a u d : ℕ)
    (xs : List Packet) (rows : Node → ℕ) : Prop extends Ports s p xs.length a u d where
  tape : Lanes.Written s p (words request xs)
  width : 20 < 2^b
  data : ∀ v ∈ Mask.queries xs, Slot permute s a u d v (rows v)
  room : p+2*xs.length ≤ d
  fit : d+(Mask.queries xs).length < 2^b

theorem read (h : Ready permute s p a u d (x::xs) rows) :
    let t := execute fetch s
    Ports t (p+2) xs.length a u d ∧
      t.reg 17 = word b (request x).2 ∧
      t.reg 18 = word b (Trim.delta x) := by
  intro t
  have width := h.width
  have fit := h.fit
  have room := h.room
  rw [List.length_cons] at room
  refine ⟨⟨?_,?_,h.dest,h.unit,h.code,h.inv,h.index⟩,?_,?_⟩
  · change Bin.eval .add (Bin.eval .add (s.reg 11) (s.reg 14)) (s.reg 14) = _
    rw [h.src,h.unit,Parser.add,Parser.add]
  · change Bin.eval .sub (s.reg 12) (s.reg 14) = _
    rw [h.count,h.unit,List.length_cons,Parser.sub (by omega) (by omega),Nat.add_sub_cancel]
  · change s.mem (Bin.eval .add (s.reg 11) (s.reg 14)) = _
    rw [h.src,h.unit,Parser.add];exact h.tape.2.1
  · change Bin.eval .eq (s.mem (s.reg 11)) (s.reg 15) = _
    obtain ⟨le,_,_,_,row⟩ := Trim.decode x
    rw [h.src,h.code,h.tape.1,Bin.eval,word_exact (le.trans_lt width),word_exact width,row]

theorem Ports.write (h : Ports s p n a u d)
    (label : s.reg 17 = word b (Parser.label v)) (entry : Slot permute s a u d v k) :
    let t := execute (emit permute) s
    Ports t p n a u (d+1) ∧ t.mem=(s.write (word b d) (word b k)).mem := by
  intro t
  obtain ⟨_,slot,read,hit⟩ := entry
  cases permute
  · change slot=k at hit
    refine ⟨⟨h.src,h.count,?_,h.unit,h.code,h.inv,h.index⟩,?_⟩
    · change Bin.eval .add (s.reg 13) (s.reg 14) = _
      rw [h.dest,h.unit,Parser.add]
    · change (s.write (s.reg 13) (s.mem (Bin.eval .add (s.reg 178) (s.reg 17)))).mem = _
      rw [h.dest,h.inv,label,Parser.add,read,hit]
  · change u+slot < d ∧ s.mem (word b (u+slot))=word b k at hit
    refine ⟨⟨h.src,h.count,?_,h.unit,h.code,h.inv,h.index⟩,?_⟩
    · change Bin.eval .add (s.reg 13) (s.reg 14) = _
      rw [h.dest,h.unit,Parser.add]
    · change (s.write (s.reg 13) (s.mem (Bin.eval .add (s.reg 35)
        (s.mem (Bin.eval .add (s.reg 178) (s.reg 17)))))).mem = _
      rw [h.dest,h.inv,label,h.index,Parser.add,read,Parser.add,hit.2]


theorem Ready.tail (h : Ready permute s p a u d (x::xs) rows)
    (tgt : Ports t (p+2) xs.length a u (d+Trim.delta x))
    (fr : ∀ z : Word b, z.val < d → t.mem z = s.mem z) :
    Ready permute t (p+2) a u (d+Trim.delta x) xs rows := by
  have fit := h.fit
  have room := h.room
  rw [Trim.rows_cons] at fit
  rw [List.length_cons] at room
  refine ⟨tgt,write_frame (s:=s) h.tape.2.2 (by rw [words_length];omega)
    (fun z _ hi => fr z (by rw [words_length] at hi;omega)),h.width,?_,by omega,by omega⟩
  intro v hv
  refine Slot.keep (h.data v ?_) (by omega) (by omega) fr
  cases x <;> simp [Mask.queries,hv]

theorem ahead (h : Ready permute s p a u d (x::xs) rows) (skip : Trim.delta x=0) :
    ∃ t, Exec (tick permute) s 7 t ∧
      Ready permute t (p+2) a u d xs rows ∧ t.mem=s.mem := by
  obtain ⟨ports,_,flag⟩ := read h
  rw [skip] at flag
  refine ⟨_,.seq (block_exec _ _) (.no flag .skip),?_,rfl⟩
  have post := h.tail (t:=execute fetch s) (by rw [skip];exact ports) (fun _ _ => rfl)
  rw [skip] at post;exact post

theorem caller (h : Ready permute s p a u d (.row v::xs) rows) :
    ∃ t clocks, Exec (tick permute) s clocks t ∧ clocks ≤ 14 ∧
      Ready permute t (p+2) a u (d+1) xs rows ∧
      t.mem=(s.write (word b d) (word b (rows v))).mem := by
  obtain ⟨ports,label,flag⟩ := read h
  have fit := h.fit
  have addr := h.data v (List.mem_cons_self ..)
  have now := addr.keep (t:=execute fetch s) (by omega) le_rfl (fun _ _ => rfl)
  obtain ⟨next,eq⟩ := ports.write label now
  have nz : (execute fetch s).reg 18 ≠ word b 0 := by
    rw [flag]
    exact Emit.nz (by change 0 < 1;decide) (by change 1 < 2^b;have := h.width;omega)
  refine ⟨_,_,.seq (block_exec _ _) (.yes nz (block_exec _ _)),?_,h.tail next ?_,eq⟩
  · cases permute <;> decide
  · intro z hz
    rw [eq,State.write_ne]
    · rfl
    · intro e;rw [e,word_exact (by omega)] at hz;omega

theorem run_loop (h : Ready permute s p a u d xs rows) :
    let vs := Mask.queries xs
    ∃ t k, Exec (loop permute) s k t ∧ k ≤ 16*xs.length+1 ∧
      Lanes.Written t d (vs.map rows) ∧ Parser.Frame s t d vs.length := by
  induction xs generalizing s p d with
  | nil => exact ⟨s,_,.stop h.count,by simp,trivial,fun _ _ => rfl⟩
  | cons x xs ih =>
    have fit := h.fit
    have room := h.room
    rw [List.length_cons] at room
    have more : s.reg 12 ≠ word b 0 := by
      rw [h.count,List.length_cons];exact Emit.nz (by omega) (by omega)
    cases x with
    | frame e | seed e =>
      obtain ⟨t,go,post,mem⟩ := ahead h rfl
      obtain ⟨y,k,ex,cost,written,fr⟩ := ih post
      exact ⟨y,_,.more more go ex,by rw [List.length_cons];omega,
        written,fun z hz => (fr z hz).trans (congrFun mem _)⟩
    | row v =>
      obtain ⟨t,k,go,hk,post,mem⟩ := caller h
      obtain ⟨y,j,ex,cost,written,fr⟩ := ih post
      rw [Mask.queries,List.length_cons] at fit
      refine ⟨y,_,.more more go ex,by rw [List.length_cons];omega,⟨?_,written⟩,?_⟩
      · rw [fr _ (.inl (by rw [word_exact (by omega)];omega)),mem,State.write_eq]
      · intro z hz
        rw [Mask.queries,List.length_cons] at hz
        rw [fr _ (by omega),mem,State.write_ne]
        intro e;rw [e,word_exact (by omega)] at hz;omega


theorem preserve {j : Reg} (run : Exec (code permute) s k t)
    (safe : j.val < 11 ∨ (19 < j.val ∧ j ≠ 224)) : t.reg j = s.reg j := by
  have ne (i : Reg) (ok : 11 ≤ i.val ∧ i.val ≤ 19 ∨ i=224) : j ≠ i := by
    rintro rfl
    rcases ok with h|h
    · omega
    · subst j;revert safe;decide
  apply PivotCache.Move.Preserves.value run
  cases permute <;>
    simp only [code,setup,loop,tick,fetch,emit,ite_true,ite_false,Bool.false_eq_true,
      List.cons_append,List.nil_append,block,PivotCache.Move.Preserves]
  all_goals repeat' first | constructor | exact ne _ (by decide)

structure Args (permute : Bool) (s : State b) (p a u d : ℕ)
    (xs : List Packet) (rows : Node → ℕ) : Prop where
  raw : Atom.Prepared s p xs
  src : s.reg 34 = word b p
  inv : s.reg 178 = word b a
  index : s.reg 35 = word b u
  dest : s.reg 223 = word b d
  width : 20 < 2^b
  data : ∀ v ∈ Mask.queries xs, Slot permute s a u d v (rows v)
  room : p+2*xs.length ≤ d
  fit : d+(Mask.queries xs).length < 2^b

theorem exec (h : Args permute s p a u d xs rows) :
    let vs := Mask.queries xs
    ∃ t k, Exec (code permute) s k t ∧ k ≤ 16*xs.length+7 ∧
      Lanes.Written t d (vs.map rows) ∧ Parser.Frame s t d vs.length ∧
      (t.reg 224).val=vs.length ∧ t.reg 223=word b d := by
  let y := execute setup s
  have ready : Ready permute y p a u d xs rows := by
    refine ⟨⟨h.src,?_,h.dest,rfl,rfl,h.inv,h.index⟩,written_same (s:=s) rfl h.raw.1,
      h.width,fun v hv => (h.data v hv).keep (by have := h.fit;omega) le_rfl
        (fun _ _ => rfl),h.room,h.fit⟩
    change s.reg 24 = _
    rw [←h.raw.2.1,word_round]
  obtain ⟨t,k,go,le,tape,fr⟩ := run_loop ready
  have ex : Exec (code permute) s (6+k) t := .seq (block_exec _ _) go
  have n : t.reg 224=y.reg 224 := by
    apply PivotCache.Move.Preserves.value go
    cases permute <;> decide
  refine ⟨t,_,ex,by omega,tape,fun z hz => fr z hz,?_,(preserve ex (by decide)).trans h.dest⟩
  rw [n];exact h.raw.2.2

end WMI.Search.QueryIDs
