import WMI.GXDictMeaning
import WMI.PackedRows

/-! One linear native scan of the actual radix order. The first key is
represented by an explicit flag; all word values, including zero, are
legal dictionary entries. -/
namespace WMI.GX.Net.Physical.Book.Link.Build.Dedup
open WMI.RAM WMI.Packed.Walk
variable {b p d kbase C n seen : ℕ} {s t : State b}

def trim : Option ℕ → List ℕ → List ℕ
  | _,[] => []
  | x,y::ys => if x=some y then trim (some y) ys else y::trim (some y) ys

theorem trim_len (x : Option ℕ) (ys : List ℕ) : (trim x ys).length≤ys.length := by
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih =>
    have H := ih (some y)
    rw [trim]
    split <;> simp only [List.length_cons] <;> omega

theorem trim_mem (x : Option ℕ) (ys : List ℕ) (v : ℕ) :
    (v∈trim x ys ∨ x=some v) ↔ (v∈ys ∨ x=some v) := by
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [trim]
    split
    · rename_i h
      subst x
      rw [ih]
      simp [eq_comm,or_comm]
    · have X := ih (some y)
      simp only [List.mem_cons,Option.some.injEq] at X ⊢
      constructor <;> intro H
      · rcases H with (rfl|h)|h
        · exact .inl (.inl rfl)
        · exact .inl ((X.mp (.inl h)).elim (fun k => .inr k) (fun k => .inl k.symm))
        · exact .inr h
      · rcases H with (rfl|h)|h
        · exact .inl (.inl rfl)
        · rcases X.mpr (.inl h) with m|eq
          · exact .inl (.inr m)
          · exact .inl (.inl eq.symm)
        · exact .inr h

theorem trim_subset (x : Option ℕ) (ys : List ℕ) : trim x ys ⊆ ys := by
  induction ys generalizing x with
  | nil => exact List.Subset.refl _
  | cons y ys ih =>
    rw [trim];split
    · exact fun v h => List.mem_cons_of_mem _ (ih _ h)
    · intro v h
      exact (List.mem_cons.mp h).elim (fun e => List.mem_cons.mpr (.inl e))
        (fun m => List.mem_cons_of_mem _ (ih _ m))

theorem trim_strict (x : Option ℕ) (ys : List ℕ)
    (ordered : ys.Pairwise (·≤·)) (low : ∀ v, x=some v → ∀ y∈ys, v≤y) :
    (trim x ys).Pairwise (·<·) ∧ ∀ v, x=some v → ∀ y∈trim x ys, v<y := by
  induction ys generalizing x with
  | nil => simp [trim]
  | cons y ys ih =>
    obtain ⟨first,later⟩ := List.pairwise_cons.mp ordered
    obtain ⟨A,B⟩ := ih (some y) later (fun v h z hz => (Option.some.inj h) ▸ first _ hz)
    rw [trim]
    split
    · rename_i eq
      subst x
      exact ⟨A,B⟩
    · refine ⟨List.pairwise_cons.mpr ⟨B y rfl,A⟩,?_⟩
      intro v e z hz
      have neq : v≠y := by rintro rfl; contradiction
      have l : v≤y := low v e y (by simp)
      rcases List.mem_cons.mp hz with rfl|tail
      · exact lt_of_le_of_ne l neq
      · exact l.trans_lt (B y rfl _ tail)

def init : List Op := [.lit 34 1,.lit 35 0,.lit 36 0,.lit 37 0]
def peek : List Op := [.load 38 30,.alu .add 30 30 34,.alu .add 38 33 38,.load 38 38,
  .alu .eq 39 36 38,.alu .band 39 35 39]
def emit : List Op := [.store 31 38,.alu .add 31 31 34,.mov 36 38,.mov 35 34,
  .alu .add 37 37 34]
def done : Op := .alu .sub 32 32 34
def body := Cmd.seq (block peek) (.seq (.branch 39 .skip (block emit)) (.op done))
def command := Cmd.seq (block init) (.loop 32 body)

structure Args (s : State b) (p d kbase n : ℕ) : Prop where
  source : s.reg 30=word b p
  output : s.reg 31=word b d
  count : s.reg 32=word b n
  keys : s.reg 33=word b kbase

structure Progress (s : State b) (p d kbase n emitted : ℕ) (prev : Option ℕ) : Prop
    extends Args s p d kbase n where
  one : s.reg 34=word b 1
  known : s.reg 35=word b (if prev.isSome then 1 else 0)
  previous : s.reg 36=word b (prev.getD 0)
  written : s.reg 37=word b emitted
  previousFit : prev.getD 0<2^b

def Input (s : State b) (p kbase C : ℕ) : List (ℕ×ℕ) → Prop
  | [] => True
  | x::xs => x.1<C ∧ x.2<2^b ∧ s.mem (word b p)=word b x.1 ∧
      s.mem (word b (kbase+x.1))=word b x.2 ∧ Input s (p+1) kbase C xs

theorem Input.keep {xs : List (ℕ×ℕ)} (I : Input s p kbase C xs)
    (lo : p+xs.length≤d) (hi : kbase+C≤d) (fit : d<2^b)
    (F : ∀ z : Word b,z.val<d → t.mem z=s.mem z) :
    Input t p kbase C xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨I.1,I.2.1,?_,?_,ih I.2.2.2.2 (by simp at lo;omega)⟩
    · exact (F _ (by rw [word_exact (by simp at lo;omega)];simp at lo;omega)).trans I.2.2.1
    · have H := I.1
      exact (F _ (by rw [word_exact (by omega)];omega)).trans I.2.2.2.1


set_option linter.unusedSimpArgs false in
theorem peek_exec {prev : Option ℕ} {xs : List (ℕ×ℕ)} {x : ℕ×ℕ}
    (H : Progress s p d kbase (xs.length+1) seen prev)
    (I : Input s p kbase C (x::xs)) (width : 1<b) :
    let u := execute peek s
    Args u (p+1) d kbase (xs.length+1) ∧
      u.reg 34=word b 1 ∧ u.reg 35=s.reg 35 ∧ u.reg 36=s.reg 36 ∧ u.reg 37=word b seen ∧
      u.reg 38=word b x.2 ∧ u.reg 39=word b (if prev=some x.2 then 1 else 0) ∧ u.mem=s.mem := by
  intro u
  have op := H.toArgs
  have X : (execute peek s).reg 38=word b x.2 := by
    simp [peek,Op.exec,op.source,op.keys,H.one,I.2.2.1,I.2.2.2.1,wAdd]
  have rule : (execute peek s).reg 39 =
      Bin.eval .band (s.reg 35) (Bin.eval .eq (s.reg 36) (word b x.2)) := by
    simp [peek,Op.exec,op.source,op.keys,H.one,I.2.2.1,I.2.2.2.1,wAdd]
  have P : (1:ℕ)<2^b := width.trans Nat.lt_two_pow_self
  have eq : u.reg 39=word b (if prev=some x.2 then 1 else 0) := by
    change (execute peek s).reg 39=_
    rw [rule,H.known,H.previous]
    cases prev with
    | none => simp [Bin.eval]
    | some z =>
      have hz : z<2^b := H.previousFit
      simp only [Option.isSome_some,ite_true,Option.getD_some,Option.some.injEq]
      by_cases E : z=x.2 <;> simp [Bin.eval,Nat.mod_eq_of_lt P,Nat.mod_eq_of_lt hz,Nat.mod_eq_of_lt I.2.1,E]
  refine ⟨⟨?_,op.output,op.count,op.keys⟩,H.one,rfl,rfl,H.written,X,eq,rfl⟩
  simp [u,peek,Op.exec,op.source,H.one,wAdd]

theorem step_exec {prev : Option ℕ} {xs : List (ℕ×ℕ)} {x : ℕ×ℕ}
    (H : Progress s p d kbase (xs.length+1) seen prev)
    (I : Input s p kbase C (x::xs)) (width : 1<b)
    (fit : xs.length+1<2^b) (room : d+(xs.length+1)<2^b) :
    let add := if prev=some x.2 then 0 else 1
    ∃ u fuel, Exec body s fuel u ∧ fuel≤13 ∧
      Progress u (p+1) (d+add) kbase xs.length (seen+add) (some x.2) ∧
      (add=1 → u.mem (word b d)=word b x.2) ∧ Frame s u d add := by
  intro add
  let t := execute peek s
  obtain ⟨P,one,known,prevW,em,key,branch,mem⟩ := peek_exec H I width
  have rd (z : State b) (zh : z.reg 32=word b (xs.length+1)) (z1 : z.reg 34=word b 1) :
      (done.exec z).reg 32=word b xs.length := by
    change Bin.eval .sub (z.reg 32) (z.reg 34)=_
    rw [zh,z1,wSub fit (by omega)]
    rfl
  by_cases same : prev=some x.2
  · have yes : t.reg 39≠word b 0 := by
      rw [branch,ite_eq_left same]
      exact wNonzero (width.trans Nat.lt_two_pow_self) (by decide)
    let u := done.exec t
    have read : u.reg 32=word b xs.length := rd t P.count one
    have pp := H.previous
    have ff := H.known
    rw [same] at pp ff
    simp only [Option.getD_some,Option.isSome_some,ite_true] at pp ff
    have D : add=0 := ite_eq_left same
    rw [D,Nat.add_zero,Nat.add_zero]
    refine ⟨u,9,.seq (block_exec _ _) (.seq (.yes yes .skip) .op),by decide,
      ⟨⟨P.source,P.output,read,P.keys⟩,one,known.trans ff,prevW.trans pp,em,I.2.1⟩,?_,?_⟩
    · omega
    · intro z _;exact congrFun mem z
  · let v := execute emit t
    let u := done.exec v
    have no : t.reg 39=word b 0 := by rw [branch,ite_eq_right same]
    have putMem : v.mem=(s.write (word b d) (word b x.2)).mem := by
      change (t.write (t.reg 31) (t.reg 38)).mem=_
      rw [P.output,key]
      rfl
    have D : add=1 := ite_eq_right same
    rw [D]
    have out : v.reg 31=word b (d+1) := by
      change Bin.eval .add (t.reg 31) (t.reg 34)=_
      rw [P.output,one,wAdd]
    have cnt : v.reg 37=word b (seen+1) := by
      change Bin.eval .add (t.reg 37) (t.reg 34)=_
      rw [em,one,wAdd]
    refine ⟨u,13,.seq (block_exec _ _) (.seq (.no no (block_exec _ _)) .op),by decide,
      ⟨⟨P.source,out,rd v P.count one,P.keys⟩,one,one,key,cnt,I.2.1⟩,?_,?_⟩
    · intro _;change v.mem (word b d)=_;rw [putMem,State.write_eq]
    · intro z F
      change v.mem z=_
      rw [putMem,State.write_ne]
      intro eq;rw [eq,word_exact (by omega)] at F;omega


theorem frame_join {u : State b} {a z : ℕ}
    (L : Frame s t d a) (R : Frame t u (d+a) z) : Frame s u d (a+z) := by
  intro addr h
  exact (R addr (by omega)).trans (L addr (by omega))

theorem loop_exec {xs : List (ℕ×ℕ)} {prev : Option ℕ}
    (H : Progress s p d kbase xs.length seen prev) (I : Input s p kbase C xs)
    (src : p+xs.length≤d) (keys : kbase+C≤d)
    (width : 1<b) (room : d+xs.length<2^b) (count : xs.length<2^b) :
    let ys := trim prev (xs.map Prod.snd)
    ∃ t fuel, Exec (.loop 32 body) s fuel t ∧ fuel≤15*xs.length+1 ∧
      t.reg 37=word b (seen+ys.length) ∧ Words t d ys ∧ Frame s t d ys.length := by
  induction xs generalizing p d s prev seen with
  | nil => exact ⟨s,1,.stop H.count,by decide,H.written,Words.nil _ _,fun _ _ => rfl⟩
  | cons x xs ih =>
    have full : (x::xs).length=xs.length+1 := List.length_cons
    have go : s.reg 32≠word b 0 := by
      rw [H.count]
      exact wNonzero count (by simp)
    obtain ⟨u,j,run,jp,Y,cell,frame⟩ := step_exec H I width (by simpa using count) (by simpa using room)
    let add := if prev=some x.2 then 0 else 1
    have low : (p+1)+xs.length≤d+add := by omega
    have up : d+add+xs.length<2^b := by dsimp [add];split <;> omega
    have rest := I.2.2.2.2.keep (d:=d) (by omega) keys (by omega) (fun z hz => frame z (.inl hz))
    obtain ⟨t,k,tail,kt,ct,words,fr⟩ := ih Y rest low (by omega) up (by omega)
    have E := Exec.more go run tail
    have clock : 1+j+1+k≤15*(x::xs).length+1 := by simp [full];omega
    by_cases same : prev=some x.2
    · have zero : add=0 := ite_eq_left same
      change (if prev=some x.2 then 0 else 1)=0 at zero
      simp only [List.map_cons,trim,ite_eq_left same]
      rw [zero,Nat.add_zero] at fr
      rw [zero,Nat.add_zero] at words ct
      exact ⟨_,_,E,clock,ct,words,fun z hz => (fr _ hz).trans (frame _ (by rw [zero,Nat.add_zero];omega))⟩
    · have one : (if prev=some x.2 then 0 else 1)=1 := ite_eq_right same
      simp only [List.map_cons,trim,ite_eq_right same,List.length_cons]
      rw [one] at words fr ct frame
      have hd : (word b d).val=d := word_exact (by omega)
      have head := (fr _ (.inl (by rw [hd];omega))).trans (cell one)
      have outCount : seen+1+(trim (some x.2) (xs.map Prod.snd)).length =
          seen+((trim (some x.2) (xs.map Prod.snd)).length+1) := by omega
      rw [outCount] at ct
      refine ⟨_,_,E,clock,ct,Words.cons I.2.1 head words,?_⟩
      rw [Nat.add_comm _ 1]
      exact frame_join frame fr

theorem execute_dedup {xs : List (ℕ×ℕ)}
    (H : Args s p d kbase xs.length) (I : Input s p kbase C xs)
    (src : p+xs.length≤d) (keys : kbase+C≤d)
    (width : 1<b) (room : d+xs.length<2^b) (count : xs.length<2^b) :
    let ys := trim none (xs.map Prod.snd)
    ∃ t fuel, Exec command s fuel t ∧ fuel≤15*xs.length+5 ∧
      t.reg 37=word b ys.length ∧ Words t d ys ∧ Frame s t d ys.length := by
  intro ys
  let u := execute init s
  have A : Progress u p d kbase xs.length 0 none :=
    ⟨⟨H.source,H.output,H.count,H.keys⟩,rfl,rfl,rfl,rfl,Nat.two_pow_pos _⟩
  have I' : Input u p kbase C xs := by
    apply I.keep src keys (by omega)
    intro z _
    rfl
  obtain ⟨t,k,run,cost,length,out,frame⟩ := loop_exec A I' src keys width room count
  exact ⟨_,_,.seq (block_exec _ _) run,by change 4+k≤_;omega,by simpa [ys] using length,out,frame⟩

theorem exact_of_list {xs : List (ℕ×ℕ)} {z : Fin r → ℤ}
    (sorted : (xs.map Prod.snd).Pairwise (·≤·))
    (keys : (xs.map Prod.snd).toFinset=(Lane.table (Lane.radix r) z).image (bias b r)) :
    Exact b z (trim none (xs.map Prod.snd)) := by
  refine ⟨(trim_strict _ _ sorted (by simp)).1,?_⟩
  rw [←keys]
  ext x
  have H := trim_mem none (xs.map Prod.snd) x
  simpa using H


theorem preserves {fuel : ℕ} (E : Exec command s fuel t) (i : Reg)
    (unclobbered : i.val < 30 ∨ 39 < i.val) : t.reg i=s.reg i := by
  apply WMI.Packed.Rows.saved E
  have ne (j : Reg) (lower : 30≤j.val) (upper : j.val≤39) : i≠j := by rintro rfl;omega
  simp [command,body,init,peek,emit,done,block,WMI.Packed.Rows.saves,WMI.Packed.Rows.silent,
    ne 30 (by decide) (by decide),
    ne 31 (by decide) (by decide),
    ne 32 (by decide) (by decide),
    ne 34 (by decide) (by decide),
    ne 35 (by decide) (by decide),
    ne 36 (by decide) (by decide),
    ne 37 (by decide) (by decide),
    ne 38 (by decide) (by decide),
    ne 39 (by decide) (by decide)]

end WMI.GX.Net.Physical.Book.Link.Build.Dedup
