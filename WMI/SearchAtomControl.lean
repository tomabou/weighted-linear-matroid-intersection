import WMI.SearchAtomGuard

/-! # Dispatch on local structure, with the caller tag and label read from memory -/
namespace WMI.Search.Atom
open WMI.RAM WMI.Search.Cross WMI.Search.Splice

variable {b z n a p r d c g : ℕ} {s t y : State b} {m : Seen} {xs ys : List Packet}

variable {J : Job} {v : Node} {rows : Bool} {desc : Node → Mode} {ts : List Token}


def compare (j : ℕ) : List Op := [.lit 10 j,.alu .eq 10 9 10]

def dispatch (rows : Bool) : ℕ → Cmd
 | 0 => .skip
 | j+1 => .seq (block (compare j)) (.branch 10 (compileTree
      (template rows 0 (mode j))) (dispatch rows j))

def select : List Op :=
  [.lit 9 32,.alu .mul 9 9 7,.alu .add 9 4 9,.alu .add 9 9 8,.load 9 9]

def read : List Op :=
  [.load 8 0,.alu .add 0 0 6,.load 7 0,.alu .add 0 0 6,.alu .sub 1 1 6,
   .lit 10 12,.alu .lt 10 8 10]

def split (rows : Bool) :=
  Cmd.branch 10 (block emit) (.seq (block select) (dispatch rows 12))

def body (rows : Bool) := Cmd.seq (block read) (split rows)

def loop (rows : Bool) := Cmd.loop 1 (body rows)

def code (rows : Bool) := Cmd.seq (block [.lit 3 0,.lit 6 1]) (loop rows)

theorem dispatch_exec {mode' : Mode}
    (h : Live J s p r d c g m) (sm : g < J.n)
    (sel : s.reg 9 = word b mode'.number) (j : ℕ) (lo : mode'.number < j) (hi : j ≤ 12)
    (fit : d + 2*(scan (template rows g mode') m).1.length < 2^b) :
    let z := scan (template rows g mode') m
    ∃ t k, Exec (dispatch rows j) s k t ∧ k ≤ 4*j+46 ∧ Out J s t d z.1 ∧
      Live J t p r (d+2*z.1.length) (c+z.1.length) g z.2 := by
  induction j generalizing s with
  | zero => omega
  | succ j ih =>
    let u := execute (compare j) s
    have now : Live J u p r d c g m :=
      ⟨⟨⟨h.read,h.left,h.dest,h.count,h.base,h.marks,h.one⟩,
        h.data,h.widthOK,h.gap,h.fit⟩,h.key⟩
    have width := h.widthOK
    have flag : u.reg 10 = word b (if mode'.number = j then 1 else 0) := by
      change Bin.eval .eq (s.reg 9) (word b j) = _
      rw [sel,Bin.eval,word_exact (by omega),word_exact (by omega)]
    rw [dispatch]
    by_cases he : mode'.number = j
    · obtain ⟨local',_,enough⟩ := template_ok rows g mode'
      obtain ⟨t,k,ex,cost,out,post⟩ := compile_tree (template rows g mode') now sm local' fit
      rw [independence,←mode'.of_number,he] at ex
      rw [ite_eq_left he] at flag
      refine ⟨t,_,.seq (block_exec _ _)
        (.yes (by rw [flag];exact Emit.nz (by decide) (by omega)) ex),?_,
        out.before (fun _ _ => rfl),post⟩
      change 2 + (1+k+1) ≤ _
      omega
    · obtain ⟨t,k,ex,cost,out,post⟩ := ih now sel (by omega) (by omega)
      rw [ite_eq_right he] at flag
      refine ⟨t,_,.seq (block_exec _ _) (.no flag ex),?_,out.before (fun _ _ => rfl),post⟩
      change 2+(1+k) ≤ _
      omega

def At (J : Job) (s : State b) (desc : Node → Mode) (x : Token) (v : Node) :=
  Parser.label v < J.n ∧
  s.mem (word b (J.a+32*Parser.label v+(tag x).1)) = word b (desc v).number

def Entry (J : Job) (s : State b) (desc : Node → Mode) : Token → Prop
 | .keep _ => True
 | .plain v => At J s desc (.plain v) v
 | .cross v => At J s desc (.cross v) v

variable {x : Token}

theorem Entry.frame (h : Entry J s desc x)
    (size : J.a+32*J.n ≤ J.z)
    (fit : J.z < 2^b)
    (unchanged : ∀ q : Word b, q.val < J.z → t.mem q=s.mem q) :
    Entry J t desc x := by
  cases x with
  | keep => trivial
  | plain v | cross v =>
    obtain ⟨small,read⟩ := h
    have := knd_small v
    refine ⟨small,?_⟩
    rw [unchanged _ (by simp only [tag];rw [word_exact (by omega)];omega)]
    exact read

def Progress (J : Job) (s : State b) (p r d c : ℕ) (m : Seen) (x : Token)
    (rows : Bool) (desc : Node → Mode) :=
  let z := scan (term rows desc x) m
  ∃ t k, Exec (split rows) s k t ∧ k ≤ 100 ∧ Out J s t d z.1 ∧
      Ready J t p r (d+2*z.1.length) (c+z.1.length) z.2

theorem choose (h : Live J s p r d c (Parser.label v) m)
    (hdr : s.reg 8 = word b (tag x).1)
    (isNode : s.reg 10 = word b 0)
    (entry : At J s desc x v)
    (spec : term rows desc x = template rows (Parser.label v) (desc v))
    (fit : d + 2*(scan (term rows desc x) m).1.length < 2^b) :
    Progress J s p r d c m x rows desc := by
  unfold Progress
  rw [spec] at fit ⊢
  let u := execute select s
  have now : Live J u p r d c (Parser.label v) m :=
    ⟨⟨⟨h.read,h.left,h.dest,h.count,h.base,h.marks,h.one⟩,
      h.data,h.widthOK,h.gap,h.fit⟩,h.key⟩
  have sel : u.reg 9 = word b (desc v).number := by
    change s.mem (Bin.eval .add (Bin.eval .add (s.reg 4) (Bin.eval .mul
        (word b 32) (s.reg 7))) (s.reg 8)) = _
    rw [hdr,h.base,h.key,mul,Parser.add,Parser.add]
    exact entry.2
  obtain ⟨t,k,ex,cost,out,post⟩ := dispatch_exec now entry.1 sel 12
    (desc v).number_lt le_rfl fit
  refine ⟨t,_,.no isNode (.seq (block_exec _ _) ex),?_,
    out.before (fun _ _ => rfl),post.toReady⟩
  change 1+(5+k) ≤ _
  omega

theorem step (h : Live J s p r d c (tag x).2 m)
    (hdr : s.reg 8 = word b (tag x).1)
    (flag : s.reg 10 = Bin.eval .lt (s.reg 8) (word b 12))
    (entry : Entry J s desc x)
    (fit : d + 2*(scan (term rows desc x) m).1.length < 2^b) :
    Progress J s p r d c m x rows desc := by
  have width := h.widthOK
  have cap : (tag x).1 < 2^b := by
    cases x with
    | keep e => exact (Parser.kind_le e).trans_lt (by omega)
    | plain v | cross v =>
      have hu : Emit.knd v ≤ 6 := by rcases v with ⟨_|_,_⟩|⟨_|_,_⟩ <;> simp [Emit.knd]
      simp only [tag];omega
  rw [hdr,Bin.eval,word_exact cap,word_exact (by omega)] at flag
  cases x with
  | keep e =>
    have size : (tag (.keep e)).1 < 12 := Nat.lt_succ_of_le (Parser.kind_le e)
    rw [ite_eq_left size] at flag
    obtain ⟨out,post⟩ := h.out (x:=.frame e) fit hdr rfl
    exact ⟨_,_,.yes (by rw [flag];exact Emit.nz (by decide) (by omega)) (block_exec _ _),
      by decide,out,post.toReady⟩
  | plain v | cross v =>
    apply choose (v:=v) h hdr _ entry rfl fit
    rw [flag,ite_eq_right (by simp only [tag];omega)]

end WMI.Search.Atom
