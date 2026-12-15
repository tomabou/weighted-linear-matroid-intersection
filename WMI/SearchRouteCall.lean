import WMI.SearchRouteTrim

/-! # Executing a complete nonleaf transition with an actual atomic child -/
namespace WMI.Search.RouteRAM
open WMI.RAM WMI.Search.Splice WMI.Search.Cross
variable {b i j k p q d n a r c : ℕ} {s t u : State b} {x : Token} {v : Node}
variable {xs : List Token} {y : Packet} {ys zs : List Packet} {rows : Bool} {caps : Budget}

variable {rank : Node → ℕ} {cut h : ℕ} {desc : Node → Atom.Mode} {J : Atom.Job}

def reserve : List Op := [.mov 14 0,.mov 15 4]
def enter : List Op :=
 [.mov 0 15,.mov 1 5,.mov 2 16,.mov 4 18,.mov 5 19]

def invoke (child : Cmd) (rows : Bool) :=
  Cmd.seq (block reserve) (.seq Pull.code (.seq (block enter) (.seq child (close rows))))

def ceiling (xs : List Token) := 2*xs.length+1

structure Start (J : Atom.Job) (s : State b) (p a cut h q d : ℕ)
    (rank : Node → ℕ) (desc : Node → Atom.Mode) (caps : Budget) (xs : List Token) : Prop where
  select : Pull.Args s p a cut h rank xs
  reply : s.reg 16=word b q
  merge : s.reg 17=word b d
  keys : s.reg 18=word b J.a
  marks : s.reg 19=word b J.z
  limit : Atom.BudgetInput s caps
  selected : ∀ x ∈ xs, active rank cut x=true → Atom.Entry J s desc x
  labels : J.a+32*J.n ≤ h
  scratch : h+2*ceiling xs ≤ J.z
  blank : Atom.Marks J s []
  gap : J.z+8*J.n ≤ q
  room : q+10*ceiling xs ≤ d
  fit : d+2*(2*xs.length+5*ceiling xs) < 2^b

theorem selected {t : Token}
    (ht : t ∈ pull (active rank cut) i xs) :
    (∃ j, t=.keep (.marker j)) ∨ (t ∈ xs ∧ active rank cut t=true) := by
  induction xs generalizing i with
  | nil => exact .inl ⟨i,List.mem_singleton.mp ht⟩
  | cons x xs ih =>
    rw [pull] at ht
    have prev (h : t ∈ pull (active rank cut) (i+1) xs) :
        (∃ j, t=.keep (.marker j)) ∨ (t ∈ x::xs ∧ active rank cut t=true) := by
      rcases ih h with e | ⟨a,b⟩
      · exact .inl e
      · exact .inr ⟨List.mem_cons_of_mem _ a,b⟩
    split at ht
    · rename_i yes
      simp only [List.mem_cons] at ht
      rcases ht with e|e|e
      · exact .inl ⟨i,e⟩
      · subst t;exact .inr ⟨List.mem_cons_self ..,yes⟩
      · exact prev e
    · exact prev ht

theorem moved (h : Start J s p a cut n q d rank desc caps xs) :
    let u := execute reserve s
    Pull.Args u p a cut n rank xs := by
  intro u
  have sel := h.select
  exact ⟨sel.src,sel.count,sel.ranks,sel.limit,sel.dest,
    fun x hx => (sel.keys x hx).frame (by have := sel.fit;omega) le_rfl (fun _ _ => rfl),
    sel.cutSmall,sel.width,sel.room,sel.fit,written_same (s:=s) rfl sel.data⟩

theorem prepared (z : Start J s p a cut h q d rank desc caps xs)
    (go : Exec Pull.code (execute reserve s) k t)
    (out : Pull.Output (execute reserve s) t h (pull (active rank cut) 0 xs))
    (count : (t.reg 5).val=(pull (active rank cut) 0 xs).length) :
    let u := execute enter t
    let us := pull (active rank cut) 0 xs
    Atom.Args J u h q desc us [] ∧
      u.reg 14=word b p ∧ u.reg 16=word b q ∧ u.reg 17=word b d ∧
      Atom.BudgetInput u caps ∧ Lanes.Written u p (words tag xs) ∧
      us.length ≤ ceiling xs ∧
      (∀ addr : Word b, addr.val<h ∨ J.z≤addr.val → u.mem addr=s.mem addr) := by
  intro u us
  have size : us.length ≤ ceiling xs := by
    rw [show us=pull (active rank cut) 0 xs from rfl,pull_len,ceiling]
    have := List.countP_le_length (p:=active rank cut) (l:=xs)
    omega
  have sel := z.select
  have room := sel.room
  have lo := z.scratch
  have high := z.fit
  have gap := z.gap
  have split := z.room
  have frame (addr : Word b) (hz : addr.val<h ∨ J.z≤addr.val) : u.mem addr=s.mem addr := by
    exact out.2 _ (by change _ ∨ h+2*us.length ≤ _;omega)
  have fresh : Atom.Marks J u [] := by
    intro v hv
    have bd := Atom.inside hv
    rw [frame _ (.inr (by rw [word_exact (by omega)];omega))]
    exact z.blank _ hv
  have headers : ∀ x ∈ us, Atom.Entry J u desc x := by
    intro x hx
    rcases selected hx with ⟨j,rfl⟩ | ⟨mem,yes⟩
    · trivial
    exact (z.selected x mem yes).low z.labels (by omega) (fun u hu => frame _ (.inl hu))
  have reg (j : Reg) (hj : 13 ≤ j.val) := Pull.preserve go j hj
  refine ⟨⟨⟨written_same (s:=t) rfl out.1,headers,z.labels.trans (by omega),
    by omega,gap,by omega⟩,(reg 15 (by decide)).trans sel.dest,?_,
    (reg 16 (by decide)).trans z.reply,(reg 18 (by decide)).trans z.keys,
    (reg 19 (by decide)).trans z.marks,fresh,sel.width,by omega⟩,
    (reg 14 (by decide)).trans sel.src,(reg 16 (by decide)).trans z.reply,
    (reg 17 (by decide)).trans z.merge,⟨(reg 22 (by decide)).trans z.limit.left,
      (reg 23 (by decide)).trans z.limit.right,z.limit.width⟩,
    write_frame sel.data (by rw [words_length];omega)
      (fun z _ hz => frame z (.inl (by rw [words_length] at hz;omega))),size,frame⟩
  change t.reg 5=_
  rw [←count,word_round]

def charge (m n : ℕ) := 110*m+394*n+52

theorem invoked {flags : Bool} (z : Start J s p a cut h q d rank desc caps xs)
    (ok : Family (active rank cut) (Atom.term flags desc)) (rows : Bool) :
    let us := pull (active rank cut) 0 xs
    let raw := (Atom.discover flags desc us []).1
    let zs := (scan (forest (mixed rows (active rank cut) (Atom.term flags desc)) xs) []).1
    ∃ t k, Exec (invoke (Atom.code flags) rows) s k t ∧ k ≤ charge xs.length us.length ∧
      Atom.Prepared t d (clip Packet.cost caps zs) ∧
      (t.reg 27).val=(Trim.accepted caps zs).toNat ∧
      (clip Packet.cost caps zs).length ≤ 2*xs.length+raw.length ∧
      (∀ addr : Word b, addr.val<h ∨ d+2*(2*xs.length+5*ceiling xs) ≤ addr.val →
        t.mem addr=s.mem addr) := by
  intro us raw zs
  have high := z.fit
  have gap := z.gap
  have cut' := z.scratch
  have old := z.select.room
  have room := z.room
  obtain ⟨v,a,go,ac,out,_,cnt⟩ := Pull.exec (moved z)
  obtain ⟨child,p₀,q₀,d₀,limit,tape,size,frame⟩ := prepared z go out cnt
  change us.length ≤ _ at size
  obtain ⟨u,k,ex,price,written,n,_⟩ := Atom.exec child flags
  change k ≤ 109*us.length+3 at price
  have small : raw.length ≤ 5*us.length := Atom.bound ..
  have childPres (j : Reg) (hj : 12 ≤ j.val) := Atom.preserve_code ex j hj
  have returning : Return u p q d caps xs raw := by
    refine ⟨(childPres 14 (by decide)).trans p₀,(childPres 16 (by decide)).trans q₀,
      (childPres 17 (by decide)).trans d₀,?_,⟨(childPres 22 (by decide)).trans limit.left,
      (childPres 23 (by decide)).trans limit.right,limit.width⟩,
      write_frame tape (by rw [words_length];omega)
        (fun z _ hz => written.prior gap z (by rw [words_length] at hz; omega)),
      written.1,by omega,by omega,z.select.width,by omega⟩
    change u.reg 3=word b (Atom.discover flags desc us []).1.length
    rw [← n,word_round]
  obtain ⟨t,j,done,cc,⟨prepared,accept,fr⟩,bound⟩ := closed (m:=[]) ok returning rows
  change j ≤ closeCost xs.length raw.length at cc
  refine ⟨t,_,.seq (block_exec _ _) (.seq go (.seq (block_exec _ _) (.seq ex done))),
    ?_,prepared,accept,bound,?_⟩
  · change 2+(a+(5+(k+j))) ≤ _
    unfold charge closeCost at *
    omega
  · intro addr hz
    refine (fr addr ?_).trans ((written.2 addr ?_ ?_).trans (frame addr (by omega)))
    · change _ ∨ d+2*(2*xs.length+raw.length) ≤ _;omega
    · omega
    · change _ ∨ q+2*raw.length ≤ _;omega

end WMI.Search.RouteRAM
