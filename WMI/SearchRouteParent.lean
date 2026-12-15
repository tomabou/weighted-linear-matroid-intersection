import WMI.SearchRouteABI

/-! # Restoring parent records, including the postponed row at a source return -/
namespace WMI.Search.RouteRAM
open WMI.RAM WMI.Search.Splice WMI.Search.Cross
variable {b i j k p q d n a r c : ℕ} {s t u : State b} {x : Token} {v : Node}
variable {xs : List Token} {y : Packet} {ys zs : List Packet} {rows : Bool} {caps : Budget}


def line : Token → Packet
 | .keep e => .frame e
 | .plain v | .cross v => .seed v

def row : Token → Packet
 | .keep (.ret v) => .row v
 | x => .row (.source false (tag x).2)

def pair (z : ℕ) := (if z=7 then 1 else 0) + (if z=8 then 1 else 0 : ℕ)
def minus (z : ℕ) := 12 * (if 24<z then 1 else 0)
def again (rows : Bool) (x : Token) := pair (request (line x)).1 * rows.toNat

theorem tags (x : Token) :
    (tag x).1 ≤ 30 ∧ minus (tag x).1 ≤ (tag x).1 ∧
    (tag x).1 - minus (tag x).1 = (request (line x)).1 ∧
    (tag x).2=(request (line x)).2 ∧ (request (row x)).1=20 ∧ (request (row x)).2=(tag x).2 := by
  rcases x with (_|⟨_|_,_⟩|⟨_|_,_⟩|⟨_|_,_⟩|_|(⟨_|_,_⟩|⟨_|_,_⟩))|(⟨_|_,_⟩|⟨_|_,_⟩)|(⟨_|_,_⟩|⟨_|_,_⟩) <;>
    simp [line,tag,request,minus,row,Parser.kind,Parser.payload,Emit.knd,Parser.label]

theorem view (rows : Bool) (x : Token) :
    (again rows x=0 ∧ passive rows x=[line x]) ∨
    (again rows x=1 ∧ passive rows x=[row x,line x]) := by
  cases rows <;>
    rcases x with (_|⟨_|_,_⟩|⟨_|_,_⟩|⟨_|_,_⟩|_|(⟨_|_,_⟩|⟨_|_,_⟩))|(⟨_|_,_⟩|⟨_|_,_⟩)|(⟨_|_,_⟩|⟨_|_,_⟩) <;>
      simp [again,pair,line,tag,request,row,Parser.kind,Emit.knd,passive]

theorem normalized {z : ℕ} (hi : z ≤ 30) (width : 30 < 2^b) (h : minus z ≤ z) :
    Bin.eval .sub (word b z) (Bin.eval .mul (word b 12)
      (Bin.eval .lt (word b 24) (word b z))) = word b (z - minus z) := by
  have lt : Bin.eval .lt (word b 24) (word b z) = word b (if 24<z then 1 else 0) := by
    rw [Bin.eval,word_exact (by omega),word_exact (by omega)]
  rw [lt,Atom.mul];exact Parser.sub h (by omega)

theorem Ready.restore (h : Ready s p i q d c (x::xs) ys) (rows : Bool) :
    let t := execute (loadParent rows) s
    t.mem=s.mem ∧ Ports t p i q ys.length d c ∧
    t.reg 8=word b (request (row x)).1 ∧ t.reg 9=word b (request (row x)).2 ∧
    t.reg 9=word b (request (line x)).2 ∧ t.reg 11=word b (request (line x)).1 ∧
    t.reg 10=word b (again rows x) := by
  intro t
  obtain ⟨cap,m,bare,payload,k,a⟩ := tags x
  have read : t.reg 9=word b (tag x).2 := by
    change s.mem (Bin.eval .add (s.reg 0) (s.reg 6)) = _
    rw [h.parent,h.one,Parser.add];exact h.parents.2.1
  have kind : t.reg 11=word b (request (line x)).1 := by
    let z := s.mem (s.reg 0)
    have eq : z=word b (tag x).1 := by unfold z;rw [h.parent];exact h.parents.1
    change Bin.eval .sub z (Bin.eval .mul (word b 12) (Bin.eval .lt (word b 24) z)) = _
    rw [eq,normalized cap h.width m,bare]
  refine ⟨rfl,⟨h.parent,h.index,h.child,h.count,h.dest,h.written,h.one,h.two⟩,?_,
    by rwa [a],by rwa [←payload],kind,?_⟩
  · rw [k];rfl
  · have width := h.width
    have check (v : ℕ) (hv : v≤8) :
        Bin.eval .eq (t.reg 11) (word b v) =
          word b (if (request (line x)).1=v then 1 else 0) := by
      rw [kind,Bin.eval,word_exact (by omega),word_exact (by omega)]
    change Bin.eval .mul (Bin.eval .add (Bin.eval .eq (t.reg 11) (word b 7))
      (Bin.eval .eq (t.reg 11) (word b 8))) (word b rows.toNat) = _
    rw [check 7 (by decide),check 8 (by decide),Parser.add,Atom.mul]
    rfl

theorem parent (h : Ready s p i q d c (x::xs) ys) (rows : Bool)
    (fit : d+2*(passive rows x).length < 2^b) :
    let zs := passive rows x
    ∃ t k, Exec (inheritOne rows) s k t ∧ k ≤ 30 ∧ Written s t d zs ∧
      Ports t (p+2) (i+1) q ys.length (d+2*zs.length) (c+zs.length) := by
  obtain ⟨mem,port,fst,arg,label,snd,flag⟩ := h.restore rows
  rcases view rows x with ⟨none,one⟩|⟨some',two⟩
  · rw [none] at flag
    rw [one] at fit ⊢
    obtain ⟨done,next⟩ := port.push _ snd label fit
    exact ⟨_,_,.seq (block_exec _ _) (.seq (.no flag .skip)
      (.seq (block_exec _ _) (block_exec _ _))),by change 24 ≤ 30;decide,
      (done.before mem).after rfl,next.bump⟩
  · rw [some'] at flag
    rw [two] at fit ⊢
    change d+4 < 2^b at fit
    obtain ⟨done,next⟩ := port.push _ fst arg (by omega)
    obtain ⟨rest,last⟩ := next.push 11 (y:=line x) snd label fit
    exact ⟨_,_,.seq (block_exec _ _) (.seq
      (.yes (by rw [flag];exact Emit.nz (by decide) (by omega)) (block_exec _ _))
      (.seq (block_exec _ _) (block_exec _ _))),by change 30 ≤ 30;decide,
      ((done.before mem).seq rest (by change d+2 < 2^b;omega)).after rfl,last.bump⟩

end WMI.Search.RouteRAM
