import WMI.PackedEmit
import WMI.PackedWalk

/-!
# A runtime rectangle of emitted records

Reverse counters address each coordinate before decrementing to the
next row. A fixed cell program may use any registers except its input
parameters and the two counters. It supplies exactly one gate for each
cell, with a proved upper bound on its own number of RAM instructions.
-/
namespace WMI.Packed.Grid
open WMI.RAM WMI.Packed.Tape WMI.Packed.Emit WMI.Packed.Walk

variable {F : Type} {m b pc U V a c z u v h n rate : ℕ} {s : State b}

def descending (N : ℕ) : (n : ℕ) → n ≤ N → List (Fin N)
  | 0, _ => []
  | n+1, hn => ⟨n,hn⟩ :: descending N n (Nat.le_of_succ_le hn)

@[simp] theorem desc_length {N : ℕ} (hn : n ≤ N) :
    (descending N n hn).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [descending,List.length_cons,ih]

private theorem desc_mem {N : ℕ} (x : Fin N) (hn : n ≤ N) (hx : x.val < n) :
    x ∈ descending N n hn := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [descending,List.mem_cons]
    by_cases he : x.val = n
    · exact Or.inl (Fin.ext he)
    · exact Or.inr (ih (by omega) (by omega))

def line (V : ℕ) (i : Fin U) (n : ℕ) (hn : n ≤ V) :=
  (descending V n hn).map (fun j => (i,j))

def rect (U V : ℕ) (n : ℕ) (hn : n ≤ U) :=
  (descending U n hn).flatMap (fun i => line V i V (Nat.le_refl _))

def cells (U V : ℕ) := rect U V U (Nat.le_refl _)

@[simp] theorem line_len (i : Fin U) (hn : n ≤ V) :
    (line V i n hn).length = n := by simp [line]

theorem rect_len (hn : n ≤ U) : (rect U V n hn).length = n*V := by
  induction n with
  | zero => simp [rect,descending]
  | succ n ih =>
    rw [show rect U V (n+1) hn = line V (⟨n,hn⟩ : Fin U) V (Nat.le_refl _) ++
      rect U V n (Nat.le_of_succ_le hn) by simp [rect,descending]]
    rw [List.length_append,line_len,ih,Nat.succ_mul,Nat.add_comm]

@[simp] theorem cells_len : (cells U V).length = U*V := rect_len _

theorem all (x : Fin U × Fin V) : x ∈ cells U V := by
  apply List.mem_flatMap.mpr
  exact ⟨x.1,desc_mem _ _ x.1.isLt,List.mem_map.mpr ⟨x.2,desc_mem _ _ x.2.isLt,rfl⟩⟩

structure Parameters (s : State b) (a c z u v h V : ℕ) : Prop where
  src : s.reg 112 = word b a
  dst : s.reg 113 = word b c
  zero : s.reg 56 = word b z
  rows : s.reg 114 = word b u
  cols : s.reg 115 = word b v
  depth : s.reg 61 = word b h
  one : s.reg 118 = word b 1
  count : s.reg 119 = word b V

def dec : Op := .alu .sub 117 117 118
def shift : List Op := [.alu .sub 116 116 118,.mov 117 119]
def row (cell : Cmd) : Cmd := .loop 117 (.seq (.op dec) cell)
def code (cell : Cmd) : Cmd := .loop 116 (.seq (block shift) (row cell))

def Call (codec : Codec F) (cell : Cmd) (g : Fin U × Fin V → Gate m)
    (a c z u v h rate : ℕ) (b : ℕ) : Prop :=
  ∀ (s : State b) pc (i : Fin U) (j : Fin V), Parameters s a c z u v h V →
    s.reg 20 = word b pc → s.reg 116 = word b i.val → s.reg 117 = word b j.val →
    pc+4 ≤ 2^b → ∃ t k, Exec cell s k t ∧ k ≤ rate ∧ Written codec s t pc [g (i,j)] ∧
    Parameters t a c z u v h V ∧ t.reg 116 = word b i.val ∧ t.reg 117 = word b j.val

variable {codec : Codec F} {cell : Cmd} {g : Fin U × Fin V → Gate m}

private theorem line_exec (H : Call codec cell g a c z u v h rate b)
    (P : Parameters s a c z u v h V) (hp : s.reg 20 = word b pc)
    (i : Fin U) (hi : s.reg 116 = word b i.val)
    (hn : n ≤ V) (hv : s.reg 117 = word b n)
    (hV : V < 2^b) (fit : pc+4*n ≤ 2^b) :
    ∃ t k, Exec (row cell) s k t ∧ k ≤ 1+n*(3+rate) ∧
      Written codec s t pc ((line V i n hn).map g) ∧
      Parameters t a c z u v h V ∧ t.reg 116 = word b i.val := by
  induction n generalizing s pc with
  | zero => exact ⟨s,1,.stop hv,by simp,⟨fit,trivial,fun _ _ => rfl,hp⟩,P,hi⟩
  | succ n ih =>
    let p := dec.exec s
    have pp : Parameters p a c z u v h V :=
      ⟨P.src,P.dst,P.zero,P.rows,P.cols,P.depth,P.one,P.count⟩
    have hy : p.reg 117 = word b n := by
      change Bin.eval .sub (s.reg 117) (s.reg 118) = _
      rw [hv,P.one,wSub (by omega) (by omega)]; rfl
    obtain ⟨t,k,he,hk,hw,pt,ht,hy'⟩ := H p pc i ⟨n,hn⟩ pp hp hi hy (by omega)
    obtain ⟨w,l,hl,hlt,hwt,pw,hw'⟩ := ih pt (pc:=pc+4) hw.cursor ht
      (Nat.le_of_succ_le hn) hy' (by omega)
    have hw₀ : Written codec s t pc [g (i,⟨n,hn⟩)] := ⟨hw.fit,hw.data,hw.frame,hw.cursor⟩
    refine ⟨w,_,.more (hv ▸ wNonzero (by omega) (by omega)) (.seq .op he) hl,?_,?_,pw,hw'⟩
    · rw [Nat.succ_mul]; omega
    · exact hw₀.append hwt

def bound (rate U V : ℕ) := 1+U*(5+V*(3+rate))

private theorem rect_exec (H : Call codec cell g a c z u v h rate b)
    (P : Parameters s a c z u v h V) (hp : s.reg 20 = word b pc)
    (hn : n ≤ U) (hu : s.reg 116 = word b n)
    (hU : U < 2^b) (hV : V < 2^b) (fit : pc+4*(n*V) ≤ 2^b) :
    ∃ t k, Exec (code cell) s k t ∧ k ≤ bound rate n V ∧
      Written codec s t pc ((rect U V n hn).map g) ∧ Parameters t a c z u v h V := by
  induction n generalizing s pc with
  | zero =>
    rw [Nat.zero_mul] at fit
    exact ⟨s,1,.stop hu,by simp [bound],⟨fit,trivial,fun _ _ => rfl,hp⟩,P⟩
  | succ n ih =>
    let p := execute shift s
    have pp : Parameters p a c z u v h V :=
      ⟨P.src,P.dst,P.zero,P.rows,P.cols,P.depth,P.one,P.count⟩
    have hx : p.reg 116 = word b n := by
      change Bin.eval .sub (s.reg 116) (s.reg 118) = _
      rw [hu,P.one,wSub (by omega) (by omega)]; rfl
    let i : Fin U := ⟨n,hn⟩
    rw [Nat.succ_mul n V] at fit
    obtain ⟨t,k,he,hk,hw,pt,ht⟩ := line_exec H pp hp i hx (Nat.le_refl V) P.count hV (by omega)
    have hp' := hw.cursor
    rw [List.length_map,line_len] at hp'
    obtain ⟨w,l,hl,hlt,hwt,pw⟩ := ih pt hp' (Nat.le_of_succ_le hn) ht (by omega)
    have hw₀ : Written codec s t pc ((line V i V (Nat.le_refl _)).map g) :=
      ⟨hw.fit,hw.data,hw.frame,hw.cursor⟩
    refine ⟨w,_,.more (hu ▸ wNonzero (by omega) (by omega)) (.seq (block_exec _ _) he) hl,
      ?_,?_,pw⟩
    · unfold bound at hlt ⊢
      rw [Nat.succ_mul]
      simp only [shift,List.length_cons,List.length_nil]
      omega
    · rw [show rect U V (n+1) hn = line V i V (Nat.le_refl _) ++
        rect U V n (Nat.le_of_succ_le hn) by simp [rect,descending,i],List.map_append]
      apply hw₀.append
      rw [List.length_map,line_len]
      exact hwt

theorem exec (H : Call codec cell g a c z u v h rate b)
    (P : Parameters s a c z u v h V) (hp : s.reg 20 = word b pc)
    (hu : s.reg 116 = word b U)
    (hU : U < 2^b) (hV : V < 2^b) (fit : pc+4*(U*V) ≤ 2^b) :
    ∃ t k, Exec (code cell) s k t ∧ k ≤ bound rate U V ∧
      Written codec s t pc ((cells U V).map g) ∧ Parameters t a c z u v h V :=
  rect_exec H P hp (Nat.le_refl _) hu hU hV fit

end WMI.Packed.Grid
