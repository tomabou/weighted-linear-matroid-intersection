import WMI.SearchNestedDispatch

/-! # Sequencing a static instruction stream with dynamic result lengths -/
namespace WMI.Search.Nested.Dispatch
open WMI.RAM WMI.Search.Cut WMI.Search.Splice WMI.Search.Cross WMI.Search.RouteRAM
variable {f : Frozen} {top : ℕ} {xs : List Token} {ys zs : List Packet} {caps : Budget}
variable {b i j k l p q d a e c h n m pc : ℕ} {s t u : State b} {load : Cmd}

variable {shield : Reg → Prop} {x : Line} {ls rs : List Line} {P Q : State b → Prop}

def image (s : State b) : ℕ → List Line → Prop
 | _, [] => True
 | p, x::xs => Lanes.Written s p x.encode ∧ image s (p+8) xs

theorem image_cat :
    image s pc (ls++rs) ↔ image s pc ls ∧ image s (pc+8*ls.length) rs := by
  induction ls generalizing pc with
  | nil => simp [image]
  | cons x xs ih =>
    simp only [image,List.cons_append,List.length_cons,ih,and_assoc,
      show pc+8*(xs.length+1)=pc+8+8*xs.length by omega]

theorem image_low (h : image s pc ls) (lo : pc+8*ls.length ≤ a) (fit : a < 2^b)
    (fr : ∀ z : Word b, z.val<a → t.mem z=s.mem z) : image t pc ls := by
  induction ls generalizing pc with
  | nil => trivial
  | cons x xs ih =>
    rw [List.length_cons] at lo
    have size : x.encode.length=8 := rfl
    exact ⟨write_frame h.1 (by omega) (fun z _ hi => fr _ (by omega)),ih h.2 (by omega)⟩

structure Zone (shield : Reg → Prop) (a d : ℕ) (s t : State b) : Prop where
  mem : ∀ z : Word b, z.val<a ∨ d≤z.val → t.mem z=s.mem z
  keep : ∀ i : Reg, 92 ≤ i.val → shield i → t.reg i=s.reg i

theorem Zone.widen (fr : Zone shield a d s t) (lo : p ≤ a) (hi : d ≤ q) :
    Zone shield p q s t := ⟨fun _ hz => fr.mem _ (by omega),fr.keep⟩

theorem Zone.seq (fr : Zone shield a d s t) (next : Zone shield d e t u) (lo : a ≤ d) (hi : d ≤ e) : Zone shield a e s u :=
  ⟨fun z hz => (next.mem z (by omega)).trans (fr.mem z (by omega)),
   fun i lo ok => (next.keep i lo ok).trans (fr.keep i lo ok)⟩

theorem Zone.old (fr : Zone shield a d s t) {data : List ℕ}
    (h : Lanes.Written s p data) (gap : p+data.length ≤ a) (fit : a < 2^b) :
    Lanes.Written t p data :=
  write_frame h (by omega) (fun z _ hi => fr.mem z (.inl (by omega)))

def Proc (load : Cmd) (shield : Reg → Prop) (caps : Budget) (a d : ℕ)
    (ls : List Line) (fee : ℕ) (s : State b) (P : State b → Prop) :=
  ∀ pc n, Control s pc (n+ls.length) caps → image s pc ls → pc+8*ls.length ≤ a →
  ∃ t k, Steps load s k t ∧ k ≤ fee ∧ Control t (pc+8*ls.length) n caps ∧
    Zone shield a d s t ∧ P t

theorem Proc.weaken (h : Proc load shield caps a d ls i s P)
    (post : ∀ t, Zone shield a d s t → P t → Q t)
    (price : i ≤ j) : Proc load shield caps a d ls j s Q := by
  intro pc n regs data bound
  obtain ⟨t,k,go,le,c,fr,p⟩ := h pc n regs data bound
  exact ⟨t,k,go,le.trans price,c,fr,post t fr p⟩

theorem Proc.seq (h : Proc load shield caps a d ls i s P) (lo : a ≤ d) (hi : d ≤ e) (fit : a < 2^b)
    (next : ∀ t, Zone shield a d s t → P t → Proc load shield caps d e rs j t Q) :
    Proc load shield caps a e (ls++rs) (i+j) s Q := by
  intro pc n regs data bound
  rw [List.length_append] at regs bound ⊢
  obtain ⟨left,right⟩ := image_cat.mp data
  rw [show n+(ls.length+rs.length)=n+rs.length+ls.length by omega] at regs
  obtain ⟨t,k,go,hk,c,fr,hp⟩ := h pc (n+rs.length) regs left (by omega)
  obtain ⟨u,r,ex,hr,last,out,hq⟩ := next t fr hp _ _ c
    (image_low right (by omega) fit (fun z hz => fr.mem _ (.inl hz))) (by omega)
  rw [show pc+8*(ls.length+rs.length)=pc+8*ls.length+8*rs.length by omega]
  exact ⟨u,_,go.seq ex,by omega,last,fr.seq out lo hi,hq⟩

theorem singleton
    (run : ∀ pc n, Control (execute fetch s) pc n caps → Decoded (execute fetch s) x →
      ∃ t k, Exec (act load x.action) (execute fetch s) k t ∧ k+25 ≤ i ∧
        Kept (execute fetch s) t ∧ Zone shield a d s t ∧ P t) :
    Proc load shield caps a d [x] i s P := by
  intro pc n regs data _
  obtain ⟨r,v⟩ := decode regs data.1
  obtain ⟨t,k,go,le,keep,fr,h⟩ := run _ _ r v
  obtain ⟨l,ex,price,c⟩ := fire regs data.1 go keep
  exact ⟨t,l,ex,price.trans le,c,fr,h⟩

theorem Proc.exec (h : Proc load shield caps a d ls i s P)
    (regs : Control s pc ls.length caps) (data : image s pc ls) (bound : pc+8*ls.length ≤ a) :
    ∃ t k, Exec (loop load) s k t ∧ k ≤ i+1 ∧ Zone shield a d s t ∧ P t := by
  obtain ⟨t,k,go,le,c,fr,p⟩ := h pc 0 (by rwa [Nat.zero_add]) data bound
  exact ⟨t,_,go.finish c,by omega,fr,p⟩

end WMI.Search.Nested.Dispatch
