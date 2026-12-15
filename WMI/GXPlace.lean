import WMI.GXStation

/-!
# Loading both broadcast operands with one static program

Register 88 carries the current wave. Registers 68 and 69 are the
two fixed packet addresses; register 70 holds the source serial.
The command consumes neither a wave-specific table nor a packed copy
of the serial.  Only one scalar of each kind is needed.
-/
namespace WMI.GX.Net.Physical.Book.Place
open WMI.RAM WMI.GX.Bits WMI.GX.Dist  Lane Lane.Stream

variable {E K : Type} {r b p w v n : ℕ} {g : Book E K r b} {s t z : State b}
variable {a : Bank} {u q : Reg}

def copy (u q : Reg) : List Op := [.mov 110 u,.mov 113 135,.mov 114 q]
def send (u q : Reg) := Cmd.seq (block (copy u q)) Broadcast.code

theorem send_one (hp : (s.reg u).val = p) (hw : (s.reg 135).val = w)
    (hv : (s.reg q).val = v) (hq : q ≠ 110 ∧ q ≠ 113)
    (big : 1 < b) (fit : p+w < 2^b) (cap : v < 2^w) :
    ∃ t, Exec (send u q) s (10*w+4) t ∧ Frame s t p w ∧ ∀ i : Fin b, Bits.Lane t p w i v := by
  have ready : Broadcast.Ready (execute (copy u q) s) p w v := by
    refine ⟨hp,hw,?_,fit,big⟩
    simp [copy,Op.exec,hq.1,hq.2,hv]
  obtain ⟨t,e,fr,img⟩ := Broadcast.run ready cap
  refine ⟨t,?_,⟨?_,fr.mem⟩,img⟩
  · rw [show 10*w+4 = (copy u q).length + (10*w+1) by change 10*w+4 = 3+_;omega]
    exact .seq (block_exec _ _) e
  · intro j hj
    have ne (l : Reg) (hl : 110 ≤ l.val ∧ l.val ≤ 121) : j ≠ l := by rintro rfl;omega
    rw [fr.reg j hj]
    simp [copy,Op.exec,ne 110 (by decide),ne 113 (by decide),ne 114 (by decide)]

theorem time_fits (ht : n ≤ 5*r+1) : n < 2^planes r :=
  (Nat.le_add_right n _).trans_lt (serial_fit (fun _ => 0) 0 ht)

def pair := Cmd.seq (send 68 70) (send 69 88)

structure Header (g : Book E K r b) (a : Bank) (s : State b) (v n : ℕ) : Prop where
  source : (s.reg 68).val = (g.space.plan a).atP 0 (fixed a)
  trigger : (s.reg 69).val = (g.space.plan a).atP 0 101
  serial : (s.reg 70).val = v
  clock : (s.reg 88).val = n
  width : (s.reg 135).val = planes r
  big : 1 < b

theorem constant {i : ℕ} (hp : u = fixed a ∨ u = 101) :
    (g.space.plan a).atP i u = (g.space.plan a).atP 0 u := by
  change ptr a.1 _ _ _ _ _ = ptr a.1 _ _ _ _ _
  have h : Stream.stride a.1 u (planes r) = 0 := by
    rcases hp with rfl|rfl <;> rcases a with ⟨i,j⟩ <;> cases i <;> simp [Stream.stride,fixed]
  simp [ptr,h]

variable [DecidableEq E] {d : V E r → ℕ}

theorem run (h : Header g a s v n) (hv : v < 2^planes r) (ht : n ≤ 5*r+1)
    (img : Mate.Image g.directory s d) :
    ∃ t, Exec pair s (20*planes r+8) t ∧ Preserved s t ∧ g.Still s t ∧
      Mate.Image g.directory t d ∧
      (∀ j, At (g.space.plan a) t g.space.positive j (fixed a) v) ∧
      (∀ j, At (g.space.plan a) t g.space.positive j 101 n) := by
  have pf : Port (fixed a) := by unfold fixed;split <;> decide
  have hn : (101:Reg) ≠ fixed a := by unfold fixed;split <;> decide
  obtain ⟨u,e,fr,src⟩ := send_one h.source h.width h.serial (by decide) h.big
    ((g.space.plan a).space 0 (Nat.zero_le _) _ pf) hv
  have in₁ : (u.reg 69).val = (g.space.plan a).atP 0 101 := by
    rw [fr.reg _ (by decide),h.trigger]
  have in₂ : (u.reg 135).val = planes r := by rw [fr.reg _ (by decide),h.width]
  have in₃ : (u.reg 88).val = n := by rw [fr.reg _ (by decide),h.clock]
  obtain ⟨t,et,ft,tm⟩ := send_one in₁ in₂ in₃ (by decide) h.big
    ((g.space.plan a).space 0 (Nat.zero_le _) _ (by decide)) (time_fits ht)
  obtain ⟨st,mid⟩ := broadcast_keeps (.inl rfl) fr img
  obtain ⟨st',fin⟩ := broadcast_keeps (.inr rfl) ft mid
  refine ⟨t,?_,fun j hj => (ft.reg j (by omega)).trans (fr.reg j (by omega)),st.trans st',fin,?_,?_⟩
  · rw [show 20*planes r+8 = (10*planes r+4)+(10*planes r+4) by omega]
    exact .seq e et
  · intro j
    rw [At,constant (a:=a) (.inl rfl)]
    have l := src (lane g.space.positive j)
    refine ⟨l.1,?_⟩
    intro m hm
    have hs := (g.space.plan a).space 0 (Nat.zero_le _) _ pf
    have sep := Stream.apart a.1 (g.space.lo a) (planes r)
      (Nat.zero_le (packets (extent g.labels.length r a) b)) (Nat.zero_le _)
      (u:=101) (by decide) pf hn
    change (g.space.plan a).atP 0 101 + planes r ≤ (g.space.plan a).atP 0 (fixed a) ∨
      (g.space.plan a).atP 0 (fixed a) + planes r ≤ (g.space.plan a).atP 0 101 at sep
    rw [ft.mem _ (by rw [word_exact (by omega)];omega)]
    exact l.2 m hm
  · intro j
    rw [At,constant (a:=a) (.inr rfl)]
    exact tm _

end WMI.GX.Net.Physical.Book.Place
