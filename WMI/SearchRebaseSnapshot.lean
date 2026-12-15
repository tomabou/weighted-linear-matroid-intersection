import WMI.SearchRebaseMap

/-! # Decoding the same protected record on every attempt -/
namespace WMI.Search.Build.Rebase
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials WMI.Search.RouteRAM WMI.Search.Recursive
variable {b r n h i j k l a p q d m z x y : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {G : Grid b}
variable {ss : List Seed} {J : Trials.Job} {origin : State b}
variable {R : ℕ → ℕ → ℕ}
variable {D : Map b} {U : ℕ}

structure Snapshot (D : Map b) (s : State b) (base p : ℕ) : Prop where
  header : book s D.toAtlas base p
  data : Template s D.rom D.count D.docs
  low : D.rom+2*D.count≤p

theorem Snapshot.keep (h : Snapshot D s a p) (fit : p<2^b)
    (fr : ∀ z : Word b, z.val<p → t.mem z=s.mem z) :
    Snapshot D t a p := by
  have lo := h.header.1
  have hi := h.low
  have len : (D.fields a).length=11 := rfl
  refine ⟨⟨lo,Cross.write_frame h.header.2 (by omega) (fun z _ hz => fr z (by omega))⟩,?_,hi⟩
  intro i small
  obtain ⟨x,y,l,r,eq⟩ := h.data i small
  exact ⟨x,y,(fr _ (by rw [word_exact (by omega)];omega)).trans l,
    (fr _ (by rw [word_exact (by omega)];omega)).trans r,eq⟩

theorem limits (w : J.n*J.r+2*J.r<2^b) (le : h≤J.r) :
    ∀ i, normal J.r J.n h i < 2^b := by
  rintro (_|_)
  · change h<2^b;omega
  · exact (Nat.div_le_self (J.n*h+J.r-1) J.r).trans_lt (by
      have := Nat.mul_le_mul_left J.n le
      omega)

theorem read (fit : Fits D J U) (arch : Archive J origin p ss)
    (snap : Snapshot D origin J.base p) (w : J.n*J.r+2*J.r<2^b)
    (le : h≤J.r) (live : Live J origin s h)
    (hl : s.reg 90=word b (normal J.r J.n h false))
    (hr : s.reg 91=word b (normal J.r J.n h true)) :
    ∃ t, Exec command s (48+11*D.count) t ∧
      Zone Trials.shield (J.beginAt h) (D.pc J.base h) s t ∧
      Source (D.grid J.base h) t (D.start J.base h) (D.pc J.base h) ∧
      Initial t p (D.pc J.base h) ss (normal J.r J.n h) ∧
      Written t (J.beginAt h) D.count (D.stride*h) D.docs := by
  have start := fit.order h
  have room := arch.room
  have low := arch.endAt
  have limit := (fit.high le).trans_lt fit.lease
  have pc : D.pc J.base h=J.beginAt h+D.count := by rw [start];rfl
  have extent : D.count≤D.extent := by unfold Map.extent;omega
  have info := arch.attempt live (by omega)
  have snap' : Snapshot D s J.base p :=
    snap.keep (by omega) (fun z hz => live.1.mem _ (.inl (by omega)))
  obtain ⟨t,go,pins,wrote,fr,l,r⟩ := ready info snap'.header snap'.data
    (by omega) live.2 start (snap'.low.trans (by omega)) (by omega)
  refine ⟨t,go,by rw [pc];exact fr,aims (ss:=ss) fit le pins wrote,
    ⟨pins.ptr,pins.num,?_,by omega,l.trans hl,r.trans hr,limits w le⟩,wrote⟩
  exact seed_low info.packed (a:=J.beginAt h) (by omega) (by omega)
    (fun z hz => fr.mem _ (.inl hz))

end WMI.Search.Build.Rebase
