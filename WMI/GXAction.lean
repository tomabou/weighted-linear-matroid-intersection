import WMI.GXDescriptor

/-!
# Exactly one branch for each physical role

The ten memory fields are constrained only by the current two
dictionaries, prices, and layout. In particular they carry no distances
or postulated outcomes. Singleton terminals and retired singleton
shadows have no outgoing arc.
-/
namespace WMI.GX.Net.Physical.Book.Desc
open WMI.RAM WMI.GX.Bits WMI.GX.Dist Lane Lane.Stream

variable {E K : Type} [Field K] {r b p Δ : ℕ} {g : Book E K r b} {s t : State b}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {q : c.At}
variable {X Y : Labels E r} {v : V E r} {a : Bank}
variable [DecidableEq E]

def Isolated (q : c.At) (v : V E r) : Prop :=
  ∃ k, v = (true,.inr k) ∨ (v = (false,.inr k) ∧ ¬∃ i, q.b₀ i = .inr k)

inductive Card (g : Book E K r b) (q : c.At) (X Y : Labels E r)
    (s : State b) (p : ℕ) : Bank → V E r → Prop
  | dead {a : Bank} {v : V E r} (off : field s p 0 = word b 0) (no : Isolated q v) : Card g q X Y s p a v
  | pair {m : Bool} {e : E} (onFlag : field s p 0 ≠ word b 0)
      (matchFlag : m = decide (matched q e))
      (read : MateFields s p (g.directory.addr (Mate.dst e m)) (g.directory.lane (Mate.dst e m))
        (X (.inl e)) (Y (.inl e)) (c.w e) m) :
      Card g q X Y s p (m,!m) (Mate.src e m)
  | left {i : Fin r} {u : Exchange.Pointers} {codec : WMI.Packed.Codec K}
      (onFlag : field s p 0 ≠ word b 0)
      (read : PackedFields g lf s p u (serial (X ∘ q.b₀) (X (q.b₀ i))))
      (ready : ∀ j, ∀ hj : j < g.labels.length,
        let v := g.left.free g.labels[j]
        Exchange.Static g lf s u j codec (g.left.grid i g.labels[j]) v.isLeft
          (serial (X ∘ q.b₀) (observed X v))) :
      Card g q X Y s p (false,false) (false,q.b₀ i)
  | right {j e : E} {u : Exchange.Pointers} {codec : WMI.Packed.Codec K}
      (onFlag : field s p 0 ≠ word b 0) (real : g.right.free j = .inl e)
      (read : PackedFields g rb s p u (serial (Y ∘ q.b₁) (Y (.inl e))))
      (ready : ∀ i : Fin r, Exchange.Static g rb s u i.val codec (g.right.grid i j) True
        (serial (Y ∘ q.b₁) (Y (q.b₁ i)))) :
      Card g q X Y s p (true,true) (true,.inl e)

theorem Card.keep (h : Card g q X Y s p a v) (st : g.Still s t) (low : p+10 ≤ g.space.base) :
    Card g q X Y t p a v := by
  have hf := frozen st low
  have h₀ := hf 0 (by decide)
  cases h with
  | dead off no => exact .dead (h₀.trans off) no
  | pair onFlag hm f => exact .pair (h₀.symm ▸ onFlag) hm (f.keep hf)
  | left onFlag f ready =>
    exact .left (h₀.symm ▸ onFlag) (f.keep hf) (fun j hj => (ready j hj).keep st)
  | right onFlag he f ready =>
    exact .right (h₀.symm ▸ onFlag) he (f.keep hf) (fun i => (ready i).keep st)

structure Network (g : Book E K r b) (q : c.At) (X Y : Labels E r) (Δ : ℕ) : Prop where
  prices : Prices c q X Y Δ
  left : g.left.basic = q.b₀
  right : g.right.basic = q.b₁
  grid₀ : g.left.A = q.A₀
  grid₁ : g.right.A = q.A₁
  room : ∀ e m, 5*r+1+(Mate.distance c X Y e m).toNat < 2^b

def code (a : Bank) := Cmd.seq (block fetch)
  (.branch 66 (if a.1 = a.2 then Exchange.program a.1 else mate) .skip)

def price (g : Book E K r b) (q : c.At) (v : V E r) :=
  64 + 25*planes r + maskedCharge q [v] g.labels.length b

variable [DecidableEq K] {d : V E r → ℕ}

theorem Isolated.empty (h : Isolated q v) (g : Book E K r b) (X Y : Labels E r) :
    rows q X Y g.labels v = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨ha,hs⟩ := (rows_source g.cover _ _).mp he
  rw [mem_edges g.cover] at ha
  rcases h with ⟨k,rfl|⟨rfl,hn⟩⟩
  · cases ha <;> cases hs
  · cases ha with
    | left _ i _ _ => exact hn ⟨i,congrArg Prod.snd hs⟩
    | back => cases hs
    | forward => cases hs
    | right => cases hs

theorem act (net : Network g q X Y Δ) (h : Card g q X Y s p a v)
    (hp : (s.reg 67).val = p) (clock : Clock s r (d v))
    (cap : ∀ w, d w ≤ 5*r+1) (img : Mate.Image g.directory s d) :
    ∃ k t, Exec (code a) s k t ∧ k ≤ price g q v ∧ Stable s t ∧ g.Still s t ∧
      Mate.Image g.directory t (sweep (rows q X Y g.labels v) d) := by
  let z := execute fetch s
  have l : Loaded s z p := load hp
  have h₀ : g.Still s z := Still.of_mem l.memory
  have hi : Mate.Image g.directory z d := img
  have length : fetch.length = 30 := rfl
  cases h with
  | dead off no =>
    rw [no.empty g]
    refine ⟨_,z,.seq (block_exec _ _) (.no (l.c66.trans off) .skip),?_,l.stable,h₀,hi⟩
    unfold price
    omega
  | @pair m e onFlag hm f =>
    have bound := net.room e m
    have hd : d (Mate.src e m)+(Mate.distance c X Y e m).toNat < 2^b :=
      (Nat.add_le_add_right (cap _) _).trans_lt bound
    have ho : d (Mate.dst e m) < 2^b := (cap _).trans_lt (by omega)
    obtain ⟨t,et,fr,out⟩ := Mate.invoke net.prices hm g.labels (st:=execute mateSetup z)
      hi (f.opened l clock (g.directory.fits _)) ho hd
    have er : Exec (if m = !m then Exchange.program m else mate) z
        (mateSetup.length + (25*planes r+20)) t := by
      rw [ite_eq_right (by cases m <;> decide)]
      exact .seq (block_exec _ _) et
    refine ⟨_,t,.seq (block_exec _ _) (.yes (fun e => onFlag (l.c66.symm.trans e)) er),
      ?_,l.stable.trans ((mateStable z).trans ?_),h₀.trans ?_,out⟩
    · have : mateSetup.length = 8 := rfl
      unfold price
      omega
    · intro j hj
      exact fr.reg _ (by unfold Safe at hj;omega)
    · exact (Still.of_mem (g:=g) (s:=z) (t:=execute mateSetup z) rfl).trans
        (Still.mate (v:=Mate.dst e m) fr)
  | @left i u codec onFlag f ready =>
    obtain ⟨t,et,fr,st,out⟩ := Exchange.left (i:=i) (codec:=codec)
      net.prices net.left net.grid₀ cap hi (f.opened l clock)
      (fun j hj => (ready j hj).keep h₀)
    refine ⟨_,t,.seq (block_exec _ _) (.yes (fun e => onFlag (l.c66.symm.trans e)) et),
      ?_,l.stable.trans (.of_pres fr),h₀.trans st,out⟩
    have ha : (false,q.b₀ i) ∈ anchors q := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    simp [price,maskedCharge,leftCalls,rightCalls,ha,Exchange.ticks,length]
    omega
  | @right j e u codec onFlag he f ready =>
    obtain ⟨t,et,fr,st,out⟩ := Exchange.right (codec:=codec)
      net.prices net.right net.grid₁ he cap hi (f.opened l clock)
      (fun i => (ready i).keep h₀)
    refine ⟨_,t,.seq (block_exec _ _) (.yes (fun e => onFlag (l.c66.symm.trans e)) et),
      ?_,l.stable.trans (.of_pres fr),h₀.trans st,out⟩
    simp [price,maskedCharge,rightCalls,Exchange.ticks,length]
    omega

end WMI.GX.Net.Physical.Book.Desc
