import WMI.RankOne

/-! Reuse the existing checked rank-one scan at the common program
width. Keeping this companion separate avoids rebuilding all users of
the older stand-alone rank-one program. The private-name aliases here
are confined to the proof; the public theorem mentions only the
existing input, instruction and correctness interfaces. -/

namespace WMI.RankOne.AtWidth
open Lean WMI.RAM WMI.Contract WMI.RankOne
variable {F : Type} [Field F] {q b n : Nat}

local macro "rankOneCore%" n:ident : term =>
  pure (mkIdent (((`_private.WMI.RankOne).num 0).append ((`WMI.RankOne).append n.getId)))

theorem exec_at (e : F ≃ Fin q) (a : Problem F 1 n) (d : Nat)
    (hw : ∀ j, (a.weight j).natAbs ≤ (n+2)^d)
    (hq : q ≤ 2^b) (hcap : (n+2)^(d+4) < 2^b) :
    ∃ (t : State b) (k : ℕ) (p : Option (Fin 1 → Fin n)),
      Exec (scan (e 0).val) (initial (inputWords e a)) k t ∧
      output b 1 n t p ∧ a.correct p ∧ k ≤ 32*n + 8 := by
  have h : (rankOneCore% Fits) e a b := (rankOneCore% scale_fit) hw hq hcap
  have v : (rankOneCore% Wins) a 0 none := by
    constructor
    · intro _ he; contradiction
    · intro _ he; omega
  obtain ⟨t,p,cost,hs,hb,hc,hv⟩ := (rankOneCore% sweep) h n 0 (by omega) ((rankOneCore% start) h) v
  have prog : Exec (scan (e 0).val) (initial (b:=b) (inputWords e a)) _ _ :=
    (block_exec (init (e 0).val) _).seq (hs.seq (block_exec finish _))
  refine ⟨_,_,_,prog,(rankOneCore% final_output) h hc,(rankOneCore% wins_correct) hv,?_⟩
  change 5+(cost+2) ≤ _
  omega

end WMI.RankOne.AtWidth

