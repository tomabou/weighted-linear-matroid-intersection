import WMI.PivotCrossFinish

/-! # Commutation needed to maintain one priority layout throughout a Step -/
namespace WMI.PivotCache.CrossBlock
open WMI.PivotCache
variable {F : Type} [Field F] {r n : ℕ} (P : Fin n ≃ Fin n) (C : Cache F r n)

def permute : Cache F r n := pull id (fun j => some (P j)) C

@[simp] theorem permute_base (i : Fin r) (j : Fin n) :
    (permute P C).base i j=C.base i (P j) := rfl

@[simp] theorem permute_length :
    (permute P C).history.length=C.history.length := pull_length _ _

@[simp] theorem permute_eval (i : Fin r) (j : Fin n) :
    (permute P C).eval i j=C.eval i (P j) := pull_eval id (fun j => some (P j)) i j

def relabel (o : Outer F r n) : Outer F r n :=
  ⟨o.u,fun j => o.v (P j)⟩

theorem permute_push (o : Outer F r n) :
    permute P (C.push o) = (permute P C).push (relabel P o) := by
  simp only [permute,Cache.push,pull,List.map_append,List.map_cons,List.map_nil]
  rfl

theorem relabel_prepare (i : Fin r) (j : Fin n) :
    relabel P (C.prepare i (P j)) = (permute P C).prepare i j := by
  unfold relabel Cache.prepare
  simp only [permute_eval]

theorem permute_pivot (i : Fin r) (j : Fin n) :
    permute P (C.push (C.prepare i (P j))) =
      (permute P C).push ((permute P C).prepare i j) := by
  rw [permute_push,relabel_prepare]

theorem permute_flush :
    permute P C.flush=(permute P C).flush := by
  have hb : (permute P C.flush).base = ((permute P C).flush).base := by
    ext i j
    rw [permute_base]
    change (C.base + C.left*C.right) i (P j) =
      ((permute P C).base+(permute P C).left*(permute P C).right) i j
    rw [← C.product,← (permute P C).product,permute_eval]
  have hd : (permute P C.flush).history=((permute P C).flush).history := rfl
  cases h : permute P C.flush with
  | mk a as =>
    cases h' : (permute P C).flush with
    | mk b bs =>
      rw [h,h'] at hb hd
      simp only [Cache.mk.injEq]
      exact ⟨hb,hd⟩

end WMI.PivotCache.CrossBlock

