module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleGenConvexMeasureGenPart2
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs12Part3
import Proofs.MatrixLinear.MatrixLinearNs1682MvpolyPolySuppPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

structure ConvexMeasureNs2012 (R : Type) [CommRing R] (T : Type) [Preorder T] where
  rk : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → T) → (ι → T) → Matrix κ ι R → ℝ≥0
  artin_galois_iff_lem_94 : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → T) (a : ι → T), rk b a 0 = 0
  polynomial_rings_eq_lem_7218 : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (c : μ → T) (b : κ → T) (a : ι → T)
    (s : Matrix μ κ R) (t : Matrix κ ι R), (∀ m k, s m k ≠ 0 → b k ≤ c m) →
    (∀ k i, t k i ≠ 0 → a i ≤ b k) →
    rk c a (s * t) ≤ rk c b s ∧ rk c a (s * t) ≤ rk b a t
  prop_fld_896 : ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (b : κ → T)
    (b' : κ' → T)
    (a : ι → T) (a' : ι' → T) (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (w : Matrix κ ι' R),
    (∀ k i, t k i ≠ 0 → a i ≤ b k) → (∀ k i, t' k i ≠ 0 → a' i ≤ b' k) →
    (∀ k i, w k i ≠ 0 → a' i ≤ b k) →
    rk (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 0 t') = rk b a t + rk b' a' t' ∧
    rk b a t + rk b' a' t' ≤ rk (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t w 0 t')
private def ConvexMeasureNs2012.convexMeasureDef_868 {R T : Type} [CommRing R] [Preorder T] [OrderTop T]
    (r : ConvexMeasureNs2012 R T) :
    MatrixLinearNs1682.CoreArithmeticNs3684 R T where
  N a t := r.rk (fun _ => ⊤) a t
  zero a := by rw [r.artin_galois_iff_lem_94, NNReal.coe_zero]
  row a s t := (r.polynomial_rings_eq_lem_7218 _ (fun _ => ⊤) a s t (fun _ _ _ => le_top) fun _ _ _ => le_top).2
  col b a s t h := (r.polynomial_rings_eq_lem_7218 _ b a s t (fun _ _ _ => le_top) h).1
  diag a a' t t' := by
    have h := (r.prop_fld_896 (fun _ => ⊤) (fun _ => ⊤) a a' t t'
      0 (fun _ _ _ => le_top) (fun _ _ _ => le_top)
      fun _ _ _ => le_top).1
    rw [Sum.elim_lam_const_lam_const] at h
    exact_mod_cast h.le
  det_eq_lem_342 a a' t t' w := by
    have h := (r.prop_fld_896 (fun _ => ⊤) (fun _ => ⊤) a a' t t'
      w (fun _ _ _ => le_top) (fun _ _ _ => le_top)
      fun _ _ _ => le_top).2
    rw [Sum.elim_lam_const_lam_const] at h
    exact_mod_cast h
theorem ConvexMeasureNs2012.tendsto_surj_exists_lem {R T : Type} [CommRing R] [Preorder T] [OrderTop T]
    (r : ConvexMeasureNs2012 R T) :
    ∃ (M : ConvexMeasureNs826.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
        ConvexMeasureNs826.matrixLinearDef_900 (M := M) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun k => t k i) (U (a i))) = r.rk (fun _ => ⊤) a t :=
  r.convexMeasureDef_868.tendsto_surj_exists_lem
end PlacedTensorLiouville
