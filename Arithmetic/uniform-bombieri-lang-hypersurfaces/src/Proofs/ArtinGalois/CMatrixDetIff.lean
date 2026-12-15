import Proofs.PolynomialRings.PolynomialRingsNs2042MatrixLinearNs24
import Proofs.ArtinGalois.UniformBoundsSubmodule248

set_option autoImplicit false
namespace UniformPoints2.CoreArithmeticNs1960.C
open IntermediateField UniformBounds UniformPoints2.PolynomialRingsNs2042 Set

theorem matrix_det_val_iff_lem (matrix_linear_mem_of_mvpoly_poly_lem_134 : UniformBounds.IsFinrankExistsPred134) (h : ConvexMeasureNs564) : IsAbsExistsPred164 := by
  intro n k K _ _ _ _ z D fg polynomial_rings_eq_lem_2166 tb du gt m hm
  have e : ∀ m g, MatrixLinearNs24 D (fun _ => 1) m g ↔ ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
      ∃ u : Fin n → O, O.valuation g ≤ O.valuation (Matrix.of fun i j => D i (u j)).det ^ m := fun m g => forall₃_congr fun O _ _ => by
    simp only [ceilDiv_one, Nat.sub_self, pow_zero, mul_one]
    exact ⟨fun p => (IsDiscreteValuationRing.exists_irreducible O).elim p, fun p _ _ => p⟩
  have e' : ∀ g, GT.Regular2 D m g ↔ MatrixLinearNs24 D (fun _ => 1) m g := fun g => Iff.trans (forall₃_congr fun O _ _ => exists_comm.trans (exists_congr fun u => by
    rw [← map_pow, O.valuation_le_iff]
    exact exists_congr fun _ => eq_comm)) (e m g).symm
  simp only [e']
  obtain ⟨l, -, g, matrixLinearDef_936, q⟩ := (matrix_linear_mem_of_mvpoly_poly_lem_134 k K fg (Fin n) z D ⟨fg, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ _ z).1 gt
  have s : ∀ a, (∀ O : ValuationSubring K, O.valuation a ≤ ht z O) → MatrixLinearNs24 D (fun _ => 1) l (a * g) := fun a p => (e l _).2 fun O d c => by
    obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := (q O ⟨d, c⟩).smul (γ' := 1) (mul_inv_le_one_of_le₀ (p O) zero_le)
    exact ⟨fun i => ⟨u i, u1 i⟩, core_arithmetic_eq_lem_20322.trans_eq (one_mul _)⟩
  refine h n k K z D fg polynomial_rings_eq_lem_2166 tb du (fun _ => 1) ∅ (fun _ _ => rfl) ⟨l, ⟨fun a => (tb.isAlgebraic.1 a).tower_top_of_subalgebra_le (B := (polynomial_rings_eq_lem_4130 D (fun _ => 1) l).toSubalgebra)
    (Algebra.adjoin_le (range_subset_iff.2 fun i => subset_adjoin _ _ ⟨_, _, s _ (val_le_lem_190 z · i), s 1 fun O => (map_one _).trans_le (artin_galois_le_lem_100 z O), ?_⟩))⟩⟩ m hm
  rw [one_mul, mul_div_cancel_right₀ _ matrixLinearDef_936]

end UniformPoints2.CoreArithmeticNs1960.C
