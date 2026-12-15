import Proofs.CoreArithmetic.CoreArithmeticNs2402PolynomialRingsMvpoly
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs3068
import Proofs.CoreArithmetic.CoreArithmeticNs2402CoreArithmeticIdeal
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
open Matrix
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l p N M : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : CoreArithmeticNs1920 n A} {Z : IsPolynomialRingsEqPred490 n A} {φ : A →+* A}
namespace ArtinGaloisNs636
variable (E : ArtinGaloisNs636 H μ A)
include E
end ArtinGaloisNs636
theorem core_arithmetic_eq_lem_19324 (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) : IsCoreArithmeticIffPred88 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2020.up ( core_arithmetic_prop_of_ideal_prime_lem_4 fun p n _ H μ Λ _ hp _ E A _ φ N G G' γ P a => by
  have E := E A _ P.2 (Ideal.mem_span_singleton_self _)
  refine ⟨E.core_arithmetic_eq_lem_3572 a, fun k _ h => ⟨linear_recurrence_eq_of_det_lem_2 h (det_eq_lem_190 P.1 a.up), (matrix_linear_le_lem_816 · h)⟩, ?_⟩
  rintro m ψ _ val_fld_2232 _ w ⟨g₀, α, α', β, β', rfl, h, e1, e2, rfl, matrix_linear_eq_lem_9940, rfl⟩
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at h
  obtain ⟨⟨a1, matrix_linear_le_lem_2040⟩, ⟨a2, polynomial_rings_le_lem_1078⟩, ⟨a3, core_arithmetic_le_lem_1400⟩, polynomial_rings_le_lem_1128, core_arithmetic_le_lem_2942⟩ := h
  obtain ⟨⟨g, b, e⟩, g', b', rfl⟩ := a.wn
  obtain rfl := matrix_eq_lem_2368 P.1 e
  have o : ∀ M : CoreArithmeticNs1920 n A, (M.map MvPowerSeries.C).map (MvPowerSeries.constantCoeff : MatrixLinearNs1250 m A →+* A) = M := fun M => rfl
  have matrix_linear_eq_lem_662 := wittSubspaceDef_846 a.polynomialRingsDef_124 MvPowerSeries.C (RingHom.ext w.2.2.2)
  have matrix_linear_eq_lem_8308 := congrArg (·.map ψ) e2
  have core_arithmetic_eq_lem_18972 := congrArg (·.map MvPowerSeries.constantCoeff) matrix_linear_eq_lem_9940
  simp only [ConvexMeasureCellNs6, Matrix.map_mul, linear_recurrence_eq_lem_474, o, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_2942, mul_one] at matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308 core_arithmetic_eq_lem_18972
  refine ⟨⟨⟨⟨_, linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_872 (polynomial_rings_prop_lem_392 a3 ψ)) (polynomial_rings_prop_lem_392 b _)) a1, rfl⟩, _, linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_954 (polynomial_rings_prop_lem_392 b' MvPowerSeries.C) a2) (linear_recurrence_eq_lem_872 polynomial_rings_le_lem_1128), ?_⟩,
    by simpa using schemes_curves_eq_lem_1120 (core_arithmetic_eq_lem_7518 (p := p) polynomial_rings_le_lem_1128) (core_arithmetic_eq_lem_1586 a.up _), ?_⟩, ?_, core_arithmetic_eq_lem_18972, by rw [Matrix.map_mul, core_arithmetic_le_lem_2942, o, one_mul]⟩
  · rw [← mul_assoc, ← mul_assoc, ← matrix_linear_eq_lem_9940, mul_nonsing_inv_cancel_right _ _ (det_eq_of_matrix_lem_126 polynomial_rings_le_lem_1128)]
  · rw [ConvexMeasureCellNs6, ← mul_assoc, matrix_linear_eq_lem_9940, mul_assoc, e1, ← mul_assoc, matrix_linear_eq_lem_662, Matrix.map_mul, ← mul_assoc _ (coeffDef_30 p H μ _) (_ * α), mul_assoc (β'.map ψ),
      matrix_linear_eq_lem_8308, mul_assoc _ (β.map ψ), mul_assoc (β.map ψ)⁻¹, mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 a3 ψ))]
    simp only [mul_assoc]
  · have : (β.map ψ).map MvPowerSeries.constantCoeff = 1 := by
      rw [← Matrix.map_one φ (map_zero φ) (map_one φ), ← core_arithmetic_le_lem_1400]
      exact Matrix.ext fun i j => DFunLike.congr_fun (core_arithmetic_eq_lem_1262 mvpolyPolyIdealDef_138 hp w) _
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, linear_recurrence_eq_lem_474, sum_iff_lem_76 (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 a3 ψ)), this, inv_one, one_mul, o, matrix_linear_le_lem_2040, mul_one])
theorem core_arithmetic_eq_lem_16218 : IsCoreArithmeticExistsPred72 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2020.up ( core_arithmetic_prop_of_ideal_prime_lem_4 fun p n _ H μ Λ _ _ _ E B _ φ N G G' Γ P l r a u u' => by
  have E := E B _ P.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨k, g, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, g1, g2, c⟩ := E.expDef_2 P φ a.wn.1 u
  obtain ⟨k', g', k1', matrix_linear_eq_lem_1882, matrix_linear_exists_lem_712, h_eq_hyp_9582, c'⟩ := E.expDef_2 P φ a.wn.2 u'
  have b : Pair p H μ Λ φ N _ _ (k' * Γ * k⁻¹) := ⟨⟨⟨g, g1, rfl⟩, g', matrix_linear_exists_lem_712, rfl⟩, core_arithmetic_eq_lem_4844 k1' a.up (linear_recurrence_eq_lem_872 linear_recurrence_eq_lem_486),
    matrix_det_eq_zero_lem_2 (matrix_eq_lem_2070 c (det_eq_of_matrix_lem_126 linear_recurrence_eq_lem_486)) (matrix_det_eq_zero_lem_2 a.polynomialRingsDef_124 c')⟩
  have e0 : abelianHeightsDef_598 φ (coeffDef_30 p H μ B * g) (k' * Γ * k⁻¹) N * k = k'.map (φ ^ N : B →+* B) * abelianHeightsDef_598 φ G Γ N := by
    rw [abelianHeightsDef_598, abelianHeightsDef_598, mul_assoc, matrix_abs_eq_lem_48 c, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (det_eq_of_matrix_lem_126 linear_recurrence_eq_lem_486),
      Matrix.map_mul, mul_assoc]
  generalize k' * Γ * k⁻¹ = Δ at b e0
  obtain ⟨V, v, hV⟩ : ∃ V, AbelianHeightsNs112 H μ Λ V ∧ Δ *ᵥ E.h = (p : B) ^ N • E.h + V :=
    ⟨_, E.core_arithmetic_eq_lem_24080 P.1 b.up (E.sum_le_lem_4 P matrix_linear_exists_lem_712 g2 h_eq_hyp_9582 b.polynomialRingsDef_124 (det_eq_of_matrix_lem_126 g1)), (add_sub_cancel _ _).symm⟩
  obtain ⟨Y, -, y⟩ := E.matrix_linear_eq_lem_192 P.1 g1 g2
  obtain ⟨Y', -, y'⟩ := E.matrix_linear_eq_lem_192 P.1 matrix_linear_exists_lem_712 h_eq_hyp_9582
  have e := congrArg (· *ᵥ E.h) b.polynomialRingsDef_124
  have y := y 1 0 fun _ e => (e rfl).elim
  have hφ : Δ.map φ *ᵥ E.h = (p : B) ^ N • E.h + φ ∘ V := by
    rw [← E.abs_eq_zero_lem_232 φ E, linear_recurrence_eq_lem_50, hV]; ext i; simp
  rw [one_smul, add_zero] at y
  simp only [← mulVec_mulVec E.h (_ * g'), ← mulVec_mulVec E.h (Δ.map φ)] at e
  rw [hV, y' _ _ v, y, mulVec_add, mulVec_smul, mulVec_smul, hφ] at e
  choose W hW using fun i => zmodZmodDef l r (a := V i) ⟨((p : B) ^ N • Y' + g' *ᵥ V) i - (Δ.map φ *ᵥ ((1 : B) • Y + g *ᵥ 0)) i, P.1.left (by
    have := congrFun e i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this ⊢
    linear_combination -this)⟩
  have it : ∀ j ≤ N, ∃ X, AbelianHeightsNs112 H μ Λ X ∧ IsAbsPropPred12 φ (coeffDef_30 p H μ B * g') j *ᵥ Δ *ᵥ E.h = (p : B) ^ (N + j) • E.h + (p : B) ^ (2 * j + 1) • X :=
    fun j => by
    induction j with
    | zero => exact fun _ => ⟨W, fun i z => v i fun q => z (P.1.left.mul_left_eq_zero_iff.1 ((hW i).symm.trans q)), by
        rw [IsAbsPropPred12, one_mulVec, hV, show V = (p : B) • W from funext hW]; simp⟩
    | succ j ih =>
      intro h
      obtain ⟨X, x, e⟩ := ih (by omega)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨Y, core_arithmetic_le_lem_1694, y⟩ := E.matrix_linear_eq_lem_192 P.1 (polynomial_rings_prop_lem_392 matrix_linear_exists_lem_712 (φ ^ j)) (IsCoreArithmeticEqPred1214 h_eq_hyp_9582 _)
      refine ⟨_, LinearRecurrenceNs128.add (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) (LinearRecurrenceNs128.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) core_arithmetic_le_lem_1694 ((p : B) ^ d)) (E.core_arithmetic_le_lem_1584 (polynomial_rings_prop_lem_392 matrix_linear_exists_lem_712 (φ ^ j)) (IsCoreArithmeticEqPred1214 h_eq_hyp_9582 _) x), ?_⟩
      rw [matrix_abs_eq_lem_30, ← mulVec_mulVec, e, Matrix.map_mul, linear_recurrence_eq_lem_474, y _ _ (LinearRecurrenceNs128.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x _), mulVec_smul]
      module
  obtain ⟨X, x, e⟩ := it N le_rfl
  have x' := LinearRecurrenceNs128.mvpoly_poly_eq_lem_14 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x
  have x'' := LinearRecurrenceNs128.smul x' (p : B)
  rw [mulVec_mulVec, matrix_abs_eq_lem_48 b.polynomialRingsDef_124, ← abelianHeightsDef_598] at e
  have U := (schemes_curves_eq_lem_1120 (core_arithmetic_eq_lem_7518 (E.linear_recurrence_eq_lem_116 x'')) (E.core_arithmetic_eq_lem_3572 b).up).1 E.h
  rw [← mulVec_mulVec, e, mulVec_add, mulVec_smul, mulVec_smul, E.linear_recurrence_eq_lem_610 x'', E.combinatorics_graph_eq_lem_158 x'' x,
    show _ • (E.h + _) + _ = (p : B) ^ (0 + 2 * N) • E.h by module, L.matrix_linear_eq_zero_lem_1314, smul_mul_assoc, E.linear_recurrence_eq_lem_392] at U
  refine E.left P.1 (matrix_linear_eq_lem_128 P) (polynomial_rings_prop_lem_392 k1' (φ ^ N)) (IsCoreArithmeticEqPred1214 matrix_linear_eq_lem_1882 _) x' ?_
  rw [← e0, ← mul_assoc]
  refine matrix_linear_le_lem_816 (fun i j h => ?_) linear_recurrence_eq_lem_500
  have := congrFun₂ (matrix_eq_lem_2352 (P.1.pow _) U) i j
  obtain ⟨a1, a2⟩ := abs_le.1 (E.w i)
  obtain ⟨a3, polynomial_rings_le_lem_1128⟩ := abs_le.1 (E.w j)
  rw [PolynomialRingsNs1498, mul_diagonal, diagonal_mul] at this
  generalize (ex H _ * abelianHeightsDef_598 φ _ Δ N : CoreArithmeticNs1920 n B) i j = z at *
  generalize H.wt i ⬝ᵥ μ = s at *
  generalize H.wt j ⬝ᵥ μ = t at *
  have t2 := E.IsCoreArithmeticEqPred2
  interval_cases s <;> interval_cases t <;> push_cast at this <;>
    first | linear_combination this | linear_combination Ring.inverse 2 * this - z * t2)
end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402
