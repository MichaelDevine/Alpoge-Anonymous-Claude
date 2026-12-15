import Proofs.ArtinGalois.ArtinGaloisNs2210TensorLiouvilleEq
import Proofs.PolynomialRings.ArtinGaloisNs2210CoreArithmeticLt

set_option autoImplicit false
namespace PureShimuraBounds.K.ArtinGaloisNs2210
open Polynomial Module IntermediateField Matrix

theorem prod_mem_of_submodule_lem_12 (norm_le_lem_130 : IsNormAbsNeZeroPred) {R : ℕ} (matrix_linear_mem_of_mvpoly_poly_lem_134 : 4 ≤ R) : ∃ (M : ℕ) (c : ℂ → ℕ → ℤ), ConvexMeasureSitesNs R 143 M ∧ (∀ z, PolynomialRingsNs410 R z → ∀ m, |c z m| ≤ M) ∧
    ∀ (σ : Type) [Fintype σ] (l : σ → ℂ) (x : σ → ℚ), (∀ i, PolynomialRingsNs410 R (l i)) →
      (l ⬝ᵥ (fun i => (x i : ℂ)) = 0 ↔ ∀ m, ∑ i, c (l i) m * x i = 0) := by
  obtain ⟨-, -, _, ζ, M, Δ, m, core_arithmetic_eq_of_matrix_lem_184, top, -, -, CoreArithmeticNs646, -, -, co⟩ := matrix_linear_prop_of_matrix_lem norm_le_lem_130 matrix_linear_mem_of_mvpoly_poly_lem_134 (poly_abs_le_lem_6 R).toFinset fun z => (poly_abs_le_lem_6 R).mem_toFinset.1
  choose! q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 c c1 c2 using fun z (h : PolynomialRingsNs410 R z) => co z ((poly_abs_le_lem_6 R).mem_toFinset.2 h)
  refine ⟨M, c, m, c1, fun σ _ l x h => ?_⟩
  have e : aeval (ζ : ℂ) (∑ i, x i • q (l i)) = R.factorial * l ⬝ᵥ fun i => (x i : ℂ) := by
    rw [map_sum, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, core_arithmetic_exists_lem_182 _ (h i), Rat.smul_def]; ring
  have f : ∀ m, ∑ i, c (l i) m * x i = Δ * (∑ i, x i • q (l i)).coeff m := fun m => by
    rw [finset_sum_coeff, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← c2 _ (h i), coeff_smul, smul_eq_mul]; ring
  have g := mem_degreeLT.1 (Submodule.sum_mem _ (t := Finset.univ) fun i _ => Submodule.smul_mem _ (x i) (mem_degreeLT.2 (witt_subspace_eq_lem_336 _ (h i))))
  simp only [f]
  generalize ∑ i, x i • q (l i) = Q at e g
  refine ⟨fun z m => ?_, fun z => ?_⟩
  · rw [show Q = 0 from by_contra fun CoreArithmeticNs3418 => g.not_ge ?_, coeff_zero, mul_zero]
    rw [← (Field.primitive_element_iff_minpoly_natDegree_eq ℚ ζ).1 top, ← degree_eq_natDegree (minpoly.ne_zero core_arithmetic_eq_of_matrix_lem_184.tower_top)]
    exact minpoly.degree_le_of_ne_zero ℚ ζ CoreArithmeticNs3418 (Subtype.ext ((aeval_algHom_apply (IntermediateField.val _) ζ Q).symm.trans
      (e.trans (by rw [z, mul_zero]; rfl))))
  · rw [show Q = 0 from Polynomial.ext fun m => (mul_eq_zero.1 (z m)).resolve_left (Int.cast_ne_zero.2 CoreArithmeticNs646), map_zero] at e
    exact (mul_eq_zero.1 e.symm).resolve_left (Nat.cast_ne_zero.2 R.factorial_ne_zero)

theorem artin_galois_le_lem_2286 (norm_le_lem_130 : IsNormAbsNeZeroPred) : CardStruct10 := by
  intro σ _ R 𝓛 matrix_linear_mem_of_mvpoly_poly_lem_134 n h
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : 65536 ≤ R := matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨M, c, m, c1, e⟩ := prod_mem_of_submodule_lem_12 norm_le_lem_130 (R := R) (by omega)
  have r : ConvexMeasureSitesNs R 0 R := ⟨by omega, le_rfl⟩
  have t : ConvexMeasureSitesNs R 0 2 := r.convexMeasureDef_16 (by omega)
  refine polynomial_rings_ne_zero_of_matrix_abs_lem {v | ∃ l ∈ 𝓛, ∃ k, v = fun i => c (l i) k} (M := M) ?_ (by omega) n
    ((r.mul (r.mul (((t.mul (r.mul m)).add (t.convexMeasureDef_16 one_le_two)).pow (t.pow r)))).fin (by omega)) _ fun x =>
    ⟨?_, fun k l a => (e σ l x fun i => h l a (i, ())).2 fun j => k _ ⟨l, a, j, rfl⟩⟩
  · rintro _ ⟨l, a, k, rfl⟩ i
    exact c1 _ (h l a (i, ())) k
  · rintro k _ ⟨l, a, j, rfl⟩
    exact (e σ l x fun i => h l a (i, ())).1 (k l a) j

end PureShimuraBounds.K.ArtinGaloisNs2210
