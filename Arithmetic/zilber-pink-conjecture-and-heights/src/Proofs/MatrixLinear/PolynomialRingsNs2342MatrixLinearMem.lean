import Proofs.MatrixLinear.PolynomialRingsNs2342ZetaLseriesEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270.PolynomialRingsNs2342
open Matrix Complex BinaryPolynomial PureShimura.L
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 artinGaloisDef_132 matrixMatrixDef_250 absDef_314)
open Lie (matrix_linear_le_of_matrix_lem_2)

variable {D : PolynomialRingsNs280} {g g' : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} {τ : ArtinGaloisNs1088 g} {i : AbelianHeightsNs14 g ℚ}

theorem matrix_linear_mem_lem_168 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (h : CoreArithmeticNs1252 y U ρ τ i) : artinGaloisDef_132 τ ∈ Algebra.adjoin ℝ (matrix_linear_prop_lem_860 ℝ '' insert i (ρ '' U)) := by
  obtain ⟨a, a1, a2⟩ := (core_arithmetic_le_lem_6338 D U y h.re.1.1).2.2.1
  refine Algebra.adjoin_le ?_ (h.artinGaloisDef_132 a a1 a2)
  rintro _ (rfl | rfl)
  · exact matrix_linear_mem_lem_2612 a a1
  · exact Algebra.subset_adjoin ⟨_, .inl rfl, rfl⟩

theorem matrix_linear_eq_lem_9070 (l1 : MatrixLinearNs2372.coefficientNorm) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) : IsMatrixLinearEqPred1190 := fun D g => ⟨0, fun y U ρ τ i h => by
  have t := h.re.2.1
  have p := ((l1 g).1 _ t).2.2.1
  have artinGaloisDef_92 : ∀ b ∈ MatrixLinearNs1248 U ρ i, matrix_linear_prop_lem_860 ℝ b * artinGaloisDef_132 τ = artinGaloisDef_132 τ * matrix_linear_prop_lem_860 ℝ b ∧ matrix_linear_le_lem_12 b ∈ MatrixLinearNs1248 U ρ i := fun b m =>
    ⟨(linear_recurrence_eq_of_matrix_lem_16 (matrix_linear_mem_lem_168 core_arithmetic_le_lem_6338 h) (by rintro _ ⟨c, n, rfl⟩; rw [← map_mul, ← map_mul, m c n])).symm, fun c n => by
      have := matrix_linear_eq_lem_2252 (m c n).symm (abs_mem_lem_380 h c n) (abs_mem_lem_380 h c n)
      rw [mul_neg, neg_mul, neg_inj] at this
      exact this.symm⟩
  refine ⟨?_, core_arithmetic_eq_lem_8622 p fun b m => ⟨_, Algebra.subset_adjoin ⟨_, (artinGaloisDef_92 b m).2, matrix_mem_lem_208 ℝ b⟩, matrix_linear_eq_lem_5886 l1 t t (artinGaloisDef_92 b m).1⟩, artinGaloisDef_92,
    fun m l _ m0 => le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)⟩
  · obtain ⟨π, a, b, c⟩ := matrix_mem_of_submodule_lem (A := (CoreArithmeticNs742 U ρ i).toSubmodule) (core_arithmetic_eq_lem_8622 p fun x m => by
      obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := submodule_iff_lem_146 (Q := matrixMatrixDef_250 τ) (s := matrix_linear_prop_lem_860 ℝ '' insert i (ρ '' U)) (by
        rintro _ ⟨c, n, rfl⟩
        rcases n with rfl | ⟨x, a, rfl⟩
        · refine ⟨_, ?_, matrix_linear_eq_lem_5886 l1 t t (artinGaloisDef_92 _ (abs_mem_lem_206 h)).1⟩
          rw [← matrix_mem_lem_208, abs_mem_lem_380 h _ (.inl rfl), map_neg]
          exact neg_mem (Algebra.subset_adjoin ⟨_, .inl rfl, rfl⟩)
        · have := (matrix_linear_mem_lem_1112 l1 D g U ρ y τ h.re _ (submodule_iff_lem_144 a)).1
          rw [matrix_linear_eq_lem_9902, ← mul_neg] at this
          exact ⟨_, neg_mem (matrix_linear_mem_lem_2612 _ (submodule_ne_zero_lem_10 h.re.1.1 _ (submodule_iff_lem_144 a))), this⟩)
        (matrix_linear_mem_of_matrix_lem_52 (fun x m => Algebra.subset_adjoin (Set.mem_image_of_mem _ m)) m)
      exact ⟨z, ideal_eventually_lem matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩)
    exact ⟨_, _, linear_recurrence_eq_of_submodule_matrix_lem π a b c⟩
  · rintro _ (rfl | ⟨x, a, rfl⟩)
    · exact Algebra.subset_adjoin ⟨_, Algebra.subset_adjoin (.inl rfl), rfl⟩
    · exact Subalgebra.smul_mem _ (ideal_eventually_lem (matrix_linear_mem_lem_2612 x a.1)) _
  · rintro _ ⟨a, n, rfl⟩
    refine matrix_linear_mem_of_matrix_lem_52 ?_ n
    rintro _ (rfl | ⟨x, a, rfl⟩)
    · exact Algebra.subset_adjoin (.inl rfl)
    · obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
      have d0 : ((d : ℤ) : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero d)
      have k : (m : ℚ_[l]) • coreArithmeticDef_1672 ρ ℚ_[l] (fun j => ((((d : ℤ) : ℚ) • x) j : ℚ_[l])) ∈ PolynomialRingsNs1066 U ρ i m l :=
        .inr ⟨_, ⟨submodule_mem_lem_210 (U.smul_mem _ a), fun j => by
          obtain ⟨z, e⟩ := e j
          have : (((d : ℤ) : ℚ) • x) j = (z : ℚ) := by simpa using e.symm
          simp only [this, Rat.cast_intCast]
          exact intCast_mem _ z⟩, rfl⟩
      have k := Subalgebra.smul_mem _ (Algebra.subset_adjoin (R := ℚ_[l]) k) ((m : ℚ_[l]) * (d : ℤ))⁻¹
      rw [matrix_eq_lem_1150, map_smul, show (((d : ℤ) : ℚ) • ρ x).map Rat.cast = _ from matrix_iff_lem_102 (K := ℚ_[l]) _ _, smul_smul, smul_smul,
        Rat.cast_intCast, mul_assoc, inv_mul_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.2 m0.ne') d0), one_smul] at k
      exact k⟩

end PureShimura.MatrixLinearNs1270.PolynomialRingsNs2342
