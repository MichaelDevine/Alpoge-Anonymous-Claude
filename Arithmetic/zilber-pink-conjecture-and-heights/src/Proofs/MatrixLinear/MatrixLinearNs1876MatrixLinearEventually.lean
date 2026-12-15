import Proofs.ArtinGalois.MatrixLinearNs1876CoeffDegSum
import Proofs.ArtinGalois.MatrixLinearNs1876Sum210
import Proofs.MatrixLinear.MatrixLinearNs1450PolynomialRings2
import Proofs.MatrixLinear.ArtinGaloisNs1886MatrixLinearEq
import Proofs.ArtinGalois.TMatrixLinearNs1132
import Proofs.CombinatoricsGraph.BAbsIff140
import Proofs.MatrixLinear.BMvpolyPolyCoeff

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1876
open PureShimura Matrix MatrixLinearNs642.B PureShimura.L
open MatrixLinearNs2372 (AbelianHeightsNs14 artinGaloisDef_1040 combinatoricsGraphDef_32 toR matrixMatrixDef_80)
attribute [local irreducible] PureShimuraBounds.A
variable {ι : Type} [Fintype ι] {a b : ℕ}
theorem matrix_linear_eventually_of_submodule_lem {f : ι → ℤ} (h : ∀ i, |f i| ≤ a) : |∑ i, f i| ≤ (Fintype.card ι * a : ℕ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans_eq (by simp))
theorem matrix_card_abs_le_lem {x y : ℤ} (h : |x| ≤ a) (k : |y| ≤ b) : |x * y| ≤ (a * b : ℕ) :=
  (abs_mul _ _).trans_le ((mul_le_mul h k (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (Nat.cast_mul a b).symm)
theorem card_abs_le_of_matrix_lem_16 {M N : Matrix ι ι ℤ} (h : ∀ i j, |M i j| ≤ a) (k : ∀ i j, |N i j| ≤ b) (i j) :
    |(M * N) i j| ≤ (Fintype.card ι * (a * b) : ℕ) := matrix_linear_eventually_of_submodule_lem fun l => matrix_card_abs_le_lem (h i l) (k l j)
theorem abs_le_lem_434 {q : ℚ} (h : AbelianHeightsNs252 a q) : ∃ m : ℤ, (m : ℚ) = a.factorial * q ∧ |m| ≤ (a.factorial * a : ℕ) := by
  obtain ⟨e, he⟩ := Nat.dvd_factorial q.den_pos h.2
  exact ⟨e * q.num, by rw [he]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm], matrix_card_abs_le_lem ((Nat.abs_cast e).trans_le
    (Nat.cast_le.2 (he ▸ Nat.le_mul_of_pos_left e q.den_pos))) ((Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 h.1))⟩

theorem val (card_le_lem_176 : IsCoreArithmeticLePred84) : IsFinrankLogAbsExistsPred := by
  rintro D g m c R ⟨abs_lt_lem_418, ⟨nR, -⟩, -⟩ ⟨matrixDef_32, -, h1, h2⟩ τ mvpoly_poly_le_of_submodule_lem y ⟨⟨hy, cm⟩, al⟩
  replace abs_lt_lem_418 : ContainsSpecialLinear R := abs_lt_lem_418
  choose K linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using fun i p q => abs_le_lem_434 (h1 i p q)
  choose Z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 using fun i p q => abs_le_lem_434 (h2 i p q)
  have linear_recurrence_eq_lem_96 : (R.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
  have : R ≤ R := le_rfl
  have : A 9 R ≤ A 9 R := le_rfl
  have : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le nR
  have : Fintype.card (artinGaloisDef_1040 g) ≤ A 1 R := by rw [Fintype.card_sum, Fintype.card_fin]; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
  let U : Set (AbelianHeightsNs14 g ℤ) := {M | (∃ x ∈ D.submoduleDef_14 y, ∃ w, combinatoricsGraphDef_32 M = contDef_18 ℚ c x + submoduleZmodSubmoduleDef ℚ c w) ∧ ∀ p q, |M p q| ≤ A 12 R}
  have polynomialRingsDef_124 : ∀ M ∈ U, ∀ M' ∈ U, M * M' = M' * M := by
    rintro M ⟨⟨x, u, w, e⟩, -⟩ M' ⟨⟨x', u', w', e'⟩, -⟩
    refine MatrixLinearNs2372.MatrixLinearNs1854.T.core_arithmetic_exists_lem_626 ?_
    rw [MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_eq_lem_772, MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_eq_lem_772, e, e']
    exact (Commute.add_left (Commute.add_right (sub_eq_zero.1 ((matrix_linear_eq_lem_8188 c x x').symm.trans (by
      rw [matrix_linear_iff_lem_1120.1 (MatrixLinearNs806.ArtinGaloisNs1886.submodule_exists_lem_18.1 cm u') x u, map_zero]))) (matrix_eq_lem_1214 c w' x).symm) ((matrix_eq_lem_1214 c w x').add_right (matrix_eq_lem_2148 c w w'))).eq
  have sp : MatrixLinearNs2372.artinGaloisDef_132 (τ y) ∈ Submodule.span ℝ ((fun M : AbelianHeightsNs14 g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) := by
    generalize e : Submodule.span ℝ ((fun M : AbelianHeightsNs14 g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) = W
    have k : ∀ M ∈ U, ∀ X : AbelianHeightsNs14 g ℝ, (∀ p q, (M p q : ℝ) = R.factorial * X p q) → X ∈ W := fun M u X h =>
      (W.smul_mem_iff linear_recurrence_eq_lem_96).1 (e ▸ Submodule.subset_span ⟨M, u, Matrix.ext h⟩)
    rw [(mvpoly_poly_le_of_submodule_lem y hy).2]
    refine add_mem (W.smul_mem _ ((submodule_iff_lem_198 (W := W.comap (contDef_18 ℝ c))).2 (fun x u => ?_) (matrix_linear_eq_lem_13516 hy).2.2)) (sum_mem fun i _ => W.smul_mem _
      (k (of (Z i)) ⟨⟨0, zero_mem _, Pi.single i R.factorial, Matrix.ext fun p q => ?_⟩, fun p q => (matrix_linear_ne_zero_lem_38 i p q).trans
        (Int.ofNat_le.2 (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418))⟩ _ fun p q => (Rat.cast_intCast _).symm.trans ((congrArg _ (matrix_linear_mem_lem_1776 i p q)).trans (by push_cast; rfl))))
    · have := MatrixLinearNs806.MatrixLinearNs1450.propIndicator (W := (W.restrictScalars ℚ).comap (Fintype.linearCombination ℚ fun i => toR (c.ρ i)))
        (card_le_lem_176 D R y abs_lt_lem_418 nR al cm) (fun a u l => k (of fun p q => ∑ i, a i * K i p q) ⟨⟨_, Submodule.smul_mem _ (R.factorial : ℚ) u, 0,
          Matrix.ext fun p q => by simp [combinatoricsGraphDef_32, complex_analytic_eq_lem_734, Matrix.sum_apply, linear_recurrence_eq_lem_486, submoduleDef_248, Finset.mul_sum, mul_left_comm]⟩, fun p q =>
          (matrix_linear_eventually_of_submodule_lem fun i => matrix_card_abs_le_lem (l i) (linear_recurrence_eq_lem_500 i p q)).trans (Int.ofNat_le.2 (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418))⟩ _ fun p q => by
            have := fun i => congrArg (Rat.cast : ℚ → ℝ) (linear_recurrence_eq_lem_486 i p q)
            push_cast at this
            simp [Fintype.linearCombination_apply, Matrix.sum_apply, this, submoduleDef_248, toR, Finset.mul_sum, mul_left_comm, Rat.smul_def]) u
      rw [Submodule.mem_comap, complex_analytic_eq_lem_734]
      simp only [matrix_linear_prop_of_prime_lem_26, Rat.cast_smul_eq_qsmul]
      exact this
    · rw [map_zero, zero_add, submoduleZmodSubmoduleDef, Fintype.linearCombination_apply_single]
      exact matrix_linear_mem_lem_1776 i p q
  have j : ∀ p q, |J (Fin g) ℤ p q| ≤ (1 : ℕ) := by
    rintro (p | p) (q | q) <;> simp [J, one_apply] <;> split_ifs <;> simp
  refine ⟨(mvpoly_poly_le_of_submodule_lem y hy).1.1, U, fun M u => ⟨polynomialRingsDef_124 M u, (Commute.span_left (by
    rintro _ ⟨M', u', rfl⟩
    exact (MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_eq_lem_2440 _ _).symm.trans ((congrArg matrixMatrixDef_80 (polynomialRingsDef_124 M' u' M u)).trans (MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_eq_lem_2440 _ _))) _ sp).eq, (neg_le_abs _).trans
      ((matrix_linear_eventually_of_submodule_lem fun p => card_abs_le_of_matrix_lem_16 (card_abs_le_of_matrix_lem_16 (card_abs_le_of_matrix_lem_16 j (N := Mᵀ) fun p q => u.2 q p) j) u.2 p p).trans (Int.ofNat_le.2 ?_))⟩, sp⟩
  have : A 12 R ≤ A 12 R := le_rfl
  exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
end PureShimuraBounds.MatrixLinearNs1876
