import Proofs.PolynomialRings.CoreArithmeticNs2522MatrixMatrix12
import Proofs.PolynomialRings.CoreArithmeticNs2522DerivEqMvpoly
import Proofs.AbelianHeights.CoreArithmeticNs2522LogHeightEq
import Proofs.WittSubspace.CoreArithmeticNs2522WittSubspaceEqPart4

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem matrix_iff_lem_8 {z : Fin g → ℂ} : z ∈ matrixMatrixDef_12 Ω ↔ ∃ l, convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [convex_measure_exists_lem_240, polynomial_rings_ne_zero_of_matrix_abs_lem, artinGaloisDef_132, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, core_arithmetic_eq_lem_15176⟩ => ⟨_, (e v).symm.trans core_arithmetic_eq_lem_15176⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

private theorem diff_eq_lem_98 (h : MatrixLinearNs1282 Ω) : Differentiable ℂ (abelianHeightsDef_556 2 Ω) :=
  differentiableOn_univ.1 (analytic_eq_of_diff_on_diff_lem_10 (E := Fin g → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn

theorem polynomial_rings_eq_lem_1352 (h : MatrixLinearNs1282 Ω) : ComplexAnalyticNs28 (abelianHeightsDef_556 2 Ω) (matrixMatrixDef_12 Ω) := by
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  have e : ∀ a, abelianHeightsDef_556 2 Ω (P a) = ex (-((2 : ℕ) ^ 2 * (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a))) • suppCoeffDef 2 Ω a := fun a => by
    rw [h.complex_analytic_eq_lem_190, smul_smul, ← matrix_linear_eq_lem_4958, neg_add_cancel, matrix_linear_ne_zero_lem_322, one_smul, hP]
  refine ⟨diff_eq_lem_98 h, fun z => ?_, fun _ _ _ => h.complex_analytic_eq_zero_of_deriv_lem, fun z w => ?_,
    P '' Metric.closedBall 0 1, (isCompact_closedBall 0 1).image P.continuous, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (matrix_linear_ne_zero_lem_362 _) (h.abelian_heights_ne_zero_lem_360 even_two two_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    rw [matrix_iff_lem_8, e, e]
    constructor
    · rintro ⟨c, hc⟩
      rw [← eq_inv_smul_iff₀ (matrix_linear_ne_zero_lem_362 _), smul_smul, smul_smul] at hc
      obtain ⟨l, rfl⟩ := h.complex_analytic_exists_lem hc
      exact ⟨l, by rw [map_add, add_sub_cancel_left, hP]⟩
    · rintro ⟨l, hl⟩
      rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
      rw [← hl, h.complex_analytic_eq_lem_546 even_two, smul_smul]
      exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (matrix_linear_ne_zero_lem_362 _)]⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    refine ⟨P (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ⟨_, ?_, rfl⟩,
      matrix_iff_lem_8.2 ⟨(fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), ?_⟩⟩
    · have hx : ∀ x : Fin g → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      exact mem_closedBall_zero_iff.2 (max_le (hx _) (hx _))
    · rw [← hP, ← map_sub]
      congr 1
      ext i <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]

theorem polynomial_rings_ne_zero_lem_350 (h : MatrixLinearNs1282 Ω) (a : V (Fin g)) :
    ∃ c : ℂ, c ≠ 0 ∧ core_arithmetic_nonempty_lem 2 Ω ((2 : ℝ) • a) = c • abelianHeightsDef_556 2 Ω (convex_measure_exists_lem_240 Ω a) := by
  refine ⟨_, matrix_linear_ne_zero_lem_362 _, Eq.trans (funext fun b => ?_) (h.complex_analytic_eq_lem_190 2 a)⟩
  rw [witt_subspace_ne_zero_lem_248 h, CoreArithmeticNs1168.K.suppCoeffDef, Nat.cast_ofNat]

private theorem polynomial_rings_exists_of_matrix_det_lem {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] {A : Matrix α β ℂ}
    (h : ∀ I : β → α, (A.submatrix I id).det = 0) : ∃ v ≠ 0, A *ᵥ v = 0 := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨L, hL⟩ := A.toLin'.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v core_arithmetic_eq_lem_15176 => by_contra fun v0 => hn v v0 core_arithmetic_eq_lem_15176)
  have e : LinearMap.toMatrix' L * A = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]
  have e' : (LinearMap.toMatrix' L * A).det =
      detRowAlternating.toMultilinearMap fun k => ∑ b, LinearMap.toMatrix' L k b • A b := by
    refine congrArg det ?_
    ext k j
    simp [mul_apply]
  rw [e, det_one, MultilinearMap.map_sum] at e'
  refine one_ne_zero (e'.trans (Finset.sum_eq_zero fun I _ => ?_))
  rw [MultilinearMap.map_smul_univ]
  exact smul_eq_zero_of_right _ (h I)

private theorem deriv_eq_lem_834 (h : MatrixLinearNs1282 Ω) (a : V (Fin g)) (b : MatrixLinearNs1568 (Fin g) 2) (i : Fin g) :
    2 * Real.pi * Complex.I * matrixDef_10 2 Ω a b (some i) = ex (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a) *
      (2 * Real.pi * Complex.I * a.1 i * abelianHeightsDef_556 2 Ω ((2 : ℂ)⁻¹ • convex_measure_exists_lem_240 Ω a) b +
        fderiv ℂ (abelianHeightsDef_556 2 Ω) ((2 : ℂ)⁻¹ • convex_measure_exists_lem_240 Ω a) (Pi.single i 2⁻¹) b) := by
  have d₁ := (has_deriv_sum_eq_lem_4 h (a + IsConvexMeasureExistsPred2 b) i).const_mul (ex (sym (IsConvexMeasureExistsPred2 b) a))
  have d₂ := (TorusFourierNs4.has_deriv_eq_lem_40 ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * (a.1 i : ℂ))).const_add
    (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a)))).fun_mul
      (hasDerivAt_pi.1 (has_deriv_deriv_eq_of_diff_lem_16 (diff_eq_lem_98 h) ((2 : ℂ)⁻¹ • convex_measure_exists_lem_240 Ω a) 0 (Pi.single i 2⁻¹)) b)
  have e := HasDerivAt.unique (d₁.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)) d₂
  · simp only [id, mul_zero, add_zero, zero_smul, mul_one] at e
    simp only [matrixDef_10, of_apply]
    linear_combination e
  · have e₁ : ((2 : ℕ) : ℂ) • ((2 : ℂ)⁻¹ • convex_measure_exists_lem_240 Ω a + s • (Pi.single i 2⁻¹ : Fin g → ℂ) + 0) =
        convex_measure_exists_lem_240 Ω a + Pi.single i s := by
      funext j
      simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    have e₂ := matrix_linear_eq_lem_1368 h.1 a (IsConvexMeasureExistsPred2 b)
    simp only [abelianHeightsDef_556, matrixLinearDef_20, id, mul_smul, e₁, ← tsum_mul_left, ← matrix_linear_eq_lem_4958]
    refine tsum_congr fun l => congrArg ex ?_
    rw [core_arithmetic_eq_lem_7336 h.1 (a + IsConvexMeasureExistsPred2 b) fun i => l i, matrix_linear_eq_zero_lem_1178 a (IsConvexMeasureExistsPred2 b)]
    simp only [matrix_linear_eq_lem_7036, Prod.fst_add, matrix_linear_eq_lem_7634, two_smul, dotProduct_add, add_dotProduct, dotProduct_single,
      Pi.add_apply, e₂, artinGaloisDef_132]
    push_cast
    ring

theorem polynomial_rings_eq_lem_1196 (g : ℕ) : IsMatrixNeZeroPred2 g 2 := by
  intro Ω h a h0
  obtain ⟨v, v0, core_arithmetic_eq_lem_15176⟩ := polynomial_rings_exists_of_matrix_det_lem (A := matrixDef_10 2 Ω a) (congrFun h0)
  set z : Fin g → ℂ := (2 : ℂ)⁻¹ • convex_measure_exists_lem_240 Ω a with hz
  set E : ℂ := ex (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a) with hE
  have PolynomialRingsNs1206 : E ≠ 0 := matrix_linear_ne_zero_lem_362 _
  have hn : ∀ b, matrixDef_10 2 Ω a b none = E * abelianHeightsDef_556 2 Ω z b := fun b => by
    have e := congrFun (h.complex_analytic_eq_lem_190 2 ((2 : ℝ)⁻¹ • a)) b
    rw [CoreArithmeticNs1168.K.suppCoeffDef, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero, ← witt_subspace_ne_zero_lem_248 h, matrix_linear_eq_lem_5394, Prod.smul_fst,
      matrix_linear_eq_lem_558] at e
    rw [hz, hE]
    refine e.trans ?_
    push_cast
    rw [Pi.smul_apply, smul_eq_mul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    congr 2
    ring
  have hb : ∀ b, v none * (E * abelianHeightsDef_556 2 Ω z b) + ∑ i, matrixDef_10 2 Ω a b (some i) * v (some i) = 0 := fun b => by
    have e := congrFun core_arithmetic_eq_lem_15176 b
    rwa [mulVec, dotProduct, Fintype.sum_option, hn, mul_comm] at e
  have ht : (fun i => v (some i) * 2⁻¹) = ∑ i, v (some i) • (Pi.single i 2⁻¹ : Fin g → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : (fun i => v (some i) * 2⁻¹) = 0 := by
    refine h.complex_analytic_eq_zero_of_deriv_lem (z := z) (c := -(2 * Real.pi * Complex.I * (v none + ∑ i, v (some i) * a.1 i))) ?_
    funext b
    refine mul_left_cancel₀ PolynomialRingsNs1206 ?_
    have e : E * ∑ i, v (some i) * fderiv ℂ (abelianHeightsDef_556 2 Ω) z (Pi.single i 2⁻¹) b =
        2 * Real.pi * Complex.I * ∑ i, matrixDef_10 2 Ω a b (some i) * v (some i) -
          2 * Real.pi * Complex.I * (E * abelianHeightsDef_556 2 Ω z b) * ∑ i, v (some i) * a.1 i := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination -v (some i) * deriv_eq_lem_834 h a b i
    rw [ht, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination e + 2 * Real.pi * Complex.I * hb b
  have h2 : ∀ i, v (some i) = 0 := fun i => by simpa using congrFun h1 i
  obtain ⟨b, matrix_linear_eq_lem_4104⟩ := Function.ne_iff.1 ((polynomial_rings_eq_lem_1352 h).ne_zero z)
  refine v0 (funext fun j => ?_)
  obtain _ | i := j
  · simpa [h2, PolynomialRingsNs1206, show abelianHeightsDef_556 2 Ω z b ≠ 0 from matrix_linear_eq_lem_4104] using hb b
  · exact h2 i

end CoreArithmeticNs2522
