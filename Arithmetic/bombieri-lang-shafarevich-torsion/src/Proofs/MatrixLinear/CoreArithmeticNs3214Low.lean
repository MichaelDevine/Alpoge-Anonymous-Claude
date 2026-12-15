import Proofs.MatrixLinear.CoreArithmeticNs3214SuppCoeff

open MvPolynomial Filter Topology Matrix
open scoped InnerProductSpace

namespace SmoothHypersurfaces.CoreArithmeticNs3214

theorem MatrixLinearNs1010.low {E : Type} [NormedAddCommGroup E] (x y : E) {b : ℝ} (h : ‖y‖ ≤ b) : ‖x‖ ^ 2 - 2 * ‖x‖ * b ≤ ‖x + y‖ ^ 2 := by
  have a := abs_norm_sub_norm_le x (-y)
  rw [norm_neg, sub_neg_eq_add] at a
  have c := (sq_abs _).ge.trans (pow_le_pow_left₀ (abs_nonneg _) a 2)
  linarith [mul_le_mul_of_nonneg_left h (norm_nonneg x), sq_nonneg ‖y‖]

theorem MatrixLinearNs1010.nat_deg_exists_lem_2 {n : ℕ} (F : MatrixLinearNs2040 n) : 0 ≤ size F := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem MatrixLinearNs1010.IsMvpolyPolyCardExistsPred10 (sl : IsTendstoCoeffNormIffPred) {n : ℕ} (d : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : MatrixLinearNs2040 n →ₗ[ℂ] E) :
    ∃ c ≥ (0 : ℝ), ∀ ξ : MatrixLinearNs2040 n, ξ.IsHomogeneous d → ‖f ξ‖ ≤ c * size ξ := by
  obtain ⟨s, -, h⟩ := (sl n d).2.1
  refine ⟨∑ α ∈ s, ‖f (monomial α 1)‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ m => ?_⟩
  rw [congrArg f (h ξ m).1, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left ((sl n d).1 ξ ξ 1 α).1 (norm_nonneg _)

theorem MatrixLinearNs1010.polynomialRingsDef_124 (polynomial_rings_eq_lem_1228 : IsMatrixBijNormLePred) {r : ℕ} (T R N : Matrix (Fin r) (Fin r) ℂ) (s : ℂ) {b : ℝ} (n : ‖suppCoeffDef N‖ = 1) (h : ‖suppCoeffDef R‖ ≤ b * ‖s‖ ^ 2) :
    ‖suppCoeffDef (Tᴴ * N - N * Tᴴ)‖ ^ 2 * ‖s‖ ^ 2 - 4 * b * ‖suppCoeffDef (Tᴴ * N - N * Tᴴ)‖ * ‖s‖ ^ 3 ≤ ‖suppCoeffDef ((s • T + R)ᴴ * N - N * (s • T + R)ᴴ)‖ ^ 2 := by
  have e : (s • T + R)ᴴ * N - N * (s • T + R)ᴴ = star s • (Tᴴ * N - N * Tᴴ) + (Rᴴ * N - N * Rᴴ) := by
    rw [conjTranspose_add, conjTranspose_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  have a := ((polynomial_rings_eq_lem_1228 r).2 Rᴴ N).2.1
  have c := ((polynomial_rings_eq_lem_1228 r).2 N Rᴴ).2.1
  rw [((polynomial_rings_eq_lem_1228 r).2 R R).2.2.1, n] at a c
  have l : ‖suppCoeffDef (Rᴴ * N - N * Rᴴ)‖ ≤ 2 * (b * ‖s‖ ^ 2) := by
    rw [map_sub]
    linarith [norm_sub_le (suppCoeffDef (Rᴴ * N)) (suppCoeffDef (N * Rᴴ))]
  rw [e, map_add, map_smul]
  refine le_trans (le_of_eq ?_) (MatrixLinearNs1010.low _ _ l)
  rw [norm_smul, norm_star]
  ring

theorem matrix_linear_exists_lem_710 : IsMatrixBijNormLePred → IsTendstoCoeffNormIffPred → IsNormExistsPred → ConvexMeasureNs1350 → IsMatrixDetExpEventuallyPred → IsMatrixDetNormLtPred := by
  intro polynomial_rings_eq_lem_1228 sl artin_galois_le_lem_818 matrixLinearDef_900 core_arithmetic_eq_lem_10620 n d r θ hg p Φ ξ η t₀ N κ h_step_hyp_39016 matrix_linear_le_lem_2338 h_step_hyp_36478 abs_ne_zero_lem_124 matrixLinearDef_936 hN e0 hκ
  obtain ⟨F, hF⟩ : ∃ F, Φ t₀ = F := ⟨_, rfl⟩
  obtain ⟨s1, -, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := sl n d
  obtain ⟨hη, C₀, h₀⟩ := (witt_subspace_eq_lem_3180 Φ t₀ h_step_hyp_39016).2.2 η abs_ne_zero_lem_124
  have IsArtinGaloisExistsPred252 : IsForm d (Φ t₀) := ⟨h_step_hyp_39016.2.self_of_nhds, matrix_linear_le_lem_2338⟩
  rw [hF] at matrixLinearDef_936 hN e0 hκ h₀ IsArtinGaloisExistsPred252
  obtain ⟨B₁, B₂, C, δ, C0, δ0, fr⟩ := hg.frame F IsArtinGaloisExistsPred252
  obtain ⟨c, c0, hc⟩ := MatrixLinearNs1010.IsMvpolyPolyCardExistsPred10 sl d (suppCoeffDef ∘ₗ θ F)
  have h_step_hyp_53398 : MatrixLinearStruct96 d (fun t => Φ t - F) t₀ := ⟨fun α => by simpa only [coeff_sub] using (h_step_hyp_39016.1 α).fun_sub analyticAt_const, h_step_hyp_39016.2.mono fun t h => h.sub IsArtinGaloisExistsPred252.1⟩
  let w : Fin p → Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] ℂ := fun a => innerₛₗ ℂ (suppCoeffDef (N a)) ∘ₗ suppCoeffDef
  obtain ⟨K, hK⟩ : ∃ K, K = |C₀| + size η := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ b, size (ξ b t₀) + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ a, 4 * (c * |C₀|) * ‖suppCoeffDef ((θ F η)ᴴ * N a - N a * (θ F η)ᴴ)‖ := ⟨_, rfl⟩
  have K0 : 0 ≤ K := hK ▸ add_nonneg (abs_nonneg _) (MatrixLinearNs1010.nat_deg_exists_lem_2 η)
  have h_eq_hyp_7516 : 0 ≤ L := hL ▸ add_nonneg (Finset.sum_nonneg fun _ _ => MatrixLinearNs1010.nat_deg_exists_lem_2 _) zero_le_one
  have CoreArithmeticNs3418 : 0 ≤ Q := hQ ▸ Finset.sum_nonneg fun _ _ => by positivity
  have ev : ∀ M e : ℝ, 0 < e → ∀ᶠ t in 𝓝 t₀, M * ‖t - t₀‖ < e := fun M e h =>
    (Continuous.tendsto' (f := fun t => M * ‖t - t₀‖) (by fun_prop) t₀ 0 (by simp)).eventually_lt_const h
  have h_step_hyp_3672 : ∀ᶠ t in 𝓝 t₀, ∀ b, (ξ b t).IsHomogeneous d ∧ size (ξ b t - ξ b t₀) < 1 := eventually_all.2 fun b => (h_step_hyp_36478 b).2.and
    (((witt_subspace_eq_lem_2272 ℂ _ (ξ b) _ (h_step_hyp_36478 b).2.self_of_nhds (h_step_hyp_36478 b).2).1 (witt_subspace_eq_lem_3180 _ t₀ (h_step_hyp_36478 b)).1).eventually_lt_const one_pos)
  refine core_arithmetic_eq_lem_10620 p (fun t a b => w a (θ F (ξ b t)) + w a (B₁ (Φ t - F) (ξ b t)) + w a (B₂ (Φ t - F) (Φ t - F) (ξ b t))) _ t₀ κ
    (r * (C * K ^ 3 * L) + (Q + p * (6 * (C * K ^ 3) + 2 * (c * K) ^ 4)))
    (fun a b => (artin_galois_le_lem_818 n d (w a ∘ₗ θ F) (B₁.compr₂ (w a)) (B₂.compr₂ (LinearMap.llcomp ℂ _ _ _ (w a)))).2 _ _ t₀ h_step_hyp_53398 (h_step_hyp_36478 b)) (by simpa only [hF] using matrixLinearDef_936) ?_ ?_
  · simp only [hF, sub_self, map_zero, LinearMap.zero_apply, add_zero]
    exact e0
  filter_upwards [h₀, h_step_hyp_53398.2, h_step_hyp_3672, ev 1 1 one_pos, ev K δ δ0, ev (C * K ^ 3) 1 one_pos, ev (c * K) 1 one_pos] with t a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7
  obtain ⟨ζ, hζ⟩ : ∃ ζ, Φ t = F + ζ := ⟨_, (add_sub_cancel _ _).symm⟩
  simp only [hζ, add_sub_cancel_left] at a1 a2 ⊢
  generalize t - t₀ = s at *
  have u0 := norm_nonneg s
  rw [one_mul] at polynomial_rings_le_lem_1128
  have mvpoly_poly_eq_lem_1986 := a1.trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) (sq_nonneg _))
  have h_norm_le_hyp_170 : size ζ ≤ K * ‖s‖ := by
    have := (s1 (ζ - s • η) (s • η) 1 0).2.1
    rw [sub_add_cancel, (s1 η η s 0).2.2] at this
    rw [hK]
    linarith [mul_le_mul_of_nonneg_left (pow_le_of_le_one u0 polynomial_rings_le_lem_1128.le two_ne_zero) (abs_nonneg C₀)]
  have matrix_linear_mem_lem_616 : C * size ζ ^ 3 ≤ C * K ^ 3 * ‖s‖ ^ 3 := by
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (MatrixLinearNs1010.nat_deg_exists_lem_2 ζ) h_norm_le_hyp_170 3) C0
  have schemesCurvesDef_850 : ‖suppCoeffDef (θ F ζ)‖ ≤ c * K * ‖s‖ := (hc ζ a2).trans ((mul_le_mul_of_nonneg_left h_norm_le_hyp_170 c0).trans_eq (mul_assoc _ _ _).symm)
  have matrix_linear_lt_lem_352 : ‖suppCoeffDef (θ F ζ)‖ ^ 4 ≤ (c * K) ^ 4 * ‖s‖ ^ 3 := (pow_le_pow_left₀ (norm_nonneg _) schemesCurvesDef_850 4).trans ((mul_pow _ _ _).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one u0 polynomial_rings_le_lem_1128.le (by norm_num)) (by positivity)))
  obtain ⟨U, V, du, cl⟩ := fr ζ a2 (h_norm_le_hyp_170.trans_lt polynomial_rings_le_lem_1056)
  have lo := matrixLinearDef_900 r p _ U V N (fun b => θ (F + ζ) (ξ b t)) _ du (fun a => ⟨by obtain ⟨x, e⟩ := (hN a).2; exact e ▸ hg.comm F ζ x IsArtinGaloisExistsPred252, (hN a).1⟩)
    (mul_nonneg C0 (pow_nonneg (MatrixLinearNs1010.nat_deg_exists_lem_2 ζ) 3)) (matrix_linear_mem_lem_616.trans ((mul_le_mul_of_nonneg_left (pow_le_of_le_one u0 polynomial_rings_le_lem_1128.le three_ne_zero) (by positivity)).trans polynomial_rings_exists_lem_148.le)) (schemesCurvesDef_850.trans a7.le)
  have p1 : 0 ≤ r * (C * K ^ 3 * L) * ‖s‖ ^ 3 := by positivity
  have p2 : 0 ≤ (Q + p * (6 * (C * K ^ 3) + 2 * (c * K) ^ 4)) * ‖s‖ ^ 3 := by positivity
  refine ⟨_, fun a b => ?_, le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)) lo⟩
  · have x : size (ξ b t) ≤ L := by
      have := (s1 (ξ b t₀) (ξ b t - ξ b t₀) 1 0).2.1
      rw [add_sub_cancel] at this
      linarith [(a3 b).2, Finset.single_le_sum (fun b _ => MatrixLinearNs1010.nat_deg_exists_lem_2 (ξ b t₀)) (Finset.mem_univ b)]
    have y := ((polynomial_rings_eq_lem_1228 r).2 _ 0).2.2.2.2.2 _ fun i j => (cl _ (a3 b).1 i j).trans (mul_le_mul matrix_linear_mem_lem_616 x (MatrixLinearNs1010.nat_deg_exists_lem_2 _) (by positivity))
    have v := norm_inner_le_norm (𝕜 := ℂ) (suppCoeffDef (N a)) (suppCoeffDef (Vᴴ * θ (F + ζ) (ξ b t) * U - (θ F (ξ b t) + B₁ ζ (ξ b t) + B₂ ζ ζ (ξ b t))))
    rw [(hN a).1, one_mul] at v
    rw [← map_add, ← map_add]
    refine ((congrArg norm (map_sub (w a) _ _).symm).trans_le (v.trans y)).trans ?_
    linarith
  · have e : θ F ζ = s • θ F η + θ F (ζ - s • η) := by rw [map_sub, map_smul, add_sub_cancel]
    have x := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => MatrixLinearNs1010.polynomialRingsDef_124 polynomial_rings_eq_lem_1228 (θ F η) (θ F (ζ - s • η)) (N a) s (hN a).1
      ((hc _ (a2.sub ((homogeneousSubmodule (Fin n) ℂ d).smul_mem s hη))).trans ((mul_le_mul_of_nonneg_left mvpoly_poly_eq_lem_1986 c0).trans_eq (mul_assoc _ _ _).symm))
    rw [← e, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hQ] at x
    linarith [mul_le_mul_of_nonneg_right hκ (sq_nonneg ‖s‖), mul_le_mul_of_nonneg_left matrix_linear_mem_lem_616 (p.cast_nonneg (α := ℝ)), mul_le_mul_of_nonneg_left matrix_linear_lt_lem_352 (p.cast_nonneg (α := ℝ))]

end SmoothHypersurfaces.CoreArithmeticNs3214
