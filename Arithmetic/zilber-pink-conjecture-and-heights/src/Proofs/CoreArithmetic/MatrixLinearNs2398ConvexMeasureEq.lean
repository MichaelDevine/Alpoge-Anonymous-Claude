import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.CoreArithmetic.MatrixLinearNs2398TotDegExists
import Proofs.CoreArithmetic.RArtinGaloisLt
import Proofs.CoreArithmetic.LArtinGalois720

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736.MatrixLinearNs2398
open PureShimura PureShimura.PolynomialRingsNs280 PureShimura.L Matrix Filter Topology
open MatrixLinearNs2372 (matrixMatrixDef_80 ConvexMeasureNs1494)
variable {D : PolynomialRingsNs280} {P γ : matrixLinearDef_768 D.n} {c c' : ℝ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {n a b k : ℕ} {F : ℕ → ℕ}

theorem convex_measure_eq_zero_lem_36 (a : IsMatrixLinearEqPred634 D.L D.y₀ γ) (h : D.PolynomialRingsNs6 P c y) : D.PolynomialRingsNs6 (γ * P) c (arithmeticAction γ y) := ⟨WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 a h.1, h.2.imp fun χ w => by
  have i := (matrix_linear_eq_lem_8980 (R := ℝ) γ).1
  have k := (R.artin_galois_eq_lem_9362 a.1).matrix_linear_mem_lem_2370 i
  have t := (R.artin_galois_eq_lem_9362 a.1).matrixDef_210 (y := y) i
  convert w using 1
  change (artinGaloisDef_1108 ℝ (γ * P))ᵀ * -(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L (matrixMatrixDef_80 _ *ᵥ y)) * artinGaloisDef_1108 ℝ (γ * P) = (artinGaloisDef_1108 ℝ _)ᵀ * -(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L y) * artinGaloisDef_1108 ℝ _
  rw [t, matrix_eq_lem_940]
  nth_rewrite 2 [← k]
  simp only [transpose_mul, mul_neg, neg_mul, mul_assoc, matrixMatrixDef_80]
  rw [← mul_assoc (artinGaloisDef_1108 ℝ _⁻¹), (matrix_linear_eq_lem_8980 _).2, one_mul]⟩
theorem abs_le_lem_1282 (h : D.PolynomialRingsNs6 P c y) (l : c' ≤ c) : D.PolynomialRingsNs6 P c' y := ⟨h.1, h.2.imp fun _ w => ⟨w.1, w.2.1, fun i j =>
  (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (w.2.2.1 i j), fun m => (mul_le_mul_of_nonneg_right l
    (Finset.sum_nonneg fun i _ => mul_nonneg (w.2.1 i).le (sq_nonneg _))).trans (w.2.2.2 m)⟩⟩
theorem core_arithmetic_le_lem_6470 (h : D.PolynomialRingsNs6 P c y) (c0 : 0 < c') (l : 2 * c' ≤ c) : ∀ᶠ y' in 𝓝[D.X] y, D.PolynomialRingsNs6 P c' y' := by
  obtain ⟨χ, -, p, a, b⟩ := h.2
  have matrix_deriv_coeff_eq_lem : Continuous (ad D.L ℝ) := (matrixDef_478 D.L ℝ).continuous_of_finiteDimensional
  have t : Continuous fun y => (artinGaloisDef_1108 ℝ P)ᵀ * D.exp_norm_exists_lem_6 y * artinGaloisDef_1108 ℝ P := (continuous_const.matrix_mul (continuous_const.matrix_mul
    (continuous_const.add ((matrix_deriv_coeff_eq_lem.pow 2).const_smul (2 : ℝ)))).neg).matrix_mul continuous_const
  filter_upwards [self_mem_nhdsWithin,
    sum_ne_zero_of_abs_lem (fun i j => ((t.matrix_elem i j).tendsto y).mono_left nhdsWithin_le_nhds) c0 l p a b] with x m u
  have s : (D.exp_norm_exists_lem_6 x).IsSymm := (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 m).1
  exact ⟨m, χ, by rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, s.eq, Matrix.mul_assoc], p, u⟩
theorem artin_galois_lt_lem_930 {P : matrixLinearDef_768 n} (h : MatrixLinearNs1282 a P) : MatrixLinearNs1282 a P⁻¹ := fun i j => (h i j).symm
theorem matrix_mem_lem_18 {P Q : matrixLinearDef_768 n} (h : MatrixLinearNs1282 a P) (h' : MatrixLinearNs1282 b Q) (l : n * (a * b) ≤ k) : MatrixLinearNs1282 k (P * Q) := fun i j =>
  ⟨artinGaloisDef_934 (by rwa [Fintype.card_fin]) (fun i j => (h i j).1) (fun i j => (h' i j).1) i j,
    artinGaloisDef_934 (by rwa [Fintype.card_fin, mul_comm b]) (fun i j => (h' i j).2) (fun i j => (h i j).2) i j⟩
theorem abs_le_lem_1230 (h : 1 ≤ a) : MatrixLinearNs1282 a (1 : matrixLinearDef_768 n) := fun i j => by
  rw [inv_one, and_self, Units.val_one, one_apply]
  split_ifs <;> simp [h]

theorem zmodZmodDef (g : PolynomialRingsNs712 F) (matrix_linear_eq_lem_7418 : IsDetIffPred8 F) (artin_galois_le_lem_820 : matrixLinearDef_298 F) : IsArtinGaloisExistsPred504 (IsCombinatoricsGraphLePred60 F) := fun D R s => by
  obtain ⟨e1, e2, -⟩ := ComplexAnalyticNs36.at matrix_linear_eq_lem_7418 g s 0 1
  obtain ⟨-, -, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := ComplexAnalyticNs36.at matrix_linear_eq_lem_7418 g s 2 3
  have WittSubspaceNs1172 := (core_arithmetic_le_lem_846 g s 1).1
  have l : 2 * F^[1] R ≤ F^[2] R := (ArtinGaloisNs2270.core_arithmetic_le_lem_90 WittSubspaceNs1172 (j := 0) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 WittSubspaceNs1172 (by decide)) le_rfl).trans (artin_galois_le_lem_1066 g R)
  have convexMeasureDef_642 : R ≤ F^[2] R := J.abs_le_of_mono_lem_12 g (a := 0) (by decide) R
  have sqrtNormIntegralDef : F^[2] R ≤ IsCombinatoricsGraphLePred60 F R := artin_galois_le_lem_1132 g le_rfl
  have core_arithmetic_le_lem_2090 : A 4 (F^[3] R) ≤ IsCombinatoricsGraphLePred60 F R := (artin_galois_le_lem_1066 (k := 4) g R).trans (artin_galois_le_lem_1132 g le_rfl)
  obtain ⟨B, ⟨nb, -⟩, -⟩ := core_arithmetic_le_lem_846 g s 3
  have artin_galois_le_lem_820 := artin_galois_le_lem_820 D R _ s (J.combinatorics_graph_le_lem_2134 g R)
  generalize F^[1] R = r at e1 e2 WittSubspaceNs1172 l
  generalize F^[2] R = r' at matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 l convexMeasureDef_642 sqrtNormIntegralDef
  generalize F^[3] R = b at matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 core_arithmetic_le_lem_2090 B nb
  generalize IsCombinatoricsGraphLePred60 F R = x at sqrtNormIntegralDef core_arithmetic_le_lem_2090 artin_galois_le_lem_820 ⊢
  have abelianHeightsDef_526 : (0 : ℝ) < r := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) WittSubspaceNs1172)
  have r1 : (2 : ℝ) * r ≤ r' := by exact_mod_cast l
  have r2 : (0 : ℝ) < r' := by linarith
  have matrix_linear_eq_lem_4104 : 0 < b := lt_of_lt_of_le (by decide) B
  have witt_subspace_eq_lem_336 := ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (j := 0) le_rfl le_rfl
  have core_arithmetic_exists_lem_182 := ArtinGaloisNs2270.tensorPower B witt_subspace_eq_lem_336 (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)
  have matrix_linear_ne_zero_lem_334 : D.n * ((b * b) ^ (b + 1) * (b * b) ^ b) ≤ x :=
    (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsIdealAbsExistsPred nb) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.tensorPower B witt_subspace_eq_lem_336 (ArtinGaloisNs2270.ad B (j := 0) le_rfl matrix_linear_eq_lem_4104)) core_arithmetic_exists_lem_182)).trans core_arithmetic_le_lem_2090
  have core_arithmetic_exists_lem_1208 : (b * b) ^ b ≤ x := (ArtinGaloisNs2270.up core_arithmetic_exists_lem_182).trans core_arithmetic_le_lem_2090
  have artinGaloisDef_260 : ∀ {M γ}, γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M → IsMatrixLinearEqPred634 D.L D.y₀ γ := fun h => (((card_abs_eq_lem_4 D _).1 _).1 h).1
  have h_step_hyp_50370 := fun y m => (e1 y m).imp fun P u => core_arithmetic_le_lem_6470 (c' := 1 / r') u (by positivity) (by
    rw [mul_one_div, div_le_div_iff₀ r2 abelianHeightsDef_526]; linarith)
  have h_finrank_eq_hyp_16 := abs_le_lem_1282 e2 (one_div_le_one_div_of_le abelianHeightsDef_526 (by linarith : (r : ℝ) ≤ r'))
  have key := fun M m0 m => (matrix_linear_eq_lem_662 M m0 m).elim fun f u => tot_deg_exists_lem (Γ := D.core_arithmetic_eq_of_matrix_lem_476 M) isPreconnected_connectedComponentIn (fun _ _ h => h.1)
    h_step_hyp_50370 h_finrank_eq_hyp_16 (fun γ h y => ⟨_, fun _ => convex_measure_eq_zero_lem_36 (artinGaloisDef_260 h)⟩) f u (Z := fun k => MatrixLinearNs1282 ((b * b) ^ k))
    (fun _ => abs_le_lem_1230 (Nat.pow_pos (Nat.mul_pos matrix_linear_eq_lem_4104 matrix_linear_eq_lem_4104))) fun k Q P P' y w u v => matrix_mem_lem_18 w (matrix_linear_eq_lem_9940 P P' y u v)
      ((Nat.mul_le_mul_right _ nb).trans_eq (by ring))
  refine ⟨fun y m => ?_, artin_galois_le_lem_820, fun M m0 m => ⟨(key M m0 (m.trans convexMeasureDef_642)).2.trans (Subgroup.closure_mono
    fun γ ⟨h, Q, Q', u, v, w⟩ => ⟨h, w ▸ matrix_mem_lem_18 u (artin_galois_lt_lem_930 v) matrix_linear_ne_zero_lem_334⟩), fun γ h => ?_⟩⟩
  · obtain ⟨P, u⟩ := h_step_hyp_50370 y m
    obtain ⟨γ, h, w⟩ := (key 3 three_pos ((le_trans (by decide) s.1).trans convexMeasureDef_642)).1 P y (u.self_of_nhdsWithin m)
    exact ⟨_, inv_mem h, _, polynomial_rings_le_lem_834 w core_arithmetic_exists_lem_1208, abs_le_lem_1282 (convex_measure_eq_zero_lem_36 (artinGaloisDef_260 (inv_mem h)) (u.self_of_nhdsWithin m))
      (one_div_le_one_div_of_le r2 (Nat.cast_le.2 sqrtNormIntegralDef))⟩
  · obtain ⟨δ, d, w⟩ := (key M m0 (m.trans convexMeasureDef_642)).1 _ _ (convex_measure_eq_zero_lem_36 (artinGaloisDef_260 (inv_mem h)) h_finrank_eq_hyp_16)
    exact ⟨_, polynomial_rings_le_lem_834 (artin_galois_lt_lem_930 w) core_arithmetic_exists_lem_1208, inv_mem (mul_mem (inv_mem (Subgroup.subset_closure ⟨artinGaloisDef_260 d, fun _ _ => one_dvd _⟩))
      (mul_mem (inv_mem h) (one_mem _))), by simpa using d⟩

end PureShimuraBounds.PolynomialRingsNs736.MatrixLinearNs2398
