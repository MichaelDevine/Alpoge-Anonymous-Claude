import Proofs.CoreArithmetic.MatrixLinearNs1840Matrix896
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 MatrixLinearNs2678 CoreArithmeticNs908 MatrixLinearNs42 ConvexMeasureNs1988 ConvexMeasureNs104 Eqv complexAnalyticDef_72)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MatrixLinearNs2372.ComplexAnalyticNs108.G

theorem matrix_linear_eq_lem_8956 {𝔥 : Lie g} {x : AbelianHeightsNs14 g ℚ} (h : ∀ A ∈ 𝔥, A * x = x * A) {Y : AbelianHeightsNs14 g ℝ} (hY : Y ∈ matrixLinearDef_666 𝔥) :
    Y * submoduleMatrixMatrixDef_2 x = submoduleMatrixMatrixDef_2 x * Y :=
  sub_eq_zero.1 (matrix_linear_mem_of_submodule_matrix_lem_44 (U := 𝔥.toSubmodule) (LinearMap.mulRight ℝ (submoduleMatrixMatrixDef_2 x) - LinearMap.mulLeft ℝ (submoduleMatrixMatrixDef_2 x)) ⊥
    (fun A hA => sub_eq_zero.2 ((matrix_eq_lem_2850 A x).symm.trans ((congrArg submoduleMatrixMatrixDef_2 (h A hA)).trans (matrix_eq_lem_2850 x A)))) Y hY)

theorem matrix_linear_prop_of_matrix_abs_lem_2 {m n : Type} {q N : ℕ} {z : Matrix m n ℤ} (hq : 0 < q) (h : ∀ i j, |z i j| ≤ N) {X : ℝ} (hX : (N : ℝ) ≤ X) :
    AbelianHeightsNs314 (X ^ 1) (coeff_deg_sum_mem_lem (matrixMatrixDef_222 q z)) := fun i j => by
  have e : coeff_deg_sum_mem_lem (matrixMatrixDef_222 q z) i j = (z i j : ℂ) / q := by simp [coeff_deg_sum_mem_lem, matrixMatrixDef_222, div_eq_inv_mul]
  rw [e, norm_div, Complex.norm_intCast, Complex.norm_natCast, pow_one]
  refine (div_le_self (abs_nonneg _) (by exact_mod_cast hq)).trans (le_trans ?_ hX)
  exact_mod_cast h i j

theorem IsCoreArithmeticLePred4 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (adm : IsMatrixLinearIffPred118) (card_le_of_mvpoly_poly_lem_20 : TensorLiouvilleNs22) (norm_abs_le_lem_58 : IsSubmoduleExistsPred94) : ArtinGaloisNs674 := by
  intro g r
  obtain ⟨e₁, h₁⟩ := norm_abs_le_lem_58 g r
  obtain ⟨e₂, h₂⟩ := card_le_of_mvpoly_poly_lem_20 (artinGaloisDef_1040 g) (Fin r)
  obtain ⟨e₃, h₃⟩ := card_le_of_mvpoly_poly_lem_20 (Fin r) (Fin r)
  obtain ⟨e₄, h₄⟩ := core_arithmetic_le_lem_288 (Fintype.card (artinGaloisDef_1040 g) + Fintype.card (Fin r)) 0
  refine ⟨(1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) * 21, ?_⟩
  rintro B ε N q v₀ s₀ 𝔥 U L 𝔮 T₀ γ hB hN ⟨hq, h_dvd_hyp_110, hs₀, core_arithmetic_eq_lem_15176, hs, ht, hj, -, sU, polynomialRingsDef_94⟩ h0 hγ ⟨⟨hT₁, -, complexAnalyticDef_86, -⟩, matrix_det_eq_lem_252⟩ hA hcomm hε polynomial_rings_eq_of_mvpoly_poly_lem_560
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h₁ 𝔥 U _ B hB hA complexAnalyticDef_86 ht.2.2.1
  have up : ∀ k ≤ 1 + e₁ + 2 * e₂ + 2 * e₃ + e₄, B ^ k ≤ B ^ (1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) :=
    fun k hk => pow_le_pow_right₀ (by linarith) hk
  have polynomial_rings_not_lem_24 : ∀ e : ℕ, ((N : ℝ) + 2) ^ e ≤ B ^ (2 * e) := fun e => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) e
  have x1 := up 1 (by omega)
  have core_arithmetic_le_lem_5742 := up e₁ (by omega)
  have core_arithmetic_le_lem_5916 := (polynomial_rings_not_lem_24 e₂).trans (up _ (by omega))
  have core_arithmetic_le_lem_306 := (polynomial_rings_not_lem_24 e₃).trans (up _ (by omega))
  have core_arithmetic_le_lem_2382 := (h₄ B hB).trans (up _ (by omega))
  rw [pow_mul] at polynomial_rings_eq_of_mvpoly_poly_lem_560
  rw [pow_one] at x1
  rw [pow_zero, mul_one] at core_arithmetic_le_lem_2382
  generalize B ^ (1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) = X at x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306 core_arithmetic_le_lem_2382 polynomial_rings_eq_of_mvpoly_poly_lem_560
  have hX : 2 ≤ X := hB.trans x1
  have hg : (Fintype.card (artinGaloisDef_1040 g) : ℝ) ≤ X := le_trans (le_add_of_nonneg_right (by positivity)) core_arithmetic_le_lem_2382
  have hr : (Fintype.card (Fin r) : ℝ) ≤ X := le_trans (le_add_of_nonneg_left (by positivity)) core_arithmetic_le_lem_2382
  have hg' : (g : ℝ) ≤ X := le_trans (by simp) hg
  have hqX : (q : ℝ) ≤ X := le_trans (by exact_mod_cast h_dvd_hyp_110) (hN.trans x1)
  have small : ∀ k ≤ 20, ¬ 1 ≤ X ^ k * ε := fun k hk h => by
    have a1 := mul_le_mul_of_nonneg_right ((matrix_card_le_lem_32 hX k).trans
      (pow_le_pow_right₀ (by linarith) (show k + 1 ≤ 21 by omega))) hε
    linarith
  have hc : (matrixMatrixDef_222 q s₀).IsSymm := (hs₀.map _).smul _
  have ad := adm g r _ _ 𝔥 U L 𝔮 hc ht hj
  have hfb := fun T (hT : ArtinGaloisNs1758 B T) => core_arithmetic_prop_of_card_lem_4 hX hg hr (P := fun j k => coeff_deg_sum_mem_lem (P j k)) (T := T)
    (fun j k a b => by
      have : ‖coeff_deg_sum_mem_lem (P j k) a b‖ = ‖P j k a b‖ := by simp [coeff_deg_sum_mem_lem, ← Rat.norm_cast_real]
      rw [this, pow_one]
      exact ((core_arithmetic_ne_zero_lem_70 j k).1 a b).trans core_arithmetic_le_lem_5742)
    (matrix_linear_prop_of_matrix_abs_lem_2 hq core_arithmetic_eq_lem_15176 (hN.trans x1)) (matrix_linear_prop_of_matrix_abs_lem_2 hq hs (hN.trans x1)) (artin_galois_le_lem_50 hT.2.1 (by rwa [pow_one]))
  have hem := core_arithmetic_eq_lem_12660 (fun j k => coeff_deg_sum_mem_lem (P j k)) (coeff_deg_sum_mem_lem (matrixMatrixDef_222 q v₀)) (coeff_deg_sum_mem_lem (matrixMatrixDef_222 q s₀))
  have hI : ArtinGaloisNs846 ((q : ℚ) • matrixMatrixDef_222 q v₀) := by
    rw [matrixMatrixDef_222, smul_inv_smul₀ (Nat.cast_ne_zero.2 hq.ne')]
    exact ArtinGaloisNs846.map v₀
  generalize matrixMatrixDef_222 q v₀ = b₀ at ad hfb hem hI
  generalize matrixMatrixDef_222 q s₀ = c₀ at ad hfb hem
  have ge := fun T (hT : T ∈ absDef_574 g r) (h : MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 (tau_2 T)) =>
    polynomial_rings_eq_lem_2166 l1 abelian_heights_eq_lem_2914 hT P (fun j k => matrix_linear_eq_lem_8956 (core_arithmetic_ne_zero_lem_70 j k).2 h.2.2) (coeff_deg_sum_mem_lem b₀) (coeff_deg_sum_mem_lem c₀)
  have artin_galois_le_lem_2152 : ∀ x, matrixLinearDef_1206 (fun j k => coeff_deg_sum_mem_lem (P j k)) (coeff_deg_sum_mem_lem x) = coeff_deg_sum_mem_lem (MatrixLinearNs98 P x) := fun x => (core_arithmetic_eq_of_matrix_lem_574 (Rat.castHom ℂ) P x).symm
  have fix : ∀ y ∈ submoduleMatrixSubmoduleDef ℂ U, matrixLinearDef_1206 (fun j k => coeff_deg_sum_mem_lem (P j k)) y = y := fun y hy => sub_eq_zero.1
    (matrix_linear_mem_of_submodule_matrix_lem_44 (matrixLinearDef_1206 (fun j k => coeff_deg_sum_mem_lem (P j k)) - LinearMap.id) ⊥
      (fun x hx => sub_eq_zero.2 ((artin_galois_le_lem_2152 x).trans (congrArg coeff_deg_sum_mem_lem (p2 x hx)))) y hy)
  have matrix_linear_mem_lem_2820 : ∀ y, matrixLinearDef_1206 (fun j k => coeff_deg_sum_mem_lem (P j k)) y ∈ submoduleMatrixSubmoduleDef ℂ U := fun y =>
    matrix_linear_mem_of_submodule_matrix_lem_44 _ _ (fun x _ => (artin_galois_le_lem_2152 x).symm ▸ submodule_matrix_mem_lem_40 ℂ (p1 x)) y (submodule_matrix_mem_lem_22 y)
  have IsNormLePred22 : ∀ v : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ, matrixMatrixDef_14 (v - submoduleMatrixMatrixDef_2 b₀) = matrixMatrixDef_14 v - coeff_deg_sum_mem_lem b₀ := fun v => by rw [matrix_eq_lem_682, matrix_eq_lem_1002]
  have cS : ∀ (c : MatrixLinearNs1734 r ℚ) (b : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) (v : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ),
      matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) v) = coeff_deg_sum_mem_lem c + (2 : ℂ)⁻¹ • matrixDef_206 ℂ (coeff_deg_sum_mem_lem b) (matrixMatrixDef_14 v) := fun c b v => by
    rw [tensor_liouville_eq_lem_414, artin_galois_eq_lem_4952, matrix_eq_lem_1002, ← matrix_eq_lem_1002 b, show matrixMatrixDef_14 (matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) v) = matrixLinearDef_962 (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 b)) (matrixMatrixDef_14 v) from matrix_linear_eq_lem_6560 ofRealHom _ _]
    push_cast
    rfl
  have deg_abs_eq_lem_6 : ∀ T, OptimalSubvarieties.ConvexMeasureNs1540 𝔮 T → PolynomialRingsNs1186 (fun j k => coeff_deg_sum_mem_lem (P j k)) (coeff_deg_sum_mem_lem b₀) T = 0 ∧
      MatrixLinearNs1124 (fun j k => coeff_deg_sum_mem_lem (P j k)) (coeff_deg_sum_mem_lem b₀) (coeff_deg_sum_mem_lem c₀) T ∈ submoduleMatrixSubmoduleDef ℂ L := fun T hT => by
    obtain ⟨a1, a2, a3⟩ := (ad T hT.1).1 hT
    have polynomial_rings_le_lem_1128 := submodule_abs_mem_of_matrix_lem_4 a2
    rw [IsNormLePred22] at polynomial_rings_le_lem_1128
    rw [cS] at a3
    obtain ⟨g1, g2⟩ := ge T hT.1 a1
    obtain ⟨f, hf⟩ := g2 (fix _ polynomial_rings_le_lem_1128)
    exact ⟨by rw [g1, fix _ polynomial_rings_le_lem_1128, sub_self, Matrix.mul_zero],
      hf ▸ sub_mem a3 (Submodule.smul_mem _ _ (matrix_linear_mem_of_submodule_lem_56 ht.2.2.2 polynomial_rings_le_lem_1128 (matrix_linear_mem_lem_2820 f)))⟩
  obtain ⟨hPQ, γ₀, b, c, h_step_hyp_46566, eγ⟩ := (log_sum_prod_exists_lem g r).2.2.1 γ hγ
  have mvpoly_poly_submodule_exists_lem_6 := ((sqrtNormIntegralDef g).2.1 γ₀).1
  have hcs : ((2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ)).IsSymm := by
    obtain ⟨γ', -, b', c', hc', e⟩ := (((log_sum_prod_exists_lem g r).1 ℚ).1 _).1 hPQ
    rw [eγ] at e
    obtain ⟨-, e1, -, e2⟩ := fromBlocks_inj.1 ((reindex _ _).injective e)
    have matrix_linear_eq_lem_9940 := (fromBlocks_inj.1 e2).2.1
    rw [(fromCols_inj e1).2, sub_left_inj] at matrix_linear_eq_lem_9940
    rwa [matrix_linear_eq_lem_9940]
  have hb := ArtinGaloisNs846.map b
  have h_mem_hyp_3966 := ArtinGaloisNs846.map c
  have h_step_hyp_56664 : ArtinGaloisNs846 (combinatoricsGraphDef_32 γ₀.1) := ArtinGaloisNs846.map γ₀.1
  rw [← h_step_hyp_46566] at hcomm
  generalize b.map (Int.cast : ℤ → ℚ) = b₁ at eγ hb
  generalize c.map (Int.cast : ℤ → ℚ) = c₁ at eγ h_mem_hyp_3966 hcs
  generalize combinatoricsGraphDef_32 γ₀.1 = γ₁ at eγ mvpoly_poly_submodule_exists_lem_6 h_step_hyp_56664 hcomm
  obtain ⟨z0, IsSchemesCurvesNeZeroPred10, -⟩ := (abelian_heights_eq_lem_2914 g r).1 T₀ h0.1
  have e1 := ((abelian_heights_eq_lem_2914 g r).2.1 (tau_2 T₀) h0.1.2 (polynomial_rings_eq_lem_2610 T₀) _ IsSchemesCurvesNeZeroPred10).2.2.2.2 γ₁ mvpoly_poly_submodule_exists_lem_6 b₁ _ hcs
  rw [z0, ← eγ, ← (sqrtNormIntegralDef (g + r)).1] at e1
  have hsy : (matrixLinearDef_1370 T₀ + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 ((2 : ℚ)⁻¹ • c₁) + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b₁) (toR γ₁ * polynomial_rings_eq_lem_2610 T₀))).IsSymm := by
    refine IsSchemesCurvesNeZeroPred10.add (IsSymm.map ((hcs.map _).add (IsSymm.smul ?_ _)) _)
    simp only [Matrix.IsSymm, matrixLinearDef_962, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  obtain ⟨-, -, ev, sum_eq_lem_1098, -⟩ := (abelian_heights_eq_lem_2914 g r).2.1 _ (((sqrtNormIntegralDef g).2.2.2 γ₁ mvpoly_poly_submodule_exists_lem_6).2 (tau_2 T₀) h0.1.2).1 (toR γ₁ * polynomial_rings_eq_lem_2610 T₀ + submoduleMatrixMatrixDef_2 b₁) _ hsy
  rw [← e1] at ev sum_eq_lem_1098
  generalize arithmeticAction γ.1 T₀ = T₁ at ev sum_eq_lem_1098 hT₁ complexAnalyticDef_86 matrix_det_eq_lem_252 hA
  obtain ⟨-, a2, a3⟩ := (ad T₀ h0.1).1 h0
  have hu : submoduleMatrixMatrixDef_2 γ₁ * (polynomial_rings_eq_lem_2610 T₀ - submoduleMatrixMatrixDef_2 b₀) ∈ submoduleMatrixSubmoduleDef ℝ U := by
    refine matrix_linear_mem_of_submodule_matrix_lem_44 ⟨⟨fun y => submoduleMatrixMatrixDef_2 γ₁ * y, Matrix.mul_add _⟩, fun a y => Matrix.mul_smul _ a y⟩ _ (fun x hx => ?_) _ a2
    have : γ₁ * x = MatrixLinearNs98 P (γ₁ * x) := by
      conv_lhs => rw [← p2 x hx]
      simp only [MatrixLinearNs98, Matrix.mul_sum, ← Matrix.mul_assoc, hcomm _ (core_arithmetic_ne_zero_lem_70 _ _).2]
    change submoduleMatrixMatrixDef_2 γ₁ * submoduleMatrixMatrixDef_2 x ∈ _
    rw [← matrix_eq_lem_2850, this]
    exact submodule_matrix_mem_lem_40 ℝ (p1 _)
  have hv1 : polynomial_rings_eq_lem_2610 T₁ - submoduleMatrixMatrixDef_2 b₀ = submoduleMatrixMatrixDef_2 γ₁ * (polynomial_rings_eq_lem_2610 T₀ - submoduleMatrixMatrixDef_2 b₀) + submoduleMatrixMatrixDef_2 (γ₁ * b₀ + b₁ - b₀) := by
    rw [ev, matrix_eq_lem_1226, matrix_eq_lem_938, matrix_eq_lem_2850, Matrix.mul_sub]
    change submoduleMatrixMatrixDef_2 γ₁ * polynomial_rings_eq_lem_2610 T₀ + _ - _ = _
    abel
  obtain ⟨g1, g2⟩ := ge T₁ hT₁ hA
  have hb' : γ₁ * b₀ + b₁ - b₀ ∈ U := by
    by_contra hn
    obtain ⟨l, h_eq_hyp_8362, h_eq_hyp_5744, h_step_hyp_9928⟩ := (h₂ N).2 U _ sU hn
    have d := norm_le_of_matrix_lem_44 l _ q hq (by
      rw [smul_sub, smul_add, ← Matrix.mul_smul]; exact ((h_step_hyp_56664.mul hI).add (hb.smul q)).core_arithmetic_prop_lem_12 hI) h_eq_hyp_5744
    generalize γ₁ * b₀ + b₁ - b₀ = b' at hv1 d
    rw [← IsNormLePred22, hv1, tensor_liouville_eq_lem_414, map_add, fix _ (submodule_abs_mem_of_matrix_lem_4 hu), matrix_eq_lem_1002, artin_galois_le_lem_2152, add_sub_add_left_eq_sub, ← matrix_eq_lem_2004, ← matrix_eq_lem_1002] at g1
    have s1 := core_arithmetic_prop_lem_3424 abelian_heights_eq_lem_2914 (τ := tau_2 T₁) hT₁.2 (submoduleMatrixMatrixDef_2 (b' - MatrixLinearNs98 P b')) hX hg' (by positivity) (artin_galois_le_lem_50 complexAnalyticDef_86 x1) (η := X ^ 10 * ε) fun i j =>
      g1 ▸ matrix_det_eq_lem_252 _ _ (hem.1 i j) (fun T hT => (hfb T hT).1 i j) fun T hT => by rw [(deg_abs_eq_lem_6 T hT).1]; rfl
    have s2 := norm_le_of_matrix_card_lem hX (by positivity) hg hr (artin_galois_le_lem_50 h_eq_hyp_8362 core_arithmetic_le_lem_5916) s1
    rw [matrix_eq_lem_1002, matrix_eq_lem_2004, map_sub, submodule_matrix_eq_zero_lem_2 l (MatrixLinearNs98 P b'), h_step_hyp_9928 _ (p1 _), Rat.cast_zero, sub_zero] at s2
    exact small 17 (by norm_num) (d.trans ((mul_le_mul hqX s2 (norm_nonneg _) (by linarith)).trans (le_of_eq (by ring))))
  have matrix_linear_eq_lem_4296 : polynomial_rings_eq_lem_2610 T₁ - submoduleMatrixMatrixDef_2 b₀ ∈ submoduleMatrixSubmoduleDef ℝ U := hv1 ▸ add_mem hu (submodule_matrix_mem_lem_40 ℝ hb')
  refine (ad T₁ hT₁).2 ⟨hA, matrix_linear_eq_lem_4296, ?_⟩
  have polynomial_rings_le_lem_1128 := submodule_abs_mem_of_matrix_lem_4 matrix_linear_eq_lem_4296
  have polynomial_rings_le_lem_1056 := matrix_linear_mem_of_submodule_lem_56 ht.2.2.2 (p := coeff_deg_sum_mem_lem (γ₁ * b₀ + b₁ - b₀)) (submodule_matrix_mem_lem_40 ℂ hb') (submodule_abs_mem_of_matrix_lem_4 hu)
  rw [IsNormLePred22] at polynomial_rings_le_lem_1128
  obtain ⟨f, hf⟩ := g2 (fix _ polynomial_rings_le_lem_1128)
  rw [cS] at a3 sum_eq_lem_1098 ⊢
  have matrix_eq_zero_lem_168 : (coeff_deg_sum_mem_lem γ₁)ᵀ * J (Fin g) ℂ * coeff_deg_sum_mem_lem γ₁ = J (Fin g) ℂ := by
    have := congrArg coeff_deg_sum_mem_lem (SymplecticGroup.mem_iff'.1 mvpoly_poly_submodule_exists_lem_6)
    rwa [matrix_eq_lem_2252, matrix_eq_lem_2252, show coeff_deg_sum_mem_lem (J (Fin g) ℚ) = J (Fin g) ℂ from abs_lt_lem_276 (Rat.castHom ℂ)] at this
  have artin_galois_exists_lem_488 : ∀ p p' : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ, coeff_deg_sum_mem_lem (matrixDef_206 ℚ p p') = matrixDef_206 ℂ (coeff_deg_sum_mem_lem p) (coeff_deg_sum_mem_lem p') := matrix_linear_eq_lem_6560 (Rat.castHom ℂ)
  have key : matrixLinearDef_1370 T₁ - (coeff_deg_sum_mem_lem c₀ + (2 : ℂ)⁻¹ • matrixDef_206 ℂ (coeff_deg_sum_mem_lem b₀) (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T₁))) =
      matrixLinearDef_1370 T₀ - (coeff_deg_sum_mem_lem c₀ + (2 : ℂ)⁻¹ • matrixDef_206 ℂ (coeff_deg_sum_mem_lem b₀) (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T₀))) +
      (2 : ℂ)⁻¹ • matrixDef_206 ℂ (coeff_deg_sum_mem_lem (γ₁ * b₀ + b₁ - b₀)) (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 γ₁ * (polynomial_rings_eq_lem_2610 T₀ - submoduleMatrixMatrixDef_2 b₀))) +
      coeff_deg_sum_mem_lem ((2 : ℚ)⁻¹ • (c₁ + matrixDef_206 ℚ b₁ (γ₁ * b₀) - matrixDef_206 ℚ b₀ (γ₁ * b₀ + b₁))) := by
    rw [sum_eq_lem_1098, ev, show toR γ₁ = submoduleMatrixMatrixDef_2 γ₁ from rfl]
    simp only [tensor_liouville_eq_lem_414, matrix_eq_lem_692, matrix_eq_lem_682, matrix_eq_lem_1002, matrix_eq_lem_1556, matrix_eq_lem_2004, matrix_eq_lem_2252, matrix_eq_lem_1030, artin_galois_exists_lem_488, Matrix.mul_sub, map_add, map_sub,
      LinearMap.add_apply, LinearMap.sub_apply, matrix_linear_eq_lem_3602 matrix_eq_zero_lem_168, matrix_linear_eq_zero_lem_718, Rat.cast_inv, Rat.cast_ofNat]
    module
  have polynomial_rings_exists_lem_148 := add_mem a3 (Submodule.smul_mem _ (2 : ℂ)⁻¹ polynomial_rings_le_lem_1056)
  rw [key] at hf ⊢
  refine add_mem polynomial_rings_exists_lem_148 (submodule_matrix_mem_lem_40 ℂ ?_)
  by_contra hn
  obtain ⟨l, h_eq_hyp_8362, h_eq_hyp_5744, h_step_hyp_9928⟩ := (h₃ N).2 L _ polynomialRingsDef_94 hn
  have d := norm_le_of_matrix_lem_44 l _ (2 * (q * q)) (by positivity) (by
    have := (((h_mem_hyp_3966.smul q).smul q).add ((matrix_linear_eq_lem_790 hb (h_step_hyp_56664.mul hI)).smul q)).core_arithmetic_prop_lem_12 (matrix_linear_eq_lem_790 hI ((h_step_hyp_56664.mul hI).add (hb.smul q)))
    convert this using 1
    simp only [Matrix.mul_smul, map_add, map_smul, LinearMap.smul_apply]
    push_cast
    module) h_eq_hyp_5744
  have s2 := matrix_det_eq_lem_252 _ (X ^ 3 * X ^ 14) (hem.2.card_abs_prod_le_lem l)
    (fun T hT => norm_le_of_matrix_card_lem hX (by positivity) hr hr (artin_galois_le_lem_50 h_eq_hyp_8362 core_arithmetic_le_lem_306) (hfb T hT).2) fun T hT => matrix_linear_eq_zero_of_submodule_matrix_lem_2 h_step_hyp_9928 _ (deg_abs_eq_lem_6 T hT).2
  rw [hf, map_sub, map_add, matrix_linear_eq_zero_of_submodule_matrix_lem_2 h_step_hyp_9928 _ polynomial_rings_exists_lem_148, matrix_linear_eq_zero_of_submodule_matrix_lem_2 h_step_hyp_9928 _ (Submodule.smul_mem _ _ (matrix_linear_mem_of_submodule_lem_56 ht.2.2.2 polynomial_rings_le_lem_1128 (matrix_linear_mem_lem_2820 f))),
    zero_add, sub_zero] at s2
  refine small 20 le_rfl (d.trans ((mul_le_mul (b := X * (X * X)) ?_ s2 (norm_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))))
  push_cast
  gcongr

end OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840
