import Proofs.CoreArithmetic.MatrixLinearNs1854CoreArithmeticExists
import Proofs.MatrixLinear.CoreArithmeticNs2394PolyNormAbs
import Proofs.CombinatoricsGraph.MatrixLinearNs1840CoreArithmeticNs170
import Proofs.ComplexAnalytic.OptimalSubvarietiesArtinGaloisNs1316
set_option autoImplicit false
noncomputable section
section
namespace OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 MatrixLinearNs2678 CoreArithmeticNs908 MatrixLinearNs42 ConvexMeasureNs1988 ConvexMeasureNs104 Eqv complexAnalyticDef_72)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MatrixLinearNs2372.ComplexAnalyticNs108.G
theorem matrix_linear_prop_lem_2480 (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_5530 : ArtinGaloisNs2432) (artin_galois_eq_lem_4184 : MatrixLinearNs1854.IsCoreArithmeticExistsPred248) (matrix_linear_le_lem_2088 : ComplexAnalyticNs108.IsMatrixLinearExistsPred508) (sum_exists_lem_330 : ComplexAnalyticNs108.IsDiffExistsPred)
    (matrix_linear_eq_lem_6368 : ComplexAnalyticNs108.IsPolynomialRingsExistsPred228) : IsSubmoduleAbsExistsPred74 := by
  intro g r R₀ hF₀
  obtain ⟨κ, k₁, hκ⟩ := artin_galois_eq_lem_4184 g 1 one_pos R₀ hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 hF₀.core_arithmetic_mem_lem_6 (by
    rw [inv_one]; exact Nat.one_le_cast.2 (le_trans (by norm_num) hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134))
  obtain ⟨C, k₂, hC, hT⟩ := matrix_linear_le_lem_2088 g R₀ hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 hF₀.core_arithmetic_mem_lem_6
  obtain ⟨cF, k₃, hF⟩ := sum_exists_lem_330 g R₀ hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 hF₀.core_arithmetic_mem_lem_6
  obtain ⟨c₂, k₄, h₂⟩ := matrix_linear_eq_lem_6368 g R₀ hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 hF₀.core_arithmetic_mem_lem_6
  obtain ⟨e, h_le_hyp_6352, he⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_288 C (2 * κ + 4)
  refine ⟨(e + 1) * (2 * cF + 1 + c₂), (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 13) k₁)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.CoreArithmeticNs580.coreArithmeticDef_56 (j := j) (zero_le_one.trans hC) (CoreArithmeticNs1418.core_arithmetic_le_lem_6560 (k := 13) k₂)
    have polynomial_rings_eq_lem_4406 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 13) k₃)
    have polynomial_rings_eq_lem_3516 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 13) k₄)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 13) hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 ?_)
    rw [h_le_hyp_6352]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible exact polynomial_rings_eq_lem_4406 _
      | with_reducible exact polynomial_rings_eq_lem_3516 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), ?_⟩
  clear k₁ k₂ k₃ k₄ h_le_hyp_6352 hF₀
  intro Γ _ ρ π 𝒯 A B ε N 𝔥 𝔮 T₀ F hA hB hN hS mvpoly_poly_submodule_exists_lem_6 hq h0 hm hb hact matrix_det_eq_lem_252 hε polynomial_rings_eq_of_mvpoly_poly_lem_560
  have matrix_linear_prop_lem_2132 : ∀ τ, MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 τ → MatrixLinearNs2372.ArtinGaloisNs1668 𝔥 τ := fun τ h => ((val_fld_5530 g τ).2.1 𝔥 h).1
  have a0 := hq _ h0
  obtain ⟨N', hD, hN'⟩ := (hκ 𝔥 _ (matrix_linear_prop_lem_2132 _ a0)).2 N (by positivity) fun x hx => Submodule.span_mono (by
    rintro y ⟨h1, z, h2, h3⟩
    exact ⟨h1, z, h3.symm, fun i j => by exact_mod_cast h2 i j⟩) (mvpoly_poly_submodule_exists_lem_6 hx)
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := ((core_arithmetic_le_lem_6338 g 𝔥 _ (matrix_linear_prop_lem_2132 _ a0)).2.2.2.1 N').1 hD
  have x1 : B ≤ B ^ (e + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have polynomial_rings_eq_lem_3516 : AbelianHeightsNs314 (B ^ (e + 1)) v := by
    refine artin_galois_le_lem_50 ((hT 𝔥 _ N' v (matrix_linear_prop_lem_2132 _ a0) core_arithmetic_eq_lem_15176).2.2.1 B (by linarith) hb.2.2.1)
      (le_trans ?_ ((he B hB).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))))
    have : (N' : ℝ) ≤ B ^ (2 * κ) := by
      rw [pow_mul]; exact hN'.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) κ)
    rw [pow_add, ← mul_assoc]
    gcongr
  rw [pow_mul] at polynomial_rings_eq_of_mvpoly_poly_lem_560
  generalize B ^ (e + 1) = X at x1 polynomial_rings_eq_lem_3516 polynomial_rings_eq_of_mvpoly_poly_lem_560
  have hX : 2 ≤ X := hB.trans x1
  obtain ⟨Φ, hΦ, h_eq_hyp_5178⟩ := hF (ComplexAnalyticNs108.submoduleDef_244 v)
  have hw : ∀ T ∈ absDef_574 g r, MatrixLinearNs1428.mvpolyPolySuppDef_10 (tau_2 T) ∈ ArtinGaloisNs2080 g ∧ IsAbsExistsPred380 (MatrixLinearNs1428.mvpolyPolySuppDef_10 (tau_2 T)) = artinGaloisDef_132 (tau_2 T) := fun T hT => by
    have e1 := (core_arithmetic_eq_lem_9840 g).1 (tau_2 T) hT.2
    exact ⟨by change sym _ ∈ absDef_314 g; rw [e1]; exact hT.2, congrArg artinGaloisDef_132 e1⟩
  have key := h₂ Γ (fun _ => π) 𝒯 A X (X ^ cF * (X ^ cF * X * ε)) v F hA hX
    (fun γ hγ => ⟨artin_galois_le_lem_50 (hS γ hγ).1 x1, artin_galois_le_lem_50 (hS γ hγ).2 x1⟩) polynomial_rings_eq_lem_3516 _ hm (artin_galois_le_lem_50 hb.2.2.1 x1)
    (hT 𝔥 _ N' v (matrix_linear_prop_lem_2132 _ a0) core_arithmetic_eq_lem_15176).1 (le_trans (le_of_eq (by ring)) polynomial_rings_eq_of_mvpoly_poly_lem_560) fun γ ⟨L, abelianHeightsDef_260, complexAnalyticDef_38⟩ => by
      obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_det_eq_lem_252 γ ⟨L, abelianHeightsDef_260.trans (by nlinarith), complexAnalyticDef_38⟩
      rw [← hact, ← (hw _ mvpoly_poly_eq_lem_1986.1).2]
      refine ((h_eq_hyp_5178 _ (hw _ mvpoly_poly_eq_lem_1986.1).1).2 X _ hX (by rw [(hw _ mvpoly_poly_eq_lem_1986.1).2]; exact artin_galois_le_lem_50 mvpoly_poly_eq_lem_1986.2.2.1 x1)).2 fun p q => ?_
      refine polynomial_rings_eq_lem_4406 (fun T => Φ (MatrixLinearNs1428.mvpolyPolySuppDef_10 (tau_2 T)) p q) _
        (fun T hT => (hΦ p q).comp (differentiable_pi.2 fun a => hT _ _))
        (fun T hT => ((h_eq_hyp_5178 _ (hw _ hT.1).1).2 X X hX (by rw [(hw _ hT.1).2]; exact artin_galois_le_lem_50 hT.2.2.1 x1)).1
          (matrix_iff_lem_2.2 polynomial_rings_eq_lem_3516) p q) fun T h => ?_
      rw [(h_eq_hyp_5178 _ (hw _ h.1).1).1 (by rw [(hw _ h.1).2]; exact (hT 𝔥 _ N' v (matrix_linear_prop_lem_2132 _ (hq T h)) core_arithmetic_eq_lem_15176).1)]
      rfl
  intro τ hτ
  obtain ⟨-, -, d1, d2, -⟩ := (val_fld_5530 g _).2.1 𝔥 a0
  exact (d2 _).1 ((d1 _).2 ⟨F.mem τ hτ false, a0.2.1,
    ((core_arithmetic_le_lem_2090 g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N' v (matrix_linear_prop_lem_2132 _ a0) core_arithmetic_eq_lem_15176).2.2.2.1 _ (key τ hτ))⟩)
end OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840
end
section
namespace OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 MatrixLinearNs2678 CoreArithmeticNs908 MatrixLinearNs42 ConvexMeasureNs1988 ConvexMeasureNs104 Eqv complexAnalyticDef_72)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MatrixLinearNs2372.ComplexAnalyticNs108.G
theorem matrix_linear_eq_lem_2586 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (adm : IsMatrixLinearIffPred118) (card_le_of_mvpoly_poly_lem_20 : IsNcardAbsExistsPred44) (norm_abs_le_lem_58 : IsSubmoduleExistsPred48) : IsSubmoduleAbsExistsPred14 := by
  intro g r R₀ hF₀
  obtain ⟨e₁, k₁, h₁⟩ := norm_abs_le_lem_58 g r R₀ hF₀
  obtain ⟨e₂, k₂, h₂⟩ := card_le_of_mvpoly_poly_lem_20 (artinGaloisDef_1040 g) (Fin r) R₀ hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hF₀.c (by omega) (by omega))
  obtain ⟨e₃, k₃, h₃⟩ := card_le_of_mvpoly_poly_lem_20 (Fin r) (Fin r) R₀ hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 (by
    rw [Fintype.card_fin]; exact hF₀.c (by omega) (by omega))
  obtain ⟨e₄, k₄, h₄⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_288 (Fintype.card (artinGaloisDef_1040 g) + Fintype.card (Fin r)) 0
  refine ⟨(1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) * 21, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 11) k₁)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 11) k₂)
    have polynomial_rings_eq_lem_4406 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 11) k₃)
    have polynomial_rings_eq_lem_3516 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 11 hF₀.core_arithmetic_mem_lem_6)
    have polynomial_rings_exists_lem_690 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 11 hF₀.r)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 11) hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 ?_)
    rw [k₄, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible exact polynomial_rings_eq_lem_4406 _
      | with_reducible exact polynomial_rings_eq_lem_3516 _
      | with_reducible exact polynomial_rings_exists_lem_690 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), ?_⟩
  clear k₁ k₂ k₃ k₄ hF₀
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
end
section
namespace OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 MatrixLinearNs2678 CoreArithmeticNs908 MatrixLinearNs42 ConvexMeasureNs1988 ConvexMeasureNs104 Eqv complexAnalyticDef_72)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MatrixLinearNs2372.ComplexAnalyticNs108.G
theorem log_exp_le_lem_146 (c₀ p R₀ : ℕ) (hR₀ : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (k₁ : c₀ ≤ R₀) (k₂ : p ≤ R₀) : ∃ m c : ℕ, m ≤ CoreArithmeticNs1418.E 1 R₀ ∧ c ≤ CoreArithmeticNs1418.E 1 R₀ ∧
    ∀ Y Z R : ℝ, 2 ≤ Y → Y ≤ Z → Real.exp (-Y) ≤ R → ∃ Q J : ℕ, 0 < Q ∧ J ≤ Q ∧
    (∀ j < J, (j : ℝ) / Q ≤ R / 18) ∧ (Y + Real.log Q) ^ c₀ ≤ Z ^ c ∧ (Y + Real.log Q) ^ c₀ ≤ Real.exp Z ^ (m + 1) ∧
    (Real.exp Z ^ (m + 1)) ^ p * Real.exp Z ≤ J := by
  obtain ⟨k, k₃, hk⟩ := ComplexAnalyticNs108.matrix_linear_exists_lem_812 (c₀ * p) (c₀ * p + p + 7)
  obtain ⟨D, hD⟩ : ∃ D, D = ((k + 1) * c₀ + 1) * p + 1 := ⟨_, rfl⟩
  have h_eq_hyp_8532 : (D + 6 : ℝ) ≤ 2 ^ k := by
    have : D + 6 ≤ 2 ^ k := le_trans (le_of_eq (by rw [hD]; ring)) hk
    exact_mod_cast this
  obtain ⟨c, k₄, hc⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_288 ((D + 6) ^ c₀) c₀
  refine ⟨(k + 1) * c₀, c, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 k₁)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 k₂)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR₀ ?_)
    rw [k₃]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 k₁)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 0 k₂)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 0) hR₀ ?_)
    rw [k₄, hD, k₃]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun Y Z R hY h_step_hyp_5020 polynomial_rings_eq_lem_3516 => ?_⟩
  clear k₁ k₂ k₃ k₄ hR₀
  have hR : 0 < R := (Real.exp_pos _).trans_le polynomial_rings_eq_lem_3516
  set E := Real.exp Z with h_exp_le_hyp_114
  have h_step_hyp_29334 : Z + 1 ≤ E := Real.add_one_le_exp Z
  have val_fld_2826 : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 h_step_hyp_5020
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with matrix_eq_zero_lem_168
  have witt_subspace_eq_lem_336 : 18 * E ≤ q := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have ConvexMeasureNs1902 : 0 < J := Nat.ceil_pos.2 (by positivity)
  have h_ne_zero_hyp_604 : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 ConvexMeasureNs1902
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have core_arithmetic_exists_lem_182 : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have CoreArithmeticNs820 : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ val_fld_2826
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp h_ne_zero_hyp_604, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul core_arithmetic_exists_lem_182 CoreArithmeticNs820 (Nat.cast_nonneg _) (by positivity)
  have polynomial_rings_le_lem_1128 : (Y + Real.log (q * J : ℕ)) ^ c₀ ≤ ((D + 6) * Z) ^ c₀ :=
    pow_le_pow_left₀ (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _
  refine ⟨q * J, J, mul_pos q0 ConvexMeasureNs1902, Nat.le_mul_of_pos_left J q0, fun j hj => ?_, polynomial_rings_le_lem_1128.trans ?_, polynomial_rings_le_lem_1128.trans ?_, ?_⟩
  · have h4 : 1 ≤ R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul polynomial_rings_eq_lem_3516 hYE (Real.exp_pos _).le hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ h_ne_zero_hyp_604, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  · rw [mul_pow]
    exact hc Z (by linarith)
  · refine le_trans ?_ (pow_le_pow_right₀ val_fld_2826 (Nat.le_succ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) ?_ _
    rw [pow_succ]
    exact mul_le_mul (h_eq_hyp_8532.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) (by linarith) (by linarith)
      (by positivity)
  · rw [← pow_mul, ← pow_succ, ← hD]
    exact Nat.le_ceil _
theorem submodule_exists_lem_64 (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (val_fld_2816 : IsMatrixLinearMemPred62) (val_fld_4138 : IsMatrixLinearIffPred74) (ms : IsAbsExistsPred86) (g r : ℕ) (c : ℝ) (hc : 0 < c) (R₀ : ℕ)
    (hF₀ : ArtinGaloisNs1316 (g + r) R₀) (hc₀ : c⁻¹ ≤ R₀) : ∃ e : ℕ, e ≤ CoreArithmeticNs1418.E 25 R₀ ∧
    ∀ (𝔩 : Lie (g + r)) T N, IsSubmoduleMatrixAbsLePred c T → OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T → OptimalSubvarieties.ConvexMeasureNs1540 𝔩 T → MatrixLinearNs466 𝔩 N →
      ∃ q v₀ s₀ 𝔥 U L, MatrixLinearNs1280 ((N + 2) ^ e) q v₀ s₀ 𝔥 U L 𝔩 := by
  obtain ⟨e, k₁, he⟩ := ms g r c hc R₀ hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 hF₀.core_arithmetic_mem_lem_6 hF₀.r hc₀
  refine ⟨e, k₁, fun 𝔩 T N h1 h2 h3 h4 => ?_⟩
  obtain ⟨q, v₀, s₀, h_step_hyp_27536, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7, core_arithmetic_le_lem_6554, artin_galois_le_lem_2288, h_step_hyp_32394, h_eq_hyp_9562⟩ := he 𝔩 T N h1 h2 h4
  have hα : IsMatrixLinearMemPred2 (combinatorics_graph_eq_lem_20 1 (matrixMatrixDef_222 q v₀) (matrixMatrixDef_222 q s₀)) := (((log_sum_prod_exists_lem g r).1 ℚ).1 _).2 ⟨1, one_mem _, _, _, (a3.map _).smul _, rfl⟩
  have hu : IsUnit (combinatorics_graph_eq_lem_20 1 (matrixMatrixDef_222 q v₀) (matrixMatrixDef_222 q s₀)).det := SymplecticGroup.symplectic_det hα.1
  have h_eq_hyp_5934 : MatrixLinearNs2372.CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 1 (matrixMatrixDef_222 q v₀) (matrixMatrixDef_222 q s₀)) h_step_hyp_27536 𝔩 := polynomial_rings_exists_lem_148
  have mvpoly_poly_eq_lem_1986 := (((val_fld_2816 g r _ (val_fld_2816 g r _ hα).1).2.2.2 𝔩 h_step_hyp_27536 fun A => by
    rw [h_eq_hyp_5934, nonsing_inv_nonsing_inv _ hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
      Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]).2.2 T h1.1).2.1 h3
  obtain ⟨polynomial_rings_eq_lem_4406, -, polynomial_rings_eq_lem_3516, -⟩ := (val_fld_4138 g r T h1.1).2.2.1 h_step_hyp_27536 mvpoly_poly_eq_lem_1986.2.1 a7
  exact ⟨q, v₀, s₀, _, _, _, a1, a2, a3, fun i j => by exact_mod_cast polynomial_rings_le_lem_1128 i j, fun i j => by exact_mod_cast polynomial_rings_le_lem_1056 i j, polynomial_rings_eq_lem_4406,
    polynomial_rings_eq_lem_3516 (core_arithmetic_le_lem_6554 h3) ▸ h_eq_hyp_5934, artin_galois_le_lem_2288, h_step_hyp_32394, h_eq_hyp_9562⟩
theorem matrix_linear_prop_lem_848 (red : IsComplexAnalyticExistsPred52) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (prop_fld_68 : MatrixLinearNs1428.CoreArithmeticNs2978) (matrix_linear_eq_lem_2406 : ComplexAnalyticNs108.IsNormMemPred2) (matrix_linear_le_lem_506 : ComplexAnalyticNs108.IsComplexAnalyticExistsPred14) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_5106 : IsMatrixLinearIffPred6)
    (val_fld_2816 : IsMatrixLinearMemPred62) (val_fld_4138 : IsMatrixLinearIffPred74) (ms : IsAbsExistsPred86) (matrix_linear_eq_lem_2898 : IsMatrixLinearMemPred68) (core_arithmetic_lt_lem_330 : IsAbsExistsPred18) (IsCoreArithmeticEqPred2272 : IsComplexAnalyticExistsPred16) (matrixLinearDef_1320 : IsSubmoduleExistsPred58) (card_le_of_mvpoly_poly_lem_20 : IsNcardAbsExistsPred44) : IsExpCardExistsPred4 := by
  classical
  intro g r c₀ R₀ hF₀ k₀
  obtain ⟨c, k₁, hc, h_step_hyp_26672⟩ := red g R₀ hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 hF₀.core_arithmetic_mem_lem_6
  obtain ⟨_, -, hE⟩ := matrix_linear_le_lem_506 (g + r)
  obtain ⟨artinGaloisDef_92, k₂, hB⟩ := core_arithmetic_lt_lem_330 g r R₀ hF₀
  obtain ⟨coreArithmeticDef_1016, k₃, hR⟩ := IsCoreArithmeticEqPred2272 g r c hc _ (hF₀.up 1) k₁
  obtain ⟨core_arithmetic_le_lem_5014, k₄, hM⟩ := submodule_exists_lem_64 log_sum_prod_exists_lem val_fld_2816 val_fld_4138 ms g r c hc _ (hF₀.up 1) k₁
  obtain ⟨e, h_le_hyp_6352, s1, s2⟩ := matrixLinearDef_1320 g r R₀ hF₀
  obtain ⟨polynomialRingsDef_244, h_step_hyp_1334, hC⟩ := card_le_of_mvpoly_poly_lem_20 (artinGaloisDef_1040 (g + r)) (artinGaloisDef_1040 (g + r)) R₀ hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 (by
    rw [Fintype.card_sum, Fintype.card_fin]; exact hF₀.sq)
  obtain ⟨a1, polynomial_rings_lt_lem_106⟩ : ∃ a, a = 2 * (artinGaloisDef_92 + 1) * coreArithmeticDef_1016 + 2 * core_arithmetic_le_lem_5014 := ⟨_, rfl⟩
  obtain ⟨a3, polynomial_rings_eq_lem_5864⟩ : ∃ a, a = ((a1 + 1 + 2) * (e + 1) + 2) * (e + 1) := ⟨_, rfl⟩
  have h_step_hyp_29718 : a3 ≤ CoreArithmeticNs1418.E 27 R₀ := (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 26) k₂)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 26) (matrixDef_724 k₃))
    have polynomial_rings_eq_lem_4406 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 26) (matrixDef_724 k₄))
    have polynomial_rings_eq_lem_3516 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 26) h_le_hyp_6352)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 26) hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 ?_)
    rw [polynomial_rings_eq_lem_5864, polynomial_rings_lt_lem_106]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible exact polynomial_rings_eq_lem_4406 _
      | with_reducible exact polynomial_rings_eq_lem_3516 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done))
  obtain ⟨m, c1, h_step_hyp_28790, h_step_hyp_3630, hp⟩ := log_exp_le_lem_146 c₀ ((a3 + 2) * polynomialRingsDef_244) (CoreArithmeticNs1418.E 27 R₀) (hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134.E 27) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 27 k₀) (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 26) k₂)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 26) (matrixDef_724 k₃))
    have polynomial_rings_eq_lem_4406 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 26) (matrixDef_724 k₄))
    have polynomial_rings_eq_lem_3516 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 26) h_le_hyp_6352)
    have polynomial_rings_exists_lem_690 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 26) h_step_hyp_1334)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 26) hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 ?_)
    rw [polynomial_rings_eq_lem_5864, polynomial_rings_lt_lem_106]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible exact polynomial_rings_eq_lem_4406 _
      | with_reducible exact polynomial_rings_eq_lem_3516 _
      | with_reducible exact polynomial_rings_exists_lem_690 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done))
  obtain ⟨c2, k', h2⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_288 (((m + 1) * a3 : ℕ) : ℝ) 1
  refine ⟨c1 + c2, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 28) h_step_hyp_29718)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 28) (matrixDef_724 h_step_hyp_28790))
    have polynomial_rings_eq_lem_4406 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 28) (matrixDef_724 h_step_hyp_3630))
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 28) hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 ?_)
    rw [k']
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible exact polynomial_rings_eq_lem_4406 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun Γ _ ρ π 𝒯 A a lam Y Z δ D hδ hb h_step_hyp_5020 => ?_⟩
  clear k₀ k₁ k₂ k₃ k₄ h_le_hyp_6352 h_step_hyp_1334 h_step_hyp_29718 h_step_hyp_28790 h_step_hyp_3630 k' hF₀
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := D.base
  have hY := D.two
  have val_fld_588 : 1 ≤ Z := by linarith
  obtain ⟨Q, J, q0, witt_subspace_eq_lem_336, ht, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := hp Y Z a.R hY h_step_hyp_5020 polynomial_rings_eq_lem_3516
  have h_step_hyp_29334 := Real.add_one_le_exp Z
  have x1 : Real.exp Z ≤ Real.exp Z ^ (m + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have core_arithmetic_le_lem_5742 : (Real.exp Z ^ (m + 1)) ^ a3 ≤ Real.exp (Z ^ (c1 + c2)) := by
    rw [← pow_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ val_fld_588 (by omega))
  generalize Real.exp Z ^ (m + 1) = X at matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208 x1 core_arithmetic_le_lem_5742
  have hX : 2 ≤ X := by linarith
  have hYX : Real.exp Y ≤ X := (Real.exp_le_exp.2 h_step_hyp_5020).trans x1
  have st : ∀ (N k l : ℕ), (N : ℝ) ≤ X ^ k → (((N + 2) ^ l : ℕ) : ℝ) ≤ X ^ ((k + 2) * l) := fun N k l h => by
    have h1 : 1 ≤ X ^ k := one_le_pow₀ (by linarith)
    have h2 := matrix_card_le_lem_32 hX k
    have h3 := matrix_card_le_lem_32 hX (k + 1)
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) l
  have matrix_linear_le_lem_2210 : ∀ N : ℕ, N ≤ (N + 2) ^ (e + 1) ∧ (N + 2) ^ e ≤ (N + 2) ^ (e + 1) := fun N =>
    ⟨(Nat.le_add_right N 2).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _), Nat.pow_le_pow_right (by omega) (by omega)⟩
  obtain ⟨WittSubspaceWeightNs10, n1, polynomial_rings_not_lem_24⟩ : ∃ N : ℕ, X ^ a1 ≤ N ∧ (N : ℝ) ≤ X ^ (a1 + 1) :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans
      (le_trans (by linarith [one_le_pow₀ (n := a1) (show (1 : ℝ) ≤ X by linarith)]) (matrix_card_le_lem_32 hX a1))⟩
  have convexMeasureDef_106 := st _ _ (e + 1) (st WittSubspaceWeightNs10 _ (e + 1) polynomial_rings_not_lem_24)
  rw [← polynomial_rings_eq_lem_5864] at convexMeasureDef_106
  have polynomial_rings_le_lem_1608 := (matrix_linear_le_lem_2210 WittSubspaceWeightNs10).1
  have polynomial_rings_le_lem_1756 := (matrix_linear_le_lem_2210 ((WittSubspaceWeightNs10 + 2) ^ (e + 1))).1
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / Q - a.c‖ = (j : ℝ) / Q := fun j => by
    rw [polynomial_rings_eq_lem_4406, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j < J, sum_mem_lem_1990 lam (a.β (j / Q)) ∈ 𝒯 ∧
      MatrixLinearNs1724 (combinatorics_graph_mem_lem_360 ⊥ (arithmeticAction δ.1 (sum_mem_lem_1990 lam (a.β (j / Q))))).toSubmodule (((WittSubspaceWeightNs10 + 2) ^ (e + 1) + 2) ^ (e + 1)) ∧
      ∃ (N : ℕ) (γ : IsMultiplicativeSpectrumPoint (g + r)), (N : ℝ) ≤ Z ^ (c1 + c2) ∧ MatrixLinearNs466 (combinatorics_graph_mem_lem_360 ⊥ (sum_mem_lem_1990 lam (a.β (j / Q)))) N ∧ MatrixLinearNs1276 γ ∧ AbelianHeightsNs314 WittSubspaceWeightNs10 γ.1 ∧
        AbelianHeightsNs314 WittSubspaceWeightNs10 γ⁻¹.1 ∧ ∃ q v₀ s₀ 𝔥 U L, MatrixLinearNs1280 WittSubspaceWeightNs10 q v₀ s₀ 𝔥 U L (combinatorics_graph_mem_lem_360 ⊥ (arithmeticAction γ.1 (arithmeticAction δ.1 (sum_mem_lem_1990 lam (a.β (j / Q)))))) := by
    intro j hj
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / Q := by positivity
    have h_step_hyp_14068 := mvpoly_poly_eq_lem_1986.1
    obtain ⟨m1, N, h_step_hyp_59498, h_le_hyp_7724⟩ := D.norm_le_lem_740 j Q q0 (hj.le.trans witt_subspace_eq_lem_336) (by linarith)
    have hball : (j : ℂ) / Q ∈ ball a.c a.R := by rw [mem_ball, dist_eq_norm, hnm]; linarith
    have ok := matrix_linear_exists_lem_260 core_arithmetic_eq_lem_9840 prop_fld_68 mvpoly_poly_eq_lem_1986 δ
    have e1 : Eqv ((a.R + ‖(j : ℂ) / Q - a.c‖) / (a.R - ‖(j : ℂ) / Q - a.c‖)) (sym (complexAnalyticDef_36 δ (a.β a.c)))
      (sym (complexAnalyticDef_36 δ (a.β (j / Q)))) := matrix_linear_eq_lem_2406 _ _ ok _ hball
    have polynomial_rings_lt_lem_158 : sym (complexAnalyticDef_36 δ (a.β a.c)) ∈ absDef_314 _ := ok.2.2 (mem_ball_self h_step_hyp_14068)
    have abelianHeightsDef_260 : complexAnalyticDef_36 δ (a.β (j / Q)) ∈ ArtinGaloisNs2080 _ := ok.2.2 hball
    rw [hnm] at e1
    have e2 := ((hE _ polynomial_rings_lt_lem_158).2.2.2 _ abelianHeightsDef_260).2
    have matrix_linear_eq_lem_9940 := (e2 2 one_le_two ((e2 _ (by rw [le_div_iff₀ (by linarith)]; linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]; linarith))).2.2.2.2.1 _ (polynomial_rings_eq_lem_4406 ▸ hb)
    have hX2 : 2 * X ≤ X ^ 2 := by nlinarith
    obtain ⟨u1, -, core_arithmetic_eq_lem_20322⟩ := hB lam _ abelianHeightsDef_260
    have wittMvpolyPolyDef_84 := (core_arithmetic_eq_lem_20322 (X ^ 2) (by linarith) (by linarith [D.sz]) (artin_galois_le_lem_50 matrix_linear_eq_lem_9940 (by linarith))).2
    rw [(hB lam _ (mvpoly_poly_eq_lem_1986.2.2 hball)).2.1 δ hδ] at u1 wittMvpolyPolyDef_84
    obtain ⟨γ, hγ, hr⟩ := (abelian_heights_eq_lem_2914 g r).2.2.2.2.2.2 c h_step_hyp_26672 _ u1
    have up : (X ^ 2) ^ artinGaloisDef_92 ≤ (X ^ 2) ^ (artinGaloisDef_92 + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
    obtain ⟨g1, g2⟩ := hR _ u1 γ ((X ^ 2) ^ (artinGaloisDef_92 + 1))
      (le_trans (by linarith) (le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)))
      ⟨artin_galois_le_lem_50 wittMvpolyPolyDef_84.1 up, artin_galois_le_lem_50 wittMvpolyPolyDef_84.2.1 up, artin_galois_le_lem_50 wittMvpolyPolyDef_84.2.2 up⟩ hγ hr
    have val_sum_le_lem_4 : ((X ^ 2) ^ (artinGaloisDef_92 + 1)) ^ coreArithmeticDef_1016 ≤ WittSubspaceWeightNs10 := by
      rw [← pow_mul, ← pow_mul, ← mul_assoc]
      exact (pow_le_pow_right₀ (by linarith) (by omega)).trans n1
    have mvpolyPolyDef_950 := (matrix_linear_eq_lem_2898 g r _ (D.mem m1)).2.2.2 δ hδ
    have h_eq_hyp_770 := (matrix_linear_eq_lem_2898 g r _ u1).2.2.2 γ hγ
    have matrix_linear_mem_lem_1776 := ((val_fld_2816 g r _ ((log_sum_prod_exists_lem g r).2.2.1 γ hγ).1).2.2.2 _ _ h_eq_hyp_770).1 γ rfl N
      (((val_fld_2816 g r _ ((log_sum_prod_exists_lem g r).2.2.1 δ hδ).1).2.2.2 _ _ mvpolyPolyDef_950).1 δ rfl N h_step_hyp_59498)
    have ad := (matrix_linear_eq_lem_2898 g r _ hr.1).1
    obtain ⟨q, v₀, s₀, 𝔥, U, L, hG⟩ := hM _ _ N hr (((val_fld_5106 g r).2.2 _ hr.1).2.2.1 _ ad).1 ad matrix_linear_mem_lem_1776
    have hG' := hG.mono (show (N + 2) ^ core_arithmetic_le_lem_5014 ≤ WittSubspaceWeightNs10 by
      have : ((N : ℝ) + 2) ^ core_arithmetic_le_lem_5014 ≤ WittSubspaceWeightNs10 := by
        refine le_trans ?_ ((pow_le_pow_right₀ (by linarith) (show 2 * core_arithmetic_le_lem_5014 ≤ a1 by omega)).trans n1)
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      exact_mod_cast this)
    have combinatoricsGraphDef_634 : (WittSubspaceWeightNs10 : ℝ) ≤ ((WittSubspaceWeightNs10 + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 polynomial_rings_le_lem_1608
    exact ⟨m1, matrix_linear_eq_of_matrix_lem_1150 (s2 _ γ _ _ (artin_galois_le_lem_50 g1 (val_sum_le_lem_4.trans combinatoricsGraphDef_634)) (artin_galois_le_lem_50 g2 (val_sum_le_lem_4.trans combinatoricsGraphDef_634)) h_eq_hyp_770
      (matrix_linear_eq_of_matrix_lem_1150 (s1 _ _ _ _ _ _ _ _ hG') (matrix_linear_le_lem_2210 WittSubspaceWeightNs10).2)) (matrix_linear_le_lem_2210 _).2, N, γ,
      (h_le_hyp_7724.trans core_arithmetic_exists_lem_182).trans (pow_le_pow_right₀ val_fld_588 (by omega)), h_step_hyp_59498, hγ, artin_galois_le_lem_50 g1 val_sum_le_lem_4, artin_galois_le_lem_50 g2 val_sum_le_lem_4, _, _, _, _, _, _, hG'⟩
  obtain ⟨𝒰, u1, core_arithmetic_eq_lem_20322⟩ := (hC (((WittSubspaceWeightNs10 + 2) ^ (e + 1) + 2) ^ (e + 1))).1
  obtain ⟨W, -, hW⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := Finset.range J)
    (f := fun j : ℕ => (combinatorics_graph_mem_lem_360 ⊥ (arithmeticAction δ.1 (sum_mem_lem_1990 lam (a.β (j / Q))))).toSubmodule) (t := 𝒰) (b := Real.exp Z)
    (fun j hj => core_arithmetic_eq_lem_20322 _ (key j (Finset.mem_range.1 hj)).2.1) ⟨⊥, core_arithmetic_eq_lem_20322 _ bot_le⟩ (by
      rw [Finset.card_range, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 u1).trans (st _ _ polynomialRingsDef_244 convexMeasureDef_106)) (Real.exp_pos _).le).trans core_arithmetic_exists_lem_1208)
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos Z).trans_le hW))
  refine ⟨combinatorics_graph_mem_lem_360 ⊥ (arithmeticAction δ.1 (sum_mem_lem_1990 lam (a.β (ideal_zmod_eventually_lem / Q)))), Finset.map ⟨fun j : ℕ => (j : ℂ) / Q, fun i j h => by
    exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 q0.ne')).1 h⟩ _, by rw [Finset.card_map]; exact hW, fun t h => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
  obtain ⟨f1, f2⟩ := Finset.mem_filter.1 hj
  obtain ⟨linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := Finset.mem_filter.1 hj0
  obtain ⟨linear_recurrence_eq_lem_486, -, N, γ, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem, q, v₀, s₀, 𝔥, U, L, core_arithmetic_eq_lem_21820⟩ := key j (Finset.mem_range.1 f1)
  have combinatoricsGraphDef_290 : (WittSubspaceWeightNs10 : ℝ) ≤ (((WittSubspaceWeightNs10 + 2) ^ (e + 1) + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 (polynomial_rings_le_lem_1608.trans polynomial_rings_le_lem_1756)
  exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact (hnm j).trans_le (ht j (Finset.mem_range.1 f1)), linear_recurrence_eq_lem_486,
    LieSubalgebra.toSubmodule_injective (f2.trans linear_recurrence_eq_lem_836.symm), N, _, γ, linear_recurrence_eq_lem_500, convexMeasureDef_106.trans core_arithmetic_le_lem_5742, linear_recurrence_eq_lem_320,
    (key ideal_zmod_eventually_lem (Finset.mem_range.1 linear_recurrence_eq_lem_228)).2.1, linear_recurrence_eq_lem_844, artin_galois_le_lem_50 linear_recurrence_eq_lem_372 combinatoricsGraphDef_290, artin_galois_le_lem_50 core_arithmetic_le_of_matrix_zmod_lem combinatoricsGraphDef_290, _, _, _, _, _, _, core_arithmetic_eq_lem_21820.mono (polynomial_rings_le_lem_1608.trans polynomial_rings_le_lem_1756)⟩
end OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840
end
section
namespace OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 MatrixLinearNs2678 CoreArithmeticNs908 MatrixLinearNs42 ConvexMeasureNs1988 ConvexMeasureNs104 Eqv complexAnalyticDef_72)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MatrixLinearNs2372.ComplexAnalyticNs108.G
theorem matrix_linear_prop_lem_242 (en : ComplexAnalyticNs108.IsPolynomialRingsExistsPred302) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (prop_fld_68 : MatrixLinearNs1428.CoreArithmeticNs2978) (matrix_linear_le_lem_506 : ComplexAnalyticNs108.IsComplexAnalyticExistsPred14) (ch : ComplexAnalyticNs108.PolynomialRingsMapsNs) (prop : ComplexAnalyticNs108.IsDiffCardNormEqZeroPred) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138)
    (val_fld_1812 : IsDetIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) (matrix_linear_eq_lem_2898 : IsMatrixLinearMemPred68) (core_arithmetic_lt_lem_330 : IsAbsExistsPred18) (fix : ArtinGaloisStruct484) (adm : IsMatrixLinearIffPred118) (c1 : IsSubmoduleAbsExistsPred74) (c2 : IsSubmoduleAbsExistsPred14) (matrix_linear_prop_lem_1626 : IsExpCardExistsPred4) (matrix_linear_eq_lem_3406 : coreArithmeticDef_2390) :
    IsSubmoduleExpExistsPred := by
  intro g r c₀ R₀ hF₀ k₀
  obtain ⟨C, k₁, hC, hE⟩ := en g R₀ hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 hF₀.core_arithmetic_mem_lem_6
  obtain ⟨_, -, h_exp_le_hyp_114⟩ := matrix_linear_le_lem_506 (g + r)
  obtain ⟨artinGaloisDef_92, k₂, hB⟩ := core_arithmetic_lt_lem_330 g r R₀ hF₀
  obtain ⟨c₁, k₃, h₁⟩ := c1 g r R₀ hF₀
  obtain ⟨c₂, k₄, h₂⟩ := c2 g r R₀ hF₀
  obtain ⟨coreArithmeticDef_2748, h_le_hyp_6352, hA⟩ := matrix_linear_prop_lem_1626 g r c₀ R₀ hF₀ k₀
  obtain ⟨c, h_step_hyp_1334, hc⟩ := ComplexAnalyticNs108.CoreArithmeticNs2394.exp_le_lem_448 (((c₁ + c₂) * (artinGaloisDef_92 + 1) * 2 : ℕ) : ℝ) (C + Fintype.card (artinGaloisDef_1040 (g + r)) + 2 * c₁ + 8)
    (2 * c₁ + 3) (Nat.cast_nonneg _) (by clear * - hC; positivity) (by clear * - hC; positivity) coreArithmeticDef_2748
  refine ⟨c * coreArithmeticDef_2748, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.CoreArithmeticNs580.coreArithmeticDef_56 (j := j) (zero_le_one.trans hC) (CoreArithmeticNs1418.core_arithmetic_le_lem_6560 (k := 29) k₁)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 29) k₂)
    have polynomial_rings_eq_lem_4406 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 29) k₃)
    have polynomial_rings_eq_lem_3516 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 29) k₄)
    have polynomial_rings_exists_lem_690 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 29) h_le_hyp_6352)
    have core_arithmetic_le_lem_4402 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 29 hF₀.s)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 29) hF₀.matrix_linear_mem_of_mvpoly_poly_lem_134 ?_)
    rw [h_step_hyp_1334, Fintype.card_sum, Fintype.card_fin]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible exact polynomial_rings_eq_lem_4406 _
      | with_reducible exact polynomial_rings_eq_lem_3516 _
      | with_reducible exact polynomial_rings_exists_lem_690 _
      | with_reducible exact core_arithmetic_le_lem_4402 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun Γ _ ρ π 𝒯 A a lam Y δ D hδ hb => ?_⟩
  clear k₀ k₁ k₂ k₃ k₄ h_le_hyp_6352 h_step_hyp_1334 hF₀
  have hY := D.two
  obtain ⟨h_step_hyp_5020, hnum⟩ := hc Y hY
  obtain ⟨𝔮, P, hP, core_arithmetic_eq_lem_7230⟩ := hA Γ ρ π 𝒯 A a lam Y (Y ^ c) δ D hδ hb h_step_hyp_5020
  obtain ⟨t₀, ht₀⟩ : P.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos _).trans_le hP))
  obtain ⟨hball, hT₀, h_step_hyp_50548, N, N', γ, hN, hN', h_step_hyp_45532, hSp, hγ, g1, g2, q, v₀, s₀, 𝔥, U, L, hG⟩ := core_arithmetic_eq_lem_7230 t₀ ht₀
  refine ⟨_, hT₀, N, N', by rwa [pow_mul], by rwa [pow_mul], h_step_hyp_45532, h_step_hyp_50548 ▸ hSp,
    matrix_linear_eq_lem_3406 g r c₀ Γ ρ π 𝒯 A a lam Y D _ hT₀ ?_⟩
  obtain ⟨h_step_hyp_7150, hc0, -⟩ := D.base
  obtain ⟨k, hk, hch⟩ := D.ch
  obtain ⟨k', hk'⟩ : ∃ k', k' = (c₁ + 1) * (k + 1) + 1 := ⟨_, rfl⟩
  have h_le_hyp_2840 : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₁ + 3) * Y) := (ComplexAnalyticNs108.CoreArithmeticNs2394.exp_exists_lem_6 k').trans (Real.exp_le_exp.2 (by
    have : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    rw [hk']; push_cast; nlinarith))
  have hW : 0 ≤ (Y ^ c) ^ coreArithmeticDef_2748 := by positivity
  obtain ⟨B, eB⟩ : ∃ B, B = Real.exp (2 * ((Y ^ c) ^ coreArithmeticDef_2748 + (C + Fintype.card (artinGaloisDef_1040 (g + r)) + 2 * c₁ + 8) * Y)) := ⟨_, rfl⟩
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := exp_le_lem_580 C _ _ Y c₁ k' N' hC (Nat.cast_nonneg _) hW hY h_le_hyp_2840 hN' eB
  obtain ⟨n, n1, polynomial_rings_not_lem_24⟩ : ∃ n : ℕ, n * 2 ^ k' ≤ P.card ∧ (1 / 4) ^ n * (B ^ (artinGaloisDef_92 + 1)) ^ (c₁ + c₂) ≤ 1 := by
    have hU : 0 ≤ (Y ^ c) ^ coreArithmeticDef_2748 + (C + Fintype.card (artinGaloisDef_1040 (g + r)) + 2 * c₁ + 8) * Y := by positivity
    generalize (Y ^ c) ^ coreArithmeticDef_2748 + (C + Fintype.card (artinGaloisDef_1040 (g + r)) + 2 * c₁ + 8) * Y = V at hU eB hnum
    refine ⟨⌈(((c₁ + c₂) * (artinGaloisDef_92 + 1) * 2 : ℕ) : ℝ) * V⌉₊, ?_, ?_⟩
    · have := (mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le h_le_hyp_2840 (by positivity) (by positivity)).trans
        (hnum.trans hP)
      exact_mod_cast this
    · have h1 := Nat.le_ceil ((((c₁ + c₂) * (artinGaloisDef_92 + 1) * 2 : ℕ) : ℝ) * V)
      generalize ⌈(((c₁ + c₂) * (artinGaloisDef_92 + 1) * 2 : ℕ) : ℝ) * V⌉₊ = n at h1 ⊢
      have h2 : (B ^ (artinGaloisDef_92 + 1)) ^ (c₁ + c₂) ≤ 4 ^ n := by
        rw [eB, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (le_trans (le_of_eq (by push_cast; ring)) h1)).trans ?_
        rw [← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ ≤ (1 / 4 : ℝ) ^ n * 4 ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
  clear eB hnum h_le_hyp_2840 hN' hW hP
  have x1 : B ≤ B ^ (artinGaloisDef_92 + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have core_arithmetic_le_lem_5742 : C * B ^ artinGaloisDef_92 * 1 ≤ B ^ (artinGaloisDef_92 + 1) := by
    rw [mul_one, pow_succ']; exact mul_le_mul_of_nonneg_right polynomial_rings_eq_lem_4406 (by positivity)
  have core_arithmetic_le_lem_5916 : B ^ artinGaloisDef_92 ≤ B ^ (artinGaloisDef_92 + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have matrix_linear_le_lem_2338 : ∀ e ≤ c₁ + c₂, (1 / 4) ^ n * (B ^ (artinGaloisDef_92 + 1)) ^ e ≤ 1 := fun e he =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) he) (by positivity)).trans polynomial_rings_not_lem_24
  obtain ⟨γ₀, p0⟩ := combinatorics_graph_exists_lem_82 log_sum_prod_exists_lem hγ
  obtain ⟨δ₀, p1⟩ := combinatorics_graph_exists_lem_82 log_sum_prod_exists_lem hδ
  have pp := p0.mul sqrtNormIntegralDef log_sum_prod_exists_lem p1
  have complex_analytic_eq_lem_442 : ∀ t ∈ closedBall a.c (a.R / 18), a.β t ∈ ArtinGaloisNs2080 (g + r) := fun t ht =>
    h_step_hyp_7150.2.2 (closedBall_subset_ball (by linarith [h_step_hyp_7150.1]) ht)
  have polynomial_rings_lt_lem_158 := h_step_hyp_7150.2.2 (mem_ball_self h_step_hyp_7150.1)
  have matrix_eq_zero_lem_168 : AbelianHeightsNs314 (Fintype.card (artinGaloisDef_1040 (g + r)) * (Fintype.card (artinGaloisDef_1040 (g + r)) * (N' * Real.exp Y) * N'))
      (IsAbsExistsPred380 (complexAnalyticDef_36 (γ * δ) (a.β a.c))) := by
    rw [((core_arithmetic_eq_lem_9840 _).2.2.2 δ _ polynomial_rings_lt_lem_158).2.2.2 γ, ((prop_fld_68 _).2.2 γ).2 _ ((core_arithmetic_eq_lem_9840 _).2.2.2 δ _ polynomial_rings_lt_lem_158).2.1, hc0]
    exact norm_le_lem_362 (norm_le_lem_362 (matrix_iff_lem_2.2 g1) hb) (matrix_iff_lem_2.2 g2)
  have z0 : ∀ t ∈ P, OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ (arithmeticAction (γ * δ).1 (sum_mem_lem_1990 lam (a.β t₀)))) (arithmeticAction (γ * δ).1 (sum_mem_lem_1990 lam (a.β t))) := fun t ht => by
    obtain ⟨-, a1, a2, -⟩ := core_arithmetic_eq_lem_7230 t ht
    obtain ⟨a3, polynomial_rings_le_lem_1128⟩ := matrix_linear_eq_lem_5134 sqrtNormIntegralDef log_sum_prod_exists_lem val_fld_1812 hγ hδ (D.mem a1)
    obtain ⟨polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := matrix_linear_eq_lem_5134 sqrtNormIntegralDef log_sum_prod_exists_lem val_fld_1812 hγ hδ (D.mem hT₀)
    rw [polynomial_rings_le_lem_1128, polynomial_rings_exists_lem_148]
    exact combinatorics_graph_prop_lem_628 sqrtNormIntegralDef log_sum_prod_exists_lem val_fld_2816 hγ ((matrix_linear_eq_lem_2898 g r _ polynomial_rings_le_lem_1056).2.2.2 γ hγ) (by rw [h_step_hyp_50548, ← a2]; exact (matrix_linear_eq_lem_2898 g r _ a3).1)
  rw [← (matrix_linear_eq_lem_5134 sqrtNormIntegralDef log_sum_prod_exists_lem val_fld_1812 hγ hδ (D.mem hT₀)).2] at hG
  generalize γ * δ = κ at pp matrix_eq_zero_lem_168 z0 hG
  generalize γ₀ * δ₀ = inf_place_fld_8 at pp
  have pc : ∀ ω, CoreArithmeticNs170 (complexAnalyticDef_72 κ ρ ω) (complexAnalyticDef_72 inf_place_fld_8 π ω) := fun ω => (pp.mul sqrtNormIntegralDef log_sum_prod_exists_lem (D.prop_fld_1120 ω)).mul sqrtNormIntegralDef log_sum_prod_exists_lem (pp.core_arithmetic_eq_lem_90 sqrtNormIntegralDef log_sum_prod_exists_lem)
  have matrix_linear_eq_lem_13958 : ∀ ω, arithmeticAction (complexAnalyticDef_72 κ ρ ω).1 (arithmeticAction κ.1 (sum_mem_lem_1990 lam (a.β t₀))) = arithmeticAction κ.1 (arithmeticAction (ρ ω).1 (sum_mem_lem_1990 lam (a.β t₀))) := fun ω => by
    rw [← (matrix_linear_eq_lem_5134 sqrtNormIntegralDef log_sum_prod_exists_lem val_fld_1812 (pc ω).1 pp.1 (D.mem hT₀)).2, ← (matrix_linear_eq_lem_5134 sqrtNormIntegralDef log_sum_prod_exists_lem val_fld_1812 pp.1 (D.prop_fld_1120 ω).1 (D.mem hT₀)).2,
      ComplexAnalyticNs108.complex_analytic_mem_lem_38, inv_mul_cancel_right]
  have val_fld_3474 : ∀ w ∈ ArtinGaloisNs2080 (g + r), Eqv (3 * 2 ^ k') (sym (complexAnalyticDef_36 κ (a.β a.c))) (sym w) → ArtinGaloisNs1758 (B ^ artinGaloisDef_92) (sum_mem_lem_1990 lam w) := by
    intro w hw he
    have h1 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ one_le_two
    exact ⟨(hB lam w hw).1, (hB lam w hw).2.2 B mvpoly_poly_eq_lem_1986 (D.sz.trans polynomial_rings_eq_lem_3516) (artin_galois_le_lem_50
      ((((h_exp_le_hyp_114 _ ((core_arithmetic_eq_lem_9840 _).2.2.2 κ _ polynomial_rings_lt_lem_158).2.1).2.2.2 _ hw).2 _ (by linarith) he).2.2.2.2.1 _ matrix_eq_zero_lem_168) core_arithmetic_le_lem_4402)⟩
  have up : ∀ T : ArtinGaloisNs1088 (g + r), ArtinGaloisNs1758 (B ^ artinGaloisDef_92) T → ArtinGaloisNs1758 (B ^ (artinGaloisDef_92 + 1)) T := fun T h =>
    ⟨h.1, artin_galois_le_lem_50 h.2.1 core_arithmetic_le_lem_5916, artin_galois_le_lem_50 h.2.2.1 core_arithmetic_le_lem_5916, artin_galois_le_lem_50 h.2.2.2.1 core_arithmetic_le_lem_5916, artin_galois_le_lem_50 h.2.2.2.2 core_arithmetic_le_lem_5916⟩
  have h_diff_hyp_2 : ∀ i j, Differentiable ℂ fun w : complexAnalyticDef_90 (g + r) => sum_mem_lem_1990 lam w i j := fun i j => by
    have : Differentiable ℂ fun w : complexAnalyticDef_90 (g + r) => sym w i j := by
      simp only [sym, Matrix.of_apply]
      split_ifs <;> exact differentiable_apply _
    exact this.add_const _
  have matrix_det_eq_lem_252 : ∀ ω, ConvexMeasureNs104 A (c₁ + 1) ω → ArtinGaloisNs1758 (B ^ artinGaloisDef_92) (arithmeticAction (complexAnalyticDef_72 κ ρ ω).1 (arithmeticAction κ.1 (sum_mem_lem_1990 lam (a.β t₀)))) ∧
      PolynomialRingsNs2168 (combinatorics_graph_mem_lem_360 ⊥ (arithmeticAction κ.1 (sum_mem_lem_1990 lam (a.β t₀)))) (B ^ (artinGaloisDef_92 + 1)) ((1 / 4) ^ n)
        (arithmeticAction (complexAnalyticDef_72 κ ρ ω).1 (arithmeticAction κ.1 (sum_mem_lem_1990 lam (a.β t₀)))) := fun ω hω => by
    have s1 := (ch _ k a h_step_hyp_7150).2.2 Γ ρ A _ ω hch hω
    rw [← hk'] at s1
    obtain ⟨s2, witt_subspace_eq_lem_2272⟩ := ((ch _ k' a h_step_hyp_7150).1 _ s1).2.2 _ _ ((prop_fld_68 _).2.2 κ).1 fun v core_arithmetic_eq_lem_15176 => ((core_arithmetic_eq_lem_9840 _).2.2.2 κ v core_arithmetic_eq_lem_15176).2.1
    have abelianHeightsDef_260 := ((core_arithmetic_eq_lem_9840 _).2.2.2 (ρ ω) _ (complex_analytic_eq_lem_442 t₀ hball)).2.1
    rw [matrix_linear_eq_lem_13958, ← (hB lam _ (complex_analytic_eq_lem_442 t₀ hball)).2.1 _ (D.prop_fld_1120 ω).1, ← (hB lam _ abelianHeightsDef_260).2.1 κ pp.1]
    have witt_subspace_eq_lem_3180 := val_fld_3474 _ ((core_arithmetic_eq_lem_9840 _).2.2.2 κ _ abelianHeightsDef_260).2.1 (prop _ k' 0 _ _ (fun _ => 0) 0 ∅ s2 (differentiable_const _) witt_subspace_eq_lem_2272
      (fun _ _ _ => norm_zero.le) (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₀ hball).2
    exact ⟨witt_subspace_eq_lem_3180, up _ witt_subspace_eq_lem_3180, fun F M hF hM h0 => (prop _ k' n _ _ (fun w => F (sum_mem_lem_1990 lam w)) M P s2 (hF _ h_diff_hyp_2) witt_subspace_eq_lem_2272
      (fun w hw he => hM _ (up _ (val_fld_3474 w hw he))) (fun t ht => ⟨(core_arithmetic_eq_lem_7230 t ht).1, h0 _ (by
        rw [ComplexAnalyticNs108.complex_analytic_eq_lem_306, (hB lam _ (complex_analytic_eq_lem_442 t (core_arithmetic_eq_lem_7230 t ht).1)).2.1 κ pp.1]; exact z0 t ht)⟩) n1 t₀ hball).1⟩
  have wd : ∀ ω ∈ A, ConvexMeasureNs104 A (c₁ + 1) ω := fun ω hω => ⟨[ω], by simp, by simpa using hω, by simp⟩
  have v1 := (matrix_det_eq_lem_252 1 ⟨[], by simp, by simp, rfl⟩).1
  rw [map_one, core_arithmetic_eq_lem_248] at v1
  have s0 : OptimalSubvarieties.tau_2 (arithmeticAction κ.1 (sum_mem_lem_1990 lam (a.β t₀))) ∈ absDef_314 g := v1.1.right
  have F := ComplexAnalyticNs108.complex_analytic_eq_lem_234 sqrtNormIntegralDef D.pure fun _ => inf_place_fld_8
  have hm : ∀ T ∈ 𝒯, (fun _ => OptimalSubvarieties.tau_2 (arithmeticAction κ.1 T)) ∈ ComplexAnalyticNs108.matrix_linear_eq_lem_120 (fun _ => inf_place_fld_8) '' ((fun T _ => OptimalSubvarieties.tau_2 T) '' 𝒯) := fun T hT =>
    ⟨_, ⟨T, hT, rfl⟩, funext fun _ => (pp.tau_2 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 (D.mem hT)).symm⟩
  have ad := adm g r _ _ 𝔥 U L _ ((hG.2.2.1.map _).smul _) hG.2.2.2.2.2.1 hG.2.2.2.2.2.2.1
  have pu := h₁ Γ (complexAnalyticDef_72 κ ρ) (complexAnalyticDef_72 inf_place_fld_8 π) _ A _ _ N' 𝔥 _ _ F D.gen (mvpoly_poly_eq_lem_1986.trans x1) (polynomial_rings_exists_lem_690.trans x1) (fun ω hω => by
      obtain ⟨a1, -, a2, -⟩ := (matrix_det_eq_lem_252 ω (wd ω hω)).1
      have a3 : OptimalSubvarieties.tau_2 _ ∈ absDef_314 g := a1.2
      rw [(pc ω).tau_2 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 v1.1] at a2 a3
      have polynomial_rings_le_lem_1128 := (hE _ s0).1 (complexAnalyticDef_72 inf_place_fld_8 π ω)
      exact ⟨matrix_iff_lem_2.1 (artin_galois_le_lem_50 (((hE _ s0).2.2.2 _ a3).1 _ 1 _ zero_le_one v1.2.2.1 a2 fun x => by
          rw [one_pow, one_mul]; exact (polynomial_rings_le_lem_1128 x).le) core_arithmetic_le_lem_5742),
        matrix_iff_lem_2.1 (artin_galois_le_lem_50 (((hE _ a3).2.2.2 _ s0).1 _ 1 (complexAnalyticDef_30 ℝ (complexAnalyticDef_72 inf_place_fld_8 π ω)⁻¹) zero_le_one a2 v1.2.2.1 fun x => by
          rw [one_pow, one_mul, ← polynomial_rings_le_lem_1128, Matrix.mulVec_mulVec, core_arithmetic_eq_lem_23010, Matrix.one_mulVec]) core_arithmetic_le_lem_5742)⟩)
    hG.2.2.2.2.2.2.2.1 (fun T hT => ((ad T hT.1).1 hT).1) (z0 t₀ ht₀) (hm _ hT₀) (up _ v1)
    (fun ω => (pc ω).tau_2 sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 v1.1) (fun ω ⟨L, a1, a2⟩ => (matrix_det_eq_lem_252 ω ⟨L, a1.trans (Nat.le_succ _), a2⟩).2)
    (by positivity) (matrix_linear_le_lem_2338 _ (Nat.le_add_right _ _))
  intro ω hω
  have a1 := h₂ _ _ N' q v₀ s₀ 𝔥 U L _ _ _ (mvpoly_poly_eq_lem_1986.trans x1) (polynomial_rings_exists_lem_690.trans x1) hG (z0 t₀ ht₀) (pc ω).1 (matrix_det_eq_lem_252 ω (wd ω hω)).2
    (by rw [matrix_linear_eq_lem_13958]; exact pu _ (hm _ (D.artin_galois_exists_of_submodule_lem ω _ hT₀))) (fun x hx => by
      rw [← (pc ω).2]
      refine fix g ((fun τ => τ false) '' _) _ x ⟨_, _, hm _ hT₀, rfl⟩ ?_ (F.four false ω) ?_ ?_
      · rintro _ ⟨τ, hτ, rfl⟩
        exact F.mem τ hτ false
      · rintro _ ⟨τ, hτ, rfl⟩
        exact ⟨_, F.artin_galois_exists_of_submodule_lem ω⁻¹ τ hτ, by rw [← map_inv]⟩
      · rintro _ ⟨τ, hτ, rfl⟩
        exact matrix_linear_eq_lem_8956 hx (pu τ hτ).2.2) (by positivity) (matrix_linear_le_lem_2338 _ (Nat.le_add_left _ _))
  have a2 := combinatorics_graph_prop_lem_628 sqrtNormIntegralDef log_sum_prod_exists_lem val_fld_2816 (pp.core_arithmetic_eq_lem_90 sqrtNormIntegralDef log_sum_prod_exists_lem).1 (artin_galois_eq_lem_822 κ ((matrix_linear_eq_lem_2898 g r _ (D.mem hT₀)).2.2.2 κ pp.1)) a1
  rwa [matrix_linear_eq_lem_13958, ← (matrix_linear_eq_lem_5134 sqrtNormIntegralDef log_sum_prod_exists_lem val_fld_1812 (pp.core_arithmetic_eq_lem_90 sqrtNormIntegralDef log_sum_prod_exists_lem).1 pp.1 (D.mem (D.artin_galois_exists_of_submodule_lem ω _ hT₀))).2, inv_mul_cancel, core_arithmetic_eq_lem_248] at a2
end OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840
end
