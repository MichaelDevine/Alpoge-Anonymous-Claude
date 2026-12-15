import Proofs.MatrixLinear.CanonicalHeightsSubmodule172
import Proofs.CoreArithmetic.CoreArithmeticNs3440MatrixLinearMem
set_option autoImplicit false

open CanonicalHeights CanonicalHeights.P.CoreArithmeticNs3440 Matrix in
theorem CanonicalHeights.P.artin_galois_prop_lem_600 (core_arithmetic_eq_lem_17394 : CanonicalHeights.IsMatrixLinearLePred100) (hk : CanonicalHeights.IsMatrixLinearExistsPred430) (ql : CanonicalHeights.ArtinGaloisRelNs) (mod : CanonicalHeights.ArtinGaloisStruct8) (core_arithmetic_eq_lem_8388 : CanonicalHeights.IsMatrixLinearLePred122) (core_arithmetic_le_lem_5018 : CanonicalHeights.IsConvexMeasureEventuallyPred8) (core_arithmetic_eq_lem_16508 : CanonicalHeights.MatrixLinearStruct84) (core_arithmetic_eq_lem_23120 : CanonicalHeights.IsDiscrFinrankLogExistsPred22) (ker : CanonicalHeights.IsFinrankLePred12) (matrix_linear_prop_lem_1014 : CanonicalHeights.IsMatrixLinearExistsPred404) (matrixLinearDef_1088 : CanonicalHeights.IsMatrixExistsPred166)
    (matrix_linear_eq_lem_3380 : CanonicalHeights.IsFinrankLePred86) (artin_galois_eq_lem_5610 : CanonicalHeights.IsDiscrFinrankMatrixExistsPred10) : CanonicalHeights.IsFinrankLePred84 := by
  intro ι T D _ _ _ k R β x ξ τ M d S t hd t0 artin_galois_mem_lem_526 hS deriv_norm_integral_le_lem_2 iso
  obtain ⟨L, G₀, E, -, hL⟩ := mod ι T D k R β x ξ τ M
  obtain ⟨⟨-, pr⟩, hq⟩ := core_arithmetic_eq_lem_8388 ι T D k R β x ξ τ M L G₀ E
  obtain ⟨witt_subspace_eq_lem_336, -, matrix_linear_ne_zero_lem_334⟩ := ql T _ pr
  have := M.fd
  have d1 : 1 ≤ d := (Module.finrank_pos (R := ℚ) (M := k)).trans_le hd
  have r1 := M.le.1
  replace core_arithmetic_le_lem_5018 := core_arithmetic_le_lem_5018 ι T D k R β x ξ τ M
  replace ker := ker ι T D k R β x ξ τ M
  replace matrix_linear_prop_lem_1014 := matrix_linear_prop_lem_1014 ι T D k R β x ξ τ M
  replace matrixLinearDef_1088 := matrixLinearDef_1088 ι T D k R β x ξ τ M
  replace matrix_linear_eq_lem_3380 := matrix_linear_eq_lem_3380 ι T D k R β x ξ τ M
  replace artin_galois_eq_lem_5610 := fun g (k₁ : ArtinGaloisNs220) (_ : NumberField k₁) F => artin_galois_eq_lem_5610 ι T D k R β x ξ τ M g k₁ F (absDef_436 9 R)
  beta_reduce at core_arithmetic_le_lem_5018 ker matrix_linear_prop_lem_1014 matrixLinearDef_1088 matrix_linear_eq_lem_3380 artin_galois_eq_lem_5610 hq hL
  have m := fun j j' h => core_arithmetic_eq_lem_17394.1 j j' R R h le_rfl
  have c0 := core_arithmetic_eq_lem_17394.2.1 3 R
  have c1 := m 1 3 (by omega)
  have c2 := m 2 3 (by omega)
  have combinatoricsGraphDef_634 := m 4 6 (by omega)
  have combinatoricsGraphDef_290 := m 6 9 (by omega)
  have polynomial_rings_prop_lem_1164 := (CoreArithmeticNs3440.sum_iff_lem_44 (show 10 ≤ absDef_436 3 R by omega)).trans ((core_arithmetic_eq_lem_17394.2.2.1 3 R _ le_rfl).trans (m (3 + 1) 9 (by omega)))
  have matrix_linear_prop_lem_1382 := core_arithmetic_eq_lem_17394.2.1 6 R
  have g1 := lt_ack_right 7 (absDef_436 9 R)
  have g2 : _ ≤ ack 8 R := (core_arithmetic_eq_lem_17394.2.2.1 8 _ _ (le_self_add.trans (core_arithmetic_eq_lem_17394.2.1 8 (ack 7 (absDef_436 9 R))))).trans (core_arithmetic_eq_lem_17394.2.2.2.2.2 7 R (by omega) (by omega)).2
  generalize ack 7 (absDef_436 9 R) = G at artin_galois_eq_lem_5610 g1 g2
  generalize ack 8 R = W at g2 ⊢
  generalize absDef_436 9 R = κ at artin_galois_eq_lem_5610 combinatoricsGraphDef_290 polynomial_rings_prop_lem_1164 g1
  generalize absDef_436 6 R = e₆ at ker combinatoricsGraphDef_634 combinatoricsGraphDef_290 matrix_linear_prop_lem_1382
  generalize absDef_436 4 R = e₄ at matrix_linear_eq_lem_3380 combinatoricsGraphDef_634
  generalize absDef_436 3 R = c at core_arithmetic_le_lem_5018 hq c0 c1 c2 polynomial_rings_prop_lem_1164
  generalize absDef_436 2 R = w₂ at matrixLinearDef_1088 c2
  generalize absDef_436 1 R = w₁ at matrix_linear_prop_lem_1014 hL c1
  clear m core_arithmetic_eq_lem_17394
  replace c0 : R + 16 ≤ c := by omega
  replace matrix_linear_prop_lem_1382 : 1 ≤ e₆ := by omega
  have matrix_linear_prop_lem_1058 : c ≤ c ^ 3 := Nat.le_self_pow three_ne_zero c
  have C1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 (by omega)
  have ArtinGaloisNs678 : (4 : ℝ) ≤ G := by exact_mod_cast (by omega : 4 ≤ G)
  have MatrixLinearNs1222 : (0 : ℝ) < G := by linarith
  have wd : ∀ e ≤ G, ∀ b, b ∈ IsAbsEqZeroPred2 e x {a | a ∈ AddSubgroup.closure S ∧ coeff_sum_mem_lem_80 (ht ∘ x) a ≤ ((G : ℝ) ^ (2 * G)) ^ 2 * t} := fun e he b p hp => by
    have u : ∀ y : ι → Q, (fun r : (Fin e → ι) × (Fin 0 → ι) => p r.1) ⬝ᵥ CanonicalHeights.sum_iff_lem_44 (prod_eq_lem_2 e y) (prod_eq_lem_2 0 y) = p ⬝ᵥ prod_eq_lem_2 e y := fun y => by
      simp [dotProduct, CanonicalHeights.sum_iff_lem_44, prod_eq_lem_2, Fintype.sum_prod_type]
    refine deriv_norm_integral_le_lem_2 b e p fun a s => (u _).symm.trans (core_arithmetic_eq_lem_16508 ι ι T x x _ _ e 0 _ S E.convexMeasureDef_696 E.convexMeasureDef_696 (fun w r => (u _).trans (hp w ⟨?_,
      (matrix_linear_ne_zero_lem_334 S _ t t0 (fun a s => (hS a s).2) w r).trans (mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_114 (by omega) he (by omega)) t0)⟩)) a s)
    obtain ⟨l, -, h, rfl⟩ := r
    exact list_sum_mem fun b hb => (h b hb).elim (fun z => AddSubgroup.subset_closure z) fun z => neg_mem_iff.1 (AddSubgroup.subset_closure z)
  have WittSubspaceWeightNs10 : (1 : ℝ) ≤ (G : ℝ) ^ (2 * G) := one_le_pow₀ (by linarith)
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := polynomialRingsDef_1234 (c := c) (R := G) (E := e₆) (by omega) (by omega) d1 (by omega) (by omega) le_rfl (by omega) g2
  have IsConvexMeasureExistsPred82 : ((16 * c ^ 2 * G ^ 2 * (G ^ (2 * G)) ^ 2 * d ^ 3 : ℕ) : ℝ) = 16 * c ^ 2 * G ^ 2 * ((G : ℝ) ^ (2 * G)) ^ 2 * d ^ 3 := by push_cast; rfl
  generalize 16 * c ^ 2 * G ^ 2 * (G ^ (2 * G)) ^ 2 * d ^ 3 = Z at matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 IsConvexMeasureExistsPred82
  generalize (G : ℝ) ^ (2 * G) = N at wd WittSubspaceWeightNs10 IsConvexMeasureExistsPred82
  have eq : ∀ (g : (ι → Q) ≃ₗ[Q] ι → Q) (k₁ : ArtinGaloisNs220) (H : ℝ), 0 ≤ H → (∀ a ∈ AddSubgroup.closure S, coeff_sum_mem_lem_80 (ht ∘ x) a ≤ 4 * (N ^ 2 * t) → ArtinGaloisNs2824 k₁ (g (x a)) ∧ ht (g (x a)) ≤ H) →
      ArtinGaloisNs2104 ξ (c * (c * (H + 1) + 1)) ∧ ∃ F : Matrix ι (Fin 4 → ι) Q, (∀ i, ArtinGaloisNs846 k₁ (F i)) ∧ ∀ a, ConvexMeasureNs1122 (F *ᵥ prod_eq_lem_2 4 (g (x a))) (g (x (2 • a))) := fun g k₁ H H0 h =>
    (matrixLinearDef_1088 g k₁ _ H (wd (2 * R) (by omega)) fun a ha n hn => h _ (nsmul_mem ha.1 n) (((congrArg _ (natCast_zsmul a n)).symm.trans (witt_subspace_eq_lem_336 n a)).trans_le (IsCoreArithmeticEqPred2 hn (by positivity) ha.2))).imp_left
      fun j n a => ((core_arithmetic_le_lem_5018 _ j).2 n a).trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c2) (by linarith)) le_rfl) c.cast_nonneg)
  have core_arithmetic_prop_lem_698 : ∀ y : ι → Q, ArtinGaloisNs2824 ⊤ y := fun y => ⟨y, fun _ => IntermediateField.mem_top, 1, one_ne_zero, (one_smul _ _).symm⟩
  have n0 : ∀ H, ArtinGaloisNs2104 ξ H → 0 ≤ H := fun H j => (hk _ Unit _ 0).1.trans (j 0 Fin.elim0)
  have h0 := (hk _ Unit (co L G₀) 0).1
  obtain ⟨V, hasDerivDef_10, h_step_hyp_14250⟩ : ∃ V, ArtinGaloisNs2104 ξ V ∧ ∀ H, ArtinGaloisNs2104 ξ H → V ≤ H := ⟨sInf {H | ArtinGaloisNs2104 ξ H}, fun n a => le_csInf ⟨_, (eq (.refl _ _) ⊤ (4 * (N ^ 2 * t) + c * (ht (co L G₀) + 1)) (by positivity)
    fun a _ l => ⟨core_arithmetic_prop_lem_698 _, (hq a).trans (add_le_add l le_rfl)⟩).1⟩ fun H j => j n a, fun H j => csInf_le ⟨0, n0⟩ j⟩
  have matrix_linear_eq_zero_lem_172 := n0 V hasDerivDef_10
  have abelianHeightsDef_260 : (w₁ : ℝ) ≤ c := Nat.cast_le.2 c1
  obtain ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := core_arithmetic_le_lem_22 C1 abelianHeightsDef_260 matrix_linear_eq_zero_lem_172 (hL V hasDerivDef_10)
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 2 * c ^ 2 * (V + 1) := ⟨_, rfl⟩
  rw [← hU] at u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84
  have matrix_linear_le_lem_2338 : CoreArithmeticNs3798 k x S t U := ⟨t0, core_arithmetic_eq_lem_20322, hS, fun a => (hq a).trans (add_le_add le_rfl u1)⟩
  have MatrixLinearSysNs : (1 : ℝ) ≤ Z := Nat.one_le_cast.2 (by omega)
  have key : V ≤ Z ^ e₆ * (t + 1) := not_lt.1 fun h => by
    obtain ⟨ω, rfl⟩ : ∃ ω : ℝ, G * ω = V := ⟨V / G, mul_div_cancel₀ _ MatrixLinearNs1222.ne'⟩
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 (κ := κ) C1 (by exact_mod_cast polynomial_rings_prop_lem_1164) ArtinGaloisNs678 WittSubspaceWeightNs10 (Nat.one_le_cast.2 d1) t0 IsConvexMeasureExistsPred82 hU
      ((mul_le_mul_of_nonneg_right (le_self_pow₀ MatrixLinearSysNs (by omega)) (by linarith)).trans h.le)
    have h_lt_hyp_268 : 0 ≤ U / Z := div_nonneg (by linarith) (by linarith)
    obtain ⟨k₁, sum_exists_of_lin_indep_lem, IsCoreArithmeticLePred110, fx, core_arithmetic_eq_lem_10620⟩ := core_arithmetic_eq_lem_23120 k (U / Z) M.fd h_lt_hyp_268
    obtain ⟨g, a1, -, a2⟩ := matrix_linear_prop_lem_1014 S t U matrix_linear_le_lem_2338 deriv_norm_integral_le_lem_2
    have matrix_linear_eventually_lem_124 := a2 k₁ fun z hz f => fx z hz fun s mvpolyPolyDef_720 => f s (iso s (ker s Z S t U artin_galois_mem_lem_526 (by omega) matrix_linear_le_lem_2338 (h.le.trans wittMvpolyPolyDef_84) mvpolyPolyDef_720))
    have hb : ∀ a, coeff_sum_mem_lem_80 (ht ∘ x) a ≤ ω → ht (g (x a)) ≤ κ * (G * ω) := fun a l =>
      ((a1 _).trans (add_le_add ((matrix_linear_le_lem_2338.2.2.2 a).trans (add_le_add l le_rfl)) (mul_le_mul_of_nonneg_right abelianHeightsDef_260 (by linarith)))).trans polynomial_rings_exists_lem_690
    obtain ⟨F, f1, f2⟩ := (eq g k₁ _ (mul_nonneg κ.cast_nonneg matrix_linear_eq_zero_lem_172) fun a ha l => ⟨matrix_linear_eventually_lem_124 a ha, hb a (l.trans polynomial_rings_eq_lem_3516)⟩).2
    obtain ⟨g', hg⟩ := artin_galois_eq_lem_5610 g k₁ sum_exists_of_lin_indep_lem F ω (by omega) f1 f2 (deg_ne_lem (IntermediateField.finrank_le_of_le_right IsCoreArithmeticLePred110) hd h_lt_hyp_268 core_arithmetic_eq_lem_10620 mvpoly_poly_eq_lem_1986)
      (fun b p hp => wd G le_rfl b p fun a ha => hp a ⟨matrix_linear_eventually_lem_124 a ha.1, (mul_le_mul_of_nonneg_left ha.2 MatrixLinearNs1222.le).trans polynomial_rings_eq_lem_4406⟩) hb
    exact core_arithmetic_le_lem_4402.not_ge (h_step_hyp_14250 _ (eq g' ⊤ _ (div_nonneg matrix_linear_eq_zero_lem_172 κ.cast_nonneg) fun a ha l => ⟨core_arithmetic_prop_lem_698 _, hg a (matrix_linear_eventually_lem_124 a ha) (l.trans polynomial_rings_eq_lem_3516)⟩).1)
  obtain ⟨f1, f2⟩ := small (d := d) C1 (by exact_mod_cast matrix_linear_ne_zero_lem_38) (Nat.cast_le.2 (by omega)) (by omega) combinatoricsGraphDef_634 t0 key fun l =>
    (matrix_linear_eq_lem_3380 (Z ^ (e₆ + 1)) S t U matrix_linear_le_lem_2338 (((add_le_add (Nat.cast_le.2 hd) hU.le).trans l).trans_eq (Nat.cast_pow _ _).symm) deriv_norm_integral_le_lem_2).trans_eq (by rw [Nat.cast_pow])
  have polynomialRingsDef_754 : (Z : ℝ) ^ (e₆ + 1) ^ 2 * t ≤ (2 * d) ^ W * t := mul_le_mul_of_nonneg_right (by exact_mod_cast matrix_linear_mem_lem_616) t0
  exact ⟨f1.trans polynomialRingsDef_754, fun n a => (hasDerivDef_10 n a).trans (f2.trans polynomialRingsDef_754)⟩
