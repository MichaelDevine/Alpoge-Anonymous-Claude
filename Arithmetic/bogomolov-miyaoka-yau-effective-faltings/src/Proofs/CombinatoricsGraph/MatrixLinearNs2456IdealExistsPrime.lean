import Proofs.WittSubspace.MatrixLinearNs2456LogHeightFinrank
import Proofs.CoreArithmetic.MatrixLinearNs2456CoreArithmetic3738

noncomputable section

namespace Arithmetic2.MatrixLinearNs136.MatrixLinearNs2456

open AbcStatement Matrix Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs768 Arithmetic2.Variants.PolynomialRingsNs966
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12 (norm_iff_lem)
open Fintype (card)

theorem ideal_exists_of_prime_lem {G G' : ℕ → ℕ} (hS : CoreArithmeticNs110) (hP : MatrixLinearNs1664.MatrixLinearNs12.WittSubspaceNs188) (hL : Lift G G') (h_step_hyp_45532 : PolynomialRingsNs10.CoreArithmeticNs134 G)
    (hV : SchemesCurvesNs258 G) (hC : IsPolynomialRingsNeZeroPred20 G) (X : ComplexAnalyticNs64) (A : PolynomialRingsNs1428 X) (Φ : Finset X.K) (g : ℕ) (J : ℝ)
    (hR : X.SchemesCurvesNs180 g (G' g) J) (hΦ : X.CombinatoricsGraphNs372 g Φ) (k : Fin X.m) :
    ∃ t : ℚ, t ≠ 0 ∧ ∀ w, ∃ c : Fin X.s → ℚ, ∀ f ∈ Φ,
      padicNormAbsPrimeDef w (t * X.row A.deriv_sum_eq_of_coeff_lem f (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D f a) ≤ bound (J / (g + 1)) w := by
  classical
  have hG : CoreArithmeticNs3170 G := hL.1
  have log_height_finrank_log_le_lem_8 : Sized2 g X.toPolynomialRingsNs44 X.y X.c X.w := hR.1
  have hy : AlgebraicIndependent ℚ X.y := log_height_finrank_log_le_lem_8.indep
  have polynomial_rings_eq_lem_148 := log_height_finrank_log_le_lem_8.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at polynomial_rings_eq_lem_148
  have hms : X.m + X.s ≤ g := by omega
  have hγ : card X.γ ≤ g := by omega
  have h_mem_hyp_2498 := h_step_hyp_45532.1
  have h_step_hyp_56674 := h_step_hyp_45532.2.1
  have h_step_hyp_12012 := h_step_hyp_45532.2.2.2.2.2.2.2.1
  have h_step_hyp_43102 : X.D = fun a => A.deriv_sum_eq_of_coeff_lem (Fin.natAdd X.m a) := funext fun a => (A.vertical a).symm
  have hΦs : ∀ f ∈ Φ, AlgOfSize (g + 2) X.y f := fun f hf => CoreArithmeticNs1714.artin_galois_prop_lem_3028 (hΦ.1.2 f hf) (by omega)
  have hcs : ∀ i, AlgOfSize (g + 2) X.y (X.c (X.j i)) := fun i =>
    CoreArithmeticNs1714.artin_galois_prop_lem_3028 (TensorLiouvilleTellNs.MatrixLinearNs710.mvpoly_poly_ne_lem_8 X.y (Sum.inl i)) (by omega)
  have hfr : ∀ f ∈ Φ, ∀ I : Fin X.s → Φ, ∀ i, AlgOfSize (g + 2) X.y (matrixDef_10 X k f (Subtype.val ∘ I) i) := by
    intro f hf I i
    refine Fin.addCases (motive := fun i => AlgOfSize (g + 2) X.y (matrixDef_10 X k f (Subtype.val ∘ I) i))
      (fun i => ?_) (fun b => ?_) i
    · by_cases h : i = k
      · rw [h, matrix_linear_eq_lem_3240]
        exact hΦs f hf
      · rw [matrix_linear_eq_lem_10142 h]
        exact hcs i
    · rw [matrix_linear_eq_lem_2368]
      exact hΦs _ (I b).2
  obtain ⟨g₁, hg₁⟩ : ∃ n, n = G (G (G (g + 2))) + (X.m + X.s) + card ((Fin X.s → Φ) × Φ) := ⟨_, rfl⟩
  have h_le_hyp_9248 : card ((Fin X.s → Φ) × Φ) = Φ.card ^ X.s * Φ.card := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have core_arithmetic_eq_lem_23628 : g₁ ≤ G^[6] g := by
    rw [hg₁, h_le_hyp_9248]
    exact core_arithmetic_le_lem_5772 hG hΦ.1.1 (by omega) hms
  have h3g : g + 2 ≤ G (G (G (g + 2))) := hG.core_arithmetic_le_lem_262 3 (g + 2)
  have h7 : G g₁ ≤ G^[7] g := hG.abelian_heights_le_lem_2 core_arithmetic_eq_lem_23628
  have h_dvd_hyp_98 : G (G g₁) ≤ G^[8] g := hG.abelian_heights_le_lem_2 h7
  have h_le_hyp_8934 : g₁ < G g₁ := hG.core_arithmetic_le_lem_36 g₁
  have h_step_hyp_40434 : G g₁ < G (G g₁) := hG.core_arithmetic_le_lem_36 (G g₁)
  have h_step_hyp_52822 : X.SchemesCurvesNs180 (G g₁) (G (G g₁)) J :=
    CoreArithmeticNs1714.ComplexAnalyticNs64.matrix_linear_prop_lem_1478 X hR (by omega) (hL.le h_dvd_hyp_98 (by norm_num))
  have h_eq_hyp_5838 := (hV X (G g₁) J).2 h_step_hyp_52822
  have hmem : ∀ x, AlgOfSize (G g₁) X.y x → x ∈ X.z.A := fun x hx =>
    h_step_hyp_52822.2.2.2 x (CoreArithmeticNs1714.artin_galois_prop_lem_3028 hx h_step_hyp_40434.le)
  have mvpoly_poly_ideal_exists_lem_42 : ∀ x, AlgOfSize (G (G (G (g + 2)))) X.y x → AlgOfSize (G g₁) X.y x := fun x hx =>
    CoreArithmeticNs1714.artin_galois_prop_lem_3028 hx (by omega)
  have h_val_le_hyp_16 : G (G (g + 2)) ≤ G (G (G (g + 2))) := (hG.core_arithmetic_le_lem_36 _).le
  have h_step_hyp_1538 : ∀ r {x : X.K}, AlgOfSize (g + 2) X.y x → A.deriv_sum_eq_of_coeff_lem r x / x ∈ X.z.A := fun r x hx =>
    hmem _ (mvpoly_poly_ideal_exists_lem_42 _ (CoreArithmeticNs1714.artin_galois_prop_lem_3028 (core_arithmetic_prop_lem_3738 A h_mem_hyp_2498 h_step_hyp_12012 hy hms r hx) h_val_le_hyp_16))
  have h_step_hyp_22680 : ∀ a {x : X.K}, AlgOfSize (g + 2) X.y x → X.D a x / x ∈ X.z.A := fun a x hx => by
    rw [← A.vertical a]
    exact h_step_hyp_1538 _ hx
  let B := {p : (Fin X.s → Φ) × Φ // abelianHeightsDef_608 (⇑A.deriv_sum_eq_of_coeff_lem) (matrixDef_10 X k p.2 (Subtype.val ∘ p.1)) ≠ 0}
  let u : B → Fin (X.m + X.s) → X.K := fun p => matrixDef_10 X k p.1.2 (Subtype.val ∘ p.1.1)
  have hB : card B ≤ card ((Fin X.s → Φ) × Φ) := Fintype.card_subtype_le _
  have hlj : ∀ p : B, AlgOfSize g₁ X.y (abelianHeightsDef_608 (⇑A.deriv_sum_eq_of_coeff_lem) (u p)) := fun p =>
    CoreArithmeticNs1714.artin_galois_prop_lem_3028 (core_arithmetic_eq_lem_18248 A hG h_mem_hyp_2498 h_step_hyp_12012 h_step_hyp_56674 hy hms (fun r => r) (u p)
      (by simp only [Fintype.card_fin]; exact hms) (hfr _ p.1.2.2 p.1.1)) (by omega)
  obtain ⟨ψ, S, 𝒢, h_lt_hyp_1852, h_step_hyp_9288, h_step_hyp_37090, hz⟩ := hC g₁ X.toPolynomialRingsNs44 (Fin X.m ⊕ Fin X.s) X.γ X.ι X.y X.c X.w
    (CoreArithmeticNs1714.ComplexAnalyticNs64.polynomial_rings_le_lem_1326 X hR.1 (by omega)) X.K A.val_fld_2548 (RingHom.id X.K) (X.m + X.s) A.deriv_sum_eq_of_coeff_lem X.T rfl B u
    (by omega) (fun p i => CoreArithmeticNs1714.artin_galois_prop_lem_3028 (hfr _ p.1.2.2 p.1.1 i) (by omega)) fun p => ⟨p.2, hlj p⟩
  obtain ⟨hψ, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := hz ℚ X.z fun f hf => hmem f (h_lt_hyp_1852.2 f hf)
  have zmodDef_48 : ∀ x, AlgOfSize (G g₁) X.y x → x ≠ 0 → X.z.val x ≠ 0 := fun x hx h0 => (h_eq_hyp_5838 x hx).1 h0
  have norm_le_lem_26 : ∀ i, AlgOfSize (G g₁) X.y (X.c (X.j i)) := fun i => mvpoly_poly_ideal_exists_lem_42 _ (CoreArithmeticNs1714.artin_galois_prop_lem_3028 (hcs i) h3g)
  have h_exp_le_hyp_16 : ∀ i, X.z.val (X.c (X.j i)) ≠ 0 := fun i => zmodDef_48 _ (norm_le_lem_26 i) (hy.ne_zero (Sum.inl i))
  have hci : ∀ i, X.z.val (X.c (X.j i))⁻¹ ≠ 0 := fun i => by
    rw [(CoreArithmeticNs1714.abs_ne_zero_lem X.z X.isLocal (hmem _ (norm_le_lem_26 i)) (h_exp_le_hyp_16 i)).2]
    exact inv_ne_zero (h_exp_le_hyp_16 i)
  obtain ⟨MatrixLinearNs1610, h_eq_hyp_4996⟩ : ∃ x : ℚ, x = ∏ i ∈ Finset.univ.erase k, X.z.val (X.c (X.j i))⁻¹ := ⟨_, rfl⟩
  obtain ⟨CoreArithmeticNs3878, h_exists_hyp_264⟩ : ∃ x : ℚ, x = ∏ a ∈ S, ((X.z.val a).den : ℚ) := ⟨_, rfl⟩
  have h_ne_zero_hyp_1996 : MatrixLinearNs1610 ≠ 0 := by
    rw [h_eq_hyp_4996]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hci i
  have h_ne_zero_hyp_1646 : CoreArithmeticNs3878 ≠ 0 := by
    rw [h_exists_hyp_264]
    exact Finset.prod_ne_zero_iff.2 fun a _ => by exact_mod_cast (X.z.val a).den_nz
  obtain ⟨t, h_step_hyp_45322⟩ : ∃ x : ℚ, x = X.z.val ψ * MatrixLinearNs1610 * CoreArithmeticNs3878 := ⟨_, rfl⟩
  have h_le_hyp_11490 : 1 ≤ G' g := hL.le (i := 1) (show 1 ≤ G^[1] g from Nat.one_le_of_lt (hG.core_arithmetic_le_lem_36 g)) (by norm_num)
  have hP0 : (0 : ℝ) < G' g := by exact_mod_cast h_le_hyp_11490
  have hPJ : (G' g : ℝ) ≤ J := hR.2.2.1.1
  have h_le_hyp_13798 : 0 ≤ J / G' g := div_nonneg (hP0.le.trans hPJ) hP0.le
  have h_step_hyp_17692 : ∀ c : X.γ, ht (X.z.val (X.c c)) ≤ J / G' g := fun c => by
    rw [le_div_iff₀ hP0, mul_comm]
    exact hR.2.2.1.2 c
  have h_sum_hyp_240 : ∑ c, ht (X.z.val (X.c c)) ≤ g * (J / G' g) := by
    calc ∑ c, ht (X.z.val (X.c c)) ≤ ∑ _c : X.γ, J / G' g := Finset.sum_le_sum fun c _ => h_step_hyp_17692 c
      _ = card X.γ * (J / G' g) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ g * (J / G' g) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) h_le_hyp_13798
  have h_card_le_hyp_104 : S.card ≤ G g₁ := (Finset.card_le_card h_step_hyp_37090).trans h_lt_hyp_1852.1
  have hσ : ∑ a ∈ S, ht (X.z.val a) ≤ G g₁ * (G (G g₁) * (1 + g * (J / G' g))) := by
    have hS1 : ∀ a ∈ S, ht (X.z.val a) ≤ G (G g₁) * (1 + g * (J / G' g)) := fun a haS =>
      ((h_eq_hyp_5838 a (h_lt_hyp_1852.2 a (h_step_hyp_37090 haS))).2.2 (h_step_hyp_9288 a haS)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
    calc ∑ a ∈ S, ht (X.z.val a) ≤ ∑ _a ∈ S, G (G g₁) * (1 + g * (J / G' g)) := Finset.sum_le_sum hS1
      _ = S.card * (G (G g₁) * (1 + g * (J / G' g))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ G g₁ * (G (G g₁) * (1 + g * (J / G' g))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h_card_le_hyp_104)
          (mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) h_le_hyp_13798)))
  have h_le_hyp_5636 : g + 1 ≤ G^[8] g := (by omega : g + 1 ≤ g + 8).trans (hG.artin_galois_le_lem_3310 8 g)
  have h_nat_deg_hyp_20 : (g + 1) * (G g₁ + G g₁ * G (G g₁) * (g + 1)) ≤ G' g := by
    have h_eq_hyp_5750 := hG.up h7 (show 7 ≤ 8 by norm_num)
    have core_arithmetic_eq_lem_2660 := hG.tensor_liouville_le_lem_8 h_eq_hyp_5750 h_dvd_hyp_98
    have artin_galois_ne_zero_lem_828 := hG.tensor_liouville_le_lem_8 core_arithmetic_eq_lem_2660 (hG.up h_le_hyp_5636 (show 8 ≤ 8 + 1 by norm_num))
    have h_eq_hyp_3380 := hG.log_le_lem_14 (hG.up h_eq_hyp_5750 (show 8 ≤ 8 + 1 + 1 by norm_num)) artin_galois_ne_zero_lem_828
    have h_eq_hyp_8098 := hG.tensor_liouville_le_lem_8 (hG.up h_le_hyp_5636 (show 8 ≤ 8 + 1 + 1 + 1 by norm_num)) h_eq_hyp_3380
    exact hL.le h_eq_hyp_8098 (by norm_num)
  have hQ : ((g : ℝ) + 1) * (G g₁ + G g₁ * G (G g₁) * (g + 1)) ≤ G' g := by exact_mod_cast h_nat_deg_hyp_20
  have hinfty : (G g₁ : ℝ) * Real.exp (∑ a ∈ S, ht (X.z.val a)) ≤ Real.exp (J / (g + 1)) :=
    convex_measure_le_lem_604 (G g₁) (G (G g₁)) g (G' g) J _ (by omega) hP0 hPJ hσ hQ
  refine ⟨t, by rw [h_step_hyp_45322]; exact mul_ne_zero (mul_ne_zero hψ h_ne_zero_hyp_1996) h_ne_zero_hyp_1646, fun w => ?_⟩
  haveI : Nonempty (Fin X.s → Φ) := ⟨fun b => ⟨X.T b, (hΦ.2.2 b).1⟩⟩
  obtain ⟨PolynomialRingsNs468, hIm⟩ := Finite.exists_max fun I : Fin X.s → Φ => padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 X.D (Subtype.val ∘ I)))
  obtain ⟨I, hI⟩ : ∃ I : Fin X.s → X.K, I = Subtype.val ∘ PolynomialRingsNs468 := ⟨_, rfl⟩
  have hIs : ∀ b, AlgOfSize (g + 2) X.y (I b) := fun b => by
    rw [hI]
    exact hΦs _ (PolynomialRingsNs468 b).2
  have h_lt_hyp_794 : X.z.val (abelianHeightsDef_608 X.D I) = (IsMatrixDetMemPred6 X I).det := det_eq_lem_220 fun a b => h_step_hyp_22680 a (hIs b)
  have val_fld_2864 : X.z.val (abelianHeightsDef_608 X.D X.T) ≠ 0 := by
    refine zmodDef_48 _ ?_ (matrix_ne_zero_lem_16 fun b => hΦ.2.1 _ (hΦ.2.2 b).1)
    rw [h_step_hyp_43102]
    exact mvpoly_poly_ideal_exists_lem_42 _ (core_arithmetic_eq_lem_18248 A hG h_mem_hyp_2498 h_step_hyp_12012 h_step_hyp_56674 hy hms (Fin.natAdd X.m) X.T
      (by simp only [Fintype.card_fin]; omega) fun b => hΦs _ (hΦ.2.2 b).1)
  have h_lt_hyp_1466 : X.z.val (abelianHeightsDef_608 X.D I) ≠ 0 := by
    intro h0
    have h1 : padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 X.D X.T)) ≤ padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 X.D I)) := by
      rw [hI]
      exact hIm fun b => ⟨X.T b, (hΦ.2.2 b).1⟩
    have h2 : 0 < padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 X.D X.T)) := by
      rw [← hP.1]
      exact (norm_iff_lem w).pos val_fld_2864
    have h3 : padicNormAbsPrimeDef w (0 : ℚ) = 0 := by
      rw [← hP.1]
      exact map_zero _
    rw [h0, h3] at h1
    linarith
  have diff_det_eq_of_matrix_lem_6 : IsUnit (IsMatrixDetMemPred6 X I).det := isUnit_iff_ne_zero.2 (by rw [← h_lt_hyp_794]; exact h_lt_hyp_1466)
  obtain ⟨rk, hrk⟩ : ∃ v : Fin X.s → ℚ, v = fun b => X.row A.deriv_sum_eq_of_coeff_lem (I b) (Fin.castAdd X.s k) := ⟨_, rfl⟩
  obtain ⟨c₀, h_step_hyp_44500⟩ : ∃ v : Fin X.s → ℚ, v = -(rk ᵥ* (IsMatrixDetMemPred6 X I)⁻¹) := ⟨_, rfl⟩
  have core_arithmetic_eq_lem_15176 : c₀ ᵥ* IsMatrixDetMemPred6 X I = -rk := by
    rw [h_step_hyp_44500, Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ diff_det_eq_of_matrix_lem_6, Matrix.vecMul_one]
  have hc₀ : ∀ b, X.row A.deriv_sum_eq_of_coeff_lem (I b) (Fin.castAdd X.s k) + ∑ a, c₀ a * X.row X.D (I b) a = 0 := by
    intro b
    have h := congrFun core_arithmetic_eq_lem_15176 b
    simp only [Matrix.vecMul, dotProduct, Pi.neg_apply, IsMatrixDetMemPred6, Matrix.of_apply, hrk] at h
    linarith
  refine ⟨fun a => t * c₀ a, fun f hf => ?_⟩
  obtain ⟨sumAbsDef, h_mem_hyp_2054⟩ : ∃ x : ℚ, x = X.row A.deriv_sum_eq_of_coeff_lem f (Fin.castAdd X.s k) + ∑ a, c₀ a * X.row X.D f a :=
    ⟨_, rfl⟩
  have matrix_linear_eq_lem_5150 : t * X.row A.deriv_sum_eq_of_coeff_lem f (Fin.castAdd X.s k) + ∑ a, t * c₀ a * X.row X.D f a = t * sumAbsDef := by
    rw [h_mem_hyp_2054, mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  beta_reduce
  rw [matrix_linear_eq_lem_5150, ← hP.1]
  have h_step_hyp_5736 : ∀ i, AlgOfSize (g + 2) X.y (matrixDef_10 X k f I i) := by
    rw [hI]
    exact hfr f hf PolynomialRingsNs468
  have h_step_hyp_62280 : X.z.val (abelianHeightsDef_608 (⇑A.deriv_sum_eq_of_coeff_lem) (matrixDef_10 X k f I)) = MatrixLinearNs1610 * X.z.val (abelianHeightsDef_608 X.D I) * sumAbsDef := by
    rw [det_eq_lem_54 A fun r i => h_step_hyp_1538 r (h_step_hyp_5736 i), det_sum_prod_mem_lem A hS k f I c₀ hc₀, h_lt_hyp_794, ← h_mem_hyp_2054, ← h_eq_hyp_4996]
  have hpos : 0 < norm_iff_lem w (X.z.val (abelianHeightsDef_608 X.D I)) := (norm_iff_lem w).pos h_lt_hyp_1466
  by_cases hB0 : abelianHeightsDef_608 (⇑A.deriv_sum_eq_of_coeff_lem) (matrixDef_10 X k f I) = 0
  · have h0 : sumAbsDef = 0 := by
      rw [hB0, CoreArithmeticNs1714.artin_galois_eq_zero_lem_6] at h_step_hyp_62280
      rcases mul_eq_zero.1 h_step_hyp_62280.symm with h | h
      · exact absurd h (mul_ne_zero h_ne_zero_hyp_1996 h_lt_hyp_1466)
      · exact h
    rw [h0, mul_zero, map_zero]
    exact core_arithmetic_le_lem_1876 _ w
  have hBI : abelianHeightsDef_608 (⇑A.deriv_sum_eq_of_coeff_lem) (matrixDef_10 X k f (Subtype.val ∘ PolynomialRingsNs468)) ≠ 0 := by
    rw [← hI]
    exact hB0
  let p : B := ⟨(PolynomialRingsNs468, ⟨f, hf⟩), hBI⟩
  obtain ⟨submodule_eq_lem_196, hmw⟩ : ∃ x : ℝ, x = ∏ a ∈ S, max 1 (padicNormAbsPrimeDef w (X.z.val a)) := ⟨_, rfl⟩
  have matrix_linear_le_lem_796 : ∀ T : Finset X.K, 1 ≤ ∏ a ∈ T, max 1 (padicNormAbsPrimeDef w (X.z.val a)) := fun T =>
    Finset.prod_induction _ (fun x => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      fun x _ => le_max_left _ _
  have hm1 : 1 ≤ submodule_eq_lem_196 := by
    rw [hmw]
    exact matrix_linear_le_lem_796 S
  have ha : ∀ a ∈ S, norm_iff_lem w (X.z.val a) ≤ submodule_eq_lem_196 := by
    intro a haS
    rw [hP.1, hmw, ← Finset.mul_prod_erase S (fun x => max 1 (padicNormAbsPrimeDef w (X.z.val x))) haS]
    exact (le_max_right _ _).trans (le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) (matrix_linear_le_lem_796 _))
  obtain ⟨e, he0, hinf, hnon⟩ := supp_coeff_le_of_mvpoly_poly_lem_80 (norm_iff_lem w) submodule_eq_lem_196 hm1 ha p
  have h_lt_hyp_1230 : X.z.val (abelianHeightsDef_608 X.D (matrixDef_10 X k f (Subtype.val ∘ PolynomialRingsNs468) ∘ e)) ≠ 0 := he0
  have h_step_hyp_57044 : norm_iff_lem w (X.z.val ψ * X.z.val (abelianHeightsDef_608 (⇑A.deriv_sum_eq_of_coeff_lem) (matrixDef_10 X k f (Subtype.val ∘ PolynomialRingsNs468)))) ≤
      G g₁ * submodule_eq_lem_196 * norm_iff_lem w (X.z.val (abelianHeightsDef_608 X.D (matrixDef_10 X k f (Subtype.val ∘ PolynomialRingsNs468) ∘ e))) := hinf
  have h_prod_hyp_28 : IsNonarchimedean (norm_iff_lem w) →
      norm_iff_lem w (X.z.val ψ * X.z.val (abelianHeightsDef_608 (⇑A.deriv_sum_eq_of_coeff_lem) (matrixDef_10 X k f (Subtype.val ∘ PolynomialRingsNs468)))) ≤
        submodule_eq_lem_196 * norm_iff_lem w (X.z.val (abelianHeightsDef_608 X.D (matrixDef_10 X k f (Subtype.val ∘ PolynomialRingsNs468) ∘ e))) := hnon
  rw [← hI] at h_lt_hyp_1230 h_step_hyp_57044 h_prod_hyp_28
  have hcol : ∀ b, ∃ q : Φ, matrixDef_10 X k f I (e b) = q := by
    intro b
    refine Fin.addCases (motive := fun i => e b = i → ∃ q : Φ, matrixDef_10 X k f I i = q)
      (fun i hi => ?_) (fun b' _ => ⟨PolynomialRingsNs468 b', by rw [matrix_linear_eq_lem_2368, hI]; rfl⟩) (e b) rfl
    by_cases hik : i = k
    · rw [hik]
      exact ⟨⟨f, hf⟩, matrix_linear_eq_lem_3240 k f I⟩
    · refine (h_lt_hyp_1230 ?_).elim
      rw [matrix_linear_eq_zero_lem_234 A (matrixDef_10 X k f I ∘ e) b i (by rw [Function.comp_apply, hi, matrix_linear_eq_lem_10142 hik]),
        CoreArithmeticNs1714.artin_galois_eq_zero_lem_6]
  choose I' hI' using hcol
  have hcomp : matrixDef_10 X k f I ∘ e = Subtype.val ∘ I' := funext fun b => hI' b
  have hJ' : norm_iff_lem w (X.z.val (abelianHeightsDef_608 X.D (matrixDef_10 X k f I ∘ e))) ≤ norm_iff_lem w (X.z.val (abelianHeightsDef_608 X.D I)) := by
    rw [hcomp, hP.1, hP.1, hI]
    exact hIm I'
  have coreArithmeticDef_2274 : t * sumAbsDef * X.z.val (abelianHeightsDef_608 X.D I) =
      CoreArithmeticNs3878 * (X.z.val ψ * X.z.val (abelianHeightsDef_608 (⇑A.deriv_sum_eq_of_coeff_lem) (matrixDef_10 X k f I))) := by
    rw [h_step_hyp_62280, h_step_hyp_45322]
    ring
  have hA : norm_iff_lem w (t * sumAbsDef) * norm_iff_lem w (X.z.val (abelianHeightsDef_608 X.D I)) =
      norm_iff_lem w CoreArithmeticNs3878 * norm_iff_lem w (X.z.val ψ * X.z.val (abelianHeightsDef_608 (⇑A.deriv_sum_eq_of_coeff_lem) (matrixDef_10 X k f I))) := by
    rw [← map_mul, ← map_mul, coreArithmeticDef_2274]
  have mvpoly_poly_tot_deg_le_lem_206 : norm_iff_lem w CoreArithmeticNs3878 * submodule_eq_lem_196 ≤ ∏ a ∈ S, bound (ht (X.z.val a)) w := by
    rw [h_exists_hyp_264, hmw, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun a _ => mul_nonneg ((norm_iff_lem w).nonneg _) (zero_le_one.trans (le_max_left _ _)))
      fun a _ => ?_
    rw [hP.1]
    exact witt_subspace_le_of_prime_lem_26 w (X.z.val a)
  have hm0 : 0 ≤ submodule_eq_lem_196 := zero_le_one.trans hm1
  rcases w with _ | q
  · have h1 : norm_iff_lem none (t * sumAbsDef) * norm_iff_lem none (X.z.val (abelianHeightsDef_608 X.D I)) ≤
        G g₁ * (norm_iff_lem none CoreArithmeticNs3878 * submodule_eq_lem_196) * norm_iff_lem none (X.z.val (abelianHeightsDef_608 X.D I)) := by
      rw [hA]
      calc norm_iff_lem none CoreArithmeticNs3878 * norm_iff_lem none (X.z.val ψ * X.z.val (abelianHeightsDef_608 (⇑A.deriv_sum_eq_of_coeff_lem) (matrixDef_10 X k f I)))
          ≤ norm_iff_lem none CoreArithmeticNs3878 * (G g₁ * submodule_eq_lem_196 * norm_iff_lem none (X.z.val (abelianHeightsDef_608 X.D I))) :=
            mul_le_mul_of_nonneg_left (h_step_hyp_57044.trans (mul_le_mul_of_nonneg_left hJ'
              (mul_nonneg (Nat.cast_nonneg _) hm0))) ((norm_iff_lem none).nonneg _)
        _ = G g₁ * (norm_iff_lem none CoreArithmeticNs3878 * submodule_eq_lem_196) * norm_iff_lem none (X.z.val (abelianHeightsDef_608 X.D I)) := by ring
    calc norm_iff_lem none (t * sumAbsDef) ≤ G g₁ * (norm_iff_lem none CoreArithmeticNs3878 * submodule_eq_lem_196) := le_of_mul_le_mul_right h1 hpos
      _ ≤ G g₁ * ∏ a ∈ S, bound (ht (X.z.val a)) none := mul_le_mul_of_nonneg_left mvpoly_poly_tot_deg_le_lem_206 (Nat.cast_nonneg _)
      _ = G g₁ * Real.exp (∑ a ∈ S, ht (X.z.val a)) := by rw [sum_prod_mem_of_prime_lem]; rfl
      _ ≤ bound (J / (g + 1)) none := hinfty
  · have h1 : norm_iff_lem (some q) (t * sumAbsDef) * norm_iff_lem (some q) (X.z.val (abelianHeightsDef_608 X.D I)) ≤
        norm_iff_lem (some q) CoreArithmeticNs3878 * submodule_eq_lem_196 * norm_iff_lem (some q) (X.z.val (abelianHeightsDef_608 X.D I)) := by
      rw [hA]
      calc norm_iff_lem (some q) CoreArithmeticNs3878 * norm_iff_lem (some q) (X.z.val ψ * X.z.val (abelianHeightsDef_608 (⇑A.deriv_sum_eq_of_coeff_lem) (matrixDef_10 X k f I)))
          ≤ norm_iff_lem (some q) CoreArithmeticNs3878 * (submodule_eq_lem_196 * norm_iff_lem (some q) (X.z.val (abelianHeightsDef_608 X.D I))) :=
            mul_le_mul_of_nonneg_left ((h_prod_hyp_28 (hP.2.1 q)).trans (mul_le_mul_of_nonneg_left hJ' hm0))
              ((norm_iff_lem (some q)).nonneg _)
        _ = norm_iff_lem (some q) CoreArithmeticNs3878 * submodule_eq_lem_196 * norm_iff_lem (some q) (X.z.val (abelianHeightsDef_608 X.D I)) := by ring
    calc norm_iff_lem (some q) (t * sumAbsDef) ≤ norm_iff_lem (some q) CoreArithmeticNs3878 * submodule_eq_lem_196 := le_of_mul_le_mul_right h1 hpos
      _ ≤ ∏ a ∈ S, bound (ht (X.z.val a)) (some q) := mvpoly_poly_tot_deg_le_lem_206
      _ = bound (J / (g + 1)) (some q) := by rw [sum_prod_mem_of_prime_lem]; rfl

end Arithmetic2.MatrixLinearNs136.MatrixLinearNs2456
