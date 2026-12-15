import Proofs.CoreArithmetic.CoreArithmeticNs3898AbsLe356
import Proofs.PolynomialRings.PolynomialRingsNs1440AbelianHeightsMvpoly

noncomputable section
namespace Arithmetic2.CoreArithmeticNs1558
open NumberField Module Height MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SharpForm Arithmetic2.CompleteVarieties SchemesCurvesPointsNs
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs)
open Arithmetic2.V.SharpForm.PolynomialRingsNs1440 (polynomialRingsDef_868)

namespace CoreArithmeticNs3898

private theorem abelian_heights_prop_of_mvpoly_poly_lem_2 {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (h : ConvexMeasurePermNs 2 b P) : Bounded2 b P :=
  ⟨h.1, h.2⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_112 {σ : Type} {g b : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ b) (h : Bounded2 g P) :
    ConvexMeasurePermNs 2 b P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem abelian_heights_prop_lem_178 {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, core_arithmetic_eq_lem_15176⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, core_arithmetic_eq_lem_15176⟩

private theorem polynomial_rings_prop_lem_1934 {K : Type} [Field K] [CharZero K] {n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) (h : ∀ f, ∃ g, AlgOfSize g τ f) : IsTranscendenceBasis ℚ τ := by
  rw [hτ.isTranscendenceBasis_iff_isAlgebraic]
  refine ⟨fun f => ?_⟩
  by_contra hf
  obtain ⟨g, H, hH, -, witt_subspace_eq_zero_lem_174⟩ := h f
  have hind := (hτ.option_iff_transcendental f).2 hf
  apply hH
  have h1 : aeval (fun o : Option (Fin n) => o.elim f τ) (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
    rw [MvPolynomial.aeval_map_algebraMap]
    exact witt_subspace_eq_zero_lem_174
  have h2 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
    rw [algebraicIndependent_iff_injective_aeval] at hind
    exact hind (h1.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem polynomial_rings_ne_zero_lem_36 {k : Type} [Field k] {V : SchemesCurvesPointsNs k} {D : V.SchemesCurvesNs8}
    {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1) (hf : D.IsSchemesCurvesMemPred18 U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

private theorem polynomial_rings_prop_lem_1316 {F : Type} [Field F] [NumberField F] {𝒢 : Germ F} {Φ Ψ : Set 𝒢.K} (h : Φ ⊆ Ψ)
    {N : ℕ+} {w : Place F} {ℓ : ℝ} (hΦ : 𝒢.IsLogExistsPred50 Φ N w ℓ) : 𝒢.IsLogExistsPred50 Ψ N w ℓ := by
  obtain ⟨u, hu, matrix_eq_zero_lem_168, hle⟩ := hΦ
  exact ⟨u, fun i => h (hu i), matrix_eq_zero_lem_168, hle⟩

private theorem abelian_heights_le_of_log_lem_6 {h_step_hyp_19484 MatrixLinearNs718 H Y S B E d idealNormIdealDiscrDef_2 C1 PolynomialRingsNs736 g : ℝ} (hsum : MatrixLinearNs718 = h_step_hyp_19484) (h_eq_hyp_322 : MatrixLinearNs718 ≤ 1 / B * H + E + 2 * d * idealNormIdealDiscrDef_2)
    (hH : H ≤ S * (Y + d * C1)) (h_ne_zero_hyp_280 : 0 ≤ H) (hS : 0 < S) (hSB : (g + 1) * S ≤ B) (hg : 0 ≤ g) (hd : 0 ≤ d)
    (hC : 2 * idealNormIdealDiscrDef_2 + C1 ≤ PolynomialRingsNs736) (val_fld_5610 : 0 ≤ C1) : h_step_hyp_19484 ≤ 1 / (g + 1) * Y + (E + d * PolynomialRingsNs736) := by
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hSB
  have h_le_hyp_4622 : 0 ≤ Y + d * C1 := by
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
  have h1 : 1 / B * H ≤ 1 / (g + 1) * (Y + d * C1) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hB]
    calc H ≤ S * (Y + d * C1) := hH
      _ = 1 / (g + 1) * (Y + d * C1) * ((g + 1) * S) := by field_simp
      _ ≤ 1 / (g + 1) * (Y + d * C1) * B := by
        apply mul_le_mul_of_nonneg_left hSB
        positivity
  have h2 : 1 / (g + 1) * (d * C1) ≤ d * C1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hd val_fld_5610]
  have h3 : d * (2 * idealNormIdealDiscrDef_2 + C1) ≤ d * PolynomialRingsNs736 := mul_le_mul_of_nonneg_left hC hd
  rw [← hsum]
  nlinarith


variable {F : Type} [Field F] [NumberField F]

open Classical in
def IsLogSuppSumNeZeroPred {ι : Type} (κ : ι → F) (φ : F) (b : Place F → ι) (T : Finset (Place F)) (x : T → ℝ) (w : Place F) : ℝ :=
  -Real.log (w.norm (κ (b w) / φ)) + if hw : w ∈ T then x ⟨w, hw⟩ else 0

private theorem polynomial_rings_prop_of_log_supp_lem (hPL : WittSubspaceNs188) {ι : Type} [Finite ι] (κ : ι → F) (hκ : ∀ i, κ i ≠ 0) (φ : F)
    (hφ : φ ≠ 0) (b : Place F → ι) (T : Finset (Place F)) (x : T → ℝ) :
    (IsLogSuppSumNeZeroPred κ φ b T x).support.Finite ∧ ∑ᶠ w, IsLogSuppSumNeZeroPred κ φ b T x w =
      (∑ᶠ w : Place F, -Real.log (w.norm (κ (b w)))) + ∑ w : T, x w := by
  classical
  obtain ⟨hm, -, hp, -, -⟩ := hPL F
  have hpos : ∀ (w : Place F) (y : F), y ≠ 0 → 0 < w.norm y := fun w y hy =>
    lt_of_le_of_ne (hm w y y).2.2.1 (Ne.symm fun h0 => hy ((hm w y y).2.2.2.1.mp h0))
  set A : Place F → ℝ := fun w => -Real.log (w.norm (κ (b w))) with hA
  set B : Place F → ℝ := fun w => Real.log (w.norm φ) with hB
  set X : Place F → ℝ := fun w => if hw : w ∈ T then x ⟨w, hw⟩ else 0 with hX
  have matrix_linear_exists_lem_288 : ∀ w, IsLogSuppSumNeZeroPred κ φ b T x w = A w + B w + X w := by
    intro w
    have hk := hpos w _ (hκ (b w))
    have hf := hpos w _ hφ
    have log_height_le_lem_26 : w.norm (κ (b w) / φ) = w.norm (κ (b w)) * (w.norm φ)⁻¹ := by
      rw [div_eq_mul_inv, (hm w _ _).1, (hm w φ φ).2.1]
    have hl : -Real.log (w.norm (κ (b w) / φ)) = A w + B w := by
      rw [log_height_le_lem_26, Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      simp only [hA, hB]
      ring
    by_cases hw : w ∈ T
    · simp only [IsLogSuppSumNeZeroPred, hl, hX, hw, ↓reduceDIte]
    · simp only [IsLogSuppSumNeZeroPred, hl, hX, hw, ↓reduceDIte]
  have h_step_hyp_35700 : ∀ w, w ∉ T → X w = 0 := fun w hw => by simp only [hX, hw, ↓reduceDIte]
  have h_step_hyp_352 : A.support.Finite := by
    refine (Set.finite_iUnion fun i => (hp (κ i) (hκ i)).1).subset fun w hw => ?_
    refine Set.mem_iUnion.mpr ⟨b w, fun h1 => hw ?_⟩
    simp only [hA, h1, Real.log_one, neg_zero]
  have hBf : B.support.Finite :=
    (hp φ hφ).1.subset fun w hw h1 => hw (by simp only [hB, h1, Real.log_one])
  have h_fin_place_prod_eq_hyp_2 : X.support.Finite := T.finite_toSet.subset fun w hw => by
    by_contra hT
    exact hw (h_step_hyp_35700 w (Finset.mem_coe.not.mp hT))
  have hAB : (Function.support fun w => A w + B w).Finite :=
    (h_step_hyp_352.union hBf).subset (Function.support_add _ _)
  have heq : IsLogSuppSumNeZeroPred κ φ b T x = fun w => A w + B w + X w := funext matrix_linear_exists_lem_288
  refine ⟨heq ▸ (hAB.union h_fin_place_prod_eq_hyp_2).subset (Function.support_add _ _), ?_⟩
  have hsB : ∑ᶠ w, B w = 0 := (hp φ hφ).2
  have hXs : ∑ᶠ w, X w = ∑ w : T, x w := by
    rw [finsum_eq_sum_of_support_subset X (s := T) fun w hw => by
      by_contra hT
      exact hw (h_step_hyp_35700 w (Finset.mem_coe.not.mp hT)), ← Finset.sum_coe_sort T X]
    exact Finset.sum_congr rfl fun w _ => by simp only [hX, w.2, ↓reduceDIte]
  rw [heq, finsum_add_distrib hAB h_fin_place_prod_eq_hyp_2, finsum_add_distrib h_step_hyp_352 hBf, hsB, hXs, add_zero]

private theorem polynomial_rings_prop_lem_1744 (hPL : WittSubspaceNs188) {𝒢 : Germ F} {Φ : Set 𝒢.K} {N M : ℕ+} (hNM : N ∣ M)
    {w : Place F} {ℓ : ℝ} (hΦ : 𝒢.IsLogExistsPred50 Φ N w ℓ) : 𝒢.IsLogExistsPred50 Φ M w ℓ := by
  obtain ⟨k, rfl⟩ := hNM
  obtain ⟨u, hu, matrix_eq_zero_lem_168, hle⟩ := hΦ
  refine ⟨u, hu, matrix_eq_zero_lem_168, hle.trans ?_⟩
  have h := (hPL F).2.1 w N k
  have hk := ((hPL F).2.1 w k 1).1
  rw [h.2.1, Real.log_mul (zero_lt_one.trans_le h.1).ne' (zero_lt_one.trans_le hk).ne']
  have := Real.log_nonneg hk
  linarith

end CoreArithmeticNs3898

open CoreArithmeticNs3898 in
theorem polynomial_rings_eq_lem_6552 : CoreArithmeticNs3898 := by
  intro hPL h_step_hyp_40508 h_step_hyp_21180 hLP h_step_hyp_1986 hSR hCe hBC h_step_hyp_24600 h_le_hyp_3870 hCF hPG e err h_le_hyp_14450
  intro g n k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  classical
  beta_reduce
  have hCF := hCF g
  obtain ⟨h_step_hyp_38584, h_le_hyp_5284, h_step_hyp_19598, h_step_hyp_24042⟩ := core_arithmetic_le_lem_1082 g
  have h_abs_finite_hyp : ∀ m' ≤ g, (size (artinGaloisDef_40 g) + 2) ^ (m' + 3) ≤ schemesCurvesDef_834 g := fun m' hm' => polynomial_rings_le_lem_994 hm'
  have hframe := core_arithmetic_le_lem_6108 g n
  have h_eq_hyp_5424 := core_arithmetic_le_lem_4222 g n
  have h_step_hyp_46952 : ∀ s' x, s' ≤ g → x ≤ 2 ^ schemesCurvesDef_834 g → s' + x ≤ inj_exists_of_matrix_lem g := fun _ _ h1 h2 => core_arithmetic_le_lem_1064 h1 h2
  have h_le_hyp_14446 : ∀ s' m', s' ≤ g → m' ≤ g → s' + s' ^ m' ≤ inj_exists_of_matrix_lem g := fun _ _ h1 h2 => core_arithmetic_le_lem_4714 h1 h2
  have h_step_hyp_49996 := artin_galois_le_lem_590 g n
  have h_step_hyp_2866 := core_arithmetic_le_lem_5234 g
  have hN : IsLogPrimeEqPred 1 (size (g + 1 + sumDef_256 (g + 1) 5)) = schemesCurvesDef_864 g := rfl
  unfold schemesCurvesDef_738
  generalize artinGaloisDef_40 g = L₁ at hCF h_le_hyp_5284 h_step_hyp_24042 h_abs_finite_hyp hframe h_step_hyp_2866
  generalize schemesCurvesDef_834 g = β₁ at h_abs_finite_hyp h_eq_hyp_5424 h_step_hyp_46952
  generalize schemesCurvesDef_362 g n = β₀ at hframe h_eq_hyp_5424 h_step_hyp_49996 ⊢
  generalize inj_exists_of_matrix_lem g = a₂ at h_step_hyp_38584 h_le_hyp_5284 h_step_hyp_19598 h_step_hyp_46952 h_le_hyp_14446 ⊢
  generalize schemesCurvesDef_864 g = N₁ at hN ⊢
  by_cases hx : Exceptional (e g β₀ (finrank ℚ F) + size (a₂ + sumDef_256 a₂ 3)) (P.value_2 ∘ 𝒜.τ)
  · exact Or.inl hx
  right
  intro b T Y W c h j hb hD
  have hqs : q + s ≤ g := h𝒜.1
  have hdim : V.dim ≤ s := by
    simpa using Fintype.card_le_of_injective _ 𝒜.independent.injective.of_comp
  have h_le_hyp_3058 : sumDef_256 a₂ 0 ≤ sumDef_256 a₂ 3 := abelian_heights_le_lem_308 _ (by norm_num)
  have h_le_hyp_13290 : g ≤ size (g + 1) := (Nat.le_succ g).trans (abelian_heights_le_lem_18 _)
  obtain ⟨h_step_hyp_29076, deriv_sum_eq_of_coeff_lem, diff_deriv_eq_lem_12⟩ := h_step_hyp_40508 k V 𝒜.τ 𝒜.independent
  have hτ := polynomial_rings_prop_lem_1934 𝒜.independent h_step_hyp_29076
  obtain ⟨z, witt_subspace_prop_lem_538, h_mem_hyp_1534, h_step_hyp_16736, h_step_hyp_14458⟩ := hLP k V F P
  have h_mem_hyp_3280 : ∀ i j, 𝒜.t i j ∈ z.A := fun i j =>
    (h_mem_hyp_1534 _).2 (((𝒜.mvpolyPolyDef_1202 i) _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt (hP i))
  let 𝒢 : Germ F := polynomialRingsDef_868 𝒜 deriv_sum_eq_of_coeff_lem diff_deriv_eq_lem_12 hτ z h_step_hyp_16736 h_step_hyp_14458 fun i => h_mem_hyp_3280 0 (𝒜.base i)
  have zmodDef_48 : z.val ∘ 𝒢.T = P.value_2 ∘ 𝒜.τ := by
    rw [witt_subspace_prop_lem_538]
    rfl
  have h_not_hyp_186 : ¬ Exceptional (size (a₂ + sumDef_256 a₂ 3)) (z.val ∘ 𝒢.T) := fun h' =>
    hx (abelian_heights_prop_lem_178 (by omega) (zmodDef_48 ▸ h'))
  have h_not_hyp_152 : ¬ Exceptional (e g β₀ (finrank ℚ F)) (z.val ∘ 𝒢.T) := fun h' =>
    hx (abelian_heights_prop_lem_178 (by omega) (zmodDef_48 ▸ h'))
  have h_le_hyp_4028 : ∀ a' L k', V.dim ≤ a' → a' ≤ L → L + sumDef_256 a' k' ≤ a₂ + sumDef_256 a₂ 3 →
      𝒢.SchemesCurvesNs180 a' 2 L k' := by
    intro a' L k' h1 h2 h3
    exact ⟨h1, h2, le_rfl, fun H hH hs h0 => h_not_hyp_186 ⟨H, hH,
      ⟨(abelian_heights_prop_of_mvpoly_poly_lem_2 hs).1.trans (polynomial_rings_le_lem_1326 h3), (abelian_heights_prop_of_mvpoly_poly_lem_2 hs).2.trans
        (Nat.pow_le_pow_right two_pos (polynomial_rings_le_lem_1326 h3))⟩, h0⟩⟩
  have h_step_hyp_14068 : ∀ k', k' ≤ 4 → 𝒢.SchemesCurvesNs180 (g + 1) 2 (g + 1) k' := fun k' hk' =>
    h_le_hyp_4028 _ _ _ (by omega) le_rfl (by have := abelian_heights_le_lem_308 (g + 1) hk'; omega)
  have h_step_hyp_27298 : 𝒢.SchemesCurvesNs180 (g + 1) 2 L₁ 3 := h_le_hyp_4028 _ _ _ (by omega) (by omega) (by omega)
  have h_step_hyp_43838 : 𝒢.SchemesCurvesNs180 a₂ 2 a₂ 3 := h_le_hyp_4028 _ _ _ (by omega) le_rfl le_rfl
  have h_le_hyp_5856 : 𝒢.SchemesCurvesNs180 a₂ 2 a₂ 0 := h_le_hyp_4028 _ _ _ (by omega) le_rfl (by omega)
  have log_height_finrank_log_le_lem_8 : ∀ f, AlgOfSize g 𝒜.τ f → Sized2 2 (g + 1) 𝒢.T f := by
    rintro f ⟨H, hH, hb, h0⟩
    exact ⟨H, hH, polynomial_rings_prop_of_mvpoly_poly_lem_112 h_le_hyp_13290 hb, h0⟩
  have h_step_hyp_46094 : ∀ i j, 𝒢.MatrixLinearNs2330 2 (g + 1) (𝒜.t i j) := fun i j => ⟨h_mem_hyp_3280 i j, log_height_finrank_log_le_lem_8 _ (h𝒜.2 i j)⟩
  have hreg : ∀ f, AlgOfSize g 𝒜.τ f → 𝒢.MatrixLinearNs2330 2 (g + 1) f := fun f hf =>
    hSR F (Fin s) 𝒢 (g + 1) 2 (g + 1) (𝒜.t 0) (h_step_hyp_14068 3 (by norm_num)) (h_step_hyp_46094 0) 𝒜.schemes_curves_ne_zero_lem_170 f (log_height_finrank_log_le_lem_8 f hf)
  have matrix_linear_eq_of_mvpoly_poly_lem_444 := fun L => (h_step_hyp_21180 F 𝒢 (g + 1) 2 L).2.2.2.1
  have hs1 : 𝒢.s ≤ g + 1 := show V.dim ≤ g + 1 by omega
  have log_height_le_lem_26 : ∀ x y : V.K, 𝒢.MatrixLinearNs2330 2 (g + 1) x → 𝒢.MatrixLinearNs2330 2 (g + 1) y → y ≠ 0 →
      𝒢.MatrixLinearNs2330 2 (g + 2 + sumDef_256 (g + 1) 1) (x / y) ∧ z.val (x / y) = z.val x / z.val y ∧ z.val y ≠ 0 := by
    intro x y hx' hy hy0
    obtain ⟨coeff_ne_zero_of_val_lem, hyi⟩ := (h_step_hyp_21180 F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 y (h_step_hyp_14068 0 (by norm_num)) hy
    have hx2 : 𝒢.MatrixLinearNs2330 2 (g + 2) x := 𝒢.polynomial_rings_le_lem_1544 (by norm_num) le_rfl (by omega) hx'
    have hmul := matrix_linear_prop_lem_2382 𝒢 (matrix_linear_eq_of_mvpoly_poly_lem_444 (g + 2)) (by omega) (by omega) (by omega) le_rfl hx2 hyi
    have e2 : (y * y⁻¹ : V.K) = 1 := mul_inv_cancel₀ hy0
    have hv1 : z.val y * z.val y⁻¹ = 1 :=
      calc z.val y * z.val y⁻¹ = z.val (y * y⁻¹) := (artin_galois_mem_lem_24 z hy.1 hyi.1).symm
        _ = z.val 1 := by rw [e2]
        _ = 1 := tensor_liouville_eq_zero_lem_2 z
    refine ⟨by rw [div_eq_mul_inv]; exact hmul, ?_, coeff_ne_zero_of_val_lem hy0⟩
    calc z.val (x / y) = z.val (x * y⁻¹) := by rw [div_eq_mul_inv]
      _ = z.val x * z.val y⁻¹ := artin_galois_mem_lem_24 z hx2.1 hyi.1
      _ = z.val x / z.val y := by rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hv1]
  have matrix_linear_le_lem_796 : ∀ i j, 𝒢.MatrixLinearNs2330 2 (g + 1 + sumDef_256 (g + 1) 1) (1 + 𝒜.t i j : V.K) := by
    intro i j
    have hS := Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_le_lem_1276
    have h1 := (matrix_linear_eq_of_mvpoly_poly_lem_444 (g + 1)) (Fin 1) ![𝒜.t i j] (C 1 + X 0) hs1 (by omega) le_rfl
      (by rw [Fintype.card_fin]; exact Nat.one_le_two_pow) (fun l => by fin_cases l; exact h_step_hyp_46094 i j)
      (matrix_linear_prop_of_mvpoly_poly_lem_368 (by norm_num) _ ((hS (Fin 1) 2 1 1 _ _ le_rfl).2.2.1
        (mvpoly_poly_prop_lem_94 le_rfl 1 (by norm_num)) (mvpoly_poly_prop_lem_50 (by norm_num) 0)))
    simp only [map_add, map_one, aeval_X] at h1
    exact h1
  set Φ : Set V.K := {f | AlgOfSize (size L₁) 𝒜.τ f} with hΦ
  have prop_fld_860 := hCe V.K (Fin V.dim) (size L₁) 𝒜.τ 𝒜.independent
  have hcard : Φ.ncard ≤ 2 ^ β₁ := prop_fld_860.2.trans (Nat.pow_le_pow_right two_pos
    (by rw [Fintype.card_fin]; exact h_abs_finite_hyp V.dim (by omega)))
  have h_iff_hyp_36 : ∀ f, AlgOfSize g 𝒜.τ f → f ∈ Φ := fun f hf => abelian_heights_prop_lem_178 h_step_hyp_2866 hf
  have h_submodule_mem_hyp_18 : ∀ i j, 1 + 𝒜.t i j ∈ Φ := fun i j => by
    obtain ⟨-, H, hH, hs, h0⟩ := matrix_linear_le_lem_796 i j
    exact abelian_heights_prop_lem_178 (polynomial_rings_le_lem_1326 h_step_hyp_24042) ⟨H, hH, abelian_heights_prop_of_mvpoly_poly_lem_2 hs, h0⟩
  have h_mem_hyp_4130 : ∀ u ∈ Φ, 𝒢.MatrixLinearNs2330 2 L₁ u := fun u hu => by
    have hu' : AlgOfSize (size L₁) 𝒜.τ u := hu
    obtain ⟨H, hH, hb, h0⟩ := hu'
    exact hSR F (Fin s) 𝒢 (g + 1) 2 L₁ (𝒜.t 0) h_step_hyp_27298
      (fun l => 𝒢.polynomial_rings_le_lem_1544 (by norm_num) le_rfl (by omega) (h_step_hyp_46094 0 l)) 𝒜.schemes_curves_ne_zero_lem_170 u
      ⟨H, hH, polynomial_rings_prop_of_mvpoly_poly_lem_112 le_rfl hb, h0⟩
  rcases h_le_hyp_14450 F 𝒢 g (g + 1) L₁ β₀ prop_fld_860.1.toFinset (show V.dim ≤ g by omega) h_step_hyp_27298 hframe
      ((Set.ncard_eq_toFinset_card Φ prop_fld_860.1).symm.le.trans
        (hcard.trans (Nat.pow_le_pow_right two_pos h_eq_hyp_5424)))
      (fun u hu => h_mem_hyp_4130 u (prop_fld_860.1.mem_toFinset.1 hu)) with hex | hgf
  · exact absurd hex h_not_hyp_152
  have h_eq_hyp_9410 := h_step_hyp_1986 k V q s 𝒜 deriv_sum_eq_of_coeff_lem diff_deriv_eq_lem_12
  have hbc := hBC F 𝒢 (g + 1) (g + 1) (q + 1) s 𝒜.t (h_step_hyp_14068 1 (by norm_num)) (by omega)
    (fun i j => ⟨𝒜.ne_zero i j, h_step_hyp_46094 i j⟩) h_eq_hyp_9410.1
  rw [hN] at hbc
  have hb1 : ∀ (w : Place F) (N : ℕ+), 1 ≤ w.bound N := fun w N => ((hPL F).2.1 w N 1).1
  have h_step_hyp_7160 : ∀ (w : Place F) j, w.norm (z.val (𝒜.t (b w) j)) ≤ w.bound N₁ := by
    intro w j
    obtain ⟨i, hi⟩ := hbc w
    have hi' : ∀ j, w.norm (P.value_2 (𝒜.t i j)) ≤ w.bound N₁ := by
      intro j
      rw [← witt_subspace_prop_lem_538]
      exact hi j
    rw [witt_subspace_prop_lem_538]
    exact (hb w).2 i (hP i) _ (hb1 w _) hi' j
  have h_step_hyp_58350 : AlgebraicIndependent ℚ fun l : Fin V.dim => σ l.succ / σ 0 :=
    hA.2.2.2.restrictScalars (algebraMap ℚ k).injective
  have h_step_hyp_32836 := h_le_hyp_3870 F 𝒢 (g + 1) (g + 1) (q + 1) s m 𝒜.t a σ (h_step_hyp_14068 3 (by norm_num)) (by omega) hA.1 (by omega)
    (fun i j => h_step_hyp_46094 i j) (fun i => ⟨polynomial_rings_ne_zero_lem_36 ⟨P.pt, hP i⟩ (ha i).1, hreg _ (ha i).2⟩)
    (fun l => hreg _ (hσ l)) hA.2.1 h_step_hyp_58350
    (fun i O hO l => (h_eq_hyp_9410.2 i ⟨P.pt, hP i⟩).2 A m (a i) (σ l) (ha i).1 (hA.2.2.1 l) O hO) b N₁
    h_step_hyp_7160
  rw [← witt_subspace_prop_lem_538]
  have h_ne_zero_hyp_34 : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have h_le_hyp_5262 : ∀ i, κ i ≠ 0 := fun i => polynomial_rings_ne_zero_lem_36 ⟨P.pt, hP i⟩ (hκ i).1
  have h_ne_zero_hyp_1860 : ∀ f : V.K, AlgOfSize g 𝒜.τ f → f ≠ 0 → z.val f ≠ 0 := fun f hf core_arithmetic_eq_zero_lem_46 =>
    ((h_step_hyp_21180 F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 f (h_step_hyp_14068 0 (by norm_num)) (hreg f hf)).1 core_arithmetic_eq_zero_lem_46
  set x : T → ℝ := fun w => -(c w : ℝ) * Real.log (⨆ i, w.1.norm (z.val (h w i))) +
    Real.log (⨆ i, w.1.norm (z.val (j w i))) - w.1.logNorm with h_step_hyp_6264
  obtain ⟨hfin, h_step_hyp_41832⟩ := polynomial_rings_prop_of_log_supp_lem hPL (fun i => z.val (κ i)) (fun i => h_ne_zero_hyp_1860 _ (hκ i).2 (h_le_hyp_5262 i))
    (z.val φ) (h_ne_zero_hyp_1860 _ hφ h_ne_zero_hyp_34) b T x
  have key := hgf (IsLogPrimeEqPred N₁ (size (a₂ + sumDef_256 a₂ 4)) *
      (N₁ ^ (g + 1) * IsLogPrimeEqPred N₁ (size (a₂ + sumDef_256 a₂ 5))))
    (IsLogSuppSumNeZeroPred (fun i => z.val (κ i)) (z.val φ) b T x) hfin (fun w => by
      refine polynomial_rings_prop_lem_1316 (Φ := Φ) (fun u hu => prop_fld_860.1.mem_toFinset.2 hu) ?_
      obtain ⟨hq, hqv, -⟩ := log_height_le_lem_26 (κ (b w)) φ (hreg _ (hκ _).2) (hreg _ hφ) h_ne_zero_hyp_34
      by_cases hw : w ∈ T
      · have h_le_hyp_2874 := hD ⟨w, hw⟩
        have hpf := hCF k V q s 𝒜 deriv_sum_eq_of_coeff_lem K φ (κ (b w)) (b w) (Y ⟨w, hw⟩) (W ⟨w, hw⟩) (c ⟨w, hw⟩) (h ⟨w, hw⟩)
          (j ⟨w, hw⟩) h𝒜 ⟨P.pt, hP _⟩ diff_deriv_eq_lem_12 hK hφ (hκ _) h_le_hyp_2874.1 h_le_hyp_2874.2.1 h_le_hyp_2874.2.2.1 h_le_hyp_2874.2.2.2.1 h_le_hyp_2874.2.2.2.2
        have matrix_eq_lem_2288 := hPG F 𝒢 a₂ a₂ s g Φ (𝒜.t (b w)) φ (κ (b w)) (c ⟨w, hw⟩) (h ⟨w, hw⟩)
          (j ⟨w, hw⟩) w N₁ h_le_hyp_5856 prop_fld_860.1 (h_step_hyp_46952 _ _ (show s ≤ g by omega) hcard)
          (fun u hu => 𝒢.polynomial_rings_le_lem_1544 (by norm_num) le_rfl (by omega) (h_mem_hyp_4130 u hu))
          (fun i => h_iff_hyp_36 _ (h𝒜.2 _ i)) (h_iff_hyp_36 _ hφ) (h_iff_hyp_36 _ (hκ _).2)
          (fun i => ⟨h_iff_hyp_36 _ (h_le_hyp_2874.2.2.2.2 i).1, h_iff_hyp_36 _ (h_le_hyp_2874.2.2.2.2 i).2⟩) hpf (h_step_hyp_7160 w)
        have h_abs_hyp_36 : IsLogSuppSumNeZeroPred (fun i => z.val (κ i)) (z.val φ) b T x w =
            -Real.log (w.norm (z.val (κ (b w)) / z.val φ)) +
              (-(c ⟨w, hw⟩ : ℝ) * Real.log (⨆ i, w.norm (z.val (h ⟨w, hw⟩ i))) +
                Real.log (⨆ i, w.norm (z.val (j ⟨w, hw⟩ i))) - w.logNorm) := by
          simp only [IsLogSuppSumNeZeroPred, hw, ↓reduceDIte, h_step_hyp_6264]
        rw [h_abs_hyp_36]
        exact polynomial_rings_prop_lem_1744 hPL (dvd_mul_right _ _) matrix_eq_lem_2288
      · have matrix_eq_lem_2288 := (h_step_hyp_24600 F 𝒢 a₂ a₂ s (𝒜.t (b w)) (κ (b w) / φ : V.K) w N₁ h_step_hyp_43838
          (fun j => 𝒢.polynomial_rings_le_lem_1544 (by norm_num) le_rfl (by omega) (h_step_hyp_46094 _ j))
          (𝒢.polynomial_rings_le_lem_1544 (by norm_num) le_rfl (by omega) hq) (h_step_hyp_7160 w)).2
          (h_le_hyp_14446 s 𝒢.s (show s ≤ g by omega) (show V.dim ≤ g by omega))
          ((h_eq_hyp_9410.2 (b w) ⟨P.pt, hP _⟩).1 K φ (κ (b w)) hK (hκ _).1).1
        have h_abs_hyp_36 : IsLogSuppSumNeZeroPred (fun i => z.val (κ i)) (z.val φ) b T x w =
            -Real.log (w.norm (z.val (κ (b w) / φ))) := by
          simp only [IsLogSuppSumNeZeroPred, hw, ↓reduceDIte, hqv, add_zero]
        rw [h_abs_hyp_36]
        refine polynomial_rings_prop_lem_1744 hPL ?_ (polynomial_rings_prop_lem_1316 (fun u hu => ?_) matrix_eq_lem_2288)
        · exact Dvd.dvd.mul_left (mul_dvd_mul (pow_dvd_pow _ (show V.dim + 1 ≤ g + 1 by omega)) dvd_rfl) _
        · rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · exact h_iff_hyp_36 _ (h𝒜.2 _ i)
          · exact h_submodule_mem_hyp_18 _ i)
  have h_ne_zero_hyp_280 : 0 ≤ ∑ i, logHeight₁ (z.val (𝒢.T i)) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hS := mvpoly_poly_le_lem_124 (g + 1 + sumDef_256 (g + 1) 3)
  have hSB := h_step_hyp_49996
  generalize size (g + 1 + sumDef_256 (g + 1) 3) = S at h_step_hyp_32836 hS hSB
  generalize IsLogPrimeEqPred N₁ (size (g + 1 + sumDef_256 (g + 1) 5)) = N₃ at h_step_hyp_32836 ⊢
  generalize IsLogPrimeEqPred N₁ (size (a₂ + sumDef_256 a₂ 4)) *
      (N₁ ^ (g + 1) * IsLogPrimeEqPred N₁ (size (a₂ + sumDef_256 a₂ 5))) = N₂ at key ⊢
  have val_fld_5610 : 0 ≤ 1 + 2 * Real.log ((N₃ : ℕ) : ℝ) :=
    add_nonneg zero_le_one (mul_nonneg zero_le_two (Real.log_natCast_nonneg _))
  have hC : 2 * Real.log ((N₂ : ℕ) : ℝ) + (1 + 2 * Real.log ((N₃ : ℕ) : ℝ)) ≤
      1 + 2 * Real.log (((N₂ * N₃ : ℕ+) : ℕ) : ℝ) := by
    rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 N₂.ne_zero) (Nat.cast_ne_zero.2 N₃.ne_zero)]
    exact le_of_eq (by ring)
  exact abelian_heights_le_of_log_lem_6 h_step_hyp_41832 key h_step_hyp_32836 h_ne_zero_hyp_280 (by exact_mod_cast hS) (by exact_mod_cast hSB) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hC val_fld_5610

end Arithmetic2.CoreArithmeticNs1558
