module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly220
public import Proofs.WittSubspace.WittSubspaceFieldNs2FieldPolyDerivNe

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial NumberField Height Module CoreArithmeticNs3828

open Arithmetic2.AbelianHeights.WittSubspaceFieldNs2

private lemma fin_place_sum_mem_of_prime_lem {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) (f : FinitePlace K → ℝ) :
    ∑ᶠ (w : FinitePlace K) (_ : w ∈ IsFinPlaceIdealAbsExistsPred K S), f w =
      ∑ w ∈ (witt_subspace_finite_of_prime_lem (K := K) hS).toFinset, f w :=
  finsum_mem_eq_finite_toFinset_sum f (witt_subspace_finite_of_prime_lem hS)

private lemma witt_subspace_eq_of_prime_lem_86 {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) {ι : Type} [Finite ι] {l : K} {x : ι → K} (hl : l ≠ 0)
    (hprim : ∀ q ∈ S, IsPrimeSpectrumIdealValExistsPred q (fun i => l * x i)) :
    finPlaceLogSumDef S l = -IsFinPlaceIdealLogExistsPred S x := by
  have key : ∀ w ∈ (witt_subspace_finite_of_prime_lem (K := K) hS).toFinset,
      Real.log (w l) = -Real.log (⨆ i, w (x i)) := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := (Set.Finite.mem_toFinset _).mp hw
    have h1 := witt_subspace_eq_of_fin_place_ideal_lem_4 (hprim q hq) w hqw
    simp only [map_mul] at h1
    rw [← Real.mul_iSup_of_nonneg (apply_nonneg w l)] at h1
    have hpos : 0 < w l := FinitePlace.pos_iff.mpr hl
    have h2 : (⨆ i, w (x i)) = (w l)⁻¹ := eq_inv_of_mul_eq_one_right h1
    rw [h2, Real.log_inv, neg_neg]
  unfold finPlaceLogSumDef IsFinPlaceIdealLogExistsPred
  rw [fin_place_sum_mem_of_prime_lem hS, fin_place_sum_mem_of_prime_lem hS, Finset.sum_congr rfl key,
    Finset.sum_neg_distrib]

private lemma witt_subspace_eq_of_prime_lem_18 {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) {ι : Type} [Finite ι] {l G : K} {W : ι → K} (hl : l ≠ 0)
    (hG : G ≠ 0) (k : ℕ) (hprim : ∀ q ∈ S, IsPrimeSpectrumIdealValExistsPred q (fun i => l ^ k * W i / G)) :
    finPlaceLogSumDef S G = k * finPlaceLogSumDef S l + IsFinPlaceIdealLogExistsPred S W := by
  have key : ∀ w ∈ (witt_subspace_finite_of_prime_lem (K := K) hS).toFinset,
      Real.log (w G) = k * Real.log (w l) + Real.log (⨆ i, w (W i)) := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := (Set.Finite.mem_toFinset _).mp hw
    have h1 := witt_subspace_eq_of_fin_place_ideal_lem_4 (hprim q hq) w hqw
    have h_eq_hyp_2620 : 0 < w G := FinitePlace.pos_iff.mpr hG
    have combinatorics_graph_ne_zero_lem_98 : 0 < w l := FinitePlace.pos_iff.mpr hl
    have h3 : ∀ i, w (l ^ k * W i / G) = (w l ^ k * (w G)⁻¹) * w (W i) := by
      intro i
      rw [map_div₀, map_mul, map_pow]
      ring
    simp only [h3] at h1
    rw [← Real.mul_iSup_of_nonneg (by positivity)] at h1
    have h4 : (⨆ i, w (W i)) = w G / w l ^ k := by
      field_simp at h1 ⊢
      linarith
    rw [h4, Real.log_div h_eq_hyp_2620.ne' (by positivity), Real.log_pow]
    ring
  unfold finPlaceLogSumDef IsFinPlaceIdealLogExistsPred
  rw [fin_place_sum_mem_of_prime_lem hS, fin_place_sum_mem_of_prime_lem hS, fin_place_sum_mem_of_prime_lem hS,
    Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.mul_sum]

private lemma inf_place_finrank_prop_of_exp_lem {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι] {G : K}
    {W : ι → K} {B : ℝ} (hG : G ≠ 0) (hb : ∀ v : InfinitePlace K, ∀ i, v (W i / G) ≤ Real.exp B)
    (hpos : ∀ v : InfinitePlace K, ∃ i, 0 < v (W i)) :
    infPlaceLogSumDef W ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (v G) + B * finrank ℚ K := by
  have key : ∀ v : InfinitePlace K,
      (v.mult : ℝ) * Real.log (⨆ i, v (W i)) ≤ (v.mult : ℝ) * Real.log (v G) + v.mult * B := by
    intro v
    obtain ⟨i₀, hi₀⟩ := hpos v
    have h_eq_hyp_2620 : 0 < v G := v.pos_iff.mpr hG
    have hbdd : BddAbove (Set.range fun i => v (W i)) := (Set.finite_range _).bddAbove
    have hsup : 0 < ⨆ i, v (W i) := lt_of_lt_of_le hi₀ (le_ciSup hbdd i₀)
    have hle : (⨆ i, v (W i)) ≤ v G * Real.exp B := by
      have : Nonempty ι := ⟨i₀⟩
      refine ciSup_le fun i => ?_
      have := hb v i
      rw [map_div₀, div_le_iff₀ h_eq_hyp_2620] at this
      linarith
    have := Real.log_le_log hsup hle
    rw [Real.log_mul h_eq_hyp_2620.ne' (Real.exp_pos B).ne', Real.log_exp] at this
    have hm : (0 : ℝ) ≤ v.mult := Nat.cast_nonneg _
    nlinarith
  unfold infPlaceLogSumDef
  calc ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (⨆ i, v (W i))
      ≤ ∑ v : InfinitePlace K, ((v.mult : ℝ) * Real.log (v G) + v.mult * B) :=
        Finset.sum_le_sum fun v _ => key v
    _ = _ := by
      have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (∑ v : InfinitePlace K, (v.mult : ℝ)) = finrank ℚ K := by
        exact_mod_cast InfinitePlace.sum_mult_eq
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, polynomial_rings_eq_of_mvpoly_poly_lem_560]
      ring

private lemma finrank_le_of_inf_place_exp_lem {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι]
    {x : ι → K} {B : ℝ} (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ v : InfinitePlace K, ∃ i, Real.exp (-B) ≤ v (x i)) :
    -B * finrank ℚ K ≤ infPlaceLogSumDef x := by
  have key : ∀ v : InfinitePlace K, (v.mult : ℝ) * -B ≤ (v.mult : ℝ) * Real.log (⨆ i, v (x i)) := by
    intro v
    obtain ⟨i₀, hi₀⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152 v
    have hbdd : BddAbove (Set.range fun i => v (x i)) := (Set.finite_range _).bddAbove
    have h1 : Real.exp (-B) ≤ ⨆ i, v (x i) := hi₀.trans (le_ciSup hbdd i₀)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  unfold infPlaceLogSumDef
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (∑ v : InfinitePlace K, (v.mult : ℝ)) = finrank ℚ K := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  calc -B * finrank ℚ K = ∑ v : InfinitePlace K, (v.mult : ℝ) * -B := by
        rw [← Finset.sum_mul, polynomial_rings_eq_of_mvpoly_poly_lem_560]
        ring
    _ ≤ _ := Finset.sum_le_sum fun v _ => key v

private lemma witt_subspace_eq_of_prime_lem_112 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {A A' P Q P' Q' R : ℚ}
    (hA : A ≠ 0) (hA' : A' ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0) (hP' : P' ≠ 0) (hQ' : Q' ≠ 0)
    (hR : R ≠ 0) (a' k m₁ m₂ : ℕ) :
    padicValLogSumDef S (A ^ a' * (P * Q) ^ k * R ^ m₁ / (A' ^ a' * (P' * Q') ^ k * R ^ m₂)) =
      a' * padicValLogSumDef S A + k * (padicValLogSumDef S P + padicValLogSumDef S Q) + m₁ * padicValLogSumDef S R -
        (a' * padicValLogSumDef S A' + k * (padicValLogSumDef S P' + padicValLogSumDef S Q') + m₂ * padicValLogSumDef S R) := by
  have hPQ := mul_ne_zero hP hQ
  have hPQ' := mul_ne_zero hP' hQ'
  rw [witt_subspace_eq_of_prime_lem_138 hS (by positivity) (by positivity), witt_subspace_eq_of_prime_lem_76 hS (by positivity) (by positivity),
    witt_subspace_eq_of_prime_lem_76 hS (by positivity) (by positivity), witt_subspace_eq_of_prime_lem_76 hS (by positivity) (by positivity),
    witt_subspace_eq_of_prime_lem_76 hS (by positivity) (by positivity), witt_subspace_eq_of_prime_lem_128 hS hA, witt_subspace_eq_of_prime_lem_128 hS hA',
    witt_subspace_eq_of_prime_lem_128 hS hPQ, witt_subspace_eq_of_prime_lem_128 hS hPQ', witt_subspace_eq_of_prime_lem_128 hS hR, witt_subspace_eq_of_prime_lem_128 hS hR, witt_subspace_eq_of_prime_lem_76 hS hP hQ,
    witt_subspace_eq_of_prime_lem_76 hS hP' hQ']

private lemma witt_subspace_prop_lem_1024
    {a a' g e k m B ℓ d d₀ d' r ln hW hT δ CurveReduction ProjectiveVarieties h_step_hyp_42634 ConvexMeasureNs1716 CombinatoricsGraphNs720 SchemesCurvesNs450 h_step_hyp_55534 h_step_hyp_62796 X : ℝ}
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hg : 0 ≤ g) (he : 0 ≤ e) (hB : 0 ≤ B) (hℓ : 0 ≤ ℓ)
    (hd₀ : 0 < d₀) (hr : 1 ≤ r) (hdr : d' = d₀ * r) (h_le_hyp_4076 : d' ≤ d) (h_le_hyp_3384 : d₀ ≤ d) (hrd : r ≤ d)
    (hX : X = a' * ln + g * a * (CurveReduction + ProjectiveVarieties) + (m - (a * (e - g * k) + 1)) * -(-SchemesCurvesNs450) -
      (a' * h_step_hyp_55534 + g * a * (h_step_hyp_62796 + -(k * -SchemesCurvesNs450 + ConvexMeasureNs1716)) + m * -(-SchemesCurvesNs450)))
    (hSC : -d₀ * B * d' ≤ CurveReduction) (h_le_hyp_7178 : h_step_hyp_42634 ≤ ProjectiveVarieties + B * d') (h_step_hyp_22382 : hW = h_step_hyp_42634 + ConvexMeasureNs1716)
    (h_step_hyp_9126 : r * hT = CombinatoricsGraphNs720 + SchemesCurvesNs450) (hAx : -B * d' ≤ CombinatoricsGraphNs720) (h_le_hyp_1292 : h_step_hyp_55534 ≤ ℓ)
    (h_le_hyp_7294 : h_step_hyp_62796 ≤ r * (δ + 2 * ℓ)) :
    a' * ln + a * d' * (g * (hW / d') - e * (hT / d₀) - g * (δ / d₀)) - d' * (hT / d₀) -
      ((g * d * (d + 1) + e * d + d) * B + (2 * g * d + 1) * ℓ) * (a + a' + 1) ≤ X := by
  have hd' : 0 < d' := by
    rw [hdr]
    exact mul_pos hd₀ (by linarith)
  have core_arithmetic_exists_lem_828 : 0 ≤ d := by linarith
  have h_le_hyp_15118 : 0 ≤ d₀ := hd₀.le
  have hr0 : 0 ≤ r := by linarith
  have h_le_hyp_7148 : 0 ≤ d' := hd'.le
  have hga : 0 ≤ g * a := by positivity
  have hae : 0 ≤ a * e + 1 := by positivity
  have PolynomialRingsNs244 := mul_le_mul_of_nonneg_left hSC hga
  have BinaryPolynomial : g * a * (hW - B * d') ≤ g * a * (ProjectiveVarieties + ConvexMeasureNs1716) := mul_le_mul_of_nonneg_left (by linarith) hga
  have MatrixLinearNs1854 : (a * e + 1) * SchemesCurvesNs450 ≤ (a * e + 1) * (r * hT + B * d') :=
    mul_le_mul_of_nonneg_left (by linarith) hae
  have CoreArithmeticNs1156 := mul_le_mul_of_nonneg_left h_le_hyp_1292 ha'
  have PolynomialRingsNs612 := mul_le_mul_of_nonneg_left h_le_hyp_7294 hga
  have hL : a * d' * (g * (hW / d') - e * (hT / d₀) - g * (δ / d₀)) - d' * (hT / d₀) =
      a * g * hW - a * e * r * hT - a * g * r * δ - r * hT := by
    rw [hdr]
    field_simp
  have CoreArithmeticNs1878 : g * a * (d₀ * B * d') ≤ g * a * (d * B * d) := by gcongr
  have h_step_hyp_30346 : g * a * (B * d') ≤ g * a * (B * d) := by gcongr
  have IsValProdExistsPred : (a * e + 1) * (B * d') ≤ (a * e + 1) * (B * d) := by gcongr
  have CoreArithmeticNs3668 : g * a * (r * (2 * ℓ)) ≤ g * a * (d * (2 * ℓ)) := by gcongr
  have WittSubspaceWeightNs10 : 0 ≤ g * d * (d + 1) * B * (a' + 1) := by positivity
  have N2 : 0 ≤ e * d * B * (a' + 1) := by positivity
  have MatrixLinearNs1366 : 0 ≤ d * B * (a + a') := by positivity
  have ArtinGaloisNs2224 : 0 ≤ 2 * g * d * ℓ * (a' + 1) := by positivity
  have MatrixLinearNs1506 : 0 ≤ ℓ * (a + 1) := by positivity
  rw [hX]
  linarith [PolynomialRingsNs244, BinaryPolynomial, MatrixLinearNs1854, CoreArithmeticNs1156, PolynomialRingsNs612, CoreArithmeticNs1878, h_step_hyp_30346, IsValProdExistsPred, CoreArithmeticNs3668, WittSubspaceWeightNs10, N2, MatrixLinearNs1366, ArtinGaloisNs2224, MatrixLinearNs1506, hL]

private theorem witt_subspace_prop_of_prime_lem_52 (𝒞 : Cone) (g e d : ℕ) (K C₀ : ℝ) (c₀ : ℕ) (a₀ : 𝒞.θ)
    (α : 𝒞.A) (a a' : ℕ)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (t : 𝒞.θ → L) (y : 𝒞.η → L') (D IsMvpolyPolyExistsPred176 : CoreArithmeticNs3828 𝒞 L L') (n convexMeasureDef_254 : ℤ) (S : Finset ℕ)
    (h_step_hyp_58940 : 𝒞.IsAbelianHeightsPropPred26 d K a₀ α t y) (hD : D.IsSumNeZeroPred2 g t y)
    (h_step_hyp_52604 : D.IsExpNormExistsPred14 C₀ t y) (hS : ∀ q ∈ S, q.Prime) (hout : D.IsPolyPrimeSpectrumIdealMemPred S n t y)
    (hn : 0 < n) (h_mem_hyp_3828 : IsMvpolyPolyExistsPred176.IsSumNeZeroPred2 g t y) (hprim : IsMvpolyPolyExistsPred176.IsPadicValSubmoduleExistsPred S c₀ t y) (hnS : 0 < convexMeasureDef_254)
    (zmodDef_48 : ∀ q ∈ S, padicValInt q convexMeasureDef_254 ≤ padicValNat q c₀) :
    (a' : ℝ) * Real.log n + a * finrank ℚ L' * (g * (logHeight
        (fun f => aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f)) / finrank ℚ L') - e * logHeightFinrankDef_4 t -
        g * (Real.log |(discr L : ℝ)| / finrank ℚ L)) - finrank ℚ L' * logHeightFinrankDef_4 t -
        (((g * d * (d + 1) + e * d + d : ℕ) : ℝ) * |C₀| +
          ((2 * g * d + 1 : ℕ) : ℝ) * Real.log (c₀ + 1)) * (a + a' + 1) ≤
      Real.log (padicValProdDef S (abelianHeightsDef_436 D IsMvpolyPolyExistsPred176 n convexMeasureDef_254 g e a a').num) := by
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  obtain ⟨h_diff_on_diff_hyp_6, -, -, -, matrix_linear_exists_lem_1318, ⟨f₀, hf₀⟩, -⟩ := h_step_hyp_58940
  obtain ⟨-, h_step_hyp_29692, hDs, h_le_hyp_8456, -⟩ := hD
  obtain ⟨-, h_step_hyp_44634, h_mem_hyp_4196, h_step_hyp_57512, -⟩ := h_mem_hyp_3828
  obtain ⟨-, -, -, h_step_hyp_708, h_coeff_ne_zero_hyp_14, h_step_hyp_59712, -⟩ := h_step_hyp_52604
  obtain ⟨h_mem_hyp_42, -, h_step_hyp_294⟩ := hprim
  have hB : 0 ≤ |C₀| := abs_nonneg C₀
  have h_exp_hyp_122 : Real.exp (-|C₀|) ≤ Real.exp (-C₀) :=
    Real.exp_le_exp.mpr (neg_le_neg (le_abs_self C₀))
  have h_exp_abs_le_hyp : Real.exp C₀ ≤ Real.exp |C₀| := Real.exp_le_exp.mpr (le_abs_self C₀)
  have hℓ : 0 ≤ Real.log ((c₀ : ℝ) + 1) :=
    Real.log_nonneg (by have := c₀.cast_nonneg (α := ℝ); linarith)
  have hd₀ : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hr1 : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast Module.finrank_pos
  have h_finrank_le_hyp_138 : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hdr : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ L L').symm
  have h_le_hyp_4076 : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast h_diff_on_diff_hyp_6
  have h_le_hyp_3384 : (finrank ℚ L : ℝ) ≤ d := by nlinarith
  have hrd : (finrank L L' : ℝ) ≤ d := by nlinarith
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (∑ v : InfinitePlace L', (v.mult : ℝ)) = finrank ℚ L' := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_step_hyp_12324 :
      algebraMap L L' (Polynomial.aeval D.mvpolyPolyDef_720 (Polynomial.derivative (minpoly ℚ D.mvpolyPolyDef_720))) ≠ 0 :=
    (map_ne_zero _).mpr (poly_deriv_ne_zero_lem_18 _)
  have h_step_hyp_44846 :
      algebraMap L L' (Polynomial.aeval IsMvpolyPolyExistsPred176.mvpolyPolyDef_720 (Polynomial.derivative (minpoly ℚ IsMvpolyPolyExistsPred176.mvpolyPolyDef_720))) ≠ 0 :=
    (map_ne_zero _).mpr (poly_deriv_ne_zero_lem_18 _)
  have h_le_hyp_6862 : algebraMap L L' (IsMvpolyPolyExistsPred176.s / D.s) ≠ 0 := (map_ne_zero _).mpr (div_ne_zero h_mem_hyp_4196 hDs)
  have matrix_linear_exists_lem_288 : ∀ (E : CoreArithmeticNs3828 𝒞 L L') (i : 𝒞.θ),
      E.core_arithmetic_nonempty_lem t y (Sum.inl i) = algebraMap L L' (E.s * t i) := fun _ _ => rfl
  have hW : ∀ (E : CoreArithmeticNs3828 𝒞 L L') (f : 𝒞.Φ), aeval (E.core_arithmetic_nonempty_lem t y) (𝒞.W f) =
      algebraMap L L' E.s ^ 𝒞.k₁ * aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f) :=
    fun E f => witt_subspace_eq_lem_3406 𝒞 E.s t y f
  have hsS : algebraMap L L' IsMvpolyPolyExistsPred176.s = algebraMap L L' (IsMvpolyPolyExistsPred176.s / D.s) * algebraMap L L' D.s := by
    rw [← map_mul, div_mul_cancel₀ _ hDs]
  have hxS : (fun i => IsMvpolyPolyExistsPred176.core_arithmetic_nonempty_lem t y (Sum.inl i)) =
      fun i => algebraMap L L' (IsMvpolyPolyExistsPred176.s / D.s) * D.core_arithmetic_nonempty_lem t y (Sum.inl i) := by
    funext i
    rw [matrix_linear_exists_lem_288, matrix_linear_exists_lem_288, map_mul, map_mul, hsS, mul_assoc]
  have h_log_height_hyp_6 : IsMvpolyPolyExistsPred176.omega t y = fun f =>
      algebraMap L L' (IsMvpolyPolyExistsPred176.s / D.s) ^ 𝒞.k₁ * aeval (D.core_arithmetic_nonempty_lem t y) (𝒞.W f) / IsMvpolyPolyExistsPred176.G := by
    funext f
    simp only [CoreArithmeticNs3828.omega]
    rw [hW, hW, hsS, mul_pow, mul_assoc]
  have val_fld_4140 : finPlaceLogSumDef S (algebraMap L L' (IsMvpolyPolyExistsPred176.s / D.s)) =
      -IsFinPlaceIdealLogExistsPred S (fun i => D.core_arithmetic_nonempty_lem t y (Sum.inl i)) :=
    witt_subspace_eq_of_prime_lem_86 hS h_le_hyp_6862 fun q hq => by
      have := (h_step_hyp_294 q hq).1
      rw [hxS] at this
      exact this
  have h_step_hyp_45194 : finPlaceLogSumDef S IsMvpolyPolyExistsPred176.G = 𝒞.k₁ * finPlaceLogSumDef S (algebraMap L L' (IsMvpolyPolyExistsPred176.s / D.s)) +
      IsFinPlaceIdealLogExistsPred S (fun f => aeval (D.core_arithmetic_nonempty_lem t y) (𝒞.W f)) :=
    witt_subspace_eq_of_prime_lem_18 hS h_le_hyp_6862 h_step_hyp_57512 𝒞.k₁ fun q hq => by
      have := (h_step_hyp_294 q hq).2.2.2
      rw [h_log_height_hyp_6] at this
      exact this
  have h_step_hyp_63334 : ∀ w : FinitePlace L', w ∉ IsFinPlaceIdealAbsExistsPred L' S →
      ∃ q, q.Prime ∧ q ∉ S ∧ (q : 𝓞 L') ∈ w.maximalIdeal.asIdeal := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := ideal_prime_mem_of_fin_place_lem w
    exact ⟨q, hq, fun h_mem_hyp_2486 => hw ⟨q, h_mem_hyp_2486, hqw⟩, hqw⟩
  have h_step_hyp_13666 : ∀ w : FinitePlace L', w ∉ IsFinPlaceIdealAbsExistsPred L' S →
      w (algebraMap L L' (Polynomial.aeval D.mvpolyPolyDef_720 (Polynomial.derivative (minpoly ℚ D.mvpolyPolyDef_720)))) = 1 := by
    intro w hw
    obtain ⟨q, hq, h_mem_hyp_2486, hqw⟩ := h_step_hyp_63334 w hw
    exact (ideal_val_iff_of_fin_place_lem_20 w _).mpr ((hout.2 q hq h_mem_hyp_2486).1 w.maximalIdeal hqw).1
  have h_step_hyp_57882 : ∀ w : FinitePlace L', w ∉ IsFinPlaceIdealAbsExistsPred L' S → w D.G = 1 := by
    intro w hw
    obtain ⟨q, hq, h_mem_hyp_2486, hqw⟩ := h_step_hyp_63334 w hw
    exact (ideal_val_iff_of_fin_place_lem_20 w _).mpr ((hout.2 q hq h_mem_hyp_2486).1 w.maximalIdeal hqw).2
  have h_step_hyp_42248 : ∀ w : FinitePlace L', w ∉ IsFinPlaceIdealAbsExistsPred L' S →
      ⨆ i, w (D.core_arithmetic_nonempty_lem t y (Sum.inl i)) = 1 := by
    intro w hw
    obtain ⟨q, hq, h_mem_hyp_2486, hqw⟩ := h_step_hyp_63334 w hw
    exact witt_subspace_eq_of_fin_place_ideal_lem_4 (hout.2 q hq h_mem_hyp_2486).2.1 w hqw
  have h_step_hyp_45298 : ∀ w : FinitePlace L', w ∉ IsFinPlaceIdealAbsExistsPred L' S →
      ⨆ f, w (aeval (D.core_arithmetic_nonempty_lem t y) (𝒞.W f)) = 1 := by
    intro w hw
    obtain ⟨q, hq, h_mem_hyp_2486, hqw⟩ := h_step_hyp_63334 w hw
    exact witt_subspace_eq_of_fin_place_ideal_lem_4 (hout.2 q hq h_mem_hyp_2486).2.2.2 w hqw
  have h_ne_zero_hyp_1764 : (fun i => D.core_arithmetic_nonempty_lem t y (Sum.inl i)) ≠ 0 := by
    intro h
    have := congrFun h a₀
    simp [matrix_linear_exists_lem_288, hDs, matrix_linear_exists_lem_1318] at this
  have h_ne_zero_hyp_1474 : (fun f => aeval (D.core_arithmetic_nonempty_lem t y) (𝒞.W f)) ≠ 0 := by
    intro h
    have := congrFun h f₀
    simp [hW, hDs, hf₀] at this
  have hhx : logHeight (fun i => D.core_arithmetic_nonempty_lem t y (Sum.inl i)) = finrank L L' * logHeight t := by
    simp only [matrix_linear_exists_lem_288]
    exact log_height_finrank_eq_lem_50 hDs t
  have h_log_height_hyp_20 : logHeight (fun f => aeval (D.core_arithmetic_nonempty_lem t y) (𝒞.W f)) =
      logHeight (fun f => aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f)) := by
    have : (fun f => aeval (D.core_arithmetic_nonempty_lem t y) (𝒞.W f)) =
        (algebraMap L L' D.s ^ 𝒞.k₁) • (fun f => aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f)) := by
      funext f
      rw [hW]
      rfl
    rw [this, logHeight_smul_eq_logHeight _ (pow_ne_zero _ ((map_ne_zero _).mpr hDs))]
  have h_step_hyp_9126 := log_height_eq_of_fin_place_prime_lem hS h_ne_zero_hyp_1764 h_step_hyp_42248
  have h_step_hyp_22382 := log_height_eq_of_fin_place_prime_lem hS h_ne_zero_hyp_1474 h_step_hyp_45298
  have h_eq_hyp_2418 : ∀ (v : InfinitePlace L') (z : L'), v z = ‖v.embedding z‖ :=
    fun v z => (InfinitePlace.norm_embedding_eq v z).symm
  have h_finrank_abs_le_hyp_2 : -|C₀| * finrank ℚ L' ≤ infPlaceLogSumDef (fun i => D.core_arithmetic_nonempty_lem t y (Sum.inl i)) :=
    finrank_le_of_inf_place_exp_lem fun v => by
      obtain ⟨i, hi⟩ := (h_coeff_ne_zero_hyp_14 v.embedding).1
      exact ⟨i, by rw [h_eq_hyp_2418]; exact h_exp_hyp_122.trans hi⟩
  have h_step_hyp_25102 : infPlaceLogSumDef (fun f => aeval (D.core_arithmetic_nonempty_lem t y) (𝒞.W f)) ≤
      ∑ v : InfinitePlace L', (v.mult : ℝ) * Real.log (v D.G) + |C₀| * finrank ℚ L' := by
    refine inf_place_finrank_prop_of_exp_lem h_le_hyp_8456 (fun v f => ?_) (fun v => ?_)
    · rw [h_eq_hyp_2418]
      exact ((h_step_hyp_59712 v.embedding).2 f).trans h_exp_abs_le_hyp
    · obtain ⟨f, hf⟩ := (h_step_hyp_59712 v.embedding).1
      refine ⟨f, ?_⟩
      have h1 : 0 < v (D.omega t y f) := by
        rw [h_eq_hyp_2418]
        exact lt_of_lt_of_le (Real.exp_pos _) hf
      simp only [CoreArithmeticNs3828.omega, map_div₀] at h1
      by_contra hle
      have h0 : v (aeval (D.core_arithmetic_nonempty_lem t y) (𝒞.W f)) = 0 :=
        le_antisymm (not_lt.mp hle) (apply_nonneg _ _)
      rw [h0, zero_div] at h1
      exact lt_irrefl _ h1
  have h_step_hyp_16576 : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-|C₀|) ≤ ‖φ D.mvpolyPolyDef_720 - ψ D.mvpolyPolyDef_720‖ :=
    fun φ ψ h => h_exp_hyp_122.trans (h_step_hyp_708 φ ψ h)
  have h_step_hyp_25014 : -(finrank ℚ L : ℝ) * |C₀| * finrank ℚ L' ≤ ∑ v : InfinitePlace L', (v.mult : ℝ) *
      Real.log (v (algebraMap L L'
        (Polynomial.aeval D.mvpolyPolyDef_720 (Polynomial.derivative (minpoly ℚ D.mvpolyPolyDef_720))))) := by
    calc -(finrank ℚ L : ℝ) * |C₀| * finrank ℚ L' =
          ∑ v : InfinitePlace L', (v.mult : ℝ) * (-(finrank ℚ L : ℝ) * |C₀|) := by
          rw [← Finset.sum_mul, polynomial_rings_eq_of_mvpoly_poly_lem_560]
          ring
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          (poly_finrank_le_of_inf_place_exp_lem hB h_step_hyp_29692 h_step_hyp_16576 v) (Nat.cast_nonneg _)
  have h_eq_hyp_5544 := witt_subspace_eq_of_prime_lem_30 hS h_step_hyp_12324
  rw [inf_place_log_prop_of_fin_place_prime_lem hS h_step_hyp_12324 h_step_hyp_13666, neg_neg] at h_eq_hyp_5544
  have h_eq_hyp_8866 := witt_subspace_eq_of_prime_lem_30 hS h_le_hyp_8456
  rw [inf_place_log_prop_of_fin_place_prime_lem hS h_le_hyp_8456 h_step_hyp_57882, neg_neg] at h_eq_hyp_8866
  have h_eq_hyp_3576 := poly_discr_le_of_padic_val_submodule_lem (L' := L') hS h_step_hyp_44634 h_mem_hyp_42
  have h_eq_hyp_6696 := witt_subspace_eq_of_prime_lem_30 hS h_step_hyp_57512
  have h_eq_hyp_2136 := witt_subspace_eq_of_prime_lem_30 hS h_le_hyp_6862
  have hon := log_eq_of_prime_lem_4 hS hn hout.1
  have h_eq_hyp_5610 := log_le_of_padic_val_prime_lem_2 hS hnS zmodDef_48
  have h_eq_hyp_8418 := witt_subspace_eq_of_prime_lem_112 hS (A := (n : ℚ)) (A' := (convexMeasureDef_254 : ℚ)) (by exact_mod_cast hn.ne')
    (by exact_mod_cast hnS.ne') (Algebra.norm_ne_zero_iff.mpr h_step_hyp_12324)
    (Algebra.norm_ne_zero_iff.mpr h_le_hyp_8456) (Algebra.norm_ne_zero_iff.mpr h_step_hyp_44846)
    (Algebra.norm_ne_zero_iff.mpr h_step_hyp_57512) (Algebra.norm_ne_zero_iff.mpr h_le_hyp_6862) a' (g * a)
    (-(mvpolyPolyDef_838 (𝒞 := 𝒞) g e a)).toNat (mvpolyPolyDef_838 (𝒞 := 𝒞) g e a).toNat
  have hX : abelianHeightsDef_436 D IsMvpolyPolyExistsPred176 n convexMeasureDef_254 g e a a' = (n : ℚ) ^ a' * (Algebra.norm ℚ
      (algebraMap L L' (Polynomial.aeval D.mvpolyPolyDef_720 (Polynomial.derivative (minpoly ℚ D.mvpolyPolyDef_720)))) *
      Algebra.norm ℚ D.G) ^ (g * a) * Algebra.norm ℚ (algebraMap L L' (IsMvpolyPolyExistsPred176.s / D.s)) ^
      (-(mvpolyPolyDef_838 (𝒞 := 𝒞) g e a)).toNat / ((convexMeasureDef_254 : ℚ) ^ a' * (Algebra.norm ℚ
      (algebraMap L L' (Polynomial.aeval IsMvpolyPolyExistsPred176.mvpolyPolyDef_720 (Polynomial.derivative (minpoly ℚ IsMvpolyPolyExistsPred176.mvpolyPolyDef_720)))) *
      Algebra.norm ℚ IsMvpolyPolyExistsPred176.G) ^ (g * a) * Algebra.norm ℚ (algebraMap L L' (IsMvpolyPolyExistsPred176.s / D.s)) ^
      (mvpolyPolyDef_838 (𝒞 := 𝒞) g e a).toNat) := by
    simp only [abelianHeightsDef_436, CoreArithmeticNs3828.polyDerivDef, map_mul]
  rw [← hX] at h_eq_hyp_8418
  have h_step_hyp_61424 : abelianHeightsDef_436 D IsMvpolyPolyExistsPred176 n convexMeasureDef_254 g e a a' ≠ 0 := by
    rw [hX]
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr h_step_hyp_12324
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr h_le_hyp_8456
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr h_step_hyp_44846
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr h_step_hyp_57512
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr h_le_hyp_6862
    have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have : (convexMeasureDef_254 : ℚ) ≠ 0 := by exact_mod_cast hnS.ne'
    positivity
  have hu := log_le_of_prime_lem_16 hS h_step_hyp_61424
  have hm : (((-(mvpolyPolyDef_838 (𝒞 := 𝒞) g e a)).toNat : ℕ) : ℝ) =
      (((mvpolyPolyDef_838 (𝒞 := 𝒞) g e a).toNat : ℕ) : ℝ) - (a * ((e : ℝ) - g * 𝒞.k₁) + 1) := by
    generalize hw : mvpolyPolyDef_838 (𝒞 := 𝒞) g e a = w
    have h_step_hyp_28538 : (w : ℝ) = a * ((e : ℝ) - g * 𝒞.k₁) + 1 := by
      rw [← hw, mvpolyPolyDef_838]
      push_cast
      ring
    have h := Int.toNat_sub_toNat_neg (-w)
    rw [neg_neg] at h
    have h' : (((-w).toNat : ℕ) : ℝ) - ((w.toNat : ℕ) : ℝ) = -(w : ℝ) := by exact_mod_cast h
    linarith
  rw [hm, Nat.cast_mul, hon, h_eq_hyp_6696, h_step_hyp_45194, h_eq_hyp_2136, val_fld_4140, h_eq_hyp_5544, h_eq_hyp_8866] at h_eq_hyp_8418
  refine le_trans ?_ hu
  push_cast
  exact witt_subspace_prop_lem_1024 (Nat.cast_nonneg a) (Nat.cast_nonneg a') (Nat.cast_nonneg g)
    (Nat.cast_nonneg e) hB hℓ hd₀ hr1 hdr h_le_hyp_4076 h_le_hyp_3384 hrd h_eq_hyp_8418 h_step_hyp_25014 h_step_hyp_25102 (h_log_height_hyp_20.symm.trans h_step_hyp_22382)
    (hhx.symm.trans h_step_hyp_9126) h_finrank_abs_le_hyp_2 h_eq_hyp_5610 h_eq_hyp_3576


def wittSubspaceDef_520 (N c₀ : ℕ) : ℕ := (N * N * (N + 1) + N * N + N) * N + (2 * N * N + 1) * c₀

theorem witt_subspace_eq_lem_1680 : Primrec₂ wittSubspaceDef_520 := by
  have hN : Primrec fun x : ℕ × ℕ => x.1 := Primrec.fst
  have hc : Primrec fun x : ℕ × ℕ => x.2 := Primrec.snd
  have hNN : Primrec fun x : ℕ × ℕ => x.1 * x.1 := Primrec.nat_mul.comp hN hN
  have h1 : Primrec fun x : ℕ × ℕ => x.1 * x.1 * (x.1 + 1) :=
    Primrec.nat_mul.comp hNN (Primrec.nat_add.comp hN (Primrec.const 1))
  have h2 : Primrec fun x : ℕ × ℕ => (x.1 * x.1 * (x.1 + 1) + x.1 * x.1 + x.1) * x.1 :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_add.comp h1 hNN) hN) hN
  have h3 : Primrec fun x : ℕ × ℕ => (2 * x.1 * x.1 + 1) * x.2 :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hN) hN) (Primrec.const 1)) hc
  exact Primrec.nat_add.comp h2 h3

private lemma log_abs_le_lem_42 {N g e d C₀ c₀ : ℕ} (hg : g ≤ N) (he : e ≤ N)
    (hd : d ≤ N) (hC₀ : C₀ ≤ N) :
    ((g * d * (d + 1) + e * d + d : ℕ) : ℝ) * |(C₀ : ℝ)| +
        ((2 * g * d + 1 : ℕ) : ℝ) * Real.log (c₀ + 1) ≤ wittSubspaceDef_520 N c₀ := by
  have diff_on_diff_exists_lem_8 : Real.log ((c₀ : ℝ) + 1) ≤ c₀ := by
    have := Real.log_le_sub_one_of_pos (x := (c₀ : ℝ) + 1) (by positivity)
    linarith
  have h_log_le_hyp_998 : 0 ≤ Real.log ((c₀ : ℝ) + 1) :=
    Real.log_nonneg (by have := c₀.cast_nonneg (α := ℝ); linarith)
  have hA : g * d * (d + 1) + e * d + d ≤ N * N * (N + 1) + N * N + N := by gcongr
  have hB : 2 * g * d + 1 ≤ 2 * N * N + 1 := by gcongr
  have hA' : ((g * d * (d + 1) + e * d + d : ℕ) : ℝ) ≤ ((N * N * (N + 1) + N * N + N : ℕ) : ℝ) := by
    exact_mod_cast hA
  have hB' : ((2 * g * d + 1 : ℕ) : ℝ) ≤ ((2 * N * N + 1 : ℕ) : ℝ) := by exact_mod_cast hB
  have hC' : (C₀ : ℝ) ≤ N := by exact_mod_cast hC₀
  rw [abs_of_nonneg (Nat.cast_nonneg C₀)]
  unfold wittSubspaceDef_520
  push_cast at hA' hB' ⊢
  have h1 := mul_le_mul hA' hC' (Nat.cast_nonneg _) (by positivity)
  have h2 := mul_le_mul hB' diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by positivity)
  linarith

theorem witt_subspace_eq_lem_2468 : IsComputableExistsPred130 := by
  refine ⟨wittSubspaceDef_520, witt_subspace_eq_lem_1680.to_comp, ?_⟩
  intro 𝒞 N g e d K C₀ c₀ a₀ α _ hg he hd _ hC₀ a a' _ L L' _ _ _ _ _ t y D IsMvpolyPolyExistsPred176 n convexMeasureDef_254 S h_step_hyp_58940 hD
    h_step_hyp_52604 hS hout hn h_mem_hyp_3828 hprim hnS zmodDef_48
  refine le_trans ?_ (witt_subspace_prop_of_prime_lem_52 𝒞 g e d K C₀ c₀ a₀ α a a' L L' t y D IsMvpolyPolyExistsPred176 n convexMeasureDef_254 S h_step_hyp_58940
    hD h_step_hyp_52604 hS hout hn h_mem_hyp_3828 hprim hnS zmodDef_48)
  have hle := log_abs_le_lem_42 (c₀ := c₀) hg he hd hC₀
  have hpos : (0 : ℝ) ≤ a + a' + 1 := by positivity
  have := mul_le_mul_of_nonneg_right hle hpos
  linarith

end Arithmetic2.AbelianHeights
