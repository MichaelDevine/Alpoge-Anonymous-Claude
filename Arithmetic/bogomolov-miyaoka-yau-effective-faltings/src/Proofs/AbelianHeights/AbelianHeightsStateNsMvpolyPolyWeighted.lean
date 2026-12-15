import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



namespace AbelianHeightsNs256
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain

theorem mvpoly_poly_weighted_homog_iff_lem {F : Type} [Field F] [NumberField F] (l : HeightOneSpectrum (𝓞 F)) (a : F) :
    a ∈ (l.valuation F).valuationSubring ↔ FinitePlace.mk l a ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def]
  rw [NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff]
  exact HeightOneSpectrum.one_lt_absNorm_nnreal l

theorem abelian_heights_prop_of_prime_spectrum_lem_52 (G : CoreArithmeticStruct36) {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
    (x : C.CoreArithmeticNs62) {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : C.IsPolyPrimeSpectrumIdealMemPred S) :
    (⟨C, x, ∅, by simp, by simp⟩ : Pair F).IsPolyPrimeSpectrumIdealMemPred S := fun l hl => by
  have := ((G.schemesCurvesDef_848 F C x (FinitePlace.mk l) _ (mvpoly_poly_weighted_homog_iff_lem l)).1).mp (hS l hl)
  simpa [Pair.IsMvpolyPolyPropPred52] using this

theorem ideal_norm_ideal_le_of_prime_spectrum_lem_26 {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) ∧ 0 ≤ Real.log |(discr F : ℝ)| := by
  refine ⟨Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _, ?_⟩
  rw [← Int.cast_abs]
  exact Real.log_intCast_nonneg _

theorem abelian_heights_le_of_mvpoly_poly_lem_18 {E : Type} [Field E] [NumberField E] (G : MvPolynomial (Fin 2) E) :
    0 ≤ logHeightSuppCoeffDef G :=
  Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _

theorem abelian_heights_le_of_abs_lem {D X Y PolynomialRingsNs1390 q e f d A constantZero c c' δ m k ε : ℝ} (hm : 0 < m) (hk : 1 ≤ k) (hε : 0 < ε)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (he : 0 ≤ e) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (core_arithmetic_eq_zero_lem_46 : 0 ≤ f)
    (hfd : f ≤ d) (hq : q = e * f) (hPG : PolynomialRingsNs1390 ≤ A * X + A * Y + A)
    (h_step_hyp_60002 : δ * c * max A 0 ≤ ε * m / 2)
    (key : m * D ≤ k * (m * e * ((1 + ε / 2) * X + (1 + ε / 2) * Y + constantZero)) +
      δ * (c * (e * PolynomialRingsNs1390 + q)) + c' * q) :
    D ≤ k * e * ((1 + ε) * X + (1 + ε) * Y +
      (|constantZero| + (δ * c * max A 0 + δ * c * d + |c'| * d) / m)) := by
  set A' := max A 0 with hA'
  set R := δ * c * A' + δ * c * d + |c'| * d with hR
  have h_ne_zero_hyp_1368 : 0 ≤ A' := le_max_right _ _
  have h_step_hyp_46682 : A ≤ A' := le_max_left _ _
  have core_arithmetic_exists_lem_828 : 0 ≤ d := core_arithmetic_eq_zero_lem_46.trans hfd
  have h_step_hyp_14068 : 0 ≤ R := by positivity
  have h_abs_hyp_162 : m * (R / m) = R := mul_div_cancel₀ R hm.ne'
  have h_le_hyp_1450 : PolynomialRingsNs1390 ≤ A' * X + A' * Y + A' := by
    have h1 : A * X ≤ A' * X := mul_le_mul_of_nonneg_right h_step_hyp_46682 hX
    have h2 : A * Y ≤ A' * Y := mul_le_mul_of_nonneg_right h_step_hyp_46682 hY
    linarith
  have h_le_hyp_15036 : 0 ≤ δ * c * e := by positivity
  have PolynomialRingsNs1186 : δ * c * e * PolynomialRingsNs1390 ≤ δ * c * e * (A' * X + A' * Y + A') :=
    mul_le_mul_of_nonneg_left h_le_hyp_1450 h_le_hyp_15036
  have h_step_hyp_9328 : q ≤ e * d := hq ▸ mul_le_mul_of_nonneg_left hfd he
  have polynomial_rings_eq_lem_1442 : 0 ≤ q := hq ▸ mul_nonneg he core_arithmetic_eq_zero_lem_46
  have MatrixLinearNs1124 : δ * c * q ≤ δ * c * (e * d) := mul_le_mul_of_nonneg_left h_step_hyp_9328 (by positivity)
  have PolynomialRingsNs2176 : c' * q ≤ |c'| * (e * d) :=
    (mul_le_mul_of_nonneg_right (le_abs_self c') polynomial_rings_eq_lem_1442).trans
      (mul_le_mul_of_nonneg_left h_step_hyp_9328 (abs_nonneg _))
  have MatrixLinearNs1284 : k * m * e * constantZero ≤ k * m * e * |constantZero| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  have hexy : 0 ≤ e * (X + Y) := by positivity
  have PolynomialRingsNs692 : δ * c * A' * (e * (X + Y)) ≤ ε * m / 2 * (e * (X + Y)) :=
    mul_le_mul_of_nonneg_right h_step_hyp_60002 hexy
  have h_step_hyp_37180 : 0 ≤ ε * m / 2 * (e * (X + Y)) := by positivity
  have PolynomialRingsNs1472 : ε * m / 2 * (e * (X + Y)) ≤ k * (ε * m / 2 * (e * (X + Y))) :=
    le_mul_of_one_le_left h_step_hyp_37180 hk
  have PolynomialRingsNs1754 : e * R ≤ k * (e * R) := le_mul_of_one_le_left (by positivity) hk
  refine le_of_mul_le_mul_left ?_ hm
  have hgoal : m * (k * e * ((1 + ε) * X + (1 + ε) * Y + (|constantZero| + R / m))) =
      k * m * e * ((1 + ε) * X + (1 + ε) * Y) + k * m * e * |constantZero| + k * e * (m * (R / m)) := by
    ring
  rw [hgoal, h_abs_hyp_162]
  nlinarith [key, PolynomialRingsNs1186, MatrixLinearNs1124, PolynomialRingsNs2176, MatrixLinearNs1284, PolynomialRingsNs692, PolynomialRingsNs1472, PolynomialRingsNs1754]

end AbelianHeightsNs256

theorem AbelianHeightsNs256 : IsCoreArithmeticEqPred1280 := by
  intro hG h_le_hyp_1434 hCB h_step_hyp_51402 g h_le_hyp_9776 hSP Φ ν ν' s r k hgen hfin hk hpres d ε hε
  obtain ⟨n, A, hA⟩ := hSP d
  obtain ⟨m, hm, M, c, N, h_step_hyp_33396⟩ := h_step_hyp_51402 Φ ν ν' s r k n hgen hfin hpres
  set δ : ℝ := ε * m / (2 * (c * max A 0 + 1)) with h_step_hyp_59250
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hden : 0 < 2 * ((c : ℝ) * max A 0 + 1) := by positivity
  have h_abs_hyp_162 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hδ : 0 < δ := div_pos (mul_pos hε h_abs_hyp_162) hden
  have h_step_hyp_60002 : δ * c * max A 0 ≤ ε * m / 2 := by
    have h1 : δ * (2 * ((c : ℝ) * max A 0 + 1)) = ε * m := div_mul_cancel₀ _ hden.ne'
    nlinarith [h1, hδ.le]
  obtain ⟨c', hc'⟩ := hCB m k M N δ hm hδ
  obtain ⟨constantZero, hB0⟩ := h_le_hyp_9776 d (ε / 2) (by positivity)
  refine ⟨|constantZero| + (δ * c * max A 0 + δ * c * d + |c'| * d) / m, ?_⟩
  intro F E _ _ _ _ _ C x C' p x' S t i a b hd hg hS hbc hx hpb ha hb
  obtain ⟨z, G, h_step_hyp_24340, hPG⟩ := hA F C S hd hg hS
  obtain ⟨z', G', h_step_hyp_31590, h_le_hyp_1450⟩ := h_le_hyp_1434 F E C C' p n z G hbc h_step_hyp_24340
  let φ : Φ.CoreArithmeticNs1128 E := ⟨C', t, i, hpb⟩
  have hcell := h_step_hyp_33396 E φ x' z' G' a b h_step_hyp_31590 ha hb
  have hcan := hB0 F E ⟨C, x, ∅, by simp, by simp⟩ C' p x' S hd hg rfl
    (by simp [Pair.degree_2]) hbc hx (AbelianHeightsNs256.abelian_heights_prop_of_prime_spectrum_lem_52 hG C x hS) m hm
  have hT : p ⁻¹' (((∅ : Finset C.X)) : Set C.X) = ∅ := by simp
  rw [hT] at hcan
  have hH : 0 ≤ (c : ℝ) * (logHeightSuppCoeffDef G' + Module.finrank ℚ E) :=
    mul_nonneg hc0 (add_nonneg (AbelianHeightsNs256.abelian_heights_le_of_mvpoly_poly_lem_18 G') (Nat.cast_nonneg _))
  have key := hc' E C' x' ν ν' a b _ _ ha.1 hb.1 hH hcell hcan
  obtain ⟨hX, hY⟩ := AbelianHeightsNs256.ideal_norm_ideal_le_of_prime_spectrum_lem_26 S
  have h_finrank_hyp_4 : (Module.finrank ℚ E : ℝ) = Module.finrank F E * Module.finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  rw [h_le_hyp_1450, h_finrank_hyp_4] at key
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold bound at hPG key ⊢
  exact AbelianHeightsNs256.abelian_heights_le_of_abs_lem (q := Module.finrank F E * Module.finrank ℚ F) h_abs_hyp_162 schemes_curves_mem_lem_272 hε hX hY
    (Nat.cast_nonneg _) hc0 hδ.le (Nat.cast_nonneg _) (by exact_mod_cast hd) rfl hPG h_step_hyp_60002
    key

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
