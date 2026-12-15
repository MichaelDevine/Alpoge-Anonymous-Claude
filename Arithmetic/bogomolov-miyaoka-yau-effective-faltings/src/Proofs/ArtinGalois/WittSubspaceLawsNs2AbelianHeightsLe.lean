import Proofs.WittSubspace.WittSubspaceLawsNs2ArtinGaloisNs1088

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

namespace ArtinGaloisNs2644

theorem abelian_heights_le_of_abs_lem {c ε L D polynomial_rings_eq_lem_3844 d a a0 H val_prod_le_lem_4 V h MatrixLinearNs2194 h_step_hyp_28240 h_step_hyp_48788 submoduleAbsDef_18 T κ e1 e2 : ℝ}
    (hc : 1 ≤ c) (hε : 0 < ε) (hL : 0 ≤ L) (hD : 0 ≤ D) (h_eq_hyp_4166 : 0 < polynomial_rings_eq_lem_3844) (h_finrank_le_hyp_144 : polynomial_rings_eq_lem_3844 ≤ d)
    (ha : 0 ≤ a) (ha0 : 0 ≤ a0)
    (he1 : e1 * (a + 1) = ε / 4) (matrix_linear_eq_lem_6442 : e2 * ((a0 + 1) * (a + 1)) = ε / 4)
    (h_lt_hyp_118 : 0 ≤ e1) (h_lt_hyp_134 : 0 ≤ e2)
    (hQ : polynomial_rings_eq_lem_3844 * H ≤ a * (L + D + 1)) (hb : val_prod_le_lem_4 ≤ a0 * (H + 1))
    (hV : polynomial_rings_eq_lem_3844 * V ≤ h + polynomial_rings_eq_lem_3844 * (e2 * val_prod_le_lem_4 + MatrixLinearNs2194)) (hR : h_step_hyp_48788 ≤ submoduleAbsDef_18) (hT : T = submoduleAbsDef_18 + ε * L) :
    polynomial_rings_eq_lem_3844 * (V + c * ((h_step_hyp_48788 + (κ + e1) * D) / polynomial_rings_eq_lem_3844 + e1 * H) + h_step_hyp_28240) ≤
      h + (c * (T + (κ + ε) * D) + (c * ε + ε * d + d * |MatrixLinearNs2194| + d * |h_step_hyp_28240|)) := by
  have key : polynomial_rings_eq_lem_3844 * (V + c * ((h_step_hyp_48788 + (κ + e1) * D) / polynomial_rings_eq_lem_3844 + e1 * H) + h_step_hyp_28240) =
      polynomial_rings_eq_lem_3844 * V + c * (h_step_hyp_48788 + (κ + e1) * D) + c * e1 * (polynomial_rings_eq_lem_3844 * H) + polynomial_rings_eq_lem_3844 * h_step_hyp_28240 := by
    field_simp
    ring
  rw [key, hT]
  have hc0 : 0 ≤ c := by linarith
  have h_le_hyp_1704 : 0 ≤ L + D + 1 := by linarith
  have h_le_hyp_5388 : e1 * a ≤ ε / 4 := by nlinarith
  have h_lt_hyp_1600 : e1 ≤ ε / 4 := by nlinarith
  have h_le_hyp_3606 : e2 * a0 * a ≤ ε / 4 := by
    have : a0 * a ≤ (a0 + 1) * (a + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this h_lt_hyp_134]
  have h_le_hyp_368 : e2 * a0 ≤ ε / 4 := by
    have : a0 ≤ (a0 + 1) * (a + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this h_lt_hyp_134]
  have PolynomialRingsNs244 : polynomial_rings_eq_lem_3844 * e2 * val_prod_le_lem_4 ≤ polynomial_rings_eq_lem_3844 * e2 * (a0 * (H + 1)) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have BinaryPolynomial : e2 * a0 * (polynomial_rings_eq_lem_3844 * H) ≤ e2 * a0 * (a * (L + D + 1)) :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  have MatrixLinearNs1854 : e2 * a0 * a * (L + D + 1) ≤ ε / 4 * (L + D + 1) :=
    mul_le_mul_of_nonneg_right h_le_hyp_3606 h_le_hyp_1704
  have CoreArithmeticNs1156 : e2 * a0 * polynomial_rings_eq_lem_3844 ≤ ε / 4 * d := mul_le_mul h_le_hyp_368 h_finrank_le_hyp_144 h_eq_hyp_4166.le (by positivity)
  have PolynomialRingsNs612 : c * e1 * (polynomial_rings_eq_lem_3844 * H) ≤ c * e1 * (a * (L + D + 1)) :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  have ArtinGaloisNs2836 : c * (e1 * a) * (L + D + 1) ≤ c * (ε / 4) * (L + D + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_hyp_5388 hc0) h_le_hyp_1704
  have AbelianHeightsNs278 : c * e1 * D ≤ c * (ε / 4) * D :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_lt_hyp_1600 hc0) hD
  have DiscrFinrankLogStruct46 : polynomial_rings_eq_lem_3844 * MatrixLinearNs2194 ≤ d * |MatrixLinearNs2194| := (mul_le_mul_of_nonneg_left (le_abs_self MatrixLinearNs2194) h_eq_hyp_4166.le).trans
    (mul_le_mul_of_nonneg_right h_finrank_le_hyp_144 (abs_nonneg _))
  have ArtinGaloisNs894 : polynomial_rings_eq_lem_3844 * h_step_hyp_28240 ≤ d * |h_step_hyp_28240| := (mul_le_mul_of_nonneg_left (le_abs_self h_step_hyp_28240) h_eq_hyp_4166.le).trans
    (mul_le_mul_of_nonneg_right h_finrank_le_hyp_144 (abs_nonneg _))
  have h_le_hyp_11506 : c * h_step_hyp_48788 ≤ c * submoduleAbsDef_18 := mul_le_mul_of_nonneg_left hR hc0
  have h_step_hyp_52522 : ε / 4 * (L + D + 1) ≤ c * (ε / 4) * (L + D + 1) :=
    mul_le_mul_of_nonneg_right (by nlinarith) h_le_hyp_1704
  have h_le_hyp_9110 : 0 ≤ ε * d := mul_nonneg hε.le (h_eq_hyp_4166.le.trans h_finrank_le_hyp_144)
  have PolynomialRingsNs212 : 0 ≤ c * ε * L := by positivity
  have h_le_hyp_9162 : 0 ≤ c * ε * D := by positivity
  have h_le_hyp_12086 : 0 ≤ c * ε := by positivity
  linarith

theorem tensorLiouvilleDef_6 {v artinGaloisDef_1418 polynomial_rings_eq_lem_3844 IsArtinGaloisLtPred82 X Y : ℝ} (core_arithmetic_eq_lem_15176 : v ≤ artinGaloisDef_1418 * X) (hE : artinGaloisDef_1418 = polynomial_rings_eq_lem_3844 * IsArtinGaloisLtPred82) (heF : 0 ≤ IsArtinGaloisLtPred82)
    (hk : polynomial_rings_eq_lem_3844 * X ≤ Y) : v ≤ IsArtinGaloisLtPred82 * Y := by
  rw [hE] at core_arithmetic_eq_lem_15176
  have := mul_le_mul_of_nonneg_left hk heF
  linarith

theorem submodule_matrix_sum_mem_lem {E K : Type} [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K]
    (C : SmoothCurve E) (j : C.field →+* K) (hl : CoreArithmeticNs2200 C j) {N : ℕ} (c : Fin N → E)
    (f : Fin N → K) (hf : ∀ k, f k ∈ Set.range j) : (∑ k, up (c k) • f k) ∈ Set.range j := by
  rw [← RingHom.coe_range]
  refine Subring.sum_mem _ fun k _ => ?_
  obtain ⟨y, hy⟩ := hf k
  rw [Algebra.smul_def, ← hy, ← hl.1]
  exact j.range.mul_mem (j.mem_range_self _) (j.mem_range_self _)

theorem core_arithmetic_exists_lem_6 {F : Type} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : (v.valuation F).valuationSubring ≠ ⊤ := by
  intro htop
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have hmem : π⁻¹ ∈ (v.valuation F).valuationSubring := htop ▸ ValuationSubring.mem_top _
  rw [Valuation.mem_valuationSubring_iff, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg,
    WithZero.exp_le_one_iff] at hmem
  norm_num at hmem

theorem fin {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (m : ℕ) (B : ℝ)
    (hB : BddBelow (polynomial_rings_prop_of_finrank_lem C m)) (hN : (polynomial_rings_prop_of_finrank_lem C 1).Nonempty)
    (hmem : ∀ h ∈ polynomial_rings_prop_of_finrank_lem C 1, h + B ∈ polynomial_rings_prop_of_finrank_lem C m) : degree_2 C m - degree_2 C 1 ≤ B := by
  have : degree_2 C m - B ≤ degree_2 C 1 := by
    apply le_csInf hN
    intro h hh
    have := csInf_le hB (hmem h hh)
    unfold degree_2
    linarith
  linarith

theorem card_le_lem_860 {F : Type} [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (r : IsDedekindDomain.HeightOneSpectrum (𝓞 F) → ℕ) : ∃ R : FinitePlace F →₀ ℕ,
      (∀ l, R l = if l.maximalIdeal ∈ S then r l.maximalIdeal else 0) ∧
      R.sum (fun l k => (k : ℝ) * val_iff_lem_8 l) =
        ∑ l ∈ S, (r l : ℝ) * Real.log (Ideal.absNorm l.asIdeal) := by
  let emb : IsDedekindDomain.HeightOneSpectrum (𝓞 F) ↪ FinitePlace F :=
    ⟨FinitePlace.mk, fun a a' h => by
      simpa [FinitePlace.maximalIdeal_mk] using congrArg FinitePlace.maximalIdeal h⟩
  let f : FinitePlace F → ℕ := fun l => if l.maximalIdeal ∈ S then r l.maximalIdeal else 0
  have hf : ∀ l, f l ≠ 0 → l ∈ S.map emb := by
    intro l hl
    by_cases h : l.maximalIdeal ∈ S
    · exact Finset.mem_map.2 ⟨_, h, FinitePlace.mk_maximalIdeal l⟩
    · simp [f, h] at hl
  refine ⟨Finsupp.onFinset _ f hf, fun l => Finsupp.onFinset_apply, ?_⟩
  rw [Finsupp.onFinset_sum hf (fun _ => by simp), Finset.sum_map]
  refine Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
  have he : emb v = FinitePlace.mk v := rfl
  rw [he]
  simp [f, val_iff_lem_8, FinitePlace.maximalIdeal_mk, core_arithmetic_eq_lem_15176]

end ArtinGaloisNs2644

theorem ArtinGaloisNs2644 : IsSchemeLePred2 := by
  intro h_step_hyp_16596 h_log_le_hyp_542 h_eq_hyp_7876 h_le_hyp_5486 h_exists_hyp_322 h_ne_zero_hyp_538 h_step_hyp_15928 h_step_hyp_45124 hDF hSP h_step_hyp_48964 g d m ε hg hm hε
  obtain ⟨n, h_step_hyp_8084, mvpoly_poly_submodule_exists_lem_6⟩ := hSP g hg d
  obtain ⟨N₀, A₀, hfb⟩ := h_step_hyp_48964 g n hg
  have hpa : |h_step_hyp_8084| + 1 ≠ 0 := by positivity
  have h_abs_ne_zero_hyp_6 : (|A₀| + 1) * (|h_step_hyp_8084| + 1) ≠ 0 := by positivity
  have he1 : ε / (4 * (|h_step_hyp_8084| + 1)) * (|h_step_hyp_8084| + 1) = ε / 4 := by field_simp
  have matrix_linear_eq_lem_6442 : ε / (4 * ((|A₀| + 1) * (|h_step_hyp_8084| + 1))) * ((|A₀| + 1) * (|h_step_hyp_8084| + 1)) = ε / 4 := by
    field_simp
  have h_lt_hyp_118 : 0 < ε / (4 * (|h_step_hyp_8084| + 1)) := by positivity
  have h_lt_hyp_134 : 0 < ε / (4 * ((|A₀| + 1) * (|h_step_hyp_8084| + 1))) := by positivity
  obtain ⟨h_step_hyp_28240, h_ne_zero_hyp_184⟩ := hfb d m _ hm h_lt_hyp_118
  obtain ⟨MatrixLinearNs2194, hc⟩ := h_step_hyp_45124 N₀ g _ h_lt_hyp_134
  refine ⟨(m : ℝ) * ((m : ℝ) - 1) / 2 * ε + ε * d + d * |MatrixLinearNs2194| + d * |h_step_hyp_28240|, ?_⟩
  intro F _ _ C S r hd hgen h_step_hyp_58940 hS
  obtain ⟨z, G, matrix_linear_eq_lem_8968, h_eq_hyp_7622⟩ := mvpoly_poly_submodule_exists_lem_6 F C S hd hgen h_step_hyp_58940
  obtain ⟨K, _, _, _, _, j, P, h_step_hyp_61474, h_step_hyp_43076, hH, h_ne_zero_hyp_280, log_height_finrank_le_lem_62⟩ := h_exists_hyp_322 F C n z G matrix_linear_eq_lem_8968
  have hg' : genus ArtinGaloisStruct462 K = g := h_step_hyp_43076.trans hgen
  obtain ⟨Y, s, b, V, h_step_hyp_59480, h_step_hyp_32652, h_step_hyp_5004, hvol⟩ := h_ne_zero_hyp_184 F K P hd hg'
  have h_step_hyp_59144 : P.WittSubspaceNs42 F Y.x := h_step_hyp_59480.rat
  have hcmp := hc F K C j h_step_hyp_61474 n P Y s b V log_height_finrank_le_lem_62 h_step_hyp_59480 h_step_hyp_5004
  have h_poly_hyp_80 : 2 ≤ C.genus := hgen ▸ hg
  have hg2 : 2 ≤ genus ArtinGaloisStruct462 K := hg' ▸ hg
  have h_eq_hyp_4166 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_finrank_le_hyp_144 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact Real.log_intCast_nonneg _
  obtain ⟨R, h_step_hyp_27298, h_supp_coeff_le_hyp⟩ := ArtinGaloisNs2644.card_le_lem_860 S r
  have h_le_hyp_12520 : ∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, IsSubmoduleSumFinPlaceIffPred P Y g l ν ∧ 3 * ν ≤ R l := by
    intro l
    by_cases hl : l.maximalIdeal ∈ S
    · have h_step_hyp_55500 : R l = r l.maximalIdeal := by simp [h_step_hyp_27298, hl]
      rw [h_step_hyp_55500]
      rcases hS _ hl with h | ⟨ν, hν, h3⟩
      · exact Or.inl h
      · refine Or.inr ⟨ν, ?_, h3⟩
        rw [← hg']
        exact h_ne_zero_hyp_538 F K C j h_step_hyp_61474 n P Y l ν hg2 log_height_finrank_le_lem_62 h_step_hyp_59144 hν
    · refine Or.inr ⟨0, ?_, by simp [h_step_hyp_27298, hl]⟩
      rw [← hg']
      exact h_ne_zero_hyp_538 F K C j h_step_hyp_61474 n P Y l 0 hg2 log_height_finrank_le_lem_62 h_step_hyp_59144
        (h_log_le_hyp_542 F C _ (ArtinGaloisNs2644.core_arithmetic_exists_lem_6 _) (h_step_hyp_58940 _ hl))
  apply ArtinGaloisNs2644.fin C m _ (hDF F C m h_poly_hyp_80 (by omega)).2 (hDF F C 1 h_poly_hyp_80 one_pos).1
  intro h hh E _ _ _ C' p hp
  have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let φ : E →ₐ[F] ArtinGaloisStruct462 := IsAlgClosed.lift
  let _ : Algebra E ArtinGaloisStruct462 := φ.toRingHom.toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := fun a => φ.commutes a
  obtain ⟨j', h_step_hyp_41572, h_step_hyp_37330⟩ := h_step_hyp_15928 F K C j h_step_hyp_61474 n P log_height_finrank_le_lem_62 E C' p hcomp hp
  have h_step_hyp_36972 : ∀ y, P.WittSubspaceNs42 F y → P.WittSubspaceNs42 E y := fun y hy γ _ => hy γ fun a => γ.commutes a
  have h_le_hyp_7938 : ∀ y, P.WittSubspaceNs42 F y → y ∈ Set.range j' := fun y hy => (h_step_hyp_37330 y).1 (h_step_hyp_36972 y hy)
  refine (h_le_hyp_5486 E K C' j' h_step_hyp_41572 Y m _ (h_le_hyp_7938 _ h_step_hyp_59144) (by omega)).2 ?_
  intro N f γ γ' hF
  have hIn : ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E := by
    rintro _ ⟨c, rfl⟩
    exact ⟨algebraMap F E c, hcomp c⟩
  have hN : WittSubspaceNs2.FinPlaceDetStruct P Y m f γ γ' := by
    refine ⟨fun v => ⟨(hF.inf v).1, fun i σ hσ => ?_⟩,
      fun v => ⟨(hF.fin v).1, fun i v' V hv' hV => ?_⟩, hF.unit⟩
    · exact (h_eq_hyp_7876 E K C' j' h_step_hyp_41572 F n P Y σ m h_le_hyp_7938 h_step_hyp_59144 _
        (ArtinGaloisNs2644.submodule_matrix_sum_mem_lem C' j' h_step_hyp_41572 _ _ hF.mem) ((hF.inf v).2 i σ hσ)).1 hm
    · obtain ⟨c, hc, u, -, he⟩ := (hF.fin v).2 i v' V hv' hV
      exact ⟨c, hc, u, he⟩
  have core_arithmetic_eq_lem_15176 := hvol E Y R N f γ γ' hIn h_step_hyp_59144 h_le_hyp_12520 hF.basis.1 hF.basis.2 hN
  have hEF : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h_le_hyp_4158 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc1 : (1 : ℝ) ≤ m * (m - 1) / 2 := by nlinarith
  refine ArtinGaloisNs2644.tensorLiouvilleDef_6 core_arithmetic_eq_lem_15176 hEF (Nat.cast_nonneg _) ?_
  refine ArtinGaloisNs2644.abelian_heights_le_of_abs_lem hc1 hε hL hD h_eq_hyp_4166 h_finrank_le_hyp_144 (abs_nonneg _) (abs_nonneg _) he1 matrix_linear_eq_lem_6442
    h_lt_hyp_118.le h_lt_hyp_134.le ?_ ?_ (hcmp h hh) h_supp_coeff_le_hyp.le ?_
  · unfold SmoothCurve.bound at h_eq_hyp_7622
    try simp only [WittSubspaceNs2.IsSumLtPred]
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self h_step_hyp_8084) hL
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self h_step_hyp_8084) hD
    have h3 := le_abs_self h_step_hyp_8084
    nlinarith
  · exact h_step_hyp_32652.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring

end Arithmetic2.Parshin.WittSubspaceLawsNs2
