import Proofs.SchemesCurves.SchemeSchemesCurvesStruct36

noncomputable section

namespace Arithmetic2.Parshin.Scheme

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace SchemesCurvesNs298

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem matrix_linear_eq_of_finrank_lem {F K : Type} [Field F] [Field K] [Algebra F K] (hK : IsFunctionField F K) (s b : K) :
    ∃ P : MvPolynomial (Fin 2) F, P ≠ 0 ∧ MvPolynomial.aeval ![s, b] P = 0 := by
  obtain ⟨⟨t, -, hfin⟩, -⟩ := hK
  have h1 : Algebra.trdeg F K ≤ 1 := by
    have : Algebra.IsAlgebraic F⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
    have : Algebra.IsAlgebraic (Algebra.adjoin F ({t} : Set K)) K :=
      Algebra.IsAlgebraic.trans (Algebra.adjoin F ({t} : Set K)) F⟮t⟯ K
    simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk F ({t} : Set K)
  by_contra h
  push Not at h
  have hind : AlgebraicIndependent F ![s, b] := by
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra coeff_ne_zero_of_val_lem
    exact h p coeff_ne_zero_of_val_lem hp
  have h2 := hind.cardinalMk_le_trdeg
  simp at h2
  have := h2.trans h1
  norm_num at this

theorem logSumFinPlaceDef {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
    (B : Subalgebra O K)
    (h_step_hyp_26672 : ∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] B)) :
    ((IsLocalRing.maximalIdeal O).map (algebraMap O B)).IsRadical := by
  let _ : Field (O ⧸ IsLocalRing.maximalIdeal O) := Ideal.Quotient.field _
  have := h_step_hyp_26672 (O ⧸ IsLocalRing.maximalIdeal O)
  rw [Ideal.isRadical_iff_quotient_reduced]
  exact isReduced_of_injective
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B (IsLocalRing.maximalIdeal O))
    (AlgEquiv.injective _)

theorem val_lt_lem_296 {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}
    {W : ValuationSubring K} (hW : WittSubspaceWeightNs2 O W) (a : F) (ha : O.valuation a < 1) :
    W.valuation (algebraMap F K a) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at ha ⊢
  rcases ha with h | h
  · left
    simp [h]
  · right
    rw [← map_inv₀, hW]
    exact h

theorem inj_iff_lem_4 {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}
    {W : ValuationSubring K} (hW : WittSubspaceWeightNs2 O W) (a : F) (ha : a ∈ O) :
    W.valuation (algebraMap F K a) ≤ 1 :=
  (ValuationSubring.valuation_le_one_iff _ _).mpr ((hW a).mpr ha)

end SchemesCurvesNs298

namespace SchemesCurvesNs298

theorem sum_eq_lem_20 {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}
    {W V : ValuationSubring K} (hW : WittSubspaceWeightNs2 O W) {B : Subalgebra O K} {s b : K}
    (hs : s ∈ B) (hb : b ∈ B) (h_mem_hyp_3230 : (B : Set K) ⊆ W) (h_prod_eq_hyp_14 : (B : Set K) ⊆ V)
    (hVW : ∀ x ∈ B, V.valuation x < 1 → W.valuation x < 1)
    (h_step_hyp_31830 : ∀ a : F, a ∈ O → O.valuation a < 1 → V.valuation (algebraMap F K a) < 1)
    (h_step_hyp_13802 : W.valuation s < 1) (h_card_supp_le_hyp : V.valuation s = 1)
    (P : MvPolynomial (Fin 2) F) (hP0 : P ≠ 0) (hP : MvPolynomial.aeval ![s, b] P = 0) :
    ∃ p : Polynomial O, p.Monic ∧ Polynomial.aeval b p ∈ W.nonunits := by
  classical
  have hsupp : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    simpa using hP0
  obtain ⟨m₀, h_mem_hyp_3936, hm₀⟩ := Finset.exists_max_image P.support
    (fun m => O.valuation (P.coeff m)) hsupp
  have hc0 : P.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp h_mem_hyp_3936
  set c : (Fin 2 →₀ ℕ) → F := fun m => (P.coeff m₀)⁻¹ * P.coeff m with h_step_hyp_53444
  have h_mem_hyp_2236 : ∀ m, c m ∈ O := by
    intro m
    by_cases hm : m ∈ P.support
    · rw [← ValuationSubring.valuation_le_one_iff, h_step_hyp_53444, map_mul, map_inv₀]
      have hpos : O.valuation (P.coeff m₀) ≠ 0 := by simpa using hc0
      rw [inv_mul_le_iff₀ (zero_lt_iff.mpr hpos), mul_one]
      exact hm₀ m hm
    · simp [h_step_hyp_53444, MvPolynomial.notMem_support_iff.mp hm]
  have h_step_hyp_21302 : c m₀ = 1 := inv_mul_cancel₀ hc0
  have hrel : ∑ m ∈ P.support, algebraMap F K (c m) * s ^ (m 0) * b ^ (m 1) = 0 := by
    have h1 : ∑ m ∈ P.support, algebraMap F K (P.coeff m) * s ^ (m 0) * b ^ (m 1) = 0 := by
      rw [← hP, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      simp [Fin.prod_univ_two, mul_assoc]
    simp only [h_step_hyp_53444, map_mul, mul_assoc]
    rw [← Finset.mul_sum]
    simp only [← mul_assoc, h1, mul_zero]
  set S := P.support with h_step_hyp_43226
  set U := S.filter (fun m => O.valuation (c m) = 1) with h_step_hyp_7584
  have hcle : ∀ m, O.valuation (c m) ≤ 1 := fun m =>
    (ValuationSubring.valuation_le_one_iff _ _).mpr (h_mem_hyp_2236 m)
  have h_eq_hyp_2426 : ∀ m ∈ S, m ∉ U → O.valuation (c m) < 1 := by
    intro m hm h_step_hyp_2074
    refine lt_of_le_of_ne (hcle m) ?_
    intro h
    exact h_step_hyp_2074 (Finset.mem_filter.mpr ⟨hm, h⟩)
  have h_mem_hyp_2530 : m₀ ∈ U := Finset.mem_filter.mpr ⟨h_mem_hyp_3936, by rw [h_step_hyp_21302, map_one]⟩
  obtain ⟨m₁, h_step_hyp_36086, hm₁⟩ := Finset.exists_min_image U (fun m => m 0) ⟨m₀, h_mem_hyp_2530⟩
  set k := m₁ 0 with h_step_hyp_5224
  set E := U.filter (fun m => m 0 = k) with h_step_hyp_46612
  have h_mem_hyp_2066 : m₁ ∈ E := Finset.mem_filter.mpr ⟨h_step_hyp_36086, rfl⟩
  obtain ⟨m₂, h_step_hyp_10862, hm₂⟩ := Finset.exists_max_image E (fun m => m 1) ⟨m₁, h_mem_hyp_2066⟩
  set e := m₂ 1 with h_step_hyp_48986
  obtain ⟨h_step_hyp_5072, h_step_hyp_41008⟩ := Finset.mem_filter.mp h_step_hyp_10862
  obtain ⟨h_step_hyp_10726, hu1⟩ := Finset.mem_filter.mp h_step_hyp_5072
  set u := c m₂ with h_step_hyp_42056
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hu1
    exact zero_ne_one hu1
  have h_step_hyp_29152 : u⁻¹ ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hu1, inv_one]
  have hvb : W.valuation b ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr (h_mem_hyp_3230 hb)
  have hwb : V.valuation b ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr (h_prod_eq_hyp_14 hb)
  have h_eq_hyp_5226 : ∀ m, algebraMap F K (c m) ∈ B := fun m => B.algebraMap_mem ⟨c m, h_mem_hyp_2236 m⟩
  set PolynomialRingsNs2192 := ∑ m ∈ S.filter (fun m => ¬ m 0 < k), algebraMap F K (c m) * s ^ (m 0 - k) * b ^ (m 1)
    with h_step_hyp_40122
  have hsplit : s ^ k * PolynomialRingsNs2192 =
      - ∑ m ∈ S.filter (fun m => m 0 < k), algebraMap F K (c m) * s ^ (m 0) * b ^ (m 1) := by
    rw [eq_neg_iff_add_eq_zero, ← hrel, ← Finset.sum_filter_add_sum_filter_not S (fun m => m 0 < k),
      add_comm, h_step_hyp_40122, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    have hm' : k ≤ m 0 := not_lt.mp (Finset.mem_filter.mp hm).2
    rw [show s ^ (m 0) = s ^ k * s ^ (m 0 - k) by rw [← pow_add, Nat.add_sub_cancel' hm']]
    ring
  have h_finrank_le_hyp_36 : V.valuation
      (∑ m ∈ S.filter (fun m => m 0 < k), algebraMap F K (c m) * s ^ (m 0) * b ^ (m 1)) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun m hm => ?_
    obtain ⟨h_le_hyp_5492, artin_galois_eq_lem_782⟩ := Finset.mem_filter.mp hm
    have h_step_hyp_2074 : m ∉ U := fun h => (not_le.mpr artin_galois_eq_lem_782) (hm₁ m h)
    have h1 := h_step_hyp_31830 (c m) (h_mem_hyp_2236 m) (h_eq_hyp_2426 m h_le_hyp_5492 h_step_hyp_2074)
    rw [map_mul, map_mul, map_pow, h_card_supp_le_hyp, one_pow, mul_one]
    calc V.valuation (algebraMap F K (c m)) * V.valuation (b ^ (m 1))
        ≤ V.valuation (algebraMap F K (c m)) * 1 := by
          gcongr
          rw [map_pow]
          exact pow_le_one₀ zero_le hwb
      _ < 1 := by rw [mul_one]; exact h1
  have h_mem_hyp_3730 : PolynomialRingsNs2192 ∈ B := Subalgebra.sum_mem _ fun m _ =>
    mul_mem (mul_mem (h_eq_hyp_5226 m) (pow_mem hs _)) (pow_mem hb _)
  have h_step_hyp_52394 : V.valuation PolynomialRingsNs2192 < 1 := by
    have h : V.valuation (s ^ k * PolynomialRingsNs2192) = V.valuation PolynomialRingsNs2192 := by
      rw [map_mul, map_pow, h_card_supp_le_hyp, one_pow, one_mul]
    rw [← h, hsplit, Valuation.map_neg]
    exact h_finrank_le_hyp_36
  have h_step_hyp_46874 := hVW PolynomialRingsNs2192 h_mem_hyp_3730 h_step_hyp_52394
  set S' := S.filter (fun m => ¬ m 0 < k) with h_step_hyp_11308
  set f : (Fin 2 →₀ ℕ) → K := fun m => algebraMap F K (c m) * s ^ (m 0 - k) * b ^ (m 1) with h_step_hyp_24744
  have h_eq_hyp_8680 := Finset.sum_filter_add_sum_filter_not S' (fun m => m 0 = k) f
  have matrix_linear_eq_lem_4296 : W.valuation (∑ m ∈ S'.filter (fun m => ¬ m 0 = k), f m) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun m hm => ?_
    obtain ⟨h_eq_hyp_9684, artin_galois_eq_lem_782⟩ := Finset.mem_filter.mp hm
    have h_le_hyp_5362 : k ≤ m 0 := not_lt.mp (Finset.mem_filter.mp h_eq_hyp_9684).2
    have hpos : m 0 - k ≠ 0 := by omega
    rw [h_step_hyp_24744, map_mul, map_mul, map_pow, map_pow]
    have ha := inj_iff_lem_4 hW (c m) (h_mem_hyp_2236 m)
    have mvpoly_poly_submodule_exists_lem_6 : W.valuation s ^ (m 0 - k) < 1 := pow_lt_one₀ zero_le h_step_hyp_13802 hpos
    have abelian_heights_eq_lem_1782 : W.valuation b ^ (m 1) ≤ 1 := pow_le_one₀ zero_le hvb
    calc W.valuation (algebraMap F K (c m)) * W.valuation s ^ (m 0 - k) * W.valuation b ^ (m 1)
        ≤ 1 * W.valuation s ^ (m 0 - k) * 1 := by gcongr
      _ < 1 := by rw [one_mul, mul_one]; exact mvpoly_poly_submodule_exists_lem_6
  have hv1 : W.valuation (∑ m ∈ S'.filter (fun m => m 0 = k), f m) < 1 := by
    have h := Valuation.map_sub_lt _ (show W.valuation PolynomialRingsNs2192 < 1 from h_step_hyp_46874) matrix_linear_eq_lem_4296
    rwa [h_step_hyp_40122, ← h_eq_hyp_8680, add_sub_cancel_right] at h
  set PolynomialRingsNs1206 := S'.filter (fun m => m 0 = k) with h_step_hyp_52820
  have h_le_hyp_1670 := Finset.sum_filter_add_sum_filter_not PolynomialRingsNs1206 (fun m => m 1 ≤ e) f
  have h_val_hyp_28 : W.valuation (∑ m ∈ PolynomialRingsNs1206.filter (fun m => ¬ m 1 ≤ e), f m) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun m hm => ?_
    obtain ⟨h_ne_hyp_310, h_step_hyp_3144⟩ := Finset.mem_filter.mp hm
    obtain ⟨h_eq_hyp_9684, artin_galois_eq_lem_782⟩ := Finset.mem_filter.mp h_ne_hyp_310
    have h_le_hyp_5492 : m ∈ S := (Finset.mem_filter.mp h_eq_hyp_9684).1
    have h_step_hyp_2074 : m ∉ U := fun h => h_step_hyp_3144 (hm₂ m (Finset.mem_filter.mpr ⟨h, artin_galois_eq_lem_782⟩))
    have ha := val_lt_lem_296 hW (c m) (h_eq_hyp_2426 m h_le_hyp_5492 h_step_hyp_2074)
    rw [h_step_hyp_24744, map_mul, map_mul, map_pow, map_pow]
    have mvpoly_poly_submodule_exists_lem_6 : W.valuation s ^ (m 0 - k) ≤ 1 := pow_le_one₀ zero_le h_step_hyp_13802.le
    have abelian_heights_eq_lem_1782 : W.valuation b ^ (m 1) ≤ 1 := pow_le_one₀ zero_le hvb
    calc W.valuation (algebraMap F K (c m)) * W.valuation s ^ (m 0 - k) * W.valuation b ^ (m 1)
        ≤ W.valuation (algebraMap F K (c m)) * 1 * 1 := by gcongr
      _ < 1 := by rw [mul_one, mul_one]; exact ha
  have h_log_le_hyp_782 : W.valuation (∑ m ∈ PolynomialRingsNs1206.filter (fun m => m 1 ≤ e), f m) < 1 := by
    have h := Valuation.map_sub_lt _ hv1 h_val_hyp_28
    rwa [← h_le_hyp_1670, add_sub_cancel_right] at h
  set IsAbsIffPred42 := PolynomialRingsNs1206.filter (fun m => m 1 ≤ e) with h_step_hyp_25266
  have h_mem_hyp_1670 : m₂ ∈ IsAbsIffPred42 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h_step_hyp_10726, ?_⟩, h_step_hyp_41008⟩,
      le_rfl⟩
    omega
  have h_mem_hyp_4364 : ∀ m ∈ IsAbsIffPred42, m 0 = k ∧ m 1 ≤ e := fun m hm =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2, (Finset.mem_filter.mp hm).2⟩
  let h_mem_hyp_3274 : (Fin 2 →₀ ℕ) → O := fun m => ⟨c m * u⁻¹, mul_mem (h_mem_hyp_2236 m) h_step_hyp_29152⟩
  have h_step_hyp_26558 : h_mem_hyp_3274 m₂ = 1 := Subtype.ext (by simp [h_mem_hyp_3274, ← h_step_hyp_42056, mul_inv_cancel₀ hu0])
  set g : Polynomial O := ∑ m ∈ IsAbsIffPred42, Polynomial.C (h_mem_hyp_3274 m) * Polynomial.X ^ (m 1) with h_step_hyp_50890
  refine ⟨g, ?_, ?_⟩
  · rw [h_step_hyp_50890, ← Finset.add_sum_erase IsAbsIffPred42 _ h_mem_hyp_1670, h_step_hyp_26558, map_one, one_mul]
    apply Polynomial.monic_X_pow_add
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe e)).mpr fun m hm => ?_
    obtain ⟨h_step_hyp_13410, h_step_hyp_52238⟩ := Finset.mem_erase.mp hm
    obtain ⟨artin_galois_eq_lem_782, h_step_hyp_3144⟩ := h_mem_hyp_4364 m h_step_hyp_52238
    have coeff_ne_zero_of_val_lem : m 1 ≠ e := by
      intro h
      apply h_step_hyp_13410
      ext i
      fin_cases i
      · simp [artin_galois_eq_lem_782, h_step_hyp_41008]
      · simp [h, h_step_hyp_48986]
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact WithBot.coe_lt_coe.mpr (lt_of_le_of_ne h_step_hyp_3144 coeff_ne_zero_of_val_lem)
  · have hg : Polynomial.aeval b g = algebraMap F K u⁻¹ * ∑ m ∈ IsAbsIffPred42, f m := by
      rw [h_step_hyp_50890, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      obtain ⟨artin_galois_eq_lem_782, -⟩ := h_mem_hyp_4364 m hm
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, h_step_hyp_24744]
      simp only [artin_galois_eq_lem_782, Nat.sub_self, pow_zero, mul_one]
      change algebraMap F K (c m * u⁻¹) * b ^ (m 1) = _
      rw [map_mul]
      ring
    rw [ValuationSubring.mem_nonunits_iff, hg, map_mul]
    calc W.valuation (algebraMap F K u⁻¹) * W.valuation (∑ m ∈ IsAbsIffPred42, f m)
        ≤ 1 * W.valuation (∑ m ∈ IsAbsIffPred42, f m) := by gcongr; exact inj_iff_lem_4 hW _ h_step_hyp_29152
      _ < 1 := by rw [one_mul]; exact h_log_le_hyp_782

end SchemesCurvesNs298

theorem SchemesCurvesNs298 : ArtinGaloisNs2830 := by
  intro h_step_hyp_53560 hComp F K _ _ _ _ hK O d hO hd B θ hB
  have : IsDiscreteValuationRing O := (h_step_hyp_53560 F O hO).1
  have := hB.fin
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  have := hB.mvpoly_poly_exists_lem_126
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  set π : B := algebraMap O B ϖ with h_step_hyp_21618
  have h_step_hyp_30932 : (π : K) = algebraMap F K (ϖ : F) := rfl
  have h_mem_hyp_2074 : (IsLocalRing.maximalIdeal O).map (algebraMap O B) = Ideal.span {π} := by
    rw [hmax, Ideal.map_span, Set.image_singleton]
  have h_integral_hyp_2 : (Ideal.span {π}).IsRadical := h_mem_hyp_2074 ▸ SchemesCurvesNs298.logSumFinPlaceDef O B hB.red
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    intro h
    apply hϖ.ne_zero
    have h2 : algebraMap F K (ϖ : F) = 0 := by rw [← h_step_hyp_30932, h]; rfl
    rw [map_eq_zero_iff _ (algebraMap F K).injective] at h2
    exact Subtype.ext h2
  have h_val_hyp_236 : O.valuation (ϖ : F) < 1 :=
    (ValuationSubring.valuation_lt_one_iff O ϖ).mp (hmax ▸ Ideal.mem_span_singleton_self ϖ)
  have artin_galois_exists_of_submodule_matrix_lem := Ideal.finite_minimalPrimes_of_isNoetherianRing B (Ideal.span {π})
  have hC : ∀ q ∈ (Ideal.span {π}).minimalPrimes, ∃ V : ValuationSubring K,
      (∀ f, f ∈ V ↔ ∃ a s : B, s ∉ q ∧ f = a / s) ∧ (∀ a : B, (a : K) ∈ V.nonunits ↔ a ∈ q) ∧
        IsCoatom V := by
    intro q hq
    obtain ⟨V, h1, h2, -, h4⟩ := hComp K B.toSubring π q inferInstance hB.mvpoly_poly_exists_lem_126 nat_deg_lt_fld_2 h_integral_hyp_2 hq
    exact ⟨V, h1, h2, h4⟩
  choose! coreArithmeticDef_1170 h_step_hyp_45260 h_step_hyp_50120 h_step_hyp_5404 using hC
  refine ⟨artin_galois_exists_of_submodule_matrix_lem.toFinset.image coreArithmeticDef_1170, ?_⟩
  intro W h_norm_le_hyp_174 hW h_mem_hyp_3230 b hb
  have h_ne_hyp_326 : W ≠ ⊤ := by
    intro h
    apply hO
    ext a
    exact ⟨fun _ => ValuationSubring.mem_top _, fun _ => (hW a).mp (h ▸ ValuationSubring.mem_top _)⟩
  have h_le_hyp_13838 : B.toSubring ≤ W.toSubring := fun x hx => h_mem_hyp_3230 hx
  set p : Ideal B := (IsLocalRing.maximalIdeal W).comap (Subring.inclusion h_le_hyp_13838) with h_step_hyp_13888
  have hp : ∀ x : B, x ∈ p ↔ W.valuation (x : K) < 1 := fun x =>
    ValuationSubring.valuation_lt_one_iff W (Subring.inclusion h_le_hyp_13838 x)
  have : p.IsPrime := Ideal.comap_isPrime _ _
  have hπp : Ideal.span {π} ≤ p := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (hp π).mpr (SchemesCurvesNs298.val_lt_lem_296 hW _ h_val_hyp_236)
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hπp
  have h_prime_hyp_16 : q.IsPrime := hq.1.1
  have h_step_hyp_54058 : ∀ x : B, W.valuation (x : K) ≤ 1 := fun x =>
    (ValuationSubring.valuation_le_one_iff _ _).mpr (h_mem_hyp_3230 x.2)
  by_cases hpq : p ≤ q
  · exfalso
    apply h_norm_le_hyp_174
    have hle : coreArithmeticDef_1170 q ≤ W := by
      intro f hf
      obtain ⟨a, t, ht, rfl⟩ := (h_step_hyp_45260 q hq f).mp hf
      have ht' : W.valuation (t : K) = 1 :=
        le_antisymm (h_step_hyp_54058 t) (not_lt.mp fun h => ht (hpq ((hp t).mpr h)))
      rw [← ValuationSubring.valuation_le_one_iff, map_div₀, ht', div_one]
      exact h_step_hyp_54058 a
    have heq : coreArithmeticDef_1170 q = W := by
      by_contra coeff_ne_zero_of_val_lem
      exact h_ne_hyp_326 ((h_step_hyp_5404 q hq).2 W (lt_of_le_of_ne hle coeff_ne_zero_of_val_lem))
    rw [Finset.mem_image]
    exact ⟨q, artin_galois_exists_of_submodule_matrix_lem.mem_toFinset.mpr hq, heq⟩
  · obtain ⟨s, mvpoly_poly_submodule_exists_lem_6, hsq⟩ := Set.not_subset.mp hpq
    obtain ⟨P, hP0, hP⟩ := SchemesCurvesNs298.matrix_linear_eq_of_finrank_lem hK (s : K) b
    have h_prod_eq_hyp_14 : (B : Set K) ⊆ coreArithmeticDef_1170 q := by
      intro x hx
      refine (h_step_hyp_45260 q hq x).mpr ⟨⟨x, hx⟩, 1, ?_, by simp⟩
      exact (Ideal.ne_top_iff_one q).mp h_prime_hyp_16.ne_top
    have hwB : ∀ x : B, (coreArithmeticDef_1170 q).valuation (x : K) ≤ 1 := fun x =>
      (ValuationSubring.valuation_le_one_iff _ _).mpr (h_prod_eq_hyp_14 x.2)
    have hVW : ∀ x ∈ B, (coreArithmeticDef_1170 q).valuation x < 1 → W.valuation x < 1 := by
      intro x hx hxv
      have h1 : (⟨x, hx⟩ : B) ∈ q := (h_step_hyp_50120 q hq ⟨x, hx⟩).mp
        ((ValuationSubring.mem_nonunits_iff _).mpr hxv)
      exact (hp ⟨x, hx⟩).mp (hqp h1)
    have h_step_hyp_15920 : (coreArithmeticDef_1170 q).valuation (π : K) < 1 := by
      have h1 : π ∈ q := hq.1.2 (Ideal.mem_span_singleton_self π)
      exact (ValuationSubring.mem_nonunits_iff _).mp ((h_step_hyp_50120 q hq π).mpr h1)
    have h_step_hyp_31830 : ∀ a : F, a ∈ O → O.valuation a < 1 → (coreArithmeticDef_1170 q).valuation (algebraMap F K a) < 1 := by
      intro a ha hav
      have ha' : (⟨a, ha⟩ : O) ∈ Ideal.span {ϖ} := by
        rw [← hmax]
        exact (ValuationSubring.valuation_lt_one_iff O ⟨a, ha⟩).mpr hav
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha'
      have hac : algebraMap F K a = (algebraMap O B c : K) * (π : K) := by
        change algebraMap F K a = algebraMap F K (c : F) * algebraMap F K (ϖ : F)
        rw [← map_mul]
        exact congrArg (algebraMap F K) (congrArg Subtype.val hc).symm
      rw [hac, map_mul]
      calc (coreArithmeticDef_1170 q).valuation (algebraMap O B c : K) * (coreArithmeticDef_1170 q).valuation (π : K)
          ≤ 1 * (coreArithmeticDef_1170 q).valuation (π : K) := by gcongr; exact hwB _
        _ < 1 := by rw [one_mul]; exact h_step_hyp_15920
    have h_step_hyp_13802 : W.valuation (s : K) < 1 := (hp s).mp mvpoly_poly_submodule_exists_lem_6
    have h_card_supp_le_hyp : (coreArithmeticDef_1170 q).valuation (s : K) = 1 := le_antisymm (hwB s) (not_lt.mp fun h =>
      hsq ((h_step_hyp_50120 q hq s).mp ((ValuationSubring.mem_nonunits_iff _).mpr h)))
    exact SchemesCurvesNs298.sum_eq_lem_20 hW s.2 hb h_mem_hyp_3230 h_prod_eq_hyp_14 hVW h_step_hyp_31830 h_step_hyp_13802 h_card_supp_le_hyp P hP0 hP

end Arithmetic2.Parshin.Scheme
