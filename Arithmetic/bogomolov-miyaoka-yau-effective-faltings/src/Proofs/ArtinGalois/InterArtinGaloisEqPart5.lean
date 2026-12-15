import Proofs.ArtinGalois.InterArtinGaloisNs2252

noncomputable section

namespace Arithmetic2.Parshin.Inter

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

section h_step_hyp_7910

variable {L Ω F F' ι : Type} [Field L] [Field Ω] [Field F] [Field F'] [Algebra L Ω] [Algebra Ω F] [Algebra Ω F']
  [Algebra F F'] [IsScalarTower Ω F F'] [FiniteDimensional F F'] [MatrixLinearNs232 Ω F] [MatrixLinearNs232 Ω F'] [Fintype ι] {t : Ω}

theorem artin_galois_eq_lem_4796 (k : ArtinGaloisNs206) (Q : Place Ω F') {f : F} (hf : f ≠ 0) :
    Q.nat_deg_exists_lem (algebraMap F F' f) = Q.matrix_linear_ne_zero_lem_412 F * (Q.IsPolynomialRingsLePred F).nat_deg_exists_lem f := k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_3882 Ω F F' Q f hf

theorem artin_galois_lt_lem_904 (k : ArtinGaloisNs206) (Q : Place Ω F') : 0 < Q.matrix_linear_ne_zero_lem_412 F := by
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hp := (Q.IsPolynomialRingsLePred F).matrix_linear_ne_zero_lem_230 hC.val_fld_3306
  have h1 := artin_galois_eq_lem_4796 k Q hp
  rw [(Q.IsPolynomialRingsLePred F).matrix_linear_exists_lem_1188 hC.val_fld_3306, mul_one] at h1
  by_contra h0
  have he : Q.matrix_linear_ne_zero_lem_412 F = 0 := by omega
  rw [he, Nat.cast_zero] at h1
  have hφ : algebraMap F F' (Q.IsPolynomialRingsLePred F).polynomial_rings_exists_lem_18 ≠ 0 := (map_ne_zero _).2 hp
  have h2 : Q.nat_deg_exists_lem (algebraMap F F' (Q.IsPolynomialRingsLePred F).polynomial_rings_exists_lem_18⁻¹) = 0 := by
    rw [map_inv₀, Q.artin_galois_eq_lem_9850 hC.val_eq_lem_308 hφ, h1, neg_zero]
  have h3 : algebraMap F F' (Q.IsPolynomialRingsLePred F).polynomial_rings_exists_lem_18⁻¹ ∈ Q.R := (hC.val_fld_892 Ω F' Q _).2 (Or.inr h2.ge)
  have h4 : (Q.IsPolynomialRingsLePred F).polynomial_rings_exists_lem_18⁻¹ ∈ (Q.IsPolynomialRingsLePred F).R := ValuationSubring.mem_comap.2 h3
  rcases (hC.val_fld_892 Ω F (Q.IsPolynomialRingsLePred F) _).1 h4 with h5 | h5
  · exact inv_ne_zero hp h5
  · rw [(Q.IsPolynomialRingsLePred F).artin_galois_eq_lem_9850 hC.val_eq_lem_308 hp, (Q.IsPolynomialRingsLePred F).matrix_linear_exists_lem_1188 hC.val_fld_3306] at h5
    omega

theorem artin_galois_prop_lem_3026 (k : ArtinGaloisNs206) (Q : Place Ω F') {n : ℤ} {f : F} (hf : (Q.IsPolynomialRingsLePred F).suppSumProdDef n f) :
    Q.suppSumProdDef (Q.matrix_linear_ne_zero_lem_412 F * n) (algebraMap F F' f) := by
  rcases hf with h | h
  · left; rw [h, map_zero]
  · by_cases h0 : f = 0
    · left; rw [h0, map_zero]
    · right; rw [artin_galois_eq_lem_4796 k Q h0]; exact mul_le_mul_of_nonneg_left h (Int.natCast_nonneg _)

theorem artin_galois_eq_lem_4826 (k : ArtinGaloisNs206) (Q : Place Ω F') {f : F} (hf : (Q.IsPolynomialRingsLePred F).suppSumProdDef 0 f) :
    Q.val (algebraMap F F' f) = (Q.IsPolynomialRingsLePred F).val f := by
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  apply Q.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816
  have h1 := (Q.IsPolynomialRingsLePred F).matrix_linear_prop_lem_254 hC.val_fld_4816 hf
  rw [IsScalarTower.algebraMap_apply Ω F F', ← map_sub]
  have h2 := artin_galois_prop_lem_3026 k Q h1
  have h3 : (1 : ℤ) ≤ (Q.matrix_linear_ne_zero_lem_412 F : ℤ) := by exact_mod_cast artin_galois_lt_lem_904 k Q
  exact Q.sum_mem_lem_1812 (by linarith) h2

theorem artin_galois_eq_lem_5458 (k : ArtinGaloisNs206) (lin_indep_exists_lem : ConvexMeasureNs1988) (ht : CoreArithmeticValuesNs L t) {s : ι → F} (hs : s ≠ 0) (Q : Place Ω F') :
    low (algebraMap F F' ∘ s) Q = Q.matrix_linear_ne_zero_lem_412 F * low s (Q.IsPolynomialRingsLePred F) := by
  obtain ⟨-, IsSumExistsPred28, ⟨i, hi, e⟩, -⟩ := (lin_indep_exists_lem L Ω F t ht ι s hs).1 (Q.IsPolynomialRingsLePred F)
  obtain ⟨-, h_step_hyp_45862, ⟨i', hi', e'⟩, -⟩ := (lin_indep_exists_lem L Ω F' t ht ι _ (artin_galois_ne_zero_lem_140 (algebraMap F F') hs)).1 Q
  have hr : (0 : ℤ) ≤ Q.matrix_linear_ne_zero_lem_412 F := Int.natCast_nonneg _
  have hi'0 : s i' ≠ 0 := fun h => hi' (by simp [h])
  apply le_antisymm
  · have := (h_step_hyp_45862 i).resolve_left (by simpa using hi)
    rw [Function.comp_apply, artin_galois_eq_lem_4796 k Q hi, e] at this
    exact this
  · rw [← e', Function.comp_apply, artin_galois_eq_lem_4796 k Q hi'0]
    exact mul_le_mul_of_nonneg_left ((IsSumExistsPred28 i').resolve_left hi'0) hr

theorem artin_galois_eq_lem_1494 (k : ArtinGaloisNs206) (lin_indep_exists_lem : ConvexMeasureNs1988) (ht : CoreArithmeticValuesNs L t) {s : ι → F} (hs : s ≠ 0) (Q : Place Ω F') :
    matrix_eq_of_mvpoly_poly_lem_14 Ω (algebraMap F F' ∘ s) Q = Q.matrix_linear_ne_zero_lem_412 F * matrix_eq_of_mvpoly_poly_lem_14 Ω s (Q.IsPolynomialRingsLePred F) := by
  rw [((lin_indep_exists_lem L Ω F' t ht ι _ (artin_galois_ne_zero_lem_140 (algebraMap F F') hs)).1 Q).1, ((lin_indep_exists_lem L Ω F t ht ι s hs).1 (Q.IsPolynomialRingsLePred F)).1,
    artin_galois_eq_lem_5458 k lin_indep_exists_lem ht hs Q]
  ring

theorem artin_galois_eq_lem_2012 (k : ArtinGaloisNs206) (lin_indep_exists_lem : ConvexMeasureNs1988) (ht : CoreArithmeticValuesNs L t) {s : ι → F} (hs : s ≠ 0) {σ : F} (hσ : σ ≠ 0)
    (Q : Place Ω F') :
    polynomial_rings_eq_lem_776 Ω (algebraMap F F' ∘ s) (algebraMap F F' σ) Q = Q.matrix_linear_ne_zero_lem_412 F * polynomial_rings_eq_lem_776 Ω s σ (Q.IsPolynomialRingsLePred F) := by
  have hh := ((lin_indep_exists_lem L Ω F t ht ι s hs).1 (Q.IsPolynomialRingsLePred F)).1
  have hh' := ((lin_indep_exists_lem L Ω F' t ht ι _ (artin_galois_ne_zero_lem_140 (algebraMap F F') hs)).1 Q).1
  simp only [polynomial_rings_eq_lem_776, Finsupp.coe_add, Pi.add_apply, hh, hh', CoreArithmeticNs3662.supp_eq_lem k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_6160 hσ,
    CoreArithmeticNs3662.supp_eq_lem k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_6160 ((map_ne_zero (algebraMap F F')).2 hσ), artin_galois_eq_lem_4796 k Q hσ,
    artin_galois_eq_lem_5458 k lin_indep_exists_lem ht hs Q]
  ring

theorem artin_galois_eq_lem_7056 (k : ArtinGaloisNs206) (lin_indep_exists_lem : ConvexMeasureNs1988) (ht : CoreArithmeticValuesNs L t) {s : ι → F} (hs : s ≠ 0) (Q : Place Ω F') :
    ∃ c : Ω, c ≠ 0 ∧ ∀ b : Valuation Ω ℝ≥0, core_arithmetic_eq_lem_236 (algebraMap F F' ∘ s) Q b = b c * core_arithmetic_eq_lem_236 s (Q.IsPolynomialRingsLePred F) b := by
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  obtain ⟨-, IsSumExistsPred28, -⟩ := (lin_indep_exists_lem L Ω F t ht ι s hs).1 (Q.IsPolynomialRingsLePred F)
  have hp := (Q.IsPolynomialRingsLePred F).matrix_linear_ne_zero_lem_230 hC.val_fld_3306
  have hq := Q.matrix_linear_ne_zero_lem_230 hC.val_fld_3306
  have h_step_hyp_8690 : algebraMap F F' (Q.IsPolynomialRingsLePred F).polynomial_rings_exists_lem_18 ≠ 0 := (map_ne_zero _).2 hp
  obtain ⟨u, h_step_hyp_27284⟩ : ∃ u, u = algebraMap F F' (Q.IsPolynomialRingsLePred F).polynomial_rings_exists_lem_18 / Q.polynomial_rings_exists_lem_18 ^ (Q.matrix_linear_ne_zero_lem_412 F : ℤ) := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [h_step_hyp_27284]; exact div_ne_zero h_step_hyp_8690 (zpow_ne_zero _ hq)
  have hu : Q.nat_deg_exists_lem u = 0 := by
    rw [h_step_hyp_27284, Q.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 h_step_hyp_8690 (zpow_ne_zero _ hq), artin_galois_eq_lem_4796 k Q hp, (Q.IsPolynomialRingsLePred F).matrix_linear_exists_lem_1188 hC.val_fld_3306,
      Q.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 hq, Q.matrix_linear_exists_lem_1188 hC.val_fld_3306]
    ring
  have hum : Q.nat_deg_exists_lem (u ^ low s (Q.IsPolynomialRingsLePred F)) = 0 := by rw [Q.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 hu0, hu, mul_zero]
  refine ⟨Q.val (u ^ low s (Q.IsPolynomialRingsLePred F)),
    (Q.core_arithmetic_iff_lem_16 hC (zpow_ne_zero _ hu0) (Or.inr hum.ge)).2 hum, fun b => ?_⟩
  unfold core_arithmetic_eq_lem_236
  rw [artin_galois_eq_lem_5458 k lin_indep_exists_lem ht hs Q, Finset.mul_sup₀]
  refine Finset.sup_congr rfl fun i _ => ?_
  have hsi : (Q.IsPolynomialRingsLePred F).suppSumProdDef 0 (s i / (Q.IsPolynomialRingsLePred F).polynomial_rings_exists_lem_18 ^ low s (Q.IsPolynomialRingsLePred F)) := by
    rcases IsSumExistsPred28 i with h | h
    · left; rw [h, zero_div]
    · by_cases h0 : s i = 0
      · left; rw [h0, zero_div]
      · right
        rw [(Q.IsPolynomialRingsLePred F).sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 h0 (zpow_ne_zero _ hp), (Q.IsPolynomialRingsLePred F).artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 hp,
          (Q.IsPolynomialRingsLePred F).matrix_linear_exists_lem_1188 hC.val_fld_3306]
        linarith
  have key : (algebraMap F F' ∘ s) i / Q.polynomial_rings_exists_lem_18 ^ ((Q.matrix_linear_ne_zero_lem_412 F : ℤ) * low s (Q.IsPolynomialRingsLePred F)) =
      algebraMap F F' (s i / (Q.IsPolynomialRingsLePred F).polynomial_rings_exists_lem_18 ^ low s (Q.IsPolynomialRingsLePred F)) * u ^ low s (Q.IsPolynomialRingsLePred F) := by
    rw [h_step_hyp_27284, Function.comp_apply, map_div₀, map_zpow₀, div_zpow, ← zpow_mul]
    field_simp
  have hg : Q.suppSumProdDef 0 (algebraMap F F' (s i / (Q.IsPolynomialRingsLePred F).polynomial_rings_exists_lem_18 ^ low s (Q.IsPolynomialRingsLePred F))) := by
    simpa using artin_galois_prop_lem_3026 k Q hsi
  rw [key, Q.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 hg (Or.inr hum.ge), artin_galois_eq_lem_4826 k Q hsi, map_mul]
  exact mul_comm _ _

theorem artin_galois_eq_lem_9786 (k : ArtinGaloisNs206) (lin_indep_exists_lem : ConvexMeasureNs1988) (ht : CoreArithmeticValuesNs L t) {s : ι → F} (hs : s ≠ 0) (Q : Place Ω F') :
    affineHeight L (algebraMap F F' ∘ s) t Q = affineHeight L s t (Q.IsPolynomialRingsLePred F) := by
  obtain ⟨c, hc, hl⟩ := artin_galois_eq_lem_7056 k lin_indep_exists_lem ht hs Q
  obtain ⟨-, -, -, coeff_ne_zero_of_val_lem, h_step_hyp_52034, -⟩ := (lin_indep_exists_lem L Ω F t ht ι s hs).1 (Q.IsPolynomialRingsLePred F)
  have hm := k.artin_galois_eq_lem_4804 ht
  have hp := hm.product c hc
  unfold affineHeight
  have e : (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (core_arithmetic_eq_lem_236 (algebraMap F F' ∘ s) Q b.1)) =
      (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (b.1 c)) + fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (core_arithmetic_eq_lem_236 s (Q.IsPolynomialRingsLePred F) b.1) := by
    funext b
    rw [Pi.add_apply, hl b.1, artin_galois_le_lem_1172 ((map_ne_zero b.1).2 hc) (coeff_ne_zero_of_val_lem b)]
  rw [e, hm.val_fld_2324.add _ _ hp.1 h_step_hyp_52034, hp.2, zero_add]

theorem artin_galois_eq_lem_7796 (ly : ArtinGaloisStruct468) {s : ι → F} (n : ℕ) (b : Valuation Ω ℝ≥0) {σ : F} (hσ : σ ≠ 0) :
    IsAbsExistsPred84 (algebraMap F F' ∘ s) n b (algebraMap F F' σ) = IsAbsExistsPred84 s n b σ := by
  unfold IsAbsExistsPred84
  congr 1
  ext r
  refine exists_congr fun c => and_congr_right fun hc => and_congr_right fun _ => ?_
  constructor
  · intro h V hV
    obtain ⟨V', hV'⟩ := ly F F' (algebraMap F F') V
    have h_le_hyp_14246 : ∀ a, b a ≤ 1 → algebraMap Ω F' a ∈ V' := fun a ha => by
      rw [IsScalarTower.algebraMap_apply Ω F F', hV']; exact hV a ha
    obtain ⟨i, a', ha', e⟩ := h V' h_le_hyp_14246
    have hsi : s i ^ n ≠ 0 := by
      intro h0
      apply hσ
      apply (algebraMap F F').injective
      rw [map_zero, e, Function.comp_apply, ← map_pow, h0, map_zero, mul_zero, smul_zero]
    have hc' : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
    have prop_fld_290 : algebraMap Ω F' c ≠ 0 := (map_ne_zero _).2 hc
    have h_step_hyp_42928 : algebraMap F F' (s i) ^ n ≠ 0 := by rw [← map_pow]; exact (map_ne_zero _).2 hsi
    refine ⟨i, σ / (algebraMap Ω F c * s i ^ n), ?_, ?_⟩
    · rw [← hV']
      have matrix_linear_eq_lem_13958 : algebraMap F F' (σ / (algebraMap Ω F c * s i ^ n)) = a' := by
        rw [map_div₀, e, map_mul, map_pow, ← IsScalarTower.algebraMap_apply, Algebra.smul_def,
          Function.comp_apply]
        field_simp
      rw [matrix_linear_eq_lem_13958]; exact ha'
    · rw [Algebra.smul_def]
      field_simp
  · intro h V' hV'
    have hW : ∀ a, b a ≤ 1 → algebraMap Ω F a ∈ V'.comap (algebraMap F F') := fun a ha => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hV' a ha
    obtain ⟨i, a, ha, e⟩ := h _ hW
    refine ⟨i, algebraMap F F' a, ha, ?_⟩
    rw [e, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
    rfl

theorem finrank_eq_lem_284 (k : ArtinGaloisNs206) {R : Type} [CommRing R] (D : SchemesCurvesNs8 Ω F) (D' : SchemesCurvesNs8 Ω F')
    (hD : ∀ Q, D' Q = Q.matrix_linear_ne_zero_lem_412 F * D (Q.IsPolynomialRingsLePred F)) (g : Place Ω F → R) :
    D'.sum (fun Q n => (n : R) * g (Q.IsPolynomialRingsLePred F)) = (finrank F F' : R) * D.sum (fun P n => (n : R) * g P) := by
  choose S hS hsum using fun P : Place Ω F => k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_6272 Ω F F' P
  have hsub : D'.support ⊆ D.support.biUnion S := by
    intro Q hQ
    rw [Finsupp.mem_support_iff, hD] at hQ
    rw [Finset.mem_biUnion]
    exact ⟨Q.IsPolynomialRingsLePred F, Finsupp.mem_support_iff.2 fun h => hQ (by rw [h, mul_zero]), (hS _ Q).1 rfl⟩
  rw [Finsupp.sum_of_support_subset D' hsub _ (fun _ _ => by simp), Finset.sum_biUnion]
  · rw [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    have e : ∀ Q ∈ S P, (D' Q : R) * g (Q.IsPolynomialRingsLePred F) = (Q.matrix_linear_ne_zero_lem_412 F : R) * ((D P : R) * g P) := by
      intro Q hQ
      have hb := (hS P Q).2 hQ
      rw [hD, hb]
      push_cast
      ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, ← Nat.cast_sum, hsum P]
  · intro P _ P' _ coeff_ne_zero_of_val_lem
    exact Finset.disjoint_left.2 fun Q h1 h2 => coeff_ne_zero_of_val_lem (((hS P Q).2 h1).symm.trans ((hS P' Q).2 h2))

theorem finrank_eq_lem_220 (k : ArtinGaloisNs206) (lin_indep_exists_lem : ConvexMeasureNs1988) (ly : ArtinGaloisStruct468) (ht : CoreArithmeticValuesNs L t) {κ : Type} [Fintype κ] {s : ι → F}
    {s' : κ → F} (hs : s ≠ 0) (hs' : s' ≠ 0) {σ : F} (hσ : σ ≠ 0) :
    abelian_heights_le_lem_14 L t (algebraMap F F' ∘ s') (algebraMap F F' ∘ s) (algebraMap F F' σ) = finrank F F' * abelian_heights_le_lem_14 L t s' s σ := by
  have h1 : (polynomial_rings_eq_lem_776 Ω (algebraMap F F' ∘ s) (algebraMap F F' σ)).sum
      (fun Q n => (n : ℝ) * affineHeight L (algebraMap F F' ∘ s') t Q) =
      (finrank F F' : ℝ) * (polynomial_rings_eq_lem_776 Ω s σ).sum (fun P n => (n : ℝ) * affineHeight L s' t P) := by
    rw [← finrank_eq_lem_284 k (polynomial_rings_eq_lem_776 Ω s σ) (polynomial_rings_eq_lem_776 Ω (algebraMap F F' ∘ s) (algebraMap F F' σ)) (artin_galois_eq_lem_2012 k lin_indep_exists_lem ht hs hσ)
      (affineHeight L s' t)]
    exact Finsupp.sum_congr fun Q _ => by simp only [artin_galois_eq_lem_9786 k lin_indep_exists_lem ht hs' Q]
  have h2 : (matrix_eq_of_mvpoly_poly_lem_14 Ω (algebraMap F F' ∘ s')).deg_ne_lem = finrank F F' * (matrix_eq_of_mvpoly_poly_lem_14 Ω s').deg_ne_lem := by
    have := finrank_eq_lem_284 k (R := ℤ) (matrix_eq_of_mvpoly_poly_lem_14 Ω s') (matrix_eq_of_mvpoly_poly_lem_14 Ω (algebraMap F F' ∘ s')) (artin_galois_eq_lem_1494 k lin_indep_exists_lem ht hs') fun _ => 1
    simpa [SchemesCurvesNs8.deg_ne_lem] using this
  have h3 : submoduleDef_186 (fun b : ArtinGaloisDefsNs6 L t => IsAbsExistsPred84 (algebraMap F F' ∘ s) 1 b.1) (algebraMap F F' σ) =
      submoduleDef_186 (fun b : ArtinGaloisDefsNs6 L t => IsAbsExistsPred84 s 1 b.1) σ := by
    unfold submoduleDef_186
    congr 1
    funext b
    exact congrArg matrixLinearDef_900 (artin_galois_eq_lem_7796 ly 1 b.1 hσ)
  unfold abelian_heights_le_lem_14
  rw [h1, h2, h3]
  push_cast
  ring

end h_step_hyp_7910

theorem artin_galois_eq_lem_8686 : IsArtinGaloisEqPred1388 := by
  intro k lin_indep_exists_lem ly L Ω F _ _ _ _ _ _ t ht F' _ _ _ j y hy
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  letI : Algebra F F' := j.toRingHom.toAlgebra
  haveI : IsScalarTower Ω F F' := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  have hnc : ∀ c : Ω, y ≠ algebraMap Ω F c := fun c h => hy (by rw [h]; exact isAlgebraic_algebraMap c)
  have h_step_hyp_14948 : ∀ c : Ω, j y ≠ algebraMap Ω F' c := fun c h =>
    hnc c (j.toRingHom.injective (h.trans (j.commutes c).symm))
  haveI hfy : FiniteDimensional Ω⟮y⟯ F := (hC.artinGaloisDef_748 Ω F y hnc).1
  haveI hfy' : FiniteDimensional Ω⟮j y⟯ F' := (hC.artinGaloisDef_748 Ω F' (j y) h_step_hyp_14948).1
  haveI : FiniteDimensional F F' := by
    have hle : Ω⟮j y⟯ ≤ j.fieldRange := IntermediateField.adjoin_simple_le_iff.2 (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
    let B := Module.finBasis Ω⟮j y⟯ F'
    refine ⟨⟨Finset.univ.image B, eq_top_iff.2 fun v _ => ?_⟩⟩
    rw [← B.sum_repr v]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨f, hf⟩ := AlgHom.mem_fieldRange.1 (hle (B.repr v i).2)
    have e : (B.repr v i) • B i = f • B i := by
      rw [Algebra.smul_def, Algebra.smul_def, IntermediateField.algebraMap_apply, ← hf]
      rfl
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  refine ⟨finrank F F', Module.finrank_pos, ?_, fun ι _ s hs => ⟨fun Q => ⟨Q.IsPolynomialRingsLePred F, artin_galois_eq_lem_9786 k lin_indep_exists_lem ht hs Q⟩,
    fun κ _ s' σ hs' hσ => finrank_eq_lem_220 k lin_indep_exists_lem ly ht hs hs' hσ⟩⟩
  letI : Algebra Ω⟮y⟯ F' := ((algebraMap F F').comp (algebraMap Ω⟮y⟯ F)).toAlgebra
  haveI : IsScalarTower Ω⟮y⟯ F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have mvpoly_poly_coeff_eq_lem_106 : Ω⟮y⟯.map j = Ω⟮j y⟯ := by rw [IntermediateField.adjoin_map, Set.image_singleton]
  let i : Ω⟮y⟯ ≃+* Ω⟮j y⟯ :=
    ((IntermediateField.equivMap Ω⟮y⟯ j).trans (IntermediateField.equivOfEq mvpoly_poly_coeff_eq_lem_106)).toRingEquiv
  have e1 : finrank Ω⟮y⟯ F' = finrank Ω⟮j y⟯ F' :=
    Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl F') (by ext x; rfl)
  rw [← e1, ← Module.finrank_mul_finrank (F := Ω⟮y⟯) (K := F) (A := F'), mul_comm]

end Arithmetic2.Parshin.Inter
