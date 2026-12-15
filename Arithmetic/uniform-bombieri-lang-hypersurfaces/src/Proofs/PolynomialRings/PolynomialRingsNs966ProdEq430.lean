import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
import Proofs.PolynomialRings.PolynomialRingsNs966ConvexMeasureNs2086

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966

open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs1136

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem prod_eq_lem_430 (d : Fin n → Derivation ℚ K K) (u : Fin n → K) :
    matrixLinearDef_1496 d u = matrix_linear_eq_lem_128 d u * ∏ k, (u k)⁻¹ := by
  unfold matrixLinearDef_1496 matrix_linear_eq_lem_128
  rw [← Matrix.det_transpose (Matrix.of fun i j => d j (u i)), ← Matrix.det_diagonal,
    ← Matrix.det_mul]
  congr 1
  ext a k
  simp [Matrix.mul_diagonal, div_eq_mul_inv]

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {ι : Type} (O : ValuationSubring K) (t : ι → K) (hO : SchemesCurvesSchemeNs O t)
    (p : MvPolynomial ι ℚ) : aeval t p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_ratCast]; exact hO.1 a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hO.2 j)

omit [CharZero K] in
theorem polynomial_rings_mem_of_mvpoly_poly_lem_162 {ι : Type} (O : ValuationSubring K) (t : ι → K) (hO : ∀ j, t j ∈ O)
    (p : MvPolynomial ι ℤ) : aeval t p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast]; exact intCast_mem O a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hO j)

theorem deriv_sum_eq_of_mvpoly_poly_lem_2 (D : Fin n → Derivation ℚ K K) (t : Fin n → K) (h : IsPolynomialRingsEqPred858 D t)
    (i : Fin n) (p : MvPolynomial (Fin n) ℚ) : D i (aeval t p) = aeval t (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, pderiv_C, map_zero]; exact (D i).map_algebraMap a
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, aeval_X, h i j, Derivation.leibniz, pderiv_X]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

theorem mvpoly_poly_deriv_eq_lem_40 (q : MvPolynomial (Fin n) ℚ) (hq : Prime q) :
    ∃ i, pderiv i q ≠ 0 ∧ degreeOf i q ≠ 0 := by
  have IsPolyCoeffNatDegLePred6 : q.totalDegree ≠ 0 := by
    intro h0
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    apply hq.not_isUnit
    have hc : q.coeff 0 ≠ 0 := by
      intro hc; rw [hc, map_zero] at h0; exact hq.ne_zero h0
    rw [h0]
    exact (isUnit_iff_ne_zero.mpr hc).map C
  obtain ⟨m, hm, i, hi⟩ : ∃ m ∈ q.support, ∃ x, m x ≠ 0 := by
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    exact IsPolyCoeffNatDegLePred6 ((totalDegree_eq_zero_iff _ q).mpr coeff_ne_zero_of_val_lem)
  refine ⟨i, ?_, ?_⟩
  · intro h0
    have h1 : (pderiv i q).coeff (m - Finsupp.single i 1) = 0 := by rw [h0]; simp
    rw [coeff_pderiv,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact (mem_support_iff.mp hm) h
    · exact absurd h (by positivity)
  · rw [← mem_vars_iff_degreeOf_ne_zero, mem_vars_iff_mem_support]
    exact ⟨m, hm, Finsupp.mem_support_iff.mpr hi⟩

omit [CharZero K] in
theorem det_card_mem_of_submodule_matrix_lem (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K) (h : ∀ a b, M a b ∈ O) :
    M.det ∈ O := by
  rw [Matrix.det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem O _) (prod_mem fun k _ => h _ _)

theorem polynomial_rings_mem_lem_528 (h_le_hyp_11758 : PolynomialRingsStruct372) (O : ValuationSubring K) (z : Fin n → K)
    (D : Fin n → Derivation ℚ K K) (i : Fin n) (hz : IsTranscendenceBasis ℚ z)
    (hD : IsPolynomialRingsEqPred858 D z) (ha : IsMvpolyPolyEqPred2 O z i) (u : Fin n → K) : z i * matrixLinearDef_1496 D u ∈ O := by
  have hb := fun x => h_le_hyp_11758 K O n z D i hz hD ha x
  unfold matrixLinearDef_1496
  set M := Matrix.of fun a k => D a (u k) / u k with hM
  have diff_det_eq_of_matrix_lem_6 : z i * M.det = (M.updateRow i (z i • M i)).det := by
    rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  rw [diff_det_eq_of_matrix_lem_6]
  apply det_card_mem_of_submodule_matrix_lem
  intro a k
  by_cases hai : a = i
  · subst hai
    have h1 := (hb (u k)).1.1
    rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc] at h1
    simpa [hM] using (O.valuation_le_one_iff _).mp h1
  · rw [Matrix.updateRow_ne hai]
    exact (O.valuation_le_one_iff _).mp ((hb (u k)).2 a hai).1

theorem matrixDef_10 (hF : MatrixLinearNs2156) (D : Fin n → Derivation ℚ K K) (z : Fin n → K)
    (hj : matrix_linear_eq_lem_128 D z ≠ 0) : AlgebraicIndependent ℚ z ∧ ∃ D' : Fin n → Derivation ℚ K K,
      IsPolynomialRingsEqPred858 D' z ∧ ∀ u, matrixLinearDef_1496 D u = matrixLinearDef_1496 D' u * matrix_linear_eq_lem_128 D z := by
  obtain ⟨h1, D', h2, h3⟩ := (hF K n D z).2 hj
  refine ⟨h1, D', h2, fun u => ?_⟩
  rw [prod_eq_lem_430, prod_eq_lem_430, h3]
  ring

theorem artin_galois_prop_of_inj_lem_22 (τ z : Fin n → K) (hB : IsTranscendenceBasis ℚ τ) (hz : AlgebraicIndependent ℚ z) :
    IsTranscendenceBasis ℚ z :=
  hz.isTranscendenceBasis_of_trdeg_le_of_finite hB.cardinalMk_eq_trdeg.ge

theorem polynomial_rings_prop_of_mvpoly_poly_lem_530 (O : ValuationSubring K) (τ : Fin n → K) (q : MvPolynomial (Fin n) ℚ)
    (i : Fin n) (h_ideal_mem_hyp_54 : degreeOf i q ≠ 0) (hC : SchemesCurvesSchemeNs O τ)
    (hlt : O.valuation (aeval τ q) < 1)
    (hu : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q ∣ c → O.valuation (aeval τ c) = 1) :
    IsMvpolyPolyEqPred2 O (Function.update τ i (aeval τ q)) i := by
  set z := Function.update τ i (aeval τ q) with h_step_hyp_5108
  have h_mem_hyp_2126 : ∀ j, z j ∈ O := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa [z] using artin_galois_mem_of_mvpoly_poly_lem_90 O τ hC q
    · simpa [z, hj] using hC.2 j
  have hzi : z i = aeval τ q := by simp [z]
  intro h
  refine ⟨⟨hC.1, h_mem_hyp_2126⟩, by rw [hzi]; exact hlt, fun c _ hc => ?_⟩
  set b := c.modMonomial (Finsupp.single i 1) with h_step_hyp_54758
  set a := c.divMonomial (Finsupp.single i 1) with h_step_hyp_44200
  have hcab : c = X i * a + b := (divMonomial_add_modMonomial_single c i).symm
  have polynomial_rings_eq_lem_496 : b ≠ 0 := fun h0 => hc (X_dvd_iff_modMonomial_eq_zero.mpr h0)
  have matrix_linear_eq_lem_7622 : ∀ m ∈ b.support, m i = 0 := by
    intro m hm
    by_contra hmi
    apply mem_support_iff.mp hm
    exact coeff_modMonomial_of_le c (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hmi))
  have hbz : aeval z b = aeval τ (map (algebraMap ℤ ℚ) b) := by
    rw [aeval_map_algebraMap, aeval_def, aeval_def]
    apply eval₂_congr
    intro j m hj hm
    have hji : j ≠ i := by
      rintro rfl
      exact (Finsupp.mem_support_iff.mp hj) (matrix_linear_eq_lem_7622 m (mem_support_iff.mpr hm))
    simp [z, hji]
  have h_dvd_hyp_104 : ¬ q ∣ map (algebraMap ℤ ℚ) b := by
    rintro ⟨r, hr⟩
    have hbq : map (algebraMap ℤ ℚ) b ≠ 0 := by
      intro h0
      apply polynomial_rings_eq_lem_496
      exact map_injective _ (algebraMap ℤ ℚ).injective_int (h0.trans (map_zero _).symm)
    have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hbq hr
    have polynomial_rings_eq_lem_1442 : q ≠ 0 := by rintro rfl; rw [zero_mul] at hr; exact hbq hr
    have h1 := degreeOf_mul_eq (n := i) polynomial_rings_eq_lem_1442 hr0
    rw [← hr] at h1
    have h2 : degreeOf i (map (algebraMap ℤ ℚ) b) = 0 := by
      rw [degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
      exact (matrix_linear_eq_lem_7622 m (support_map_subset _ _ hm)).le
    omega
  have hvb : O.valuation (aeval z b) = 1 := by rw [hbz]; exact hu _ h_dvd_hyp_104
  have hva : O.valuation (aeval z (X i * a)) < 1 := by
    rw [map_mul, aeval_X, map_mul]
    have polynomial_rings_lt_lem_106 := (O.valuation_le_one_iff _).mpr (polynomial_rings_mem_of_mvpoly_poly_lem_162 O z h_mem_hyp_2126 a)
    calc _ ≤ O.valuation (z i) * 1 := mul_le_mul' le_rfl polynomial_rings_lt_lem_106
      _ < 1 := by rw [mul_one, hzi]; exact hlt
  rw [hcab, map_add, Valuation.map_add_eq_of_lt_right _ (by rw [hvb]; exact hva)]
  exact hvb

end PolynomialRingsNs1136

theorem PolynomialRingsNs1136 : IsPolynomialRingsEqPred324 := by
  intro hAD h_le_hyp_11758 hF d X O
  have hτ : AlgebraicIndependent ℚ X.τ := X.basis.1
  have h_sum_hyp_218 : IsPolynomialRingsEqPred858 (⇑X.D) X.τ := X.dual
  constructor
  · intro q hq hC hlt hu
    obtain ⟨i, hpi, hdi⟩ := PolynomialRingsNs1136.mvpoly_poly_deriv_eq_lem_40 q hq
    set z := Function.update X.τ i (aeval X.τ q) with h_step_hyp_5108
    have h_step_hyp_5298 : matrix_linear_eq_lem_128 (⇑X.D) z = aeval X.τ (pderiv i q) := by
      rw [(hF X.K X.n X.D X.τ).1 h_sum_hyp_218 i _, PolynomialRingsNs1136.deriv_sum_eq_of_mvpoly_poly_lem_2 _ _ h_sum_hyp_218]
    have h_step_hyp_47934 : matrix_linear_eq_lem_128 (⇑X.D) z ≠ 0 := by
      rw [h_step_hyp_5298]; intro h0; exact hpi (hτ (h0.trans (map_zero _).symm))
    obtain ⟨hzi, D', hD', hrel⟩ := PolynomialRingsNs1136.matrixDef_10 hF _ z h_step_hyp_47934
    have val_prod_le_lem_4 := PolynomialRingsNs1136.artin_galois_prop_of_inj_lem_22 X.τ z X.basis hzi
    have h_step_hyp_58906 := PolynomialRingsNs1136.polynomial_rings_prop_of_mvpoly_poly_lem_530 O X.τ q i hdi hC hlt hu
    have h_step_hyp_57614 : z i = aeval X.τ q := by simp [z]
    have h_step_hyp_21172 : z i ≠ 0 := by
      rw [h_step_hyp_57614]; intro h0; exact hq.ne_zero (hτ (h0.trans (map_zero _).symm))
    refine ⟨hAD X.K O X.n z i h_step_hyp_21172 h_step_hyp_58906, fun u => ?_⟩
    have hmem := PolynomialRingsNs1136.polynomial_rings_mem_lem_528 h_le_hyp_11758 O z D' i val_prod_le_lem_4 hD' h_step_hyp_58906 u
    rw [hrel u, h_step_hyp_5298, ← h_step_hyp_57614, ← mul_assoc]
    exact mul_mem hmem (PolynomialRingsNs1136.artin_galois_mem_of_mvpoly_poly_lem_90 O X.τ hC _)
  · intro l hl
    set z := Function.update X.τ l (X.τ l)⁻¹ with h_step_hyp_5108
    have h_step_hyp_40974 : X.τ l ≠ 0 := hτ.ne_zero l
    have h_log_height_finrank_le_hyp : z l = (X.τ l)⁻¹ := by simp [z]
    have h_step_hyp_5298 : matrix_linear_eq_lem_128 (⇑X.D) z = -(z l) ^ 2 := by
      rw [(hF X.K X.n X.D X.τ).1 h_sum_hyp_218 l _, Derivation.leibniz_inv, h_sum_hyp_218 l l, h_log_height_finrank_le_hyp]
      simp
    have h_step_hyp_21172 : z l ≠ 0 := by rw [h_log_height_finrank_le_hyp]; exact inv_ne_zero h_step_hyp_40974
    have h_step_hyp_47934 : matrix_linear_eq_lem_128 (⇑X.D) z ≠ 0 := by rw [h_step_hyp_5298]; simp [h_step_hyp_21172]
    obtain ⟨hzi, D', hD', hrel⟩ := PolynomialRingsNs1136.matrixDef_10 hF _ z h_step_hyp_47934
    have val_prod_le_lem_4 := PolynomialRingsNs1136.artin_galois_prop_of_inj_lem_22 X.τ z X.basis hzi
    refine ⟨hAD X.K O X.n z l h_step_hyp_21172 hl, fun u => ?_⟩
    have hmem := PolynomialRingsNs1136.polynomial_rings_mem_lem_528 h_le_hyp_11758 O z D' l val_prod_le_lem_4 hD' hl u
    have h_mem_hyp_2126 : z l ∈ O := (hl 0).1.2 l
    rw [hrel u, h_step_hyp_5298]
    have he : matrixLinearDef_1496 (fun a => D' a) u * -z l ^ 2 = (z l * matrixLinearDef_1496 D' u) * (-(z l)) := by
      ring
    rw [he]
    exact mul_mem hmem (O.neg_mem _ h_mem_hyp_2126)

end Arithmetic2.MilnorWood.PolynomialRingsNs966
