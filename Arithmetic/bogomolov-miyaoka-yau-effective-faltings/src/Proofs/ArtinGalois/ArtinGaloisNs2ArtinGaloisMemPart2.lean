import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical

namespace ArtinGaloisNs1370

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem artin_galois_mem_lem_110 (k : ArtinGaloisNs206) [MatrixLinearNs232 Ω F] (hB : CoreArithmeticValuesNs L t) (hg : 2 ≤ genus Ω F) {X : Frame Ω F}
    {b : ArtinGaloisDefsNs6 L t} {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} (hM : IsModel X b.1 M) {m : ℕ} (hm : 1 ≤ m) {q : F}
    (hq : q ∈ X.R m 0) (h1 : ∀ i, M.val_le_lem_110 X m i q ≤ 1) (β : S.CoreArithmeticNs3758) : q * M.gen X β ^ m ∈ M.CoreArithmeticNs16 β := by
  obtain ⟨-, h_step_hyp_30152, hgen, -, -⟩ := k.form.forms L Ω F t hB hg X b S M hM
  have zmodDef_48 : ∀ i, M.v i (M.gen X β / X.D (M.z i) ^ (-1 : ℤ)) = 1 → M.v i (q * M.gen X β ^ m) ≤ 1 := by
    intro i hi
    have hD : X.D (M.z i) ≠ 0 := by
      intro h0
      rw [h0] at hi
      simp at hi
    have e : q * M.gen X β ^ m = q / X.D (M.z i) ^ (m : ℤ) * (M.gen X β / X.D (M.z i) ^ (-1 : ℤ)) ^ m := by
      rw [zpow_neg_one, zpow_natCast]
      field_simp
      ring
    rw [e, map_mul, map_pow, hi, one_pow, mul_one]
    exact h1 i
  refine ⟨fun x hx => ?_, zmodDef_48 _ (hgen β).1, zmodDef_48 _ (hgen β).2.1⟩
  have h_ideal_hyp_46 : x.suppSumProdDef (-(m * X.K x)) q := by
    have := (k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2362 Ω F _ q).1 hq x
    simpa [Frame.R] using this
  have hgx : x.suppSumProdDef (m * X.K x) (M.gen X β ^ m) := by
    by_cases h0 : M.gen X β = 0
    · exact Or.inl (by simp [h0, show m ≠ 0 by omega])
    · exact Or.inr (by rw [x.artin_galois_eq_lem_18 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308 h0, h_step_hyp_30152 β x hx])
  simpa using x.matrix_linear_le_lem_176 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308 h_ideal_hyp_46 hgx

theorem artin_galois_le_lem_3240 (k : ArtinGaloisNs206) (abs_exists_lem_148 : MatrixLinearStruct228) (hca : ArtinGaloisNs974) [MatrixLinearNs232 Ω F] (hB : CoreArithmeticValuesNs L t) (hg : 2 ≤ genus Ω F)
    {X : Frame Ω F} {l : Finset F} {IsCoreArithmeticLePred110 : ℕ} (hcan : SchemesCurvesNs732 L t X l IsCoreArithmeticLePred110) (hl : l.Nonempty) (b : ArtinGaloisDefsNs6 L t)
    {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} (hP : CoreArithmeticStruct400 X b.1 M ∅) {n : ℕ} (hn : 1 ≤ n) {v : F}
    (core_arithmetic_eq_lem_15176 : v ∈ X.R ((3 * n : ℕ) : ℤ) 0) :
    IsAbsExistsPred84 (fun q : l => q.1) n b.1 v ≤ (max 1 (b.1 t))⁻¹ ^ (IsCoreArithmeticLePred110 * n) * IsAbsExistsPred188 X ((3 * n : ℕ) : ℤ) b.1 v := by
  have hM := hP.model
  obtain ⟨-, -, -, core_arithmetic_mem_lem_832, -⟩ := k.form.forms L Ω F t hB hg X b S M hM
  have h_exp_le_hyp_16 := core_arithmetic_mem_lem_832 ((3 * n : ℕ) : ℤ) (by omega) v core_arithmetic_eq_lem_15176
  set t0 : Ω := if 1 < b.1 t then t else 1 with matrix_linear_exists_lem_1318
  have h_step_hyp_33484 : b.1 t0 = max 1 (b.1 t) := by
    by_cases h : 1 < b.1 t
    · simp [matrix_linear_exists_lem_1318, h, h.le]
    · simp [matrix_linear_exists_lem_1318, h, not_lt.1 h]
  have h_ne_zero_hyp_792 : t0 ≠ 0 := by
    intro h0
    have := h_step_hyp_33484
    rw [h0, map_zero] at this
    exact absurd this.symm (ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _)))
  have h_step_hyp_17612 : ∀ V : ValuationSubring F, MatrixLinearNs622 b.1 V →
      max 1 (V.valuation (algebraMap Ω F t)) = V.valuation (algebraMap Ω F t0) := by
    intro V hV
    by_cases h : 1 < b.1 t
    · have htne : t ≠ 0 := by
        rintro rfl
        simp at h
      have hinv : algebraMap Ω F t⁻¹ ∈ V := hV _ (by rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ h).le)
      rw [← V.valuation_le_one_iff, map_inv₀, map_inv₀] at hinv
      have h1 : 1 ≤ V.valuation (algebraMap Ω F t) := by
        have coeff_ne_zero_of_val_lem : V.valuation (algebraMap Ω F t) ≠ 0 := by simp [htne]
        exact (inv_le_one₀ (zero_lt_iff.2 coeff_ne_zero_of_val_lem)).1 hinv
      simp [matrix_linear_exists_lem_1318, h, h1]
    · have ht : algebraMap Ω F t ∈ V := hV _ (not_lt.1 h)
      rw [← V.valuation_le_one_iff] at ht
      simp [matrix_linear_exists_lem_1318, h, ht]
  have key : ∀ c : Ω, c ≠ 0 → IsAbsExistsPred188 X ((3 * n : ℕ) : ℤ) b.1 v ≤ b.1 c * max 1 (b.1 t) ^ (IsCoreArithmeticLePred110 * n) →
      IsAbsExistsPred84 (fun q : l => q.1) n b.1 v ≤ b.1 c := by
    intro c hc hle
    apply csInf_le (OrderBot.bddBelow _)
    refine ⟨c, hc, rfl, fun V hV => ?_⟩
    obtain ⟨β, hβ⟩ := abs_exists_lem_148.centre L Ω F t hB X b S M hM.pre V hV
    have h_step_hyp_29766 := hca L Ω F t hB hg X l IsCoreArithmeticLePred110 hcan b S M ∅ hP β V hβ
    obtain ⟨q, h_step_hyp_20832, hqs⟩ := l.exists_mem_eq_sup hl V.valuation
    rw [h_step_hyp_17612 V hV, hqs] at h_step_hyp_29766
    have h_val_hyp_246 : V.valuation (algebraMap Ω F t0) ≠ 0 := by simp [h_ne_zero_hyp_792]
    have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul] at h_step_hyp_29766
      exact pow_ne_zero _ h_val_hyp_246 h_step_hyp_29766.symm
    have hg0 : M.gen X β ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_pow (by norm_num), mul_zero] at h_step_hyp_29766
      exact pow_ne_zero _ h_val_hyp_246 h_step_hyp_29766.symm
    set c1 : Ω := c * t0 ^ (IsCoreArithmeticLePred110 * n) with hc1
    have h_le_hyp_7092 : c1 ≠ 0 := mul_ne_zero hc (pow_ne_zero _ h_ne_zero_hyp_792)
    have hw : (c1⁻¹ • v) * M.gen X β ^ (3 * n) ∈ M.CoreArithmeticNs16 β := by
      refine artin_galois_mem_lem_110 k hB hg hM (by omega) ((X.R _ 0).smul_mem _ core_arithmetic_eq_lem_15176) (fun i => ?_) β
      simp only [ComplexAnalyticNs64.val_le_lem_110, smul_div_assoc]
      rw [hM.toCoreArithmeticNs1792.core_arithmetic_le_lem_834, map_inv₀]
      have h1 : M.val_le_lem_110 X ((3 * n : ℕ) : ℤ) i v ≤ b.1 c1 := by
        rw [hc1, map_mul, map_pow, h_step_hyp_33484]
        exact (h_exp_le_hyp_16 ▸ Finset.le_sup (f := fun i => M.val_le_lem_110 X ((3 * n : ℕ) : ℤ) i v) (Finset.mem_univ i)).trans hle
      have hb1 : b.1 c1 ≠ 0 := by simp [h_le_hyp_7092]
      calc (b.1 c1)⁻¹ * M.v i (v / X.D (M.z i) ^ ((3 * n : ℕ) : ℤ)) ≤ (b.1 c1)⁻¹ * b.1 c1 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := inv_mul_cancel₀ hb1
    refine ⟨⟨q, h_step_hyp_20832⟩, v / (algebraMap Ω F c * q ^ n), ?_, ?_⟩
    · have ha : v / (algebraMap Ω F c * q ^ n) = ((c1⁻¹ • v) * M.gen X β ^ (3 * n)) *
          (algebraMap Ω F t0 ^ (IsCoreArithmeticLePred110 * n) / (q * M.gen X β ^ 3) ^ n) := by
        have : algebraMap Ω F t0 ≠ 0 := by simp [h_ne_zero_hyp_792]
        have : algebraMap Ω F c ≠ 0 := by simp [hc]
        rw [hc1, Algebra.smul_def, map_inv₀, map_mul, map_pow]
        field_simp
        ring
      rw [ha]
      refine V.mul_mem _ _ (hβ _ hw) ?_
      rw [← V.valuation_le_one_iff, map_div₀, map_pow, map_pow, map_mul, map_pow, h_step_hyp_29766, pow_mul]
      exact (div_self (pow_ne_zero _ (pow_ne_zero _ h_val_hyp_246))).le
    · have : algebraMap Ω F c ≠ 0 := by simp [hc]
      rw [Algebra.smul_def]
      field_simp
  by_cases h0 : IsAbsExistsPred188 X ((3 * n : ℕ) : ℤ) b.1 v = 0
  · rw [h0, mul_zero]
    obtain ⟨c, hc0, hc1⟩ := b.witt_subspace_exists_of_log_prime_lem
    by_contra hpos
    rw [not_le] at hpos
    obtain ⟨N, hN⟩ := b.core_arithmetic_lt_lem_4 hpos hc1
    have := key (c ^ N) (pow_ne_zero _ hc0) (by rw [h0]; positivity)
    exact lt_irrefl _ (this.trans_lt hN)
  · have coeff_ne_zero_of_val_lem : (Finset.univ : Finset S.ι).Nonempty := by
      by_contra coeff_ne_zero_of_val_lem
      rw [Finset.not_nonempty_iff_eq_empty] at coeff_ne_zero_of_val_lem
      exact h0 (by rw [h_exp_le_hyp_16, coeff_ne_zero_of_val_lem, Finset.sup_empty]; rfl)
    obtain ⟨i, -, hi⟩ := Finset.univ.exists_mem_eq_sup coeff_ne_zero_of_val_lem fun i => M.val_le_lem_110 X ((3 * n : ℕ) : ℤ) i v
    obtain ⟨c0, hc0⟩ := hM.group i (v / X.D (M.z i) ^ ((3 * n : ℕ) : ℤ))
    have h_le_hyp_13052 : IsAbsExistsPred188 X ((3 * n : ℕ) : ℤ) b.1 v = b.1 c0 := by rw [h_exp_le_hyp_16, hi, ComplexAnalyticNs64.val_le_lem_110, hc0]
    have h_le_hyp_9722 : c0 ≠ 0 := by
      rintro rfl
      exact h0 (by rw [h_le_hyp_13052, map_zero])
    have hT : max 1 (b.1 t) ^ (IsCoreArithmeticLePred110 * n) ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _)))
    have := key (c0 / t0 ^ (IsCoreArithmeticLePred110 * n)) (div_ne_zero h_le_hyp_9722 (pow_ne_zero _ h_ne_zero_hyp_792)) (by
      rw [map_div₀, map_pow, h_step_hyp_33484, div_mul_cancel₀ _ hT, h_le_hyp_13052])
    rw [map_div₀, map_pow, h_step_hyp_33484] at this
    rw [h_le_hyp_13052, inv_pow, mul_comm]
    exact this


theorem artin_galois_le_lem_2704 {matrixLinearDef_800 la Q c a g IsCoreArithmeticLePred110 : ℝ} (h : ∀ n : ℕ, 1 ≤ n →
    la + (3 * n) * (3 * n - 1) / 2 * matrixLinearDef_800 + (3 * n * a + 1 - g) * (IsCoreArithmeticLePred110 * n) ≤ n ^ 2 / 2 * Q + c * (n + 1)) :
    9 * matrixLinearDef_800 + 6 * IsCoreArithmeticLePred110 * a ≤ Q := by
  by_contra hlt
  rw [not_le] at hlt
  set δ := 9 * matrixLinearDef_800 + 6 * IsCoreArithmeticLePred110 * a - Q with hδ
  have prop_fld_1244 : 0 < δ := by linarith
  set R := 4 * |c| + 2 * |la| + 3 * |matrixLinearDef_800| + 2 * |(1 - g) * IsCoreArithmeticLePred110| with hR
  obtain ⟨N, hN⟩ := exists_nat_gt (R / δ)
  have h1 := h (N + 1) (by omega)
  push_cast at h1
  set x : ℝ := N + 1 with hx
  have hx1 : 1 ≤ x := by simp [hx]
  have hxR : R < x * δ := by
    rw [div_lt_iff₀ prop_fld_1244] at hN
    nlinarith
  have key : x ^ 2 * δ ≤ 2 * c * (x + 1) - 2 * la + 3 * x * matrixLinearDef_800 - 2 * ((1 - g) * IsCoreArithmeticLePred110) * x := by
    rw [hδ]; nlinarith
  have hb : 2 * c * (x + 1) - 2 * la + 3 * x * matrixLinearDef_800 - 2 * ((1 - g) * IsCoreArithmeticLePred110) * x ≤ x * R := by
    have e1 : c * (x + 1) ≤ |c| * (2 * x) := by
      have := le_abs_self c
      have := abs_nonneg c
      nlinarith
    have e2 : -la ≤ |la| * x := by
      have := neg_abs_le la
      have := abs_nonneg la
      nlinarith
    have matrix_linear_eq_lem_9940 : x * matrixLinearDef_800 ≤ x * |matrixLinearDef_800| := mul_le_mul_of_nonneg_left (le_abs_self matrixLinearDef_800) (by linarith)
    have matrix_linear_eq_lem_662 : -(((1 - g) * IsCoreArithmeticLePred110) * x) ≤ |(1 - g) * IsCoreArithmeticLePred110| * x := by
      have := neg_abs_le ((1 - g) * IsCoreArithmeticLePred110)
      nlinarith
    rw [hR]; nlinarith
  nlinarith


theorem artin_galois_eq_lem_7884 (abs_exists_lem_148 : MatrixLinearStruct228) (hB : CoreArithmeticValuesNs L t) (mvpolyPolySumDef_62 : ArtinGaloisStruct332 L t) (j : ℕ) :
    ConvexMeasureNs18 (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 ((max 1 (b.1 t))⁻¹ ^ j)) ∧
      integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 ((max 1 (b.1 t))⁻¹ ^ j)) = j := by
  obtain ⟨hS, hM, -⟩ := abs_exists_lem_148.val_fld_4148 L Ω t hB
  have e : (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 ((max 1 (b.1 t))⁻¹ ^ j)) = (-(j : ℝ)) • fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (max 1 (b.1 t)) := by
    funext b
    simp only [card_eq_lem_550, log_le_lem_40, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  refine ⟨?_, by rw [mvpolyPolySumDef_62.val_fld_2324.smul _ _ hS, hM]; ring⟩
  exact mvpolyPolySumDef_62.map₂ (fun x _ => -(j : ℝ) * x) _ _ (by simp) hS hS

theorem artin_galois_prop_lem_1338 (mvpolyPolySumDef_62 : ArtinGaloisStruct332 L t) {V : Type} [AddCommGroup V] [Module Ω V] (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) :
    submoduleDef_78 ν (⊥ : Submodule Ω V) = 0 := by
  have h : ∀ (r : ℕ) (e : Fin r → V), r = 0 → ∀ w : V → ℝ≥0, convex_measure_eq_lem_7024 Ω w e = 1 := by
    rintro r e rfl w
    simp [convex_measure_eq_lem_7024]
  have h0 : (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) (ArtinGaloisStruct12 (⊥ : Submodule Ω V)))) = 0 := by
    funext b
    rw [h _ _ (finrank_bot Ω V), matrix_linear_eq_zero_lem_146]
    rfl
  rw [submoduleDef_78, h0, mvpolyPolySumDef_62.val_fld_2324.mvpoly_poly_eq_lem_20]

end ArtinGaloisNs1370

open ArtinGaloisNs1370 in
theorem artin_galois_eq_lem_3336 : IsArtinGaloisEqPred2066 := by
  intro k abs_exists_lem_148 hca h_eq_hyp_8302 h_step_hyp_47198 h_deg_eq_hyp_4 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE K _ _ _ _ hx B hI C hCX
  set s : E.l → F := fun q => q.1 with hs
  obtain ⟨⟨hs0, h_step_hyp_8682⟩, -⟩ := h_step_hyp_47198 L Ω F t hB hg ρ r E η ξ hE
  have h_step_hyp_30900 : matrix_eq_of_mvpoly_poly_lem_14 Ω s = (3 : ℤ) • E.X.K := h_step_hyp_8682
  have h_step_hyp_52472 := hI.polynomial_rings_mem_of_has_deriv_deriv_lem F E.X.x rfl E.l s hs0
  obtain ⟨hff, h_le_hyp_8228⟩ := (h_deg_eq_hyp_4 L Ω F t hB hg ρ r E η ξ hE K hx B hI).2
  have h_deg_hyp_8 := k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2456 Ω F E.X
  set D : ℝ := (finrank Ω⟮E.X.x⟯ F : ℝ)
  set MatrixLinearNs766 := IsSubmoduleIffPred (algebraMap F K ∘ s) with h_step_hyp_61424
  have hsym := hI.symm (convex_measure_eq_lem_120 K t) MatrixLinearNs766
  have prop_fld_2202 : D * B (artinGaloisDef_1328 t K E) (artinGaloisDef_1328 t K E) = (D * B MatrixLinearNs766 MatrixLinearNs766 - 2 * E.k * (D * B (convex_measure_eq_lem_120 K t) MatrixLinearNs766)) / 9 := by
    simp only [artinGaloisDef_1328, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, Rat.smul_def] at h_le_hyp_8228 ⊢
    rw [← h_step_hyp_61424] at h_le_hyp_8228 ⊢
    rw [hsym] at *
    push_cast at h_le_hyp_8228 ⊢
    rw [hff] at h_le_hyp_8228 ⊢
    ring
  have hfX : D * B (convex_measure_eq_lem_120 K t) MatrixLinearNs766 = 3 * (2 * genus Ω F - 2) := by
    simp only [artinGaloisDef_1328, map_smul, map_sub, Rat.smul_def] at h_le_hyp_8228
    rw [← h_step_hyp_61424, hff] at h_le_hyp_8228
    push_cast at h_le_hyp_8228
    linarith
  have hK : (E.X.K.deg_ne_lem : ℝ) = 2 * genus Ω F - 2 := by exact_mod_cast h_deg_hyp_8
  have IsPolyCoeffNatDegLePred6 : 0 < (matrix_eq_of_mvpoly_poly_lem_14 Ω s).deg_ne_lem := by
    rw [h_step_hyp_30900, SchemesCurvesNs8.matrix_linear_le_lem_708, h_deg_hyp_8]
    have : (2 : ℤ) ≤ genus Ω F := by exact_mod_cast hg
    nlinarith
  obtain ⟨c, hc⟩ := h_step_hyp_52472.volume IsPolyCoeffNatDegLePred6
  rw [prop_fld_2202, hfX]
  suffices h : 9 * C.matrixLinearDef_800 + 6 * E.k * (2 * genus Ω F - 2) ≤ D * B MatrixLinearNs766 MatrixLinearNs766 by linarith
  refine artin_galois_le_lem_2704 (la := C.la) (c := c) (g := genus Ω F) fun n hn => ?_
  obtain ⟨h_mem_hyp_3046, hvol⟩ := hc n
  set m : ℤ := ((3 * n : ℕ) : ℤ) with hm
  have matrix_linear_eq_zero_lem_508 : (2 : ℤ) ≤ m := by omega
  have h_eq_hyp_3360 := (k.val_fld_3044 L Ω F t hB hg C).2.2 m matrix_linear_eq_zero_lem_508
  have h_eq_hyp_4256 := (k.combinatoricsGraphDef_454 L Ω F t hB hg C m matrix_linear_eq_zero_lem_508).1
  simp only [hCX] at h_eq_hyp_3360 h_eq_hyp_4256
  have hW : matrixDef_200 Ω (n • matrix_eq_of_mvpoly_poly_lem_14 Ω s) = E.X.R m 0 := by
    rw [h_step_hyp_30900, Frame.R, add_zero, ← natCast_zsmul, smul_smul]
    congr 1
    rw [hm]
    push_cast
    ring_nf
  have hdim := k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_3828 Ω F (m • E.X.K) (by
    rw [SchemesCurvesNs8.matrix_linear_le_lem_708, h_deg_hyp_8]
    have : (2 : ℤ) ≤ genus Ω F := by exact_mod_cast hg
    nlinarith)
  rw [SchemesCurvesNs8.matrix_linear_le_lem_708, h_deg_hyp_8, ← add_zero (m • E.X.K), ← Frame.R] at hdim
  have hd : (finrank Ω (E.X.R m 0) : ℝ) = 3 * n * (2 * genus Ω F - 2) + 1 - genus Ω F := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hdim
    push_cast at this
    rw [this, hm]
    push_cast
    ring
  have mvpolyPolySumDef_62 := k.artin_galois_eq_lem_4804 hB
  obtain ⟨h_step_hyp_52034, h_eq_hyp_8354⟩ := artin_galois_eq_lem_7884 abs_exists_lem_148 hB mvpolyPolySumDef_62 (E.k * n)
  have hl : E.l.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h =>
    hs0 (funext fun q => absurd q.2 (by simp [h]))
  have hml := (k.val_fld_1726.degree L Ω t hB F F F).map_le (C.ν m) (fun b => IsAbsExistsPred84 s n b.1) LinearMap.id
    (E.X.R m 0) (fun b => (max 1 (b.1 t))⁻¹ ^ (E.k * n)) h_eq_hyp_4256 (by rw [Submodule.map_id, ← hW]; exact h_mem_hyp_3046)
    (fun b => pow_pos (inv_pos.2 (lt_of_lt_of_le one_pos (le_max_left _ _))) _) h_step_hyp_52034 (fun b v core_arithmetic_eq_lem_15176 => by
      obtain ⟨S, M, hP⟩ := (h_eq_hyp_8302 L Ω F t hB hg ρ r E η ξ hE).1 b
      have := artin_galois_le_lem_3240 k abs_exists_lem_148 hca hB hg hE.can hl b hP hn core_arithmetic_eq_lem_15176
      show IsAbsExistsPred84 s n b.1 v ≤ _ * IsAbsExistsPred188 C.X m b.1 v
      rw [hCX]
      exact this)
  rw [Submodule.map_id, LinearMap.ker_id, inf_bot_eq, artin_galois_prop_lem_1338 mvpolyPolySumDef_62, h_eq_hyp_8354, h_eq_hyp_3360, hd] at hml
  rw [hW] at hvol
  have matrix_eq_lem_588 : (m : ℝ) = 3 * n := by rw [hm]; push_cast; ring
  rw [matrix_eq_lem_588] at hml
  push_cast at hml hvol ⊢
  linarith

end Arithmetic2.Parshin.ArtinGaloisNs2
