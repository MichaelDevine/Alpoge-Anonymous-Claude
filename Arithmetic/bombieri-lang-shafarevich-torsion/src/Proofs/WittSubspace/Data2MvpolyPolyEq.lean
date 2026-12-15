import Proofs.WittSubspace.Data2Log42

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
open NumberField Module MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm

variable {F : Type} [Field F] [NumberField F]

private theorem mvpoly_poly_eq_lem_864 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (c : R) (v : Fin 2 → R) : eval (c • v) G = c ^ q * eval v G := by
  simp only [eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, e i = q := by
    rw [← Finsupp.degree_eq_sum]
    by_contra coeff_ne_zero_of_val_lem
    exact (mem_support_iff.mp he) (hG.coeff_eq_zero coeff_ne_zero_of_val_lem)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

private theorem witt_subspace_ne_zero_of_mvpoly_poly_lem_2 {R : Type} [CommRing R] [IsDomain R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {a b a₁ b₁ : R} (hb₁ : b₁ ≠ 0) (hab : a₁ * b = b₁ * a) (core_arithmetic_eq_lem_15176 : eval ![a, b] G ≠ 0) :
    eval ![a₁, b₁] G ≠ 0 := by
  intro h0
  have abelianHeightsDef_556 : b • ![a₁, b₁] = b₁ • ![a, b] := by
    simp only [Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    rw [mul_comm b a₁, hab, mul_comm b b₁]
  have h1 : eval (b • ![a₁, b₁]) G = eval (b₁ • ![a, b]) G := by rw [abelianHeightsDef_556]
  rw [mvpoly_poly_eq_lem_864 hG, mvpoly_poly_eq_lem_864 hG, h0, mul_zero] at h1
  exact mul_ne_zero (pow_ne_zero _ hb₁) core_arithmetic_eq_lem_15176 h1.symm

private theorem log_le_of_inf_place_lem_30 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (hx : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    logHeightFinrankDef_2 x ≤ Real.log B := by
  unfold logHeightFinrankDef_2
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB ?_)
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
  have := hx (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

private theorem log_exp_le_lem_150 {x : 𝓞 F} {H : ℝ} (hH : 0 ≤ H) (hx : house (x : F) ≤ Real.exp H) : logHeightFinrankDef_2 x ≤ H := by
  unfold logHeightFinrankDef_2
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp H) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (Real.one_le_exp hH) hx)
    _ = H := Real.log_exp H

theorem witt_subspace_prop_lem_522 (hB : WittSubspaceNs840) (hC : FinrankLogStruct8) (hSC : Arithmetic2.WittSubspaceNs82.CombinatoricsGraphNs912)
    (hSA : Arithmetic2.WittSubspaceNs82.PolynomialRingsNs1438) (hSK : Arithmetic2.WittSubspaceNs82.MvpolyPolyLogStruct8) (hV : Arithmetic2.WittSubspaceNs82.PolynomialRingsNs354)
    (hR : Arithmetic2.WittSubspaceNs82.PolynomialRingsNs380) (hTS : Arithmetic2.WittSubspaceNs82.AbelianHeightsNs418)
    (h_step_hyp_36386 : Arithmetic2.WittSubspaceNs82.MvpolyPolyStruct32) : MvpolyPolyInfPlaceStruct2 := by
  intro F _ _ q G H a b hG hH hcoeff hb core_arithmetic_eq_lem_15176 hL
  obtain ⟨-, hμ, -, -, -⟩ := hC F
  obtain ⟨a₁, b₁, hb₁, hab, h_step_hyp_14294, hnorm⟩ := hB F a b hb
  set h := AbcStatement.ht ((a : F) / b)
  set μ := finrankExpDef_4 F
  set L := Real.log (2 * (finrank ℚ F + q + 1))
  have h_ne_zero_hyp_1506 : G ≠ 0 := by rintro rfl; simp at core_arithmetic_eq_lem_15176
  have h_lt_hyp_1674 : 0 < μ := by linarith
  have h_log_eq_hyp_6 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_eq_hyp_1946 : Real.log 2 ≤ Real.log μ := Real.log_le_log (by norm_num) hμ
  have h_le_hyp_4022 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := by linarith
  have h_log_le_hyp_1030 : Real.log (3 * μ * Real.exp h) = logDef_42 F + h := by
    rw [Real.log_mul (by positivity) (Real.exp_pos h).ne', Real.log_exp]; rfl
  have hB1 : 1 ≤ 3 * μ * Real.exp h := by nlinarith [Real.one_le_exp infPlaceFinPlaceDiscrDef]
  have h_step_hyp_61000 : ∀ w : InfinitePlace F, h + Real.log μ ≤ Real.log (max (w (a₁ : F)) (w (b₁ : F))) := by
    intro w
    calc h + Real.log μ = Real.log (μ * Real.exp h) := by
          rw [Real.log_mul h_lt_hyp_1674.ne' (Real.exp_pos h).ne', Real.log_exp]; ring
      _ ≤ _ := Real.log_le_log (by positivity) (h_step_hyp_14294 w).1
  obtain ⟨j, hj, h_sum_le_hyp_66, hwx⟩ := hSC F q G h_ne_zero_hyp_1506 hG a₁ b₁ _ h_step_hyp_61000
  obtain ⟨-, h_step_hyp_42384, h_step_hyp_32660, -, -⟩ := hSA (𝓞 F) (j : 𝓞 F) G
  have zmodDef_48 : eval ![a₁ + j * b₁, b₁] (mvpolyPolyMvpolyDef_28 j G) = eval ![a₁, b₁] G := h_step_hyp_42384 a₁ b₁
  have hv₁ : eval ![a₁, b₁] G ≠ 0 := witt_subspace_ne_zero_of_mvpoly_poly_lem_2 hG hb₁ hab core_arithmetic_eq_lem_15176
  have hxc : ((a₁ + j * b₁ : 𝓞 F) : F) = (a₁ : F) + j * b₁ := by push_cast; rfl
  have h_mem_hyp_2074 : Ideal.span {a₁ + (j : 𝓞 F) * b₁, b₁} = Ideal.span {a₁, b₁} :=
    Ideal.span_pair_add_mul_right a₁ b₁ _
  have h_lt_hyp_1456 : ((j : ℝ) + 1) ≤ finrank ℚ F + q + 1 := by exact_mod_cast Nat.succ_le_succ hj
  have h_lt_hyp_842 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_hyp_4094 : ∀ i, logHeightFinrankDef_2 (G.coeff i) ≤ H := fun i => log_exp_le_lem_150 hH (hcoeff i)
  have h_step_hyp_47216 : ∀ c : 𝓞 F, (∀ w : InfinitePlace F, w (c : F) ≤ 3 * μ * Real.exp h) → logHeightFinrankDef_2 c ≤ h + logDef_42 F :=
    fun c hc => (log_le_of_inf_place_lem_30 hB1 hc).trans h_log_le_hyp_1030.le |>.trans (by linarith)
  have ha₁ : logHeightFinrankDef_2 a₁ ≤ h + logDef_42 F := h_step_hyp_47216 a₁ fun w => (le_max_left _ _).trans (h_step_hyp_14294 w).2
  have h_le_hyp_10634 : logHeightFinrankDef_2 b₁ ≤ h + logDef_42 F := h_step_hyp_47216 b₁ fun w => (le_max_right _ _).trans (h_step_hyp_14294 w).2
  refine ⟨j, a₁ + j * b₁, b₁, hj, by linear_combination hab, hb₁, ?_, ?_, ?_, ?_, h_le_hyp_10634, ?_, ?_, ?_, ?_⟩
  · show Arithmetic2.WittSubspaceNs82.coeffSumDef_4 (Arithmetic2.WittSubspaceNs82.wittSubspaceDef_454 (j : 𝓞 F) G) 0 1 ≠ 0
    rw [h_step_hyp_32660]
    exact h_sum_le_hyp_66
  · rw [zmodDef_48]; exact hv₁
  · intro w
    have h1 := hwx w
    rw [← hxc] at h1
    have h2 : h - L ≤ Real.log (w ((a₁ + j * b₁ : 𝓞 F) : F)) := by linarith
    refine ⟨?_, h2⟩
    by_contra hlt
    have := Real.log_nonpos (apply_nonneg w _) (le_of_lt (not_le.mp hlt))
    linarith
  · have hx : ∀ w : InfinitePlace F, w ((a₁ + j * b₁ : 𝓞 F) : F) ≤ ((j : ℝ) + 1) * (3 * μ * Real.exp h) := by
      intro w
      have hA := (le_max_left _ _).trans (h_step_hyp_14294 w).2
      have h_step_hyp_18248 := (le_max_right _ _).trans (h_step_hyp_14294 w).2
      rw [hxc, ← InfinitePlace.norm_embedding_eq w, map_add, map_mul, map_natCast]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq]
      nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    refine (log_le_of_inf_place_lem_30 (one_le_mul_of_one_le_of_one_le hj1 hB1) hx).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), h_log_le_hyp_1030]
    linarith [Real.log_le_log (by positivity) h_lt_hyp_1456]
  · rw [h_mem_hyp_2074]; exact hnorm
  · rw [zmodDef_48]
    refine (hV F q G H a₁ b₁ hG hH h_step_hyp_4094).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    nlinarith [max_le ha₁ h_le_hyp_10634]
  · have h_integral_hyp_2 := hR F q (Arithmetic2.WittSubspaceNs82.wittSubspaceDef_454 (j : 𝓞 F) G) _ _ hb₁
      (show Arithmetic2.WittSubspaceNs82.coeffSumDef_4 _ _ _ ≠ 0 by rw [h_step_hyp_42384]; exact hv₁)
    rw [h_step_hyp_36386, hTS F q G a b a₁ b₁ hG hb hb₁ hab, h_mem_hyp_2074] at h_integral_hyp_2
    rw [div_le_iff₀ h_lt_hyp_842]
    have : IsMvpolyPolyPrimeSpectrumLtPred q G a b = Arithmetic2.WittSubspaceNs82.IsPrimeSpectrumIdealNormIdealLtPred10 q G a b := rfl
    rw [this]
    exact h_integral_hyp_2.trans (by linarith)
  · intro i
    refine (hSK F q G H j hG hH h_step_hyp_4094 i).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    have := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left h_lt_hyp_1456 (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
