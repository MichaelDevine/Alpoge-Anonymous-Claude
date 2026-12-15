module
public import Proofs.ArtinGalois.ArtinGaloisNs2802CoreArithmetic646
public import Proofs.WittSubspace.PolynomialRingsNs1850Card66

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2802
open NumberField MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Height

private theorem mvpoly_poly_fin_place_le_lem {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (k : ℕ) :
    w (k : F) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    exact (w.add_le _ _).trans (max_le ih (by simp))

private theorem witt_subspace_le_lem_296 {F κ : Type} [Fintype κ] (f : F → ℝ) (g : ℕ) (t : κ → F) :
    1 ≤ IsSumProdLtPred f g t :=
  Finset.one_le_prod₀ fun _ _ => one_le_pow₀ (le_max_left _ _)

private theorem log_sum_eq_lem_26 {F κ : Type} [Fintype κ] (f : F → ℝ) (hf : ∀ x, 0 ≤ f x) (g : ℕ) (t : κ → F) :
    Real.log (IsSumProdLtPred f g t) = g * ∑ q, Real.posLog (f (t q)) := by
  unfold IsSumProdLtPred
  rw [Real.log_prod fun q _ => (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne', Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Real.log_pow, Real.posLog_eq_log_max_one (hf _)]

private theorem fin_place_ne_zero_lem_12 {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi coeff_ne_zero_of_val_lem))

theorem log_sum_le_of_prime_lem_58 {G : ℕ → ℕ} (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G) {F : Type} [Field F] [NumberField F] {κ : Type}
    [Fintype κ] (t : κ → F) (g m d N A : ℕ) (n : Fin N → ℕ)
    (ht : ∀ q, ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Bounded2 g μ ∧ aeval (fun _ => t q) μ = 0)
    (hm : 2 ≤ m) (hκ : Fintype.card κ ≤ m) (hg : g ≤ m) (hd : d ≤ m) (hN : N ≤ m) (hn : ∀ j, 0 < n j ∧ n j ≤ m)
    (hA : 1 ≤ A ∧ A ≤ (2 ^ (m + 2) * m ^ 2) ^ m) :
    (∀ v : InfinitePlace F, 1 ≤ (A : ℝ) * IsSumProdLtPred (fun x => v x) g t ^ d) ∧
    (∀ w : FinitePlace F, 1 ≤ ((∏ j, (w (n j : F))⁻¹) * IsSumProdLtPred (fun x => w x) g t) ^ d) ∧
    (Function.mulSupport fun w : FinitePlace F =>
      ((∏ j, (w (n j : F))⁻¹) * IsSumProdLtPred (fun x => w x) g t) ^ d).Finite ∧
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((A : ℝ) * IsSumProdLtPred (fun x => v x) g t ^ d) +
      ∑ᶠ w : FinitePlace F, Real.log (((∏ j, (w (n j : F))⁻¹) * IsSumProdLtPred (fun x => w x) g t) ^ d) ≤
      G^[20] (m + finrank ℚ F) := by
  classical
  have hw0 : ∀ (w : FinitePlace F) (x : F), 0 ≤ w x := fun w x => w.1.nonneg x
  have abs_sum_le_lem_246 : ∀ (v : InfinitePlace F) (x : F), 0 ≤ v x := fun v x => v.1.nonneg x
  have core_arithmetic_le_lem_1142 : ∀ j, (n j : F) ≠ 0 := fun j => Nat.cast_ne_zero.2 (hn j).1.ne'
  obtain ⟨T, hT⟩ := fin_place_ne_zero_lem_12 (Sum.elim (fun j => (n j : F)) t)
  have hwn : ∀ w ∉ T, ∀ j, w (n j : F) = 1 := fun w hw j => hT w hw (Sum.inl j) (core_arithmetic_le_lem_1142 j)
  have hwt : ∀ w ∉ T, ∀ q, max 1 (w (t q)) = 1 := by
    intro w hw q
    by_cases h : t q = 0
    · simp [h]
    · rw [show w (t q) = 1 from hT w hw (Sum.inr q) h, max_self]
  have hinv : ∀ (w : FinitePlace F) j, 1 ≤ (w (n j : F))⁻¹ := fun w j =>
    (one_le_inv₀ (FinitePlace.pos_iff.2 (core_arithmetic_le_lem_1142 j))).2 (mvpoly_poly_fin_place_le_lem w _)
  have hK1 : ∀ w : FinitePlace F, 1 ≤ (∏ j, (w (n j : F))⁻¹) * IsSumProdLtPred (fun x => w x) g t := fun w =>
    one_le_mul_of_one_le_of_one_le (Finset.one_le_prod₀ fun j _ => hinv w j) (witt_subspace_le_lem_296 _ _ _)
  have h_abs_le_hyp_20 : ∀ w ∉ T, (∏ j, (w (n j : F))⁻¹) * IsSumProdLtPred (fun x => w x) g t = 1 := fun w hw => by
    simp [IsSumProdLtPred, hwn w hw, hwt w hw]
  refine ⟨fun v => one_le_mul_of_one_le_of_one_le (by exact_mod_cast hA.1) (one_le_pow₀ (witt_subspace_le_lem_296 _ _ _)),
    fun w => one_le_pow₀ (hK1 w), ?_, ?_⟩
  · refine T.finite_toSet.subset fun w hw => ?_
    by_contra h_mem_hyp_3222
    exact hw (by simp only [h_abs_le_hyp_20 w h_mem_hyp_3222, one_pow])
  have toT : ∀ φ : FinitePlace F → ℝ, (∀ w ∉ T, φ w = 0) → ∑ᶠ w, φ w = ∑ w ∈ T, φ w := fun φ h =>
    finsum_eq_sum_of_support_subset φ fun w hw => by
      by_contra h_mem_hyp_3222
      exact hw (h w h_mem_hyp_3222)
  have h_le_hyp_15198 : ∀ f : F → ℝ, 0 < IsSumProdLtPred f g t := fun f => lt_of_lt_of_le one_pos (witt_subspace_le_lem_296 _ _ _)
  have matrix_linear_eq_lem_8968 : ∀ w ∉ T, ∀ q, Real.posLog (w (t q)) = 0 := fun w hw q => by
    rw [Real.posLog_eq_log_max_one (hw0 w _), hwt w hw q, Real.log_one]
  have h_step_hyp_59410 : ∀ v : InfinitePlace F, Real.log ((A : ℝ) * IsSumProdLtPred (fun x => v x) g t ^ d) =
      Real.log A + d * (g * ∑ q, Real.posLog (v (t q))) := fun v => by
    rw [Real.log_mul (Nat.cast_pos.2 (by omega)).ne' (pow_pos (h_le_hyp_15198 _) _).ne', Real.log_pow,
      log_sum_eq_lem_26 (fun x => v x) (fun x => abs_sum_le_lem_246 v x)]
  have h_step_hyp_42226 : ∀ w : FinitePlace F, Real.log (((∏ j, (w (n j : F))⁻¹) * IsSumProdLtPred (fun x => w x) g t) ^ d) =
      d * (∑ j, Real.log (w (n j : F))⁻¹ + g * ∑ q, Real.posLog (w (t q))) := fun w => by
    rw [Real.log_pow, Real.log_mul (lt_of_lt_of_le one_pos (Finset.one_le_prod₀ fun j _ => hinv w j)).ne'
      (h_le_hyp_15198 _).ne', Real.log_prod fun j _ => (inv_pos.2 (FinitePlace.pos_iff.2 (core_arithmetic_le_lem_1142 j))).ne',
      log_sum_eq_lem_26 (fun x => w x) (fun x => hw0 w x)]
  rw [finsum_congr h_step_hyp_42226, Finset.sum_congr rfl fun v _ => by rw [h_step_hyp_59410 v]]
  rw [toT _ fun w hw => by simp [hwn w hw, matrix_linear_eq_lem_8968 w hw]]
  have hq : ∀ q, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v (t q)) + ∑ w ∈ T, Real.posLog (w (t q)) ≤
      2 * (g + 1) * finrank ℚ F := fun q => by
    obtain ⟨μ, hμ, hb, hr⟩ := ht q
    have h := Corollaries.GeneratedCotangent.PolynomialRingsNs1850.log_height_finrank_le_of_mvpoly_poly_lem_6 μ hμ hb (t q) hr
    rwa [NumberField.logHeight₁_eq, toT _ fun w hw => matrix_linear_eq_lem_8968 w hw q] at h
  have hj : ∀ j, ∑ w ∈ T, Real.log (w (n j : F))⁻¹ = finrank ℚ F * Real.log (n j) := fun j => by
    have h_mem_hyp_3100 : (1 : ℝ) ≤ n j := by exact_mod_cast (hn j).1
    have h1 := NumberField.logHeight₁_eq ((n j : F)⁻¹)
    rw [Height.logHeight₁_inv, NumberField.logHeight₁_eq] at h1
    have e1 : ∀ v : InfinitePlace F, Real.posLog (v (n j : F)) = Real.log (n j) := fun v => by
      rw [InfinitePlace.map_natCast, Real.posLog_eq_log_max_one (by positivity), max_eq_right h_mem_hyp_3100]
    have e2 : ∀ v : InfinitePlace F, Real.posLog (v (n j : F)⁻¹) = 0 := fun v => by
      rw [map_inv₀, InfinitePlace.map_natCast, Real.posLog_eq_log_max_one (by positivity),
        max_eq_left (inv_le_one_of_one_le₀ h_mem_hyp_3100), Real.log_one]
    have matrix_linear_eq_lem_9940 : ∀ w : FinitePlace F, Real.posLog (w (n j : F)) = 0 := fun w => by
      rw [Real.posLog_eq_log_max_one (hw0 w _), max_eq_left (mvpoly_poly_fin_place_le_lem w _), Real.log_one]
    have matrix_linear_eq_lem_662 : ∀ w : FinitePlace F, Real.posLog (w (n j : F)⁻¹) = Real.log (w (n j : F))⁻¹ := fun w => by
      rw [map_inv₀, Real.posLog_eq_log_max_one (inv_nonneg.2 (hw0 w _)), max_eq_right (hinv w j)]
    simp only [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, mul_zero, Finset.sum_const_zero, finsum_zero, add_zero, zero_add] at h1
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at h1
    rw [← toT _ fun w hw => by rw [hwn w hw j, inv_one, Real.log_one]]
    exact h1.symm
  have s1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log A + d * (g * ∑ q, Real.posLog (v (t q)))) =
      finrank ℚ F * Real.log A + d * g * ∑ q, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v (t q)) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun v _ => by ring
  have s2 : ∑ w ∈ T, (d : ℝ) * (∑ j, Real.log (w (n j : F))⁻¹ + g * ∑ q, Real.posLog (w (t q))) =
      d * ∑ j, ∑ w ∈ T, Real.log (w (n j : F))⁻¹ + d * g * ∑ q, ∑ w ∈ T, Real.posLog (w (t q)) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun w _ => by ring
  rw [s1, s2, Finset.sum_congr rfl fun j _ => hj j]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have matrix_linear_eq_zero_lem_508 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hD0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hgm : (g : ℝ) ≤ m := by exact_mod_cast hg
  have hdm : (d : ℝ) ≤ m := by exact_mod_cast hd
  have h_card_le_hyp_188 : (Fintype.card κ : ℝ) ≤ m := by exact_mod_cast hκ
  have h_eq_hyp_1912 : (N : ℝ) ≤ m := by exact_mod_cast hN
  have hsq : ∑ q, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v (t q)) +
      ∑ q, ∑ w ∈ T, Real.posLog (w (t q)) ≤ m * (2 * (m + 1) * finrank ℚ F) := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun q _ => hq q).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    gcongr
  have h_log_le_hyp_546 : Real.log m ≤ m := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hsn : ∑ j, (finrank ℚ F : ℝ) * Real.log (n j) ≤ m * (finrank ℚ F * m) := by
    refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (?_ : Real.log (n j) ≤ m) hD0).trans ?_
    · have h1 : (0 : ℝ) < n j := Nat.cast_pos.2 (hn j).1
      have h2 : (n j : ℝ) ≤ m := by exact_mod_cast (hn j).2
      exact (Real.log_le_log h1 h2).trans h_log_le_hyp_546
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      gcongr
  have h_log_le_hyp_1004 : Real.log A ≤ m * (3 * m + 2) := by
    have h1 : (0 : ℝ) < A := Nat.cast_pos.2 (by omega)
    have h2 : (A : ℝ) ≤ ((2 : ℝ) ^ (m + 2) * (m : ℝ) ^ 2) ^ m := by exact_mod_cast hA.2
    have hm1 : (0 : ℝ) < m := by linarith
    refine (Real.log_le_log h1 h2).trans ?_
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 (by linarith : (0 : ℝ) ≤ m + 2)]
  have matrix_linear_eq_lem_5466 : (0 : ℝ) ≤ d * g := by positivity
  have hbound : (finrank ℚ F : ℝ) * Real.log A + d * g * ∑ q, ∑ v : InfinitePlace F, (v.mult : ℝ) *
      Real.posLog (v (t q)) + (d * ∑ j, (finrank ℚ F : ℝ) * Real.log (n j) +
      d * g * ∑ q, ∑ w ∈ T, Real.posLog (w (t q))) ≤ finrank ℚ F * (5 * (m + 2) ^ 4) := by
    have a1 := mul_le_mul_of_nonneg_left h_log_le_hyp_1004 hD0
    have a2 : (d : ℝ) * g * (∑ q, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v (t q)) +
        ∑ q, ∑ w ∈ T, Real.posLog (w (t q))) ≤ m * m * (m * (2 * (m + 1) * finrank ℚ F)) :=
      (mul_le_mul_of_nonneg_left hsq matrix_linear_eq_lem_5466).trans (by gcongr)
    have a3 : (d : ℝ) * ∑ j, (finrank ℚ F : ℝ) * Real.log (n j) ≤ m * (m * (finrank ℚ F * m)) :=
      (mul_le_mul_of_nonneg_left hsn (Nat.cast_nonneg _)).trans (by gcongr)
    have polynomial_rings_le_lem_1128 : m * (3 * m + 2) + m * m * (m * (2 * (m + 1))) + m * (m * m) ≤ 5 * ((m : ℝ) + 2) ^ 4 := by
      nlinarith [pow_nonneg hm0 2, pow_nonneg hm0 3, pow_nonneg hm0 4]
    have polynomial_rings_le_lem_1056 := mul_le_mul_of_nonneg_left polynomial_rings_le_lem_1128 hD0
    nlinarith [a1, a2, a3, polynomial_rings_le_lem_1056]
  refine hbound.trans ?_
  have hD : 1 ≤ finrank ℚ F := Module.finrank_pos
  have log_height_abs_le_lem : finrank ℚ F * (5 * (m + 2) ^ 4) ≤ G^[20] (m + finrank ℚ F) := by
    set D := finrank ℚ F
    have e : (D + (m + 2)) ^ 5 = 5 * D * (m + 2) ^ 4 + (D ^ 5 + 5 * D ^ 4 * (m + 2) + 10 * D ^ 3 * (m + 2) ^ 2 +
        10 * D ^ 2 * (m + 2) ^ 3 + (m + 2) ^ 5) := by ring
    have coreArithmeticDef_2274 : id ≤ G := fun b => (show b ≤ (b + 2) ^ (b + 2) from
      (Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)
    calc D * (5 * (m + 2) ^ 4) = 5 * D * (m + 2) ^ 4 := by ring
      _ ≤ (D + (m + 2)) ^ 5 := by rw [e]; exact Nat.le_add_right _ _
      _ = (m + D + 2) ^ 5 := by ring
      _ ≤ (m + D + 2) ^ (m + D + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (m + D) := hG.2 (m + D)
      _ ≤ G^[20] (m + D) := by
        rw [show 20 = 19 + 1 from rfl, Function.iterate_succ_apply]
        exact Function.id_le_iterate_of_id_le coreArithmeticDef_2274 19 (G (m + D))
  exact_mod_cast log_height_abs_le_lem

end Corollaries.LogCotangent.ArtinGaloisNs2802
