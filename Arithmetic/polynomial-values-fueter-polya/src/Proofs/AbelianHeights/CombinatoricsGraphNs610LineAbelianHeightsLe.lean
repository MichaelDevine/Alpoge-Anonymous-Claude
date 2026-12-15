module
public import Proofs.AbelianHeights.CombinatoricsGraphNs610DataMvpolyPolyNat
public import Proofs.AbelianHeights.AbelianHeightsNs152AbelianHeightsEq
public import Proofs.WittSubspace.AbelianHeightsNs152Iff328
public import Proofs.WittSubspace.AbelianHeightsNs152FinPlaceIdeal
public import Proofs.CoreArithmetic.AbelianHeightsNs152CoreArithmeticEq
public import Proofs.AbelianHeights.AbelianHeightsNs152PrimeSpectrumMem

@[expose] public section

noncomputable section
namespace Corollaries.CombinatoricsGraphNs610
open NumberField Height Real Module Polynomial IsDedekindDomain Arithmetic2.V.EffectiveForm Arithmetic2.AbelianHeightsRootsNs Arithmetic2.AbelianHeightsNs152
  Corollaries.Curves

namespace AbelianHeightsLineNs

section h_step_hyp_43856
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem abelian_heights_le_lem_1140 {c : F} (h : valPrimeSpectrumDef_6 v c = 0) : v.valuation F c ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  have h0 : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have hl : WithZero.log (v.valuation F c) = 0 := by simp only [valPrimeSpectrumDef_6] at h; omega
  rw [← WithZero.exp_log h0, hl, WithZero.exp_zero]

theorem val_eq_lem_288 {c : F} (hc : c ≠ 0) (h : valPrimeSpectrumDef_6 v c = 0) : v.valuation F c = 1 := by
  have h0 : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have hl : WithZero.log (v.valuation F c) = 0 := by simp only [valPrimeSpectrumDef_6] at h; omega
  rw [← WithZero.exp_log h0, hl, WithZero.exp_zero]

theorem val_ne_zero_lem_110 {c : F} (h : v.valuation F c = 1) : valPrimeSpectrumDef_6 v c = 0 := by
  simp [valPrimeSpectrumDef_6, h]

theorem val_ne_zero_lem_34 {c : F} (hc : c ≠ 0) (h : v.valuation F c < 1) : 0 < valPrimeSpectrumDef_6 v c := by
  have h0 : v.valuation F c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  simp only [valPrimeSpectrumDef_6]; omega

theorem val_le_lem_130 (m : ℤ) : v.valuation F (m : F) ≤ 1 := by
  simpa using v.valuation_le_one (K := F) (m : 𝓞 F)

theorem polynomial_rings_le_of_coeff_lem_2 {q : F[X]} (hq : ∀ i, v.valuation F (q.coeff i) ≤ 1) {s : F}
    (hs : v.valuation F s ≤ 1) : v.valuation F (q.eval s) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hq i) (pow_le_one' hs i)

theorem val_le_of_coeff_lem_2 {q : F[X]} (hq : ∀ i, v.valuation F (q.coeff i) ≤ 1) {s a : F}
    (hs : v.valuation F s ≤ 1) (ha : v.valuation F a ≤ 1) :
    v.valuation F (q.eval s - q.eval a) ≤ v.valuation F (s - a) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  have hg : v.valuation F (∑ j ∈ Finset.range i, s ^ j * a ^ (i - 1 - j)) ≤ 1 :=
    Valuation.map_sum_le _ fun j _ => by
      rw [map_mul, map_pow, map_pow]
      exact mul_le_one' (pow_le_one' hs j) (pow_le_one' ha _)
  simpa using mul_le_mul' (hq i) (mul_le_mul' hg (le_refl (v.valuation F (s - a))))

theorem core_arithmetic_eq_lem_17072 {q : F[X]} (hq : ∀ i, v.valuation F (q.coeff i) ≤ 1) {s a w : F} (m : ℤ)
    (hs : v.valuation F s ≤ 1) (ha : v.valuation F a ≤ 1) (hw : v.valuation F w ≤ 1)
    (hqa : v.valuation F (q.eval a) = 1) (heq : m * (s - a) * w = q.eval s) :
    v.valuation F (s - a) = 1 := by
  have hsa : v.valuation F (s - a) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hs ha)
  refine le_antisymm hsa (not_lt.1 fun hlt => ?_)
  have h1 : v.valuation F (q.eval s - q.eval a) < 1 := (val_le_of_coeff_lem_2 v hq hs ha).trans_lt hlt
  have h2 : v.valuation F (q.eval s) = 1 := by
    have := Valuation.map_add_eq_of_lt_left (v.valuation F) (x := q.eval a) (y := q.eval s - q.eval a)
      (by rw [hqa]; exact h1)
    rwa [add_sub_cancel, hqa] at this
  have h3 : v.valuation F (m * (s - a) * w) < 1 := by
    rw [map_mul, map_mul]
    calc _ ≤ 1 * v.valuation F (s - a) * 1 :=
          mul_le_mul' (mul_le_mul' (val_le_lem_130 v m) le_rfl) hw
      _ < 1 := by simpa using hlt
  rw [heq, h2] at h3
  exact lt_irrefl _ h3

theorem abelian_heights_prop_of_coeff_val_lem {p r : F[X]} {α β s : F} (m : ℤ)
    (hp : ∀ i, v.valuation F (p.coeff i) ≤ 1) (hr : ∀ i, v.valuation F (r.coeff i) ≤ 1)
    (hα : v.valuation F α ≤ 1) (hβ : v.valuation F β ≤ 1) (hαβ : v.valuation F (α - β) = 1)
    (hpα : v.valuation F (p.eval α) = 1) (h_prime_eq_hyp_6 : v.valuation F (p.eval β) = 1)
    (hsα : s ≠ α) (h_supp_hyp_2 : s ≠ β) (heq : m * (s - α) * (s - β) * r.eval s = p.eval s)
    (h_step_hyp_35970 : valPrimeSpectrumDef_6 v ((s - α) / (s - β)) ≠ 0 ∨ valPrimeSpectrumDef_6 v ((s - α) / (s - β) - 1) ≠ 0) :
    0 < valPrimeSpectrumDef_6 v (((s - α) / (s - β) - 1) / ((s - α) / (s - β))) := by
  have hsa : s - α ≠ 0 := sub_ne_zero.2 hsα
  have finrank_le_lem_260 : s - β ≠ 0 := sub_ne_zero.2 h_supp_hyp_2
  have e1 : (s - α) / (s - β) - 1 = (β - α) / (s - β) := by field_simp; ring
  have e2 : ((s - α) / (s - β) - 1) / ((s - α) / (s - β)) = (β - α) / (s - α) := by
    rw [e1]; field_simp
  have hba : v.valuation F (β - α) = 1 := by rw [← neg_sub, Valuation.map_neg, hαβ]
  have h_ne_zero_hyp_1482 : β - α ≠ 0 := fun h => by rw [h, map_zero] at hba; exact zero_ne_one hba
  rcases le_or_gt (v.valuation F s) 1 with hs | hs
  · have hrs := polynomial_rings_le_of_coeff_lem_2 v hr hs
    have h_val_hyp_312 : v.valuation F (s - β) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hs hβ)
    have h_le_hyp_9234 : v.valuation F (s - α) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hs hα)
    have polynomial_rings_lt_lem_106 := core_arithmetic_eq_lem_17072 v hp (w := (s - β) * r.eval s) m hs hα
      (by rw [map_mul]; exact mul_le_one' h_val_hyp_312 hrs) hpα (by rw [← heq]; ring)
    have hb1 := core_arithmetic_eq_lem_17072 v hp (w := (s - α) * r.eval s) m hs hβ
      (by rw [map_mul]; exact mul_le_one' h_le_hyp_9234 hrs) h_prime_eq_hyp_6 (by rw [← heq]; ring)
    exfalso
    rcases h_step_hyp_35970 with h | h
    · exact h (val_ne_zero_lem_110 v (by rw [map_div₀, polynomial_rings_lt_lem_106, hb1, div_one]))
    · exact h (val_ne_zero_lem_110 v (by rw [e1, map_div₀, hba, hb1, div_one]))
  · rw [e2]
    refine val_ne_zero_lem_34 v (div_ne_zero h_ne_zero_hyp_1482 hsa) ?_
    have : v.valuation F (s - α) = v.valuation F s := Valuation.map_sub_eq_of_lt_left _ (hα.trans_lt hs)
    rw [map_div₀, hba, this, one_div]
    exact inv_lt_one_of_one_lt₀ hs

end h_step_hyp_43856

section Heights
variable {F : Type} [Field F] [NumberField F]

theorem log_height_finrank_log_le_lem_4 {m : ℤ} {J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) (hm : |(m : ℝ)| ≤ exp J) :
    logHeight₁ (m : F) ≤ finrank ℚ F * J := by
  have h1 : logHeight₁ (m : F) ≤ finrank ℚ F * log m.natAbs := by
    have h := logHeight₁_sum_le (K := F) (Finset.range m.natAbs) (fun _ => (1 : F))
    rcases Int.natAbs_eq m with h' | h' <;> rw [h'] <;> simpa [totalWeight_eq_finrank] using h
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rcases Nat.eq_zero_or_pos m.natAbs with h0 | h0
  · rw [h0, Nat.cast_zero, log_zero]; exact matrix_eq_zero_lem_168
  · calc log m.natAbs ≤ log (exp J) :=
          log_le_log (by exact_mod_cast h0) (by rw [Nat.cast_natAbs, Int.cast_abs]; exact hm)
      _ = J := log_exp J

theorem log_height_finrank_le_of_coeff_lem_2 {q : F[X]} {n : ℕ} (hq : q.natDegree ≤ n) {a b : ℝ}
    (hc : ∀ i, logHeight₁ (q.coeff i) ≤ a) {x : F} (hx : logHeight₁ x ≤ b) :
    logHeight₁ (q.eval x) ≤ finrank ℚ F * log (n + 1) + (n + 1) * (a + n * b) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [totalWeight_eq_finrank, Finset.card_range]
  push_cast
  gcongr
  calc ∑ i ∈ Finset.range (n + 1), logHeight₁ (q.coeff i * x ^ i)
      ≤ ∑ _i ∈ Finset.range (n + 1), (a + n * b) := Finset.sum_le_sum fun i hi => by
        refine (logHeight₁_mul_le _ _).trans ?_
        rw [logHeight₁_pow]
        have hi' : (i : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h0 := zero_le_logHeight₁ x
        have hb : 0 ≤ b := h0.trans hx
        nlinarith [hc i]
    _ = (n + 1) * (a + n * b) := by simp; ring

theorem abelian_heights_le_lem_138 {N J d Q a u : ℝ} (hN : 0 ≤ N) (matrix_eq_zero_lem_168 : 1 ≤ J) (hl : d * log (N + 1) ≤ N * N)
    (polynomial_rings_mem_of_mvpoly_poly_lem_170 : d * log 2 ≤ N) (hQ : Q ≤ d * log (N + 1) + (N + 1) * (J + N * (N * J)))
    (hA : a ≤ d * log (N + 1) + (N + 1) * (Q + N * (N * J))) (hu : u ≤ 2 * (d * log 2 + (a + Q) + J)) :
    u ≤ 32 * (N + 1) ^ 4 * J := by
  set M := N + 1 with h_step_hyp_22732
  have hM : 1 ≤ M := by linarith
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  have m1 : M ≤ M ^ 2 := by nlinarith
  have log_sum_prod_exists_lem : M ^ 2 ≤ M ^ 3 := by nlinarith
  have abelian_heights_eq_lem_2914 : M ^ 3 ≤ M ^ 4 := by nlinarith
  have mvpolyPolyDef_950 : M * J ≤ M ^ 2 * J := mul_le_mul_of_nonneg_right m1 h_lt_hyp_1466
  have core_arithmetic_eq_lem_9840 : M ^ 2 * J ≤ M ^ 3 * J := mul_le_mul_of_nonneg_right log_sum_prod_exists_lem h_lt_hyp_1466
  have prop_fld_68 : M ^ 3 * J ≤ M ^ 4 * J := mul_le_mul_of_nonneg_right abelian_heights_eq_lem_2914 h_lt_hyp_1466
  have ideal_zmod_eventually_lem : J ≤ M * J := by nlinarith
  have n1 : N ≤ M * J := by nlinarith
  have polynomial_rings_not_lem_24 : N * N ≤ M ^ 2 * J := by nlinarith
  have convexMeasureDef_106 : N * (N * J) ≤ M ^ 2 * J := by nlinarith
  have witt_subspace_eq_lem_336 : Q ≤ 3 * (M ^ 3 * J) := by
    have : M * (J + N * (N * J)) ≤ M * (M * J + M ^ 2 * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have a1 : a ≤ 5 * (M ^ 4 * J) := by
    have : M * (Q + N * (N * J)) ≤ M * (3 * (M ^ 3 * J) + M ^ 2 * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  nlinarith

theorem log_height_det_le_of_matrix_abs_lem {n d : ℕ} {J : ℝ} (matrix_eq_zero_lem_168 : 1 ≤ J) (hF : finrank ℚ F ≤ n) (hdn : d ≤ n)
    {A : F[X][X]} {B : F[X]} (hAB : ArtinGaloisSpreadNs8 (fun c => logHeight₁ c ≤ J) d n A B) {α β x y : F}
    (hα : logHeight₁ α ≤ J) (hβ : logHeight₁ β ≤ J) (hx : logHeight₁ x ≤ n * J) (hy : logHeight₁ y ≤ n * J) :
    logHeight₁ ((A.evalEval x y / B.eval x - α) / (A.evalEval x y / B.eval x - β)) ≤
      32 * (n + 1) ^ 4 * J := by
  obtain ⟨combinatoricsGraphDef_90, h_step_hyp_34548, -, h_step_hyp_16512, hS, hSB⟩ := hAB
  have hd : (finrank ℚ F : ℝ) ≤ n := by exact_mod_cast hF
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have diff_on_diff_exists_lem_8 : log ((n : ℝ) + 1) ≤ n := by linarith [log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n + 1)]
  have h_log_le_hyp_998 : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith)
  have hl : (finrank ℚ F : ℝ) * log (n + 1) ≤ n * n := mul_le_mul hd diff_on_diff_exists_lem_8 h_log_le_hyp_998 hN
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (finrank ℚ F : ℝ) * log 2 ≤ n := by
    nlinarith [log_two_lt_d9, log_nonneg (by norm_num : (1 : ℝ) ≤ 2), Nat.cast_nonneg (α := ℝ) (finrank ℚ F)]
  set Q := (finrank ℚ F : ℝ) * log (n + 1) + (n + 1) * (J + n * (n * J)) with hQ
  have hc : ∀ i, logHeight₁ ((A.coeff i).eval x) ≤ Q := fun i => log_height_finrank_le_of_coeff_lem_2 (h_step_hyp_34548 i) (hS i) hx
  have hB : logHeight₁ (B.eval x) ≤ Q := log_height_finrank_le_of_coeff_lem_2 h_step_hyp_16512 hSB hx
  have hA : logHeight₁ (A.evalEval x y) ≤ (finrank ℚ F : ℝ) * log (n + 1) + (n + 1) * (Q + n * (n * J)) := by
    rw [← map_evalRingHom_eval]
    refine log_height_finrank_le_of_coeff_lem_2 (natDegree_map_le.trans (by omega)) (fun i => ?_) hy
    rw [coeff_map, coe_evalRingHom]
    exact hc i
  set s := A.evalEval x y / B.eval x
  have hs : logHeight₁ s ≤ logHeight₁ (A.evalEval x y) + Q := by
    have h := logHeight₁_mul_le (A.evalEval x y) (B.eval x)⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv] at h
    linarith
  have hsub : ∀ c : F, logHeight₁ c ≤ J →
      logHeight₁ (s - c) ≤ finrank ℚ F * log 2 + (logHeight₁ (A.evalEval x y) + Q) + J := fun c hc' => by
    have := logHeight₁_sub_le s c
    rw [totalWeight_eq_finrank] at this
    linarith
  have hu : logHeight₁ ((s - α) / (s - β)) ≤
      2 * (finrank ℚ F * log 2 + (logHeight₁ (A.evalEval x y) + Q) + J) := by
    have h := logHeight₁_mul_le (s - α) (s - β)⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv] at h
    linarith [hsub α hα, hsub β hβ]
  exact abelian_heights_le_lem_138 hN matrix_eq_zero_lem_168 hl polynomial_rings_mem_of_mvpoly_poly_lem_170 le_rfl hA hu
end Heights

section Line
variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem abelian_heights_eq_zero_lem_168 : Arithmetic2.AbelianHeightsRootsNs.InjMvpolyPolyStruct (fun _ : Fin 1 => (1 : F)) 0 = 0 := rfl

omit [NumberField F] in
theorem abelian_heights_eq_lem_560 : Arithmetic2.AbelianHeightsRootsNs.InjMvpolyPolyStruct (fun _ : Fin 1 => (1 : F)) 1 = 1 := rfl

theorem abelian_heights_lt_lem_94 : IsInjEqPred (fun _ : Fin 1 => (1 : F)) := by
  refine ⟨rfl, fun a b h => ?_⟩
  fin_cases a <;> fin_cases b <;> simp_all [Arithmetic2.AbelianHeightsRootsNs.InjMvpolyPolyStruct]

omit [NumberField F] in
theorem abs_ne_zero_lem_172 (x : F) : prodDef_158 (fun _ : Fin 1 => (1 : F)) x = x * (x - 1) := by
  simp [prodDef_158, Fin.prod_univ_two, abelian_heights_eq_zero_lem_168, abelian_heights_eq_lem_560]

theorem abs_ne_zero_lem_280 (x : F) :
    IsPrimeSpectrumAbsExistsPred8 (fun _ : Fin 1 => (1 : F)) x = {v | valPrimeSpectrumDef_6 v x ≠ 0 ∨ valPrimeSpectrumDef_6 v (x - 1) ≠ 0} := by
  ext v
  simp [IsPrimeSpectrumAbsExistsPred8, Fin.exists_fin_two, abelian_heights_eq_zero_lem_168, abelian_heights_eq_lem_560]

theorem log_height_eq_lem_52 {x : F} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    logHeightDef_10 (fun _ : Fin 1 => (1 : F)) x = logHeight₁ ((x - 1) / x) := by
  rw [logHeight₁_div_eq_logHeight, logHeightDef_10]
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.2 h1
  have : ![x - 1, x] = (x * (x - 1)) • (fun a : Fin 2 => (x - Arithmetic2.AbelianHeightsRootsNs.InjMvpolyPolyStruct (fun _ : Fin 1 => (1 : F)) a)⁻¹) := by
    ext a
    fin_cases a <;> simp [abelian_heights_eq_zero_lem_168, abelian_heights_eq_lem_560] <;> field_simp
  rw [this, logHeight_smul_eq_logHeight _ (mul_ne_zero h0 hx1)]

theorem log_height_le_of_prime_spectrum_lem {y : F} (hy : y ≠ 0) {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : ∀ v ∈ S, 0 < valPrimeSpectrumDef_6 v y) : sumPrimeSpectrumDef_2 S ≤ logHeight₁ y := by
  have hfin : {v : HeightOneSpectrum (𝓞 F) | valPrimeSpectrumDef_6 v y ≠ 0}.Finite := prime_spectrum_eq_lem_6 F y hy
  have h_finite_hyp_88 : S.Finite := hfin.subset fun v core_arithmetic_eq_lem_15176 => (hS v core_arithmetic_eq_lem_15176).ne'
  have hnn : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ logNorm v := fun v => Real.log_natCast_nonneg _
  have hsupp : Function.support (fun v : HeightOneSpectrum (𝓞 F) => max 0 (valPrimeSpectrumDef_6 v y : ℝ) * logNorm v) ⊆
      hfin.toFinset := by
    intro v core_arithmetic_eq_lem_15176
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    intro h
    apply core_arithmetic_eq_lem_15176
    simp [h]
  have IsConvexMeasureExistsPred82 := abelian_heights_eq_lem_606 (prime_spectrum_fin_place_log_height_eq_zero_lem witt_subspace_le_lem_448) core_arithmetic_eq_lem_6854 F y
  rw [finsum_eq_sum_of_support_subset _ hsupp] at IsConvexMeasureExistsPred82
  rw [sumPrimeSpectrumDef_2, finsum_mem_eq_finite_toFinset_sum _ h_finite_hyp_88]
  refine le_trans ?_ IsConvexMeasureExistsPred82
  calc ∑ v ∈ h_finite_hyp_88.toFinset, logNorm v ≤ ∑ v ∈ h_finite_hyp_88.toFinset, max 0 (valPrimeSpectrumDef_6 v y : ℝ) * logNorm v :=
        Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => by
          have h1 : (1 : ℝ) ≤ valPrimeSpectrumDef_6 v y := by exact_mod_cast hS v (by simpa using core_arithmetic_eq_lem_15176)
          nlinarith [le_max_right (0 : ℝ) (valPrimeSpectrumDef_6 v y), hnn v]
    _ ≤ ∑ v ∈ hfin.toFinset, max 0 (valPrimeSpectrumDef_6 v y : ℝ) * logNorm v :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun v core_arithmetic_eq_lem_15176 => by
            simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176 ⊢
            exact (hS v core_arithmetic_eq_lem_15176).ne')
          (fun v _ _ => mul_nonneg (le_max_left _ _) (hnn v))

end Line

section Data
variable {F : Type} [Field F]

def coeffDef_56 (p r : F[X]) (α β : F) (n : ℕ) : List F :=
  [α, β, α - β, p.eval α, p.eval β] ++ (List.range (n + 1)).map p.coeff ++ (List.range (n + 1)).map r.coeff

theorem abelian_heights_eq_lem_3206 (p r : F[X]) (α β : F) (n : ℕ) : (coeffDef_56 p r α β n).length = 2 * n + 7 := by
  simp [coeffDef_56]
  ring

def IsAbelianHeightsExistsPred106 (p r : F[X]) (α β : F) (n m : ℕ) : Fin m → F := fun j => (coeffDef_56 p r α β n).getD j 0

theorem abelian_heights_exists_lem_96 {p r : F[X]} {α β c : F} {n m : ℕ} (hm : 2 * n + 7 ≤ m)
    (hc : c ∈ coeffDef_56 p r α β n) : ∃ j, IsAbelianHeightsExistsPred106 p r α β n m j = c := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  have hi' : i < m := by rw [abelian_heights_eq_lem_3206] at hi; omega
  exact ⟨⟨i, hi'⟩, List.getD_eq_getElem _ _ hi⟩

theorem abelian_heights_eq_zero_lem_186 {p r : F[X]} {α β : F} {n m : ℕ} (j : Fin m) :
    IsAbelianHeightsExistsPred106 p r α β n m j ∈ coeffDef_56 p r α β n ∨ IsAbelianHeightsExistsPred106 p r α β n m j = 0 := by
  simp only [IsAbelianHeightsExistsPred106]
  by_cases h : (j : ℕ) < (coeffDef_56 p r α β n).length
  · exact Or.inl (by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
  · exact Or.inr (List.getD_eq_default _ _ (not_lt.1 h))

theorem coeff_le_lem_18 {p r : F[X]} {α β : F} {n i : ℕ} (hi : i ≤ n) : p.coeff i ∈ coeffDef_56 p r α β n := by
  simp only [coeffDef_56, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inr ⟨i, by omega, rfl⟩)

theorem coeff_ne_lem_4 {p r : F[X]} {α β : F} {n i : ℕ} (hi : i ≤ n) : r.coeff i ∈ coeffDef_56 p r α β n := by
  simp only [coeffDef_56, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr ⟨i, by omega, rfl⟩

theorem abelian_heights_eq_lem_2342 {α β s t : F} (hαβ : α ≠ β) (hs : s ≠ β) (ht : t ≠ β)
    (h : (s - α) / (s - β) = (t - α) / (t - β)) : s = t := by
  rw [div_eq_div_iff (sub_ne_zero.2 hs) (sub_ne_zero.2 ht)] at h
  have h' : (α - β) * (s - t) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h1 | h1
  · exact absurd (sub_eq_zero.1 h1) hαβ
  · exact sub_eq_zero.1 h1

end Data

theorem polynomial_rings_le_lem_68 {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) :
    n * n + 16 * n ^ 3 * G (32 * (n + 1) ^ 4 * (n + 1)) ≤ G' n := by
  have h := hG.1
  have a2 : n + 2 ≤ G^[2] n := h.artin_galois_le_lem_3310 2 n
  have linear_recurrence_eq_lem_500 : 1000 ≤ G^[2] n := h.core_arithmetic_le_lem_2840 n
  have core_arithmetic_ne_zero_lem_70 : (n + 1) ^ 4 ≤ G^[3] n := h.artin_galois_le_of_nat_deg_lem (by omega : n + 1 ≤ G^[2] n) (by omega : 4 ≤ G^[2] n)
  have val_fld_1812 : 32 * (n + 1) ^ 4 ≤ G^[4] n :=
    h.tensor_liouville_le_lem_8 (h.up (by omega : 32 ≤ G^[2] n) (by norm_num : 2 ≤ 3)) core_arithmetic_ne_zero_lem_70
  have val_fld_5106 : 32 * (n + 1) ^ 4 * (n + 1) ≤ G^[5] n :=
    h.tensor_liouville_le_lem_8 val_fld_1812 (h.up (by omega : n + 1 ≤ G^[2] n) (by norm_num : 2 ≤ 4))
  have artin_galois_eq_lem_4184 : G (32 * (n + 1) ^ 4 * (n + 1)) ≤ G^[6] n := h.abelian_heights_le_lem_2 val_fld_5106
  have matrix_linear_eq_lem_12938 : n ^ 3 ≤ G^[3] n := h.artin_galois_le_of_nat_deg_lem (by omega : n ≤ G^[2] n) (by omega : 3 ≤ G^[2] n)
  have combinatoricsGraphDef_634 : 16 * n ^ 3 ≤ G^[4] n := h.tensor_liouville_le_lem_8 (h.up (by omega : 16 ≤ G^[2] n) (by norm_num : 2 ≤ 3)) matrix_linear_eq_lem_12938
  have matrix_linear_prop_lem_1382 : 16 * n ^ 3 * G (32 * (n + 1) ^ 4 * (n + 1)) ≤ G^[7] n :=
    h.tensor_liouville_le_lem_8 (h.up combinatoricsGraphDef_634 (by norm_num : 4 ≤ 6)) artin_galois_eq_lem_4184
  have witt_subspace_eq_lem_2272 : n * n ≤ G^[3] n := h.tensor_liouville_le_lem_8 (by omega : n ≤ G^[2] n) (by omega : n ≤ G^[2] n)
  exact hG.le (h.log_le_lem_14 (h.up witt_subspace_eq_lem_2272 (by norm_num : 3 ≤ 7)) matrix_linear_prop_lem_1382) (by norm_num)

theorem log_height_le_of_finrank_lem_2 {F : Type} [Field F] [NumberField F] {n : ℕ} {J : ℝ} (matrix_eq_zero_lem_168 : 1 ≤ J)
    (hF : finrank ℚ F ≤ n) {p r : F[X]} {α β : F} (hpd : p.natDegree ≤ n) (hp : ∀ i, logHeight₁ (p.coeff i) ≤ J)
    (hr : ∀ i, logHeight₁ (r.coeff i) ≤ J) (hα : logHeight₁ α ≤ J) (hβ : logHeight₁ β ≤ J) :
    ∀ c ∈ coeffDef_56 p r α β n, logHeight₁ c ≤ 32 * (n + 1) ^ 4 * J := by
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : (finrank ℚ F : ℝ) ≤ n := by exact_mod_cast hF
  have diff_on_diff_exists_lem_8 : log ((n : ℝ) + 1) ≤ n := by linarith [log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n + 1)]
  have h_log_le_hyp_998 : 0 ≤ log ((n : ℝ) + 1) := log_nonneg (by linarith)
  have hl : (finrank ℚ F : ℝ) * log (n + 1) ≤ n * n := mul_le_mul hd diff_on_diff_exists_lem_8 h_log_le_hyp_998 hN
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (finrank ℚ F : ℝ) * log 2 ≤ n := by
    nlinarith [log_two_lt_d9, log_nonneg (by norm_num : (1 : ℝ) ≤ 2), Nat.cast_nonneg (α := ℝ) (finrank ℚ F)]
  have hM2 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have key : ∀ x : ℝ, x ≤ 3 * ((n : ℝ) + 1) ^ 2 * J → x ≤ 32 * (n + 1) ^ 4 * J := fun x hx => by
    nlinarith
  have hJ1 : J ≤ 3 * ((n : ℝ) + 1) ^ 2 * J := by nlinarith
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ a : F, logHeight₁ a ≤ J → logHeight₁ (p.eval a) ≤ 32 * (n + 1) ^ 4 * J := fun a ha => by
    refine key _ ((log_height_finrank_le_of_coeff_lem_2 hpd hp ha).trans ?_)
    nlinarith
  intro c hc
  simp only [coeffDef_56, List.mem_append, List.mem_cons, List.mem_map, List.mem_range] at hc
  rcases hc with ((h | h | h | h | h | h) | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩
  · exact h ▸ key _ (hα.trans hJ1)
  · exact h ▸ key _ (hβ.trans hJ1)
  · rw [h]
    refine key _ ((logHeight₁_sub_le α β).trans ?_)
    rw [totalWeight_eq_finrank]
    nlinarith
  · exact h ▸ matrix_linear_eq_of_mvpoly_poly_lem_12 α hα
  · exact h ▸ matrix_linear_eq_of_mvpoly_poly_lem_12 β hβ
  · simp at h
  · exact key _ ((hp i).trans hJ1)
  · exact key _ ((hr i).trans hJ1)

theorem card_le_lem_588 {n : ℕ} {J : ℝ} {P : ℚ[X][X]} {T : Finset (Fin 2 → ℤ)} (E : Finset ℤ) (h_step_hyp_18768 : P.Monic)
    (IsPolyCoeffNatDegLePred6 : DegreeLe P n) (IsConvexMeasureExistsPred82 : IsMatrixLinearEqPred1534 P J T) (hE : E.card ≤ n) :
    (T.filter fun z => z 0 ∈ E).card ≤ n * n := by
  classical
  refine (Finset.card_le_mul_card_image (f := fun z : Fin 2 → ℤ => z 0) _ n fun e _ => ?_).trans
    (Nat.mul_le_mul_left n ?_)
  · set q := P.map (evalRingHom (e : ℚ)) with h_step_hyp_4582
    have hq : q.Monic := h_step_hyp_18768.map _
    have polynomial_rings_eq_lem_1442 : q ≠ 0 := hq.ne_zero
    refine (Finset.card_le_card_of_injOn (fun z => (z 1 : ℚ)) (t := q.roots.toFinset) ?_ ?_).trans ?_
    · intro z hz
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots polynomial_rings_eq_lem_1442, IsRoot.def, h_step_hyp_4582, map_evalRingHom_eval, ← hz.2]
      exact (IsConvexMeasureExistsPred82 z hz.1.1).2
    · intro z hz z' hz' h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_filter] at hz hz'
      funext i
      fin_cases i
      · show z 0 = z' 0
        rw [hz.2, hz'.2]
      · show z 1 = z' 1
        have h' : ((z 1 : ℤ) : ℚ) = z' 1 := h
        exact_mod_cast h'
    · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw [h_step_hyp_4582, h_step_hyp_18768.natDegree_map]; exact IsPolyCoeffNatDegLePred6.1))
  · refine (Finset.card_le_card fun e he => ?_).trans hE
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
    exact (Finset.mem_filter.1 hz).2

end AbelianHeightsLineNs

open AbelianHeightsLineNs in
theorem abelian_heights_prop_lem_418 (common : CoreArithmeticNs3862) (G G' : ℕ → ℕ) (hG : Arithmetic2.V.EffectiveForm.Lift G G')
    (line : IsLogHeightCardNeZeroPred G) : CombinatoricsGraphNs292 G' IsCardCoeffNatDegExistsPred := by
  classical
  intro n J P T F _ _ matrix_eq_zero_lem_168 h_step_hyp_18768 hirr IsPolyCoeffNatDegLePred6 IsConvexMeasureExistsPred82 hF hD
  obtain ⟨A, B, p, r, α, β, E, hAB, h_step_hyp_34548, hαβ, hpα, h_prime_eq_hyp_6, hpd, hrd, hSα, h_step_hyp_6392, h_step_hyp_28760, hE, hT⟩ := hD
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  set n' := 32 * (n + 1) ^ 4 * (n + 1) with hn'
  set J' : ℝ := 32 * (n + 1) ^ 4 * J with hJ'
  have hK : (1 : ℝ) ≤ 32 * (n + 1) ^ 4 := by
    have : (1 : ℝ) ≤ (n + 1) ^ 4 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have h_step_hyp_62864 : J ≤ J' := by nlinarith
  have h_le_hyp_3320 : 2 * n + 7 ≤ n' := by
    have : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hnn' : n ≤ n' := by omega
  set MatrixLinearNs352 := T.filter fun z => z 0 ∉ E
  set s : (Fin 2 → ℤ) → F := fun z => value_2 A B z with hs
  set u : (Fin 2 → ℤ) → F := fun z => (s z - α) / (s z - β) with hu
  have h_step_hyp_17190 : ∀ z ∈ MatrixLinearNs352, B.eval (z 0 : F) ≠ 0 ∧
      (z 0 : F) * (s z - α) * (s z - β) * r.eval (s z) = p.eval (s z) := fun z hz =>
    hT z (Finset.mem_filter.1 hz).1 (Finset.mem_filter.1 hz).2
  have hsα : ∀ z ∈ MatrixLinearNs352, s z ≠ α := fun z hz h => hpα (by
    have := (h_step_hyp_17190 z hz).2
    rw [h] at this
    simpa using this.symm)
  have h_supp_hyp_2 : ∀ z ∈ MatrixLinearNs352, s z ≠ β := fun z hz h => h_prime_eq_hyp_6 (by
    have := (h_step_hyp_17190 z hz).2
    rw [h] at this
    simpa using this.symm)
  have h_step_hyp_26934 : ∀ x ∈ MatrixLinearNs352.image u, (MatrixLinearNs352.filter fun z => u z = x).card ≤ 16 * n ^ 3 := by
    intro x hx
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.1 hx
    set c := s z₀
    set H : F[X][X] := A - C (C c * B)
    have h_ne_zero_hyp_280 : H ≠ 0 := sub_ne_zero.2 (h_step_hyp_34548 c)
    have core_arithmetic_exists_lem_828 : 0 < P.natDegree := lt_of_le_of_lt (Nat.zero_le _) hAB.1
    have h_step_hyp_52890 : H.natDegree < P.natDegree :=
      (natDegree_sub_le _ _).trans_lt (by rw [natDegree_C]; exact max_lt hAB.1 core_arithmetic_exists_lem_828)
    have h_ne_zero_hyp_124 : ∀ i, (H.coeff i).natDegree ≤ n := by
      intro i
      rw [coeff_sub, coeff_C]
      refine (natDegree_sub_le _ _).trans (max_le (hAB.2.1 i) ?_)
      split_ifs
      · exact (natDegree_C_mul_le _ _).trans hAB.2.2.2.1
      · simp
    have hc := common F n P H h_step_hyp_18768 hirr IsPolyCoeffNatDegLePred6 h_ne_zero_hyp_280 h_step_hyp_52890 h_ne_zero_hyp_124
    have hsub : (↑(MatrixLinearNs352.filter fun z => u z = u z₀) : Set (Fin 2 → ℤ)) ⊆
        {z | P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧ H.evalEval (z 0 : F) (z 1 : F) = 0} := by
      intro z hz
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hz
      obtain ⟨h_eq_hyp_6356, hzu⟩ := hz
      refine ⟨(IsConvexMeasureExistsPred82 z (Finset.mem_filter.1 h_eq_hyp_6356).1).2, ?_⟩
      have log_height_finrank_log_le_lem_8 : s z = c := abelian_heights_eq_lem_2342 hαβ (h_supp_hyp_2 z h_eq_hyp_6356) (h_supp_hyp_2 z₀ hz₀) hzu
      have hB0 := (h_step_hyp_17190 z h_eq_hyp_6356).1
      have core_arithmetic_eq_lem_15176 : value_2 A B z = c := log_height_finrank_log_le_lem_8
      unfold value_2 at core_arithmetic_eq_lem_15176
      rw [div_eq_iff hB0] at core_arithmetic_eq_lem_15176
      rw [evalEval_sub, evalEval_C, eval_mul, eval_C, core_arithmetic_eq_lem_15176]
      ring
    have := (Set.encard_le_encard hsub).trans hc
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this

  set X := MatrixLinearNs352.image u
  set ρ : Fin 1 → F := fun _ => 1
  set w := IsAbelianHeightsExistsPred106 p r α β n n'
  have h_eq_hyp_6692 := log_height_le_of_finrank_lem_2 matrix_eq_zero_lem_168 hF.1 hpd (fun i => (h_step_hyp_28760 i).1) (fun i => (h_step_hyp_28760 i).2) hSα h_step_hyp_6392
  have hwH : ∀ j, logHeight₁ (w j) ≤ J' := fun j => by
    change logHeight₁ (IsAbelianHeightsExistsPred106 p r α β n n' j) ≤ J'
    rcases abelian_heights_eq_zero_lem_186 (p := p) (r := r) (α := α) (β := β) (n := n) j with h | h
    · exact h_eq_hyp_6692 _ h
    · rw [h, logHeight₁_zero]; linarith
  have hX : ∀ x ∈ X, prodDef_158 ρ x ≠ 0 ∧ logHeight₁ x ≤ J' ∧ ∀ x₀ ∈ X,
      sumPrimeSpectrumDef_2 (IsPrimeSpectrumAbsExistsPred8 ρ x \ (IsPrimeSpectrumAbsExistsPred6 ρ ∪ IsPrimeSpectrumAbsExistsPred8 ρ x₀ ∪ IsPrimeSpectrumAbsExistsPred w)) ≤ logHeightDef_10 ρ x + n' := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    have hsa : s z - α ≠ 0 := sub_ne_zero.2 (hsα z hz)
    have finrank_le_lem_260 : s z - β ≠ 0 := sub_ne_zero.2 (h_supp_hyp_2 z hz)
    have hu0 : u z ≠ 0 := div_ne_zero hsa finrank_le_lem_260
    have hu1 : u z ≠ 1 := fun h => hαβ (by
      have := (div_eq_one_iff_eq finrank_le_lem_260).1 h
      linear_combination -this)
    refine ⟨by rw [abs_ne_zero_lem_172]; exact mul_ne_zero hu0 (sub_ne_zero.2 hu1), ?_, fun x₀ _ => ?_⟩
    · have hzb := (IsConvexMeasureExistsPred82 z (Finset.mem_filter.1 hz).1).1
      have hd : (finrank ℚ F : ℝ) * J ≤ n * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hF.1) h_lt_hyp_1466
      exact log_height_det_le_of_matrix_abs_lem matrix_eq_zero_lem_168 hF.1 IsPolyCoeffNatDegLePred6.1 hAB hSα h_step_hyp_6392 ((log_height_finrank_log_le_lem_4 h_lt_hyp_1466 (hzb 0)).trans hd)
        ((log_height_finrank_log_le_lem_4 h_lt_hyp_1466 (hzb 1)).trans hd)
    · rw [log_height_eq_lem_52 hu0 hu1]
      refine (log_height_le_of_prime_spectrum_lem (div_ne_zero (sub_ne_zero.2 hu1) hu0) fun v core_arithmetic_eq_lem_15176 => ?_).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg _))
      obtain ⟨hvm, h_eq_hyp_8526⟩ := core_arithmetic_eq_lem_15176
      rw [abs_ne_zero_lem_280] at hvm
      have hvw : v ∉ IsPrimeSpectrumAbsExistsPred w := fun h => h_eq_hyp_8526 (Or.inr h)
      have h_step_hyp_30152 : ∀ c ∈ coeffDef_56 p r α β n, valPrimeSpectrumDef_6 v c = 0 := fun c hc => by
        obtain ⟨j, hj⟩ := abelian_heights_exists_lem_96 h_le_hyp_3320 hc
        by_contra h
        exact hvw ⟨j, by show valPrimeSpectrumDef_6 v (IsAbelianHeightsExistsPred106 p r α β n n' j) ≠ 0; rw [hj]; exact h⟩
      have hp : ∀ i, v.valuation F (p.coeff i) ≤ 1 := fun i => by
        by_cases hi : i ≤ n
        · exact abelian_heights_le_lem_1140 v (h_step_hyp_30152 _ (coeff_le_lem_18 hi))
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      have hr : ∀ i, v.valuation F (r.coeff i) ≤ 1 := fun i => by
        by_cases hi : i ≤ n
        · exact abelian_heights_le_lem_1140 v (h_step_hyp_30152 _ (coeff_ne_lem_4 hi))
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      exact abelian_heights_prop_of_coeff_val_lem v (z 0) hp hr (abelian_heights_le_lem_1140 v (h_step_hyp_30152 α (by simp [coeffDef_56])))
        (abelian_heights_le_lem_1140 v (h_step_hyp_30152 β (by simp [coeffDef_56])))
        (val_eq_lem_288 v (sub_ne_zero.2 hαβ) (h_step_hyp_30152 _ (by simp [coeffDef_56])))
        (val_eq_lem_288 v hpα (h_step_hyp_30152 _ (by simp [coeffDef_56])))
        (val_eq_lem_288 v h_prime_eq_hyp_6 (h_step_hyp_30152 _ (by simp [coeffDef_56]))) (hsα z hz) (h_supp_hyp_2 z hz) (h_step_hyp_17190 z hz).2 hvm
  have h_step_hyp_45128 := line 0 n' J' F ρ w X (Nat.zero_le _) ⟨hF.1.trans hnn', hF.2.trans h_step_hyp_62864⟩ (matrix_eq_zero_lem_168.trans h_step_hyp_62864)
    abelian_heights_lt_lem_94 (fun _ => by show logHeight₁ (1 : F) ≤ J'; rw [logHeight₁_one]; linarith) hwH hX
  have h1 := card_le_lem_588 E h_step_hyp_18768 IsPolyCoeffNatDegLePred6 IsConvexMeasureExistsPred82 hE
  have h2 : MatrixLinearNs352.card ≤ 16 * n ^ 3 * X.card := Finset.card_le_mul_card_image _ _ h_step_hyp_26934
  have hsplit : (T.filter fun z => z 0 ∈ E).card + MatrixLinearNs352.card = T.card :=
    Finset.card_filter_add_card_filter_not _
  have matrix_linear_eq_lem_5150 : exp (J' / (n' + 1)) ≤ exp (J / (n + 1)) := by
    refine exp_le_exp.2 ?_
    have h_eq_hyp_7184 : ((n' : ℕ) : ℝ) = 32 * ((n : ℝ) + 1) ^ 4 * (n + 1) := by rw [hn']; push_cast; ring
    rw [h_eq_hyp_7184, hJ', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have val_fld_2826 : 1 ≤ exp (J / (n + 1)) := one_le_exp (by positivity)
  have h_step_hyp_55716 := polynomial_rings_le_lem_68 hG n
  have hcast : (T.card : ℝ) ≤ n * n + 16 * n ^ 3 * X.card := by
    have : T.card ≤ n * n + 16 * n ^ 3 * X.card := by omega
    exact_mod_cast this
  have h_le_hyp_3926 : ((n * n + 16 * n ^ 3 * G n' : ℕ) : ℝ) ≤ G' n := by exact_mod_cast h_step_hyp_55716
  push_cast at h_le_hyp_3926
  have h_step_hyp_61424 : (0 : ℝ) ≤ 16 * n ^ 3 := by positivity
  calc (T.card : ℝ) ≤ n * n + 16 * n ^ 3 * (G n' * exp (J / (n + 1))) := by
        refine hcast.trans ?_
        gcongr
        exact h_step_hyp_45128.trans (mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150 (Nat.cast_nonneg _))
    _ ≤ (n * n + 16 * n ^ 3 * G n') * exp (J / (n + 1)) := by
        have : (0 : ℝ) ≤ n * n := by positivity
        nlinarith
    _ ≤ G' n * exp (J / (n + 1)) := mul_le_mul_of_nonneg_right h_le_hyp_3926 (exp_pos _).le

end Corollaries.CombinatoricsGraphNs610
