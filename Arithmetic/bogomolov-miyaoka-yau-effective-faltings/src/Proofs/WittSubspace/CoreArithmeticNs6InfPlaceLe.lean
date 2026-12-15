import Proofs.WittSubspace.CoreArithmeticNs6DefsIdealPrimeSpectrum

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic2.Flat.CoreArithmeticNs6
open MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

private theorem inf_place_le_lem_24 (v : InfinitePlace F) (x : F) : v x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]; exact norm_embedding_le_house x _

private theorem inf_place_log_le_lem {x : F} {B : ℝ} (h : ∀ v : InfinitePlace F, v x ≤ B) :
    house x ≤ B := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h (InfinitePlace.mk φ)

private theorem log_le_of_inf_place_lem_30 {x : 𝓞 F} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp c) : logHeightFinrankDef_2 x ≤ c := by
  unfold logHeightFinrankDef_2
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hc) (inf_place_log_le_lem h)

private theorem exp_le_of_inf_place_lem_2 {x : 𝓞 F} {c : ℝ} (h : logHeightFinrankDef_2 x ≤ c) (v : InfinitePlace F) :
    v (x : F) ≤ Real.exp c := by
  unfold logHeightFinrankDef_2 at h
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)] at h
  exact (inf_place_le_lem_24 v _).trans ((le_max_right _ _).trans h)

private theorem witt_subspace_prop_lem_324 (hT : SchemesCurvesNs710) (hL : AbelianHeightsNs228) {x : 𝓞 F} (hx : x ∈ idealDef_192 F) :
    SumStruct134 2 x := by
  refine hT _ x (hL F x fun v e hd _ => ?_)
  have core_arithmetic_eq_lem_15176 : v.asIdeal ^ (e - 1) ≠ ⊥ := pow_ne_zero _ v.ne_bot
  have hN : 0 < Ideal.absNorm (v.asIdeal ^ (e - 1)) := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 core_arithmetic_eq_lem_15176)
  refine ⟨0, Ideal.absNorm (v.asIdeal ^ (e - 1)), Ideal.absNorm_mem _, hN, ?_⟩
  rw [zero_pow hN.ne', sub_zero]
  exact Ideal.le_of_dvd hd hx

private theorem discr_abs_le_lem_36 : 1 ≤ |(discr F : ℝ)| := by
  have := Int.one_le_abs (discr_ne_zero F); exact_mod_cast this

private theorem ideal_norm_ideal_discr_le_lem_2 : (Ideal.absNorm (idealDef_192 F) : ℝ) ≤ |(discr F : ℝ)| ^ 2 := by
  have hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (discr F).natAbs := absNorm_differentIdeal F (𝓞 F)
  have coeff_ne_zero_of_val_lem : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) ≠ 0 := by
    rw [hD]; exact Int.natAbs_ne_zero.2 (discr_ne_zero F)
  have h_integral_hyp_2 : Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical ≤ Ideal.absNorm (differentIdeal ℤ (𝓞 F)) :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero coeff_ne_zero_of_val_lem) (Ideal.absNorm_dvd_absNorm_of_le Ideal.le_radical)
  have h : Ideal.absNorm (idealDef_192 F) ≤ (discr F).natAbs ^ 2 := by
    rw [idealDef_192, map_mul, ← hD, sq]; exact Nat.mul_le_mul_left _ h_integral_hyp_2
  calc (Ideal.absNorm (idealDef_192 F) : ℝ) ≤ (((discr F).natAbs ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
    _ = |(discr F : ℝ)| ^ 2 := by push_cast [Nat.cast_natAbs, Int.cast_abs]; rfl

private theorem ideal_ne_lem_20 : idealDef_192 F ≠ ⊥ := by
  intro h
  have := ideal_norm_ideal_discr_le_lem_2 (F := F)
  have h0 : Ideal.absNorm (idealDef_192 F) = 0 := Ideal.absNorm_eq_zero_iff.2 h
  have hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) ≠ 0 := by
    rw [absNorm_differentIdeal F (𝓞 F)]; exact Int.natAbs_ne_zero.2 (discr_ne_zero F)
  have hR : (differentIdeal ℤ (𝓞 F)).radical ≠ ⊥ := fun h' =>
    hD (Ideal.absNorm_eq_zero_iff.2 (le_bot_iff.1 (h' ▸ Ideal.le_radical)))
  have hD' : differentIdeal ℤ (𝓞 F) ≠ ⊥ := fun h' => hD (Ideal.absNorm_eq_zero_iff.2 h')
  exact mul_ne_zero hD' hR h

private theorem exp_eventually_lem_18 {θ : ℝ} (hθ : idealFinrankLogDef_2 2 F ≤ θ) :
    2 * Real.log |(discr F : ℝ)| + finrank ℚ F * Real.log (3 * finrankExpDef_4 F) ≤ finrank ℚ F * (θ / 2) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_log_le_hyp_836 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg core_arithmetic_eq_lem_3242
  have hR : 0 ≤ discrFinrankLogDef_4 F := div_nonneg (Real.log_nonneg discr_abs_le_lem_36) hd.le
  have hc : Real.log (3 * finrankExpDef_4 F) = Real.log 6 + 2 * Real.log (finrank ℚ F) + discrFinrankLogDef_4 F := by
    unfold finrankExpDef_4
    rw [show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F)) =
        6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_exp]
    push_cast; ring
  have core_arithmetic_eq_lem_23628 : Real.log 6 ≤ 5 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)]
  have diff_on_diff_exists_lem_8 : Real.log |(discr F : ℝ)| = finrank ℚ F * discrFinrankLogDef_4 F := by
    unfold discrFinrankLogDef_4; field_simp
  unfold idealFinrankLogDef_2 at hθ
  push_cast at hθ
  have key : 3 * discrFinrankLogDef_4 F + Real.log 6 + 2 * Real.log (finrank ℚ F) ≤ θ / 2 := by nlinarith
  rw [hc, diff_on_diff_exists_lem_8]
  nlinarith [mul_le_mul_of_nonneg_left key hd.le]

private theorem sum_le_lem_524 (hB : InfPlaceIdealNormIdealStruct18) (T : InfinitePlace F → ℝ) (hT : ∀ v, 0 < T v)
    (hsum : 2 * Real.log |(discr F : ℝ)| + finrank ℚ F * Real.log (3 * finrankExpDef_4 F) ≤
      ∑ v, (v.mult : ℝ) * Real.log (T v)) :
    ∃ u : 𝓞 F, u ∈ idealDef_192 F ∧ u ≠ 0 ∧ ∀ v : InfinitePlace F, T v / 3 ≤ v (u : F) ∧ v (u : F) ≤ T v := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 0 < finrankExpDef_4 F := by unfold finrankExpDef_4; positivity
  have h3μ : (0 : ℝ) < 3 * finrankExpDef_4 F := by positivity
  set N : InfinitePlace F → ℝ := fun v => T v / (3 * finrankExpDef_4 F) with h_step_hyp_57466
  have hN : ∀ v, 0 < N v := fun v => div_pos (hT v) h3μ
  have h_step_hyp_6248 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have mvpoly_poly_tot_deg_le_lem_206 : ((Ideal.absNorm (idealDef_192 F) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    have h1 : ∏ w, N w ^ w.mult = Real.exp (∑ w, (w.mult : ℝ) * Real.log (N w)) := by
      rw [Real.exp_sum]; refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul, Real.exp_log (hN w)]
    have h2 : ∑ w, (w.mult : ℝ) * Real.log (N w) =
        ∑ w, (w.mult : ℝ) * Real.log (T w) - finrank ℚ F * Real.log (3 * finrankExpDef_4 F) := by
      simp only [h_step_hyp_57466, Real.log_div (hT _).ne' h3μ.ne', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_hyp_6248]
    push_cast
    calc (Ideal.absNorm (idealDef_192 F) : ℝ) ≤ |(discr F : ℝ)| ^ 2 := ideal_norm_ideal_discr_le_lem_2
      _ ≤ _ := by
        rw [h1, h2, ← Real.exp_log (pow_pos (one_pos.trans_le discr_abs_le_lem_36) 2), Real.log_pow]
        exact Real.exp_le_exp.2 (by push_cast; linarith)
  obtain ⟨u, hu, hw⟩ := hB F ((idealDef_192 F : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) N
    (FractionalIdeal.coeIdeal_ne_zero.2 ideal_ne_lem_20) hN (by rw [FractionalIdeal.coeIdeal_absNorm]; exact mvpoly_poly_tot_deg_le_lem_206)
  obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hb : ∀ v : InfinitePlace F, T v / 3 ≤ v (y : F) ∧ v (y : F) ≤ T v := by
    intro v
    have core_arithmetic_eq_lem_15176 := hw v
    have e1 : finrankExpDef_4 F * N v = T v / 3 := by simp only [h_step_hyp_57466]; field_simp
    have e2 : 3 * finrankExpDef_4 F * N v = T v := by simp only [h_step_hyp_57466]; field_simp
    exact ⟨e1 ▸ core_arithmetic_eq_lem_15176.1, e2 ▸ core_arithmetic_eq_lem_15176.2⟩
  refine ⟨y, hy, ?_, hb⟩
  rintro rfl
  have v0 := (hb (Classical.arbitrary (InfinitePlace F))).1
  simp at v0
  linarith [hT (Classical.arbitrary (InfinitePlace F))]

private theorem matrix_linear_ne_zero_lem_146 {x : 𝓞 F} (hx : x ≠ 0) : (x : F) ≠ 0 := by exact_mod_cast hx

private theorem inf_place_log_ne_zero_lem {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (matrix_linear_ne_zero_lem_146 hx)

private theorem witt_subspace_le_of_inf_place_log_lem {x : 𝓞 F} (hx : x ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, Real.log (v (x : F)) ≤ c) : logHeightFinrankDef_2 x ≤ c :=
  log_le_of_inf_place_lem_30 hc fun v => (Real.log_le_iff_le_exp (inf_place_log_ne_zero_lem hx v)).1 (h v)

private theorem log_eq_of_inf_place_lem_4 (v : InfinitePlace F) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (v ((x * y : 𝓞 F) : F)) = Real.log (v (x : F)) + Real.log (v (y : F)) := by
  have e : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := by norm_cast
  rw [e, map_mul, Real.log_mul (inf_place_log_ne_zero_lem hx v).ne' (inf_place_log_ne_zero_lem hy v).ne']

private theorem log_eq_of_inf_place_lem_6 (v : InfinitePlace F) (x : 𝓞 F) (n : ℕ) :
    Real.log (v ((x ^ n : 𝓞 F) : F)) = n * Real.log (v (x : F)) := by
  have e : ((x ^ n : 𝓞 F) : F) = (x : F) ^ n := by norm_cast
  rw [e, map_pow, Real.log_pow]

private theorem log_le_of_exp_lem_28 {z s : ℝ} (hz : 0 < z) (h : Real.exp s / 3 ≤ z ∧ z ≤ Real.exp s) :
    s - Real.log 3 ≤ Real.log z ∧ Real.log z ≤ s := by
  constructor
  · rw [Real.le_log_iff_exp_le hz, Real.exp_sub, Real.exp_log (by norm_num)]; exact h.1
  · rw [Real.log_le_iff_le_exp hz]; exact h.2

private theorem witt_subspace_eq_lem_306 (r : ℕ) (j : Fin 3) : WittSubspaceNs76.mvpolyPolyIdealDef (.inr j : WittSubspaceNs76 r) = ![1, 2, r + 2, 7, 7] := rfl

private theorem witt_subspace_eq_lem_2920 (r : ℕ) (j : Fin 3) :
    WittSubspaceNs76.polynomialRingsDef_520 (.inr j : WittSubspaceNs76 r) = ![1, 1, 1, 1, 2, r + 2] := by
  ext s; fin_cases s <;> rfl

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_116 (a b : 𝓞 F) (r : ℕ) (j : Fin 3) (t : Fin 5 → 𝓞 F) :
    (∀ s, aeval (matrixDef_458 a b t) (WittSubspaceNs76.sum_eq_lem_32 (.inr j : WittSubspaceNs76 r) s) =
      ![![a, b, a + b] j, ![b, a, a] j, ![a, b, a + b] j, t 0, t 1, t 2] s) ∧
    aeval (matrixDef_458 a b t) (WittSubspaceNs76.mvpolyPolyAbsDef_2 (.inr j : WittSubspaceNs76 r)) = t 2 * ![a, b, a + b] j - t 0 ^ r * (t 1 * ![b, a, a] j) := by
  constructor
  · intro s
    fin_cases s <;> fin_cases j <;>
      simp [WittSubspaceNs76.sum_eq_lem_32, WittSubspaceNs76.computable_eq_lem_10, WittSubspaceNs76.snd, WittSubspaceNs76.top, WittSubspaceNs76.shift, WittSubspaceNs76.matrixDef_10, WittSubspaceNs76.coreArithmeticDef_646, matrixDef_458]
  · fin_cases j <;> simp [WittSubspaceNs76.mvpolyPolyAbsDef_2, WittSubspaceNs76.computable_eq_lem_10, WittSubspaceNs76.snd, WittSubspaceNs76.top, WittSubspaceNs76.tensor_liouville_prop_lem_2, WittSubspaceNs76.shift, WittSubspaceNs76.matrixDef_10,
      WittSubspaceNs76.coreArithmeticDef_646, WittSubspaceNs76.e, WittSubspaceNs76.k, matrixDef_458]

private theorem prime_spectrum_le_lem_4 {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : CoreArithmeticValuesNs x θ a b) (j : Fin 3) :
    ![a, b, a + b] j ≠ 0 ∧ ![b, a, a] j ≠ 0 ∧ logHeightFinrankDef_2 (![a, b, a + b] j) ≤ θ ∧ logHeightFinrankDef_2 (![b, a, a] j) ≤ θ ∧
    ![a, b, a + b] j ∈ idealDef_192 F ∧ ![b, a, a] j ∈ idealDef_192 F ∧
    ∀ v : InfinitePlace F, (∀ i, v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) →
      v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![b, a, a] j : 𝓞 F) : F) ∧
      Real.exp (θ - 4) ≤ v ((![b, a, a] j : 𝓞 F) : F) := by
  obtain ⟨⟨_, coeff_ne_zero_of_val_lem⟩, ⟨ha, hb'⟩, ⟨hla, hlb, val_fld_5684, _⟩, IsSumExistsPred28⟩ := hb
  have ha0 : a ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by rw [h]; ring)
  have polynomial_rings_eq_lem_496 : b ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by rw [h]; ring)
  have h_eq_hyp_1056 : a + b ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by rw [h]; ring)
  have h_mem_hyp_3306 : a + b ∈ idealDef_192 F := Ideal.add_mem _ ha hb'
  have matrix_linear_eq_lem_9940 : Real.exp (θ - 4) ≤ Real.exp (θ - 3) := Real.exp_le_exp.2 (by linarith)
  fin_cases j
  · refine ⟨ha0, polynomial_rings_eq_lem_496, hla, hlb, ha, hb', fun v core_arithmetic_eq_lem_15176 => ?_⟩
    have h1 : v (a : F) ≤ v (b : F) := core_arithmetic_eq_lem_15176 1
    exact ⟨h1, matrix_linear_eq_lem_9940.trans ((IsSumExistsPred28 v).trans (max_eq_right h1).le)⟩
  · refine ⟨polynomial_rings_eq_lem_496, ha0, hlb, hla, hb', ha, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    have h1 : v (b : F) ≤ v (a : F) := core_arithmetic_eq_lem_15176 0
    exact ⟨h1, matrix_linear_eq_lem_9940.trans ((IsSumExistsPred28 v).trans (max_eq_left h1).le)⟩
  · refine ⟨h_eq_hyp_1056, ha0, val_fld_5684, hla, h_mem_hyp_3306, ha, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    have h0 : v ((a + b : 𝓞 F) : F) ≤ v (a : F) := core_arithmetic_eq_lem_15176 0
    have h_eq_hyp_6180 : v (b : F) ≤ v ((a + b : 𝓞 F) : F) + v (a : F) := by
      have h := v.1.add_le ((a + b : 𝓞 F) : F) (-(a : F))
      have e : ((a + b : 𝓞 F) : F) + -(a : F) = (b : F) := by push_cast; ring
      rw [e, AbsoluteValue.map_neg] at h
      exact h
    have he : 2 * Real.exp (θ - 4) ≤ Real.exp (θ - 3) := by
      rw [show θ - 3 = (θ - 4) + 1 by ring, Real.exp_add]
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith [Real.exp_pos (θ - 4)]
    have hmax : max (v (a : F)) (v (b : F)) ≤ 2 * v (a : F) := max_le (by linarith [apply_nonneg v (a : F)])
      (by linarith)
    refine ⟨h0, ?_⟩
    have := (IsSumExistsPred28 v).trans hmax
    show Real.exp (θ - 4) ≤ v (a : F)
    linarith

private theorem inf_place_log_prop_of_sum_lem {l : 𝓞 F} (hl : l ≠ 0) :
    0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) := by
  have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) =
      Real.log (∏ v : InfinitePlace F, v (l : F) ^ v.mult) := by
    rw [Real.log_prod (fun v _ => pow_ne_zero _ (inf_place_log_ne_zero_lem hl v).ne')]
    exact Finset.sum_congr rfl fun v _ => (Real.log_pow _ _).symm
  have hn : (1 : ℤ) ≤ |Algebra.norm ℤ l| := Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hl)
  have hn' : (1 : ℝ) ≤ |((Algebra.norm ℚ (l : F) : ℚ) : ℝ)| := by
    rw [← Algebra.coe_norm_int]; exact_mod_cast hn
  rw [e, InfinitePlace.prod_eq_abs_norm]
  exact Real.log_nonneg (by push_cast; exact hn')

theorem witt_subspace_eq_lem_3008 : IsWittSubspaceEqPred1126 := by
  intro hR hT hL hB F _ _ x θ a b r j hr h_norm_le_hyp_48 hb
  obtain ⟨h_ne_zero_hyp_608, h_ne_zero_hyp_656, hll, hll', hlm, h_step_hyp_5274, artin_galois_exists_of_submodule_matrix_lem⟩ := prime_spectrum_le_lem_4 hb j
  have h_step_hyp_52620 : idealFinrankLogDef_2 2 F ≤ θ := hb.le.2.2.2
  have sumDef_264 := fun t => (polynomial_rings_prop_of_mvpoly_poly_lem_116 (F := F) a b r j t).1
  have hrel := fun t => (polynomial_rings_prop_of_mvpoly_poly_lem_116 (F := F) a b r j t).2
  set l : 𝓞 F := ![a, b, a + b] j
  set l' : 𝓞 F := ![b, a, a] j
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have norm_le_lem_480 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h_ne_zero_hyp_2022 : 0 ≤ θ := by linarith
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_hyp_6248 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hA : ∀ v : InfinitePlace F, Real.log (v (l : F)) ≤ θ := fun v =>
    (Real.log_le_iff_le_exp (inf_place_log_ne_zero_lem h_ne_zero_hyp_608 v)).2 (exp_le_of_inf_place_lem_2 hll v)
  have hA' : ∀ v : InfinitePlace F, Real.log (v (l' : F)) ≤ θ := fun v =>
    (Real.log_le_iff_le_exp (inf_place_log_ne_zero_lem h_ne_zero_hyp_656 v)).2 (exp_le_of_inf_place_lem_2 hll' v)
  have h_le_hyp_5902 : θ / r ≤ θ / 2 := div_le_div_of_nonneg_left h_ne_zero_hyp_2022 (by norm_num) norm_le_lem_480
  have h_sum_hyp_202 : finrank ℚ F * (θ / 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Real.exp (θ - (θ - Real.log (v (l : F))) / r)) := by
    simp only [Real.log_exp]
    have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - (θ - Real.log (v (l : F))) / r) =
        finrank ℚ F * (θ - θ / r) + (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F))) / r := by
      rw [Finset.sum_div, ← h_step_hyp_6248, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      field_simp
      ring
    rw [e]
    have h2 : 0 ≤ (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F))) / r :=
      div_nonneg (inf_place_log_prop_of_sum_lem h_ne_zero_hyp_608) hr0.le
    have h3 := mul_le_mul_of_nonneg_left (show θ / 2 ≤ θ - θ / r by linarith) hd.le
    linarith
  have h_finrank_hyp_16 : finrank ℚ F * (θ / 2) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Real.exp (2 * θ - Real.log (v (l : F)))) := by
    simp only [Real.log_exp]
    calc finrank ℚ F * (θ / 2) ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * θ := by
          rw [← Finset.sum_mul, h_step_hyp_6248]; nlinarith
      _ ≤ _ := Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (by linarith [hA v]) (Nat.cast_nonneg _)
  obtain ⟨t0, h_step_hyp_13482, h_ne_zero_hyp_76, matrix_linear_exists_lem_1318⟩ := sum_le_lem_524 hB (fun v => Real.exp (θ - (θ - Real.log (v (l : F))) / r))
    (fun v => Real.exp_pos _) ((exp_eventually_lem_18 h_step_hyp_52620).trans h_sum_hyp_202)
  obtain ⟨μ, hμm, h_ne_zero_hyp_732, hμ⟩ := sum_le_lem_524 hB (fun v => Real.exp (2 * θ - Real.log (v (l : F))))
    (fun v => Real.exp_pos _) ((exp_eventually_lem_18 h_step_hyp_52620).trans h_finrank_hyp_16)
  have hτ : ∀ v : InfinitePlace F, θ - (θ - Real.log (v (l : F))) / r - Real.log 3 ≤ Real.log (v (t0 : F)) ∧
      Real.log (v (t0 : F)) ≤ θ - (θ - Real.log (v (l : F))) / r := fun v =>
    log_le_of_exp_lem_28 (inf_place_log_ne_zero_lem h_ne_zero_hyp_76 v) (matrix_linear_exists_lem_1318 v)
  have hm : ∀ v : InfinitePlace F, 2 * θ - Real.log (v (l : F)) - Real.log 3 ≤ Real.log (v (μ : F)) ∧
      Real.log (v (μ : F)) ≤ 2 * θ - Real.log (v (l : F)) := fun v => log_le_of_exp_lem_28 (inf_place_log_ne_zero_lem h_ne_zero_hyp_732 v) (hμ v)
  have hq : ∀ v : InfinitePlace F, 0 ≤ (θ - Real.log (v (l : F))) / r := fun v =>
    div_nonneg (by linarith [hA v]) hr0.le
  have hqr : ∀ v : InfinitePlace F, (r : ℝ) * ((θ - Real.log (v (l : F))) / r) = θ - Real.log (v (l : F)) :=
    fun v => mul_div_cancel₀ _ hr0.ne'
  have h_step_hyp_4904 : μ * l ≠ 0 := mul_ne_zero h_ne_zero_hyp_732 h_ne_zero_hyp_608
  have core_arithmetic_le_lem_1142 : μ * t0 ^ r * l' ≠ 0 := mul_ne_zero (mul_ne_zero h_ne_zero_hyp_732 (pow_ne_zero _ h_ne_zero_hyp_76)) h_ne_zero_hyp_656
  have h_finrank_log_le_hyp_2 : ∀ v : InfinitePlace F,
      Real.log (v ((μ * l : 𝓞 F) : F)) = Real.log (v (μ : F)) + Real.log (v (l : F)) := fun v =>
    log_eq_of_inf_place_lem_4 v h_ne_zero_hyp_732 h_ne_zero_hyp_608
  have h_card_le_hyp_258 : ∀ v : InfinitePlace F, Real.log (v ((μ * t0 ^ r * l' : 𝓞 F) : F)) =
      Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)) := fun v => by
    rw [log_eq_of_inf_place_lem_4 v (mul_ne_zero h_ne_zero_hyp_732 (pow_ne_zero _ h_ne_zero_hyp_76)) h_ne_zero_hyp_656, log_eq_of_inf_place_lem_4 v h_ne_zero_hyp_732 (pow_ne_zero _ h_ne_zero_hyp_76),
      log_eq_of_inf_place_lem_6]
  have h_eq_hyp_590 : ∀ v : InfinitePlace F, (r : ℝ) * Real.log (v (t0 : F)) ≤ r * θ - (θ - Real.log (v (l : F))) ∧
      r * θ - (θ - Real.log (v (l : F))) - r * Real.log 3 ≤ r * Real.log (v (t0 : F)) := by
    intro v
    have h1 := mul_le_mul_of_nonneg_left (hτ v).2 hr0.le
    have h2 := mul_le_mul_of_nonneg_left (hτ v).1 hr0.le
    rw [mul_sub, hqr v] at h1
    rw [mul_sub, mul_sub, hqr v] at h2
    exact ⟨h1, h2⟩
  have h_eq_hyp_2556 : logHeightFinrankDef_2 t0 ≤ θ := witt_subspace_le_of_inf_place_log_lem h_ne_zero_hyp_76 h_ne_zero_hyp_2022 fun v => by linarith [(hτ v).2, hq v]
  have h_step_hyp_4140 : logHeightFinrankDef_2 (μ * l) ≤ 2 * θ := witt_subspace_le_of_inf_place_log_lem h_step_hyp_4904 (by linarith) fun v => by
    rw [h_finrank_log_le_hyp_2]; linarith [(hm v).2]
  have hln : logHeightFinrankDef_2 (μ * t0 ^ r * l') ≤ (r + 2) * θ := witt_subspace_le_of_inf_place_log_lem core_arithmetic_le_lem_1142 (mul_nonneg (by positivity) h_ne_zero_hyp_2022) fun v => by
    rw [h_card_le_hyp_258]; nlinarith [(hm v).2, (h_eq_hyp_590 v).1, hA' v]
  have matrix_linear_le_lem_796 : ∀ v : InfinitePlace F, v ((1 : 𝓞 F) : F) ≤ Real.exp (((7 : ℕ) : ℝ) * θ) := fun v => by
    have e : ((1 : 𝓞 F) : F) = 1 := by norm_cast
    rw [e, map_one]; exact Real.one_le_exp (by positivity)
  have witt_subspace_eq_zero_lem_174 : ∀ v : InfinitePlace F, v ((0 : 𝓞 F) : F) ≤ Real.exp (((7 : ℕ) : ℝ) * θ) := fun v => by
    have e : ((0 : 𝓞 F) : F) = 0 := by norm_cast
    rw [e, map_zero]; exact (Real.exp_pos _).le
  refine ⟨![t0, μ * l, μ * t0 ^ r * l', 1, 0], ⟨⟨rfl, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i
    rw [witt_subspace_eq_lem_306]
    fin_cases i
    · show SumStruct134 2 t0 ∧ logHeightFinrankDef_2 t0 ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨witt_subspace_prop_lem_324 hT hL h_step_hyp_13482, by rw [Nat.cast_one, one_mul]; exact h_eq_hyp_2556⟩
    · show SumStruct134 2 (μ * l) ∧ logHeightFinrankDef_2 (μ * l) ≤ ((2 : ℕ) : ℝ) * θ
      exact ⟨witt_subspace_prop_lem_324 hT hL (Ideal.mul_mem_left _ _ hlm), by push_cast; exact h_step_hyp_4140⟩
    · show SumStruct134 2 (μ * t0 ^ r * l') ∧ logHeightFinrankDef_2 (μ * t0 ^ r * l') ≤ ((r + 2 : ℕ) : ℝ) * θ
      exact ⟨witt_subspace_prop_lem_324 hT hL (Ideal.mul_mem_left _ _ h_step_hyp_5274), by push_cast; exact hln⟩
    · show SumStruct134 2 (1 : 𝓞 F) ∧ logHeightFinrankDef_2 (1 : 𝓞 F) ≤ ((7 : ℕ) : ℝ) * θ
      exact ⟨by simpa using (hR (𝓞 F) 2).1 1, log_le_of_inf_place_lem_30 (by positivity) matrix_linear_le_lem_796⟩
    · show SumStruct134 2 (0 : 𝓞 F) ∧ logHeightFinrankDef_2 (0 : 𝓞 F) ≤ ((7 : ℕ) : ℝ) * θ
      exact ⟨witt_subspace_prop_lem_324 hT hL (Ideal.zero_mem _), log_le_of_inf_place_lem_30 (by positivity) witt_subspace_eq_zero_lem_174⟩
  · rw [hrel]
    show μ * t0 ^ r * l' * l - t0 ^ r * (μ * l * l') = 0
    ring
  · intro s
    rw [sumDef_264, witt_subspace_eq_lem_2920]
    fin_cases s
    · show l ≠ 0 ∧ logHeightFinrankDef_2 l ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨h_ne_zero_hyp_608, by rw [Nat.cast_one, one_mul]; exact hll⟩
    · show l' ≠ 0 ∧ logHeightFinrankDef_2 l' ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨h_ne_zero_hyp_656, by rw [Nat.cast_one, one_mul]; exact hll'⟩
    · show l ≠ 0 ∧ logHeightFinrankDef_2 l ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨h_ne_zero_hyp_608, by rw [Nat.cast_one, one_mul]; exact hll⟩
    · show t0 ≠ 0 ∧ logHeightFinrankDef_2 t0 ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨h_ne_zero_hyp_76, by rw [Nat.cast_one, one_mul]; exact h_eq_hyp_2556⟩
    · show μ * l ≠ 0 ∧ logHeightFinrankDef_2 (μ * l) ≤ ((2 : ℕ) : ℝ) * θ
      exact ⟨h_step_hyp_4904, by push_cast; exact h_step_hyp_4140⟩
    · show μ * t0 ^ r * l' ≠ 0 ∧ logHeightFinrankDef_2 (μ * t0 ^ r * l') ≤ ((r + 2 : ℕ) : ℝ) * θ
      exact ⟨core_arithmetic_le_lem_1142, by push_cast; exact hln⟩
  · intro v core_arithmetic_eq_lem_15176 o
    obtain ⟨h_step_hyp_12828, h_val_hyp_28⟩ := artin_galois_exists_of_submodule_matrix_lem v core_arithmetic_eq_lem_15176
    have hAB : Real.log (v (l : F)) ≤ Real.log (v (l' : F)) := Real.log_le_log (inf_place_log_ne_zero_lem h_ne_zero_hyp_608 v) h_step_hyp_12828
    have val_fld_3474 : θ - 4 ≤ Real.log (v (l' : F)) := (Real.le_log_iff_exp_le (inf_place_log_ne_zero_lem h_ne_zero_hyp_656 v)).2 h_val_hyp_28
    have h_log_le_hyp_354 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
    have h_log_le_hyp_564 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h_sum_eq_hyp_28 : (r : ℝ) * Real.log 3 ≤ 2 * r := by nlinarith
    have h_step_hyp_56714 : (θ - Real.log (v (l : F))) / r ≤ θ - Real.log (v (l : F)) := by
      nlinarith [hqr v, hq v, mul_nonneg (show (0 : ℝ) ≤ r - 1 by linarith) (hq v)]
    have ho : ∀ s, o s = ![θ - Real.log (v (l : F)), θ - Real.log (v (l' : F)), θ - Real.log (v (l : F)),
        θ - Real.log (v (t0 : F)), 2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F))),
        (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)))] s := by
      intro s
      show logInfPlaceDef (.inr j : WittSubspaceNs76 r) θ a b ![t0, μ * l, μ * t0 ^ r * l', 1, 0] v s = _
      unfold logInfPlaceDef
      rw [sumDef_264, witt_subspace_eq_lem_2920]
      fin_cases s
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l : F)) = θ - Real.log (v (l : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l' : F)) = θ - Real.log (v (l' : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l : F)) = θ - Real.log (v (l : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (t0 : F)) = θ - Real.log (v (t0 : F)); push_cast; ring
      · show ((2 : ℕ) : ℝ) * θ - Real.log (v ((μ * l : 𝓞 F) : F)) =
          2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F)))
        rw [h_finrank_log_le_hyp_2]; push_cast; ring
      · show ((r + 2 : ℕ) : ℝ) * θ - Real.log (v ((μ * t0 ^ r * l' : 𝓞 F) : F)) =
          (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)))
        rw [h_card_le_hyp_258]; push_cast; ring
    have h0 : o 0 = θ - Real.log (v (l : F)) := ho 0
    have h1 : o 1 = θ - Real.log (v (l' : F)) := ho 1
    have h2 : o 2 = θ - Real.log (v (l : F)) := ho 2
    have h3 : o 3 = θ - Real.log (v (t0 : F)) := ho 3
    have h4 : o 4 = 2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F))) := ho 4
    have h5 : o 5 = (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F))) := ho 5
    have h_step_hyp_32584 := hτ v
    have h_cont_hyp_126 := hm v
    have h_eq_hyp_2120 := h_eq_hyp_590 v
    have hqv := hq v
    have hAv := hA v
    have h_step_hyp_60218 := hA' v
    refine ⟨⟨fun s => ?_, ⟨?_, ?_, fun _ => ?_⟩, ?_, ⟨?_, ?_, ?_, fun h => (Bool.false_ne_true h).elim⟩⟩, ?_, ?_⟩
    · fin_cases s
      · show 0 ≤ o 0; rw [h0]; linarith
      · show 0 ≤ o 1; rw [h1]; linarith
      · show 0 ≤ o 2; rw [h2]; linarith
      · show 0 ≤ o 3; rw [h3]; linarith
      · show 0 ≤ o 4; rw [h4]; linarith
      · show 0 ≤ o 5; rw [h5]; linarith
    · rw [h0, h1]; linarith
    · rw [h1, h2]; linarith
    · rw [h0, h2]
    · show ((1 : ℕ) : ℝ) * (o 5 + o 2) = ((r : ℕ) : ℝ) * o 3 + ((1 : ℕ) : ℝ) * (o 4 + o 1)
      rw [h5, h2, h3, h4, h1]; push_cast; ring
    · rw [h0, h1, h2, h3]; linarith
    · rw [h0, h1, h2, h4]; linarith
    · rw [h0, h1, h2, h5]; linarith
    · rw [h1]; linarith
    · rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]; linarith

end Arithmetic2.Flat.CoreArithmeticNs6
