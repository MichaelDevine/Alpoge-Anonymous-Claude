import Proofs.WittSubspace.OneWittSubspaceNs76
import Proofs.WittSubspace.Data2IdealNormIdeal
import Proofs.CoreArithmetic.Data2ExpLt4
import Proofs.CoreArithmetic.Data2LogAbsEq
import Proofs.WittSubspace.WittSubspaceNs82InfPlaceLog
import Proofs.WittSubspace.FAuxFinPlaceIdeal

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic2.Flat.One
open NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module IsDedekindDomain

namespace WittSubspaceNs28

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

omit [NumberField F] in
private theorem inf_place_log_ne_zero_lem {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (by exact_mod_cast hx)

omit [NumberField F] in
private theorem prime_spectrum_ideal_norm_ne_zero_of_inf_place_lem (v : InfinitePlace F) (x : F) : 0 ≤ v x :=
  (norm_nonneg _).trans_eq (InfinitePlace.norm_embedding_eq v x)

omit [NumberField F] in
private theorem inf_place_sum_le_lem (v : InfinitePlace F) (x y : F) : v (x - y) ≤ v x + v y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    map_sub]
  exact norm_sub_le _ _

omit [NumberField F] in
private theorem inf_place_exp_le_lem_4 (v : InfinitePlace F) (x : F) : v (2 * x) = 2 * v x := by
  rw [map_mul]
  congr 1
  rw [← InfinitePlace.norm_embedding_eq, map_ofNat]
  norm_num

private theorem exp_le_lem_626 : (12 : ℝ) ≤ Real.exp 5 := by
  have h := Real.add_one_le_exp (5 / 2 : ℝ)
  have e : Real.exp 5 = Real.exp (5 / 2) * Real.exp (5 / 2) := by rw [← Real.exp_add]; norm_num
  nlinarith

private theorem inf_place_le_of_finrank_lem (hB : InfPlaceIdealNormIdealStruct18) {c : 𝓞 F} (hc : c ≠ 0) (T : InfinitePlace F → ℝ)
    (hT : ∀ v, 0 < T v)
    (hsum : finrank ℚ F * (Real.log (3 * finrankExpDef_4 F) + logNorm c) ≤ ∑ v, (v.mult : ℝ) * Real.log (T v)) :
    ∃ u : 𝓞 F, c ∣ u ∧ u ≠ 0 ∧ ∀ v : InfinitePlace F, T v / 3 ≤ v (u : F) ∧ v (u : F) ≤ T v := by
  have hμ : 0 < finrankExpDef_4 F := by linarith [(Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.core_arithmetic_eq_lem_15086 F).2.1]
  have h3μ : (0 : ℝ) < 3 * finrankExpDef_4 F := by positivity
  set N : InfinitePlace F → ℝ := fun v => T v / (3 * finrankExpDef_4 F) with h_step_hyp_57466
  have hN : ∀ v, 0 < N v := fun v => div_pos (hT v) h3μ
  have h_step_hyp_6248 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : Ideal.span {c} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hnorm : ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) = Real.exp (finrank ℚ F * logNorm c) := by
    have hpos : (0 : ℝ) < |((Algebra.norm ℤ c : ℤ) : ℝ)| :=
      abs_pos.2 (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hc)
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs,
      ← Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.CoreArithmeticNs1100.finrank_log_abs_eq_lem c hc, Real.exp_log hpos]
  have mvpoly_poly_tot_deg_le_lem_206 : ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    have h1 : ∏ w, N w ^ w.mult = Real.exp (∑ w, (w.mult : ℝ) * Real.log (N w)) := by
      rw [Real.exp_sum]; refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul, Real.exp_log (hN w)]
    have h2 : ∑ w, (w.mult : ℝ) * Real.log (N w) =
        ∑ w, (w.mult : ℝ) * Real.log (T w) - finrank ℚ F * Real.log (3 * finrankExpDef_4 F) := by
      simp only [h_step_hyp_57466, Real.log_div (hT _).ne' h3μ.ne', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_hyp_6248]
    rw [hnorm, h1, h2]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨u, hu, hw⟩ := hB F ((Ideal.span {c} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) N
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) hN
    (by rw [FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]; exact mvpoly_poly_tot_deg_le_lem_206)
  obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hb : ∀ v : InfinitePlace F, T v / 3 ≤ v (y : F) ∧ v (y : F) ≤ T v := by
    intro v
    have core_arithmetic_eq_lem_15176 := hw v
    have e1 : finrankExpDef_4 F * N v = T v / 3 := by simp only [h_step_hyp_57466]; field_simp
    have e2 : 3 * finrankExpDef_4 F * N v = T v := by simp only [h_step_hyp_57466]; field_simp
    exact ⟨e1 ▸ core_arithmetic_eq_lem_15176.1, e2 ▸ core_arithmetic_eq_lem_15176.2⟩
  refine ⟨y, Ideal.mem_span_singleton.1 hy, ?_, hb⟩
  rintro rfl
  have v0 := (hb (Classical.arbitrary (InfinitePlace F))).1
  simp at v0
  linarith [hT (Classical.arbitrary (InfinitePlace F))]

end WittSubspaceNs28

open WittSubspaceNs28 in
theorem witt_subspace_eq_lem_488 : IsCoreArithmeticEqPred2348 := by
  intro hB F _ _ x Δ ν hx0 hx1 hΔ hν h_step_hyp_15926
  have hP : Arithmetic2.WittSubspaceNs82.InfPlaceIdealNormIdealStruct14 := Arithmetic2.WittSubspaceNs82.witt_subspace_ne_zero_lem_198 Arithmetic2.F.finrank_lt_lem_66
  have hC := Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.core_arithmetic_eq_lem_15086
  have hμ : 2 ≤ finrankExpDef_4 F := (hC F).2.1
  have h3μ : (0 : ℝ) < 3 * finrankExpDef_4 F := by linarith
  have h_step_hyp_6248 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h2 : (2 : 𝓞 F) ≠ 0 := fun h0 => two_ne_zero (α := F) (by exact_mod_cast congrArg (fun z : 𝓞 F => (z : F)) h0)
  have norm_le_lem_26 : ((2 : 𝓞 F) : F) = 2 := by norm_cast
  obtain ⟨p, q, polynomial_rings_eq_lem_1442, hx⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hq : q ≠ 0 := nonZeroDivisors.ne_zero polynomial_rings_eq_lem_1442
  have hxe : x = (p : F) / q := hx.symm
  subst hxe
  have hQ : (q : F) ≠ 0 := by exact_mod_cast hq
  have hp : p ≠ 0 := by rintro rfl; apply hx0; simp
  obtain ⟨p₁, q₁, hq₁, hpq, hM, -⟩ := Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.witt_subspace_prop_lem_960 hB hP hC F p q hq
  have h_eq_hyp_1186 : (p₁ : F) * q = q₁ * p := by exact_mod_cast hpq
  have hQ₁ : (q₁ : F) ≠ 0 := by exact_mod_cast hq₁
  have hp₁ : p₁ ≠ 0 := by
    rintro rfl
    apply hp
    have : q₁ * p = 0 := by rw [← hpq]; ring
    exact (mul_eq_zero.1 this).resolve_left hq₁
  have hxF : (p : F) / q = (p₁ : F) / q₁ := by
    rw [div_eq_div_iff hQ hQ₁]; linear_combination -h_eq_hyp_1186
  have h_ne_zero_hyp_1048 : q₁ - p₁ ≠ 0 := by
    intro h0
    apply hx1
    have e : (p₁ : F) = q₁ := by rw [sub_eq_zero] at h0; exact_mod_cast h0.symm
    rw [hxF, e, div_self hQ₁]
  set h := AbcStatement.ht ((p : F) / q) with hh
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := by rw [hh]; unfold AbcStatement.ht; positivity
  have h_log_le_hyp_310 : 0 ≤ Real.log (3 * finrankExpDef_4 F) := Real.log_nonneg (by linarith)
  have h_le_hyp_6980 : 0 ≤ logHeightFinrankDef_2 Δ := Real.log_nonneg (le_max_left _ _)
  have h_lt_hyp_468 : 0 ≤ ν := by linarith
  set θ := h + ν with hθ
  have h_ne_zero_hyp_2022 : 0 ≤ θ := by linarith
  obtain ⟨M, h_step_hyp_22732⟩ : ∃ M : InfinitePlace F → ℝ, M = fun w => max (w (p₁ : F)) (w (q₁ : F)) := ⟨_, rfl⟩
  have h_step_hyp_49394 : ∀ w, M w = max (w (p₁ : F)) (w (q₁ : F)) := fun w => by rw [h_step_hyp_22732]
  have prop_fld_1538 : ∀ w, 0 < M w := fun w => by rw [h_step_hyp_49394]; exact lt_max_of_lt_right (inf_place_log_ne_zero_lem hq₁ w)
  have hP₁ : ∀ w, w (p₁ : F) ≤ M w := fun w => by rw [h_step_hyp_49394]; exact le_max_left _ _
  have h_step_hyp_29538 : ∀ w, w (q₁ : F) ≤ M w := fun w => by rw [h_step_hyp_49394]; exact le_max_right _ _
  have hM3 : ∀ w, M w ≤ 3 * finrankExpDef_4 F * Real.exp h := fun w => by rw [h_step_hyp_49394]; exact (hM w).2
  have h_finrank_hyp_16 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w) ≤
      finrank ℚ F * (Real.log (3 * finrankExpDef_4 F) + h) := by
    rw [← h_step_hyp_6248, Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have e : Real.log (3 * finrankExpDef_4 F) + h = Real.log (3 * finrankExpDef_4 F * Real.exp h) := by
      rw [Real.log_mul h3μ.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [e]
    exact Real.log_le_log (prop_fld_1538 w) (hM3 w)
  have h_eq_hyp_2552 := Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.finrank_lt_lem_14 F Δ Δ hΔ hΔ
  have h4 : Real.log 4 ≤ 2 * Real.log (3 * finrankExpDef_4 F) := by
    have := Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ (3 * finrankExpDef_4 F) ^ 2 by nlinarith)
    rw [Real.log_pow] at this; push_cast at this; linarith
  obtain ⟨u, h_step_hyp_52116, hu0, combinatoricsGraphDef_132⟩ := inf_place_le_of_finrank_lem hB hΔ (fun w => Real.exp θ / (4 * M w))
      (fun w => div_pos (Real.exp_pos _) (by linarith [prop_fld_1538 w])) (by
    have e : ∀ w : InfinitePlace F, (w.mult : ℝ) * Real.log (Real.exp θ / (4 * M w)) =
        (w.mult : ℝ) * (θ - Real.log 4) - (w.mult : ℝ) * Real.log (M w) := fun w => by
      rw [Real.log_div (Real.exp_pos _).ne' (by linarith [prop_fld_1538 w]), Real.log_exp,
        Real.log_mul (by norm_num) (prop_fld_1538 w).ne']; ring
    rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_sub_distrib, ← Finset.sum_mul, h_step_hyp_6248]
    have core_arithmetic_prop_lem_2620 : (Real.log (3 * finrankExpDef_4 F) + logNorm Δ) + (Real.log (3 * finrankExpDef_4 F) + h) ≤
        θ - Real.log 4 := by linarith [h_eq_hyp_2552.2.1]
    nlinarith [mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 hd.le])
  have h_step_hyp_47216 : ∀ (w : InfinitePlace F) (z : 𝓞 F), w (z : F) ≤ 4 * M w →
      w ((u * z : 𝓞 F) : F) ≤ Real.exp θ := by
    intro w z hz
    have e : ((u * z : 𝓞 F) : F) = (u : F) * z := by norm_cast
    rw [e, map_mul]
    calc w (u : F) * w (z : F) ≤ (Real.exp θ / (4 * M w)) * (4 * M w) :=
          mul_le_mul (combinatoricsGraphDef_132 w).2 hz (prime_spectrum_ideal_norm_ne_zero_of_inf_place_lem w _) (by have := prop_fld_1538 w; positivity)
      _ = Real.exp θ := div_mul_cancel₀ _ (mul_pos four_pos (prop_fld_1538 w)).ne'
  have hbq : ∀ w : InfinitePlace F, w ((q₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by linarith [h_step_hyp_29538 w, prop_fld_1538 w]
  have h_step_hyp_11004 : ∀ w : InfinitePlace F, w ((2 * p₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * p₁ : 𝓞 F) : F) = 2 * (p₁ : F) := by rw [← norm_le_lem_26]; norm_cast
    rw [e, inf_place_exp_le_lem_4]; linarith [hP₁ w, prop_fld_1538 w]
  have h_step_hyp_34970 : ∀ w : InfinitePlace F, w ((2 * q₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * q₁ : 𝓞 F) : F) = 2 * (q₁ : F) := by rw [← norm_le_lem_26]; norm_cast
    rw [e, inf_place_exp_le_lem_4]; linarith [h_step_hyp_29538 w, prop_fld_1538 w]
  have h_step_hyp_59606 : ∀ w : InfinitePlace F, w ((2 * (q₁ - p₁) : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * (q₁ - p₁) : 𝓞 F) : F) = 2 * ((q₁ : F) - p₁) := by rw [← norm_le_lem_26]; norm_cast
    rw [e, inf_place_exp_le_lem_4]; linarith [h_step_hyp_29538 w, hP₁ w, inf_place_sum_le_lem w (q₁ : F) (p₁ : F)]
  have hba : ∀ w : InfinitePlace F, w ((q₁ - 2 * p₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((q₁ - 2 * p₁ : 𝓞 F) : F) = (q₁ : F) - 2 * p₁ := by rw [← norm_le_lem_26]; norm_cast
    rw [e]
    have := inf_place_sum_le_lem w (q₁ : F) (2 * p₁)
    rw [inf_place_exp_le_lem_4] at this
    linarith [h_step_hyp_29538 w, hP₁ w, prop_fld_1538 w]
  have h_step_hyp_45128 : ∀ j : Fin 3, poly_eq_lem_2 j (u * (q₁ - 2 * p₁)) (u * q₁) =
      ![u * q₁, u * (2 * p₁), u * (2 * (q₁ - p₁))] j := by
    intro j; fin_cases j <;> simp [poly_eq_lem_2, matrix_linear_exists_of_poly_lem] <;> ring
  refine ⟨u * (q₁ - 2 * p₁), u * q₁, ⟨⟨?_, ?_⟩, ⟨dvd_mul_of_dvd_left h_step_hyp_52116 _, dvd_mul_of_dvd_left h_step_hyp_52116 _, hΔ, ?_⟩,
    ⟨log_le_of_inf_place_lem_30 h_ne_zero_hyp_2022 fun w => h_step_hyp_47216 w _ (hba w), ?_⟩, ?_⟩, ?_⟩
  · have e1 : ((u * q₁ - u * (q₁ - 2 * p₁) : 𝓞 F) : F) = 2 * ((u : F) * p₁) := by rw [← norm_le_lem_26]; norm_cast; ring
    have e2 : ((u * q₁ : 𝓞 F) : F) = (u : F) * q₁ := by norm_cast
    rw [hxF, e1, e2]; field_simp
  · intro j; rw [h_step_hyp_45128 j]; fin_cases j
    exacts [mul_ne_zero hu0 hq₁, mul_ne_zero hu0 (mul_ne_zero h2 hp₁), mul_ne_zero hu0 (mul_ne_zero h2 h_ne_zero_hyp_1048)]
  · linarith
  · intro j; rw [h_step_hyp_45128 j]; fin_cases j
    exacts [log_le_of_inf_place_lem_30 h_ne_zero_hyp_2022 fun w => h_step_hyp_47216 w _ (hbq w), log_le_of_inf_place_lem_30 h_ne_zero_hyp_2022 fun w => h_step_hyp_47216 w _ (h_step_hyp_11004 w),
      log_le_of_inf_place_lem_30 h_ne_zero_hyp_2022 fun w => h_step_hyp_47216 w _ (h_step_hyp_59606 w)]
  · intro w
    have matrix_linear_eq_lem_13958 : ((u * (q₁ - 2 * p₁) : 𝓞 F) : F) = (u : F) * ((q₁ : F) - 2 * p₁) := by rw [← norm_le_lem_26]; norm_cast
    have artin_galois_le_lem_2990 : ((u * q₁ : 𝓞 F) : F) = (u : F) * q₁ := by norm_cast
    rw [matrix_linear_eq_lem_13958, artin_galois_le_lem_2990, map_mul, map_mul, ← mul_max_of_nonneg _ _ (prime_spectrum_ideal_norm_ne_zero_of_inf_place_lem w _)]
    have h_step_hyp_480 : M w ≤ max (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F)) := by
      rw [h_step_hyp_49394]
      refine max_le ?_ (le_max_right _ _)
      have h1 := inf_place_sum_le_lem w (q₁ : F) ((q₁ : F) - 2 * p₁)
      rw [sub_sub_cancel, inf_place_exp_le_lem_4] at h1
      linarith [le_max_left (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F)),
        le_max_right (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F))]
    have h_eq_hyp_9530 := (prop_fld_1538 w).ne'
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : Real.exp θ / 12 ≤ w (u : F) * M w := by
      calc Real.exp θ / 12 = Real.exp θ / (4 * M w) / 3 * M w := by field_simp; ring
        _ ≤ w (u : F) * M w := mul_le_mul_of_nonneg_right (combinatoricsGraphDef_132 w).1 (prop_fld_1538 w).le
    calc Real.exp (θ - 5) = Real.exp θ / Real.exp 5 := Real.exp_sub _ _
      _ ≤ Real.exp θ / 12 := div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) exp_le_lem_626
      _ ≤ w (u : F) * M w := polynomial_rings_le_of_mvpoly_poly_lem_152
      _ ≤ _ := mul_le_mul_of_nonneg_left h_step_hyp_480 (prime_spectrum_ideal_norm_ne_zero_of_inf_place_lem w _)
  · have h_step_hyp_61424 : u * (2 * q₁) ≠ 0 := mul_ne_zero hu0 (mul_ne_zero h2 hq₁)
    have h_le_hyp_12792 : Ideal.span {u * (2 * p₁), u * (2 * q₁)} ≤ Ideal.span {u * (q₁ - 2 * p₁), u * q₁} := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Ideal.mem_span_pair.2 ⟨-1, 1, by ring⟩, Ideal.mem_span_pair.2 ⟨0, 2, by ring⟩⟩
    have h_lt_hyp_600 : 0 < Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) := by
      exact_mod_cast Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.WittSubspaceNs840.ideal_norm_ideal_lt_lem_2 h_step_hyp_61424
    have h_abs_le_hyp_192 : (Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) : ℝ) ≤
        Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) := by
      exact_mod_cast Nat.le_of_dvd h_lt_hyp_600 (Ideal.absNorm_dvd_absNorm_of_le h_le_hyp_12792)
    have hpos : (0 : ℝ) < Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) :=
      Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.WittSubspaceNs840.ideal_norm_ideal_lt_lem_2 (mul_ne_zero hu0 hq₁)
    have key := hP F (u * (2 * p₁)) (u * (2 * q₁)) h_step_hyp_61424
    have log_height_finrank_le_lem_62 : ((u * (2 * p₁) : 𝓞 F) : F) / ((u * (2 * q₁) : 𝓞 F) : F) = (p : F) / q := by
      have e1 : ((u * (2 * p₁) : 𝓞 F) : F) = (u : F) * (2 * p₁) := by rw [← norm_le_lem_26]; norm_cast
      have e2 : ((u * (2 * q₁) : 𝓞 F) : F) = (u : F) * (2 * q₁) := by rw [← norm_le_lem_26]; norm_cast
      rw [div_eq_div_iff (by exact_mod_cast h_step_hyp_61424) hQ, e1, e2]; linear_combination (2 * (u : F)) * h_eq_hyp_1186
    rw [log_height_finrank_le_lem_62, ← hh] at key
    have hmax : ∀ w : InfinitePlace F,
        Real.log (max (w ((u * (2 * p₁) : 𝓞 F) : F)) (w ((u * (2 * q₁) : 𝓞 F) : F))) ≤ θ := by
      intro w
      rw [Real.log_le_iff_le_exp (lt_max_of_lt_right (inf_place_log_ne_zero_lem h_step_hyp_61424 w))]
      exact max_le (h_step_hyp_47216 w _ (h_step_hyp_11004 w)) (h_step_hyp_47216 w _ (h_step_hyp_34970 w))
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) *
        Real.log (max (w ((u * (2 * p₁) : 𝓞 F) : F)) (w ((u * (2 * q₁) : 𝓞 F) : F))) ≤ finrank ℚ F * θ := by
      rw [← h_step_hyp_6248, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hmax w) (Nat.cast_nonneg _)
    have h_le_hyp_10174 : finrank ℚ F * θ = finrank ℚ F * h + finrank ℚ F * ν := by rw [hθ]; ring
    calc Real.log (Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) : ℝ)
        ≤ Real.log (Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) : ℝ) := Real.log_le_log hpos h_abs_le_hyp_192
      _ ≤ finrank ℚ F * (ν + 1) := by nlinarith

end Arithmetic2.Flat.One
