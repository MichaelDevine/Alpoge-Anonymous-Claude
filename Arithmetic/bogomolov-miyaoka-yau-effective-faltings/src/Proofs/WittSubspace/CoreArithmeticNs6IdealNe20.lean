import Proofs.WittSubspace.CoreArithmeticNs6DefsIdealPrimeSpectrum
import Proofs.WittSubspace.Data2IdealNormIdeal
import Proofs.CoreArithmetic.Data2ExpLt4
import Proofs.WittSubspace.WittSubspaceNs10FinrankLe226
import Proofs.WittSubspace.WittSubspaceNs82InfPlaceLog
import Proofs.WittSubspace.FAuxFinPlaceIdeal

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic2.Flat.CoreArithmeticNs6
open NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module IsDedekindDomain

namespace WittSubspaceNs28

variable {F : Type} [Field F] [NumberField F]

theorem ideal_ne_lem_20 : idealDef_192 F ≠ ⊥ := by
  have hD : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hR : (differentIdeal ℤ (𝓞 F)).radical ≠ ⊥ := fun h => hD (le_bot_iff.1 (h ▸ Ideal.le_radical))
  intro h
  rcases Ideal.mul_eq_bot.1 h with h | h
  · exact hD h
  · exact hR h

theorem ideal_norm_ideal_finrank_le_lem_16 :
    Real.log (Ideal.absNorm (idealDef_192 F)) ≤ 2 * (finrank ℚ F * discrFinrankLogDef_4 F) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_exists_hyp_264 : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (discr F).natAbs :=
    NumberField.absNorm_differentIdeal (K := F) (𝒪 := 𝓞 F)
  have h_lt_hyp_780 : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)) := by
    rw [h_exists_hyp_264]; exact Int.natAbs_pos.2 (discr_ne_zero F)
  have hR : Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical ≤ Ideal.absNorm (differentIdeal ℤ (𝓞 F)) :=
    Nat.le_of_dvd h_lt_hyp_780 (Ideal.absNorm_dvd_absNorm_of_le Ideal.le_radical)
  have h_lt_hyp_346 : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical :=
    Nat.pos_of_ne_zero (by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact fun h => (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F)) (le_bot_iff.1 (h ▸ Ideal.le_radical)))
  have diff_on_diff_exists_lem_8 : Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F))) = finrank ℚ F * discrFinrankLogDef_4 F := by
    rw [discrFinrankLogDef_4, h_exists_hyp_264, Nat.cast_natAbs, Int.cast_abs, mul_div_cancel₀ _ hd.ne']
  unfold idealDef_192
  rw [map_mul, Nat.cast_mul, Real.log_mul (by exact_mod_cast h_lt_hyp_780.ne') (by exact_mod_cast h_lt_hyp_346.ne'), diff_on_diff_exists_lem_8]
  have : Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical) ≤ finrank ℚ F * discrFinrankLogDef_4 F := by
    rw [← diff_on_diff_exists_lem_8]
    exact Real.log_le_log (by exact_mod_cast h_lt_hyp_346) (by exact_mod_cast hR)
  linarith

end WittSubspaceNs28


open WittSubspaceNs28 Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.WittSubspaceNs840 Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10.WittSubspaceNs224 in
theorem witt_subspace_eq_lem_488 : IsCoreArithmeticEqPred2348 := by
  intro hB F _ _ x hx0 hx1
  have hP : Arithmetic2.WittSubspaceNs82.InfPlaceIdealNormIdealStruct14 := Arithmetic2.WittSubspaceNs82.witt_subspace_ne_zero_lem_198 Arithmetic2.F.finrank_lt_lem_66
  obtain ⟨h_le_hyp_10736, h_le_hyp_15306, -⟩ := Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.core_arithmetic_eq_lem_15086 F
  obtain ⟨p, q, polynomial_rings_eq_lem_1442, hx⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hq : q ≠ 0 := nonZeroDivisors.ne_zero polynomial_rings_eq_lem_1442
  have hxe : x = (p : F) / q := hx.symm
  subst hxe
  have h_eq_hyp_6618 : (q : F) ≠ 0 := by exact_mod_cast hq
  have h_step_hyp_43114 : (p : F) ≠ 0 := by
    intro h; apply hx0; rw [h, zero_div]
  have h_ne_zero_hyp_1546 : (q : F) - p ≠ 0 := by
    intro h; apply hx1; rw [sub_eq_zero] at h; rw [h, div_self h_step_hyp_43114]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 0 < finrankExpDef_4 F := by linarith
  have h_eq_hyp_7622 : 0 ≤ AbcStatement.ht ((p : F) / q) := by unfold AbcStatement.ht; positivity
  have matrix_eq_lem_1888 : 0 ≤ idealFinrankLogDef_2 2 F := by unfold idealFinrankLogDef_2; positivity
  have h_lt_hyp_2154 : ∀ w : InfinitePlace F, 0 < max (w (p : F)) (w (q : F)) := fun w =>
    lt_max_of_lt_right (w.pos_iff.2 h_eq_hyp_6618)
  have h_step_hyp_18170 := hP F p q hq
  have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  obtain ⟨N, h_step_hyp_57466⟩ : ∃ N : InfinitePlace F → ℝ, N = fun w => Real.exp (AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F - 2 -
      Real.log (finrankExpDef_4 F) - Real.log (max (w (p : F)) (w (q : F)))) := ⟨_, rfl⟩
  have hNM : ∀ w, finrankExpDef_4 F * N w * max (w (p : F)) (w (q : F)) =
      Real.exp (AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F - 2) := by
    intro w
    rw [h_step_hyp_57466]; dsimp only
    rw [Real.exp_sub (AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F - 2 - Real.log (finrankExpDef_4 F)),
      Real.exp_sub (AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F - 2), Real.exp_log hμ, Real.exp_log (h_lt_hyp_2154 w)]
    have := (h_lt_hyp_2154 w).ne'
    field_simp
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ w, N w ^ w.mult = Real.exp (finrank ℚ F * (idealFinrankLogDef_2 2 F - 2 - Real.log (finrankExpDef_4 F))) *
      ((Ideal.absNorm (Ideal.span {p, q}) : ℕ) : ℝ)⁻¹ := by
    rw [h_step_hyp_57466]
    calc ∏ w : InfinitePlace F, Real.exp (AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F - 2 -
          Real.log (finrankExpDef_4 F) - Real.log (max (w (p : F)) (w (q : F)))) ^ w.mult
        = ∏ w : InfinitePlace F, Real.exp ((w.mult : ℝ) * (AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F - 2 -
          Real.log (finrankExpDef_4 F) - Real.log (max (w (p : F)) (w (q : F))))) :=
          Finset.prod_congr rfl fun w _ => (Real.exp_nat_mul _ _).symm
      _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * (AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F - 2 -
          Real.log (finrankExpDef_4 F) - Real.log (max (w (p : F)) (w (q : F))))) := (Real.exp_sum _ _).symm
      _ = Real.exp (finrank ℚ F * (idealFinrankLogDef_2 2 F - 2 - Real.log (finrankExpDef_4 F)) -
            Real.log ((Ideal.absNorm (Ideal.span {p, q}) : ℕ) : ℝ)) := by
          congr 1
          simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hm]
          linarith
      _ = _ := by rw [Real.exp_sub, Real.exp_log (ideal_norm_ideal_lt_lem_2 hq), div_eq_mul_inv]
  have h_nonempty_hyp_44 : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := ideal_ne_zero_lem_22 hq
  have h_ideal_ne_zero_hyp : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (idealDef_192 F : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    mul_ne_zero (inv_ne_zero h_nonempty_hyp_44) (FractionalIdeal.coeIdeal_ne_zero.2 ideal_ne_lem_20)
  have hnorm : ((FractionalIdeal.absNorm ((Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
      (idealDef_192 F : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    rw [mvpoly_poly_tot_deg_le_lem_206, map_mul, Rat.cast_mul, ideal_norm_ideal_eq_lem_26, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
    have hpos : (0 : ℝ) < Ideal.absNorm (idealDef_192 F) := by
      exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact ideal_ne_lem_20)
    have h_eq_hyp_1946 : Real.log (finrankExpDef_4 F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + discrFinrankLogDef_4 F := by
      unfold finrankExpDef_4
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_exp]
      push_cast; ring
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h_diff_hyp_84 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have key : 2 * discrFinrankLogDef_4 F ≤ idealFinrankLogDef_2 2 F - 2 - Real.log (finrankExpDef_4 F) := by
      rw [h_eq_hyp_1946]; unfold idealFinrankLogDef_2; push_cast
      nlinarith [sq_nonneg (Real.log (finrank ℚ F))]
    have hle : ((Ideal.absNorm (idealDef_192 F) : ℕ) : ℝ) ≤
        Real.exp (finrank ℚ F * (idealFinrankLogDef_2 2 F - 2 - Real.log (finrankExpDef_4 F))) := by
      rw [← Real.exp_log hpos]
      refine Real.exp_le_exp.2 (le_trans ideal_norm_ideal_finrank_le_lem_16 ?_)
      nlinarith [mul_le_mul_of_nonneg_left key hd.le]
    exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right hle (inv_nonneg.2 (Nat.cast_nonneg _)))
  obtain ⟨u, hu, hw⟩ := hB F _ N h_ideal_ne_zero_hyp (fun w => by rw [h_step_hyp_57466]; exact Real.exp_pos _) hnorm
  have h_step_hyp_21432 : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (idealDef_192 F : FractionalIdeal (𝓞 F)⁰ F) *
      (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F) = (idealDef_192 F : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [mul_right_comm, inv_mul_cancel₀ h_nonempty_hyp_44, one_mul]
  have h_mem_hyp_3954 : ∀ y : 𝓞 F, y ∈ Ideal.span {p, q} → u * y ∈ (idealDef_192 F : FractionalIdeal (𝓞 F)⁰ F) := by
    intro y hy
    rw [← h_step_hyp_21432]
    exact FractionalIdeal.mul_mem_mul hu ((FractionalIdeal.mem_coeIdeal _).2 ⟨y, hy, rfl⟩)
  obtain ⟨a, h_lt_hyp_154, ha⟩ := (FractionalIdeal.mem_coeIdeal _).1 (h_mem_hyp_3954 p (Ideal.subset_span (by simp)))
  obtain ⟨c, prop_fld_2202, hc⟩ := (FractionalIdeal.mem_coeIdeal _).1 (h_mem_hyp_3954 q (Ideal.subset_span (by simp)))
  have ha' : (a : F) = u * p := ha
  have hc' : (c : F) = u * q := hc
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have h_le_hyp_1950 : ∀ w, 0 < N w := fun w => by rw [h_step_hyp_57466]; exact Real.exp_pos _
  have hu0 : u ≠ 0 := by
    intro h0
    have := (hw w₀).1
    rw [h0, map_zero] at this
    nlinarith [h_le_hyp_1950 w₀]
  have hU : ∀ w : InfinitePlace F, Real.exp (AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F - 2) ≤
      w u * max (w (p : F)) (w (q : F)) ∧ w u * max (w (p : F)) (w (q : F)) ≤
      3 * Real.exp (AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F - 2) := by
    intro w
    rw [← hNM w]
    exact ⟨mul_le_mul_of_nonneg_right (hw w).1 (h_lt_hyp_2154 w).le,
      by nlinarith [mul_le_mul_of_nonneg_right (hw w).2 (h_lt_hyp_2154 w).le]⟩
  have hwa : ∀ w : InfinitePlace F, w (a : F) = w u * w (p : F) := fun w => by rw [ha', map_mul]
  have hwc : ∀ w : InfinitePlace F, w (c : F) = w u * w (q : F) := fun w => by rw [hc', map_mul]
  have h_step_hyp_41398 : ∀ w : InfinitePlace F, max (w (a : F)) (w (c : F)) = w u * max (w (p : F)) (w (q : F)) :=
    fun w => by rw [hwa, hwc, mul_max_of_nonneg _ _ (apply_nonneg w u)]
  have h_step_hyp_34314 : ∀ w : InfinitePlace F, w (a : F) ≤ 3 * Real.exp (AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F - 2) :=
    fun w => le_trans (by rw [← h_step_hyp_41398]; exact le_max_left _ _) (hU w).2
  have h_step_hyp_27518 : ∀ w : InfinitePlace F, w (c : F) ≤ 3 * Real.exp (AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F - 2) :=
    fun w => le_trans (by rw [← h_step_hyp_41398]; exact le_max_right _ _) (hU w).2
  have h_eq_hyp_9782 : ((c - a : 𝓞 F) : F) = (c : F) - a := by push_cast; ring
  have hwb : ∀ w : InfinitePlace F, w ((c - a : 𝓞 F) : F) ≤ w (c : F) + w (a : F) := by
    intro w
    rw [h_eq_hyp_9782, sub_eq_add_neg]
    calc w ((c : F) + -(a : F)) ≤ w (c : F) + w (-(a : F)) := AbsoluteValue.add_le _ _ _
      _ = w (c : F) + w (a : F) := congrArg (w (c : F) + ·) (AbsoluteValue.map_neg w.1 (a : F))
  have hca : ∀ w : InfinitePlace F, w (c : F) ≤ w (a : F) + w ((c - a : 𝓞 F) : F) := by
    intro w
    have : (c : F) = (a : F) + ((c - a : 𝓞 F) : F) := by rw [h_eq_hyp_9782]; ring
    calc w (c : F) = w ((a : F) + ((c - a : 𝓞 F) : F)) := by rw [← this]
      _ ≤ _ := AbsoluteValue.add_le _ _ _
  have h_ne_zero_hyp_2022 : 0 ≤ AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F := by linarith
  have he : Real.exp (AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F) =
      Real.exp (AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F - 2) * (Real.exp 1 * Real.exp 1) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have he1 := Real.exp_one_gt_d9
  have h_step_hyp_4904 := Real.exp_pos (AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F - 2)
  have core_arithmetic_eq_lem_23628 : 6 * Real.exp (AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F - 2) ≤
      Real.exp (AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F) := by
    have h_eq_hyp_3496 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) he1
    have h_exp_le_hyp_22 : (6 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith [h_eq_hyp_3496]
    rw [he, mul_comm 6]; exact mul_le_mul_of_nonneg_left h_exp_le_hyp_22 h_step_hyp_4904.le
  have hlh : ∀ z : 𝓞 F, (∀ w : InfinitePlace F, w (z : F) ≤ 6 * Real.exp (AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F - 2)) →
      logHeightFinrankDef_2 z ≤ AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F := by
    intro z hz
    have := log_exp_le_lem_52 (Real.one_le_exp h_ne_zero_hyp_2022) (witt_subspace_le_of_inf_place_lem_12 fun w => (hz w).trans core_arithmetic_eq_lem_23628)
    rwa [Real.log_exp] at this
  have hac : a + (c - a) = c := add_sub_cancel a c
  refine ⟨a, c - a, ⟨?_, ?_⟩, ⟨h_lt_hyp_154, Ideal.sub_mem _ prop_fld_2202 h_lt_hyp_154⟩, ⟨?_, ?_, ?_, ?_⟩, fun w => ?_⟩
  · rw [hac, hc', ha']
    field_simp
  · rw [hac]
    intro h
    have h' : ((a * (c - a) * c : 𝓞 F) : F) = 0 := by rw [h]; rfl
    have coeff_ne_zero_of_val_lem : u * p * (u * (q - p)) * (u * q) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 h_step_hyp_43114) (mul_ne_zero hu0 h_ne_zero_hyp_1546)) (mul_ne_zero hu0 h_eq_hyp_6618)
    apply coeff_ne_zero_of_val_lem
    rw [← h']
    push_cast
    simp only [ha, hc, ha', hc']
    ring
  · exact hlh a fun w => by linarith [h_step_hyp_34314 w]
  · exact hlh (c - a) fun w => by linarith [hwb w, h_step_hyp_34314 w, h_step_hyp_27518 w]
  · rw [hac]; exact hlh c fun w => by linarith [h_step_hyp_27518 w]
  · linarith
  · have hE : Real.exp (AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F - 3) * 2 ≤
        Real.exp (AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F - 2) := by
      have : Real.exp (AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F - 2) =
          Real.exp (AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F - 3) * Real.exp 1 := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      nlinarith [Real.exp_pos (AbcStatement.ht ((p : F) / q) + idealFinrankLogDef_2 2 F - 3)]
    by_contra hlt
    push_neg at hlt
    have h1 := (max_lt_iff.1 hlt).1
    have h2 := (max_lt_iff.1 hlt).2
    have h3 := hca w
    have h4 := (hU w).1
    rw [← h_step_hyp_41398] at h4
    rcases le_max_iff.1 h4 with h5 | h5 <;> linarith

end Arithmetic2.Flat.CoreArithmeticNs6
