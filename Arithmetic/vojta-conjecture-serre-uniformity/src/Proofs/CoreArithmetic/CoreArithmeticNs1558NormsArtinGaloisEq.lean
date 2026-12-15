import Proofs.SchemesCurves.CoreArithmeticNs1558ArtinGalois40
import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe

noncomputable section
namespace Arithmetic2.CoreArithmeticNs1558
open AbcStatement NumberField Module Arithmetic2.V Arithmetic2.V.SharpForm Arithmetic2.CompleteVarieties

namespace CoreArithmeticNormsNs

theorem artin_galois_eq_zero_lem_8 {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) {x : K} (hx : x ∈ z.A) (n : ℕ) :
    z.val (x ^ n) = z.val x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, SharpForm.tensor_liouville_eq_zero_lem_2]
  | succ n ih => rw [pow_succ, pow_succ, SharpForm.artin_galois_mem_lem_24 z (pow_mem hx n) hx, ih]

theorem abs_ne_zero_lem {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A)
    (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have h := SharpForm.artin_galois_mem_lem_24 z hx hx'
  rw [mul_inv_cancel₀ h0, SharpForm.tensor_liouville_eq_zero_lem_2] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

section Norms
variable (hPL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F)
include hPL

theorem core_arithmetic_eq_lem_222 : w.norm 1 = 1 := by
  obtain ⟨hm, -⟩ := hPL F
  have h := (hm w 1 1).1
  have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
  rw [mul_one] at h
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)

theorem core_arithmetic_eq_lem_204 (x : F) (n : ℕ) : w.norm (x ^ n) = w.norm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, core_arithmetic_eq_lem_222 hPL]
  | succ n ih => rw [pow_succ, pow_succ, ((hPL F).1 w _ _).1, ih]

theorem fin_place_le_lem_14 {ι : Type} (x : ι → F) : IsAbelianHeightsExistsPred190 w x ≤ w.logNorm := by
  unfold IsAbelianHeightsExistsPred190
  split_ifs
  · exact le_rfl
  · exact ((hPL F).2.1 w 1 1).2.2.1

end Norms

theorem log_le_lem_840 {A j J hi H B : ℝ} {num den : ℕ} (hA : 0 < A) (hj : 0 < j) (matrix_eq_zero_lem_168 : 0 ≤ J)
    (hhi : 0 ≤ hi) (hH : hi ≤ H) (hB : 1 ≤ B) (hden : 1 ≤ den)
    (h : 1 ≤ B * ((A * j⁻¹) ^ den * hi ^ num * J ^ den)) :
    -Real.log A - (num / den : ℝ) * Real.log H + Real.log j ≤ Real.log J + Real.log B := by
  have hB0 : 0 < B := by linarith
  have mvpoly_poly_tot_deg_le_lem_206 : 0 < (A * j⁻¹) ^ den * hi ^ num * J ^ den := by
    by_contra hle
    have := not_lt.mp hle
    nlinarith
  have h_lt_hyp_1466 : 0 < J := by
    rcases matrix_eq_zero_lem_168.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_pow (by omega), mul_zero] at mvpoly_poly_tot_deg_le_lem_206
      exact absurd mvpoly_poly_tot_deg_le_lem_206 (lt_irrefl 0)
  have h_le_hyp_6706 : 0 < hi ^ num := by
    rcases (pow_nonneg hhi num).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero, zero_mul] at mvpoly_poly_tot_deg_le_lem_206
      exact absurd mvpoly_poly_tot_deg_le_lem_206 (lt_irrefl 0)
  have hji : 0 < j⁻¹ := inv_pos.2 hj
  have diff_on_diff_exists_lem_8 := Real.log_le_log one_pos h
  rw [Real.log_one, Real.log_mul hB0.ne' mvpoly_poly_tot_deg_le_lem_206.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) h_le_hyp_6706.ne', Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_mul hA.ne' hji.ne', Real.log_inv] at diff_on_diff_exists_lem_8
  have hnum : (num : ℝ) * Real.log hi ≤ num * Real.log H := by
    rcases Nat.eq_zero_or_pos num with h0 | h0
    · simp [h0]
    · have matrix_linear_eq_zero_lem_1390 : 0 < hi := by
        rcases hhi.lt_or_eq with h' | h'
        · exact h'
        · rw [← h', zero_pow h0.ne'] at h_le_hyp_6706
          exact absurd h_le_hyp_6706 (lt_irrefl 0)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log matrix_linear_eq_zero_lem_1390 hH) (Nat.cast_nonneg _)
  have hd : (1 : ℝ) ≤ den := by exact_mod_cast hden
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < den := by linarith
  have h_log_le_hyp_1098 : 0 ≤ Real.log B := Real.log_nonneg hB
  have h_step_hyp_38314 : Real.log B ≤ den * Real.log B := by nlinarith
  have expand : (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den =
      den * Real.log J + den * Real.log B + den * Real.log A + num * Real.log H - den * Real.log j := by
    field_simp
    ring
  have h_eq_hyp_1326 : 0 ≤ (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den := by
    rw [expand]
    nlinarith
  have := (mul_nonneg_iff_of_pos_right core_arithmetic_exists_lem_828).1 h_eq_hyp_1326
  linarith

end CoreArithmeticNormsNs

open CoreArithmeticNormsNs in
theorem core_arithmetic_eq_lem_8058 : CoreArithmeticNormsNs := by
  intro hPL h_step_hyp_21180 h_step_hyp_50318 F _ _ 𝒢 a L s r Φ t φ κ c h j w N h_le_hyp_4028 hfin hcard hreg ht hφ hκ h_step_hyp_12132 h_step_hyp_42310 hw
  classical
  obtain ⟨hm, supp_coeff_le_of_mvpoly_poly_lem_80, -⟩ := hPL F
  have hpos : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  have h_step_hyp_28838 : ∀ f, 𝒢.MatrixLinearNs2330 2 L f → (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.MatrixLinearNs2330 2 (L + 1) f⁻¹ := fun f hf =>
    (h_step_hyp_21180 F 𝒢 a 2 L).2.2.2.2.1 f h_le_hyp_4028 hf
  obtain ⟨⟨l₀, hl₀⟩, h_step_hyp_56518⟩ := h_step_hyp_42310
  have : Nonempty (Fin r) := ⟨l₀⟩
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => w.norm (𝒢.z.val (j l)))
    ⟨l₀, Finset.mem_univ _⟩
  have h_lt_hyp_58 : 0 < w.norm (𝒢.z.val (j l₀)) := hpos _ ((h_step_hyp_28838 _ (hreg _ (h_step_hyp_12132 l₀).2)).1 hl₀)
  have hjl : j l ≠ 0 := by
    intro h0
    have := hl l₀ (Finset.mem_univ _)
    rw [h0, SharpForm.artin_galois_eq_zero_lem_6, ((hm w 0 0).2.2.2.1).mpr rfl] at this
    linarith
  have h_eq_hyp_3898 : (⨆ l', w.norm (𝒢.z.val (j l'))) = w.norm (𝒢.z.val (j l)) :=
    le_antisymm (ciSup_le fun l' => hl l' (Finset.mem_univ _))
      (le_ciSup (f := fun l' => w.norm (𝒢.z.val (j l'))) (Set.finite_range _).bddAbove l)
  let β := {x : 𝒢.K // x ∈ Φ ∧ ∃ (u : Fin 𝒢.s → 𝒢.K) (i : Fin r),
    x = (κ / (φ * j l)) ^ c.den * h i ^ c.num * abelianHeightsDef_608 𝒢.D u ^ c.den ∧ (∀ e, u e ∈ Φ) ∧ abelianHeightsDef_608 𝒢.D u ∈ Φ}
  haveI := hfin.to_subtype
  have hinj : Function.Injective fun x : β => (⟨x.1, x.2.1⟩ : Φ) := by
    intro x y hxy
    apply Subtype.ext
    have := congrArg (fun p : Φ => (p : 𝒢.K)) hxy
    simpa using this
  haveI : Finite β := Finite.of_injective _ hinj
  letI : Fintype β := Fintype.ofFinite β
  have hβ : Fintype.card β ≤ Φ.ncard := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective _ hinj
  obtain ⟨⟨bv, h_step_hyp_59980, u, i, rfl, h_step_hyp_7044, h_step_hyp_7306⟩, polynomial_rings_eq_lem_496, hle⟩ := h_step_hyp_50318 F (Fin s) β 𝒢 a L t (fun x : β => x.1) h_le_hyp_4028
    (by rw [Fintype.card_fin]; omega) (fun i => hreg _ (ht i)) (fun x => hreg _ x.2.1)
    (fun O hO => by
      obtain ⟨u, i, hu, matrix_eq_zero_lem_168, hb, core_arithmetic_eq_lem_15176⟩ := h_step_hyp_56518 l hjl O hO
      exact ⟨⟨_, hb, u, i, rfl, hu, matrix_eq_zero_lem_168⟩, core_arithmetic_eq_lem_15176⟩) w N hw
  have hden := c.den_pos
  have h_lt_hyp_1466 : abelianHeightsDef_608 𝒢.D u ≠ 0 := fun h0 => polynomial_rings_eq_lem_496 (by simp only; rw [h0, zero_pow hden.ne', mul_zero])
  have h_ne_zero_hyp_34 : φ ≠ 0 := fun h0 => polynomial_rings_eq_lem_496 (by simp only; rw [h0, zero_mul, div_zero, zero_pow hden.ne', zero_mul, zero_mul])
  have h_le_hyp_5262 : κ ≠ 0 := fun h0 => polynomial_rings_eq_lem_496 (by simp only; rw [h0, zero_div, zero_pow hden.ne', zero_mul, zero_mul])
  have hA : ∀ f ∈ Φ, f ∈ 𝒢.z.A := fun f hf => (hreg f hf).1
  have h_eq_hyp_890 : φ⁻¹ ∈ 𝒢.z.A := ((h_step_hyp_28838 φ (hreg φ hφ)).2).1
  have hji : (j l)⁻¹ ∈ 𝒢.z.A := ((h_step_hyp_28838 _ (hreg _ (h_step_hyp_12132 l).2)).2).1
  have h_step_hyp_21106 := hA κ hκ
  have hφA := hA φ hφ
  have h_inj_hyp_84 := hA _ (h_step_hyp_12132 l).2
  have abelianHeightsDef_168 := hA _ (h_step_hyp_12132 i).1
  have h_mem_hyp_3576 := hA _ h_step_hyp_7306
  have hq : κ / (φ * j l) = κ * φ⁻¹ * (j l)⁻¹ := by rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
  have h_mem_hyp_18 : κ * φ⁻¹ * (j l)⁻¹ ∈ 𝒢.z.A := mul_mem (mul_mem h_step_hyp_21106 h_eq_hyp_890) hji
  have hbv : 𝒢.z.val ((κ / (φ * j l)) ^ c.den * h i ^ c.num * abelianHeightsDef_608 𝒢.D u ^ c.den) =
      (𝒢.z.val κ / 𝒢.z.val φ * (𝒢.z.val (j l))⁻¹) ^ c.den * 𝒢.z.val (h i) ^ c.num *
        𝒢.z.val (abelianHeightsDef_608 𝒢.D u) ^ c.den := by
    rw [hq, SharpForm.artin_galois_mem_lem_24 _ (mul_mem (pow_mem h_mem_hyp_18 _) (pow_mem abelianHeightsDef_168 _)) (pow_mem h_mem_hyp_3576 _),
      SharpForm.artin_galois_mem_lem_24 _ (pow_mem h_mem_hyp_18 _) (pow_mem abelianHeightsDef_168 _), CoreArithmeticNormsNs.artin_galois_eq_zero_lem_8 _ h_mem_hyp_18,
      CoreArithmeticNormsNs.artin_galois_eq_zero_lem_8 _ abelianHeightsDef_168, CoreArithmeticNormsNs.artin_galois_eq_zero_lem_8 _ h_mem_hyp_3576,
      SharpForm.artin_galois_mem_lem_24 _ (mul_mem h_step_hyp_21106 h_eq_hyp_890) hji, SharpForm.artin_galois_mem_lem_24 _ h_step_hyp_21106 h_eq_hyp_890,
      CoreArithmeticNormsNs.abs_ne_zero_lem _ hφA h_eq_hyp_890 h_ne_zero_hyp_34, CoreArithmeticNormsNs.abs_ne_zero_lem _ h_inj_hyp_84 hji hjl, div_eq_mul_inv]
  have core_arithmetic_prop_lem_3428 : w.norm (𝒢.z.val ((κ / (φ * j l)) ^ c.den * h i ^ c.num * abelianHeightsDef_608 𝒢.D u ^ c.den)) =
      (w.norm (𝒢.z.val κ / 𝒢.z.val φ) * (w.norm (𝒢.z.val (j l)))⁻¹) ^ c.den * w.norm (𝒢.z.val (h i)) ^ c.num *
        w.norm (𝒢.z.val (abelianHeightsDef_608 𝒢.D u)) ^ c.den := by
    rw [hbv, (hm w _ _).1, (hm w _ _).1, CoreArithmeticNormsNs.core_arithmetic_eq_lem_204 hPL, CoreArithmeticNormsNs.core_arithmetic_eq_lem_204 hPL,
      CoreArithmeticNormsNs.core_arithmetic_eq_lem_204 hPL, (hm w _ _).1,
      (hm w (𝒢.z.val (j l)) (𝒢.z.val (j l))).2.1]
  have hle' := hle
  simp only at hle'
  rw [core_arithmetic_prop_lem_3428] at hle'
  have h_step_hyp_39124 := (h_step_hyp_28838 κ (hreg κ hκ)).1 h_le_hyp_5262
  have h_step_hyp_6570 := (h_step_hyp_28838 φ (hreg φ hφ)).1 h_ne_zero_hyp_34
  have h_ne_hyp_74 := (h_step_hyp_28838 _ (hreg _ (h_step_hyp_12132 l).2)).1 hjl
  have hH : w.norm (𝒢.z.val (h i)) ≤ ⨆ i', w.norm (𝒢.z.val (h i')) :=
    le_ciSup (f := fun i' => w.norm (𝒢.z.val (h i'))) (Set.finite_range _).bddAbove i
  have key := CoreArithmeticNormsNs.log_le_lem_840 (hpos _ (div_ne_zero h_step_hyp_39124 h_step_hyp_6570)) (hpos _ h_ne_hyp_74) (hm w _ 0).2.2.1 (hm w _ 0).2.2.1 hH
    (supp_coeff_le_of_mvpoly_poly_lem_80 w _ 1).1 hden hle'
  have hch := CoreArithmeticNormsNs.fin_place_le_lem_14 hPL w (𝒢.z.val ∘ u)
  refine ⟨u, h_step_hyp_7044, h_lt_hyp_1466, ?_⟩
  rw [h_eq_hyp_3898, NNRat.cast_def]
  linarith

end Arithmetic2.CoreArithmeticNs1558
