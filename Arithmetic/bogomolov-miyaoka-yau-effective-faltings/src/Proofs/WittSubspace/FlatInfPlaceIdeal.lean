import Proofs.AbelianHeights.AbelianHeightsNs172IdealLePrime
import Proofs.WittSubspace.Data2LogLeInf
import Proofs.CoreArithmetic.Data2ExpLt4
import Proofs.CoreArithmetic.Data2LogAbsEq
import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticLe

noncomputable section
namespace Arithmetic2.Flat
namespace AbelianHeightsNs172
open NumberField IsDedekindDomain Module MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm
open Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2 (logDef_42)
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem inf_place_ideal_norm_ideal_exists_lem (hB : InfPlaceIdealNormIdealStruct18) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = I * m ∧
      (∀ w : InfinitePlace F, house (u : F) ≤ 3 * w (u : F)) ∧
      logHeightFinrankDef_2 u ≤ logDef_42 F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F ∧ 0 < Ideal.absNorm m ∧
      Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * logDef_42 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ finrankExpDef_4 F := (Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.core_arithmetic_eq_lem_15086 F).2.1
  have h_exp_le_hyp_28 : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hN : (0 : ℝ) < Ideal.absNorm I := Nat.cast_pos.2 h_exp_le_hyp_28
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm I := Nat.one_le_cast.2 h_exp_le_hyp_28
  set t : ℝ := (Ideal.absNorm I : ℝ) ^ ((1 : ℝ) / finrank ℚ F) with h_step_hyp_29808
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := Real.one_le_rpow hN1 (by positivity)
  have htd : t ^ finrank ℚ F = Ideal.absNorm I := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  obtain ⟨v, h_supp_mem_hyp_32, hw⟩ := hB F (I : FractionalIdeal (𝓞 F)⁰ F) (fun _ => t)
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) (fun _ => ht) (by
      rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, htd]; simp)
  obtain ⟨u, h_mem_hyp_2442, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 h_supp_mem_hyp_32
  have hw1 : ∀ w : InfinitePlace F, 1 ≤ w (u : F) := fun w =>
    le_trans (by nlinarith) (hw w).1
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := hw1 (Classical.arbitrary _)
    norm_num at this
  have mvpoly_poly_ideal_exists_lem_42 : ∀ w : InfinitePlace F, w (u : F) ≤ 3 * finrankExpDef_4 F * t := fun w => (hw w).2
  have hB1 : 1 ≤ 3 * finrankExpDef_4 F * t := by nlinarith
  have h_log_le_hyp_354 : Real.log (3 * finrankExpDef_4 F * t) = logDef_42 F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F := by
    rw [Real.log_mul (by positivity) ht.ne', h_step_hyp_29808, Real.log_rpow hN, Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.logDef_42]
    ring
  have hh : house (u : F) ≤ 3 * finrankExpDef_4 F * t := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (u : F)) φ = φ (u : F) := by simp
    rw [e1]
    have := mvpoly_poly_ideal_exists_lem_42 (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at this
  have mvpoly_poly_submodule_exists_lem_6 : Ideal.span {u} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 h_mem_hyp_2442
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 mvpoly_poly_submodule_exists_lem_6
  have combinatoricsGraphDef_132 : Ideal.span {u} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmb : m ≠ ⊥ := by
    rintro rfl
    exact combinatoricsGraphDef_132 (by rw [hm, Ideal.mul_bot])
  have h_eq_hyp_1912 : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  refine ⟨u, m, hu0, hm, fun w => ?_, h_log_le_hyp_354 ▸ Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.WittSubspaceNs446.log_le_of_inf_place_lem_28 u hB1 mvpoly_poly_ideal_exists_lem_42, h_eq_hyp_1912, ?_⟩
  · have := (hw w).1
    nlinarith
  have hnorm := Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.WittSubspaceNs446.ideal_norm_ideal_le_of_inf_place_lem u mvpoly_poly_ideal_exists_lem_42
  rw [hm, map_mul, Nat.cast_mul, mul_pow, htd] at hnorm
  have hm' : (Ideal.absNorm m : ℝ) ≤ (3 * finrankExpDef_4 F) ^ finrank ℚ F := by
    rw [mul_comm] at hnorm
    exact le_of_mul_le_mul_right (by linarith) hN
  calc Real.log (Ideal.absNorm m : ℝ) ≤ Real.log ((3 * finrankExpDef_4 F) ^ finrank ℚ F) :=
        Real.log_le_log (Nat.cast_pos.2 h_eq_hyp_1912) hm'
    _ = finrank ℚ F * logDef_42 F := by rw [Real.log_pow, Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.logDef_42]

theorem ideal_norm_ideal_mem_of_fin_place_lem_2 (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) = finrank ℚ F * logNorm x := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  exact Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.CoreArithmeticNs1100.finrank_log_abs_eq_lem x hx

theorem ideal_norm_ideal_lt_lem_2 (x : 𝓞 F) (hx : x ≠ 0) : (0 : ℝ) < Ideal.absNorm (Ideal.span {x}) := by
  refine Nat.cast_pos.2 (Nat.pos_of_ne_zero ?_)
  rw [ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  exact hx

theorem ideal_norm_ideal_mem_of_prime_spectrum_lem_8 (S : Finset (HeightOneSpectrum (𝓞 F))) (e : HeightOneSpectrum (𝓞 F) → ℕ) {Δ Θ : 𝓞 F}
    (hΔ : Δ ≠ 0) (hΘ : Θ ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S, w.asIdeal ^ e w)) : ℝ) =
      finrank ℚ F * logNorm Δ + (finrank ℚ F * logNorm Θ + ∑ w ∈ S, (e w : ℝ) * mass_2 w) := by
  have hw : ∀ w : HeightOneSpectrum (𝓞 F), (0 : ℝ) < Ideal.absNorm w.asIdeal := fun w =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot))
  have hP : (Ideal.absNorm (∏ w ∈ S, w.asIdeal ^ e w) : ℝ) = ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) ^ e w := by
    rw [map_prod, Nat.cast_prod]
    exact Finset.prod_congr rfl fun w _ => by rw [map_pow, Nat.cast_pow]
  have h_lt_hyp_200 : (0 : ℝ) < ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) ^ e w :=
    Finset.prod_pos fun w _ => pow_pos (hw w) _
  rw [map_mul, map_mul, Nat.cast_mul, Nat.cast_mul, hP,
    Real.log_mul (ideal_norm_ideal_lt_lem_2 Δ hΔ).ne' (mul_pos (ideal_norm_ideal_lt_lem_2 Θ hΘ) h_lt_hyp_200).ne',
    Real.log_mul (ideal_norm_ideal_lt_lem_2 Θ hΘ).ne' h_lt_hyp_200.ne', ideal_norm_ideal_mem_of_fin_place_lem_2 Δ hΔ, ideal_norm_ideal_mem_of_fin_place_lem_2 Θ hΘ,
    Real.log_prod (fun w _ => (pow_pos (hw w) _).ne')]
  congr 2
  exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]; rfl

theorem witt_subspace_le_of_log_abs_lem {n k : ℕ} {ι κ Φ Ψ : Type} (c : CombinatoricsGraphNs30 F n k ι κ Φ Ψ) :
    ∃ (e : HeightOneSpectrum (𝓞 F) → ℕ) (S' : Finset (HeightOneSpectrum (𝓞 F))),
      (∀ v, e v = c.up v - nat_deg_exists_lem v (aeval c.z (c.Λ (c.fin v)))) ∧ S' = c.S.filter (fun v => 0 < e v) :=
  ⟨_, _, fun _ => rfl, rfl⟩

end AbelianHeightsNs172

open NumberField IsDedekindDomain Module MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm
open Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2 (logDef_42)

open AbelianHeightsNs172 in
theorem witt_subspace_eq_lem_2618 : AbelianHeightsNs172 := by
  intro hB hR F _ _ ι κ Φ Ψ _ n k c Δ Θ hΔ hΘ hθ log_height_le_lem_26
  classical
  have hC := Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.core_arithmetic_eq_lem_15086 F
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ finrankExpDef_4 F := hC.2.1
  have polynomial_rings_eq_lem_148 : 0 ≤ logDef_42 F := by
    unfold Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.logDef_42; exact Real.log_nonneg (by linarith)
  have h_le_hyp_6980 : 0 ≤ logHeightFinrankDef_2 Δ := Real.log_nonneg (le_max_left _ _)
  have h_le_hyp_564 : logDef_42 F + logHeightFinrankDef_2 Δ ≤ c.θ / 4 := by
    unfold Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.logDef_42; linarith
  have h_ne_zero_hyp_2022 : 0 ≤ c.θ := by linarith
  have hΛ : ∀ f, aeval c.z (c.Λ f) ≠ 0 := fun f => (c.lead f).2.1
  have h_sum_hyp_258 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ mass_2 v := fun v => Real.log_natCast_nonneg _
  obtain ⟨e, S', he, hS'⟩ := witt_subspace_le_of_log_abs_lem c
  have h_subset_hyp_10 : S' ⊆ c.S := hS' ▸ Finset.filter_subset _ _
  have hε : ∀ v ∈ S', ∃ ε : 𝓞 F, 1 - ε ∈ v.asIdeal ^ e v ∧ (∀ w ∈ S', w ≠ v → ε ∈ w.asIdeal ^ e w) ∧
      ∀ y ∈ v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {aeval c.z (c.Λ (c.fin v))}) + e v),
        ε * y ∈ Ideal.span {aeval c.z (c.Λ (c.fin v))} * ∏ w ∈ S', w.asIdeal ^ e w :=
    fun v core_arithmetic_eq_lem_15176 => ideal_prod_ne_of_prime_spectrum_lem S' e core_arithmetic_eq_lem_15176 (hΛ _)
  choose! ε prop_fld_734 hε2 h_le_hyp_3184 using hε
  have hP1 : 1 - ∑ v ∈ S', ε v ∈ ∏ w ∈ S', w.asIdeal ^ e w := ideal_sum_mem_of_prime_spectrum_lem S' e ε prop_fld_734 hε2
  have hP0 : (∏ w ∈ S', w.asIdeal ^ e w) ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact w.ne_bot)
  have h_ideal_hyp_130 : ∀ x : 𝓞 F, x ≠ 0 → Ideal.span {x} ≠ ⊥ := fun x hx => by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hI₁ : Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot] at hP0 ⊢
    refine mul_ne_zero ?_ (mul_ne_zero ?_ hP0)
    · rw [Ideal.zero_eq_bot]; exact h_ideal_hyp_130 Δ hΔ
    · rw [Ideal.zero_eq_bot]; exact h_ideal_hyp_130 Θ hΘ
  obtain ⟨U, m, h_le_hyp_6554, h_step_hyp_16730, h_step_hyp_54096, h_subset_hyp_240, hm0, _⟩ := inf_place_ideal_norm_ideal_exists_lem hB _ hI₁
  have hm : m ≠ ⊥ := by
    intro h; rw [h, Ideal.absNorm_bot] at hm0; exact lt_irrefl _ hm0
  have hI₂ : Ideal.span {Δ} ^ 2 * m ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot] at hm ⊢
    refine mul_ne_zero (pow_ne_zero _ ?_) hm
    rw [Ideal.zero_eq_bot]; exact h_ideal_hyp_130 Δ hΔ
  obtain ⟨M, m₂, prop_fld_1538, h_step_hyp_27176, _, h_step_hyp_50320, _, _⟩ := inf_place_ideal_norm_ideal_exists_lem hB _ hI₂
  have h_mem_hyp_1550 : M ∈ Ideal.span {Δ} ^ 2 * m :=
    (Ideal.span_singleton_le_iff_mem _).1 (h_step_hyp_27176 ▸ Ideal.mul_le_left)
  have h_mem_hyp_2680 : U ∈ Ideal.span {Δ} :=
    (Ideal.span_singleton_le_iff_mem _).1 (h_step_hyp_16730 ▸ (Ideal.mul_le_left.trans Ideal.mul_le_left))
  have h_dvd_hyp_148 : Δ ∣ U := Ideal.mem_span_singleton.1 h_mem_hyp_2680
  have h_sum_hyp_274 : Δ ∣ M := Ideal.mem_span_singleton.1 ((Ideal.mul_le_left.trans (Ideal.pow_le_self two_ne_zero)) h_mem_hyp_1550)
  have h_eq_hyp_8536 := ideal_norm_ideal_mem_of_prime_spectrum_lem_8 S' e hΔ hΘ
  have h_eq_hyp_2922 := Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.finrank_lt_lem_14 F Δ Δ hΔ hΔ
  have h_eq_hyp_6620 := Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.finrank_lt_lem_14 F Θ Θ hΘ hΘ
  have h_log_hyp_66 : Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) : ℝ) ≤
      finrank ℚ F * logNorm U := by
    have hsplit : (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) * m) : ℝ) =
        Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) * Ideal.absNorm m := by
      rw [map_mul Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) m, Nat.cast_mul]
    rw [← ideal_norm_ideal_mem_of_fin_place_lem_2 U h_le_hyp_6554, h_step_hyp_16730, hsplit,
      Real.log_mul (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff]))).ne'
        (Nat.cast_pos.2 hm0).ne']
    linarith [Real.log_natCast_nonneg (Ideal.absNorm m)]
  have h_sum_mem_hyp_26 : ∑ w ∈ S', (e w : ℝ) * mass_2 w ≤ finrank ℚ F * (k ^ 3 * c.θ) := by
    have h1 : ∑ w ∈ S', (e w : ℝ) * mass_2 w ≤ ∑ w ∈ c.S, (c.up w : ℝ) * mass_2 w := by
      refine (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (h_sum_hyp_258 w)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg h_subset_hyp_10 fun w _ _ => mul_nonneg (Nat.cast_nonneg _) (h_sum_hyp_258 w))
      rw [he w]; exact_mod_cast Nat.sub_le _ _
    have h2 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * |c.V v| :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    linarith [c.bounded]
  have h_le_hyp_2364 : logNorm Δ ≤ logHeightFinrankDef_2 Δ := h_eq_hyp_2922.2.1
  refine ⟨U, M, h_le_hyp_6554, prop_fld_1538, h_dvd_hyp_148, h_sum_hyp_274, ?_, h_step_hyp_54096, ?_, ?_, fun x => ?_⟩
  ·
    have h1 : Real.log (Ideal.absNorm (Ideal.span {Δ} ^ 2 * m) : ℝ) ≤ 2 * (finrank ℚ F * logHeightFinrankDef_2 Δ) + finrank ℚ F * logDef_42 F := by
      rw [map_mul, map_pow, Nat.cast_mul, Nat.cast_pow, Real.log_mul (pow_pos (ideal_norm_ideal_lt_lem_2 Δ hΔ) 2).ne'
        (Nat.cast_pos.2 hm0).ne', Real.log_pow, ideal_norm_ideal_mem_of_fin_place_lem_2 Δ hΔ]
      push_cast
      nlinarith [(by assumption : Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * logDef_42 F)]
    have h2 : Real.log (Ideal.absNorm (Ideal.span {Δ} ^ 2 * m) : ℝ) / finrank ℚ F ≤ 2 * logHeightFinrankDef_2 Δ + logDef_42 F := by
      rw [div_le_iff₀ hd]; linarith
    linarith
  ·
    have h1 : Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) : ℝ) /
        finrank ℚ F ≤ logHeightFinrankDef_2 Δ + logNorm Θ + k ^ 3 * c.θ := by
      rw [div_le_iff₀ hd, h_eq_hyp_8536]; nlinarith
    nlinarith
  ·
    have h1 : ∑ v ∈ c.S, ((c.up v : ℝ) - nat_deg_exists_lem v (aeval c.z (c.Λ (c.fin v)))) * mass_2 v ≤
        ∑ w ∈ S', (e w : ℝ) * mass_2 w := by
      rw [hS', Finset.sum_filter_of_ne (fun v _ h => Nat.pos_of_ne_zero fun h0 => h (by rw [h0]; simp))]
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (h_sum_hyp_258 v)
      rw [he v, sub_le_iff_le_add]
      exact_mod_cast le_tsub_add
    nlinarith [h_eq_hyp_2922.1]
  ·
    have h_exists_hyp_50 : ∀ f, ∃ θ' : 𝓞 F, Θ = aeval c.z (c.Λ f) * θ' := fun f =>
      (Finset.dvd_prod_of_mem (fun g => aeval c.z (c.Λ g)) (Finset.mem_univ f)).trans log_height_le_lem_26
    choose θ' h_step_hyp_27092 using h_exists_hyp_50
    have h_eq_hyp_322 : Ideal.span {Δ * U} = (Ideal.span {Δ} ^ 2 * m) * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) := by
      rw [← Ideal.span_singleton_mul_span_singleton, h_step_hyp_16730]; ring
    have h_mem_hyp_3358 : ∀ y ∈ Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w, Δ * U ∣ M * y := fun y hy => by
      rw [← Ideal.mem_span_singleton, h_eq_hyp_322]; exact Ideal.mul_mem_mul h_mem_hyp_1550 hy
    have h0 : Δ * U ∣ M * Θ * x * (1 - ∑ v ∈ S', ε v) := by
      have : M * Θ * x * (1 - ∑ v ∈ S', ε v) = M * (Θ * (x * (1 - ∑ v ∈ S', ε v))) := by ring
      rw [this]
      exact h_mem_hyp_3358 _ (Ideal.mem_span_singleton_mul.2 ⟨_, Ideal.mul_mem_left _ x hP1, rfl⟩)
    obtain ⟨a, ha⟩ := h0
    have h_step_hyp_31994 : ∀ v ∈ S', ∀ ψ ∈ c.use (c.fin v),
        Δ * U ∣ M * θ' (c.fin v) * x * ε v * aeval c.z (c.μ (c.fin v) ψ) := by
      intro v core_arithmetic_eq_lem_15176 ψ hψ
      have h_mem_hyp_2832 : v ∈ c.S := h_subset_hyp_10 core_arithmetic_eq_lem_15176
      have matrix_linear_eq_of_mvpoly_poly_lem_12 : 0 < e v := by
        have hv' : v ∈ c.S.filter (fun v => 0 < e v) := hS' ▸ core_arithmetic_eq_lem_15176
        exact (Finset.mem_filter.1 hv').2
      have mvpoly_poly_ideal_exists_lem_42 : nat_deg_exists_lem v (aeval c.z (c.Λ (c.fin v))) + e v = c.up v := by
        have := he v; omega
      have h_val_hyp_204 : aeval c.z (c.μ (c.fin v) ψ) ∈
          v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {aeval c.z (c.Λ (c.fin v))}) + e v) := by
        show _ ∈ v.asIdeal ^ (nat_deg_exists_lem v (aeval c.z (c.Λ (c.fin v))) + e v)
        rw [mvpoly_poly_ideal_exists_lem_42]; exact c.finite v h_mem_hyp_2832 ψ hψ
      obtain ⟨π, hπ, h_step_hyp_39570⟩ := Ideal.mem_span_singleton_mul.1 (h_le_hyp_3184 v core_arithmetic_eq_lem_15176 _ h_val_hyp_204)
      have : M * θ' (c.fin v) * x * ε v * aeval c.z (c.μ (c.fin v) ψ) = M * (Θ * (x * π)) := by
        rw [h_step_hyp_27092 (c.fin v)]; linear_combination (-(M * θ' (c.fin v) * x)) * h_step_hyp_39570
      rw [this]
      exact h_mem_hyp_3358 _ (Ideal.mem_span_singleton_mul.2 ⟨_, Ideal.mul_mem_left _ x hπ, rfl⟩)
    obtain ⟨B, hB⟩ : ∃ B : Φ → 𝓞 F, B = fun f => ∑ v ∈ S' with c.fin v = f, M * θ' (c.fin v) * x * ε v :=
      ⟨_, rfl⟩
    have hsum : ∑ f, aeval c.z (c.Λ f) * B f = ∑ v ∈ S', M * Θ * x * ε v := by
      calc ∑ f, aeval c.z (c.Λ f) * B f
          = ∑ f, ∑ v ∈ S' with c.fin v = f, aeval c.z (c.Λ (c.fin v)) * (M * θ' (c.fin v) * x * ε v) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [hB, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
            rw [(Finset.mem_filter.1 core_arithmetic_eq_lem_15176).2]
        _ = ∑ v ∈ S', aeval c.z (c.Λ (c.fin v)) * (M * θ' (c.fin v) * x * ε v) :=
            Finset.sum_fiberwise_of_maps_to (fun v _ => Finset.mem_univ _) _
        _ = _ := Finset.sum_congr rfl fun v _ => by rw [h_step_hyp_27092 (c.fin v)]; ring
    have e1 : M * Θ * x = a * (Δ * U) + ∑ f, aeval c.z (c.Λ f) * B f := by
      rw [hsum, ← Finset.mul_sum]
      linear_combination ha
    have h_dvd_hyp_20 : ∀ f, Δ ∣ B f := fun f => by
      rw [hB]; exact Finset.dvd_sum fun v _ => ((h_sum_hyp_274.mul_right _).mul_right _).mul_right _
    have h_step_hyp_33440 : ∀ f, ∀ ψ ∈ c.use f, Δ * U ∣ B f * aeval c.z (c.μ f ψ) := by
      intro f ψ hψ
      rw [hB]; dsimp only
      rw [Finset.sum_mul]
      refine Finset.dvd_sum fun v core_arithmetic_eq_lem_15176 => ?_
      obtain ⟨hv1, rfl⟩ := Finset.mem_filter.1 core_arithmetic_eq_lem_15176
      exact h_step_hyp_31994 v hv1 ψ hψ
    have h_ne_zero_hyp_778 : Δ * U ≠ 0 := mul_ne_zero hΔ h_le_hyp_6554
    choose cf hcf using fun f => hR F (B f) (Δ * U) h_ne_zero_hyp_778
    refine ⟨Δ * a + ∑ f, cf f * Δ * aeval c.z (c.Λ f), fun f => B f - cf f * (Δ * U), ?_, ?_, fun f => ⟨?_, ?_, ?_⟩⟩
    · have e2 : ∑ f, (B f - cf f * (Δ * U)) * aeval c.z (c.Λ f) =
          ∑ f, aeval c.z (c.Λ f) * B f - (∑ f, cf f * Δ * aeval c.z (c.Λ f)) * U := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun f _ => by ring
      rw [e2, e1]; ring
    · exact dvd_add (dvd_mul_right _ _) (Finset.dvd_sum fun f _ => (dvd_mul_left Δ (cf f)).mul_right _)
    · exact dvd_sub (h_dvd_hyp_20 f) ((dvd_mul_right Δ U).mul_left _)
    · have hb1 : 1 ≤ finrankExpDef_4 F * Real.exp (logHeightFinrankDef_2 Δ + logHeightFinrankDef_2 U) := by
        have h_le_hyp_12830 : 0 ≤ logHeightFinrankDef_2 U := Real.log_nonneg (le_max_left _ _)
        have := Real.one_le_exp (add_nonneg h_le_hyp_6980 h_le_hyp_12830)
        nlinarith
      have matrix_linear_eq_lem_8968 : ∀ w : InfinitePlace F, w ((B f - cf f * (Δ * U) : 𝓞 F) : F) ≤
          finrankExpDef_4 F * Real.exp (logHeightFinrankDef_2 Δ + logHeightFinrankDef_2 U) := by
        intro w
        refine (hcf f w).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        refine (Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.WittSubspaceNs446.inf_place_ideal_norm_ideal_le_lem_4 w (Δ * U)).trans ?_
        exact Real.exp_le_exp.2 ((Arithmetic2.AllDegreesForm.PolynomialRingsNs232.core_arithmetic_eq_lem_19088 F Δ U).1)
      have h1 := Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.WittSubspaceNs446.log_le_of_inf_place_lem_28 _ hb1 matrix_linear_eq_lem_8968
      rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at h1
      have h2 : Real.log (finrankExpDef_4 F) ≤ logDef_42 F := by
        unfold Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.logDef_42
        exact Real.log_le_log (by linarith) (by linarith)
      linarith
    · intro ψ hψ
      rw [sub_mul]
      exact dvd_sub (h_step_hyp_33440 f ψ hψ) ((dvd_mul_left (Δ * U) (cf f)).mul_right _)

end Arithmetic2.Flat
