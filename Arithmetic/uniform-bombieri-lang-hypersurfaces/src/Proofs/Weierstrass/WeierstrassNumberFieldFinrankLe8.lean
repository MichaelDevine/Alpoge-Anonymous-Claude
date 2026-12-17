module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField9

@[expose] public section

namespace AuxNs3019.AuxNs4284

open aux_sym_4157 IsDedekindDomain NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma finrank_ideal_le_of_weierstrass_lem_7 (W : WeierstrassCurve F) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v ∉ S, aux_sym_164 v W ≤ 1) :
    weierstrassFinrankIdealDef W ≤ (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
  unfold weierstrassFinrankIdealDef
  gcongr
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun v aux_sym_6589 ↦ ?_]
  · refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [finsum_eq_if]
    split_ifs
    exacts [le_rfl, Real.log_natCast_nonneg _]
  · by_contra h_step_36671
    have h2 : aux_sym_164 v W ≠ 2 := by have := hS v h_step_36671; omega
    simp [Function.mem_support, h2] at aux_sym_6589

private lemma log_le_lem_51 {n g : ℕ} (h : n ≤ 2 ^ g) : log n ≤ g := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc log n ≤ log ((2 : ℝ) ^ g) :=
        Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast h)
    _ = g * log 2 := by rw [Real.log_pow]
    _ ≤ g * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    _ = g := mul_one _

private lemma finrank_ideal_le_of_finset_lem_5 (S : Finset (HeightOneSpectrum (𝓞 F))) {g : ℕ}
    (hS : ∏ v ∈ S, Ideal.absNorm v.asIdeal ≤ 2 ^ g) :
    (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤ g := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hsum : ∑ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ) ≤ g := by
    rw [← Real.log_prod fun v _ ↦ by
      exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)]
    exact_mod_cast log_le_lem_51 hS
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private lemma log_le_lem_502 {g : ℕ} (h : (discr F).natAbs ≤ 2 ^ g) :
    1 + log |(discr F : ℝ)| ≤ g + 1 := by
  have := log_le_lem_51 h
  rw [Nat.cast_natAbs, Int.cast_abs] at this
  linarith

theorem aux_lem_11256 : auxDef_7113 := by
  intro A hA F _ _ S g ⟨hD, hS⟩ j ⟨W, p, hΔ, hj, aux_sym_1264, hp, h_step_39048, h_step_34892⟩
  subst hj
  have h := hA F W p hΔ hp h_step_39048 h_step_34892
  have ha := (finrank_ideal_le_of_weierstrass_lem_7 W S aux_sym_1264).trans (finrank_ideal_le_of_finset_lem_5 S hS)
  have hl := log_le_lem_502 hD
  have hB : (0 : ℝ) ≤ auxDef_11648 A (finrank ℚ F) := Nat.cast_nonneg _
  unfold aux_decl_510
  push_cast
  nlinarith

end AuxNs3019.AuxNs4284
