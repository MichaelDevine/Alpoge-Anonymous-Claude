module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField16

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma aux_sym_6339 (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

private lemma log_le_lem_414 : 1 ≤ 1 + log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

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

private lemma aux_lem_1232 (hR : weierstrassNumberFieldPrimeDef_12) (hT : weierstrassNumberFieldDef_17) (aux_sym_5952 : weierstrassNumberFieldFinrankDef_42) :
    weierstrassNumberFieldFinrankDef_13 := by
  intro d
  obtain ⟨C, hC⟩ := hR
  obtain ⟨A, hA⟩ := aux_sym_5952 (1 / 200) (by norm_num) d
  refine ⟨8 * (7 * |C| + |A|), fun F _ _ hd W p hΔ hp h_step_39048 h_step_34892 ↦ ?_⟩
  have hl := log_le_lem_414 (F := F)
  have h_step_52312 := hA F hd W hΔ
  set l := 1 + log |(discr F : ℝ)|
  have hh := aux_sym_6339 (aux_sym_4971 W)
  have h_step_27543 := hC F W p hΔ hp (by omega) h_step_34892
  obtain ⟨hsplit, ha⟩ := hT F W hΔ
  have hp' : (14 : ℝ) ≤ p + 1 := by exact_mod_cast Nat.succ_le_succ h_step_39048
  have h_step_43002 : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h_step_54768 := mul_le_mul_of_nonneg_right h_step_43002 hh
  have h_step_8071 : |C| ≤ |C| * l := le_mul_of_one_le_right (abs_nonneg C) hl
  have h_step_7740 : A * l ≤ |A| * l := mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have h_step_49338 : 0 ≤ |A| * l := mul_nonneg (abs_nonneg A) (by linarith)
  linarith [le_abs_self C, abs_nonneg C]

theorem aux_lem_11636 : auxDef_9668 := by
  intro hR hT aux_sym_5952
  have h_step_38945 := aux_lem_1232 hR hT aux_sym_5952
  refine ⟨h_step_38945, fun F _ _ S ↦ ?_⟩
  obtain ⟨A, hA⟩ := h_step_38945 (finrank ℚ F)
  set B := 85 * ((∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) +
    A * (1 + log |(discr F : ℝ)|) with h_step_18648
  refine (finite_setOfPred_logHeight₁_le F (finrank ℚ F * B)).subset ?_
  rintro _ ⟨W, p, hΔ, rfl, hS, hp, h_step_39048, h_step_34892⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h := hA F rfl W p hΔ hp h_step_39048 h_step_34892
  have hS' := finrank_ideal_le_of_weierstrass_lem_7 W S hS
  have h_step_43670 : ht (aux_sym_4971 W) ≤ B := by rw [h_step_18648]; linarith
  exact (div_le_iff₀' hd).mp h_step_43670

end AuxNs3019
