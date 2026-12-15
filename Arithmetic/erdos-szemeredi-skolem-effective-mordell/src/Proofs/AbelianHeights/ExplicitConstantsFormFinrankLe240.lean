module
public import Proofs.ArtinGalois.ExplicitConstantsFormArtinGaloisLe
public import Proofs.AbelianHeights.SumProductCoreArithmetic28
public import Proofs.ArtinGalois.SumProductArtinGaloisEq

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real NumberField IsDedekindDomain Module Arithmetic2.V.EffectiveForm Height

private lemma finrank_le_lem_240 {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    (φ : K' →+* K) : finrank ℚ K' ≤ finrank ℚ K :=
  LinearMap.finrank_le_finrank_of_injective (f := φ.toRatAlgHom.toLinearMap) φ.injective

private lemma polynomial_rings_prop_lem_1250 {K K' σ : Type} [Field K] [Field K'] (φ : K' →+* K) (e : ℕ) (t : σ → K')
    (h : Exceptional e t) : Exceptional e (fun i => φ (t i)) := by
  obtain ⟨H, hH, hb, h0⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have := DFunLike.congr_fun (MvPolynomial.comp_aeval t φ.toIntAlgHom) H
  simp only [AlgHom.comp_apply, h0, map_zero] at this
  simpa using this.symm

private lemma finrank_log_le_lem_38 {K : Type} [Field K] [NumberField K] (x : K) : affineHeight (x - 1) ≤ affineHeight x + Real.log 2 := by
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have h := logHeight₁_sub_le x 1
  rw [logHeight₁_one, totalWeight_eq_finrank] at h
  unfold affineHeight
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

theorem abelian_heights_eq_lem_2950 : IsArtinGaloisEqPred1790 := by
  intro matrix_linear_eq_lem_10600 G core_arithmetic_le_lem_226 r k g ε h_lt_hyp_224 h_step_hyp_53530 h_step_hyp_19706 K _ _ hK S s u T hT hs hu hS h_sum_hyp_338 h_step_hyp_4510 h_step_hyp_41356
  obtain ⟨K', _, _, φ, v, core_arithmetic_eq_lem_15176, hgen⟩ := artin_galois_eq_lem_8776 K (k + 1) (Fin.cons s u)
  have abs_sum_le_lem_246 : φ (v 0) = s := by simpa using core_arithmetic_eq_lem_15176 0
  have hvs : ∀ j : Fin k, φ (v j.succ) = u j := fun j => by simpa using core_arithmetic_eq_lem_15176 j.succ
  obtain ⟨h_le_hyp_2630, Q, h_lt_hyp_898, witt_subspace_eq_zero_lem_174, hunit⟩ := core_arithmetic_prop_lem_28 K K' φ S
  have h_finrank_le_hyp_42 : finrank ℚ K' ≤ finrank ℚ K := finrank_le_lem_240 φ
  have hs' : v 0 ≠ 0 := fun h => hs (by rw [← abs_sum_le_lem_246, h, map_zero])
  have hu' : ∀ j : Fin k, v j.succ ≠ 0 ∧ v j.succ ≠ 1 := fun j =>
    ⟨fun h => (hu j).1 (by rw [← hvs j, h, map_zero]), fun h => (hu j).2 (by rw [← hvs j, h, map_one])⟩
  have h_not_hyp_154 : ¬ Exceptional (G g) (fun o : Option (Fin k) => o.elim (v 0) fun j => v j.succ) := by
    intro h
    apply h_step_hyp_41356
    convert polynomial_rings_prop_lem_1250 φ _ _ h using 2 with o
    cases o <;> simp [abs_sum_le_lem_246, hvs]
  have hQ : ∀ p ∉ Q, nat_deg_exists_lem p (v 0) = 0 ∧ ∀ j : Fin k, nat_deg_exists_lem p (v j.succ) = 0 := fun p hp =>
    ⟨hunit _ hs' (fun q hq => by rw [abs_sum_le_lem_246]; exact (hS q hq).1) p hp,
      fun j => hunit _ (hu' j).1 (fun q hq => by rw [hvs j]; exact (hS q hq).2 j) p hp⟩
  have main := core_arithmetic_le_lem_226 g k h_lt_hyp_224 K' (h_finrank_le_hyp_42.trans (hK.trans h_step_hyp_53530))
    (v 0) (fun j => v j.succ) hs' hu' h_not_hyp_154 Q hQ
  set d' : ℝ := (finrank ℚ K' : ℝ) with h_step_hyp_10888
  have hd' : 1 ≤ d' := by
    have := finrank_pos (R := ℚ) (M := K')
    rw [h_step_hyp_10888]; exact_mod_cast this
  have hlh : ∀ x : K', logHeight₁ x = d' * affineHeight x := fun x => by
    unfold affineHeight; rw [← h_step_hyp_10888]; field_simp
  have h_log_height_hyp_38 : ∀ j : Fin k, affineHeight (v j.succ) = affineHeight (u j) := fun j => by rw [← h_le_hyp_2630, hvs]
  have hX : 0 ≤ ∑ j, affineHeight (u j) :=
    sum_nonneg fun j _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hsum : ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1)) ≤
      d' * (3 * ∑ j, affineHeight (u j) + 2 * k * Real.log 2) := by
    calc ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1))
        ≤ ∑ j : Fin k, d' * (3 * affineHeight (u j) + 2 * Real.log 2) := by
          refine sum_le_sum fun j _ => ?_
          rw [hlh, hlh, ← h_log_height_hyp_38]
          have := finrank_log_le_lem_38 (v j.succ)
          nlinarith
      _ = d' * (3 * ∑ j, affineHeight (u j) + 2 * k * Real.log 2) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum]
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hε' : 3 ≤ ε * g := h_step_hyp_19706
  have hε : 0 < ε := by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have h_log_height_sum_hyp : (logHeight₁ (v 0) + ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1))) /
      ((g : ℝ) + 1) ≤ d' * (T + ε * ∑ j, affineHeight (u j) + 2 * k * Real.log 2) := by
    rw [div_le_iff₀ (by positivity)]
    have h0 : logHeight₁ (v 0) ≤ d' * T := by rw [hlh, ← h_le_hyp_2630, abs_sum_le_lem_246]; nlinarith
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have key : T + 3 * ∑ j, affineHeight (u j) + 2 * k * Real.log 2 ≤
        (T + ε * ∑ j, affineHeight (u j) + 2 * k * Real.log 2) * ((g : ℝ) + 1) := by
      nlinarith [mul_nonneg hT hg0, mul_nonneg (mul_nonneg hk diff_on_diff_exists_lem_8) hg0, mul_le_mul_of_nonneg_right hε' hX,
        mul_nonneg hε.le hX]
    nlinarith [mul_le_mul_of_nonneg_left key (by linarith : (0 : ℝ) ≤ d')]
  have hdisc : Real.log |(discr K' : ℝ)| ≤ d' * (4 * r ^ 2 * T + 2 * r ^ 2) := by
    refine matrix_linear_eq_lem_10600 r K' (k + 1) v T (h_finrank_le_hyp_42.trans hK) hT hgen fun j => ?_
    rw [← h_le_hyp_2630, core_arithmetic_eq_lem_15176 j]
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using h_sum_hyp_338
    · simpa using h_step_hyp_4510 i
  have h_step_hyp_61362 : (∑ q ∈ S, ∑ j, (max 0 (nat_deg_exists_lem q (u j - 1)) : ℝ) * logNorm q) / finrank ℚ K ≤
      (∑ p ∈ Q, ∑ j : Fin k, (max 0 (nat_deg_exists_lem p (v j.succ - 1)) : ℝ) * logNorm p) / d' := by
    rw [sum_comm, sum_div, sum_comm, sum_div]
    refine sum_le_sum fun j _ => ?_
    have := witt_subspace_eq_zero_lem_174 (v j.succ - 1)
    rwa [map_sub, map_one, hvs] at this
  have hQ' : ∑ p ∈ Q, logNorm p ≤ (∑ q ∈ S, logNorm q) * d' := by
    rwa [div_le_iff₀ (by linarith)] at h_lt_hyp_898
  have hG : (G g : ℝ) ≤ G g * d' := le_mul_of_one_le_right (Nat.cast_nonneg _) hd'
  refine h_step_hyp_61362.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have core_arithmetic_eq_lem_1694 : d' * (2 * k * Real.log 2) ≤ d' * (2 * k) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  linarith [main, h_log_height_sum_hyp, hdisc, core_arithmetic_eq_lem_1694, hQ', hG]

end Corollaries.SumProduct.ExplicitConstantsForm
