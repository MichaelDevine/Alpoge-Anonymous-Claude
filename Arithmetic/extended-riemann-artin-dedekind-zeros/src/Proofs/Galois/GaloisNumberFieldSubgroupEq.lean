module

public import Proofs.NumberField.NumberFieldComplexSum
public import Proofs.Analytic.ComplexAnalyticDerivNe
public import Proofs.Galois.GaloisIntermediateFieldNumberField47
public import Proofs.NumberField.NumberFieldIdealComplexLe

@[expose] public section

namespace aux_sym_10207.AuxNs6470

open NumberField

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem aux_lem_301 (hR : galoisNumberFieldPlaceDef) (hMI : subgroupComplexCardDef_3) (D : AuxNs208 (aux_sym_9833.idealAlgHomPrimeDef M)) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (h_step_46593 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ complexDef_449 ψ * Complex.exp (complexSumDef_24 (subgroupComplexDef_12 H ψ) s))
    (γ : ℝ) :
    (analyticOrderNatAt F (1 / 2 + γ * Complex.I) : ℂ) = ∑ g, D.aux_sym_153 γ g * subgroupComplexDef_12 H ψ g := by
  classical
  obtain ⟨E, h_step_24047, h_step_4308, -, -, h_step_12015⟩ := AuxNs135.complex_deriv_ne_zero_of_subgroup_lem hR H ψ
  have hN : (Fintype.card Gal(M/ℚ) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h_step_47938 : ∑ g, subgroupComplexDef_12 H ψ g = (Fintype.card Gal(M/ℚ) : ℂ) * (complexDef_449 ψ : ℂ) := by
    have h := hMI Gal(M/ℚ) H ψ
    rw [Nat.card_eq_fintype_card] at h
    have he : (complexDef_449 ψ : ℂ) = (Fintype.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, subgroupComplexDef_12 H ψ g := by
      rw [h]
      by_cases hψ : ψ = 1 <;> simp [complexDef_449, hψ]
    rw [he, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  set b : D.idx → ℂ := fun k => ∑ σ, subgroupComplexDef_12 H ψ σ * D.coef σ k with hb
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have key : ∀ (n : ℕ) (u X L' : ℂ), u ≠ 0 → X ≠ 0 →
      ((n : ℂ) * u ^ (n - 1) * 1 * X + u ^ n * (X * L')) / (u ^ n * X) = n / u + L' := by
    intro n u X L' hu hX
    rcases n with _ | k
    · simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul, zero_div]
      field_simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      field_simp
  have h_step_11503 : ∀ s : ℂ, 1 < s.re →
      F s ≠ 0 ∧ deriv F s / F s = (complexDef_449 ψ : ℂ) / (s - 1) + deriv (complexSumDef_24 (subgroupComplexDef_12 H ψ)) s := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := by
      refine sub_ne_zero.mpr ?_
      rintro rfl
      simp at hs
    have hL := AuxNs135.ideal_complex_lem_8 (subgroupComplexDef_12 H ψ) hs
    have aux_sym_398 : F =ᶠ[nhds s] fun t => (t - 1) ^ complexDef_449 ψ * Complex.exp (complexSumDef_24 (subgroupComplexDef_12 H ψ) t) :=
      Filter.eventually_of_mem (hopen.mem_nhds hs) (fun t ht => h_step_46593 t ht)
    have h1 : HasDerivAt (fun t : ℂ => (t - 1) ^ complexDef_449 ψ)
        ((complexDef_449 ψ : ℂ) * (s - 1) ^ (complexDef_449 ψ - 1) * 1) s :=
      ((hasDerivAt_id' s).sub_const 1).pow (complexDef_449 ψ)
    have hG : HasDerivAt (fun t => (t - 1) ^ complexDef_449 ψ * Complex.exp (complexSumDef_24 (subgroupComplexDef_12 H ψ) t)) _ s :=
      h1.mul hL.differentiableAt.hasDerivAt.cexp
    have hX : Complex.exp (complexSumDef_24 (subgroupComplexDef_12 H ψ) s) ≠ 0 := Complex.exp_ne_zero _
    refine ⟨?_, ?_⟩
    · rw [h_step_46593 s hs]
      exact mul_ne_zero (pow_ne_zero _ hs1) hX
    · rw [aux_sym_398.deriv_eq, hG.deriv, h_step_46593 s hs]
      exact key _ _ _ _ hs1 hX
  have hFE : ∀ s : ℂ, 1 < s.re → deriv (F * E) s / (F * E) s =
      ∑ k, b k * (deriv (D.fn k) s / D.fn k s) + (fun _ => (0 : ℂ)) s := by
    intro s hs
    obtain ⟨hF0, h_step_55963⟩ := h_step_11503 s hs
    have h_step_44856 : E s ≠ 0 := h_step_4308 s (by linarith)
    have hsplit : deriv (F * E) s / (F * E) s = deriv F s / F s + deriv E s / E s := by
      rw [deriv_mul (hF s) (h_step_24047 s), Pi.mul_apply]
      field_simp
    have hD : ∀ σ, galoisComplexSumDef σ s = 1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) s / D.fn k s) :=
      fun σ => (D.aux_sym_10313 σ s hs).tsum_eq
    have hsum := h_step_12015 s hs
    simp only [hD] at hsum
    have h1 : ∑ σ, subgroupComplexDef_12 H ψ σ * (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
        ∑ k, D.coef σ k * (deriv (D.fn k) s / D.fn k s)) =
        (∑ σ, subgroupComplexDef_12 H ψ σ) * (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1))) -
          ∑ k, b k * (deriv (D.fn k) s / D.fn k s) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, hb]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => by ring
    have hs1 : s - 1 ≠ 0 := by
      refine sub_ne_zero.mpr ?_
      rintro rfl
      simp at hs
    have hc : ((Fintype.card Gal(M/ℚ) : ℂ) * (complexDef_449 ψ : ℂ)) *
        (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1))) = (complexDef_449 ψ : ℂ) / (s - 1) := by
      field_simp
    rw [h1, h_step_47938, hc] at hsum
    rw [hsplit, h_step_55963]
    linear_combination hsum
  have hz : (0 : ℝ) < (1 / 2 + γ * Complex.I : ℂ).re := by simp
  have h_step_26621 := complex_sum_eq_of_deriv_lem (F * E) D.fn b (fun _ => 0) (hF.mul h_step_24047) D.aux_sym_1562
    (differentiableOn_const 0)
    (fun s hs => mul_ne_zero (h_step_11503 s hs).1 (h_step_4308 s (by linarith)))
    (fun k s hs => D.fld_1716 k s (by linarith)) hFE _ hz
  have h_step_38690 : AnalyticAt ℂ E (1 / 2 + γ * Complex.I) := h_step_24047.analyticAt _
  have hFa : AnalyticAt ℂ F (1 / 2 + γ * Complex.I) := hF.analyticAt _
  have hmul : analyticOrderNatAt (F * E) (1 / 2 + γ * Complex.I) =
      analyticOrderNatAt F (1 / 2 + γ * Complex.I) := by
    simp only [analyticOrderNatAt, analyticOrderAt_mul hFa h_step_38690,
      h_step_38690.analyticOrderAt_eq_zero.mpr (h_step_4308 _ hz), add_zero]
  rw [← hmul, h_step_26621]
  simp only [hb, AuxNs208.aux_sym_153, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun k _ => by ring

end aux_sym_10207.AuxNs6470
