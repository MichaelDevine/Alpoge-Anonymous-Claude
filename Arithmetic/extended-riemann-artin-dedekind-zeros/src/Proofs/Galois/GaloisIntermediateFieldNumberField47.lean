module

public import Proofs.Galois.GaloisNumberFieldPlace33
public import Proofs.NumberField.NumberFieldIdealComplexLe
public import Proofs.Galois.GaloisNumberFieldIdealMem5
public import Proofs.Galois.GaloisNumberFieldSubmodule5
public import Proofs.NumberField.NumberFieldComplexDeriv2
public import Proofs.Galois.GaloisNumberFieldIdealEq6
public import Proofs.Galois.GaloisIntermediateFieldNumberField48
public import Proofs.NumberField.NumberFieldSubmoduleIdealEq5
public import Proofs.Galois.GaloisNumberFieldIdealLe6
public import Proofs.Galois.GaloisNumberFieldEq2

@[expose] public section

namespace aux_sym_10207.AuxNs135

open NumberField IsDedekindDomain

open scoped Classical

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

namespace AuxNs2701

theorem ideal_complex_lem_4 (φ : Gal(M/ℚ) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
      if ¬ ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M then
        complexSumDef_3 (K := ℚ) φ vj.1 (vj.2 + 1) * Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
          (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s))
      else 0) (∑ σ, φ σ * galoisComplexSumDef σ s) := by
  set F : ℕ × ℕ → ℂ := fun pj => ∑ σ, φ σ * primeComplexLogDef_2 (aux_sym_9833.idealAlgHomPrimeDef M) σ s pj with h_step_29193
  have hF : HasSum F (∑ σ, φ σ * galoisComplexSumDef σ s) :=
    hasSum_sum fun σ _ => (of_complex_lem_480 σ hs).hasSum.mul_left (φ σ)
  set e : HeightOneSpectrum (𝓞 ℚ) × ℕ → ℕ × ℕ :=
    fun vj => (Ideal.absNorm vj.1.asIdeal, vj.2 + 1) with h_step_43349
  have he : Function.Injective e := by
    rintro ⟨v, j⟩ ⟨w, k⟩ h
    simp only [h_step_43349, Prod.mk.injEq] at h
    exact Prod.ext (ideal_injective_lem h.1) (by simpa using h.2)
  have aux_sym_6647 : ∀ x ∉ Set.range e, F x = 0 := by
    rintro ⟨p, j⟩ hx
    have hnot : ¬ (p.Prime ∧ 1 ≤ j) := by
      rintro ⟨hp, hj⟩
      obtain ⟨v, aux_sym_6589⟩ := ideal_eq_of_prime_lem hp
      exact hx ⟨(v, j - 1), Prod.ext aux_sym_6589 (by simp only [h_step_43349]; omega)⟩
    simp only [h_step_29193, primeComplexLogDef_2, hnot, if_false, mul_zero, Finset.sum_const_zero]
  have h2 := (he.hasSum_iff aux_sym_6647).mpr hF
  convert h2 using 1
  funext ⟨v, j⟩
  have hp := ideal_prime_lem v
  simp only [Function.comp, h_step_29193, h_step_43349, primeComplexLogDef_2, hp, true_and, le_add_iff_nonneg_left,
    zero_le, if_true]
  push_cast
  simp only [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, mul_zero,
    zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hd : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M
  · simp [hd, aux_sym_9833.idealAlgHomPrimeDef]
  · rw [if_pos hd, ← ideal_complex_lem_2 φ v hd (j + 1) (by omega), Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring

theorem aux_lem_3360 (hR : galoisNumberFieldPlaceDef) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
      (∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → ‖E s‖ ≤ C) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ s.re → c ≤ ‖E s‖) ∧
      ∀ s : ℂ, 1 < s.re → HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
        if ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M then
          complexSumDef_3 (K := ℚ) (subgroupComplexDef_12 H ψ) vj.1 (vj.2 + 1) *
            Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
            (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s))
        else 0) (deriv E s / E s) := by
  obtain ⟨c, hc, -⟩ := hR (IntermediateField.fixedField H) M (subgroupComplexDef_13 H ψ)
  have hrc : galoisIdealComplexDef (subgroupComplexDef_13 H ψ) c := hc
  set B : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {v | ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ discr M} with h_step_18648
  have hB : B.Finite := ideal_of_number_field_lem_3 M
  set T := (aux_lem_22786 (K := IntermediateField.fixedField H) hB).toFinset with hT
  have hN : ∀ w ∈ T, 2 ≤ Ideal.absNorm w.asIdeal := fun w _ => aux_sym_4864 w
  have ha : ∀ w ∈ T, ‖c.toFun w.asIdeal‖ ≤ 1 := fun w _ => c.norm_le_one _
  set E₀ := complexFinsetProdDef_8 T (fun w => Ideal.absNorm w.asIdeal) (fun w => c.toFun w.asIdeal) with h_step_35869
  refine ⟨E₀, complex_deriv_lem_177 _ _ _ hN, fun s hs => ne_zero_of_complex_norm_lem_3 _ _ _ hN ha hs,
    complex_norm_le_lem_107 _ _ _ hN ha, complex_norm_le_lem_95 _ _ _ hN ha, fun s hs => ?_⟩
  have h1 := complex_deriv_of_norm_lem_5 T (fun w => Ideal.absNorm w.asIdeal)
    (fun w => c.toFun w.asIdeal) hN ha (s := s) (by linarith)
  rw [complex_eq_of_subgroup_lem H ψ]
  convert ideal_complex_mem_of_galois_lem (fun g => (subgroupComplexDef_13 H ψ g : ℂ)) B (s := s)
    (t := deriv E₀ s / E₀ s) ?_ using 1
  · funext vj
    by_cases h : ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M
    · have h' : vj.1 ∈ B := h
      rw [if_pos h, if_pos h']
    · have h' : vj.1 ∉ B := h
      rw [if_neg h, if_neg h']
  have hinj : Function.Injective
      (fun aux_sym_7763 : T × ℕ => ((aux_sym_7763.1 : HeightOneSpectrum (𝓞 (IntermediateField.fixedField H))), aux_sym_7763.2)) := by
    rintro ⟨⟨w, hw⟩, j⟩ ⟨⟨w', hw'⟩, j'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  refine (hinj.hasSum_iff ?_).mp ?_
  · rintro ⟨w, j⟩ hx
    rw [if_neg]
    intro hw
    exact hx ⟨(⟨w, (Set.Finite.mem_toFinset _).mpr hw⟩, j), rfl⟩
  · convert h1 using 1
    funext ⟨⟨w, hw⟩, j⟩
    have hw' : ∃ v ∈ B, Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 (IntermediateField.fixedField H)))
        w.asIdeal = v.asIdeal := by
      have hw₁ := hw
      rw [hT, Set.Finite.mem_toFinset] at hw₁
      exact hw₁
    simp only [Function.comp]
    rw [if_pos hw', complex_eq_of_galois_lem _ c hrc w (j + 1) (by omega)]

end AuxNs2701

open AuxNs2701 in
theorem complex_deriv_ne_zero_of_subgroup_lem (hR : galoisNumberFieldPlaceDef) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, 0 < s.re → E s ≠ 0) ∧
      (∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → ‖E s‖ ≤ C) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 2 ≤ s.re → c ≤ ‖E s‖) ∧
      ∀ s : ℂ, 1 < s.re → ∑ σ, subgroupComplexDef_12 H ψ σ * galoisComplexSumDef σ s =
        -deriv (complexSumDef_24 (subgroupComplexDef_12 H ψ)) s - deriv E s / E s := by
  obtain ⟨E, hE, h_step_4308, h_step_8288, h_step_4305, h_step_47734⟩ := aux_lem_3360 hR H ψ
  refine ⟨E, hE, h_step_4308, h_step_8288, h_step_4305, fun s hs => ?_⟩
  have hsum := (ideal_complex_lem_4 (subgroupComplexDef_12 H ψ) hs).add (h_step_47734 s hs)
  have h_step_27684 : HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
      complexSumDef_3 (K := ℚ) (subgroupComplexDef_12 H ψ) vj.1 (vj.2 + 1) * Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
        (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s)))
      (∑ σ, subgroupComplexDef_12 H ψ σ * galoisComplexSumDef σ s + deriv E s / E s) := by
    convert hsum using 1
    funext vj
    by_cases h : ((Ideal.absNorm vj.1.asIdeal : ℕ) : ℤ) ∣ discr M <;> simp [h]
  rw [(ideal_complex_lem_8 (subgroupComplexDef_12 H ψ) hs).deriv, h_step_27684.tsum_eq]
  ring

theorem eq_of_complex_lem_1009 (σ τ : Gal(M/ℚ)) (s : ℂ) :
    galoisComplexSumDef (τ * σ * τ⁻¹) s = galoisComplexSumDef σ s := by
  unfold galoisComplexSumDef
  congr 1
  funext pj
  unfold primeComplexLogDef_2
  split_ifs with h
  · congr 3
    refine Finset.sum_bij' (fun c _ => τ⁻¹ * c * τ) (fun c _ => τ * c * τ⁻¹)
      (fun c hc => ?_) (fun c hc => ?_) (fun c _ => by group) (fun c _ => by group)
      (fun c _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      have aux_sym_5406 : (τ⁻¹ * c * τ) ^ pj.2 = τ⁻¹ * c ^ pj.2 * τ := by
        simpa using conj_pow (a := τ⁻¹) (b := c) (i := pj.2)
      rw [aux_sym_5406, hc]
      group
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [conj_pow, hc]
    · rw [← AuxNs2701.aux_eq_lem_2696 (τ⁻¹ * c * τ) τ]
      congr 1
      group
  · rfl

end aux_sym_10207.AuxNs135
