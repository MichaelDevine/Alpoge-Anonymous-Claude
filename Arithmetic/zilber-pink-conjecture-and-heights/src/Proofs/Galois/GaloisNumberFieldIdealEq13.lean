import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.Galois.GaloisNumberFieldIdeal10
import Proofs.Galois.GaloisNumberFieldIdeal4
import Proofs.NumberField.NumberFieldSubgroupComplexEq2

namespace AuxNs288
namespace AuxNs4586

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [NumberField L] [IsGalois K L] in
private theorem aux_lem_5192 (v : HeightOneSpectrum (𝓞 K)) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨Q, hQ, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  exact ⟨Q, hQ, (Ideal.over_def Q v.asIdeal).symm⟩

private theorem aux_lem_24980 (Q : Ideal (𝓞 L)) (hQ : Q.IsMaximal) :
    ∃ σ' : Gal(L/K), IsArithFrobAt (𝓞 K) σ' Q := by
  have := hQ
  exact IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q

open scoped Classical in
private theorem complex_card_eq_of_ideal_lem (hr : galoisNumberFieldPlaceDef) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) (hk : 1 ≤ k) (Q : Ideal (𝓞 L))
    (h_step_30683 : Q.IsMaximal) (hQ : Q.under (𝓞 K) = v.asIdeal) (σ' : Gal(L/K))
    (hσ' : IsArithFrobAt (𝓞 K) σ' Q) :
    aux_sym_2043 hr σ v k = if σ⁻¹ * σ' ^ k ∈ Q.inertia Gal(L/K) then
      (Nat.card (Gal(L/K) ⧸ Q.inertia Gal(L/K)) : ℂ) else 0 := by
  have := h_step_30683
  have hc : ∀ ψ : Gal(L/K) →* ℂˣ, (aux_sym_857 hr ψ).toFun v.asIdeal =
      if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then ((ψ σ' : ℂˣ) : ℂ) else 0 := by
    intro ψ
    rw [← hQ]
    exact (hr K L ψ).choose_spec.1 Q σ' hσ'
  unfold aux_sym_2043 aux_decl_572
  rw [← complex_card_eq_of_subgroup_lem_4 hab (Q.inertia Gal(L/K)) (σ⁻¹ * σ' ^ k)]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [hc ψ, complex_eq_lem_16]
  split_ifs with h
  · simp [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
  · rw [zero_pow (by omega), mul_zero]

theorem aux_lem_14440 {v : HeightOneSpectrum (𝓞 K)} (aux_sym_6589 : v ∈ idealDef_16 K L)
    (τ : Gal(L/K)) : v ∉ galoisNumberFieldIdealDef τ := by
  rintro ⟨Q, h_step_30683, hQ, hI, -⟩
  exact aux_sym_6589 Q h_step_30683 hQ hI

open scoped Classical in
theorem complex_card_eq_lem_14 (hr : galoisNumberFieldPlaceDef) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) {k : ℕ} (hk : 1 ≤ k) (aux_sym_6589 : v ∉ idealDef_16 K L) :
    aux_sym_2043 hr σ v k =
      if ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ galoisNumberFieldIdealDef τ then (Nat.card Gal(L/K) : ℂ) else 0 := by
  obtain ⟨Q, h_step_30683, hQ, hI⟩ : ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal ∧
      Q.inertia Gal(L/K) = ⊥ := by
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    exact aux_sym_6589 fun Q hm hu => aux_sym_8036 Q hm hu
  obtain ⟨σ', hσ'⟩ := aux_lem_24980 (K := K) Q h_step_30683
  rw [complex_card_eq_of_ideal_lem hr hab σ v k hk Q h_step_30683 hQ σ' hσ', hI]
  have hcard : Nat.card (Gal(L/K) ⧸ (⊥ : Subgroup Gal(L/K))) = Nat.card Gal(L/K) := by
    rw [← Subgroup.index_eq_card, Subgroup.index_bot]
  rw [hcard]
  have key : σ⁻¹ * σ' ^ k ∈ (⊥ : Subgroup Gal(L/K)) ↔
      ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ galoisNumberFieldIdealDef τ := by
    rw [Subgroup.mem_bot, inv_mul_eq_one]
    constructor
    · intro h
      exact ⟨σ', h.symm, Q, h_step_30683, hQ, hI, hσ'⟩
    · rintro ⟨τ, hτ, Q', h_step_20851, hQ', hI', h_step_55097⟩
      have := h_step_30683
      have := h_step_20851
      have : v.asIdeal.IsMaximal := v.isMaximal
      have : Q.LiesOver v.asIdeal := ⟨hQ.symm⟩
      have : Q'.LiesOver v.asIdeal := ⟨hQ'.symm⟩
      obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal Q Q' Gal(L/K)
      have h1 := hσ'.conj g
      rw [hg, hab g σ', mul_assoc, mul_inv_cancel, mul_one] at h1
      have h2 := h_step_55097.mul_inv_mem_inertia h1
      rw [hI', Subgroup.mem_bot, mul_inv_eq_one] at h2
      subst h2
      exact hτ.symm
  simp only [key]

theorem card_eq_zero_lem_6 (hr : galoisNumberFieldPlaceDef) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) {k : ℕ} (hk : 1 ≤ k) (aux_sym_6589 : v ∈ idealDef_16 K L) :
    (aux_sym_2043 hr σ v k).im = 0 ∧ 0 ≤ (aux_sym_2043 hr σ v k).re ∧
      (aux_sym_2043 hr σ v k).re ≤ (Nat.card Gal(L/K) : ℝ) / 2 := by
  obtain ⟨Q, h_step_30683, hQ⟩ := aux_lem_5192 (L := L) v
  obtain ⟨σ', hσ'⟩ := aux_lem_24980 (K := K) Q h_step_30683
  have aux_sym_8036 := aux_sym_6589 Q h_step_30683 hQ
  rw [complex_card_eq_of_ideal_lem hr hab σ v k hk Q h_step_30683 hQ σ' hσ']
  have hmul : Nat.card (Q.inertia Gal(L/K)) * Nat.card (Gal(L/K) ⧸ Q.inertia Gal(L/K)) =
      Nat.card Gal(L/K) := by
    rw [← Subgroup.index_eq_card]
    exact Subgroup.card_mul_index _
  have h2 : 2 ≤ Nat.card (Q.inertia Gal(L/K)) := (Subgroup.one_lt_card_iff_ne_bot _).mpr aux_sym_8036
  split_ifs
  · refine ⟨Complex.natCast_im _, by simp, ?_⟩
    rw [Complex.natCast_re, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : Nat.card (Gal(L/K) ⧸ Q.inertia Gal(L/K)) * 2 ≤ Nat.card Gal(L/K) := by
      rw [← hmul]
      nlinarith [h2]
    exact_mod_cast this
  · simp
    positivity

end

end AuxNs4586
end AuxNs288
