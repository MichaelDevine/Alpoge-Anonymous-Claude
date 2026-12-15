import Proofs.PolynomialRings.AllDegreesFormMvpolyPolyIdealPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField IsDedekindDomain

namespace AbelianHeightsNs228

theorem ideal_submodule_abs_mem_lem_2 {R : Type} [CommRing R] (I : Ideal R) :
    ∀ (e : ℕ) (z : R), z ∈ I ^ e → KaehlerDifferential.D ℤ R z ∈ (I ^ (e - 1)) • (⊤ : Submodule R (Ω[R⁄ℤ]))
  | 0, _, _ => by simp
  | 1, _, _ => by simp
  | e + 2, z, hz => by
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.smul_mem_smul (Ideal.pow_le_pow_right (by omega) ha) trivial
      · have h := ideal_submodule_abs_mem_lem_2 I (e + 1) a ha
        rw [show e + 2 - 1 = e + 1 by omega, pow_succ, mul_comm, ← smul_eq_mul, Submodule.smul_assoc]
        exact Submodule.smul_mem_smul hb h
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb

theorem abelian_heights_eq_zero_of_ideal_lem (hK : IdealStruct50) {F : Type} [Field F] [NumberField F] {δ : 𝓞 F}
    (hδ : δ ∈ differentIdeal ℤ (𝓞 F)) (ω : Ω[𝓞 F⁄ℤ]) : δ • ω = 0 := by
  have hω : ω ∈ Submodule.span (𝓞 F) (Set.range (KaehlerDifferential.D ℤ (𝓞 F))) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hω
  · rintro _ ⟨x, rfl⟩; exact hK F δ x hδ
  · simp
  · intro a b _ _ ha hb; rw [smul_add, ha, hb, add_zero]
  · intro a b _ hb; rw [smul_comm, hb, smul_zero]

end AbelianHeightsNs228

theorem abelian_heights_eq_lem_1802 : IsPolynomialRingsEqPred134 := by
  intro hK F _ _ x hx
  set ω := KaehlerDifferential.D ℤ (𝓞 F) x
  let A : Ideal (𝓞 F) := (Submodule.span (𝓞 F) {ω}).annihilator
  have hA : ∀ a, a ∈ A ↔ a • ω = 0 := fun a => Submodule.mem_annihilator_span_singleton ω a
  have hD : differentIdeal ℤ (𝓞 F) ≤ A := fun δ hδ => (hA δ).2 (AbelianHeightsNs228.abelian_heights_eq_zero_of_ideal_lem hK hδ ω)
  by_contra coeff_ne_zero_of_val_lem
  have h_ne_hyp_24 : A ≠ ⊤ := by
    intro h
    apply coeff_ne_zero_of_val_lem
    simpa using (hA 1).1 (h ▸ Submodule.mem_top)
  obtain ⟨M, hM, h_mem_hyp_2498⟩ := Ideal.exists_le_maximal A h_ne_hyp_24
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have h_eq_hyp_2818 : differentIdeal ℤ (𝓞 F) ≠ 0 := hD0
  have prop_fld_1538 : M ≠ ⊥ := fun h => hD0 (le_bot_iff.1 (h ▸ hD.trans h_mem_hyp_2498))
  let v : HeightOneSpectrum (𝓞 F) := ⟨M, hM.isPrime, prop_fld_1538⟩
  have abs_sum_le_lem_246 : v.asIdeal ≠ 0 := by simpa using v.ne_bot
  have h_le_hyp_4022 : idealDef_192 F ≠ 0 :=
    mul_ne_zero h_eq_hyp_2818 fun h => hD0 (by rw [eq_bot_iff, ← Submodule.zero_eq_bot, ← h]; exact Ideal.le_radical)
  obtain ⟨e, c, hc, hLc⟩ := WfDvdMonoid.max_power_factor h_le_hyp_4022 v.irreducible
  have he1 : v.asIdeal ^ e ∣ idealDef_192 F := ⟨c, hLc⟩
  have matrix_linear_eq_lem_6442 : ¬ v.asIdeal ^ (e + 1) ∣ idealDef_192 F := by
    rintro ⟨d, hd⟩
    apply hc
    rw [hLc, pow_succ, mul_assoc] at hd
    exact ⟨d, mul_left_cancel₀ (pow_ne_zero _ abs_sum_le_lem_246) hd⟩
  obtain ⟨y, N, hN, -, hxy⟩ := hx v e he1 matrix_linear_eq_lem_6442
  have hω : ω ∈ (v.asIdeal ^ (e - 1)) • (⊤ : Submodule (𝓞 F) (Ω[𝓞 F⁄ℤ])) := by
    have h1 := AbelianHeightsNs228.ideal_submodule_abs_mem_lem_2 v.asIdeal e _ hxy
    have h2 : KaehlerDifferential.D ℤ (𝓞 F) (y ^ N) ∈
        (v.asIdeal ^ (e - 1)) • (⊤ : Submodule (𝓞 F) (Ω[𝓞 F⁄ℤ])) := by
      rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (𝓞 F), smul_smul]
      exact Submodule.smul_mem_smul ((v.asIdeal ^ (e - 1)).mul_mem_right _ hN) trivial
    have h3 : ω = KaehlerDifferential.D ℤ (𝓞 F) (x - y ^ N) + KaehlerDifferential.D ℤ (𝓞 F) (y ^ N) := by
      rw [← map_add, sub_add_cancel]
    rw [h3]
    exact Submodule.add_mem _ h1 h2
  have h_step_hyp_43102 : ¬ v.asIdeal ^ (e - 1 + 1) ∣ differentIdeal ℤ (𝓞 F) := by
    intro h
    rcases Nat.eq_zero_or_pos e with rfl | he
    · apply matrix_linear_eq_lem_6442
      unfold idealDef_192
      exact h.trans (dvd_mul_right _ _)
    · rw [Nat.sub_add_cancel he] at h
      apply matrix_linear_eq_lem_6442
      have hle : differentIdeal ℤ (𝓞 F) ≤ v.asIdeal :=
        (Ideal.dvd_iff_le.1 h).trans (Ideal.pow_le_self he.ne')
      have h_integral_hyp_2 : (differentIdeal ℤ (𝓞 F)).radical ≤ v.asIdeal := v.isPrime.radical_le_iff.2 hle
      unfold idealDef_192
      rw [pow_succ]
      exact mul_dvd_mul h (Ideal.dvd_iff_le.2 h_integral_hyp_2)
  obtain ⟨a, J, matrix_eq_zero_lem_168, h_sum_hyp_236⟩ := WfDvdMonoid.max_power_factor h_eq_hyp_2818 v.irreducible
  have ha : a ≤ e - 1 := by
    by_contra h
    apply h_step_hyp_43102
    rw [h_sum_hyp_236]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  obtain ⟨t, htJ, htv⟩ : ∃ t ∈ J, t ∉ v.asIdeal := by
    by_contra h
    push_neg at h
    exact matrix_eq_zero_lem_168 (Ideal.dvd_iff_le.2 fun t ht => h t ht)
  have h_step_hyp_14332 : ∀ m ∈ (v.asIdeal ^ (e - 1)) • (⊤ : Submodule (𝓞 F) (Ω[𝓞 F⁄ℤ])), t • m = 0 := by
    intro m hm
    refine Submodule.smul_induction_on (p := fun m => t • m = 0) hm ?_ ?_
    · intro r hr n _
      rw [smul_smul]
      apply AbelianHeightsNs228.abelian_heights_eq_zero_of_ideal_lem hK
      rw [h_sum_hyp_236, mul_comm t r]
      exact Ideal.mul_mem_mul (Ideal.pow_le_pow_right ha hr) htJ
    · intro m₁ m₂ h1 h2
      rw [smul_add, h1, h2, add_zero]
  exact htv (h_mem_hyp_2498 ((hA t).2 (h_step_hyp_14332 ω hω)))

end Arithmetic2.AllDegreesForm
