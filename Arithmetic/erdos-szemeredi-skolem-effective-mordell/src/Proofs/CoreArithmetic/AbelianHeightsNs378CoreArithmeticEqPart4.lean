module
public import Proofs.PolynomialRings.AbelianHeightsNs378NcardLePred2

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs378

open Corollaries.WittSubspaceNs402

variable {K : Type} [Field K]

private lemma core_arithmetic_eq_lem_2640 {a b c z w : K} (hab : a ≠ b) (hz : z ≠ c) (hw : w ≠ c) :
    tensorLiouvilleDef_8 a b c z - tensorLiouvilleDef_8 a b c w =
      (a - c) * (b - c) / (a - b) * (z - w) / ((z - c) * (w - c)) := by
  have h₁ : a - b ≠ 0 := sub_ne_zero.2 hab
  have h₂ : z - c ≠ 0 := sub_ne_zero.2 hz
  have h₃ : w - c ≠ 0 := sub_ne_zero.2 hw
  unfold tensorLiouvilleDef_8
  field_simp
  ring

private lemma core_arithmetic_prop_lem_2170 {a b c : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Set.InjOn (tensorLiouvilleDef_8 a b c) {c}ᶜ := by
  intro z hz w hw h
  rw [Set.mem_compl_singleton_iff] at hz hw
  have key := core_arithmetic_eq_lem_2640 hab hz hw
  rw [h, sub_self, eq_comm] at key
  simpa [sub_eq_zero, hab, hac, hbc, hz, hw] using key

private lemma core_arithmetic_eq_lem_170 {a b c a' b' c' z : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha' : a' ≠ c) (hb' : b' ≠ c) (hc' : c' ≠ c) (hz : z ≠ c) :
    tensorLiouvilleDef_8 (tensorLiouvilleDef_8 a b c a') (tensorLiouvilleDef_8 a b c b') (tensorLiouvilleDef_8 a b c c') (tensorLiouvilleDef_8 a b c z) =
      tensorLiouvilleDef_8 a' b' c' z := by
  rcases eq_or_ne a' b' with rfl | hab'
  · simp only [tensorLiouvilleDef_8.eq_1 (tensorLiouvilleDef_8 a b c a'), tensorLiouvilleDef_8.eq_1 a', sub_self, zero_mul, div_zero]
  rcases eq_or_ne z c' with rfl | h_ne_zero_hyp_748
  · simp only [tensorLiouvilleDef_8.eq_1 (tensorLiouvilleDef_8 a b c a'), tensorLiouvilleDef_8.eq_1 a', sub_self, mul_zero, div_zero]
  rw [tensorLiouvilleDef_8.eq_1 (tensorLiouvilleDef_8 a b c a'), tensorLiouvilleDef_8.eq_1 a', core_arithmetic_eq_lem_2640 hab ha' hc',
    core_arithmetic_eq_lem_2640 hab hz hb', core_arithmetic_eq_lem_2640 hab ha' hb', core_arithmetic_eq_lem_2640 hab hz hc']
  have := sub_ne_zero.2 hab
  have := sub_ne_zero.2 hac
  have := sub_ne_zero.2 hbc
  have := sub_ne_zero.2 ha'
  have := sub_ne_zero.2 hb'
  have := sub_ne_zero.2 hc'
  have := sub_ne_zero.2 hz
  have := sub_ne_zero.2 hab'
  have := sub_ne_zero.2 h_ne_zero_hyp_748
  field_simp

private lemma core_arithmetic_prop_lem_3616 [NumberField K] (σ : K ≃ₐ[ℚ] K) {S : Set K} {a b c : K} (hab : a ≠ b)
    (hS : IsPolynomialRingsExistsPred344 σ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    IsPolynomialRingsExistsPred344 σ (tensorLiouvilleDef_8 a b c '' (S \ {c})) := by
  rintro _ ⟨z, ⟨h_step_hyp_3496, hz⟩, rfl⟩ _ ⟨w, ⟨h_step_hyp_60128, hw⟩, rfl⟩
  obtain ⟨p, hp⟩ := hS a ha c hc
  obtain ⟨q, hq⟩ := hS b hb c hc
  obtain ⟨r, hr⟩ := hS a ha b hb
  obtain ⟨s, hs⟩ := hS z h_step_hyp_3496 w h_step_hyp_60128
  obtain ⟨t, ht⟩ := hS z h_step_hyp_3496 c hc
  obtain ⟨u, hu⟩ := hS w h_step_hyp_60128 c hc
  refine ⟨p * q * s / (r * t * u), ?_⟩
  rw [core_arithmetic_eq_lem_2640 hab hz hw]
  simp only [map_div₀, map_mul]
  calc _ = (a - c) * σ (a - c) * ((b - c) * σ (b - c)) * ((z - w) * σ (z - w)) /
        ((a - b) * σ (a - b) * ((z - c) * σ (z - c)) * ((w - c) * σ (w - c))) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ = _ := by rw [hp, hq, hr, hs, ht, hu]; push_cast; ring

private lemma core_arithmetic_eq_lem_10098 {α α' b c b' c' z w x x' A B C D : K}
    (hx : x = α * (z - b) / (z - c)) (hx' : x' = α' * (w - b') / (w - c')) (hz : z ≠ c)
    (hw : w ≠ c') :
    (z - c) * (w - c') * (A * x * x' + B * x + C * x' + D) =
      (A * α * α' + B * α + C * α' + D) * z * w +
        -(A * α * α' * b' + B * α * c' + C * α' * b' + D * c') * z +
        -(A * α * α' * b + B * α * b + C * α' * c + D * c) * w +
        (A * α * α' * b * b' + B * α * b * c' + C * α' * c * b' + D * c * c') := by
  have := sub_ne_zero.2 hz
  have := sub_ne_zero.2 hw
  subst hx hx'
  field_simp
  ring

private lemma core_arithmetic_eq_zero_lem_852 {α α' b c b' c' A B C D : K} (hα : α ≠ 0) (hα' : α' ≠ 0)
    (hbc : b ≠ c) (hbc' : b' ≠ c') (h₁ : A * α * α' + B * α + C * α' + D = 0)
    (h₂ : A * α * α' * b' + B * α * c' + C * α' * b' + D * c' = 0)
    (h₃ : A * α * α' * b + B * α * b + C * α' * c + D * c = 0)
    (h₄ : A * α * α' * b * b' + B * α * b * c' + C * α' * c * b' + D * c * c' = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have hcb := sub_ne_zero.2 hbc.symm
  have h_le_hyp_12374 := sub_ne_zero.2 hbc'.symm
  have hA : A * (α * α' * (c - b) * (c' - b')) = 0 := by
    linear_combination (c * c') * h₁ - c * h₂ - c' * h₃ + h₄
  have hB : B * (α * (c - b) * (b' - c')) = 0 := by
    linear_combination (c * b') * h₁ - c * h₂ - b' * h₃ + h₄
  have hC : C * (α' * (b - c) * (c' - b')) = 0 := by
    linear_combination (b * c') * h₁ - b * h₂ - c' * h₃ + h₄
  have hD : D * ((b - c) * (b' - c')) = 0 := by
    linear_combination (b * b') * h₁ - b * h₂ - b' * h₃ + h₄
  have h_eq_hyp_3364 := sub_ne_zero.2 hbc
  have h_eq_hyp_9840 := sub_ne_zero.2 hbc'
  refine ⟨(mul_eq_zero.1 hA).resolve_right ?_, (mul_eq_zero.1 hB).resolve_right ?_,
    (mul_eq_zero.1 hC).resolve_right ?_, (mul_eq_zero.1 hD).resolve_right ?_⟩ <;>
    simp [*]

private lemma core_arithmetic_prop_lem_2950 [NumberField K] (σ : K ≃ₐ[ℚ] K) {S : Set K} {a b c : K} {n : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hS : IsNcardAbsEqZeroPred4 σ S n) :
    IsNcardAbsEqZeroPred4 σ (tensorLiouvilleDef_8 a b c '' (S \ {c})) n := by
  intro A B C D coeff_ne_zero_of_val_lem
  obtain ⟨α, hα⟩ : ∃ α, α = (a - c) / (a - b) := ⟨_, rfl⟩
  have hα₀ : α ≠ 0 := hα ▸ div_ne_zero (sub_ne_zero.2 hac) (sub_ne_zero.2 hab)
  have hφ (z : K) : tensorLiouvilleDef_8 a b c z = α * (z - b) / (z - c) := by
    rw [hα, tensorLiouvilleDef_8, div_mul_eq_mul_div, div_div]
  have h_eq_hyp_2978 (z : K) : σ (tensorLiouvilleDef_8 a b c z) = σ α * (σ z - σ b) / (σ z - σ c) := by
    rw [hφ, map_div₀, map_mul, map_sub, map_sub]
  refine le_trans ?_ (hS (A * α * σ α + B * α + C * σ α + D)
    (-(A * α * σ α * σ b + B * α * σ c + C * σ α * σ b + D * σ c))
    (-(A * α * σ α * b + B * α * b + C * σ α * c + D * c))
    (A * α * σ α * b * σ b + B * α * b * σ c + C * σ α * c * σ b + D * c * σ c) ?_)
  · refine (Set.encard_le_encard ?_).trans (Set.encard_image_le (tensorLiouvilleDef_8 a b c) _)
    rintro _ ⟨⟨z, ⟨h_step_hyp_3496, hz⟩, rfl⟩, hy⟩
    refine ⟨z, ⟨h_step_hyp_3496, ?_⟩, rfl⟩
    rw [← core_arithmetic_eq_lem_10098 (hφ z) (h_eq_hyp_2978 z) hz (σ.injective.ne hz), hy, mul_zero]
  · intro h₀
    simp only [Prod.mk.injEq, neg_eq_zero] at h₀
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h₀
    obtain ⟨rfl, rfl, rfl, rfl⟩ := core_arithmetic_eq_zero_lem_852 hα₀ ((map_ne_zero σ).2 hα₀) hbc
      (σ.injective.ne hbc) h₁ h₂ h₃ h₄
    exact coeff_ne_zero_of_val_lem rfl

theorem core_arithmetic_eq_lem_17782 : PolynomialRingsStruct308 := by
  intro K _ _ σ S a b c hab hac hbc
  exact ⟨core_arithmetic_prop_lem_2170 hab hac hbc,
    fun _ _ _ _ ha' hb' hc' hz => core_arithmetic_eq_lem_170 hab hac hbc ha' hb' hc' hz,
    fun ha hb hc hS => core_arithmetic_prop_lem_3616 σ hab hS ha hb hc,
    fun _ h => core_arithmetic_prop_lem_2950 σ hab hac hbc h⟩

end Corollaries.AbelianHeightsNs378
