module
public import Proofs.Measure.MeasureGaloisNumberField304
public import Proofs.Measure.MeasureGaloisNumberField354
public import Proofs.Measure.MeasureGaloisNumberField374
public import Proofs.Measure.MeasureGaloisNumberFieldLe366

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs503
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

private theorem log_le_of_alg_hom_nnreal_lem {sc : AuxStruct286} {ν : Type} {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (aux_sym_4525 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ aux_sym_4525, a i = 0)
    (J : ∀ i : aux_sym_4525, w.AuxNs3805 sc i.1.2 (aux_sym_4014 i.1.1) (a i.1)) {P : Nat.Primes} (h_step_32314 : P ∈ sc.ω.S) (γ : ν)
    (τ' : L ≃ₐ[ℚ] L) : integralNnrealFinsetDef sc.n (a (γ, τ')) (a (γ, τ')) ≤ sc.n * Real.log sc.Y := by
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.aux_sym_9979 P h_step_32314
  have h_step_40752 : 1 ≤ sc.Y := by linarith [(sc.aux_sym_7862 P h_step_32314).2]
  by_cases h : (γ, τ') ∈ aux_sym_4525
  · have Ji := J ⟨(γ, τ'), h⟩
    have hs : ∀ m μ, a (γ, τ') m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h' =>
      ⟨(Ji.supp m μ h').1, by linarith [(Ji.supp m μ h').2, (sc.aux_sym_7862 P h_step_32314).1, (sc.aux_sym_7862 P h_step_32314).2]⟩
    exact log_le_of_measurable_nnreal_lem_2 Ji.aux_sym_3831.1 Ji.le_one h_step_40752 hs
  · rw [ha0 _ h]
    have : integralNnrealFinsetDef sc.n (0 : ℕ → ℝ → ℝ≥0) 0 = 0 := by simp [integralNnrealFinsetDef]
    rw [this]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h_step_40752)

theorem le_of_alg_hom_nnreal_lem_6 {sc : AuxStruct286} {ν : Type} {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (aux_sym_4525 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ aux_sym_4525, a i = 0)
    (J : ∀ i : aux_sym_4525, w.AuxNs3805 sc i.1.2 (aux_sym_4014 i.1.1) (a i.1)) (hc : w.aux_sym_9065 ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} (hX : AuxNs2909 X) :
    |aux_sym_2804 (w.algHomNnrealFinsetDef_3 aux_sym_4525 J γ X) ^ 2 - AuxNs1686.algHomNnrealSumDef_2 sc a γ| ≤ o := by
  classical
  obtain ⟨P, h_step_32314, s, hs, E, hE, hd⟩ := AuxNs5251.alg_hom_zmod_iff_of_nnreal_lem w aux_sym_4525 ha0 J hc γ hX
  have h7 := sc.ω.aux_sym_9979 P h_step_32314
  have hlo : sc.lo ≤ (P : ℝ) := (sc.aux_sym_7862 P h_step_32314).1
  have aux_sym_5952 : ∀ τ' ∈ s, (γ, τ') ∈ aux_sym_4525 := fun τ' h => (hs τ').1 h
  have hcone := AuxNs5251.sum_eq_of_zmod_nnreal_lem_4 w P h7 s (a := fun τ' => a (γ, τ'))
    (fun τ' h => (J ⟨(γ, τ'), aux_sym_5952 τ' h⟩).aux_sym_3831) hE
  have aux_sym_9871 : AuxNs1686.algHomNnrealSumDef_2 sc a γ = ∑ τ' ∈ s, integralNnrealFinsetDef sc.n (a (γ, τ')) (a (γ, τ')) := by
    unfold AuxNs1686.algHomNnrealSumDef_2
    refine (Finset.sum_subset (Finset.subset_univ s) fun τ' _ h => ?_).symm
    rw [ha0 _ fun h' => h ((hs τ').2 h')]
    simp [integralNnrealFinsetDef]
  have aux_sym_514 : aux_sym_2804 (aux_sym_4518 s fun τ' => w.aux_sym_345.aux_decl_194 P sc.n (a (γ, τ')) (E τ')) ^ 2 = AuxNs1686.algHomNnrealSumDef_2 sc a γ := by
    rw [hcone, aux_sym_9871]
    refine Finset.sum_congr rfl fun τ' h => ?_
    have Ji := J ⟨(γ, τ'), aux_sym_5952 τ' h⟩
    exact eq_of_prime_nnreal_lem_5 w.aux_sym_545 hlo Ji.supp Ji.supp
  set c := aux_sym_2804 (aux_sym_4518 s fun τ' => w.aux_sym_345.aux_decl_194 P sc.n (a (γ, τ')) (E τ')) with h_step_47321
  set x := aux_sym_2804 (w.algHomNnrealFinsetDef_3 aux_sym_4525 J γ X)
  set D : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with hD
  have hD1 : 1 ≤ D := by
    rw [hD]; exact_mod_cast Fintype.card_pos
  have hT := sc.aux_sym_5686
  have he := sc.aux_sym_1729
  have h_step_14050 : sc.e * sc.T ≤ 1 := by
    have := mul_le_mul_of_nonneg_right sc.aux_sym_2272 (by linarith : (0 : ℝ) ≤ sc.T)
    rwa [div_mul_cancel₀ 1 (by linarith : sc.T ≠ 0)] at this
  have h_step_3337 : AuxNs1686.algHomNnrealSumDef_2 sc a γ ≤ D * sc.T := by
    unfold AuxNs1686.algHomNnrealSumDef_2
    calc ∑ τ', integralNnrealFinsetDef sc.n (a (γ, τ')) (a (γ, τ')) ≤ ∑ h_step_14530 : L ≃ₐ[ℚ] L, sc.T :=
          Finset.sum_le_sum fun τ' _ => (log_le_of_alg_hom_nnreal_lem w aux_sym_4525 ha0 J h_step_32314 γ τ').trans sc.log_fld_46
      _ = D * sc.T := by simp [hD]
  have hc0 : 0 ≤ c := aux_sym_6881 _
  have h_step_23763 : c ≤ D * sc.T := by
    have h1 : 1 ≤ D * sc.T := by nlinarith
    nlinarith [aux_sym_514, h_step_3337]
  have hx0 : 0 ≤ x := aux_sym_6881 _
  set δ := 100 * D * sc.e * sc.T with hδ
  have aux_sym_6035 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 100 * D := by
    rw [hδ, mul_assoc (100 * D)]; nlinarith
  have hxc : x ≤ c + δ := by linarith [(abs_le.1 hd).2]
  have hsq : |x ^ 2 - c ^ 2| ≤ δ * (2 * c + δ) := by
    rw [show x ^ 2 - c ^ 2 = (x - c) * (x + c) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ x + c)]
    exact mul_le_mul hd (by linarith) (by linarith) aux_sym_6035
  rw [← aux_sym_514]
  refine hsq.trans ?_
  have hk : 0 ≤ D ^ 2 * sc.e * sc.T := by positivity
  calc δ * (2 * c + δ) ≤ δ * (2 * (D * sc.T) + 100 * D) := by gcongr
    _ = 200 * (D ^ 2 * sc.e * sc.T ^ 2) + 10000 * (D ^ 2 * sc.e * sc.T) := by rw [hδ]; ring
    _ ≤ 1000 * D ^ 2 * sc.e * sc.T ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hT hk]
    _ ≤ o := ho

theorem log_card_le_of_alg_hom_lem {sc : AuxStruct286} {ν : Type} {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (aux_sym_4525 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ aux_sym_4525, a i = 0)
    (J : ∀ i : aux_sym_4525, w.AuxNs3805 sc i.1.2 (aux_sym_4014 i.1.1) (a i.1)) (hc : w.aux_sym_9065 ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} (hX : AuxNs2909 X) (h_step_6791 : o ≤ 1) :
    aux_sym_2804 (w.algHomNnrealFinsetDef_3 aux_sym_4525 J γ X) ^ 2 ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 := by
  classical
  obtain ⟨P, h_step_32314, -⟩ := AuxNs5251.alg_hom_zmod_iff_of_nnreal_lem w aux_sym_4525 ha0 J hc γ hX
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.aux_sym_9979 P h_step_32314
  have h_step_40752 : 1 ≤ sc.Y := by linarith [(sc.aux_sym_7862 P h_step_32314).2]
  have hg := le_of_alg_hom_nnreal_lem_6 w aux_sym_4525 ha0 J hc ho γ hX
  have hk : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, w.finrank_card_eq_lem]
  have aux_sym_6640 : (1 : ℝ) ≤ Fintype.card w.D := by
    rw [← hk]; exact_mod_cast Fintype.card_pos
  have hnl : 0 ≤ (sc.n : ℝ) * Real.log sc.Y := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h_step_40752)
  have aux_sym_9871 : AuxNs1686.algHomNnrealSumDef_2 sc a γ ≤ Fintype.card w.D * (sc.n * Real.log sc.Y) := by
    unfold AuxNs1686.algHomNnrealSumDef_2
    calc ∑ τ', integralNnrealFinsetDef sc.n (a (γ, τ')) (a (γ, τ')) ≤ ∑ h_step_14530 : L ≃ₐ[ℚ] L, (sc.n * Real.log sc.Y) :=
          Finset.sum_le_sum fun τ' _ => log_le_of_alg_hom_nnreal_lem w aux_sym_4525 ha0 J h_step_32314 γ τ'
      _ = Fintype.card w.D * (sc.n * Real.log sc.Y) := by simp [← hk]
  have h_step_3248 : (Fintype.card w.D : ℝ) ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 := by nlinarith
  have := (abs_le.1 hg).2
  calc aux_sym_2804 (w.algHomNnrealFinsetDef_3 aux_sym_4525 J γ X) ^ 2 ≤ Fintype.card w.D * (sc.n * Real.log sc.Y) + 1 := by linarith
    _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * (sc.n * Real.log sc.Y) + 1 := by gcongr
    _ = 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 := by ring

end aux_sym_9833.Field.AuxNs305.AuxNs503
