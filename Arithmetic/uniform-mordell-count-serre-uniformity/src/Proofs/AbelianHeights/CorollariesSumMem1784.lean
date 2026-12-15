module
public import Proofs.AbelianHeights.CorollariesPrimeStruct88

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve

open Classical in
private lemma sum_mem_lem_1784 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (T : W.toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    (wittSubspaceDef_1010 W p T).c₄ =
      -48 * W.a₄ + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + 2 * W.a₄) := by
  simp only [wittSubspaceDef_1010, wittSubspaceDef_686, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, h₁, h₂, h₃]
  ring_nf

open Classical in
private lemma sum_mem_lem_962 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (T : W.toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    (wittSubspaceDef_1010 W p T).c₆ = -864 * W.a₆ + 3024 * ∑ k ∈ Finset.Ico 1 p,
      (10 * (k • T).xRep 0 ^ 3 + 6 * W.a₄ * (k • T).xRep 0 + 4 * W.a₆) := by
  simp only [wittSubspaceDef_1010, wittSubspaceDef_488, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, h₁, h₂, h₃]
  ring_nf

private noncomputable def abelianHeightsDef_70 (K : Type) [Field K] (j₀ : ℤ) : K⟦X⟧ :=
  if j₀ = 1728 then -27 else -27 * X

private noncomputable def abelianHeightsDef_34 (K : Type) [Field K] (j₀ : ℤ) : K⟦X⟧ :=
  if j₀ = 1728 then -54 * X else -54

private lemma abelian_heights_eq_zero_lem_216 (K : Type) [Field K] (j₀ : ℤ) :
    (abelianHeightsDef_486 K j₀).a₁ = 0 ∧ (abelianHeightsDef_486 K j₀).a₂ = 0 ∧
      (abelianHeightsDef_486 K j₀).a₃ = 0 ∧
      (abelianHeightsDef_486 K j₀).a₄ = HahnSeries.ofPowerSeries ℤ K (abelianHeightsDef_70 K j₀) ∧
      (abelianHeightsDef_486 K j₀).a₆ = HahnSeries.ofPowerSeries ℤ K (abelianHeightsDef_34 K j₀) := by
  unfold abelianHeightsDef_486 abelianHeightsDef_358 abelianHeightsDef_70 abelianHeightsDef_34
  split_ifs <;> simp [HahnSeries.ofPowerSeries_X, map_ofNat]

private lemma abelian_heights_eq_zero_lem_50 (K : Type) [Field K] (j₀ : ℤ) :
    (abelianHeightsDef_358 j₀ (0 : K)).a₁ = 0 ∧ (abelianHeightsDef_358 j₀ (0 : K)).a₂ = 0 ∧
      (abelianHeightsDef_358 j₀ (0 : K)).a₃ = 0 ∧
      (abelianHeightsDef_358 j₀ (0 : K)).a₄ = constantCoeff (abelianHeightsDef_70 K j₀) ∧
      (abelianHeightsDef_358 j₀ (0 : K)).a₆ = constantCoeff (abelianHeightsDef_34 K j₀) := by
  unfold abelianHeightsDef_358 abelianHeightsDef_70 abelianHeightsDef_34
  split_ifs <;> simp [map_ofNat]

open Classical in
private lemma abelian_heights_prop_lem_36 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (T : (abelianHeightsDef_486 K j₀).toAffine.Point) (T₀ : (abelianHeightsDef_358 j₀ (0 : K)).toAffine.Point)
    (xs : ℕ → K⟦X⟧)
    (hxs : ∀ k : ℕ, 0 < k → k < p → (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (xs k))
    (h_mem_hyp_726 : ∀ k : ℕ, 0 < k → k < p → constantCoeff (xs k) = (k • T₀).xRep 0) (C A : K⟦X⟧)
    (hC : (wittSubspaceDef_1010 (abelianHeightsDef_486 K j₀) p T).c₄ = HahnSeries.ofPowerSeries ℤ K C)
    (hA : (wittSubspaceDef_1010 (abelianHeightsDef_486 K j₀) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A) :
    constantCoeff C = (wittSubspaceDef_1010 (abelianHeightsDef_358 j₀ (0 : K)) p T₀).c₄ ∧
      constantCoeff A = (wittSubspaceDef_1010 (abelianHeightsDef_358 j₀ (0 : K)) p T₀).c₆ := by
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := abelian_heights_eq_zero_lem_216 K j₀
  obtain ⟨g₁, g₂, g₃, g₄, h_step_hyp_39168⟩ := abelian_heights_eq_zero_lem_50 K j₀
  have hC' : C = -48 * abelianHeightsDef_70 K j₀ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * xs k ^ 2 + 2 * abelianHeightsDef_70 K j₀) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    have hsum : ∑ k ∈ Finset.Ico 1 p,
        (6 * (k • T).xRep 0 ^ 2 + 2 * HahnSeries.ofPowerSeries ℤ K (abelianHeightsDef_70 K j₀)) =
        ∑ k ∈ Finset.Ico 1 p, (6 * HahnSeries.ofPowerSeries ℤ K (xs k) ^ 2 +
          2 * HahnSeries.ofPowerSeries ℤ K (abelianHeightsDef_70 K j₀)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
      rw [hxs k hk₁ hk₂]
    rw [← hC, sum_mem_lem_1784 _ p T h₁ h₂ h₃, h₄, hsum]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
  have hA' : A = -864 * abelianHeightsDef_34 K j₀ + 3024 * ∑ k ∈ Finset.Ico 1 p,
      (10 * xs k ^ 3 + 6 * abelianHeightsDef_70 K j₀ * xs k + 4 * abelianHeightsDef_34 K j₀) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    have hsum : ∑ k ∈ Finset.Ico 1 p, (10 * (k • T).xRep 0 ^ 3 +
        6 * HahnSeries.ofPowerSeries ℤ K (abelianHeightsDef_70 K j₀) * (k • T).xRep 0 +
        4 * HahnSeries.ofPowerSeries ℤ K (abelianHeightsDef_34 K j₀)) =
        ∑ k ∈ Finset.Ico 1 p, (10 * HahnSeries.ofPowerSeries ℤ K (xs k) ^ 3 +
          6 * HahnSeries.ofPowerSeries ℤ K (abelianHeightsDef_70 K j₀) * HahnSeries.ofPowerSeries ℤ K (xs k) +
          4 * HahnSeries.ofPowerSeries ℤ K (abelianHeightsDef_34 K j₀)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
      rw [hxs k hk₁ hk₂]
    rw [← hA, sum_mem_lem_962 _ p T h₁ h₂ h₃, h₄, h₆, hsum]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
  have hs₀ : ∀ f : K → K, ∑ k ∈ Finset.Ico 1 p, f (constantCoeff (xs k)) =
      ∑ k ∈ Finset.Ico 1 p, f ((k • T₀).xRep 0) := fun f =>
    Finset.sum_congr rfl fun k hk => by
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
      rw [h_mem_hyp_726 k hk₁ hk₂]
  refine ⟨?_, ?_⟩
  · rw [hC', sum_mem_lem_1784 _ p T₀ g₁ g₂ g₃, g₄]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
    rw [hs₀ fun x => 6 * x ^ 2 + 2 * constantCoeff (abelianHeightsDef_70 K j₀)]
  · rw [hA', sum_mem_lem_962 _ p T₀ g₁ g₂ g₃, g₄, h_step_hyp_39168]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
    rw [hs₀ fun x => 10 * x ^ 3 + 6 * constantCoeff (abelianHeightsDef_70 K j₀) * x +
      4 * constantCoeff (abelianHeightsDef_34 K j₀)]

private lemma abelian_heights_ne_zero_of_prime_lem_4 {K : Type} [Field K] {p : ℕ} {j₀ a b : ℤ} {l : ℕ} {θ : K}
    (hp : p.Prime) (h : IsAbelianHeightsEqZeroPred p j₀ a b l θ) : l % p ≠ 0 := by
  intro h0
  have hdvd : (p : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h0)
  have hsq : (p : ℤ) ∣ (l : ℤ) ^ 2 := dvd_pow hdvd two_ne_zero
  have matrix_linear_le_lem_796 : (p : ℤ) ∣ 1 := by
    rcases h.1 with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
    · exact (dvd_add_right hsq).mp h
    · exact (dvd_add_right (dvd_add hsq hdvd)).mp h
  have : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using matrix_linear_le_lem_796)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

open Classical in
theorem abelian_heights_eq_lem_652 : IsAbelianHeightsEqPred484 := by
  intro h_step_hyp_46768 h_step_hyp_31236 h_step_hyp_21794 K _ _ p j₀ a b l θ T x₁ h_step_hyp_49506 hp prop_fld_1748 h_step_hyp_44144 hT hx₁ h_step_hyp_15924 h_step_hyp_53306
  obtain ⟨T₀, hT₀, hmul⟩ := h_step_hyp_46768 K j₀ p T x₁ hp prop_fld_1748 hT hx₁
  choose! xs hxs h_mem_hyp_726 using hmul
  have h1 : xs 1 = x₁ := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [← hxs 1 one_pos hp.one_lt, one_nsmul, hx₁]
  have hk := abelian_heights_ne_zero_of_prime_lem_4 hp h_step_hyp_44144
  have hk₀ : 0 < l % p := Nat.pos_of_ne_zero hk
  have hkp : l % p < p := Nat.mod_lt l hp.pos
  have h_norm_hyp_30 : l • T = (l % p) • T := by
    have := (mod_addOrderOf_nsmul T l).symm
    rwa [hT] at this
  have h_step_hyp_54512 : l • T₀ = (l % p) • T₀ := by
    have := (mod_addOrderOf_nsmul T₀ l).symm
    rwa [hT₀] at this
  have hxl : xs (l % p) = h_step_hyp_49506 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [← hxs _ hk₀ hkp, ← h_norm_hyp_30, h_step_hyp_15924]
  have h_eq_hyp_7258 : (l • T₀).xRep 0 = abelianHeightsDef_506 j₀ θ (T₀.xRep 0) := by
    rw [h_step_hyp_54512, ← h_mem_hyp_726 _ hk₀ hkp, hxl, h_step_hyp_53306, ← h1, h_mem_hyp_726 1 one_pos hp.one_lt, one_nsmul]
  obtain ⟨θ', h_step_hyp_27092⟩ := h_step_hyp_31236 K p j₀ a b l θ T₀ hp prop_fld_1748 h_step_hyp_44144 hT₀ h_eq_hyp_7258
  obtain ⟨C, A, hC, hA, h1728, h0⟩ := h_step_hyp_21794 K p j₀ a b l θ T x₁ h_step_hyp_49506 hp prop_fld_1748 h_step_hyp_44144 hT hx₁ h_step_hyp_15924 h_step_hyp_53306
    fun k hk hkp => ⟨xs k, hxs k hk hkp⟩
  obtain ⟨h_eq_zero_hyp_128, h_step_hyp_61688⟩ := abelian_heights_prop_lem_36 j₀ p T T₀ xs hxs h_mem_hyp_726 C A hC hA
  refine ⟨C, A, θ', hC, hA, ?_⟩
  rcases h_step_hyp_27092 with ⟨hj, h_step_hyp_19516, hc₄, h_ne_zero_hyp_1800⟩ | ⟨hj, h_step_hyp_19516, hc₄, h_ne_zero_hyp_1800⟩
  · exact Or.inl ⟨hj, h_step_hyp_19516, h_eq_zero_hyp_128.trans hc₄, h_step_hyp_61688.trans h_ne_zero_hyp_1800, h1728 hj⟩
  · exact Or.inr ⟨hj, h_step_hyp_19516, h_eq_zero_hyp_128.trans hc₄, h_step_hyp_61688.trans h_ne_zero_hyp_1800, h0 hj⟩

end Corollaries
