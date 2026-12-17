module
public import Proofs.Weierstrass.WeierstrassPowerSeriesLaurent

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 PowerSeries WeierstrassCurve

open Classical in
private lemma finset_sum_mem_of_weierstrass_lem_2 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (T : W.toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    (weierstrassDef_74 W p T).c₄ =
      -48 * W.a₄ + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + 2 * W.a₄) := by
  simp only [weierstrassDef_74, weierstrassFinsetSumDef_4, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, h₁, h₂, h₃]
  ring_nf

open Classical in
private lemma finset_sum_eq_of_weierstrass_lem {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (p : ℕ) (T : W.toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    (weierstrassDef_74 W p T).c₆ = -864 * W.a₆ + 3024 * ∑ k ∈ Finset.Ico 1 p,
      (10 * (k • T).xRep 0 ^ 3 + 6 * W.a₄ * (k • T).xRep 0 + 4 * W.a₆) := by
  simp only [weierstrassDef_74, weierstrassFinsetSumDef_3, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, h₁, h₂, h₃]
  ring_nf

private noncomputable def powerSeriesDef_4 (K : Type) [Field K] (j₀ : ℤ) : K⟦X⟧ :=
  if j₀ = 1728 then -27 else -27 * X

private noncomputable def powerSeriesDef_2 (K : Type) [Field K] (j₀ : ℤ) : K⟦X⟧ :=
  if j₀ = 1728 then -54 * X else -54

private lemma laurent_eq_zero_lem_3 (K : Type) [Field K] (j₀ : ℤ) :
    (weierstrassLaurentDef K j₀).a₁ = 0 ∧ (weierstrassLaurentDef K j₀).a₂ = 0 ∧
      (weierstrassLaurentDef K j₀).a₃ = 0 ∧
      (weierstrassLaurentDef K j₀).a₄ = HahnSeries.ofPowerSeries ℤ K (powerSeriesDef_4 K j₀) ∧
      (weierstrassLaurentDef K j₀).a₆ = HahnSeries.ofPowerSeries ℤ K (powerSeriesDef_2 K j₀) := by
  unfold weierstrassLaurentDef aux_sym_4300 powerSeriesDef_4 powerSeriesDef_2
  split_ifs <;> simp [HahnSeries.ofPowerSeries_X, map_ofNat]

private lemma aux_eq_zero_lem_404 (K : Type) [Field K] (j₀ : ℤ) :
    (aux_sym_4300 j₀ (0 : K)).a₁ = 0 ∧ (aux_sym_4300 j₀ (0 : K)).a₂ = 0 ∧
      (aux_sym_4300 j₀ (0 : K)).a₃ = 0 ∧
      (aux_sym_4300 j₀ (0 : K)).a₄ = constantCoeff (powerSeriesDef_4 K j₀) ∧
      (aux_sym_4300 j₀ (0 : K)).a₆ = constantCoeff (powerSeriesDef_2 K j₀) := by
  unfold aux_sym_4300 powerSeriesDef_4 powerSeriesDef_2
  split_ifs <;> simp [map_ofNat]

open Classical in
private lemma eq_of_power_series_laurent_lem {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (T : (weierstrassLaurentDef K j₀).toAffine.Point) (T₀ : (aux_sym_4300 j₀ (0 : K)).toAffine.Point)
    (xs : ℕ → K⟦X⟧)
    (hxs : ∀ k : ℕ, 0 < k → k < p → (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (xs k))
    (h_step_8947 : ∀ k : ℕ, 0 < k → k < p → constantCoeff (xs k) = (k • T₀).xRep 0) (C A : K⟦X⟧)
    (hC : (weierstrassDef_74 (weierstrassLaurentDef K j₀) p T).c₄ = HahnSeries.ofPowerSeries ℤ K C)
    (hA : (weierstrassDef_74 (weierstrassLaurentDef K j₀) p T).c₆ = HahnSeries.ofPowerSeries ℤ K A) :
    constantCoeff C = (weierstrassDef_74 (aux_sym_4300 j₀ (0 : K)) p T₀).c₄ ∧
      constantCoeff A = (weierstrassDef_74 (aux_sym_4300 j₀ (0 : K)) p T₀).c₆ := by
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := laurent_eq_zero_lem_3 K j₀
  obtain ⟨g₁, g₂, g₃, g₄, h_step_34614⟩ := aux_eq_zero_lem_404 K j₀
  have hC' : C = -48 * powerSeriesDef_4 K j₀ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * xs k ^ 2 + 2 * powerSeriesDef_4 K j₀) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    have hsum : ∑ k ∈ Finset.Ico 1 p,
        (6 * (k • T).xRep 0 ^ 2 + 2 * HahnSeries.ofPowerSeries ℤ K (powerSeriesDef_4 K j₀)) =
        ∑ k ∈ Finset.Ico 1 p, (6 * HahnSeries.ofPowerSeries ℤ K (xs k) ^ 2 +
          2 * HahnSeries.ofPowerSeries ℤ K (powerSeriesDef_4 K j₀)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
      rw [hxs k hk₁ hk₂]
    rw [← hC, finset_sum_mem_of_weierstrass_lem_2 _ p T h₁ h₂ h₃, h₄, hsum]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
  have hA' : A = -864 * powerSeriesDef_2 K j₀ + 3024 * ∑ k ∈ Finset.Ico 1 p,
      (10 * xs k ^ 3 + 6 * powerSeriesDef_4 K j₀ * xs k + 4 * powerSeriesDef_2 K j₀) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    have hsum : ∑ k ∈ Finset.Ico 1 p, (10 * (k • T).xRep 0 ^ 3 +
        6 * HahnSeries.ofPowerSeries ℤ K (powerSeriesDef_4 K j₀) * (k • T).xRep 0 +
        4 * HahnSeries.ofPowerSeries ℤ K (powerSeriesDef_2 K j₀)) =
        ∑ k ∈ Finset.Ico 1 p, (10 * HahnSeries.ofPowerSeries ℤ K (xs k) ^ 3 +
          6 * HahnSeries.ofPowerSeries ℤ K (powerSeriesDef_4 K j₀) * HahnSeries.ofPowerSeries ℤ K (xs k) +
          4 * HahnSeries.ofPowerSeries ℤ K (powerSeriesDef_2 K j₀)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
      rw [hxs k hk₁ hk₂]
    rw [← hA, finset_sum_eq_of_weierstrass_lem _ p T h₁ h₂ h₃, h₄, h₆, hsum]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
  have hs₀ : ∀ f : K → K, ∑ k ∈ Finset.Ico 1 p, f (constantCoeff (xs k)) =
      ∑ k ∈ Finset.Ico 1 p, f ((k • T₀).xRep 0) := fun f =>
    Finset.sum_congr rfl fun k hk => by
      obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
      rw [h_step_8947 k hk₁ hk₂]
  refine ⟨?_, ?_⟩
  · rw [hC', finset_sum_mem_of_weierstrass_lem_2 _ p T₀ g₁ g₂ g₃, g₄]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
    rw [hs₀ fun x => 6 * x ^ 2 + 2 * constantCoeff (powerSeriesDef_4 K j₀)]
  · rw [hA', finset_sum_eq_of_weierstrass_lem _ p T₀ g₁ g₂ g₃, g₄, h_step_34614]
    simp only [map_add, map_mul, map_sum, map_pow, map_neg, map_ofNat]
    rw [hs₀ fun x => 10 * x ^ 3 + 6 * constantCoeff (powerSeriesDef_4 K j₀) * x +
      4 * constantCoeff (powerSeriesDef_2 K j₀)]

private lemma ne_zero_of_prime_lem_11 {K : Type} [Field K] {p : ℕ} {j₀ a b : ℤ} {l : ℕ} {θ : K}
    (hp : p.Prime) (h : auxDef_806 p j₀ a b l θ) : l % p ≠ 0 := by
  intro h0
  have hdvd : (p : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h0)
  have hsq : (p : ℤ) ∣ (l : ℤ) ^ 2 := dvd_pow hdvd two_ne_zero
  have aux_sym_3753 : (p : ℤ) ∣ 1 := by
    rcases h.1 with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
    · exact (dvd_add_right hsq).mp h
    · exact (dvd_add_right (dvd_add hsq hdvd)).mp h
  have : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using aux_sym_3753)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

open Classical in
theorem aux_lem_6821 : auxDef_5639 := by
  intro h_step_41323 h_step_27559 h_step_19279 K _ _ p j₀ a b l θ T x₁ h_step_43829 hp aux_sym_8215 h_step_38998 hT hx₁ h_step_14039 h_step_47203
  obtain ⟨T₀, hT₀, hmul⟩ := h_step_41323 K j₀ p T x₁ hp aux_sym_8215 hT hx₁
  choose! xs hxs h_step_8947 using hmul
  have h1 : xs 1 = x₁ := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [← hxs 1 one_pos hp.one_lt, one_nsmul, hx₁]
  have hk := ne_zero_of_prime_lem_11 hp h_step_38998
  have hk₀ : 0 < l % p := Nat.pos_of_ne_zero hk
  have hkp : l % p < p := Nat.mod_lt l hp.pos
  have h_step_10141 : l • T = (l % p) • T := by
    have := (mod_addOrderOf_nsmul T l).symm
    rwa [hT] at this
  have h_step_48271 : l • T₀ = (l % p) • T₀ := by
    have := (mod_addOrderOf_nsmul T₀ l).symm
    rwa [hT₀] at this
  have hxl : xs (l % p) = h_step_43829 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    rw [← hxs _ hk₀ hkp, ← h_step_10141, h_step_14039]
  have h_step_41605 : (l • T₀).xRep 0 = aux_sym_6330 j₀ θ (T₀.xRep 0) := by
    rw [h_step_48271, ← h_step_8947 _ hk₀ hkp, hxl, h_step_47203, ← h1, h_step_8947 1 one_pos hp.one_lt, one_nsmul]
  obtain ⟨θ', h_step_23956⟩ := h_step_27559 K p j₀ a b l θ T₀ hp aux_sym_8215 h_step_38998 hT₀ h_step_41605
  obtain ⟨C, A, hC, hA, h1728, h0⟩ := h_step_19279 K p j₀ a b l θ T x₁ h_step_43829 hp aux_sym_8215 h_step_38998 hT hx₁ h_step_14039 h_step_47203
    fun k hk hkp => ⟨xs k, hxs k hk hkp⟩
  obtain ⟨h_step_43568, h_step_54585⟩ := eq_of_power_series_laurent_lem j₀ p T T₀ xs hxs h_step_8947 C A hC hA
  refine ⟨C, A, θ', hC, hA, ?_⟩
  rcases h_step_23956 with ⟨hj, h_step_17276, hc₄, h_step_48336⟩ | ⟨hj, h_step_17276, hc₄, h_step_48336⟩
  · exact Or.inl ⟨hj, h_step_17276, h_step_43568.trans hc₄, h_step_54585.trans h_step_48336, h1728 hj⟩
  · exact Or.inr ⟨hj, h_step_17276, h_step_43568.trans hc₄, h_step_54585.trans h_step_48336, h0 hj⟩

end AuxNs3019
