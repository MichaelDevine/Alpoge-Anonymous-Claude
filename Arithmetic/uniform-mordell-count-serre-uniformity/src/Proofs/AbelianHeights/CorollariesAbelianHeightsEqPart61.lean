module
public import Proofs.AbelianHeights.CorollariesPrimeCoeffLe

@[expose] public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve Filter Topology

private lemma abelian_heights_eq_lem_1276 (f : ℂ → ℂ) :
    constantCoeff (coeffDef_24 f) = f 0 := by
  simp [coeffDef_24]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_558 (x : ℂ⟦X⟧) (q : Polynomial ℂ) :
    HahnSeries.ofPowerSeries ℤ ℂ (Polynomial.aeval x q) =
      Polynomial.aeval (HahnSeries.ofPowerSeries ℤ ℂ x) q := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => simp [hq, hr]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, algebraMap_eq, map_mul, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_eq_algebraMap, map_pow, mul_eq_mul_right_iff, pow_eq_zero_iff', ne_eq]
    left
    ext n
    simp [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply]

private lemma abelian_heights_dvd_of_prime_lem_18 {p : ℕ} {j₀ a b : ℤ} {l : ℕ} {θ : ℂ} (hp : p.Prime)
    (h : IsAbelianHeightsEqZeroPred p j₀ a b l θ) : ¬ p ∣ l := by
  intro hl
  have hl' : (p : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr hl
  have h1 : (p : ℤ) ∣ 1 := by
    rcases h with ⟨⟨-, -, -, h⟩ | ⟨-, -, -, h⟩, -⟩
    · exact (Int.dvd_add_right (dvd_pow hl' two_ne_zero)).mp h
    · exact (Int.dvd_add_right (dvd_add (dvd_pow hl' two_ne_zero) hl')).mp h
  have : p ∣ 1 := by exact_mod_cast h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem abelian_heights_eq_zero_lem_104 : IsAbelianHeightsEqPred754 := by
  intro h_step_hyp_46760 h_eq_hyp_4994 hMod h_step_hyp_43650 h_step_hyp_45124 h_step_hyp_13640 h_step_hyp_10462 p j₀ a b l θ T x₁ h_step_hyp_49506 φ hp prop_fld_1748 h_step_hyp_44144
    hT hx₁ h_step_hyp_15924 h_step_hyp_53306 hφ
  classical
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases h_step_hyp_44144 with ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩
    · exact Or.inr h
    · exact Or.inl h
  choose! f hf using h_step_hyp_46760 j₀ p T x₁ hj hp prop_fld_1748 hT hx₁
  obtain ⟨F, S, hF, h_step_hyp_46816, h_le_hyp_4510, h_step_hyp_54284, h_nonempty_hyp_28, hS⟩ := h_eq_hyp_4994 j₀ p T f hj hp prop_fld_1748 hT hf
  obtain ⟨h_step_hyp_62968, -, h_step_hyp_5566⟩ := hS.self_of_nhds
  have combinatorics_graph_ne_zero_lem_98 : 0 < l % p := Nat.pos_of_ne_zero fun h ↦
    abelian_heights_dvd_of_prime_lem_18 hp h_step_hyp_44144 (Nat.dvd_of_mod_eq_zero h)
  have h_lt_hyp_2278 : l % p < p := Nat.mod_lt _ hp.pos
  have h_mem_hyp_1354 : l • T = (l % p) • T := by rw [← hT, mod_addOrderOf_nsmul]
  have h_step_hyp_18126 : l • S 0 = (l % p) • S 0 := by rw [← h_step_hyp_62968, mod_addOrderOf_nsmul]
  have h_step_hyp_7912 : x₁ = coeffDef_24 (f 1) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [← hx₁, ← (hf 1 one_pos hp.one_lt).2, one_smul]
  have h_step_hyp_1064 : h_step_hyp_49506 = coeffDef_24 (f (l % p)) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [← h_step_hyp_15924, ← (hf _ combinatorics_graph_ne_zero_lem_98 h_lt_hyp_2278).2, h_mem_hyp_1354]
  have h_step_hyp_45128 : (l • S 0).xRep 0 = abelianHeightsDef_506 j₀ θ ((S 0).xRep 0) := by
    have h1 := h_step_hyp_5566 1 one_pos hp.one_lt
    rw [one_smul] at h1
    rw [h_step_hyp_18126, h_step_hyp_5566 _ combinatorics_graph_ne_zero_lem_98 h_lt_hyp_2278, h1, ← abelian_heights_eq_lem_1276 (f (l % p)), ← h_step_hyp_1064, h_step_hyp_53306,
      h_step_hyp_7912, abelian_heights_eq_lem_1276]
  obtain ⟨τ, τ₀, A, B, C', D, h_step_hyp_15398, h_step_hyp_33114, h_eq_hyp_2388, h_le_hyp_8702, diff_det_eq_of_matrix_lem_6, prop_fld_236, hfix, h_step_hyp_46512⟩ :=
    hMod j₀ p S f a b l θ hj hp prop_fld_1748 h_step_hyp_44144 (fun k hk hk' ↦ (hf k hk hk').1)
      (hS.mono fun t ht ↦ ⟨ht.1, ht.2.2⟩) h_step_hyp_45128
  have h_det_lt_hyp_6 : 0 < A * D - B * C' := by rw [diff_det_eq_of_matrix_lem_6]; exact_mod_cast hp.pos
  obtain ⟨ψ, h_step_hyp_18654, h_ne_zero_hyp_1598, h_step_hyp_20880, hiso⟩ := h_step_hyp_43650 j₀ τ₀ A B C' D hj h_step_hyp_15398 h_step_hyp_33114 prop_fld_236 h_det_lt_hyp_6 hfix
  have h_step_hyp_50860 := h_step_hyp_13640 (j₀ : ℂ) ψ τ₀ A B C' D h_step_hyp_15398 h_det_lt_hyp_6 prop_fld_236 h_step_hyp_18654 h_step_hyp_20880 hiso
  have h_deriv_eq_hyp_10 := h_step_hyp_10462 (j₀ : ℂ) (deriv ψ 0) ψ h_step_hyp_18654 h_ne_zero_hyp_1598 rfl h_step_hyp_50860
  have h_ne_zero_hyp_1506 : jInv (abelianHeightsDef_358 j₀ (0 : ℂ)) = j₀ := by
    rw [← h_step_hyp_46512.self_of_nhds.1, h_le_hyp_8702, prop_fld_236]
  have h_step_hyp_61398 : Tendsto τ (𝓝 0) (𝓝 τ₀) := h_le_hyp_8702 ▸ h_eq_hyp_2388.tendsto
  have h_mem_hyp_1216 : ∀ᶠ t in 𝓝 (0 : ℂ),
      F t = (j₀ : ℂ) + ψ ((fun t : ℂ ↦ jInv (abelianHeightsDef_358 j₀ t)) t - j₀) := by
    filter_upwards [hS, h_step_hyp_46512, h_step_hyp_61398.eventually h_step_hyp_20880] with t h1 h2 h3
    rw [h1.2.1, ← h2.2, h3, h2.1]
  have h_step_hyp_56414 : ∀ μ : ℕ, ∃ g : ℂ⟦X⟧, coeffDef_24 F - C (j₀ : ℂ) -
      Polynomial.aeval (coeffDef_24 (fun t : ℂ ↦ jInv (abelianHeightsDef_358 j₀ t)) - C (j₀ : ℂ))
        (trunc μ φ) =
      (coeffDef_24 (fun t : ℂ ↦ jInv (abelianHeightsDef_358 j₀ t)) - C (j₀ : ℂ)) ^ μ * g := by
    intro μ
    obtain ⟨g, hg⟩ := hφ.2 μ
    refine ⟨g, HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_⟩
    have hc : HahnSeries.ofPowerSeries ℤ ℂ (C (j₀ : ℂ)) = (j₀ : LaurentSeries ℂ) := by
      rw [show C (j₀ : ℂ) = ((j₀ : ℤ) : ℂ⟦X⟧) from map_intCast C j₀, map_intCast]
    simp only [map_sub, map_mul, map_pow, polynomial_rings_eq_of_mvpoly_poly_lem_558, h_step_hyp_46816, h_step_hyp_54284, hc]
    exact hg
  have h_log_eq_hyp_18 := h_step_hyp_45124 (j₀ : ℂ) F (fun t : ℂ ↦ jInv (abelianHeightsDef_358 j₀ t)) ψ φ hF h_le_hyp_4510 h_step_hyp_18654 h_ne_zero_hyp_1506
    h_nonempty_hyp_28 h_mem_hyp_1216 h_step_hyp_56414
  rw [h_log_eq_hyp_18, h_deriv_eq_hyp_10.2.1]
  exact h_deriv_eq_hyp_10

end Corollaries
