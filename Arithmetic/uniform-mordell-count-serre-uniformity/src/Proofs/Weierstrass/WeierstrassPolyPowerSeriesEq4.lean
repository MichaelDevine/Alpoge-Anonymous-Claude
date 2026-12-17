module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 PowerSeries WeierstrassCurve Filter Topology

private lemma eq_of_complex_lem_431 (f : ℂ → ℂ) :
    constantCoeff (aux_sym_2409 f) = f 0 := by
  simp [aux_sym_2409]

private lemma laurent_aeval_of_power_series_lem (x : ℂ⟦X⟧) (q : Polynomial ℂ) :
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

private lemma of_prime_complex_lem_6 {p : ℕ} {j₀ a b : ℤ} {l : ℕ} {θ : ℂ} (hp : p.Prime)
    (h : auxDef_806 p j₀ a b l θ) : ¬ p ∣ l := by
  intro hl
  have hl' : (p : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr hl
  have h1 : (p : ℤ) ∣ 1 := by
    rcases h with ⟨⟨-, -, -, h⟩ | ⟨-, -, -, h⟩, -⟩
    · exact (Int.dvd_add_right (dvd_pow hl' two_ne_zero)).mp h
    · exact (Int.dvd_add_right (dvd_add (dvd_pow hl' two_ne_zero) hl')).mp h
  have : p ∣ 1 := by exact_mod_cast h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem aux_lem_13581 : auxDef_8980 := by
  intro h_step_41315 h_step_28924 hMod h_step_38548 h_step_39847 h_step_12042 h_step_9196 p j₀ a b l θ T x₁ h_step_43829 φ hp aux_sym_8215 h_step_38998
    hT hx₁ h_step_14039 h_step_47203 hφ
  classical
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases h_step_38998 with ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩
    · exact Or.inr h
    · exact Or.inl h
  choose! f hf using h_step_41315 j₀ p T x₁ hj hp aux_sym_8215 hT hx₁
  obtain ⟨F, S, hF, h_step_41361, h_step_16401, h_step_48072, h_step_42222, hS⟩ := h_step_28924 j₀ p T f hj hp aux_sym_8215 hT hf
  obtain ⟨h_step_55744, -, h_step_4886⟩ := hS.self_of_nhds
  have aux_sym_2101 : 0 < l % p := Nat.pos_of_ne_zero fun h ↦
    of_prime_complex_lem_6 hp h_step_38998 (Nat.dvd_of_mod_eq_zero h)
  have h_step_55512 : l % p < p := Nat.mod_lt _ hp.pos
  have h_step_16490 : l • T = (l % p) • T := by rw [← hT, mod_addOrderOf_nsmul]
  have h_step_16026 : l • S 0 = (l % p) • S 0 := by rw [← h_step_55744, mod_addOrderOf_nsmul]
  have h_step_6960 : x₁ = aux_sym_2409 (f 1) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [← hx₁, ← (hf 1 one_pos hp.one_lt).2, one_smul]
  have h_step_879 : h_step_43829 = aux_sym_2409 (f (l % p)) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [← h_step_14039, ← (hf _ aux_sym_2101 h_step_55512).2, h_step_16490]
  have h_step_39849 : (l • S 0).xRep 0 = aux_sym_6330 j₀ θ ((S 0).xRep 0) := by
    have h1 := h_step_4886 1 one_pos hp.one_lt
    rw [one_smul] at h1
    rw [h_step_16026, h_step_4886 _ aux_sym_2101 h_step_55512, h1, ← eq_of_complex_lem_431 (f (l % p)), ← h_step_879, h_step_47203,
      h_step_6960, eq_of_complex_lem_431]
  obtain ⟨τ, τ₀, A, B, C', D, h_step_13602, h_step_29174, h_step_13612, h_step_31128, aux_sym_6395, aux_sym_1391, hfix, h_step_41080⟩ :=
    hMod j₀ p S f a b l θ hj hp aux_sym_8215 h_step_38998 (fun k hk hk' ↦ (hf k hk hk').1)
      (hS.mono fun t ht ↦ ⟨ht.1, ht.2.2⟩) h_step_39849
  have h_step_36473 : 0 < A * D - B * C' := by rw [aux_sym_6395]; exact_mod_cast hp.pos
  obtain ⟨ψ, h_step_16479, h_step_43690, h_step_18474, hiso⟩ := h_step_38548 j₀ τ₀ A B C' D hj h_step_13602 h_step_29174 aux_sym_1391 h_step_36473 hfix
  have h_step_45035 := h_step_12042 (j₀ : ℂ) ψ τ₀ A B C' D h_step_13602 h_step_36473 aux_sym_1391 h_step_16479 h_step_18474 hiso
  have h_step_15712 := h_step_9196 (j₀ : ℂ) (deriv ψ 0) ψ h_step_16479 h_step_43690 rfl h_step_45035
  have h_step_41509 : aux_sym_4971 (aux_sym_4300 j₀ (0 : ℂ)) = j₀ := by
    rw [← h_step_41080.self_of_nhds.1, h_step_31128, aux_sym_1391]
  have h_step_54331 : Tendsto τ (𝓝 0) (𝓝 τ₀) := h_step_31128 ▸ h_step_13612.tendsto
  have h_step_14984 : ∀ᶠ t in 𝓝 (0 : ℂ),
      F t = (j₀ : ℂ) + ψ ((fun t : ℂ ↦ aux_sym_4971 (aux_sym_4300 j₀ t)) t - j₀) := by
    filter_upwards [hS, h_step_41080, h_step_54331.eventually h_step_18474] with t h1 h2 h3
    rw [h1.2.1, ← h2.2, h3, h2.1]
  have h_step_49925 : ∀ μ : ℕ, ∃ g : ℂ⟦X⟧, aux_sym_2409 F - C (j₀ : ℂ) -
      Polynomial.aeval (aux_sym_2409 (fun t : ℂ ↦ aux_sym_4971 (aux_sym_4300 j₀ t)) - C (j₀ : ℂ))
        (trunc μ φ) =
      (aux_sym_2409 (fun t : ℂ ↦ aux_sym_4971 (aux_sym_4300 j₀ t)) - C (j₀ : ℂ)) ^ μ * g := by
    intro μ
    obtain ⟨g, hg⟩ := hφ.2 μ
    refine ⟨g, HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_⟩
    have hc : HahnSeries.ofPowerSeries ℤ ℂ (C (j₀ : ℂ)) = (j₀ : LaurentSeries ℂ) := by
      rw [show C (j₀ : ℂ) = ((j₀ : ℤ) : ℂ⟦X⟧) from map_intCast C j₀, map_intCast]
    simp only [map_sub, map_mul, map_pow, laurent_aeval_of_power_series_lem, h_step_41361, h_step_48072, hc]
    exact hg
  have h_step_29361 := h_step_39847 (j₀ : ℂ) F (fun t : ℂ ↦ aux_sym_4971 (aux_sym_4300 j₀ t)) ψ φ hF h_step_16401 h_step_16479 h_step_41509
    h_step_42222 h_step_14984 h_step_49925
  rw [h_step_29361, h_step_15712.2.1]
  exact h_step_15712

end AuxNs3019
