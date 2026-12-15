module
public import Proofs.WittSubspace.CorollariesWittSubspaceEqPart5

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

private lemma abelian_heights_dvd_lem_138 {a b : ℤ_[2]} (ha : ¬ 2 ∣ a) (hb : ¬ 2 ∣ b) : ¬ 2 ∣ a * b :=
  fun h ↦ ((PadicInt.prime_p (p := 2)).dvd_or_dvd (by exact_mod_cast h)).elim
    (fun h ↦ ha (by exact_mod_cast h)) (fun h ↦ hb (by exact_mod_cast h))

private lemma abelian_heights_dvd_lem_146 {a : ℤ_[2]} (ha : ¬ 2 ∣ a) (r : ℤ_[2]) :
    ¬ 2 ∣ a + 2 * r :=
  fun h ↦ ha ((dvd_add_left (dvd_mul_right 2 r)).1 h)

private lemma abelian_heights_dvd_lem_122 {x u : ℤ_[2]} {e N : ℕ} (hx : x = 2 ^ e * u) (hu : ¬ 2 ∣ u)
    (he : e < N) : ¬ (2 : ℤ_[2]) ^ N ∣ x := by
  intro h
  have h' := (pow_dvd_pow 2 he).trans h
  rw [hx, pow_succ] at h'
  exact hu ((mul_dvd_mul_iff_left (pow_ne_zero e two_ne_zero)).1 h')

private lemma abelian_heights_exists_lem_140 (s t c w : ℤ_[2]) (j : ℕ) (hc : ¬ 2 ∣ c) (hw : ¬ 2 ∣ w)
    (hst : ¬ 2 ∣ s ∨ ∃ s' t', s = 2 * s' ∧ t = 2 * t' ∧ ¬ 2 ∣ s') :
    ∃ e u, e ≤ 7 ∧ ¬ 2 ∣ u ∧ -32 * s ^ 2 * w - 64 * 2 ^ (j + 2) * t ^ 3 -
      27 * (2 ^ (j + 2)) ^ 2 * c ^ 2 + 72 * 2 ^ (j + 2) * s * t * c = 2 ^ e * u := by
  have hcc := abelian_heights_dvd_lem_138 hc hc
  rcases hst with hs | ⟨s', t', rfl, rfl, hs⟩
  · rcases j with _ | j
    · exact ⟨4, c * c + 2 * (-14 * c ^ 2 - s ^ 2 * w - 8 * t ^ 3 + 9 * s * t * c), by norm_num,
        abelian_heights_dvd_lem_146 hcc _, by ring⟩
    · exact ⟨5, s * s * w + 2 * (-(s ^ 2 * w) - 8 * 2 ^ j * t ^ 3 - 27 * (2 ^ j) ^ 2 * c ^ 2 +
        9 * 2 ^ j * s * t * c), by norm_num,
        abelian_heights_dvd_lem_146 (abelian_heights_dvd_lem_138 (abelian_heights_dvd_lem_138 hs hs) hw) _, by ring⟩
  · rcases j with _ | _ | j
    · exact ⟨4, c * c + 2 * (-14 * c ^ 2 - 4 * s' ^ 2 * w - 64 * t' ^ 3 + 36 * s' * t' * c),
        by norm_num, abelian_heights_dvd_lem_146 hcc _, by ring⟩
    · exact ⟨6, c * c + 2 * (-14 * c ^ 2 - s' ^ 2 * w - 32 * t' ^ 3 + 18 * s' * t' * c),
        by norm_num, abelian_heights_dvd_lem_146 hcc _, by ring⟩
    · exact ⟨7, s' * s' * w + 2 * (-(s' ^ 2 * w) - 32 * 2 ^ j * t' ^ 3 -
        27 * (2 ^ j) ^ 2 * c ^ 2 + 18 * 2 ^ j * s' * t' * c), by norm_num,
        abelian_heights_dvd_lem_146 (abelian_heights_dvd_lem_138 (abelian_heights_dvd_lem_138 hs hs) hw) _, by ring⟩

theorem abelian_heights_eq_lem_1692 : IsWittSubspaceEqPred896 := by
  intro _ n hn W hW
  obtain ⟨j, rfl⟩ := hn
  obtain ⟨⟨⟨⟨α, ha₁⟩, ⟨β, ha₂⟩, ⟨γ, ha₃⟩, ⟨δ, h_eq_zero_hyp_52⟩, ⟨ε, h_ne_zero_hyp_1466⟩⟩, h_step_hyp_37766⟩, h_eq_hyp_1274⟩ := hW
  simp only [SatisfiesStarCondition, show Odd (2 * j + 1) from ⟨j, rfl⟩, ↓reduceIte] at h_eq_hyp_1274
  rw [show (2 * j + 1 + 4) / 2 = j + 2 by omega] at ha₃
  rw [show (2 * j + 1 + 5) / 2 = j + 2 + 1 by omega] at h_eq_zero_hyp_52
  rw [show 2 * j + 1 + 3 = 2 * (j + 2) by omega] at h_ne_zero_hyp_1466
  rw [show 2 * j + 1 + 4 = 2 * (j + 2) + 1 by omega] at h_eq_hyp_1274
  simp only [Nat.cast_ofNat] at ha₁ ha₂ ha₃ h_eq_zero_hyp_52 h_ne_zero_hyp_1466 h_step_hyp_37766 h_eq_hyp_1274 ⊢
  have hβ : ¬ 2 ∣ β := fun ⟨b, hb⟩ ↦ h_step_hyp_37766 ⟨b, by rw [ha₂, hb]; ring⟩
  have hc : ¬ 2 ∣ γ * γ + 2 * (2 * ε) := by
    rintro ⟨c, hc⟩
    refine h_eq_hyp_1274 ⟨c, ?_⟩
    rw [WeierstrassCurve.b₆, ha₃, h_ne_zero_hyp_1466]
    linear_combination (2 : ℤ_[2]) ^ (2 * (j + 2)) * hc
  have hγ : ¬ 2 ∣ γ := fun h ↦ hc (dvd_add (h.mul_left γ) (dvd_mul_right 2 _))
  have hw := abelian_heights_dvd_lem_146 (abelian_heights_dvd_lem_138 (abelian_heights_dvd_lem_138 hβ hγ) hγ)
    (α ^ 2 * ε + 2 * β * ε - α * γ * δ - δ ^ 2)
  have hst : ¬ 2 ∣ α * α + 2 * β ∨ ∃ s' t', α * α + 2 * β = 2 * s' ∧
      2 * δ + α * γ = 2 * t' ∧ ¬ 2 ∣ s' := by
    by_cases hα : 2 ∣ α
    · obtain ⟨a, rfl⟩ := hα
      exact .inr ⟨β + 2 * a ^ 2, δ + a * γ, by ring, by ring, abelian_heights_dvd_lem_146 hβ _⟩
    · exact .inl (abelian_heights_dvd_lem_146 (abelian_heights_dvd_lem_138 hα hα) β)
  obtain ⟨e, u, he, hu, hG⟩ := abelian_heights_exists_lem_140 _ _ _ _ j hc hw hst
  refine abelian_heights_dvd_lem_122 (e := 2 * (j + 2) + e) ?_ hu (by omega)
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, ha₁, ha₂, ha₃, h_eq_zero_hyp_52, h_ne_zero_hyp_1466]
  linear_combination (2 : ℤ_[2]) ^ (2 * (j + 2)) * hG

end Corollaries
