module
public import Proofs.Weierstrass.WeierstrassPrime3

public section

namespace AuxNs3019.AuxNs531

open WeierstrassCurve

section Translate

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (r s t : R)

private lemma aux_lem_27708 : ((⟨1, r, s, t⟩ : VariableChange R) • W).a₆ =
    W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ := by
  simp only [variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul]

private lemma aux_lem_22659 : ((⟨1, r, s, t⟩ : VariableChange R) • W).b₆ =
    W.b₆ + 2 * r * W.b₄ + r ^ 2 * W.b₂ + 4 * r ^ 3 := by
  simp only [variableChange_b₆, inv_one, Units.val_one, one_pow, one_mul]

private lemma aux_lem_9230 : ((⟨1, r, s, t⟩ : VariableChange R) • W).b₈ =
    W.b₈ + 3 * r * W.b₆ + 3 * r ^ 2 * W.b₄ + r ^ 3 * W.b₂ + 3 * r ^ 4 := by
  simp only [variableChange_b₈, inv_one, Units.val_one, one_pow, one_mul]

end Translate

variable {p : ℕ} [Fact p.Prime]

private lemma of_weierstrass_lem_39 {W : WeierstrassCurve ℤ_[p]} (h : HasCuspAtOriginInternal W) :
    (p : ℤ_[p]) ∣ W.b₄ ∧ (p : ℤ_[p]) ∣ W.b₆ ∧ (p : ℤ_[p]) ∣ W.b₈ := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, -⟩ := h
  refine ⟨⟨W.a₁ * a + 2 * b, ?_⟩, ⟨p * a ^ 2 + 4 * c, ?_⟩,
    ⟨W.a₁ ^ 2 * c + 4 * W.a₂ * c - W.a₁ * p * a * b + W.a₂ * p * a ^ 2 - p * b ^ 2, ?_⟩⟩ <;>
    simp only [b₄, b₆, b₈, ha, hb, hc] <;> ring

private lemma of_weierstrass_lem_33 {W : WeierstrassCurve ℤ_[p]} {r s t : ℤ_[p]} (hW : HasCuspAtOriginInternal W)
    (hW' : HasCuspAtOriginInternal ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W)) :
    (p : ℤ_[p]) ∣ r ∧ (p : ℤ_[p]) ∣ t := by
  have hp : Prime (p : ℤ_[p]) := PadicInt.prime_p
  obtain ⟨h_step_2250, h_step_33173, h_step_41304⟩ := of_weierstrass_lem_39 hW
  obtain ⟨-, h_step_33212, h_step_27789⟩ := of_weierstrass_lem_39 hW'
  rw [aux_lem_22659] at h_step_33212
  rw [aux_lem_9230] at h_step_27789
  have h2 := hW.2.2.2
  have h_step_19514 := (dvd_add_right ((h_step_33173.add (h_step_2250.mul_left _)).add (h2.mul_left _))).mp h_step_33212
  have h_step_45546 := (dvd_add_right
    (((h_step_41304.add (h_step_33173.mul_left _)).add (h_step_2250.mul_left _)).add (h2.mul_left _))).mp h_step_27789
  have hr : (p : ℤ_[p]) ∣ r := by
    refine hp.dvd_of_dvd_pow (n := 4) ?_
    rw [show r ^ 4 = r * (4 * r ^ 3) - 3 * r ^ 4 by ring]
    exact (h_step_19514.mul_left r).sub h_step_45546
  refine ⟨hr, hp.dvd_of_dvd_pow (n := 2) ?_⟩
  obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩, ⟨γ, hγ⟩, -⟩ := hW
  obtain ⟨ρ, rfl⟩ := hr
  obtain ⟨δ, hδ⟩ := hW'.2.2.1
  rw [aux_lem_27708] at hδ
  exact ⟨γ + p * ρ * β + p * ρ ^ 2 * W.a₂ + p ^ 2 * ρ ^ 3 - t * α - ρ * t * W.a₁ - δ, by
    linear_combination -hδ + hγ + p * ρ * hβ - t * hα⟩

theorem aux_lem_8587 : weierstrassPrimeDef_6 := by
  rintro p _ W W' ⟨r, s, t, rfl⟩ hW hW'
  obtain ⟨⟨ρ, rfl⟩, ⟨τ, rfl⟩⟩ := of_weierstrass_lem_33 hW hW'
  obtain ⟨⟨δ, hδ⟩, -, -⟩ := of_weierstrass_lem_39 hW
  obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩, -, ⟨ε, hε⟩⟩ := hW
  refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun ⟨γ, hγ⟩ ⟨η, hη⟩ ↦ ?_, fun ⟨γ, hγ⟩ ⟨η, hη⟩ ⟨θ, hθ⟩ ↦ ?_⟩
  · rw [aux_lem_27708]
    exact ⟨γ + ρ * β + ρ ^ 2 * W.a₂ + p * ρ ^ 3 - τ * α - τ ^ 2 - ρ * τ * W.a₁, by
      linear_combination hγ + p * ρ * hβ - p * τ * hα⟩
  · rw [aux_lem_9230, b₆]
    exact ⟨η + 3 * ρ * (α ^ 2 + 4 * γ) + 3 * ρ ^ 2 * δ + p * ρ ^ 3 * ε + 3 * p * ρ ^ 4, by
      linear_combination hη + 3 * p * ρ * ((W.a₃ + p * α) * hα + 4 * hγ) +
        3 * p ^ 2 * ρ ^ 2 * hδ + p ^ 3 * ρ ^ 3 * hε⟩
  · obtain ⟨κ, rfl⟩ : (p : ℤ_[p]) ∣ δ := by
      refine PadicInt.prime_p.dvd_of_dvd_pow (n := 2) ⟨p * ε * θ - 4 * η, ?_⟩
      refine mul_left_cancel₀ (pow_ne_zero 2 PadicInt.prime_p.ne_zero) ?_
      linear_combination W.b_relation - 4 * hη + W.b₂ * hθ + p ^ 3 * θ * hε -
        (W.b₄ + p * δ) * hδ
    rw [aux_lem_22659]
    exact ⟨θ + 2 * ρ * κ + ρ ^ 2 * ε + 4 * ρ ^ 3, by
      linear_combination hθ + 2 * p * ρ * hδ + p ^ 2 * ρ ^ 2 * hε⟩

end AuxNs3019.AuxNs531
