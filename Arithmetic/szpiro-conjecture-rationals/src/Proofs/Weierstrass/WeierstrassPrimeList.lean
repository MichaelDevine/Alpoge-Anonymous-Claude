module
public import Proofs.Weierstrass.WeierstrassPrimeNorm

@[expose] public section

namespace AuxNs3019

open AuxNs3019.AuxNs531 WeierstrassCurve

private lemma aux_sym_3927 {p : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve ℤ_[p]} {k : ℕ} (hO : HasStarOrdersInternal W (2 * k + 1))
    (hb : ¬ (p : ℤ_[p]) ^ (2 * k + 5) ∣ W.b₆) {x y : ℤ_[p]} (hc : weierstrassDef_12 W x y)
    (hx : (p : ℤ_[p]) ^ (k + 2) ∣ x) :
    ¬ (p : ℤ_[p]) ^ (k + 3) ∣ 2 * y + W.a₁ * x + W.a₃ := by
  rintro ⟨f, hf⟩
  obtain ⟨⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩, ⟨a₃, h₃⟩, ⟨a₄, h₄⟩, ⟨a₆, h₆⟩⟩, -⟩ := hO
  rw [show (2 * k + 1 + 4) / 2 = k + 2 by omega] at h₃
  rw [show (2 * k + 1 + 5) / 2 = k + 3 by omega] at h₄
  obtain ⟨x, rfl⟩ := hx
  have he := (Affine.equation_iff _ _).1 hc.1
  simp only [pow_one] at h₁ h₂
  rw [h₁, h₃] at hf
  rw [h₁, h₂, h₃, h₄, h₆] at he
  refine hb (Dvd.intro ((p : ℤ_[p]) * f ^ 2 - 4 * (p : ℤ_[p]) ^ (k + 1) * x ^ 3 -
    ((p : ℤ_[p]) * a₁ ^ 2 + 4 * a₂) * x ^ 2 - 2 * (2 * a₄ + a₁ * a₃) * x) ?_)
  rw [b₆, h₃, h₆]
  linear_combination 4 * he - ((p : ℤ_[p]) ^ (k + 3) * f + 2 * y +
    (p : ℤ_[p]) * a₁ * ((p : ℤ_[p]) ^ (k + 2) * x) + (p : ℤ_[p]) ^ (k + 2) * a₃) * hf

theorem aux_lem_33480 : auxDef_11162 := by
  intro h_step_1486 h_step_52402 p _ W n hn hT
  obtain ⟨k, rfl⟩ := hn
  have hT' : HasStarOrdersInternal W (2 * k + 1) ∧ SatisfiesStarConditionInternal W (2 * k + 1) := hT
  obtain ⟨hO, hP⟩ := hT'
  have hb : ¬ (p : ℤ_[p]) ^ (2 * k + 5) ∣ W.b₆ := by
    simpa [SatisfiesStarConditionInternal] using hP
  refine ⟨[{x | (p : ℤ_[p]) ^ 2 ∣ x + W.a₂}], [{x | (p : ℤ_[p]) ^ (k + 2) ∣ x}], ?_, ?_, ?_,
    by simp⟩
  · simpa using h_step_52402 p W (2 * k + 1) (by omega) hO
  · simp only [List.mem_singleton, forall_eq]
    exact ⟨k + 2, fun x y hc hx ↦ ⟨hx, aux_sym_3927 hO hb hc hx⟩⟩
  · intro x y hc
    rcases (h_step_1486 p W (2 * k + 1) (by omega) hO x y hc).2 with h | h
    · exact .inl ⟨_, List.mem_singleton_self _, h⟩
    · rw [show (2 * k + 1 + 3) / 2 = k + 2 by omega] at h
      exact .inr ⟨_, List.mem_singleton_self _, h⟩

end AuxNs3019
