module
public import Proofs.Weierstrass.WeierstrassPrime4

@[expose] public section

namespace AuxNs3019

open AuxNs3019.AuxNs531 WeierstrassCurve

section h_step_26290

variable {R : Type*} [CommRing R] {q x y : R} {k l m : ℕ}

private lemma aux_lem_7528 (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) : q ^ (m + l) ∣ x * y :=
  pow_add q m l ▸ mul_dvd_mul hx hy

private lemma aux_lem_18551 (h : k ≤ m + l) (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) :
    q ^ k ∣ x * y :=
  (pow_dvd_pow q h).trans (aux_lem_7528 hx hy)

private lemma aux_sym_5975 (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) (hy : q ^ (m + 1) ∣ y) :
    q ^ m ∣ x + y ∧ ¬ q ^ (m + 1) ∣ x + y :=
  ⟨dvd_add hx.1 ((pow_dvd_pow q m.le_succ).trans hy),
    fun h ↦ hx.2 (by simpa using dvd_sub h hy)⟩

private lemma aux_iff_lem_879 :
    (q ^ m ∣ -x ∧ ¬ q ^ (m + 1) ∣ -x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [dvd_neg, dvd_neg]

variable [IsDomain R]

private lemma iff_of_prime_lem_9 (hq : Prime q) : q ^ (m + 1) ∣ q ^ m * x ↔ q ∣ x := by
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero m hq.ne_zero)]

private lemma of_prime_lem_17 (hq : Prime q) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x)
    (hy : q ^ k ∣ y ∧ ¬ q ^ (k + 1) ∣ y) :
    q ^ (m + k) ∣ x * y ∧ ¬ q ^ (m + k + 1) ∣ x * y := by
  obtain ⟨⟨u, rfl⟩, hu⟩ := hx
  obtain ⟨⟨v, rfl⟩, aux_sym_6589⟩ := hy
  rw [iff_of_prime_lem_9 hq] at hu aux_sym_6589
  rw [show q ^ m * u * (q ^ k * v) = q ^ (m + k) * (u * v) by ring,
    iff_of_prime_lem_9 hq]
  exact ⟨dvd_mul_right _ _, fun h ↦ (hq.dvd_or_dvd h).elim hu aux_sym_6589⟩

end h_step_26290

theorem aux_lem_13395 : weierstrassPrimeDef_51 := by
  intro p _ W n _ ⟨⟨h1, h2, h3, h4, aux_sym_10106⟩, h2'⟩ h_step_7366
  suffices h : (p : ℤ_[p]) ^ (n + 4) ∣ W.b₈ ∧ ¬ (p : ℤ_[p]) ^ (n + 4 + 1) ∣ W.b₈ from h
  rcases Nat.even_or_odd n with he | ho
  · have ht : ¬ (p : ℤ_[p]) ^ (n + 4 + 1) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ := by
      simpa [SatisfiesStarConditionInternal, Nat.not_odd_iff_even.2 he] using h_step_7366
    obtain ⟨k, rfl⟩ := he
    have hd : (p : ℤ_[p]) ^ (k + k + 4) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ :=
      dvd_sub (sq W.a₄ ▸ aux_lem_18551 (by omega) h4 h4)
        (aux_lem_18551 (by omega) (dvd_mul_of_dvd_right h2 4) aux_sym_10106)
    rw [show W.b₈ = -(W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) +
        (W.a₁ * W.a₁ * W.a₆ - W.a₁ * W.a₃ * W.a₄ + W.a₂ * (W.a₃ * W.a₃)) by rw [b₈]; ring]
    refine aux_sym_5975 (aux_iff_lem_879.2 ⟨hd, ht⟩) (dvd_add (dvd_sub ?_ ?_) ?_)
    · exact aux_lem_18551 (by omega) (aux_lem_7528 h1 h1) aux_sym_10106
    · exact aux_lem_18551 (by omega) (aux_lem_7528 h1 h3) h4
    · exact aux_lem_18551 (by omega) h2 (aux_lem_7528 h3 h3)
  · have ht : ¬ (p : ℤ_[p]) ^ (n + 3 + 1) ∣ W.b₆ := by
      simpa [SatisfiesStarConditionInternal, ho] using h_step_7366
    obtain ⟨k, rfl⟩ := ho
    have h_step_30172 : (p : ℤ_[p]) ^ (2 * k + 1 + 3) ∣ W.b₆ := by
      rw [b₆, sq]
      exact dvd_add (aux_lem_18551 (by omega) h3 h3) (dvd_mul_of_dvd_right aux_sym_10106 4)
    have h_step_7688 := of_prime_lem_17 PadicInt.prime_p ⟨h2, h2'⟩ ⟨h_step_30172, ht⟩
    rw [show 1 + (2 * k + 1 + 3) = 2 * k + 1 + 4 by omega] at h_step_7688
    rw [show W.b₈ = W.a₂ * W.b₆ + (W.a₁ * W.a₁ * W.a₆ - W.a₁ * W.a₃ * W.a₄ - W.a₄ * W.a₄) by
      rw [b₈, b₆]; ring]
    refine aux_sym_5975 h_step_7688 (dvd_sub (dvd_sub ?_ ?_) ?_)
    · exact aux_lem_18551 (by omega) (aux_lem_7528 h1 h1) aux_sym_10106
    · exact aux_lem_18551 (by omega) (aux_lem_7528 h1 h3) h4
    · exact aux_lem_18551 (by omega) h4 h4

end AuxNs3019
