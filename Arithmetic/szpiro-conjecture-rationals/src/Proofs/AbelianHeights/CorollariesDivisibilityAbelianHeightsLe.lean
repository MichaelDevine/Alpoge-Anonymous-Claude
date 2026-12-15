module
public import Proofs.AbelianHeights.CorollariesNormIff

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

section Divisibility

variable {R : Type*} [CommRing R] {q x y : R} {k l m : ℕ}

private lemma abelian_heights_le_lem_454 (h : l ≤ m) (hx : q ^ m ∣ x) : q ^ l ∣ x :=
  (pow_dvd_pow q h).trans hx

private lemma abelian_heights_dvd_lem_114 (h : k ≤ m + l) (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) :
    q ^ k ∣ x * y :=
  abelian_heights_le_lem_454 h (pow_add q m l ▸ mul_dvd_mul hx hy)

private lemma prime_dvd_lem_2 (hx : q ^ k ∣ x) (l : ℕ) : q ^ (k * l) ∣ x ^ l :=
  pow_mul q k l ▸ pow_dvd_pow_of_dvd hx l

end Divisibility

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]} {n k : ℕ} {x y : ℤ_[p]}

private lemma abelian_heights_eq_lem_788 (h : W.toAffine.Equation x y) :
    y * (y + (W.a₁ * x + W.a₃)) = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
  rw [Affine.equation_iff] at h
  linear_combination h

private lemma abelian_heights_dvd_lem_110 (hD : IsPrimeDvdPred6) (hW : HasStarOrders W n)
    (h : W.toAffine.Equation x y) (hk : 1 ≤ k) (hk₃ : k + 1 ≤ (n + 4) / 2)
    (h_le_hyp_2792 : 2 * k + 1 ≤ n + 3) (hx : (p : ℤ_[p]) ^ k ∣ x) :
    (p : ℤ_[p]) ^ (k + 1) ∣ W.a₁ * x + W.a₃ ∧ (p : ℤ_[p]) ^ (k + 1) ∣ y := by
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, -⟩ := hW
  have hc : (p : ℤ_[p]) ^ (k + 1) ∣ W.a₁ * x + W.a₃ :=
    (abelian_heights_dvd_lem_114 (by omega) h₁ hx).add (abelian_heights_le_lem_454 hk₃ h₃)
  refine ⟨hc, hD p y _ k hc ?_⟩
  rw [abelian_heights_eq_lem_788 h]
  exact (((abelian_heights_le_lem_454 (by omega) (prime_dvd_lem_2 hx 3)).add
    (abelian_heights_dvd_lem_114 (by omega) h₂ (prime_dvd_lem_2 hx 2))).add
    (abelian_heights_dvd_lem_114 (by omega) h₄ hx)).add (abelian_heights_le_lem_454 h_le_hyp_2792 h₆)

private lemma abelian_heights_dvd_lem_18 (hD : IsPrimeDvdPred6) (hW : HasStarOrders W n)
    (h : W.toAffine.Equation x y) (hk : 2 ≤ k) (artin_galois_eq_lem_8704 : k + 1 ≤ (n + 3) / 2)
    (hx : (p : ℤ_[p]) ^ k ∣ x) : (p : ℤ_[p]) ^ (k + 1) ∣ x := by
  obtain ⟨hc, hy⟩ := abelian_heights_dvd_lem_110 hD hW h (by omega) (by omega) (by omega) hx
  obtain ⟨⟨-, ⟨a, ha⟩, -, h₄, h₆⟩, h₂⟩ := hW
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hna : ¬ (p : ℤ_[p]) ∣ a := by
    rintro ⟨b, rfl⟩
    exact h₂ ⟨b, by rw [ha]; ring⟩
  have hax : (p : ℤ_[p]) ^ (2 * k + 2) ∣ W.a₂ * x ^ 2 := by
    have e : W.a₂ * x ^ 2 = y * (y + (W.a₁ * x + W.a₃)) - x ^ 3 - W.a₄ * x - W.a₆ := by
      rw [abelian_heights_eq_lem_788 h]
      ring
    rw [e]
    exact (((abelian_heights_dvd_lem_114 (by omega) hy (hy.add hc)).sub
      (abelian_heights_le_lem_454 (by omega) (prime_dvd_lem_2 hx 3))).sub
      (abelian_heights_dvd_lem_114 (by omega) h₄ hx)).sub (abelian_heights_le_lem_454 (by omega) h₆)
  rw [ha, pow_one, mul_assoc, pow_succ', mul_dvd_mul_iff_left hp] at hax
  refine hD p x 0 k (dvd_zero _) ?_
  rw [add_zero, ← sq]
  exact PadicInt.prime_p.pow_dvd_of_dvd_mul_left _ hna hax

theorem abelian_heights_ne_zero_lem_216 : IsAbelianHeightsEqPred478 := by
  rintro hD p _ W n hn hW x y ⟨h, hx, -⟩
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨hc, hy⟩ :=
    abelian_heights_dvd_lem_110 hD hW h le_rfl (by omega) (by omega) (k := 1) (by rwa [pow_one])
  refine ⟨hy, ?_⟩
  obtain ⟨⟨-, -, -, h₄, h₆⟩, -⟩ := id hW
  have h_dvd_hyp_48 : (p : ℤ_[p]) ^ 4 ∣ x ^ 2 * (x + W.a₂) := by
    have e : x ^ 2 * (x + W.a₂) = y * (y + (W.a₁ * x + W.a₃)) - W.a₄ * x - W.a₆ := by
      rw [abelian_heights_eq_lem_788 h]
      ring
    rw [e]
    exact ((abelian_heights_dvd_lem_114 le_rfl hy (hy.add hc)).sub
      (abelian_heights_dvd_lem_114 (k := 4) (l := 1) (by omega) h₄ (by rwa [pow_one]))).sub
      (abelian_heights_le_lem_454 (by omega) h₆)
  obtain ⟨x', rfl⟩ := hx
  rw [show (p : ℤ_[p]) ^ 4 = p ^ 2 * p ^ 2 by ring,
    show (p * x') ^ 2 * (p * x' + W.a₂) = p ^ 2 * (x' ^ 2 * (p * x' + W.a₂)) by ring,
    mul_dvd_mul_iff_left (pow_ne_zero 2 hp)] at h_dvd_hyp_48
  by_cases hx' : (p : ℤ_[p]) ∣ x'
  · right
    have key : ∀ j, 2 + j ≤ (n + 3) / 2 → (p : ℤ_[p]) ^ (2 + j) ∣ p * x' := by
      intro j
      induction j with
      | zero => exact fun _ ↦ sq (p : ℤ_[p]) ▸ mul_dvd_mul_left _ hx'
      | succ j ih =>
        intro hj
        rw [← add_assoc]
        exact abelian_heights_dvd_lem_18 hD hW h (by omega) (by omega) (ih (by omega))
    have := key ((n + 3) / 2 - 2) (by omega)
    rwa [show 2 + ((n + 3) / 2 - 2) = (n + 3) / 2 by omega] at this
  · exact .inl (PadicInt.prime_p.pow_dvd_of_dvd_mul_left _
      (fun h' ↦ hx' (PadicInt.prime_p.dvd_of_dvd_pow h')) h_dvd_hyp_48)

end Corollaries
