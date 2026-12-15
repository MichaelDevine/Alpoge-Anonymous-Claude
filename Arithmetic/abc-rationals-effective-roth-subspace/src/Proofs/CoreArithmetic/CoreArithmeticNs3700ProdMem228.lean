import Proofs.ArtinGalois.ArtinGaloisNs48ArtinGalois812
import Mathlib.Data.Set.Card.Arithmetic

section

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1054.ArtinGaloisNs48.CoreArithmeticNs3700
open CountingFields NumberField Module

theorem prod_mem_lem_228 {n a : ℕ} (h : ∀ p ∈ n.primeFactors, p ^ a ∣ n) :
    (∏ p ∈ n.primeFactors, p) ^ a ∣ n := by
  have key : ∀ s ⊆ n.primeFactors, (∏ p ∈ s, p) ^ a ∣ n := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert q s hq ih =>
      intro hs
      have hqs : q ∈ n.primeFactors := hs (Finset.mem_insert_self q s)
      have hs' : s ⊆ n.primeFactors := (Finset.subset_insert q s).trans hs
      have hcop : Nat.Coprime q (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hqs)
          (Nat.prime_of_mem_primeFactors (hs' hp))).mpr fun e => hq (e ▸ hp)
      rw [Finset.prod_insert hq, mul_pow]
      exact (hcop.pow a a).mul_dvd_of_dvd_of_dvd (h q hqs) (ih hs')
  exact key _ subset_rfl

theorem discr_prime_prod_mem_lem (hdvd : IsDiscrPrimeExistsPred) {a : ℕ} (K : Subfields)
    (hidx : ∀ σ, index K σ = 0 ∨ a ≤ index K σ) :
    0 < ∏ p ∈ (discr K.1).natAbs.primeFactors, p ∧
      (∏ p ∈ (discr K.1).natAbs.primeFactors, p) ^ a ≤ (discr K.1).natAbs ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ ∏ p ∈ (discr K.1).natAbs.primeFactors, p := by
  have hD : (discr K.1).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero K.1)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ p ∈ (discr K.1).natAbs.primeFactors, p ^ a ∣ (discr K.1).natAbs := by
    intro p hp
    obtain ⟨hpp, h_nat_deg_hyp, -⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨σ, h_le_hyp_11494, hσ⟩ := hdvd K p hpp (Int.natCast_dvd.mpr h_nat_deg_hyp)
    have h_le_hyp_3354 : a ≤ index K σ := (hidx σ).resolve_left h_le_hyp_11494
    have h : (p : ℤ) ^ a ∣ discr K.1 := (pow_dvd_pow _ h_le_hyp_3354).trans hσ
    exact Int.natCast_dvd.mp (by rw [Nat.cast_pow]; exact h)
  have hm := prod_mem_lem_228 deriv_coeff_nat_deg_le_lem_6
  refine ⟨Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos,
    Nat.le_of_dvd (Nat.pos_of_ne_zero hD) hm, fun p hp h => ?_⟩
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp h, hD⟩)

theorem polynomial_rings_le_lem_976 {m a : ℕ} {X : ℝ} (ha : 0 < a) (h : (m : ℝ) ^ a ≤ X) :
    (m : ℝ) ≤ X ^ (1 / (a : ℝ)) := by
  calc (m : ℝ) = ((m : ℝ) ^ a) ^ ((a : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (Nat.cast_nonneg m) ha.ne').symm
    _ ≤ X ^ ((a : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = X ^ (1 / (a : ℝ)) := by rw [one_div]

end ExplicitBounds.ArtinGaloisNs1054.ArtinGaloisNs48.CoreArithmeticNs3700
