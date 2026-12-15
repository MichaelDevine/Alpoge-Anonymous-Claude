module

public import Proofs.ArtinGalois.ArtinGaloisNs600ArtinGaloisGalois
public import Proofs.ArtinGalois.ArtinGaloisNs600ArtinGaloisEqPart2

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs70.ArtinGaloisNs600

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

theorem ideal_card_mem_of_prime_spectrum_galois_lem [IsGalois K L] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (Q : Ideal (𝓞 M)) [Q.IsPrime] (hQ : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = v.asIdeal)
    (h : Gal(L/K)) (hh : ∀ y : 𝓞 L, h • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈
      Q.comap (algebraMap (𝓞 L) (𝓞 M))) :
    ∃ g : Gal(M/K), tensor_liouville_le_lem_2 L g = h ∧
      ∀ z : 𝓞 M, g • z - z ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q := by
  have : Q.LiesOver v.asIdeal := ⟨hQ.symm⟩
  have : v.asIdeal.IsMaximal := v.isMaximal
  have hmax : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal (P := Q) (p := v.asIdeal)
  set σ := arithFrobAt (𝓞 K) Gal(M/K) Q
  have hσ : IsArithFrobAt (𝓞 K) σ Q := IsArithFrobAt.arithFrobAt (𝓞 K) Gal(M/K) Q
  have h_eq_hyp_5534 : Q.under (𝓞 K) = v.asIdeal := hQ
  have h_step_hyp_7460 : ∀ y : 𝓞 M, Ideal.Quotient.mk Q (σ • y) =
      Ideal.Quotient.mk Q y ^ Nat.card (𝓞 K ⧸ v.asIdeal) := by
    intro y
    rw [← map_pow, Ideal.Quotient.eq, ← h_eq_hyp_5534]
    exact hσ y
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, ∀ x : 𝓞 M, Ideal.Quotient.mk Q ((σ ^ k) • x) =
      Ideal.Quotient.mk Q x ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ k) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', mul_smul, h_step_hyp_7460, ih, ← pow_mul, ← pow_succ]
  have h₀ : ∀ z : 𝓞 M, (σ ^ j) • z - z ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q := by
    intro z
    rw [← Ideal.Quotient.eq, deriv_coeff_nat_deg_le_lem_6, map_pow]
  have hP : (Q.comap (algebraMap (𝓞 L) (𝓞 M))).IsPrime := Ideal.IsPrime.comap _
  have hres : ∀ y : 𝓞 L, tensor_liouville_le_lem_2 L (σ ^ j) • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈
      Q.comap (algebraMap (𝓞 L) (𝓞 M)) := by
    intro y
    rw [Ideal.mem_comap, map_sub, artin_galois_eq_of_galois_lem_16, map_pow]
    exact h₀ _
  obtain ⟨i, hi, hri⟩ := artin_galois_exists_of_galois_ideal_lem Q _ ((artin_galois_iff_of_ideal_prime_lem hres).1 hh)
  refine ⟨σ ^ j * i, ?_, (artin_galois_iff_of_ideal_prime_lem h₀).2 (by rwa [inv_mul_cancel_left])⟩
  rw [map_mul, hri, mul_inv_cancel_left]

end ArtinDedekindLSeries.CoreArithmeticNs70.ArtinGaloisNs600
