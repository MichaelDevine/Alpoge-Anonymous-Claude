import Proofs.PolynomialRings.KPolynomialRingsEqPart6

namespace CoreArithmeticNs1168.K

open MvPolynomial
variable {A ι κ : Type} [CommRing A]

theorem polynomial_rings_eq_lem_1838 {L : Type} [Field L] [Countable L] (f g : L →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (f x) = g x := by
  exact polynomial_rings_eq_lem_2664 f g

theorem artin_galois_mem_lem_1382 {Ω : Type} [Field Ω] [IsAlgClosed Ω] (q : ℕ) [ExpChar Ω q] (K : Subfield Ω)
    {x : Ω} (h : ∀ σ : Ω ≃+* Ω, (∀ a ∈ K, σ a = a) → σ x = x) : ∃ n, x ^ q ^ n ∈ K := by
  have := Subfield.expChar K q
  obtain ⟨n, a, ha⟩ := polynomial_rings_exists_lem_596 (k := K) q (a := x) fun σ hσ => h σ fun a ha => hσ ⟨a, ha⟩
  exact ⟨n, ha ▸ a.2⟩

end CoreArithmeticNs1168.K
