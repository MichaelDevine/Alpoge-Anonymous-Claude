import Proofs.MvPolynomial.MvpolyPolyRingHomEq15

namespace AuxNs2092.K

open MvPolynomial
variable {A ι κ : Type} [CommRing A]

theorem aux_eq_lem_4319 {L : Type} [Field L] [Countable L] (f g : L →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (f x) = g x := by
  exact ring_hom_complex_eq_lem_11 f g

theorem aux_mem_lem_2754 {Ω : Type} [Field Ω] [IsAlgClosed Ω] (q : ℕ) [ExpChar Ω q] (K : Subfield Ω)
    {x : Ω} (h : ∀ σ : Ω ≃+* Ω, (∀ a ∈ K, σ a = a) → σ x = x) : ∃ n, x ^ q ^ n ∈ K := by
  have := Subfield.expChar K q
  obtain ⟨n, a, ha⟩ := alg_hom_mem_of_ring_hom_lem_2 (k := K) q (a := x) fun σ hσ => h σ fun a ha => hσ ⟨a, ha⟩
  exact ⟨n, ha ▸ a.2⟩

end AuxNs2092.K
