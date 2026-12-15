module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.FieldIdealZmod
public import Mathlib.RingTheory.Ideal.GoingUp

@[expose] public section

noncomputable section

open scoped NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs2548

open AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem prime_eq_lem_18 (P : Nat.Primes) (hP : CoreArithmeticNs3170 L P) : ∃ p : CoreArithmeticNs226 L, p.1.P = P := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hmax : (Ideal.span {((P : ℕ) : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp P.2).irreducible
  obtain ⟨𝔓, h_step_hyp_20, h_step_hyp_54416⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) (Ideal.span {((P : ℕ) : ℤ)})
  have hmem : ((P : ℕ) : 𝓞 L) ∈ 𝔓 := by
    have h1 : ((P : ℕ) : ℤ) ∈ 𝔓.under ℤ := by
      rw [← Ideal.over_def 𝔓 (Ideal.span {((P : ℕ) : ℤ)})]
      exact Ideal.mem_span_singleton_self _
    rw [Ideal.under, Ideal.mem_comap] at h1
    simpa using h1
  obtain ⟨ι, -⟩ := zmod_eq_of_ideal_lem_2 (L := L) (P : ℕ) 𝔓 hmem
  exact ⟨⟨⟨P, ι⟩, hP⟩, rfl⟩

end ArtinDedekindLSeries.ArtinGaloisNs2548
