import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem ideal_le_lem_45 (J : Ideal (𝓞 M)) (aux_sym_5952 : J ≠ ⊥) (q : Ideal (𝓞 K)) (hq : q.IsPrime)
    (h : Ideal.relNorm (𝓞 K) J ≤ q) :
    ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ J ≤ Q ∧ Q.under (𝓞 K) = q := by
  have := hq
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl aux_sym_5952
  | h₂ x hx =>
    exfalso
    rw [Ideal.isUnit_iff.mp hx, Ideal.relNorm_top] at h
    exact hq.ne_top (top_le_iff.mp h)
  | h₃ a P ha hP ih =>
    rw [map_mul] at h
    rcases hq.mul_le.mp h with h1 | h2
    · have hPb : P ≠ ⊥ := hP.ne_zero
      have hPp : P.IsPrime := (Ideal.prime_iff_isPrime hPb).mp hP
      have h_step_1237 : P.IsMaximal := hPp.isMaximal hPb
      have : P.IsMaximal := h_step_1237
      have : (P.under (𝓞 K)).IsMaximal := inferInstance
      have : P.LiesOver (P.under (𝓞 K)) := inferInstance
      obtain ⟨s, hs⟩ := Ideal.exists_relNorm_eq_pow_of_isPrime P (P.under (𝓞 K))
      rw [hs] at h1
      have hle : P.under (𝓞 K) ≤ q := Ideal.IsPrime.le_of_pow_le h1
      refine ⟨P, h_step_1237, Ideal.mul_le_left, ?_⟩
      exact Ideal.IsMaximal.eq_of_le inferInstance hq.ne_top hle
    · obtain ⟨Q, h_step_30683, hQ, hQq⟩ := ih ha h2
      exact ⟨Q, h_step_30683, le_trans Ideal.mul_le_right hQ, hQq⟩

end AuxNs5869

end AuxNs3766

end AuxNs288
