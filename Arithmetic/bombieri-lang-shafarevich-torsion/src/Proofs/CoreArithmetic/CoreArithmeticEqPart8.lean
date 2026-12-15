import Proofs.MatrixLinear.CanonicalHeightsSubmodule172
import Proofs.ArtinGalois.ArtinGaloisNs1334SubmoduleIff
import Proofs.ArtinGalois.ArtinGaloisNs2628DiscrLeFinrank
import Proofs.MatrixLinear.MatrixLinearNs460ZmodPrime22
set_option autoImplicit false

open CanonicalHeights.P.ArtinGaloisNs1334 in
theorem CanonicalHeights.P.core_arithmetic_eq_lem_23120 : CanonicalHeights.IsDiscrFinrankLogExistsPred22 := by
  intro k Ω _ h0
  refine ideal_exists_of_prime_lem (I := fun p s => ∃ v, CanonicalHeights.Ab p v ∧ ∀ z, v z ≤ 1 → v (s z - z) < 1) (fun K _ _ => AbelianHeightsNs446.F.MatrixLinearNs460.discr_finrank_le_of_prime_lem) (fun L _ p hp d => ?_) k h0
    fun s P l h => ⟨P, l, fun p m => (h p m).elim fun s' a => a.1.elim fun v b => ⟨v, s', b.1, b.2, a.2⟩⟩
  obtain ⟨_, b⟩ := IsWittSubspaceLePred2
  have := Fact.mk hp
  by_contra n
  refine ArtinGaloisNs2628.discr_dvd_of_prime_lem (K := ⊥) (by rw [b]; exact hp.not_dvd_one) (fun w m g a => by_contra fun o => ?_) d
  obtain ⟨E, a⟩ := a
  obtain ⟨v, v1, v2, v3⟩ := norm_lt_of_prime_lem hp E.e (by simpa using (E.above _).1 m)
  exact n ⟨g.1, ⟨v, ⟨hp, v1, v2⟩, fun z l => by
    rw [v3] at l ⊢
    simpa only [pow_one] using a z l⟩, o⟩
