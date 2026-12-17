import Proofs.General.AuxModule25
import Proofs.NumberField.NumberFieldPadicIdeal
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly35

namespace AuxNs4304

open aux_sym_5167.aux_sym_6953 NumberField IsDedekindDomain

theorem intermediate_field_number_field_eq_lem_3 (g : ℕ) : ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
    (A : AuxNs6036 K) (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (S : Finset (HeightOneSpectrum (𝓞 K))),
    A.dim = g ∧ AuxNs1421 Ω ∧ A.matrixDetRingHomDef_5 σ Ω ∧ ∀ w ∉ S, A.algHomDef_122 w := by
  obtain ⟨K, _, X, σ, U, t, u, Ω, N, d, x, s, n, k⟩ := aux_lem_25979 g
  obtain ⟨-, S, good⟩ := aux_sym_1929 K X
  refine ⟨K, inferInstance, ⟨X.X, X.grp, X.proper, X.integral⟩, σ, Ω, S, d, s, ⟨U, t, u, N, ⟨x.1, x.2, x.3, x.4⟩, n, k⟩,
    fun w hw γ hγ ⟨p, prime, e, above, inertia⟩ m P hm hP => ?_⟩
  exact good w hw ⟨γ.toRingEquiv, fun z hz => hγ ⟨z, hz⟩⟩ ⟨⟨p, e, above⟩, fun z hz => by simpa using inertia z hz⟩ m P
    (by simpa [SchemeGaloisNs.aux_sym_4569] using hm) hP

end AuxNs4304
