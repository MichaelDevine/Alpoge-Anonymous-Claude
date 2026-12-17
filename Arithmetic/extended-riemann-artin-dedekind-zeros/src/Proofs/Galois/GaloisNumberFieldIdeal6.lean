module

public import Proofs.Galois.GaloisNumberFieldIdealEq7
public import Proofs.Galois.GaloisNumberFieldIdealEq5
public import Proofs.Galois.GaloisNumberFieldIdealEq2

@[expose] public section

namespace aux_sym_10207.AuxNs135.AuxNs1499

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

open scoped Pointwise

theorem aux_lem_20533 (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) :
    (idealAlgHomCardDef_3 (L := L) v j).Finite := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  refine ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).prod Set.finite_univ).subset ?_
  rintro ⟨P, g⟩ ⟨h1, h2, -⟩
  exact ⟨⟨h1, ⟨h2.symm⟩⟩, Set.mem_univ _⟩

theorem of_galois_ideal_lem [IsGalois K L] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    (y : Ideal (𝓞 L) × Gal(L/K)) : (galoisIdealDef M v j y).Finite :=
  (aux_lem_20533 (L := M) v j).subset fun _ hx => hx.1

theorem nonempty_of_galois_ideal_lem [IsGalois K L] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K)) (j : ℕ)
    {y : Ideal (𝓞 L) × Gal(L/K)} (hy : y ∈ idealAlgHomCardDef_3 (L := L) v j) :
    (galoisIdealDef M v j y).Nonempty := by
  obtain ⟨P, h⟩ := y
  obtain ⟨hP, h_step_22719, hh⟩ := hy
  have hinj : Function.Injective (algebraMap (𝓞 L) (𝓞 M)) :=
    FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 M)
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 M) P
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have h_step_49421 : Q.comap (algebraMap (𝓞 L) (𝓞 M)) = P := hQP
  have h_step_40344 : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = v.asIdeal := by
    rw [IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 L) (𝓞 M), ← Ideal.comap_comap, h_step_49421, h_step_22719]
  obtain ⟨g, hg, h_step_5611⟩ := card_eq_of_galois_ideal_lem (L := L) v j Q h_step_40344 h (by rw [h_step_49421]; exact hh)
  exact ⟨(Q, g), ⟨hQ, h_step_40344, h_step_5611⟩, Prod.ext h_step_49421 hg⟩

theorem lt_of_galois_lem [IsGalois K L] [IsGalois K M] (v : HeightOneSpectrum (𝓞 K))
    (j : ℕ) : ∃ c : ℕ, 0 < c ∧ ∀ y ∈ idealAlgHomCardDef_3 (L := L) v j, (galoisIdealDef M v j y).ncard = c := by
  have hpos : ∀ y ∈ idealAlgHomCardDef_3 (L := L) v j, 0 < (galoisIdealDef M v j y).ncard := fun y hy =>
    (Set.ncard_pos (of_galois_ideal_lem v j y)).2 (nonempty_of_galois_ideal_lem v j hy)
  by_cases aux_sym_8036 : (idealAlgHomCardDef_3 (L := L) v j).Nonempty
  swap
  · exact ⟨1, one_pos, fun y hy => (aux_sym_8036 ⟨y, hy⟩).elim⟩
  obtain ⟨y₀, hy₀⟩ := aux_sym_8036
  refine ⟨(galoisIdealDef M v j y₀).ncard, hpos y₀ hy₀, fun y hy => ?_⟩
  have h_step_31812 : y₀.1.under (𝓞 K) = y.1.under (𝓞 K) := hy₀.2.1.trans hy.2.1.symm
  have : y₀.1.IsPrime := hy₀.1
  have : y.1.IsPrime := hy.1
  obtain ⟨γ, hγ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K) y₀.1 y.1 h_step_31812
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M γ
  have hc := of_galois_ideal_lem_3 (M := M) v j y₀ τ
  have hy' : (aux_sym_81 L τ • y₀.1, aux_sym_81 L τ * y₀.2 * (aux_sym_81 L τ)⁻¹) ∈ idealAlgHomCardDef_3 (L := L) v j := by
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (hc ▸ (hpos y₀ hy₀).ne')
    exact hx.2 ▸ mem_of_galois_ideal_lem_2 hx.1
  rw [eq_of_galois_ideal_lem_5 v j hy hy' hγ, hc]

end aux_sym_10207.AuxNs135.AuxNs1499
