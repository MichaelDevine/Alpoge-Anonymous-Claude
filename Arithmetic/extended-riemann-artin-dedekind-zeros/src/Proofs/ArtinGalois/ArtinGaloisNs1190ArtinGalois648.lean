module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesPrimeSpectrumIdeal

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs70.ArtinGaloisNs1190

open NumberField IsDedekindDomain

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

open IntermediateField

noncomputable def artinGaloisDef_648 (H : Subgroup Gal(M/ℚ)) : Gal(M/fixedField H) ≃* H :=
  (fixingSubgroupEquiv (fixedField H)).symm.trans
    (MulEquiv.subgroupCongr (fixingSubgroup_fixedField H))

noncomputable def artinGaloisDef_1294 (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) : Gal(M/fixedField H) →* ℂˣ :=
  ψ.comp (artinGaloisDef_648 H).toMonoidHom

theorem artin_galois_iff_lem_348 (H : Subgroup Gal(M/ℚ)) : artinGaloisDef_436 (fixedField H) M = H := by
  refine Eq.trans ?_ (fixingSubgroup_fixedField H)
  ext σ
  show (∀ x : fixedField H, σ (algebraMap (fixedField H) M x) = algebraMap (fixedField H) M x) ↔
    (∀ x : (fixedField H : Set M), σ • (x : M) = x)
  exact ⟨fun h x => h ⟨x, x.2⟩, fun h x => h ⟨x, x.2⟩⟩

theorem artin_galois_eq_lem_906 (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) :
    artinGaloisDef_1276 H ψ = combinatorics_graph_prop_lem_596 (artinGaloisDef_436 (fixedField H) M) (galoisDef_2 (fun g => (artinGaloisDef_1294 H ψ g : ℂ))) := by
  have e := artin_galois_iff_lem_348 H
  funext g
  unfold artinGaloisDef_1276 combinatorics_graph_prop_lem_596
  have hc : Nat.card (artinGaloisDef_436 (fixedField H) M) = Nat.card H := by rw [e]
  rw [hc]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hm : x⁻¹ * g * x ∈ H
  · have hm' : x⁻¹ * g * x ∈ artinGaloisDef_436 (fixedField H) M := by rw [e]; exact hm
    rw [dif_pos hm, dif_pos hm']
    unfold galoisDef_2 artinGaloisDef_1294
    simp only [MonoidHom.comp_apply]
    congr 2
  · have hm' : x⁻¹ * g * x ∉ artinGaloisDef_436 (fixedField H) M := by rw [e]; exact hm
    rw [dif_neg hm, dif_neg hm']

end ArtinDedekindLSeries.CoreArithmeticNs70.ArtinGaloisNs1190
