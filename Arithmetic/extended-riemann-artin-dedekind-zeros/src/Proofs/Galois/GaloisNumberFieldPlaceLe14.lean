import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.Galois.GaloisNumberFieldPlaceLe12
import Proofs.Galois.GaloisNumberFieldPlaceEq48
import Proofs.Galois.GaloisNumberFieldPlaceLe2
import Proofs.Galois.GaloisNumberFieldPlaceEq17
import Proofs.Galois.GaloisAlgHomNormEq

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem finrank_le_of_ideal_lem_3 (hcyc : IsCyclic Gal(M/K)) (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    (∃ κ : ℕ, ∀ k, κ ≤ k → Module.finrank K M / idealCardDef K M p ≤ auxDef_1900 K M p k) ∧
      (¬ idealDef_114 K M p → ∀ k, Module.finrank K M / idealCardDef K M p ≤ auxDef_1900 K M p k) := by
  refine ⟨?_, fun hunr k => aux_sym_141.finrank_le_of_ideal_lem p hp hunr k⟩
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
    ⟨p, hp.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hp
      (NumberField.RingOfIntegers.not_isField K)⟩
  obtain ⟨κ, hκ⟩ := aux_sym_141.aux_le_lem_4276 (K := K) (M := M) (v := v) hcyc
  refine ⟨κ, fun k hk => ?_⟩
  have hH : ∀ y : Mˣ, Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K)
      (Units.map (Algebra.norm K : M →* K) y) ∈ aux_sym_141.algHomSubgroupDef_3 K M v := by
    intro y
    let f : M →* TensorProduct K (v.adicCompletion K) M :=
      (Algebra.TensorProduct.includeRight (R := K) (A := v.adicCompletion K) (B := M)).toMonoidHom
    apply Subgroup.subset_closure
    refine ⟨Units.map f y, ?_⟩
    have hf : ((Units.map f y : (TensorProduct K (v.adicCompletion K) M)ˣ) : TensorProduct K (v.adicCompletion K) M) =
        TensorProduct.tmul K (1 : v.adicCompletion K) (y : M) := rfl
    rw [hf, aux_sym_141.alg_hom_norm_eq_of_galois_lem]
    rfl
  have h1 := (aux_sym_141.ne_zero_of_alg_hom_subgroup_lem (M := M) v k (aux_sym_141.algHomSubgroupDef_3 K M v) hH).1
  rw [sup_eq_right.mpr (hκ k hk), aux_sym_141.finrank_eq_lem_60 hcyc] at h1
  exact h1

end AuxNs5869

end AuxNs3766

end AuxNs288
