import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace20
import Proofs.Galois.GaloisNumberFieldPlace24

namespace AuxNs288

namespace AuxNs3766

namespace aux_sym_28

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

variable (K M m) in
theorem aux_subset_lem_194 : idealDef_66 K M m ⊆ aux_sym_10230 K M m := by
  rintro v ⟨hvm, Q, hQ, h_step_40344⟩
  refine ⟨hvm, 1, 1, ⊤, Q, of_ideal_lem_60 m, of_ideal_lem_60 m, top_ne_bot, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    rw [Ideal.relNorm_bot] at h_step_40344
    exact v.ne_bot h_step_40344.symm
  · rw [Ideal.isCoprime_iff_sup_eq]
    exact top_sup_eq _
  · rw [Ideal.isCoprime_iff_sup_eq]
    by_contra aux_sym_8036
    have hle : m.map (algebraMap (𝓞 K) (𝓞 M)) ≤ Q := by
      have := hQ.eq_of_le aux_sym_8036 le_sup_left
      rw [this]
      exact le_sup_right
    have hm : m ≤ Q.comap (algebraMap (𝓞 K) (𝓞 M)) := Ideal.map_le_iff_le_comap.mp hle
    have aux_sym_6589 : v.asIdeal ≤ Q.comap (algebraMap (𝓞 K) (𝓞 M)) := by
      rw [← h_step_40344]
      exact Ideal.relNorm_le_comap (𝓞 K) Q
    have htop : v.asIdeal ⊔ m = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hvm
    have hc : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = ⊤ := by
      rw [eq_top_iff, ← htop]
      exact sup_le aux_sym_6589 hm
    exact hQ.ne_top (Ideal.comap_eq_top_iff.mp hc)
  · rw [Ideal.span_singleton_one, Ideal.relNorm_top, h_step_40344]
    simp

end aux_sym_28

end AuxNs3766

end AuxNs288
