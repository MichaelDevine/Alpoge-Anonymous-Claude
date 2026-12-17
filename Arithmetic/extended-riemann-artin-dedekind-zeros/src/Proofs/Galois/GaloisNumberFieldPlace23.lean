import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.NumberField.NumberFieldPlaceMatrixMem
import Proofs.NumberField.NumberFieldMatrixSubmoduleMem
import Proofs.NumberField.NumberFieldPlaceAlgHomLt2

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem of_number_field_place_lem_26 {K E L L' : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L] (hcx : ∀ w : InfinitePlace L', w.IsComplex)
    (m : Ideal (𝓞 K)) (aux_sym_6829 : Ideal (𝓞 E)) (h_step_38414 : aux_sym_6829 ≤ m.map (algebraMap (𝓞 K) (𝓞 E)))
    (a : 𝓞 E) (ha : AuxNs6473 E L' aux_sym_6829 a) :
    AuxNs6473 K L m (Algebra.intNorm (𝓞 K) (𝓞 E) a) := by
  obtain ⟨ha0, aux_sym_4153, h_step_39571⟩ := ha
  refine ⟨Algebra.intNorm_ne_zero.mpr ha0, mem_of_number_field_ideal_lem m (h_step_38414 aux_sym_4153), ?_⟩
  intro v _
  have hx : ((a : E)) ≠ 0 := by
    intro h0
    exact ha0 (RingOfIntegers.coe_eq_zero_iff.mp h0)
  have hpos : ∀ w : InfinitePlace E, ∀ hw : w.IsReal, 0 < embedding_of_isReal hw (a : E) := by
    intro w hw
    obtain ⟨w', hw'⟩ := InfinitePlace.comap_surjective (k := E) (K := L') w
    refine h_step_39571 ⟨w, hw⟩ ?_
    simp only [placeAlgHomFinsetDef, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w', hw', hcx w'⟩
  have key := norm_lt_of_number_field_place_lem hx hpos v.1 v.2
  have hc : ((Algebra.intNorm (𝓞 K) (𝓞 E) a : 𝓞 K) : K) = Algebra.norm K (a : E) :=
    Algebra.algebraMap_intNorm (K := K) (L := E) a
  rw [hc]
  exact key

private theorem ideal_alg_hom_of_number_field_lem {K E L L' : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L']
    [IsScalarTower K L L'] (m : Ideal (𝓞 K)) (aux_sym_6829 : Ideal (𝓞 E))
    (h_step_38414 : aux_sym_6829 ≤ m.map (algebraMap (𝓞 K) (𝓞 E))) (A : Ideal (𝓞 L'))
    (hA : IsCoprime A (aux_sym_6829.map (algebraMap (𝓞 E) (𝓞 L')))) :
    IsCoprime (Ideal.relNorm (𝓞 L) A) (m.map (algebraMap (𝓞 K) (𝓞 L))) := by
  have hle : aux_sym_6829.map (algebraMap (𝓞 E) (𝓞 L')) ≤ m.map (algebraMap (𝓞 K) (𝓞 L')) := by
    calc aux_sym_6829.map (algebraMap (𝓞 E) (𝓞 L'))
        ≤ (m.map (algebraMap (𝓞 K) (𝓞 E))).map (algebraMap (𝓞 E) (𝓞 L')) := Ideal.map_mono h_step_38414
      _ = m.map (algebraMap (𝓞 K) (𝓞 L')) := by
        rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have h_step_49257 : m.map (algebraMap (𝓞 K) (𝓞 L')) =
      (m.map (algebraMap (𝓞 K) (𝓞 L))).map (algebraMap (𝓞 L) (𝓞 L')) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hA' : IsCoprime A (m.map (algebraMap (𝓞 K) (𝓞 L'))) := by
    rw [Ideal.isCoprime_iff_sup_eq] at hA ⊢
    exact eq_top_iff.mpr (hA.symm.le.trans (sup_le_sup_left hle A))
  obtain ⟨x, hx, y, hy, hxy⟩ := Ideal.isCoprime_iff_exists.mp hA'
  have hx1 : x - 1 ∈ (m.map (algebraMap (𝓞 K) (𝓞 L))).map (algebraMap (𝓞 L) (𝓞 L')) := by
    rw [← h_step_49257]
    have : x - 1 = -y := by rw [← hxy]; ring
    rw [this]
    exact neg_mem hy
  have hN := mem_of_number_field_ideal_lem (m.map (algebraMap (𝓞 K) (𝓞 L))) hx1
  refine Ideal.isCoprime_iff_exists.mpr
    ⟨Algebra.intNorm (𝓞 L) (𝓞 L') x, Ideal.intNorm_mem_spanNorm (𝓞 L) hx,
      1 - Algebra.intNorm (𝓞 L) (𝓞 L') x, ?_, by ring⟩
  have := neg_mem hN
  rwa [neg_sub] at this

theorem ideal_of_galois_number_field_lem {K E L L' : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E] [Algebra E L']
    [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois E L'] (hcx : ∀ w : InfinitePlace L', w.IsComplex)
    (m : Ideal (𝓞 K)) {aux_sym_6829 : Ideal (𝓞 E)} (h_step_38414 : aux_sym_6829 ≤ m.map (algebraMap (𝓞 K) (𝓞 E)))
    {I J : Ideal (𝓞 E)} (h : idealAlgHomDef E L' aux_sym_6829 I J) :
    idealAlgHomDef K L m (Ideal.relNorm (𝓞 K) I) (Ideal.relNorm (𝓞 K) J) := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, h_step_30459, hBc, heq⟩ := h
  refine ⟨Algebra.intNorm (𝓞 K) (𝓞 E) a, Algebra.intNorm (𝓞 K) (𝓞 E) b,
    Ideal.relNorm (𝓞 L) A, Ideal.relNorm (𝓞 L) B,
    of_number_field_place_lem_26 hcx m aux_sym_6829 h_step_38414 a ha, of_number_field_place_lem_26 hcx m aux_sym_6829 h_step_38414 b hb,
    (Ideal.relNorm_eq_bot_iff).not.mpr hA, (Ideal.relNorm_eq_bot_iff).not.mpr hB,
    ideal_alg_hom_of_number_field_lem m aux_sym_6829 h_step_38414 A h_step_30459, ideal_alg_hom_of_number_field_lem m aux_sym_6829 h_step_38414 B hBc, ?_⟩
  have h2 := congrArg (Ideal.relNorm (𝓞 K)) heq
  simp only [map_mul, Ideal.relNorm_singleton] at h2
  rw [Ideal.relNorm_relNorm (𝓞 K) (𝓞 E) A, Ideal.relNorm_relNorm (𝓞 K) (𝓞 E) B] at h2
  rw [Ideal.relNorm_relNorm (𝓞 K) (𝓞 L) A, Ideal.relNorm_relNorm (𝓞 K) (𝓞 L) B]
  exact h2

end

end AuxNs3766

end AuxNs288
