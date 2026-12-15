import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.MatrixLinear.DeductionMatrixLinearMem
import Proofs.MatrixLinear.DeductionMatrixLinearMemPart2
import Proofs.WittSubspace.DeductionCardProdLt

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem artin_galois_prop_of_inf_place_ideal_lem_2 {K E L L' : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L] (hcx : ∀ w : InfinitePlace L', w.IsComplex)
    (m : Ideal (𝓞 K)) (core_arithmetic_eq_lem_15772 : Ideal (𝓞 E)) (h_step_hyp_43500 : core_arithmetic_eq_lem_15772 ≤ m.map (algebraMap (𝓞 K) (𝓞 E)))
    (a : 𝓞 E) (ha : ArtinGaloisNs2962 E L' core_arithmetic_eq_lem_15772 a) :
    ArtinGaloisNs2962 K L m (Algebra.intNorm (𝓞 K) (𝓞 E) a) := by
  obtain ⟨ha0, polynomial_rings_lt_lem_106, h_card_lt_hyp_24⟩ := ha
  refine ⟨Algebra.intNorm_ne_zero.mpr ha0, matrix_linear_mem_of_ideal_lem_26 m (h_step_hyp_43500 polynomial_rings_lt_lem_106), ?_⟩
  intro v _
  have hx : ((a : E)) ≠ 0 := by
    intro h0
    exact ha0 (RingOfIntegers.coe_eq_zero_iff.mp h0)
  have hpos : ∀ w : InfinitePlace E, ∀ hw : w.IsReal, 0 < embedding_of_isReal hw (a : E) := by
    intro w hw
    obtain ⟨w', hw'⟩ := InfinitePlace.comap_surjective (k := E) (K := L') w
    refine h_card_lt_hyp_24 ⟨w, hw⟩ ?_
    simp only [IsInfPlaceIdealExistsPred, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w', hw', hcx w'⟩
  have key := witt_subspace_lt_of_inf_place_lem_2 hx hpos v.1 v.2
  have hc : ((Algebra.intNorm (𝓞 K) (𝓞 E) a : 𝓞 K) : K) = Algebra.norm K (a : E) :=
    Algebra.algebraMap_intNorm (K := K) (L := E) a
  rw [hc]
  exact key

private theorem ideal_coprime_prop_lem_2 {K E L L' : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E]
    [Algebra E L'] [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L']
    [IsScalarTower K L L'] (m : Ideal (𝓞 K)) (core_arithmetic_eq_lem_15772 : Ideal (𝓞 E))
    (h_step_hyp_43500 : core_arithmetic_eq_lem_15772 ≤ m.map (algebraMap (𝓞 K) (𝓞 E))) (A : Ideal (𝓞 L'))
    (hA : IsCoprime A (core_arithmetic_eq_lem_15772.map (algebraMap (𝓞 E) (𝓞 L')))) :
    IsCoprime (Ideal.relNorm (𝓞 L) A) (m.map (algebraMap (𝓞 K) (𝓞 L))) := by
  have hle : core_arithmetic_eq_lem_15772.map (algebraMap (𝓞 E) (𝓞 L')) ≤ m.map (algebraMap (𝓞 K) (𝓞 L')) := by
    calc core_arithmetic_eq_lem_15772.map (algebraMap (𝓞 E) (𝓞 L'))
        ≤ (m.map (algebraMap (𝓞 K) (𝓞 E))).map (algebraMap (𝓞 E) (𝓞 L')) := Ideal.map_mono h_step_hyp_43500
      _ = m.map (algebraMap (𝓞 K) (𝓞 L')) := by
        rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have h_log_supp_eq_hyp_4 : m.map (algebraMap (𝓞 K) (𝓞 L')) =
      (m.map (algebraMap (𝓞 K) (𝓞 L))).map (algebraMap (𝓞 L) (𝓞 L')) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hA' : IsCoprime A (m.map (algebraMap (𝓞 K) (𝓞 L'))) := by
    rw [Ideal.isCoprime_iff_sup_eq] at hA ⊢
    exact eq_top_iff.mpr (hA.symm.le.trans (sup_le_sup_left hle A))
  obtain ⟨x, hx, y, hy, hxy⟩ := Ideal.isCoprime_iff_exists.mp hA'
  have hx1 : x - 1 ∈ (m.map (algebraMap (𝓞 K) (𝓞 L))).map (algebraMap (𝓞 L) (𝓞 L')) := by
    rw [← h_log_supp_eq_hyp_4]
    have : x - 1 = -y := by rw [← hxy]; ring
    rw [this]
    exact neg_mem hy
  have hN := matrix_linear_mem_of_ideal_lem_26 (m.map (algebraMap (𝓞 K) (𝓞 L))) hx1
  refine Ideal.isCoprime_iff_exists.mpr
    ⟨Algebra.intNorm (𝓞 L) (𝓞 L') x, Ideal.intNorm_mem_spanNorm (𝓞 L) hx,
      1 - Algebra.intNorm (𝓞 L) (𝓞 L') x, ?_, by ring⟩
  have := neg_mem hN
  rwa [neg_sub] at this

theorem artin_galois_prop_of_inf_place_galois_lem {K E L L' : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K E] [Algebra E L']
    [Algebra K L'] [Algebra K L] [Algebra L L'] [IsScalarTower K E L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois E L'] (hcx : ∀ w : InfinitePlace L', w.IsComplex)
    (m : Ideal (𝓞 K)) {core_arithmetic_eq_lem_15772 : Ideal (𝓞 E)} (h_step_hyp_43500 : core_arithmetic_eq_lem_15772 ≤ m.map (algebraMap (𝓞 K) (𝓞 E)))
    {I J : Ideal (𝓞 E)} (h : IsIdealCoprimeIdealExistsPred E L' core_arithmetic_eq_lem_15772 I J) :
    IsIdealCoprimeIdealExistsPred K L m (Ideal.relNorm (𝓞 K) I) (Ideal.relNorm (𝓞 K) J) := by
  obtain ⟨a, b, A, B, ha, hb, hA, hB, h_step_hyp_34548, hBc, heq⟩ := h
  refine ⟨Algebra.intNorm (𝓞 K) (𝓞 E) a, Algebra.intNorm (𝓞 K) (𝓞 E) b,
    Ideal.relNorm (𝓞 L) A, Ideal.relNorm (𝓞 L) B,
    artin_galois_prop_of_inf_place_ideal_lem_2 hcx m core_arithmetic_eq_lem_15772 h_step_hyp_43500 a ha, artin_galois_prop_of_inf_place_ideal_lem_2 hcx m core_arithmetic_eq_lem_15772 h_step_hyp_43500 b hb,
    (Ideal.relNorm_eq_bot_iff).not.mpr hA, (Ideal.relNorm_eq_bot_iff).not.mpr hB,
    ideal_coprime_prop_lem_2 m core_arithmetic_eq_lem_15772 h_step_hyp_43500 A h_step_hyp_34548, ideal_coprime_prop_lem_2 m core_arithmetic_eq_lem_15772 h_step_hyp_43500 B hBc, ?_⟩
  have h2 := congrArg (Ideal.relNorm (𝓞 K)) heq
  simp only [map_mul, Ideal.relNorm_singleton] at h2
  rw [Ideal.relNorm_relNorm (𝓞 K) (𝓞 E) A, Ideal.relNorm_relNorm (𝓞 K) (𝓞 E) B] at h2
  rw [Ideal.relNorm_relNorm (𝓞 K) (𝓞 L) A, Ideal.relNorm_relNorm (𝓞 K) (𝓞 L) B]
  exact h2

end

end ArtinGaloisNs1706

end Deduction
