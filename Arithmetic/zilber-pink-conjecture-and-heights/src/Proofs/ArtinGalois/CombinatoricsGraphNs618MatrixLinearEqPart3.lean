module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart84
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1040DisjointExists38Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure1164
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs854
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace ArtinGaloisNs652

theorem matrix_linear_eq_lem_4282 {R : Type} [CommRing R] {M : CoreArithmeticNs170 R} {U V : Set (M.Sub Unit)} (hUV : U ⊆ V) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : CoreArithmeticNs170.ConvexMeasureNs104 U ι S) : CoreArithmeticNs170.ConvexMeasureNs104 V ι S := by
  induction hS with
  | gen hU => exact .gen (hUV hU)
  | bot ι => exact .bot ι
  | inf _ _ ha hb => exact .inf ha hb
  | sup _ _ ha hb => exact .sup ha hb
  | map t _ ha => exact .map t ha
  | comap t _ hb => exact .comap t hb

theorem artin_galois_prop_lem_240 {R : Type} [CommRing R] {M N : CoreArithmeticNs170 R} (φ : M.Hom N) {U : Set (M.Sub Unit)}
    {V : Set (N.Sub Unit)} (hUV : ∀ S ∈ U, φ.app Unit S ∈ V) {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : CoreArithmeticNs170.ConvexMeasureNs104 U ι S) : CoreArithmeticNs170.ConvexMeasureNs104 V ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (hUV _ hU)
  | bot ι => rw [map_bot]; exact .bot ι
  | inf _ _ ha hb => rw [map_inf]; exact .inf ha hb
  | sup _ _ ha hb => rw [map_sup]; exact .sup ha hb
  | map t _ ha => rw [φ.core_arithmetic_eq_lem_4674]; exact .map t ha
  | comap t _ hb => rw [φ.matrix_fld_26]; exact .comap t hb

end ArtinGaloisNs652

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem artin_galois_exists_lem_630 (y : h.W.M.F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset CombinatoricsGraphNs16) (y' : h.W.M.F), dist y y' < ε ∧ h.ConvexMeasureReductionNs2 y' ∧
      ∀ a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F I) Unit (y'.step a) := by
  classical
  have hD := FilteredRingGrading.abs_mem_lem_246 (L := h.W.M.Sub Unit) (𝒟 := {S | h.W.ConvexMeasureNs104 S})
    (CoreArithmeticNs170.ConvexMeasureNs104.gen h.W.convex_measure_mem_lem_316) (CoreArithmeticNs170.ConvexMeasureNs104.bot Unit) (fun _ ha _ hb => CoreArithmeticNs170.ConvexMeasureNs104.sup ha hb)
    (fun a ε hε => by
      obtain ⟨b, hb, hd⟩ := h.dense Unit a ε hε
      exact ⟨b, hb, hd⟩)
  obtain ⟨y', ⟨hfin, hw⟩, hd⟩ := hD.exists_dist_lt y hε
  haveI := hfin.fintype
  have hon : ∀ S : Set.range y'.step, ∃ I, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F I) Unit S.1 := fun S => by
    obtain ⟨a, ha⟩ := S.2
    exact convex_measure_exists_lem_498 (W := h.W) (ha ▸ hw a)
  choose J matrix_eq_zero_lem_168 using hon
  refine ⟨Finset.univ.biUnion J, y', hd, ⟨hfin, hw⟩, fun a => ?_⟩
  exact ArtinGaloisNs652.matrix_linear_eq_lem_4282
    (disjoint_mem_lem_4 (Finset.subset_biUnion_of_mem J (Finset.mem_univ ⟨y'.step a, a, rfl⟩)))
    (matrix_eq_zero_lem_168 ⟨y'.step a, a, rfl⟩)

theorem artin_galois_prop_of_disjoint_card_lem_2
    (hip : ∀ (I J : Finset CombinatoricsGraphNs16), Disjoint I J → ∀ (y u : h.W.M.F), h.ConvexMeasureReductionNs2 y → h.ConvexMeasureReductionNs2 u →
      (∀ a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F I) Unit (y.step a)) →
      (∀ a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F J) Unit (u.step a)) →
      ∑ᶠ σ : L ≃ₐ[ℚ] L, tensorLiouvilleDef_126 y (h.artin_galois_prop_lem_2248 σ u) = Fintype.card h.D * y.integrable_integral_eq_of_tendsto_lem * u.integrable_integral_eq_of_tendsto_lem)
    (p : h.W.M.F) (hp : ConvexMeasureConeNs18 p) (y : h.W.M.F) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, tensorLiouvilleDef_126 y (h.artin_galois_prop_lem_2248 σ p) = Fintype.card h.D * y.integrable_integral_eq_of_tendsto_lem * p.integrable_integral_eq_of_tendsto_lem := by
  classical
  let Φ : h.W.M.F × h.W.M.F → ℝ := fun q =>
    ∑ σ : L ≃ₐ[ℚ] L, tensorLiouvilleDef_126 q.1 (h.artin_galois_prop_lem_2248 σ q.2) - Fintype.card h.D * q.1.integrable_integral_eq_of_tendsto_lem * q.2.integrable_integral_eq_of_tendsto_lem
  have hΦ : Continuous Φ := by
    refine (continuous_finset_sum _ fun σ _ => ?_).sub ?_
    · exact CoreArithmeticNs3666.cont_eq_lem_206.comp
        (continuous_fst.prodMk ((Isometry.of_dist_eq (h.artin_galois_eq_lem_5150 σ)).continuous.comp continuous_snd))
    · exact (continuous_const.mul (FilteredRingGrading.cont_eq_lem_164.comp continuous_fst)).mul
        (FilteredRingGrading.cont_eq_lem_164.comp continuous_snd)
  have hmem : (y, p) ∈ closure (Φ ⁻¹' {0}) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨I, y', hyy', h_step_hyp_54724, h_step_hyp_27772⟩ := artin_galois_exists_lem_630 h y hε
    obtain ⟨J, q, hpq, h_eq_hyp_6618, h_le_hyp_12064⟩ := artin_galois_exists_lem_630 h p hε
    obtain ⟨I', g, hdisj, -, hf, ho⟩ := PlacedTensorLiouville.CombinatoricsGraphNs1040.disjoint_exists_lem_38 (I ∪ J)
    have h_step_hyp_3374 : ∀ a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F I') Unit ((g • q).step a) := fun a => by
      rw [convex_measure_mem_lem_412]
      exact ArtinGaloisNs652.artin_galois_prop_lem_240 _ (fun S hS => convex_measure_mem_lem_92 hf ho hS)
        (ArtinGaloisNs652.matrix_linear_eq_lem_4282 (disjoint_mem_lem_4 Finset.subset_union_right) (h_le_hyp_12064 a))
    have huF : h.ConvexMeasureReductionNs2 (g • q) := by
      refine ⟨(h_eq_hyp_6618.1.image ((h.W.act.hom g).app Unit)).subset ?_, fun a => ?_⟩
      · rintro _ ⟨a, rfl⟩
        exact ⟨q.step a, ⟨a, rfl⟩, (convex_measure_mem_lem_412 g q a).symm⟩
      · rw [convex_measure_mem_lem_412]
        exact (h_eq_hyp_6618.2 a).arithmeticAction g
    have h_step_hyp_432 : Disjoint I I' := Finset.disjoint_of_subset_left Finset.subset_union_left hdisj
    have hz := hip I I' h_step_hyp_432 y' (g • q) h_step_hyp_54724 huF h_step_hyp_27772 h_step_hyp_3374
    rw [finsum_eq_sum_of_fintype] at hz
    refine ⟨(y', g • q), ?_, ?_⟩
    · simp only [Φ, Set.mem_preimage, Set.mem_singleton_iff]
      rw [hz]
      ring
    · have hpu : dist p (g • q) = dist p q := by
        conv_lhs => rw [← hp g]
        exact dist_smul g p q
      rw [Prod.dist_eq]
      exact max_lt hyy' (hpu ▸ hpq)
  rw [(isClosed_singleton.preimage hΦ).closure_eq] at hmem
  simp only [Φ, Set.mem_preimage, Set.mem_singleton_iff] at hmem
  rw [finsum_eq_sum_of_fintype]
  linarith

end AnalyticZeroFree.Field.ArtinGaloisNs854
