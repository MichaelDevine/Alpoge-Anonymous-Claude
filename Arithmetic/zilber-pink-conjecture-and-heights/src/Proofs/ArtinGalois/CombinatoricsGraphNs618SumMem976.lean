module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart84
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralLeIntegrablePart4
public import Proofs.ConvexMeasure.ConvexMeasureNs1504ConvexMeasureLePart3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableIntegralLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
open MeasureTheory

namespace AnalyticZeroFree.Field.ArtinGaloisNs854.ArtinGaloisNs2048
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2062 CoreArithmeticExtendNs4

variable {Λ : Type*} [CoreArithmeticExtendNs4 Λ]

theorem sum_mem_lem_976 {ι : Type*} (s : Finset ι) (f : ι → Λ → ℝ) (h0 : ∀ i, f i ⊥ = 0)
    {x : FilteredRingGrading Λ} (hx : (Set.range x.step).Finite) :
    FilteredRingGrading.integralDef_30 (fun S => ∑ i ∈ s, f i S) x = ∑ i ∈ s, FilteredRingGrading.integralDef_30 (f i) x := by
  have h_step_hyp_1454 : (fun S => ∑ i ∈ s, f i S) ⊥ = 0 := by simp [h0]
  rw [ConvexMeasureNs2080.integral_le_of_integrable_lem_6 (ConvexMeasureNs2080.integrable_le_lem_12 h_step_hyp_1454 hx),
    Finset.sum_congr rfl fun i _ => ConvexMeasureNs2080.integral_le_of_integrable_lem_6 (ConvexMeasureNs2080.integrable_le_lem_12 (h0 i) hx),
    ← integral_finset_sum s fun i _ => ConvexMeasureNs2080.integrable_le_lem_12 (h0 i) hx]
  congr 1
  funext a
  split_ifs <;> simp [Finset.sum_sub_distrib]

theorem artin_galois_eq_lem_934 {f g : Λ → ℝ} {x : FilteredRingGrading Λ} (hs : ∀ a, f (x.step a) = g (x.step a)) (ht : f ⊤ = g ⊤) :
    FilteredRingGrading.integralDef_30 f x = FilteredRingGrading.integralDef_30 g x := by
  unfold FilteredRingGrading.integralDef_30
  simp only [hs, ht]

theorem artin_galois_eq_lem_2982 (x : FilteredRingGrading Λ) : FilteredRingGrading.integralDef_30 (fun S => val S) x = x.integrable_integral_eq_of_tendsto_lem := by
  have h := FilteredRingGrading.convex_measure_lt_lem_368 x (FilteredRingGrading.propIndicator ⊤)
  simp only [FilteredRingGrading.convex_measure_eq_lem_1918, inf_top_eq] at h
  rw [← h, convex_measure_eq_lem_500, FilteredRingGrading.convex_measure_eq_lem_2104]

end AnalyticZeroFree.Field.ArtinGaloisNs854.ArtinGaloisNs2048

namespace AnalyticZeroFree.Field.ArtinGaloisNs854
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field ConvexMeasureNs2062 CoreArithmeticExtendNs4

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem artin_galois_eq_lem_9968 (f : h.W.M.Sub Unit → ℝ) (σ : L ≃ₐ[ℚ] L) (u : h.W.M.F) :
    FilteredRingGrading.integralDef_30 f (h.artin_galois_prop_lem_2248 σ u) = FilteredRingGrading.integralDef_30 (fun T => f (h.galois_mem_lem_4 σ Unit T)) u := by
  unfold FilteredRingGrading.integralDef_30 Ext.artin_galois_prop_lem_2248
  simp only [FilteredRingGrading.convex_measure_eq_lem_466, OrderHom.coe_mk, h.artin_galois_eq_lem_9614 σ]
  rfl

theorem disjoint_sum_eq_zero_lem (σ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub Unit) : val (h.galois_mem_lem_4 σ Unit ⊥ ⊓ S) = 0 := by
  refine le_antisymm ((convex_measure_le_lem_2072 inf_le_left).trans ?_) (convex_measure_le_lem_4022 _)
  rw [ConvexMeasureNs826.convex_measure_eq_lem_1920, h.card_ne_zero_lem_50, ← ConvexMeasureNs826.convex_measure_eq_lem_1920, val_bot]

theorem artin_galois_prop_of_disjoint_card_lem
    (h_eq_hyp_2502 : ∀ (I J : Finset CombinatoricsGraphNs16), Disjoint I J → ∀ (S T : h.W.M.Sub Unit),
      CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F I) Unit S → CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F J) Unit T →
      ∑ᶠ σ : L ≃ₐ[ℚ] L, ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ h.galois_mem_lem_4 σ Unit T) = Fintype.card h.D * ConvexMeasureNs826.matrixLinearDef_900 S * ConvexMeasureNs826.matrixLinearDef_900 T)
    (I J : Finset CombinatoricsGraphNs16) (hIJ : Disjoint I J) (y u : h.W.M.F) (hy : h.ConvexMeasureReductionNs2 y) (hu : h.ConvexMeasureReductionNs2 u)
    (hyI : ∀ a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F I) Unit (y.step a))
    (h_mem_hyp_2420 : ∀ a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F J) Unit (u.step a)) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, tensorLiouvilleDef_126 y (h.artin_galois_prop_lem_2248 σ u) = Fintype.card h.D * y.integrable_integral_eq_of_tendsto_lem * u.integrable_integral_eq_of_tendsto_lem := by
  classical
  haveI : Fintype (L ≃ₐ[ℚ] L) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  obtain ⟨a0, ha0⟩ := ConvexMeasureNs1504.convex_measure_exists_lem_364 hy.1
  obtain ⟨matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_496⟩ := ConvexMeasureNs1504.convex_measure_exists_lem_364 hu.1
  have h_step_hyp_28050 : CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F I) Unit ⊤ := ha0 ▸ hyI a0
  have h_step_hyp_53178 : CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F J) Unit ⊤ := polynomial_rings_eq_lem_496 ▸ h_mem_hyp_2420 matrix_linear_eq_lem_4104
  have hst : ∀ S T, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F I) Unit S → CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F J) Unit T →
      ∑ σ, val (h.galois_mem_lem_4 σ Unit T ⊓ S) = Fintype.card h.D * val S * val T := by
    intro S T hS hT
    rw [Finset.sum_congr rfl fun σ _ => by rw [inf_comm, ConvexMeasureNs826.convex_measure_eq_lem_1920], ← finsum_eq_sum_of_fintype,
      ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920]
    exact h_eq_hyp_2502 I J hIJ S T hS hT
  have inner : ∀ S, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 h.W.F I) Unit S →
      ∑ σ, FilteredRingGrading.integralDef_30 (fun T => val (h.galois_mem_lem_4 σ Unit T ⊓ S)) u = Fintype.card h.D * val S * u.integrable_integral_eq_of_tendsto_lem := by
    intro S hS
    have key := ArtinGaloisNs2048.sum_mem_lem_976 Finset.univ (fun σ T => val (h.galois_mem_lem_4 σ Unit T ⊓ S))
      (fun σ => disjoint_sum_eq_zero_lem h σ S) hu.1
    beta_reduce at key
    rw [← key, ArtinGaloisNs2048.artin_galois_eq_lem_934 (g := fun T => (Fintype.card h.D * val S) * val T)
      (fun a => hst S _ hS (h_mem_hyp_2420 a)) (hst S ⊤ hS h_step_hyp_53178), FilteredRingGrading.measurable_integral_iff_lem, ArtinGaloisNs2048.artin_galois_eq_lem_2982]
  have hip : ∀ σ S, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (h.artin_galois_prop_lem_2248 σ u) = FilteredRingGrading.integralDef_30 (fun T => val (h.galois_mem_lem_4 σ Unit T ⊓ S)) u := by
    intro σ S
    rw [convex_measure_eq_lem_500, FilteredRingGrading.convex_measure_lt_lem_368, artin_galois_eq_lem_9968]
    simp only [FilteredRingGrading.convex_measure_eq_lem_1918]
  have matrixLinearDef_936 : ∀ σ, FilteredRingGrading.integralDef_30 (fun T => val (h.galois_mem_lem_4 σ Unit T ⊓ (⊥ : h.W.M.Sub Unit))) u = 0 := by
    intro σ
    simp [FilteredRingGrading.integralDef_30, val_bot]
  rw [Finset.sum_congr rfl fun σ _ => FilteredRingGrading.convex_measure_lt_lem_368 y (h.artin_galois_prop_lem_2248 σ u)]
  simp_rw [hip]
  have key := ArtinGaloisNs2048.sum_mem_lem_976 Finset.univ
    (fun σ S => FilteredRingGrading.integralDef_30 (fun T => val (h.galois_mem_lem_4 σ Unit T ⊓ S)) u) matrixLinearDef_936 hy.1
  beta_reduce at key
  rw [← key, ArtinGaloisNs2048.artin_galois_eq_lem_934 (g := fun S => (Fintype.card h.D * u.integrable_integral_eq_of_tendsto_lem) * val S)
    (fun a => by rw [inner _ (hyI a)]; ring) (by rw [inner _ h_step_hyp_28050]; ring),
    FilteredRingGrading.measurable_integral_iff_lem, ArtinGaloisNs2048.artin_galois_eq_lem_2982]
  ring

end AnalyticZeroFree.Field.ArtinGaloisNs854
