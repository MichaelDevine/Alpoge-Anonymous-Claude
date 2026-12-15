module

public import Proofs.ArtinGalois.ArtinGaloisNs748AbsExistsPred58
public import Proofs.ArtinGalois.FieldConvexMeasureEqPart2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_exists_lem_836 {h : ConvexMeasureReductionNs L} {artinGaloisDef_1328 : ℝ} {m0 : ℕ} (hL : CoreArithmeticNs134 h artinGaloisDef_1328 m0) {ι : Type} [Fintype ι]
    (ℓ : ι → h.W.M.F × h.W.M.F) {R B o δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (log_height_finrank_le_lem_62 : ∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B)
    (hpr : ∀ i, norm_integral_eq_of_measurable_lem (absDef_564 (ℓ i).1) ≤ o ∧ norm_integral_eq_of_measurable_lem (absDef_564 (ℓ i).2) ≤ o) :
    ∃ (val_fld_2370 : ι → h.W.M.F × h.W.M.F) (I₀ : Finset CombinatoricsGraphNs16), ∀ i,
      (ConvexMeasureConeNs26 I₀ (val_fld_2370 i).1 ∧ ConvexMeasureConeNs26 I₀ (val_fld_2370 i).2) ∧
      (h.IsRat (val_fld_2370 i).1 (artinGaloisDef_1328 * R) (B + artinGaloisDef_1328 * R * Real.log (2 * R / δ)) ∧
        h.IsRat (val_fld_2370 i).2 (artinGaloisDef_1328 * R) (B + artinGaloisDef_1328 * R * Real.log (2 * R / δ))) ∧
      (dist (val_fld_2370 i).1 (ℓ i).1 ≤ artinGaloisDef_1328 * o + δ ∧ dist (val_fld_2370 i).2 (ℓ i).2 ≤ artinGaloisDef_1328 * o + δ) ∧
      (norm_integral_eq_of_measurable_lem (absDef_564 (val_fld_2370 i).1) ≤ δ ∧ norm_integral_eq_of_measurable_lem (absDef_564 (val_fld_2370 i).2) ≤ δ) := by
  classical
  have hc : 0 ≤ artinGaloisDef_1328 := by linarith [hL.hundred]
  have hrec : ∀ y : h.W.M.F, h.IsRat y R B → norm_integral_eq_of_measurable_lem (absDef_564 y) ≤ o →
      ∃ (y' : h.W.M.F) (I : Finset CombinatoricsGraphNs16), ConvexMeasureConeNs26 I y' ∧
        h.IsRat y' (artinGaloisDef_1328 * R) (B + artinGaloisDef_1328 * R * Real.log (2 * R / δ)) ∧
        dist y' y ≤ artinGaloisDef_1328 * o + δ ∧ norm_integral_eq_of_measurable_lem (absDef_564 y') ≤ δ := by
    intro y hy ho
    obtain ⟨I, hI⟩ := Ext.ConvexMeasureReductionNs2.convex_measure_eq_lem_4508 hy.fin
    obtain ⟨y', J, -, matrix_eq_zero_lem_168, hr, hd, hp, -⟩ := hL.val_fld_1874 y R B δ I ∅ hy hI hR hδ hδ1
    have hm : artinGaloisDef_1328 * norm_integral_eq_of_measurable_lem (absDef_564 y) ≤ artinGaloisDef_1328 * o := mul_le_mul_of_nonneg_left ho hc
    exact ⟨y', I ∪ J, matrix_eq_zero_lem_168, hr, by linarith, hp⟩
  choose f₁ I₁ h₁ using fun i => hrec (ℓ i).1 (log_height_finrank_le_lem_62 i).1 (hpr i).1
  choose f₂ I₂ h₂ using fun i => hrec (ℓ i).2 (log_height_finrank_le_lem_62 i).2 (hpr i).2
  refine ⟨fun i => (f₁ i, f₂ i), Finset.univ.biUnion (fun i => I₁ i ∪ I₂ i), fun i => ?_⟩
  have s₁ : I₁ i ⊆ Finset.univ.biUnion (fun i => I₁ i ∪ I₂ i) := fun n hn =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hn⟩
  have s₂ : I₂ i ⊆ Finset.univ.biUnion (fun i => I₁ i ∪ I₂ i) := fun n hn =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hn⟩
  exact ⟨⟨(h₁ i).1.mono s₁, (h₂ i).1.mono s₂⟩, ⟨(h₁ i).2.1, (h₂ i).2.1⟩,
    ⟨(h₁ i).2.2.1, (h₂ i).2.2.1⟩, ⟨(h₁ i).2.2.2, (h₂ i).2.2.2⟩⟩

end ArtinDedekindLSeries.ArtinGaloisNs748
