module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Zmod96
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart8
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DefsTowerBound
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1458
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoAbsLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart3
public import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.MatrixLinearNs1402
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

open Classical in
theorem artin_galois_prop_of_disjoint_lem_2 {artinGaloisDef_1328 : ℝ} {m0 : ℕ} (hL : CoreArithmeticNs134 h artinGaloisDef_1328 m0) {Γ Δ : Type} {W₀ : towerBound → Γ} {Z : towerBound → Δ}
    (hW : Loc W₀) (IsConvexMeasureExistsPred82 : Loc Z) (val_fld_454 : Indep W₀ Z) (ν : h.ConvexMeasureNs) {P₁ P₂ : Finset (CoreArithmeticNs226 L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) (t : CoreArithmeticNs226 L → h.W.M.F)
    (hn : ∀ p ∈ ν.supp, ν.n p = (h.norm_iff_lem p).nu_2 (t p))
    (ht : ∀ p ∈ ν.supp, ConvexMeasureConeNs14 (t p) ∧ CoreArithmeticNs3832 h (t p) ∧ ConvexMeasureConeNs2 W₀ (t p))
    {F' : h.W.M.F} {a ρ : ℝ≥0} (hP₂ : ∀ p ∈ P₂, t p = a • F') (h_mvpoly_poly_hyp_30 : F'.integrable_integral_eq_of_tendsto_lem = 0) (h_step_hyp_52812 : ConvexMeasureConeNs14 F')
    (h_step_hyp_48832 : ConvexMeasureConeNs2 W₀ F') {Λ : ℝ} (hΛ : norm_integral_eq_of_measurable_lem F' ≤ Λ)
    {y ŷ S : h.W.M.F} {R B B₁ E U κ : ℝ} (hy : h.IsRat y R B) (hyf : IsConvexMeasureExistsPred128 y) (h_le_hyp_14102 : dist y ŷ ≤ E)
    (h_step_hyp_40512 : ConvexMeasureConeNs14 ŷ) (h_step_hyp_25140 : ŷ.integrable_integral_eq_of_tendsto_lem = 0) (h_step_hyp_60402 : ConvexMeasureConeNs2 W₀ ŷ) (hU : h.logSumDef_14 ν y ≤ U)
    (h_le_hyp_9800 : ConvexMeasureConeNs14 S) (hS0 : S.integrable_integral_eq_of_tendsto_lem = 0) (h_le_hyp_5150 : ConvexMeasureConeNs2 Z S)
    (h_sum_hyp_320 : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ IsConvexMeasureExistsPred128 S₁ ∧ dist S₁ S ≤ κ)
    (hFa : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ IsConvexMeasureExistsPred128 f ∧ dist f (ρ • F') ≤ κ)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hE : 0 ≤ E) (hκ : 0 < κ) (h_le_hyp_2576 : κ ≤ 1) (hρ : 0 < ρ) :
    0 ≤ U + B₁ + ∑ p ∈ P₁, h.galoisLogCardDef p * (h.norm_iff_lem p).b (ŷ ⊞₂ S) (ν.n p) +
      ∑ p ∈ P₂, h.galoisLogCardDef p * (a * (tensorLiouvilleDef_126 (ŷ ⊞₂ S) F' + norm_integral_eq_of_measurable_lem (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) +
      100 * artinGaloisDef_1328 ^ 3 * R * Real.log (100 * artinGaloisDef_1328 * R * (B + B₁ + 3) / κ) ^ 2 +
      10 * artinGaloisDef_1328 * (E + κ) * h.logSumDef_12 ν := by
  obtain ⟨g, I₀, J₀, hIJ, h_step_hyp_44304, h_step_hyp_49800⟩ := CoreArithmeticNs3634.disjoint_exists_lem_48 val_fld_454
  have h_step_hyp_16176 : ∀ x : h.W.M.F, norm_integral_eq_of_measurable_lem (g • x) = norm_integral_eq_of_measurable_lem x := fun x => by
    unfold norm_integral_eq_of_measurable_lem
    conv_lhs => rw [← convex_measure_eq_zero_lem_972 g]
    exact _root_.dist_smul g x 0
  have log_height_finrank_le_lem_62 : ∀ {x : h.W.M.F} {R' B' : ℝ}, h.IsRat x R' B' →
      h.IsRat (g • x) R' B' ∧ IsConvexMeasureExistsPred128 (g • x) := fun hx =>
    ⟨artin_galois_mem_lem_1204 h hx g, Ext.ConvexMeasureReductionNs2.convex_measure_eq_lem_4508 (artin_galois_mem_lem_1204 h hx g).fin⟩
  have matrix_linear_exists_lem_288 : ∀ p ∈ ν.supp, ConvexMeasureConeNs14 (g • t p) ∧ CoreArithmeticNs3832 h (g • t p) ∧ ConvexMeasureConeNs2 (convex_measure_eq_lem_1760 g W₀) (g • t p) := by
    intro p hp
    obtain ⟨h1, ⟨x, hx, hxu⟩, h3⟩ := ht p hp
    refine ⟨h1.g g, ⟨x.move g.1, hx.move g.2, ?_⟩, h3.smul g⟩
    rw [← hxu]
    exact (convex_measure_eq_lem_3964 (W := h.W) g hx).symm
  have h_step_hyp_56172 : ∀ p ∈ P₂, g • t p = a • (g • F') := fun p hp => by
    rw [hP₂ p hp, smul_comm]
  have h_exists_hyp_292 : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ IsConvexMeasureExistsPred128 S₁ ∧ dist S₁ (g • S) ≤ κ := by
    obtain ⟨S₁, h1, -, h3⟩ := h_sum_hyp_320
    exact ⟨g • S₁, (log_height_finrank_le_lem_62 h1).1, (log_height_finrank_le_lem_62 h1).2, by rw [_root_.dist_smul]; exact h3⟩
  have h_eq_hyp_2042 : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ IsConvexMeasureExistsPred128 f ∧ dist f (ρ • (g • F')) ≤ κ := by
    obtain ⟨f, h1, -, h3⟩ := hFa
    exact ⟨g • f, (log_height_finrank_le_lem_62 h1).1, (log_height_finrank_le_lem_62 h1).2, by rw [← smul_comm, _root_.dist_smul]; exact h3⟩
  have key := artin_galois_prop_of_disjoint_lem_6 h hL (hW.convex_measure_eq_lem_1760 g) (IsConvexMeasureExistsPred82.convex_measure_eq_lem_1760 g) (val_fld_454.convex_measure_eq_lem_1760 g) h_step_hyp_44304 h_step_hyp_49800 hIJ (artinGaloisDef_1458 h ν t g)
    hdisj hsupp (fun p => g • t p) (fun p _ => rfl) matrix_linear_exists_lem_288 h_step_hyp_56172 ((convex_measure_eq_lem_924 g F').2.trans h_mvpoly_poly_hyp_30) (h_step_hyp_52812.g g)
    (h_step_hyp_48832.smul g) ((h_step_hyp_16176 F').trans_le hΛ) (log_height_finrank_le_lem_62 hy).1 (log_height_finrank_le_lem_62 hy).2 ((_root_.dist_smul g y ŷ).trans_le h_le_hyp_14102)
    (h_step_hyp_40512.g g) ((convex_measure_eq_lem_924 g ŷ).2.trans h_step_hyp_25140) (h_step_hyp_60402.smul g) ((artin_galois_eq_lem_3546 h ν t hn g hy.fin).trans_le hU)
    (h_le_hyp_9800.g g) ((convex_measure_eq_lem_924 g S).2.trans hS0) (h_le_hyp_5150.smul g) h_exists_hyp_292 h_eq_hyp_2042 hR hB hB₁ hE hκ h_le_hyp_2576 hρ
  have e1 : ∀ p ∈ P₁, h.galoisLogCardDef p * (h.norm_iff_lem p).b (g • ŷ ⊞₂ g • S) ((artinGaloisDef_1458 h ν t g).n p) =
      h.galoisLogCardDef p * (h.norm_iff_lem p).b (ŷ ⊞₂ S) (ν.n p) := by
    intro p hp
    have hp' : p ∈ ν.supp := by rw [hsupp]; exact Finset.mem_union_left _ hp
    rw [← convex_measure_eq_lem_3814]
    show _ * (h.norm_iff_lem p).b (g • (ŷ ⊞₂ S)) ((h.norm_iff_lem p).nu_2 (g • t p)) = _
    rw [matrix_linear_eq_of_submodule_zmod_lem_10, hn p hp']
  have e2 : ∀ p ∈ P₂, h.galoisLogCardDef p * (a * (tensorLiouvilleDef_126 (g • ŷ ⊞₂ g • S) (g • F') + norm_integral_eq_of_measurable_lem (g • ŷ ⊞₂ g • S) ^ 2 / (2 * ρ))) =
      h.galoisLogCardDef p * (a * (tensorLiouvilleDef_126 (ŷ ⊞₂ S) F' + norm_integral_eq_of_measurable_lem (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    intro p _
    rw [← convex_measure_eq_lem_3814, convex_measure_eq_lem_3466, h_step_hyp_16176]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, artin_galois_eq_lem_2014 h ν t hn g] at key
  exact key

end AnalyticZeroFree.Field.Quantitative.MatrixLinearNs1402
