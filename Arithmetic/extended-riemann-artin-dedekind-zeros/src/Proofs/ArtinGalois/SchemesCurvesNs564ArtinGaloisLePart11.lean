module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart8
public import Proofs.CoreArithmetic.CoreArithmeticNs1982CoreArithmetic992

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs3050
variable {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050)

theorem artin_galois_le_lem_1592 (u v : E.w.W.M.F) :
    dist (E.artinGaloisDef_548 u) (E.artinGaloisDef_548 v) ≤ (E.A : ℝ) * dist u v := by
  have h1 := (E.S.norm_iff_lem.abs_eq_zero_lem_218 (E.A • u) (E.A • v)).1
  have h2 : dist (E.A • u).matrix_linear_eq_lem_3254 (E.A • v).matrix_linear_eq_lem_3254 ≤ dist (E.A • u) (E.A • v) :=
    FilteredRingGrading.abs_le_lem_1176 E.S.norm_iff_lem.convex_measure_eq_lem_1214 _ _
  calc dist (E.artinGaloisDef_548 u) (E.artinGaloisDef_548 v) ≤ dist (E.A • u) (E.A • v) := h1.trans h2
    _ = (E.A : ℝ) * dist u v := convex_measure_eq_zero_lem _ _ _

theorem artin_galois_le_lem_2038 : dist F.x' (E.artinGaloisDef_548 F.p) ≤ (E.A : ℝ) * norm_integral_eq_of_measurable_lem F.CoreArithmeticNs782 := by
  refine (artin_galois_le_lem_1592 _ _).trans (le_of_eq ?_)
  rw [dist_comm, convex_measure_le_lem_3588]

theorem artin_galois_le_lem_1710 (j : Fin F.M) : dist F.x' (F.artinGaloisDef_1474 j) ≤ (E.A : ℝ) * dist (F.coreArithmeticDef_926 j) F.CoreArithmeticNs782 := by
  refine (artin_galois_le_lem_1592 _ _).trans (mul_le_mul_of_nonneg_left ?_ (E.A).2)
  have h := convex_measure_eq_lem_7224 F.p F.CoreArithmeticNs782 F.p (F.coreArithmeticDef_926 j)
  rw [dist_self, zero_add, dist_comm F.CoreArithmeticNs782] at h
  exact h

theorem abs_le_lem_590 {n n' : E.S.X} (hn : E.S.convex_measure_eq_lem_7024 n = 0) (hn' : E.S.convex_measure_eq_lem_7024 n' = 0) :
    |(E.S.b F.Y n - E.S.b F.artinGaloisDef_1116 n) - (E.S.b F.Y n' - E.S.b F.artinGaloisDef_1116 n')| ≤ norm_integral_eq_of_measurable_lem F.artinGaloisDef_632 * dist n n' := by
  have h := (E.S.norm_iff_lem.abs_eq_zero_lem_218 F.Y F.artinGaloisDef_1116).2.2.2.2 n n' hn hn'
  have h2 : dist F.Y.matrix_linear_eq_lem_3254 F.artinGaloisDef_1116.matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem F.artinGaloisDef_632 := by
    refine (FilteredRingGrading.abs_le_lem_1176 E.S.norm_iff_lem.convex_measure_eq_lem_1214 _ _).trans (le_of_eq ?_)
    rw [ArtinGaloisNs3050.Y, convex_measure_eq_lem_5090, dist_comm, convex_measure_le_lem_3588]
  exact h.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)

theorem artin_galois_eq_zero_lem_412 (u : E.w.W.M.F) : E.S.convex_measure_eq_lem_7024 (E.artinGaloisDef_548 u) = 0 :=
  (E.S.norm_iff_lem.abs_eq_zero_lem_218 (E.A • u) (E.A • u)).2.1

theorem artin_galois_le_lem_1800 : 0 ≤ F.artinGaloisDef_302 := by
  have hM : (1 : ℝ) ≤ F.M := by exact_mod_cast F.convex_measure_le_lem_1730
  have : (F.M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  exact mul_nonneg (sq_nonneg _) (by linarith)

theorem artin_galois_le_of_sqrt_sum_lem {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hc : ∀ j, dist (F.coreArithmeticDef_926 j) F.CoreArithmeticNs782 ≤ Real.sqrt (F.artinGaloisDef_302 + δ))
    (h_eq_hyp_8354 : ∑ j, (E.S.b (F.coreArithmeticDef_926 j) F.IsPolynomialRingsExistsPred102 - E.S.b F.CoreArithmeticNs782 F.IsPolynomialRingsExistsPred102) ≤ (F.M : ℝ) * ε)
    (hβ : ∀ j, (E.A : ℝ) * F.artinGaloisDef_302 - ε ≤ E.S.b (F.coreArithmeticDef_926 j) (F.artinGaloisDef_1474 j) - E.S.b F.CoreArithmeticNs782 (F.artinGaloisDef_1474 j)) :
    dist F.IsPolynomialRingsExistsPred102 F.x' ^ 2 ≤ 3 * (E.A : ℝ) ^ 2 * δ + 4 * (E.A : ℝ) * ε := by
  have : Nonempty E.S.norm_iff_lem.T.toConvexMeasureNs1682.X := ⟨E.S.nu_2 0⟩
  have hs : (Finset.univ : Finset (Fin F.M)).Nonempty := ⟨⟨0, F.convex_measure_le_lem_1730⟩, Finset.mem_univ _⟩
  have hcard : ((Finset.univ : Finset (Fin F.M)).card : ℝ) = F.M := by simp
  refine Local2.CoreArithmeticNs1982.core_arithmetic_prop_of_sqrt_card_lem E.S.norm_iff_lem hs F.coreArithmeticDef_926 F.CoreArithmeticNs782 F.artinGaloisDef_1474
    (fun j _ => ⟨E.S.norm_iff_lem.convex_measure_eq_zero_lem_1016 _, artin_galois_eq_zero_lem_412 _⟩) F.artin_galois_le_lem_1800 hδ hε (E.A).2 (fun j _ => hc j)
    (by rw [hcard]; exact h_eq_hyp_8354) (fun j _ => hβ j) ⟨E.S.norm_iff_lem.convex_measure_eq_zero_lem_1016 _, artin_galois_eq_zero_lem_412 _⟩ (fun j _ => ?_)
  exact (F.artin_galois_le_lem_1710 j).trans (mul_le_mul_of_nonneg_left (hc j) (E.A).2)

theorem artin_galois_eq_lem_7436 (n : E.S.X) : E.S.b F.CoreArithmeticNs782 n = (F.M : ℝ)⁻¹ * E.S.b F.C n := by
  have h := E.S.norm_iff_lem.convex_measure_eq_lem_1024 ((F.M : ℝ≥0)⁻¹) 0 F.C n
  rw [FilteredRingGrading.convex_measure_eq_lem_2798] at h
  simpa [ArtinGaloisNs3050.CoreArithmeticNs782] using h


end ArtinGaloisNs3050

end ArtinDedekindLSeries.SchemesCurvesNs564

end
