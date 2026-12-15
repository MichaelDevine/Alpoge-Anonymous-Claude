module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleChain2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrable14
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexCont2

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace PlacedTensorLiouville
namespace Chain2
open ConvexMeasureNs2062 ConvexMeasureNs1242
variable {L : Type*} [Lattice L] [ConvexMeasureNs1242 L] (F G H : Chain2 L)

theorem convex_measure_le_lem_4034 (r : ℝ) : 0 ≤ coeffAbsSumDef F G r := convex_measure_le_lem_3808 _ _

theorem convex_measure_le_lem_1568 : Antitone (coeffAbsSumDef F G) := fun _ _ h => convex_measure_le_lem_3936 _ (G.mono_eq_lem_100 h)

theorem convex_measure_le_lem_3866 (r r' : ℝ) : coeffAbsSumDef F H (r + r') ≤ coeffAbsSumDef F G r + coeffAbsSumDef G H r' := by
  have := convex_measure_le_lem_2974 F.pt (ConvexMeasureNs1242.shift r G.pt) (ConvexMeasureNs1242.shift (r + r') H.pt)
  rwa [shift_add, convex_measure_le_lem_1800, ← shift_add] at this

theorem convex_measure_eq_lem_3784 (r : ℝ) : coeffAbsSumDef F G (-r) = coeffAbsSumDef G F r + (F.convex_measure_eq_lem_7024 - G.convex_measure_eq_lem_7024) + r * rank L := by
  have h := abs_le_lem_1380 F.pt (ConvexMeasureNs1242.shift (-r) G.pt)
  have back : ConvexMeasureNs1242.shift r (ConvexMeasureNs1242.shift (-r) G.pt) = G.pt := by rw [convex_measure_eq_lem_4574, convex_measure_eq_lem_4456]
  rw [polynomial_rings_lt_lem_128, ← convex_measure_le_lem_1800 r (ConvexMeasureNs1242.shift (-r) G.pt), back] at h
  simp only [coeffAbsSumDef, convex_measure_eq_lem_7024]
  linarith

theorem convex_measure_eq_zero_lem_536 {r : ℝ} (hr : 0 ≤ r) : coeffAbsSumDef F F r = 0 := convex_measure_eq_zero_lem_766 (F.chain r hr)

theorem convex_measure_le_lem_2220 {r r' : ℝ} (h : r ≤ r') : coeffAbsSumDef F G r - coeffAbsSumDef F G r' ≤ (r' - r) * rank L := by
  have h₁ := convex_measure_le_lem_3866 F G G r' (-(r' - r))
  rw [convex_measure_eq_lem_3784, convex_measure_eq_zero_lem_536 G (sub_nonneg.2 h), show r' + -(r' - r) = r by ring] at h₁
  linarith

theorem cont_le_lem : Continuous (coeffAbsSumDef F G) := by
  refine (LipschitzWith.of_le_add_mul' (rank L) fun r r' => ?_).continuous
  have pos : 0 ≤ rank L * dist r r' := mul_nonneg convex_measure_le_lem_3202 dist_nonneg
  rcases le_total r r' with h | h
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h)]
    linarith [convex_measure_le_lem_2220 F G h]
  · linarith [convex_measure_le_lem_1568 F G h]

theorem convex_measure_le_lem_3676 {β β' γ γ' : ℝ} (hβ : β ≤ β') (hγ : γ ≤ γ') :
    val (ConvexMeasureNs1242.shift β F.pt ⊓ ConvexMeasureNs1242.shift γ' G.pt) + val (ConvexMeasureNs1242.shift β' F.pt ⊓ ConvexMeasureNs1242.shift γ G.pt) ≤
    val (ConvexMeasureNs1242.shift β' F.pt ⊓ ConvexMeasureNs1242.shift γ' G.pt) + val (ConvexMeasureNs1242.shift β F.pt ⊓ ConvexMeasureNs1242.shift γ G.pt) := by
  have hF := F.mono_eq_lem_100 hβ
  have hG := G.mono_eq_lem_100 hγ
  rw [← matrix_linear_exists_of_matrix_lem_30, inf_inf_inf_comm, inf_eq_left.2 hF, inf_eq_right.2 hG]
  exact add_le_add_left (convex_measure_le_lem_2072 (sup_le (inf_le_inf_right _ hF) (inf_le_inf_left _ hG))) _

theorem convex_measure_eq_lem_3352 (β γ : ℝ) : val (ConvexMeasureNs1242.shift β F.pt ⊓ ConvexMeasureNs1242.shift γ G.pt) =
    F.convex_measure_eq_lem_7024 + β * rank L - coeffAbsSumDef F G (γ - β) := by
  rw [coeffAbsSumDef, ← convex_measure_le_lem_1800 β, ← shift_add, add_sub_cancel, rel, polynomial_rings_lt_lem_128, convex_measure_eq_lem_7024, sub_sub_cancel]

theorem convex_le_lem_4 : ConvexOn ℝ univ (coeffAbsSumDef F G) := by
  refine convex_prop_of_cont_lem_2 (cont_le_lem F G) fun r h pos => ?_
  have := convex_measure_le_lem_3676 F G pos (le_add_of_nonneg_right pos : r ≤ r + h)
  simp only [convex_measure_eq_lem_3352, sub_zero, add_sub_cancel_right] at this
  linarith

theorem integrable_eq_lem_130 {φ : ℝ → ℝ} (h : IntegrableOn φ (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => φ (t * r)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff φ 0 ht).2 (by rwa [mul_zero])

theorem integrable_lt_lem_8 : IntegrableOn (coeffAbsSumDef F G) (Ioi 0) := by
  have det_eq_lem_278 : (0:ℝ) < 1 / 2 := one_half_pos
  refine ((integrable_eq_lem_130 F.integrable_eq_fld_4 det_eq_lem_278).add (integrable_eq_lem_130 G.integrable_eq_fld_2 det_eq_lem_278)).mono_nonneg
    (cont_le_lem F G).aestronglyMeasurable (.of_forall (convex_measure_le_lem_4034 F G)) (.of_forall fun r => ?_)
  have := convex_measure_le_lem_3866 F o G (1 / 2 * r) (1 / 2 * r)
  rwa [← add_mul, add_halves, one_mul] at this

theorem tendsto_eq_lem_472 : Tendsto (coeffAbsSumDef F G) atTop (𝓝 0) :=
  tendsto_prop_of_integrable_lem (convex_measure_le_lem_1568 F G) (convex_measure_le_lem_4034 F G) (integrable_lt_lem_8 F G)

theorem tendsto_eq_lem_624 : Tendsto (fun r => coeffAbsSumDef F G r + r * rank L) atBot (𝓝 (F.convex_measure_eq_lem_7024 - G.convex_measure_eq_lem_7024)) := by
  have := ((tendsto_eq_lem_472 G F).comp tendsto_neg_atBot_atTop).add_const (F.convex_measure_eq_lem_7024 - G.convex_measure_eq_lem_7024)
  rw [zero_add] at this
  refine this.congr fun r => ?_
  have h := convex_measure_eq_lem_3784 F G (-r)
  rw [neg_neg] at h
  simp only [Function.comp, h]
  ring

theorem sqrt_integral_le_lem : 0 ≤ integrableIntegralDef F G := Real.sqrt_nonneg _

theorem integral_eq_lem_396 : integrableIntegralDef F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (coeffAbsSumDef F G r + coeffAbsSumDef G F r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg (convex_measure_le_lem_4034 F G r) (convex_measure_le_lem_4034 G F r)))

theorem convex_measure_le_lem_3302 {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (sum : t + t' = 1) :
    integrableIntegralDef F H ^ 2 ≤ integrableIntegralDef F G ^ 2 / t + integrableIntegralDef G H ^ 2 / t' := by
  have int : ∀ F G : Chain2 L, IntegrableOn (fun r => coeffAbsSumDef F G r + coeffAbsSumDef G F r) (Ioi 0) := fun F G =>
    (integrable_lt_lem_8 F G).add (integrable_lt_lem_8 G F)
  have scale : ∀ (F G : Chain2 L) {t : ℝ}, 0 < t →
      integrableIntegralDef F G ^ 2 / t = 2 * ∫ r in Ioi 0, (coeffAbsSumDef F G (t * r) + coeffAbsSumDef G F (t * r)) := fun F G t ht => by
    rw [integral_comp_mul_left_Ioi (fun r => coeffAbsSumDef F G r + coeffAbsSumDef G F r) 0 ht, mul_zero, integral_eq_lem_396, smul_eq_mul]
    ring
  have i₁ := integrable_eq_lem_130 (int F G) ht
  have i₂ := integrable_eq_lem_130 (int G H) ht'
  rw [scale F G ht, scale G H ht', integral_eq_lem_396, ← mul_add, ← integral_add i₁ i₂]
  refine mul_le_mul_of_nonneg_left (integral_mono (int F H) (i₁.add i₂) fun r => ?_) zero_le_two
  have h₁ := convex_measure_le_lem_3866 F G H (t * r) (t' * r)
  have h₂ := convex_measure_le_lem_3866 H G F (t' * r) (t * r)
  rw [← add_mul, sum, one_mul] at h₁
  rw [← add_mul, add_comm t', sum, one_mul] at h₂
  dsimp only
  linarith

theorem convex_measure_le_lem_3730 (h₁ : 0 < integrableIntegralDef F G) (h₂ : 0 < integrableIntegralDef G H) : integrableIntegralDef F H ≤ integrableIntegralDef F G + integrableIntegralDef G H := by
  have pos := add_pos h₁ h₂
  have := convex_measure_le_lem_3302 F G H (div_pos h₁ pos) (div_pos h₂ pos) (by rw [← add_div, div_self pos.ne'])
  refine le_of_sq_le_sq (this.trans_eq ?_) pos.le
  field_simp

end Chain2
end PlacedTensorLiouville
