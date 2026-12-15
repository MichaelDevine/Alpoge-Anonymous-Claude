module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleChain2Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrable14Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexCont2Part2

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace PlacedTensorLiouville
namespace Chain2
open ConvexMeasureNs2062 ConvexMeasureNs1242
variable {L : Type*} [Lattice L] [ConvexMeasureNs1242 L] (F G H : Chain2 L)

theorem convex_measure_le_lem_4034 (r : ℝ) : 0 ≤ coeffAbsSumDef F G r := convex_measure_le_lem_3808 _ _

theorem convex_measure_le_lem_1568 : Antitone (coeffAbsSumDef F G) := fun _ _ h => convex_measure_le_lem_3936 _ (Chain2.mono_eq_lem_100 G h)

theorem convex_measure_le_lem_3866 (r r' : ℝ) : coeffAbsSumDef F H (r + r') ≤ coeffAbsSumDef F G r + coeffAbsSumDef G H r' := by
  have h := convex_measure_le_lem_2974 F.pt (ConvexMeasureNs1242.shift r G.pt) (ConvexMeasureNs1242.shift r (ConvexMeasureNs1242.shift r' H.pt))
  rw [convex_measure_le_lem_1800] at h
  simpa only [coeffAbsSumDef, ConvexMeasureNs1242.shift_add] using h

theorem convex_measure_eq_lem_3784 (r : ℝ) : coeffAbsSumDef F G (-r) = coeffAbsSumDef G F r + (F.convex_measure_eq_lem_7024 - G.convex_measure_eq_lem_7024) + r * rank L := by
  have h := convex_measure_le_lem_1800 r F.pt (ConvexMeasureNs1242.shift (-r) G.pt)
  rw [ConvexMeasureNs1242.convex_measure_eq_lem_4574, ConvexMeasureNs1242.convex_measure_eq_lem_4456] at h
  unfold coeffAbsSumDef convex_measure_eq_lem_7024
  linarith [abs_le_lem_1380 (ConvexMeasureNs1242.shift r F.pt) G.pt, ConvexMeasureNs1242.polynomial_rings_lt_lem_128 r F.pt]

theorem convex_measure_eq_zero_lem_536 {r : ℝ} (hr : 0 ≤ r) : coeffAbsSumDef F F r = 0 := convex_measure_eq_zero_lem_766 (F.chain r hr)

theorem convex_measure_le_lem_2220 {r r' : ℝ} (h : r ≤ r') : coeffAbsSumDef F G r - coeffAbsSumDef F G r' ≤ (r' - r) * rank L := by
  have h1 := convex_measure_le_lem_2974 F.pt (ConvexMeasureNs1242.shift r' G.pt) (ConvexMeasureNs1242.shift r G.pt)
  have h2 := abs_le_lem_1380 (ConvexMeasureNs1242.shift r' G.pt) (ConvexMeasureNs1242.shift r G.pt)
  rw [convex_measure_eq_zero_lem_766 (Chain2.mono_eq_lem_100 G h), ConvexMeasureNs1242.polynomial_rings_lt_lem_128, ConvexMeasureNs1242.polynomial_rings_lt_lem_128] at h2
  unfold coeffAbsSumDef
  linarith

theorem cont_le_lem : Continuous (coeffAbsSumDef F G) := by
  refine (LipschitzWith.of_le_add_mul' (rank L) fun x y => ?_).continuous
  rcases le_total x y with hxy | hxy
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy)]
    linarith [convex_measure_le_lem_2220 F G hxy]
  · nlinarith [convex_measure_le_lem_1568 F G hxy, ConvexMeasureNs1242.convex_measure_le_lem_3202 (L := L), dist_nonneg (x := x) (y := y)]

private theorem convex_measure_le_of_disjoint_lem_12 {a a' b b' : L} (ha : a ≤ a') (hb : b ≤ b') :
    val (a ⊓ b') + val (a' ⊓ b) ≤ val (a' ⊓ b') + val (a ⊓ b) := by
  have := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (a ⊓ b') (a' ⊓ b)
  have := convex_measure_le_lem_2072 (sup_le (inf_le_inf_right b' ha) (inf_le_inf_left a' hb))
  have := convex_measure_le_lem_2072 (inf_le_inf (inf_le_left : a ⊓ b' ≤ a) (inf_le_right : a' ⊓ b ≤ b))
  linarith

theorem convex_measure_le_lem_3676 {β β' γ γ' : ℝ} (hβ : β ≤ β') (hγ : γ ≤ γ') :
    val (ConvexMeasureNs1242.shift β F.pt ⊓ ConvexMeasureNs1242.shift γ' G.pt)
      + val (ConvexMeasureNs1242.shift β' F.pt ⊓ ConvexMeasureNs1242.shift γ G.pt) ≤
    val (ConvexMeasureNs1242.shift β' F.pt ⊓ ConvexMeasureNs1242.shift γ' G.pt)
      + val (ConvexMeasureNs1242.shift β F.pt ⊓ ConvexMeasureNs1242.shift γ G.pt) :=
  convex_measure_le_of_disjoint_lem_12 (Chain2.mono_eq_lem_100 F hβ) (Chain2.mono_eq_lem_100 G hγ)

theorem convex_measure_eq_lem_3352 (β γ : ℝ) : val (ConvexMeasureNs1242.shift β F.pt ⊓ ConvexMeasureNs1242.shift γ G.pt) =
    F.convex_measure_eq_lem_7024 + β * rank L - coeffAbsSumDef F G (γ - β) := by
  have e : ConvexMeasureNs1242.shift β F.pt ⊓ ConvexMeasureNs1242.shift γ G.pt =
      ConvexMeasureNs1242.shift β (F.pt ⊓ ConvexMeasureNs1242.shift (γ - β) G.pt) := by
    rw [OrderIso.map_inf, ← ConvexMeasureNs1242.shift_add, show β + (γ - β) = γ by ring]
  rw [e, ConvexMeasureNs1242.polynomial_rings_lt_lem_128]
  unfold coeffAbsSumDef ConvexMeasureNs2062.rel convex_measure_eq_lem_7024
  ring

theorem convex_le_lem_4 : ConvexOn ℝ univ (coeffAbsSumDef F G) := by
  refine convex_prop_of_cont_lem_2 (cont_le_lem F G) fun z h hh => ?_
  have e1 := convex_measure_eq_lem_3352 F G 0 (z + h)
  have e2 := convex_measure_eq_lem_3352 F G h z
  have matrix_linear_eq_lem_9940 := convex_measure_eq_lem_3352 F G h (z + h)
  have matrix_linear_eq_lem_662 := convex_measure_eq_lem_3352 F G 0 z
  have t := convex_measure_le_lem_3676 F G hh (le_add_of_nonneg_right hh : z ≤ z + h)
  simp only [sub_zero, add_sub_cancel_right] at e1 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
  linarith

theorem integrable_eq_lem_130 {φ : ℝ → ℝ} (h : IntegrableOn φ (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => φ (t * r)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff φ 0 ht).mpr (by rwa [mul_zero])

theorem integrable_lt_lem_8 : IntegrableOn (coeffAbsSumDef F G) (Ioi 0) := by
  refine ((integrable_eq_lem_130 F.integrable_eq_fld_4 one_half_pos).add
    (integrable_eq_lem_130 G.integrable_eq_fld_2 one_half_pos)).mono'
      (cont_le_lem F G).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  rw [Real.norm_of_nonneg (convex_measure_le_lem_4034 F G r)]
  have h := convex_measure_le_lem_3866 F o G (1 / 2 * r) (1 / 2 * r)
  rw [← add_mul, add_halves, one_mul] at h
  exact h

theorem tendsto_eq_lem_472 : Tendsto (coeffAbsSumDef F G) atTop (𝓝 0) :=
  tendsto_prop_of_integrable_lem (convex_measure_le_lem_1568 F G) (convex_measure_le_lem_4034 F G) (integrable_lt_lem_8 F G)

theorem tendsto_eq_lem_624 :
    Tendsto (fun r => coeffAbsSumDef F G r + r * rank L) atBot (𝓝 (F.convex_measure_eq_lem_7024 - G.convex_measure_eq_lem_7024)) := by
  have h := ((tendsto_eq_lem_472 G F).comp tendsto_neg_atBot_atTop).add_const (F.convex_measure_eq_lem_7024 - G.convex_measure_eq_lem_7024)
  rw [zero_add] at h
  refine h.congr fun r => ?_
  have := convex_measure_eq_lem_3784 F G (-r)
  simp only [neg_neg, Function.comp_apply] at this ⊢
  linarith

theorem sqrt_integral_le_lem : 0 ≤ integrableIntegralDef F G := Real.sqrt_nonneg _

theorem integral_eq_lem_396 : integrableIntegralDef F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (coeffAbsSumDef F G r + coeffAbsSumDef G F r) :=
  Real.sq_sqrt (mul_nonneg two_pos.le (setIntegral_nonneg measurableSet_Ioi fun r _ =>
    add_nonneg (convex_measure_le_lem_4034 F G r) (convex_measure_le_lem_4034 G F r)))

theorem convex_measure_le_lem_3302 {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (sum : t + t' = 1) :
    integrableIntegralDef F H ^ 2 ≤ integrableIntegralDef F G ^ 2 / t + integrableIntegralDef G H ^ 2 / t' := by
  have iA := integrable_eq_lem_130 ((integrable_lt_lem_8 F G).add (integrable_lt_lem_8 G F)) ht
  have abs_mem_lem_250 :=
    integrable_eq_lem_130 ((integrable_lt_lem_8 G H).add (integrable_lt_lem_8 H G)) ht'
  have coreArithmeticDef_2748 := integral_comp_mul_left_Ioi (fun r => coeffAbsSumDef F G r + coeffAbsSumDef G F r) 0 ht
  have artinGaloisDef_92 := integral_comp_mul_left_Ioi (fun r => coeffAbsSumDef G H r + coeffAbsSumDef H G r) 0 ht'
  simp only [mul_zero, smul_eq_mul, Pi.add_apply] at coreArithmeticDef_2748 artinGaloisDef_92 iA abs_mem_lem_250
  have key : ∫ r in Ioi (0:ℝ), (coeffAbsSumDef F H r + coeffAbsSumDef H F r) ≤
      ∫ r in Ioi (0:ℝ), ((coeffAbsSumDef F G (t * r) + coeffAbsSumDef G F (t * r))
        + (coeffAbsSumDef G H (t' * r) + coeffAbsSumDef H G (t' * r))) := by
    refine setIntegral_mono ((integrable_lt_lem_8 F H).add (integrable_lt_lem_8 H F))
      (iA.add abs_mem_lem_250) fun r => ?_
    have h1 := convex_measure_le_lem_3866 F G H (t * r) (t' * r)
    have h2 := convex_measure_le_lem_3866 H G F (t' * r) (t * r)
    rw [← add_mul, sum, one_mul] at h1
    rw [← add_mul, add_comm t', sum, one_mul] at h2
    linarith
  rw [integral_add iA abs_mem_lem_250, coreArithmeticDef_2748, artinGaloisDef_92] at key
  simp only [integral_eq_lem_396, div_eq_mul_inv]
  linarith

theorem convex_measure_le_lem_3730 (h₁ : 0 < integrableIntegralDef F G) (h₂ : 0 < integrableIntegralDef G H) :
    integrableIntegralDef F H ≤ integrableIntegralDef F G + integrableIntegralDef G H := by
  have hab := add_pos h₁ h₂
  have h := convex_measure_le_lem_3302 F G H (div_pos h₁ hab) (div_pos h₂ hab)
    (by rw [← add_div, div_self hab.ne'])
  field_simp at h
  nlinarith [sqrt_integral_le_lem F H]

end Chain2
end PlacedTensorLiouville
