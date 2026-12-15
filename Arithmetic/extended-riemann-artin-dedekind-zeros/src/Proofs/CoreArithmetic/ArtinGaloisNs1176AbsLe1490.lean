module
public import Proofs.ArtinGalois.ArtinGaloisNs724ArtinGaloisStruct606

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.ArtinGaloisNs724.ArtinGaloisNs1176
open PlacedTensorLiouville CoreArithmeticNs3666

variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X]

theorem abs_le_lem_1490 (x y : X) : tensorLiouvilleDef_126 x y = tensorLiouvilleDef_126 y x := by
  unfold tensorLiouvilleDef_126; rw [dist_comm]; ring

theorem abs_le_lem_1834 {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |a - b| ≤ δ) :
    |a ^ 2 - b ^ 2| ≤ δ * (2 * a + δ) := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) h
  have h1 : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [h1, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  have hb' : b ≤ a + δ := by linarith [(abs_le.mp h).1]
  calc |a - b| * (a + b) ≤ δ * (a + b) := mul_le_mul_of_nonneg_right h (add_nonneg ha hb)
    _ ≤ δ * (2 * a + δ) := mul_le_mul_of_nonneg_left (by linarith) hδ

theorem core_arithmetic_le_lem_590 {x y y' : X} {δ : ℝ} (h : dist y y' ≤ δ) :
    tensorLiouvilleDef_126 x y - δ * (norm_integral_eq_of_measurable_lem x + 2 * norm_integral_eq_of_measurable_lem y + δ) ≤ tensorLiouvilleDef_126 x y' := by
  have hn : |norm_integral_eq_of_measurable_lem y - norm_integral_eq_of_measurable_lem y'| ≤ δ := by
    unfold norm_integral_eq_of_measurable_lem; exact le_trans (abs_dist_sub_le y y' 0) h
  have hd : |dist x y - dist x y'| ≤ δ := by
    rw [dist_comm x y, dist_comm x y']; exact le_trans (abs_dist_sub_le y y' x) h
  have hx : 0 ≤ norm_integral_eq_of_measurable_lem x := dist_nonneg
  have hy : 0 ≤ norm_integral_eq_of_measurable_lem y := dist_nonneg
  have h1 := abs_le_lem_1834 hy (dist_nonneg : (0 : ℝ) ≤ dist y' 0) hn
  have h2 := abs_le_lem_1834 (dist_nonneg : (0 : ℝ) ≤ dist x y) dist_nonneg hd
  have hxy : dist x y ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
    unfold norm_integral_eq_of_measurable_lem; calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
      _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
  have hδ : 0 ≤ δ := le_trans dist_nonneg h
  have h2' : |dist x y ^ 2 - dist x y' ^ 2| ≤ δ * (2 * (norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y) + δ) :=
    le_trans h2 (mul_le_mul_of_nonneg_left (by linarith) hδ)
  unfold tensorLiouvilleDef_126
  have e1 := (abs_le.mp h1).2
  have e2 := (abs_le.mp h2').1
  unfold norm_integral_eq_of_measurable_lem at e1 e2 ⊢
  nlinarith [e1, e2]

theorem core_arithmetic_le_lem_6740 {x x' y : X} {δ : ℝ} (h : dist x x' ≤ δ) :
    tensorLiouvilleDef_126 x y - δ * (norm_integral_eq_of_measurable_lem y + 2 * norm_integral_eq_of_measurable_lem x + δ) ≤ tensorLiouvilleDef_126 x' y := by
  rw [abs_le_lem_1490 x y, abs_le_lem_1490 x' y]; exact core_arithmetic_le_lem_590 h

theorem core_arithmetic_le_lem_3330 {Φ Φ' y y' : X} {δ₁ δ₂ G ε : ℝ} (h₁ : dist Φ' Φ ≤ δ₁) (h₂ : dist y' y ≤ δ₂)
    (h : G - ε ≤ tensorLiouvilleDef_126 Φ' y') :
    G - ε - δ₂ * (norm_integral_eq_of_measurable_lem Φ' + 2 * norm_integral_eq_of_measurable_lem y' + δ₂) - δ₁ * (norm_integral_eq_of_measurable_lem y + 2 * norm_integral_eq_of_measurable_lem Φ' + δ₁) ≤ tensorLiouvilleDef_126 Φ y := by
  have a := core_arithmetic_le_lem_590 (x := Φ') h₂
  have b := core_arithmetic_le_lem_6740 (y := y) h₁
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs724.ArtinGaloisNs1176

end
