module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs2

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs1752.AuxNs2671
open aux_sym_4249 aux_sym_10020

variable {X : Type*} [MetricSpace X] [aux_sym_10020 X]

theorem aux_eq_lem_10316 (x y : X) : aux_sym_6129 x y = aux_sym_6129 y x := by
  unfold aux_sym_6129; rw [dist_comm]; ring

theorem aux_le_lem_8014 {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |a - b| ≤ δ) :
    |a ^ 2 - b ^ 2| ≤ δ * (2 * a + δ) := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) h
  have h1 : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [h1, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  have hb' : b ≤ a + δ := by linarith [(abs_le.mp h).1]
  calc |a - b| * (a + b) ≤ δ * (a + b) := mul_le_mul_of_nonneg_right h (add_nonneg ha hb)
    _ ≤ δ * (2 * a + δ) := mul_le_mul_of_nonneg_left (by linarith) hδ

theorem le_of_dist_lem_5 {x y y' : X} {δ : ℝ} (h : dist y y' ≤ δ) :
    aux_sym_6129 x y - δ * (aux_sym_2804 x + 2 * aux_sym_2804 y + δ) ≤ aux_sym_6129 x y' := by
  have hn : |aux_sym_2804 y - aux_sym_2804 y'| ≤ δ := by
    unfold aux_sym_2804; exact le_trans (abs_dist_sub_le y y' 0) h
  have hd : |dist x y - dist x y'| ≤ δ := by
    rw [dist_comm x y, dist_comm x y']; exact le_trans (abs_dist_sub_le y y' x) h
  have hx : 0 ≤ aux_sym_2804 x := dist_nonneg
  have hy : 0 ≤ aux_sym_2804 y := dist_nonneg
  have h1 := aux_le_lem_8014 hy (dist_nonneg : (0 : ℝ) ≤ dist y' 0) hn
  have h2 := aux_le_lem_8014 (dist_nonneg : (0 : ℝ) ≤ dist x y) dist_nonneg hd
  have hxy : dist x y ≤ aux_sym_2804 x + aux_sym_2804 y := by
    unfold aux_sym_2804; calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
      _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
  have hδ : 0 ≤ δ := le_trans dist_nonneg h
  have h2' : |dist x y ^ 2 - dist x y' ^ 2| ≤ δ * (2 * (aux_sym_2804 x + aux_sym_2804 y) + δ) :=
    le_trans h2 (mul_le_mul_of_nonneg_left (by linarith) hδ)
  unfold aux_sym_6129
  have e1 := (abs_le.mp h1).2
  have e2 := (abs_le.mp h2').1
  unfold aux_sym_2804 at e1 e2 ⊢
  nlinarith [e1, e2]

theorem le_of_dist_lem_35 {x x' y : X} {δ : ℝ} (h : dist x x' ≤ δ) :
    aux_sym_6129 x y - δ * (aux_sym_2804 y + 2 * aux_sym_2804 x + δ) ≤ aux_sym_6129 x' y := by
  rw [aux_eq_lem_10316 x y, aux_eq_lem_10316 x' y]; exact le_of_dist_lem_5 h

theorem le_of_dist_lem_20 {Φ Φ' y y' : X} {δ₁ δ₂ G ε : ℝ} (h₁ : dist Φ' Φ ≤ δ₁) (h₂ : dist y' y ≤ δ₂)
    (h : G - ε ≤ aux_sym_6129 Φ' y') :
    G - ε - δ₂ * (aux_sym_2804 Φ' + 2 * aux_sym_2804 y' + δ₂) - δ₁ * (aux_sym_2804 y + 2 * aux_sym_2804 Φ' + δ₁) ≤ aux_sym_6129 Φ y := by
  have a := le_of_dist_lem_5 (x := Φ') h₂
  have b := le_of_dist_lem_35 (y := y) h₁
  linarith

end aux_sym_10207.AuxNs1752.AuxNs2671

end
