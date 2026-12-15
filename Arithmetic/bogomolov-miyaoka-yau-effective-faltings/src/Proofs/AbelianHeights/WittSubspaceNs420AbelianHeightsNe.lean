import Proofs.PolynomialRings.WittSubspaceNs420FinSchemesCurvesNs6
import Proofs.AbelianHeights.WittSubspaceNs420LogHeightLe

noncomputable section

namespace Arithmetic2.MatrixLinearNs136.WittSubspaceNs420

open MvPolynomial Arithmetic2.V.EffectiveForm NumberField Height Module AbcStatement
open Fintype (card)

namespace Data2

variable {ι κ μ ν F : Type} [Field F] [NumberField F] (D : Data2 ι κ μ ν F)
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem abelian_heights_ne_zero_lem_52 (hom : ∀ c, (D.abelian_heights_le_lem_14 c).IsHomogeneous (D.deg_ne_lem c) ∧ (D.den c).IsHomogeneous (D.deg_ne_lem c)) (l : D.T) :
    aeval D.t (D.den l.1) * D.x l = aeval D.t (D.abelian_heights_le_lem_14 l.1) ∧ aeval D.t (D.den l.1) ≠ 0 := by
  obtain ⟨hN, hD⟩ := hom l.1
  have hx := D.polynomial_rings_eq_lem_2644 l
  rw [D.polynomial_rings_eq_of_mvpoly_poly_lem_778 hD, D.polynomial_rings_eq_of_mvpoly_poly_lem_778 hN] at hx
  have hc : D.y D.b₀ ^ D.deg_ne_lem l.1 ≠ 0 := pow_ne_zero _ D.hb₀
  refine ⟨mul_left_cancel₀ hc (by linear_combination hx), fun h => l.2.2 ?_⟩
  rw [D.polynomial_rings_eq_of_mvpoly_poly_lem_778 hD, h, mul_zero]

theorem log_height_le_of_finrank_lem_22 (hom : ∀ c, (D.abelian_heights_le_lem_14 c).IsHomogeneous (D.deg_ne_lem c) ∧ (D.den c).IsHomogeneous (D.deg_ne_lem c))
    {G : ℕ → ℕ} {g : ℕ} (hQ : IsSumLePred28 G) (hg1 : 1 ≤ g)
    (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ Bounded2 g (D.p j k))
    (hf : ∀ i, Bounded2 g (D.f i).1 ∧ Bounded2 g (D.f i).2) (hι : card ι ≤ g) (IsPolyCoeffNatDegLePred6 : finrank ℚ F ≤ g)
    (l : D.T) : logHeight₁ (D.x l) ≤ g * G g * (1 + logHeight D.y) := by
  obtain ⟨hxt, h_step_hyp_24056⟩ := D.abelian_heights_ne_zero_lem_52 hom l
  have hb := D.polynomial_rings_prop_lem_282 hg1 hp hf l.1 (D.polynomial_rings_ne_zero_lem_10 l)
  have hq := hQ g F ι D.t (D.x l) ⟨_, _, hb.1, hb.2, h_step_hyp_24056, hxt⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have core_arithmetic_exists_lem_828 : (finrank ℚ F : ℝ) ≠ 0 := hd.ne'
  have core_arithmetic_prop_lem_2528 : ∀ a, ht (D.t a) ≤ logHeight D.y / finrank ℚ F := fun a => by
    have h := log_height_le_lem_144 D.y a D.b₀
    rw [← D.polynomial_rings_ne_zero_lem_360, log_height_finrank_eq_lem_40] at h
    rw [le_div_iff₀ hd]
    linarith
  have hsum : ∑ a, ht (D.t a) ≤ card ι * (logHeight D.y / finrank ℚ F) := by
    have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => core_arithmetic_prop_lem_2528 a
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact h
  have hG : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hH : 0 ≤ logHeight D.y := logHeight_nonneg _
  have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
  have hd' : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast IsPolyCoeffNatDegLePred6
  have hc : (card ι : ℝ) * (logHeight D.y / finrank ℚ F) * finrank ℚ F = card ι * logHeight D.y := by
    rw [mul_assoc, div_mul_cancel₀ _ core_arithmetic_exists_lem_828]
  rw [log_height_finrank_eq_lem_40]
  calc (finrank ℚ F : ℝ) * ht (D.x l)
      ≤ finrank ℚ F * (G g * (1 + card ι * (logHeight D.y / finrank ℚ F))) := by
        refine mul_le_mul_of_nonneg_left (hq.trans ?_) hd.le
        exact mul_le_mul_of_nonneg_left (by linarith) hG
    _ = finrank ℚ F * G g + G g * card ι * logHeight D.y := by linear_combination (G g : ℝ) * hc
    _ ≤ g * G g + G g * g * logHeight D.y := by
        have h1 := mul_le_mul_of_nonneg_right hd' hG
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hι' hG) hH
        linarith
    _ = g * G g * (1 + logHeight D.y) := by ring

theorem log_height_finrank_sum_le_lem_2 (hom : ∀ c, (D.abelian_heights_le_lem_14 c).IsHomogeneous (D.deg_ne_lem c) ∧ (D.den c).IsHomogeneous (D.deg_ne_lem c))
    {G : ℕ → ℕ} {g : ℕ} (hQ : IsSumLePred28 G) (hg1 : 1 ≤ g)
    (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ Bounded2 g (D.p j k))
    (hf : ∀ i, Bounded2 g (D.f i).1 ∧ Bounded2 g (D.f i).2) (hι : card ι ≤ g) (IsPolyCoeffNatDegLePred6 : finrank ℚ F ≤ g) :
    ∑ l, logHeight₁ (D.x l) ≤ card D.T * (g * G g * (1 + logHeight D.y)) := by
  have h := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => D.log_height_le_of_finrank_lem_22 hom hQ hg1 hp hf hι IsPolyCoeffNatDegLePred6 l
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact h

theorem card_le_lem_374 {g : ℕ} (hcard : card ι + card κ + card μ + card ν ≤ g) : card D.T ≤ (g + 1) ^ 3 := by
  have hι : card ι ≤ g := by omega
  have hκ : card κ ≤ g := by omega
  have hμ : card μ ≤ g := by omega
  have hν : card ν ≤ g := by omega
  calc card D.T ≤ card (SchemesCurvesNs6 ι κ μ ν) := Fintype.card_le_of_injective (fun l : D.T => l.1) fun a b h => Subtype.ext h
    _ = card ι * card ι + (card κ * card μ * card ι + card ν) := by
        rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
    _ ≤ (g + 1) ^ 3 := by
        have h1 := Nat.mul_le_mul hι hι
        have h2 := Nat.mul_le_mul (Nat.mul_le_mul hκ hμ) hι
        nlinarith

end Data2

end Arithmetic2.MatrixLinearNs136.WittSubspaceNs420
