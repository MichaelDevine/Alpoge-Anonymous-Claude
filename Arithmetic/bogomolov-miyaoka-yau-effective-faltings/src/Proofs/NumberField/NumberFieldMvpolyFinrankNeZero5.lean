import Proofs.MvPolynomial.MvpolyAeval4
import Proofs.NumberField.NumberFieldFinrankSumLe

noncomputable section

namespace aux_sym_5167.AuxNs436.AuxNs2523

open MvPolynomial aux_sym_5167.V.aux_sym_7037 NumberField Height Module aux_sym_4157
open Fintype (card)

namespace AuxStruct29

variable {ι κ μ ν F : Type} [Field F] [NumberField F] (D : AuxStruct29 ι κ μ ν F)
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem aeval_ne_zero_lem_4 (hom : ∀ c, (D.aux_sym_373 c).IsHomogeneous (D.aux_sym_377 c) ∧ (D.den c).IsHomogeneous (D.aux_sym_377 c)) (l : D.T) :
    aeval D.t (D.den l.1) * D.x l = aeval D.t (D.aux_sym_373 l.1) ∧ aeval D.t (D.den l.1) ≠ 0 := by
  obtain ⟨hN, hD⟩ := hom l.1
  have hx := D.aeval_eq_lem_58 l
  rw [D.aeval_eq_of_mvpoly_lem_134 hD, D.aeval_eq_of_mvpoly_lem_134 hN] at hx
  have hc : D.y D.b₀ ^ D.aux_sym_377 l.1 ≠ 0 := pow_ne_zero _ D.hb₀
  refine ⟨mul_left_cancel₀ hc (by linear_combination hx), fun h => l.2.2 ?_⟩
  rw [D.aeval_eq_of_mvpoly_lem_134 hD, h, mul_zero]

theorem le_of_finrank_card_lem (hom : ∀ c, (D.aux_sym_373 c).IsHomogeneous (D.aux_sym_377 c) ∧ (D.den c).IsHomogeneous (D.aux_sym_377 c))
    {G : ℕ → ℕ} {g : ℕ} (hQ : numberFieldSumDef_3 G) (hg1 : 1 ≤ g)
    (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ aux_sym_388 g (D.p j k))
    (hf : ∀ i, aux_sym_388 g (D.f i).1 ∧ aux_sym_388 g (D.f i).2) (hι : card ι ≤ g) (aux_sym_8921 : finrank ℚ F ≤ g)
    (l : D.T) : logHeight₁ (D.x l) ≤ g * G g * (1 + logHeight D.y) := by
  obtain ⟨hxt, h_step_21322⟩ := D.aeval_ne_zero_lem_4 hom l
  have hb := D.aux_lem_4600 hg1 hp hf l.1 (D.aux_ne_zero_lem_25 l)
  have hq := hQ g F ι D.t (D.x l) ⟨_, _, hb.1, hb.2, h_step_21322, hxt⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have aux_sym_6653 : (finrank ℚ F : ℝ) ≠ 0 := hd.ne'
  have aux_sym_7163 : ∀ a, ht (D.t a) ≤ logHeight D.y / finrank ℚ F := fun a => by
    have h := aux_le_lem_9068 D.y a D.b₀
    rw [← D.aux_eq_lem_12244, finrank_eq_lem_51] at h
    rw [le_div_iff₀ hd]
    linarith
  have hsum : ∑ a, ht (D.t a) ≤ card ι * (logHeight D.y / finrank ℚ F) := by
    have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => aux_sym_7163 a
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact h
  have hG : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hH : 0 ≤ logHeight D.y := logHeight_nonneg _
  have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
  have hd' : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast aux_sym_8921
  have hc : (card ι : ℝ) * (logHeight D.y / finrank ℚ F) * finrank ℚ F = card ι * logHeight D.y := by
    rw [mul_assoc, div_mul_cancel₀ _ aux_sym_6653]
  rw [finrank_eq_lem_51]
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

theorem sum_le_lem_283 (hom : ∀ c, (D.aux_sym_373 c).IsHomogeneous (D.aux_sym_377 c) ∧ (D.den c).IsHomogeneous (D.aux_sym_377 c))
    {G : ℕ → ℕ} {g : ℕ} (hQ : numberFieldSumDef_3 G) (hg1 : 1 ≤ g)
    (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ aux_sym_388 g (D.p j k))
    (hf : ∀ i, aux_sym_388 g (D.f i).1 ∧ aux_sym_388 g (D.f i).2) (hι : card ι ≤ g) (aux_sym_8921 : finrank ℚ F ≤ g) :
    ∑ l, logHeight₁ (D.x l) ≤ card D.T * (g * G g * (1 + logHeight D.y)) := by
  have h := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => D.le_of_finrank_card_lem hom hQ hg1 hp hf hι aux_sym_8921 l
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact h

theorem card_le_lem_142 {g : ℕ} (hcard : card ι + card κ + card μ + card ν ≤ g) : card D.T ≤ (g + 1) ^ 3 := by
  have hι : card ι ≤ g := by omega
  have hκ : card κ ≤ g := by omega
  have hμ : card μ ≤ g := by omega
  have hν : card ν ≤ g := by omega
  calc card D.T ≤ card (AuxStruct9 ι κ μ ν) := Fintype.card_le_of_injective (fun l : D.T => l.1) fun a b h => Subtype.ext h
    _ = card ι * card ι + (card κ * card μ * card ι + card ν) := by
        rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
    _ ≤ (g + 1) ^ 3 := by
        have h1 := Nat.mul_le_mul hι hι
        have h2 := Nat.mul_le_mul (Nat.mul_le_mul hκ hμ) hι
        nlinarith

end AuxStruct29

end aux_sym_5167.AuxNs436.AuxNs2523
