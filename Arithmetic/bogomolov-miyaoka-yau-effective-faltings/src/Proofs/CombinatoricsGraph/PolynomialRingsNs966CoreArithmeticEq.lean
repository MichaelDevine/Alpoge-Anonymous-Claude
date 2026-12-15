import Proofs.CombinatoricsGraph.MatrixLinearNs110ProdMem338
import Proofs.CoreArithmetic.MatrixLinearNs110MvpolyPolyEq
import Proofs.CombinatoricsGraph.MatrixLinearNs110MvpolyPolyCoeff
import Proofs.ArtinGalois.MatrixLinearNs110PolynomialRingsIff
import Proofs.WittSubspace.MatrixLinearNs110CoreArithmeticLePart2
import Proofs.WittSubspace.MatrixLinearNs110CoreArithmeticLe
import Proofs.CombinatoricsGraph.MatrixLinearNs110CombinatoricsGraphLe
import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEq
import Proofs.PolynomialRings.MatrixLinearNs110InjProdExists
import Proofs.CombinatoricsGraph.MatrixLinearNs110InjProdExists
import Proofs.PolynomialRings.MatrixLinearNs110PolynomialRingsEqPart2
import Proofs.PolynomialRings.MatrixLinearNs110CoeffNatDeg
import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticLe
import Proofs.CoreArithmetic.MatrixLinearNs110DerivProdMem
import Proofs.ArtinGalois.MatrixLinearNs110IdealNormIdeal
import Proofs.WittSubspace.MatrixLinearNs110WittSubspaceIff
import Proofs.PolynomialRings.MatrixLinearNs110PolynomialRingsIff
import Proofs.WittSubspace.MatrixLinearNs110SumLeFin
import Proofs.ArtinGalois.MatrixLinearNs110LePrimeSpectrum
import Proofs.CoreArithmetic.CurvesWittSubspaceLe
import Proofs.PolynomialRings.CurvesMvpolyPolyCard
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart58
import Proofs.WittSubspace.PolynomialRingsNs966WittSubspaceNs38

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966

open NumberField Height Module Polynomial Arithmetic2.V.EffectiveForm
open MatrixLinearNs110

namespace CombinatoricsGraphNs814

open Finset

lemma core_arithmetic_eq_lem_58 (d : ℕ) (hd : 2 ≤ d) (α : Fin d → ℂ) (x y : ℂ)
    (hl : ∀ i, x - α i * y ≠ 0) :
    ∃ a b, max ‖x‖ ‖y‖ ^ (d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ≤
      (∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ)) * (∏ i, max 1 ‖α i‖) ^ (d - 2) *
        (∏ i, ‖x - α i * y‖) * ‖(α a - α b) / ((x - α a * y) * (x - α b * y))‖ := by
  classical
  have h_ne_zero_hyp_608 : ∀ i, 0 < ‖x - α i * y‖ := fun i => norm_pos_iff.2 (hl i)
  have hM1 : ∀ i, 1 ≤ max 1 ‖α i‖ := fun i => le_max_left _ _
  have prop_fld_1538 : ∀ i, 0 < max 1 ‖α i‖ := fun i => lt_of_lt_of_le one_pos (hM1 i)
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ
    (fun i => ‖x - α i * y‖ / max 1 ‖α i‖) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (by simp; omega) a
  have hH : 0 < max ‖x‖ ‖y‖ := by
    by_contra h
    push Not at h
    have hx : x = 0 := norm_le_zero_iff.1 ((le_max_left _ _).trans h)
    have hy : y = 0 := norm_le_zero_iff.1 ((le_max_right _ _).trans h)
    exact hl a (by simp [hx, hy])
  set H := max ‖x‖ ‖y‖ with h_step_hyp_47006
  set M : Fin d → ℝ := fun i => max 1 ‖α i‖ with h_step_hyp_22732
  set l : Fin d → ℝ := fun i => ‖x - α i * y‖ with h_step_hyp_316
  have sum_ne_zero_of_abs_lem : ∀ j, ‖α a - α j‖ ≤ 2 * (M a / H * l j) := by
    intro j
    have hp := Arithmetic2.MilnorWood.MatrixLinearNs110.CoreArithmeticNs302.mvpoly_poly_eq_lem_28 x y (α a) (α j)
    have hm : l a * M j ≤ l j * M a := by
      have := ha j (Finset.mem_univ _)
      rwa [div_le_div_iff₀ (prop_fld_1538 a) (prop_fld_1538 j)] at this
    rw [show 2 * (M a / H * l j) = 2 * M a * l j / H by ring, le_div_iff₀ hH]
    simp only [h_step_hyp_22732, h_step_hyp_316, h_step_hyp_47006] at hm ⊢
    nlinarith
  let ψ : Fin d → Fin d → ℝ := fun i j =>
    if i = a then (if j = b then ‖α a - α b‖ else M a / H)
    else if j = a then (if i = b then 1 else l i) else M i
  have hF : ∀ i j, i ≠ j → ‖α i - α j‖ ≤ 2 * (ψ i j * ψ j i) := by
    intro i j hij
    by_cases hi : i = a
    · subst hi
      have hj : j ≠ i := Ne.symm hij
      by_cases h_step_hyp_15650 : j = b
      · subst h_step_hyp_15650
        simp only [ψ, ↓reduceIte, if_neg hj, mul_one]
        linarith [norm_nonneg (α i - α j)]
      · simp only [ψ, ↓reduceIte, if_neg h_step_hyp_15650, if_neg hj]
        exact sum_ne_zero_of_abs_lem j
    · by_cases hj : j = a
      · subst hj
        by_cases hib : i = b
        · subst hib
          simp only [ψ, ↓reduceIte, if_neg hi, one_mul]
          rw [norm_sub_rev]
          linarith [norm_nonneg (α j - α i)]
        · simp only [ψ, ↓reduceIte, if_neg hi, if_neg hib]
          rw [norm_sub_rev, mul_comm (l i)]
          exact sum_ne_zero_of_abs_lem i
      · simp only [ψ, if_neg hi, if_neg hj]
        have h1 := norm_sub_le (α i) (α j)
        have h2 : ‖α i‖ ≤ M i := le_max_right _ _
        have h3 : ‖α j‖ ≤ M j := le_max_right _ _
        have h4 : 1 ≤ M i := hM1 i
        have h5 : 1 ≤ M j := hM1 j
        nlinarith
  have hP := Arithmetic2.MilnorWood.MatrixLinearNs110.CoreArithmeticNs302.prod_mem_lem_64 (fun i j => ‖α i - α j‖) ψ
    (fun _ _ => norm_nonneg _) hF
  set C := ∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ) with h_step_hyp_33144
  have hC : 0 ≤ C := Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by norm_num
  have h_prod_mem_hyp_46 : ∏ j ∈ {a}ᶜ, ψ a j = ‖α a - α b‖ * (M a / H) ^ (d - 2) := by
    rw [Arithmetic2.MilnorWood.MatrixLinearNs110.CoreArithmeticNs302.prod_mem_lem_364 (ψ a) a b hb (M a / H)
      fun j _ h_step_hyp_15650 => by simp [ψ, h_step_hyp_15650]]
    simp [ψ]
  have h_ne_hyp_240 : ∀ i, i ≠ a →
      ∏ j ∈ {i}ᶜ, ψ i j = (if i = b then 1 else l i) * M i ^ (d - 2) := by
    intro i hi
    rw [Arithmetic2.MilnorWood.MatrixLinearNs110.CoreArithmeticNs302.prod_mem_lem_364 (ψ i) i a (Ne.symm hi) (M i)
      fun j hji h_ne_hyp_46 => by simp [ψ, hi, h_ne_hyp_46]]
    simp [ψ, hi]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ∏ j ∈ {i}ᶜ, ψ i j) (Finset.mem_univ a),
    h_prod_mem_hyp_46, Finset.prod_congr rfl (fun i hi => h_ne_hyp_240 i (Finset.ne_of_mem_erase hi)),
    Finset.prod_mul_distrib] at hP
  have artin_galois_exists_lem_376 : b ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨hb, Finset.mem_univ _⟩
  have hQ' : ∏ i ∈ (Finset.univ.erase a).erase b, (if i = b then (1 : ℝ) else l i) =
      ∏ i ∈ (Finset.univ.erase a).erase b, l i :=
    Finset.prod_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)
  rw [← Finset.mul_prod_erase _ (fun i => if i = b then (1 : ℝ) else l i) artin_galois_exists_lem_376, if_pos rfl,
    one_mul, hQ'] at hP
  refine ⟨a, b, ?_⟩
  set Q := ∏ i ∈ (Finset.univ.erase a).erase b, l i with hQ
  set R := ∏ i ∈ Finset.univ.erase a, M i ^ (d - 2) with hR
  have core_arithmetic_le_lem_5014 : Finset.univ.prod M ^ (d - 2) = M a ^ (d - 2) * R := by
    rw [← Finset.prod_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have eL : Finset.univ.prod l = l a * (l b * Q) := by
    rw [← Finset.mul_prod_erase Finset.univ l (Finset.mem_univ a),
      ← Finset.mul_prod_erase _ l artin_galois_exists_lem_376]
  rw [norm_div, norm_mul, core_arithmetic_le_lem_5014, eL, show ‖x - α a * y‖ = l a from rfl,
    show ‖x - α b * y‖ = l b from rfl]
  have hla : 0 < l a := h_ne_zero_hyp_608 a
  have hlb : 0 < l b := h_ne_zero_hyp_608 b
  have key : H ^ (d - 2) * (C * (‖α a - α b‖ * (M a / H) ^ (d - 2) * (Q * R))) =
      C * (M a ^ (d - 2) * R) * (l a * (l b * Q)) * (‖α a - α b‖ / (l a * l b)) := by
    have h_le_hyp_10888 : H ^ (d - 2) ≠ 0 := pow_ne_zero _ hH.ne'
    rw [div_pow]
    field_simp
  calc H ^ (d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖
      ≤ H ^ (d - 2) * (C * (‖α a - α b‖ * (M a / H) ^ (d - 2) * (Q * R))) :=
        mul_le_mul_of_nonneg_left hP (pow_nonneg hH.le _)
    _ = _ := key

lemma abelian_heights_le_lem_6 (d : ℕ) : (∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ)) ≤ convexMeasureDef_696 d := by
  have h1 : ∀ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ) ≤ 2 ^ d := by
    intro i
    rw [Finset.prod_const]
    refine pow_le_pow_right₀ (by norm_num) ?_
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
  calc (∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (2 : ℝ))
      ≤ ∏ _i : Fin d, (2 : ℝ) ^ d :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => by norm_num)
          fun i _ => h1 i
    _ = 2 ^ (d * d) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    _ ≤ 2 ^ ((d + 2) ^ 3) := by
        refine pow_le_pow_right₀ (by norm_num) ?_
        nlinarith [Nat.zero_le d]
    _ = convexMeasureDef_696 d := rfl

end CombinatoricsGraphNs814

theorem CombinatoricsGraphNs814 : IsNormProdExistsPred := by
  intro d hd α x y hl
  obtain ⟨a, b, h⟩ := CombinatoricsGraphNs814.core_arithmetic_eq_lem_58 d hd α x y hl
  refine ⟨a, b, h.trans ?_⟩
  have hP : 0 ≤ (∏ i, max 1 ‖α i‖) ^ (d - 2) :=
    pow_nonneg (Finset.prod_nonneg fun _ _ => zero_le_one.trans (le_max_left _ _)) _
  have hL : 0 ≤ ∏ i, ‖x - α i * y‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hN := norm_nonneg ((α a - α b) / ((x - α a * y) * (x - α b * y)))
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (CombinatoricsGraphNs814.abelian_heights_le_lem_6 d) hP) hL) hN

end Arithmetic2.MilnorWood.PolynomialRingsNs966
