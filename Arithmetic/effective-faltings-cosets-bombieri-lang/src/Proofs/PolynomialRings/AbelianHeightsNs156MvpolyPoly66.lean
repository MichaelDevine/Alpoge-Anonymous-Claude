module

public import Proofs.AbelianHeights.AbelianHeightsNs156FieldPolyLe

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open MvPolynomial CombinatoricsGraphPointsNs AbcStatement Arithmetic2.V.EffectiveForm

variable {F : Type} [Field F] [NumberField F]

private theorem mvpoly_poly_prop_lem_66 (g : ℕ) (e : Fin 2) :
    AbelianHeightsFieldNs4 (g + 1) (X e : MvPolynomial (Fin 2) F) := by
  refine ⟨by rw [totalDegree_X]; omega, fun m => ?_⟩
  rw [coeff_X]
  split_ifs <;> simp only [log_height_log_eq_zero_lem_2, mvpoly_poly_sum_ne_zero_lem_2] <;> positivity

private theorem polynomial_rings_prop_lem_902 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hC : IsMvpolyPolyEqPred24 G) {g d : ℕ}
    {f : CombinatoricsGraphPointsNs F d} (hf : IsPolyLePred g f) (j : ℕ) (e : Fin 2) :
    AbelianHeightsFieldNs4 (G^[j] (g + 1)) (f.mvpolyPolyMvpolyDef_16 j e) := by
  induction j generalizing e with
  | zero => exact mvpoly_poly_prop_lem_66 g e
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact hC _ F _ _ ((hf.2 e).mono ((Nat.le_succ g).trans (hG.core_arithmetic_le_lem_262 j _))) ih

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_70 {s g : ℕ} {A B : MvPolynomial (Fin 2) F} {β : F}
    (hA : AbelianHeightsFieldNs4 s A) (hB : AbelianHeightsFieldNs4 s B) (hβ : ht β ≤ g) :
    AbelianHeightsFieldNs4 (2 * s + g + 1) (A - C β * B) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (hA.1.trans (by omega)) ?_), fun m => ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact hB.1.trans (by omega)
  · rw [coeff_sub, coeff_C_mul]
    have h₁ := abelian_heights_le_lem_870 (A.coeff m) (β * B.coeff m)
    have h₂ := log_height_le_lem_132 β (B.coeff m)
    have h₃ := hA.2 m
    have h₄ := hB.2 m
    have h₅ : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    push_cast
    linarith

theorem polynomial_rings_eq_lem_2800 : IsAbelianHeightsEqPred288 := by
  intro G G' matrix_eq_zero_lem_168 hD hC g F _ _ d f β i hf hβ hi
  have hG := matrix_eq_zero_lem_168.1
  have h_step_hyp_46212 : G^[99] (G^[i] (g + 1)) ≤ G' g := by
    refine (hG.core_arithmetic_le_lem_1724 (x := fun j => G^[j] (g + 1)) ?_ ?_ fun j _ => ?_).trans (matrix_eq_zero_lem_168.2 g)
    · exact hi.trans (hG.core_arithmetic_le_lem_262 97 g)
    · have := hG.artin_galois_le_lem_3310 99 g
      simp only [Function.iterate_zero_apply]
      omega
    · simp only [Function.iterate_succ_apply']
      exact hG.core_arithmetic_le_lem_2330 (i := 1) (j := 99) (by norm_num) le_rfl
  have hsize : 2 * G^[i] (g + 1) + g + 1 ≤ G' g := by
    have h₁ : G^[i] (g + 1) + G^[i] (g + 1) ≤ G^[1] (G^[i] (g + 1)) :=
      hG.log_le_lem_14 (i := 0) le_rfl le_rfl
    have h₂ : G^[i] (g + 1) + G^[i] (g + 1) + G^[i] (g + 1) ≤ G^[2] (G^[i] (g + 1)) :=
      hG.log_le_lem_14 h₁ (hG.core_arithmetic_le_lem_262 1 _)
    have h₃ := hG.core_arithmetic_le_lem_262 i (g + 1)
    have h₄ := hG.core_arithmetic_le_lem_2330 (i := 2) (j := 99) (b := G^[i] (g + 1)) (by norm_num) le_rfl
    omega
  have hA := polynomial_rings_prop_lem_902 hG hC hf i
  refine ⟨(hD _ _ F _ (f.polynomial_rings_prop_lem_1546 β i)
    (polynomial_rings_prop_of_mvpoly_poly_lem_70 (hA 0) (hA 1) hβ)).mono hsize,
    (hD _ _ F _ (abs_eq_lem_294 f i 1) (hA 1)).mono ?_⟩
  have := hG.core_arithmetic_le_lem_262 99 (G^[i] (g + 1))
  omega

end Corollaries.AbelianHeightsNs156
