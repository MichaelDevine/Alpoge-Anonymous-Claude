module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs228Part2
import Proofs.CoreArithmetic.PlaquetteModelsAbs28Part2
import Proofs.CoreArithmetic.PlaquetteModelsVarsValidWittAuxiliaryPart2
import Proofs.TensorLiouville.TensorLiouvilleNs100TensorLiouvilleStruct26Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open CoreArithmeticNs214

def IsTensorLiouvillePropPred12 (P : CoreArithmeticStruct58) (k σ₁ nR : ℕ) (normSumDef_16 sz : Bool → ℕ) {X coreArithmeticDef_382 : Type} [Fintype X] [Fintype coreArithmeticDef_382]
    (E : (coreArithmeticDef_382 → F) → ConvexMeasureNs1494) (f : (X → F) → ConvexMeasureNs1494) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (convexMeasureDef_462 : R → Option (ℕ × Bool)) (V : (R → F) → (X → F) → ConvexMeasureNs1494),
    CoreArithmeticLawsNs P k f convexMeasureDef_462 V ∧
    card R ≤ nR ∧ ∀ matrix_linear_mem_of_mvpoly_poly_lem_134, ∃ PolynomialRingsNs748 : ((R ⊕ X) ⊕ Fin (normSumDef_16 matrix_linear_mem_of_mvpoly_poly_lem_134) × coreArithmeticDef_382 → F) → ConvexMeasureNs1494,
      IsTensorLiouvilleEqPred58 (sz matrix_linear_mem_of_mvpoly_poly_lem_134) PolynomialRingsNs748 ∧ (∀ x, TensorLiouvilleNs178 (PolynomialRingsNs748 x)) ∧
      ∀ κ, matrix_linear_mem_of_mvpoly_poly_lem_134 = true ∨ CoreArithmeticNs3170 σ₁ convexMeasureDef_462 κ → ∀ x,
        V κ x = ∑ w, PolynomialRingsNs748 (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)

theorem tensor_liouville_eq_lem_894 {P : CoreArithmeticStruct58} {k σ₁ nR matrix_linear_mem_lem_2576 G q₀ u l Λ : ℕ} {convexMeasureDef_660 : Bool → ℕ} {X MatrixLinearNs1324 CoreArithmeticNs428 PolynomialRingsNs1906 : Type}
    [Fintype X] [Fintype MatrixLinearNs1324] [Fintype CoreArithmeticNs428] [Fintype PolynomialRingsNs1906] (e : X ≃ MatrixLinearNs1324 × BitHypercube l)
    {E : (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l → F) → ConvexMeasureNs1494} {f : (X → F) → ConvexMeasureNs1494}
    (h : CombinatoricsGraphNs2 P k σ₁ nR matrix_linear_mem_lem_2576 G q₀ u convexMeasureDef_660 E fun w => f fun i => w (e i).1 (e i).2)
    (h1 : ∀ b, 2 * (convexMeasureDef_660 b * (u + card (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l)) + card X + 1) ≤ 2 ^ Λ)
    (h2 : nR < 2 ^ Λ) (h3 : q₀ ≤ 2 ^ Λ) :
    IsTensorLiouvillePropPred12 P k σ₁ nR convexMeasureDef_660 (fun b => 2 * convexMeasureDef_660 b * u * (q₀ + 3 * Λ) ^ 1020 + nR +
      10 ^ 6 * (convexMeasureDef_660 b * card (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l) + card X + 1) * (Λ + l + 1) ^ 3) E f := by
  obtain ⟨R, coreArithmeticDef_830, _, _, convexMeasureDef_462, V, hV, hR, h_step_hyp_8726, hS⟩ := h
  let ε : (X → F) ≃ (MatrixLinearNs1324 → ArtinGaloisJoinNs l) := (e.arrowCongr (Equiv.refl F)).trans (Equiv.curry _ _ _)
  have hX : card X = card (MatrixLinearNs1324 × BitHypercube l) := Fintype.card_congr e
  have h_step_hyp_54720 : card MatrixLinearNs1324 ≤ card X := by
    rw [hX, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  refine ⟨R, inferInstance, convexMeasureDef_462, fun κ x => V κ (ε x), ?_, hR, fun matrix_linear_mem_of_mvpoly_poly_lem_134 => ?_⟩
  · convert hV.absDef_28 ε using 1
    funext x
    simp [ε]
  have hb := h1 matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨artinGaloisDef_1328, hL⟩ := core_arithmetic_eq_zero_lem_402 (A := MatrixLinearNs1324) (K := Fin Λ) (by simp only [Fintype.card_fin]; omega)
  obtain ⟨mvpolyPolyDef_574, hw⟩ := core_arithmetic_eq_zero_lem_402 (A := coreArithmeticDef_830) (K := Fin Λ) (by simpa using h_step_hyp_8726.trans_lt h2)
  obtain ⟨artin_galois_le_lem_820, tg, hF, -, h_step_hyp_2238⟩ := hS matrix_linear_mem_of_mvpoly_poly_lem_134 (Fin (convexMeasureDef_660 matrix_linear_mem_of_mvpoly_poly_lem_134)) (Fin Λ) (Fin Λ) artinGaloisDef_1328 mvpolyPolyDef_574
    (convexMeasureDef_660 matrix_linear_mem_of_mvpoly_poly_lem_134 * u) (q₀ + 3 * Λ) Λ hL hw (by simp) (by simp) (by simp only [Fintype.card_fin]; omega)
    (by linarith [Nat.zero_le (convexMeasureDef_660 matrix_linear_mem_of_mvpoly_poly_lem_134 * card (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l))]) h3
  have hI : card (CoreArithmeticNs1576.MatrixLinearBaseNs (Fin (convexMeasureDef_660 matrix_linear_mem_of_mvpoly_poly_lem_134) × PolynomialRingsNs1906) MatrixLinearNs1324 l) ≤ 2 ^ Λ := by
    refine (CoreArithmeticNs1576.core_arithmetic_le_lem_870 (MatrixLinearNs1324 := MatrixLinearNs1324) (coreArithmeticDef_770 := Fin (convexMeasureDef_660 matrix_linear_mem_of_mvpoly_poly_lem_134)) (CoreArithmeticNs428 := CoreArithmeticNs428) (PolynomialRingsNs1906 := PolynomialRingsNs1906)
      (l := l)).trans ?_
    rw [Fintype.card_fin, ← hX]
    linarith [Nat.zero_le (convexMeasureDef_660 matrix_linear_mem_of_mvpoly_poly_lem_134 * u)]
  have hA : convexMeasureDef_660 matrix_linear_mem_of_mvpoly_poly_lem_134 * u * (q₀ + 3 * Λ) ^ 1020 ≤ 2 * convexMeasureDef_660 matrix_linear_mem_of_mvpoly_poly_lem_134 * u * (q₀ + 3 * Λ) ^ 1020 := by
    rw [mul_assoc 2, mul_assoc 2]
    exact Nat.le_mul_of_pos_left _ two_pos
  let := Val.witt_subspace_exists_lem_2
  refine ⟨_, tensor_liouville_eq_lem_548 (CoreArithmeticNs1576.core_arithmetic_eq_lem_23790 e hL hw hF hI) ?_, fun x => TensorLiouvilleNs178.propIndicator _, fun κ hκ x => ?_⟩
  · refine (Nat.add_le_add_right hA _).trans ?_
    rw [Fintype.card_fin, ← hX]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  · exact CoreArithmeticNs1576.sum_prod_eq_lem_160 (h_step_hyp_2238 κ hκ) (ε x)

theorem tensor_liouville_prop_lem_178 [Val] {P : CoreArithmeticStruct58} {k σ₁ nR T CoreArithmeticNs632 x : ℕ} {normSumDef_16 sz : Bool → ℕ} {X coreArithmeticDef_382 Q : Type}
    [Fintype X] [Fintype coreArithmeticDef_382] [Fintype Q] {E : (coreArithmeticDef_382 → F) → ConvexMeasureNs1494} {f : (X → F) → ConvexMeasureNs1494}
    (h : IsTensorLiouvillePropPred12 P k σ₁ nR normSumDef_16 sz E f) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (CoreArithmeticNs632 * 2 ^ T))
    (h3 : (card Q + CoreArithmeticNs632 + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    CoreArithmeticNs228 P.MatrixLinearNs718 P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + normSumDef_16 false * card coreArithmeticDef_382 + nR + (k + 1) * T) +
            CoreArithmeticNs632 * (sz true + normSumDef_16 true * card coreArithmeticDef_382 + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4,
            x * T ^ 2,
            card Q * (nR + normSumDef_16 false * card coreArithmeticDef_382 + 3 * T) + CoreArithmeticNs632 * (nR + card X + normSumDef_16 true * card coreArithmeticDef_382 + 3 * T)⟩
      (prodDef_24 (T := T) (J := Q) f)
      (both (coreArithmeticDef_1132 (J := Q ⊕ Fin CoreArithmeticNs632) (WittSubspaceNs754 := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (prodDef_24 (J := Q × Fin (normSumDef_16 false) ⊕ Fin CoreArithmeticNs632 × Fin (normSumDef_16 true)) E)) := by
  obtain ⟨R, _, convexMeasureDef_462, V, hV, hR, h⟩ := h
  obtain ⟨R₀, n₀, s₀, v₀⟩ := h false
  obtain ⟨R₁, n₁, s₁, v₁⟩ := h true
  obtain ⟨e⟩ : Nonempty (R ↪ Fin nR) := Function.Embedding.nonempty_of_card_le (by simpa using hR)
  have hQ := Nat.mul_le_mul_left (card Q) hR
  have hB := Nat.mul_le_mul_left CoreArithmeticNs632 hR
  have IsCoreArithmeticLtPred24 : card (BitHypercube T × Fin CoreArithmeticNs632) = CoreArithmeticNs632 * 2 ^ T := by simp [mul_comm]
  have hW : CoreArithmeticNs632 ≤ 2 ^ T := by
    have := Nat.le_mul_of_pos_right CoreArithmeticNs632 (pow_pos (by omega : 0 < T) 5)
    nlinarith [Nat.zero_le (card Q * T ^ 5)]
  open CoreArithmeticNs1944 in
  refine ⟨IsValidWittAuxiliaryPolynomial Q (Fin CoreArithmeticNs632) R X (Fin T ⊕ Fin T) (Fin (normSumDef_16 false)) (Fin (normSumDef_16 true)) coreArithmeticDef_382, inferInstance,
    coreArithmeticDef_8 (tensorLiouvilleDef_16 finSumFinEquiv) convexMeasureDef_462 P.σ σ₁ R₀ R₁, core_arithmetic_eq_zero_lem_8 e, ?_,
    (core_arithmetic_prop_lem_1660 hV.1 finSumFinEquiv n₀ n₁ hT rfl (hQ.trans h5) (by simpa using h3) h4).mono ?_ le_rfl
      fun _ _ => rfl,
    fun z => ⟨by simpa using (core_arithmetic_prop_lem_2358 s₀ s₁ z).abs_le_lem_2132, (core_arithmetic_prop_lem_2358 s₀ s₁ z).tensor_liouville_eq_lem⟩,
    abs_eq_lem_520 e, fun h => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (card Q) (by omega : 2 ≤ T),
      Nat.mul_le_mul_left CoreArithmeticNs632 (by omega : 2 ≤ T)]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have a1 : 2 * k * (T + 1) ^ 2 ≤ 10 * ((k + 1) * T ^ 2) := by
      nlinarith [Nat.mul_le_mul_left k (by nlinarith : (T + 1) ^ 2 ≤ 4 * T ^ 2)]
    have a2 : card Q * ((k + 1) * (T + 1 + 1)) ≤ card Q * (2 * ((k + 1) * T)) :=
      Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left (k + 1) (by omega : 2 ≤ T)])
    generalize (k + 1) * (T + 1 + 1) = a, (k + 1) * T = b, (k + 1) * T ^ 2 = c,
      2 * k * (T + 1) ^ 2 = d,
      normSumDef_16 false * card coreArithmeticDef_382 = u, normSumDef_16 true * card coreArithmeticDef_382 = v at *
    simp only [mul_add, mul_left_comm (card Q), mul_left_comm CoreArithmeticNs632, mul_assoc 2] at *
    omega
  · refine (hV.rw (h := h) (c := P.c) (m := 0) (Y := Unit) (Q := BitHypercube T × Q)
      (by simpa [mul_comm] using h1)
      (fun (_ : BitHypercube T → Q × X → F) (_ _ : Unit) _ => 1) (fun z _ _ _ q i => z q.1 (q.2, i))
      (fun _ _ _ _ => TensorLiouvilleNs178.mvpoly_poly_eq_lem.tensor_liouville_eq_lem) (by simp) le_rfl).congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp [prodDef_24, Fintype.prod_prod_type]
    · open CoreArithmeticNs1944 in
      rw [core_arithmetic_prop_of_sum_lem_118 hV.1 (IsCoreArithmeticLtPred24 ▸ h2)
        (abs_lt_lem_328 _ (by rw [IsCoreArithmeticLtPred24, pow_add]; exact Nat.mul_le_mul_right _ hW)) e h0
        (fun κ a => v₀ κ (.inr a)) fun κ => v₁ κ (.inl rfl)]
      simp

def TensorLiouvilleStruct2 (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (matrixDef_726 v : ℤ) - 2 ^ d)

theorem tensor_liouville_prop_lem_132 [V : Val] {MatrixLinearNs718 : Frame} {T i c h D₁ m d k W : ℕ} {J coreArithmeticDef_382 : Type} [Fintype J] [Fintype coreArithmeticDef_382]
    {E : (coreArithmeticDef_382 → F) → ConvexMeasureNs1494}
    (hE : ∀ x, norm_integral_eq_of_measurable_lem D₁ (E x) ≤ 2 ^ m ∧ WittSubspaceNs1200 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ MatrixLinearNs718.D)
    (hV : ∀ j ≤ i, V.ConvexMeasureNs74 j (TensorLiouvilleStruct2 d)) (h3 : card coreArithmeticDef_382 + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k))
    (hF : MatrixLinearNs718.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + MatrixLinearNs718.s ≤ h) :
    CoreArithmeticNs228 MatrixLinearNs718 i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (prodDef_24 (T := T) (J := J) E)
      (prodDef_78 (Q := Fin W) (J := Fin (2 ^ (2 * k))) (WittSubspaceNs754 := Fin (k - 2)) (Kv := Fin 2)) := by
  exact TensorLiouvilleNs100.pre hE h0 h1 h2 hV h3 h4 hF hc

end
end PlacedTensorLiouville.PlaquetteModels
