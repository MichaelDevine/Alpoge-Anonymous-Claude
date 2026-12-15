module

public import Proofs.CoreArithmetic.PlaquetteModelsMatrixLinearEqPart2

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

lemma norm_sum_exists_lem_4 (m l : ℕ) : Nonempty (BitHypercube m × BitHypercube l ≃+ BitHypercube (m + l)) :=
  ⟨(LinearEquiv.ofFinrankEq (R := F) (BitHypercube m × BitHypercube l) (BitHypercube (m + l)) (by simp)).toAddEquiv⟩

variable {k : PolynomialRingsPointsNs} {linear_recurrence_eq_lem_844 : TensorLiouvilleStruct10} {P : CombinatoricsGraphNs}
lemma core_arithmetic_lt_lem_180 (h : ConvexMeasureNs1122 k linear_recurrence_eq_lem_844 P) : (P.MatrixLinearNs718 k).Flat 1 (1 + k.e * P.I₁) P.val_fld_5096 :=
  ⟨le_rfl, by simpa [CombinatoricsGraphNs.MatrixLinearNs718] using h.hH, fun j a b => by
    have b' : j < P.i₁ k := b
    simp only [CombinatoricsGraphNs.MatrixLinearNs718]; rw [if_neg (by omega), if_pos b']⟩
lemma core_arithmetic_eq_lem_5730 (h : ConvexMeasureNs1122 k linear_recurrence_eq_lem_844 P) : (P.MatrixLinearNs718 k).Flat (P.i₁ k) (P.tensorLiouvilleDef_188 k) P.val_fld_4052 := by
  have a := h.hH; have b := h.HH
  refine ⟨by unfold CombinatoricsGraphNs.i₁; omega, ?_, fun j a b => ?_⟩
  · simp only [CombinatoricsGraphNs.MatrixLinearNs718]; split_ifs <;> omega
  · have : 1 ≤ P.i₁ k := by unfold CombinatoricsGraphNs.i₁; omega
    simp only [CombinatoricsGraphNs.MatrixLinearNs718]; rw [if_neg (by omega), if_neg (by omega), if_pos b]
lemma core_arithmetic_le_lem_6568 (r) : (P.MatrixLinearNs718 k).Flat (P.tensorLiouvilleDef_188 k + 1) r P.h := by
  have : P.i₁ k ≤ P.tensorLiouvilleDef_188 k := Nat.le_add_right ..
  refine ⟨by omega, ?_, fun j a b => ?_⟩ <;> simp only [CombinatoricsGraphNs.MatrixLinearNs718] <;> split_ifs <;> omega

lemma core_arithmetic_prop_lem_420 (h : ConvexMeasureNs1122 k linear_recurrence_eq_lem_844 P) (X : IsCoreArithmeticExistsPred204 linear_recurrence_eq_lem_844.x linear_recurrence_eq_lem_844.C linear_recurrence_eq_lem_844.C₂) (Y : CoreArithmeticNs198 linear_recurrence_eq_lem_844.e' linear_recurrence_eq_lem_844.x linear_recurrence_eq_lem_844.C linear_recurrence_eq_lem_844.C₃) (hK : 0 < linear_recurrence_eq_lem_844.K) {φ}
    (hφ : IsAbsLePred90 (linear_recurrence_eq_lem_844.x + 1) linear_recurrence_eq_lem_844.K P.C₀ P.C₀' linear_recurrence_eq_lem_844.β P.n φ) {J₁ J₂ Kv : Type} [Fintype J₁] [Fintype J₂] [Fintype Kv]
    (h1 : card J₁ ≤ card P.IsMatrixLinearExistsPred280 * card (P.tensorLiouvilleDef_178 k) + (P.π + (P.CombinatoricsGraphNs470 + (P.ArtinGaloisNs2632 * 2 + P.matrix_linear_prop_lem_860)))) (h2 : card J₂ ≤ P.W₀ + P.CoreArithmeticNs632)
    (h3 : card Kv ≤ P.tensorLiouvilleDef_56 k) (i) (hi : P.tensorLiouvilleDef_188 k + 1 ≤ i) (hr : i + (P.artin_galois_eq_lem_2998 k linear_recurrence_eq_lem_844).tensor_liouville_eq_lem ≤ P.r k linear_recurrence_eq_lem_844) :
    @Box _ _ (P.tensorLiouvilleDef_40 k linear_recurrence_eq_lem_844 φ) (P.MatrixLinearNs718 k) P.h i (P.artin_galois_eq_lem_2998 k linear_recurrence_eq_lem_844) _ (both
      (coreArithmeticDef_1132 (T := P.T) (J := J₁) (WittSubspaceNs754 := Fin P.T ⊕ Fin P.T) (Kv := BitHypercube (P.l + 1)))
      (both (coreArithmeticDef_1132 (J := J₂) (WittSubspaceNs754 := Fin P.T ⊕ Fin P.T) (Kv := Kv))
        (prodDef_78 (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.IsCoreArithmeticLePred110))) (WittSubspaceNs754 := Fin (P.IsCoreArithmeticLePred110 - 2)) (Kv := Fin 2)))) := by
  let _ := P.tensorLiouvilleDef_40 k linear_recurrence_eq_lem_844 φ
  have env : IsCoreArithmeticExistsPred48 (P.tensorLiouvilleDef_40 k linear_recurrence_eq_lem_844 φ) (P.MatrixLinearNs718 k) linear_recurrence_eq_lem_844.x linear_recurrence_eq_lem_844.C P.T P.h (P.tensorLiouvilleDef_188 k + 1) (P.r k linear_recurrence_eq_lem_844) P.v₀ linear_recurrence_eq_lem_844.K P.n :=
    ⟨core_arithmetic_le_lem_6568 _, h.core_arithmetic_le_lem_306, h.MatrixLinearNs2180, h.core_arithmetic_le_lem_2382, h.core_arithmetic_le_lem_2118, hK, _, _, _, φ, hφ, fun j a b =>
      (Val.abs_le_lem_316 a b).mono Val.tensor_liouville_eq_lem_58, h.core_arithmetic_le_lem_1870, h.core_arithmetic_le_lem_5120, h.core_arithmetic_le_lem_310, h.core_arithmetic_le_lem_4272⟩
  have e : (P.artin_galois_eq_lem_2998 k linear_recurrence_eq_lem_844).tensor_liouville_eq_lem = 3 * P.ConvexMeasureSitesNs + 0 + (3 * P.ConvexMeasureSitesNs + 0 + P.lam) := rfl
  have sp : ∀ {ι : Type} {J WittSubspaceNs754 Kv : Type} (x : BitHypercube P.T → J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F), TensorLiouvilleNs178 (coreArithmeticDef_1132 x) :=
    fun x => TensorLiouvilleNs178.propIndicator _
  have sc : ∀ x, TensorLiouvilleNs178 (prodDef_78 (T := P.T) (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.IsCoreArithmeticLePred110))) (WittSubspaceNs754 := Fin (P.IsCoreArithmeticLePred110 - 2))
    (Kv := Fin 2) x) := fun x => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => TensorLiouvilleNs178.propIndicator _
  have mvpoly_poly_eq_lem_1986 := X _ _ _ _ _ _ _ _ _ env i _ (P.T + P.T) _ P.v P.ConvexMeasureSitesNs hi (by omega) rfl h.core_arithmetic_le_lem_728 h.core_arithmetic_le_lem_3762 h.core_arithmetic_le_lem_4026 h.core_arithmetic_le_lem_2336 h.core_arithmetic_le_lem_2308
    J₁ (Fin P.T ⊕ Fin P.T) (BitHypercube (P.l + 1)) h1 (by simp) (by simp)
  have polynomial_rings_eq_lem_4406 := X _ _ _ _ _ _ _ _ _ env (i + (3 * P.ConvexMeasureSitesNs + 0)) _ (P.T + P.T) _ P.v P.ConvexMeasureSitesNs (by omega) (by omega) rfl h.core_arithmetic_le_lem_4278 h.core_arithmetic_le_lem_4502
    h.core_arithmetic_le_lem_3508 h.core_arithmetic_le_lem_2336 h.core_arithmetic_le_lem_2308 J₂ (Fin P.T ⊕ Fin P.T) Kv h2 (by simp) h3
  have polynomial_rings_eq_lem_3516 := Y _ _ _ _ _ _ _ _ _ env (i + (3 * P.ConvexMeasureSitesNs + 0) + (3 * P.ConvexMeasureSitesNs + 0)) P.W₃ P.IsCoreArithmeticLePred110 P.kt P.z P.lam P.v (by omega)
    (by omega) h.core_arithmetic_le_lem_5934 h.core_arithmetic_le_lem_1500 h.core_arithmetic_le_lem_2868 h.core_arithmetic_le_lem_4816 h.core_arithmetic_le_lem_3286 h.core_arithmetic_le_lem_2686 h.core_arithmetic_le_lem_648 h.core_arithmetic_le_lem_2076 h.core_arithmetic_le_lem_638 (Fin P.W₃) (Fin (2 ^ (2 * P.IsCoreArithmeticLePred110)))
    (Fin (P.IsCoreArithmeticLePred110 - 2)) (Fin 2) (by simp) (by simp) (by have := h.core_arithmetic_le_lem_6374; simp; omega)
  exact mvpoly_poly_eq_lem_1986.both (polynomial_rings_eq_lem_4406.both polynomial_rings_eq_lem_3516 (sp (ι := Unit)) sc ((core_arithmetic_le_lem_6568 (P.r k linear_recurrence_eq_lem_844)).core_arithmetic_prop_lem_12 (by omega) (by omega) (by
    change _ + (3 * P.ConvexMeasureSitesNs + 0 + P.lam) ≤ _; omega))) (sp (ι := Unit)) (fun x => (sp (ι := Unit) _).mul (sc _))
    ((core_arithmetic_le_lem_6568 (P.r k linear_recurrence_eq_lem_844)).core_arithmetic_prop_lem_12 hi (by omega) hr)

lemma card_le_lem_4 (h : ConvexMeasureNs1122 k linear_recurrence_eq_lem_844 P) (L : CoreArithmeticNs172 k.a k.e k.K k.n₀) (X : IsCoreArithmeticExistsPred204 linear_recurrence_eq_lem_844.x linear_recurrence_eq_lem_844.C linear_recurrence_eq_lem_844.C₂) (Y : CoreArithmeticNs198 linear_recurrence_eq_lem_844.e' linear_recurrence_eq_lem_844.x linear_recurrence_eq_lem_844.C linear_recurrence_eq_lem_844.C₃)
    (hK : 0 < linear_recurrence_eq_lem_844.K) {φ} (hφ : IsAbsLePred90 (linear_recurrence_eq_lem_844.x + 1) linear_recurrence_eq_lem_844.K P.C₀ P.C₀' linear_recurrence_eq_lem_844.β P.n φ) {V₁ : Val} {E : (P.tensorLiouvilleDef_78 k → F) → ConvexMeasureNs1494}
    (v1 : V₁.ConvexMeasureSitesNs2 P.D₁ 0 (1 + k.e * P.I₁)) (v2 : V₁.a = P.α k) (v3 : card V₁.IsPolynomialRingsExistsPred124 ≤ 2 * (k.e * P.I₁))
    (hE : @TensorLiouvilleNs122 V₁ _ (P.y₂ k) E) (ε ψ cn) (j : Fin (P.H + 1)) :
    @IsCoreArithmeticExistsPred160 (P.tensorLiouvilleDef_40 k linear_recurrence_eq_lem_844 φ) (P.MatrixLinearNs718 k) (P.tensorLiouvilleDef_52 k ε ψ cn) E P.h (1 + k.e * P.I₁ + j * P.k₁ k) (P.k₁ k) P.c
      ((P.pre k).S + (P.pre k).cm) (P.tensorLiouvilleDef_188 k + 1) (P.r k linear_recurrence_eq_lem_844) (P.p k linear_recurrence_eq_lem_844) := by
  obtain ⟨ε₂⟩ := norm_sum_exists_lem_4 P.T₂ P.l₂
  have det_deriv_eq_lem_6 : P.i₁ k + j * P.k₁ k + P.k₁ k ≤ P.tensorLiouvilleDef_188 k := by
    have := Nat.mul_le_mul_right (P.k₁ k) (show j.1 + 1 ≤ P.H + 1 from j.2)
    unfold CombinatoricsGraphNs.tensorLiouvilleDef_188; linarith
  have e1 : P.k₁ k = k.e * P.I₂ + 1 := rfl
  have e2 : P.i₁ k = 1 + k.e * P.I₁ := rfl
  obtain ⟨V₂, E', -, -, -, abelianHeightsDef_260, complexAnalyticDef_38, -, complexAnalyticDef_128⟩ := L V₁ P.D₁ (P.i₁ k + j * P.k₁ k) P.l₂ P.I₂ P.MatrixLinearNs356 P.val_fld_4370 P.core_arithmetic_eq_lem_18448
    (k.a * P.I₂ + 1) P.γ₂ P.prop_fld_1892 (v1.mono le_rfl le_rfl (by omega)) h.core_arithmetic_le_lem_4728 (v2 ▸ h.core_arithmetic_le_lem_2850) h.core_arithmetic_le_lem_3670 h.core_arithmetic_le_lem_3792 h.core_arithmetic_le_lem_5312 h.core_arithmetic_le_lem_5848 h.core_arithmetic_le_lem_5370 h.core_arithmetic_le_lem_5186 h.core_arithmetic_le_lem_2266
    h.core_arithmetic_le_lem_6098 le_rfl (lt_of_le_of_lt (by rw [tensor_liouville_eq_lem_798, v2]; gcongr) h.core_arithmetic_le_lem_1468)
  have s1 := complexAnalyticDef_128 P.T₂ _ (P.y₂ k) _ P.σ₃ ε₂ (P.tensorLiouvilleDef_78 k) ⟨P.MatrixLinearNs718 k, P.val_fld_4052, P.i₁ k + j * P.k₁ k, P.W₀ * 2 ^ P.T, P.c₂, P.σ₂⟩
    P.convexMeasureDef_660 h.core_arithmetic_le_lem_5274 h.core_arithmetic_le_lem_3478 (show P.n₂ k = _ by rw [v2]; rfl) (v2 ▸ h.core_arithmetic_le_lem_2594) h.core_arithmetic_le_lem_488 h.D1 rfl ((core_arithmetic_eq_lem_5730 h).core_arithmetic_prop_lem_12 (by omega) (by omega) (by omega))
    h.core_arithmetic_le_lem_6274 h.core_arithmetic_eq_lem_4596 h.core_arithmetic_le_lem_336 h.core_arithmetic_le_lem_4968 _ (@ProdStruct10.loc V₁ (@matrixMatrixDef_14 V₁) _ _ _ _ hE)
  clear complexAnalyticDef_128
  revert E'
  rw [v2]
  intro E' abelianHeightsDef_260 complexAnalyticDef_38 s1
  let _ := P.tensorLiouvilleDef_40 k linear_recurrence_eq_lem_844 φ
  have artinGaloisDef_132 : card (BitHypercube (P.T₂ + P.l₂) × P.tensorLiouvilleDef_78 k) = P.tensorLiouvilleDef_118 k := by simp [CombinatoricsGraphNs.tensorLiouvilleDef_118]
  have s2 := tensor_liouville_eq_lem_894 (X := BitHypercube (P.T₂ + P.l₂) × P.tensorLiouvilleDef_78 k) (f := fun x => ∏ g, E fun i => x (g, i))
    ⟨fun p => ((p.2, (ε₂.symm p.1).1), (ε₂.symm p.1).2), fun p => (ε₂ (p.1.2, p.2), p.1.1), fun p => by simp,
      fun p => by simp⟩ s1 (artinGaloisDef_132 ▸ h.abs_le_lem_1948) h.core_arithmetic_le_lem_6042 h.core_arithmetic_le_lem_2172
  have witt_subspace_eq_lem_2272 := tensor_liouville_prop_lem_178 (T := P.T) (Q := Fin P.W₀) s2 abelianHeightsDef_260 h.MatrixLinearNs2180 (by simp) h.core_arithmetic_le_lem_2844 (by simpa using h.core_arithmetic_le_lem_4686) h.core_arithmetic_le_lem_644
    (by simpa [CombinatoricsGraphNs.tensorLiouvilleDef_186] using h.core_arithmetic_le_lem_6394)
  have linearRecurrenceDef_38 : card (Fin P.W₀ × Fin (P.convexMeasureDef_660 false) ⊕ Fin P.CoreArithmeticNs632 × Fin (P.convexMeasureDef_660 true)) = P.tensorLiouvilleDef_34 := by simp [CombinatoricsGraphNs.tensorLiouvilleDef_34, CombinatoricsGraphNs.convexMeasureDef_660]
  have witt_subspace_eq_lem_3180 := tensor_liouville_prop_lem_132 (MatrixLinearNs718 := P.MatrixLinearNs718 k) (T := P.T) (W := P.W₃) (k := P.IsCoreArithmeticLePred110)
    (J := Fin P.W₀ × Fin (P.convexMeasureDef_660 false) ⊕ Fin P.CoreArithmeticNs632 × Fin (P.convexMeasureDef_660 true))
    (c := P.c + (P.schemesCurvesDef_666 k + (P.p₂ k).S) * 2 ^ P.T) complexAnalyticDef_38 h.CoreArithmeticNs646 h.d1 h.d2
    (fun i hi => (Val.abs_le_lem_316 i.zero_le (by omega)).mono Val.tensor_liouville_eq_lem_388)
    (le_trans (by gcongr; omega) h.d3) (linearRecurrenceDef_38 ▸ h.core_arithmetic_le_lem_3474) ((core_arithmetic_eq_lem_5730 h).core_arithmetic_prop_lem_12 (by omega) (by omega) (by omega)) (linearRecurrenceDef_38 ▸ h.combinatorics_graph_eq_lem_3330)
  rw [artinGaloisDef_132, Fintype.card_fin] at witt_subspace_eq_lem_2272
  rw [linearRecurrenceDef_38] at witt_subspace_eq_lem_3180
  have witt_subspace_le_lem_560 : CoreArithmeticNs228 (P.MatrixLinearNs718 k) (P.i₁ k + j * P.k₁ k) (P.c + P.schemesCurvesDef_666 k * 2 ^ P.T) (P.p₂ k + P.p₃) (prodDef_24 (J := P.IsMatrixLinearExistsPred280) E) _ :=
    ((CoreArithmeticNs228.convexMeasureDef_16 (core_arithmetic_prop_lem_1450 E)).trans ((((witt_subspace_eq_lem_2272.mono (q := P.p₂ k) h.core_arithmetic_le_lem_4148 rfl ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩).trans
      ((witt_subspace_eq_lem_3180.both fun _ => TensorLiouvilleNs178.propIndicator _).mono (q := P.p₃) (by simp [CombinatoricsGraphNs.p₂, add_mul, add_assoc]) rfl
      ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩))).mono (by simp) rfl ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩)).mono
      le_rfl (Nat.zero_add _) ⟨(Nat.zero_add _).le, (Nat.zero_add _).le, (Nat.zero_add _).le, (Nat.zero_add _).le,
      (Nat.zero_add _).le⟩
  have core_arithmetic_eq_lem_5898 : CoreArithmeticNs228 (P.MatrixLinearNs718 k) (P.i₁ k + j * P.k₁ k) P.c (P.pre k) ((P.tensorLiouvilleDef_52 k ε ψ cn).abelianHeightsDef_4 (prodDef_24 E)) _ :=
    (CoreArithmeticNs228.convexMeasureDef_16 (core_arithmetic_prop_lem_2180 (P.tensorLiouvilleDef_52 k ε ψ cn) _)).trans (witt_subspace_le_lem_560.both fun _ => TensorLiouvilleNs178.propIndicator _)
  have matrix_linear_eq_lem_9940 : (P.pre k).tensor_liouville_eq_lem = P.k₁ k := Nat.zero_add _
  have := core_arithmetic_prop_lem_1264 (h := P.h) (i₂ := P.tensorLiouvilleDef_188 k + 1) (r := P.r k linear_recurrence_eq_lem_844) core_arithmetic_eq_lem_5898 (fun x => (TensorLiouvilleNs178.propIndicator _).mul ((TensorLiouvilleNs178.propIndicator _).mul
    (TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => TensorLiouvilleNs178.propIndicator _))) (by omega) fun i a b =>
    core_arithmetic_prop_lem_420 h X Y hK hφ (by simp) (by simp) (by rw [Fintype.card_sum, Fintype.card_fin, artinGaloisDef_132]; rfl) i a b
  rwa [matrix_linear_eq_lem_9940] at this

end
end PlacedTensorLiouville.PlaquetteModels
