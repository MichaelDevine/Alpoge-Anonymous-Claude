module
public import Proofs.CoreArithmetic.PlaquetteModelsMatrixLinearEqPart4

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
  ⟨(LinearEquiv.ofFinrankEq (R := ZMod 2) _ _ (by simp)).toAddEquiv⟩

variable {k : PolynomialRingsPointsNs} {linear_recurrence_eq_lem_844 : TensorLiouvilleStruct10} {P : CombinatoricsGraphNs}

private lemma core_arithmetic_eq_zero_lem_96 (j : ℕ) : (P.MatrixLinearNs718 k).H j =
    if j = 0 then P.h else if j < P.i₁ k then P.val_fld_5096 else if j < P.tensorLiouvilleDef_188 k then P.val_fld_4052 else P.h := rfl
private lemma core_arithmetic_le_lem_4140 : 1 ≤ P.i₁ k := by unfold CombinatoricsGraphNs.i₁; omega
private lemma core_arithmetic_le_lem_5936 : P.i₁ k ≤ P.tensorLiouvilleDef_188 k := by unfold CombinatoricsGraphNs.tensorLiouvilleDef_188; omega

lemma core_arithmetic_lt_lem_180 (h : ConvexMeasureNs1122 k linear_recurrence_eq_lem_844 P) : (P.MatrixLinearNs718 k).Flat 1 (1 + k.e * P.I₁) P.val_fld_5096 :=
  ⟨le_rfl, by rw [core_arithmetic_eq_zero_lem_96, ite_eq_left rfl]; exact h.hH, fun j hj hj' => by
    rw [core_arithmetic_eq_zero_lem_96, ite_eq_right (by omega), ite_eq_left (show j < P.i₁ k from hj')]⟩
lemma core_arithmetic_eq_lem_5730 (h : ConvexMeasureNs1122 k linear_recurrence_eq_lem_844 P) : (P.MatrixLinearNs718 k).Flat (P.i₁ k) (P.tensorLiouvilleDef_188 k) P.val_fld_4052 := by
  have := core_arithmetic_le_lem_4140 (k := k) (P := P)
  refine ⟨this, ?_, fun j hj hj' => ?_⟩
  · rcases Nat.eq_zero_or_pos (P.i₁ k - 1) with h0 | h0
    · rw [core_arithmetic_eq_zero_lem_96, ite_eq_left h0]; exact h.hH.trans h.HH
    · rw [core_arithmetic_eq_zero_lem_96, ite_eq_right (by omega), ite_eq_left (by omega)]; exact h.HH
  · rw [core_arithmetic_eq_zero_lem_96, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj']
lemma core_arithmetic_le_lem_6568 (r) : (P.MatrixLinearNs718 k).Flat (P.tensorLiouvilleDef_188 k + 1) r P.h := by
  have := core_arithmetic_le_lem_4140 (k := k) (P := P); have := core_arithmetic_le_lem_5936 (k := k) (P := P)
  refine ⟨by omega, le_of_eq ?_, fun j hj hj' => ?_⟩ <;>
    rw [core_arithmetic_eq_zero_lem_96, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma CoreArithmeticNs3738.core_arithmetic_eq_lem_19264 (p : CoreArithmeticNs3738) : p.Le p := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
private lemma CoreArithmeticNs3738.core_arithmetic_eq_lem_5322 (p : CoreArithmeticNs3738) : CoreArithmeticNs3738.Le (⟨0, 0, 0, 0, 0⟩ + p) p :=
  ⟨(zero_add _).le, (zero_add _).le, (zero_add _).le, (zero_add _).le, (zero_add _).le⟩
private lemma CoreArithmeticNs3738.core_arithmetic_le_lem_470 (p : CoreArithmeticNs3738) : (⟨0, 0, 0, 0, 0⟩ + p : CoreArithmeticNs3738).tensor_liouville_eq_lem = p.tensor_liouville_eq_lem := zero_add _

lemma core_arithmetic_prop_lem_420 (h : ConvexMeasureNs1122 k linear_recurrence_eq_lem_844 P) (X : IsCoreArithmeticExistsPred204 linear_recurrence_eq_lem_844.x linear_recurrence_eq_lem_844.C linear_recurrence_eq_lem_844.C₂) (Y : CoreArithmeticNs198 linear_recurrence_eq_lem_844.e' linear_recurrence_eq_lem_844.x linear_recurrence_eq_lem_844.C linear_recurrence_eq_lem_844.C₃) (hK : 0 < linear_recurrence_eq_lem_844.K) {φ}
    (hφ : IsAbsLePred90 (linear_recurrence_eq_lem_844.x + 1) linear_recurrence_eq_lem_844.K P.C₀ P.C₀' linear_recurrence_eq_lem_844.β P.n φ) {J₁ J₂ Kv : Type} [Fintype J₁] [Fintype J₂] [Fintype Kv]
    (h1 : card J₁ ≤ card P.IsMatrixLinearExistsPred280 * card (P.tensorLiouvilleDef_178 k) + (P.π + (P.CombinatoricsGraphNs470 + (P.ArtinGaloisNs2632 * 2 + P.matrix_linear_prop_lem_860)))) (h2 : card J₂ ≤ P.W₀ + P.CoreArithmeticNs632)
    (h3 : card Kv ≤ P.tensorLiouvilleDef_56 k) (i) (hi : P.tensorLiouvilleDef_188 k + 1 ≤ i) (hr : i + (P.artin_galois_eq_lem_2998 k linear_recurrence_eq_lem_844).tensor_liouville_eq_lem ≤ P.r k linear_recurrence_eq_lem_844) :
    @Box _ _ (P.tensorLiouvilleDef_40 k linear_recurrence_eq_lem_844 φ) (P.MatrixLinearNs718 k) P.h i (P.artin_galois_eq_lem_2998 k linear_recurrence_eq_lem_844) _ (both
      (coreArithmeticDef_1132 (T := P.T) (J := J₁) (WittSubspaceNs754 := Fin P.T ⊕ Fin P.T) (Kv := BitHypercube (P.l + 1)))
      (both (coreArithmeticDef_1132 (J := J₂) (WittSubspaceNs754 := Fin P.T ⊕ Fin P.T) (Kv := Kv))
        (prodDef_78 (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.IsCoreArithmeticLePred110))) (WittSubspaceNs754 := Fin (P.IsCoreArithmeticLePred110 - 2)) (Kv := Fin 2)))) := by
  let _ : Val := P.tensorLiouvilleDef_40 k linear_recurrence_eq_lem_844 φ
  have env : IsCoreArithmeticExistsPred48 (P.tensorLiouvilleDef_40 k linear_recurrence_eq_lem_844 φ) (P.MatrixLinearNs718 k) linear_recurrence_eq_lem_844.x linear_recurrence_eq_lem_844.C P.T P.h (P.tensorLiouvilleDef_188 k + 1) (P.r k linear_recurrence_eq_lem_844) P.v₀ linear_recurrence_eq_lem_844.K P.n :=
    ⟨core_arithmetic_le_lem_6568 _, h.core_arithmetic_le_lem_306, h.MatrixLinearNs2180, h.core_arithmetic_le_lem_2382, h.core_arithmetic_le_lem_2118, hK, P.C₀, P.C₀', linear_recurrence_eq_lem_844.β, φ, hφ,
      fun j h1 h2 => (Val.abs_le_lem_316 h1 h2).mono Val.tensor_liouville_eq_lem_58, h.core_arithmetic_le_lem_1870, h.core_arithmetic_le_lem_5120, h.core_arithmetic_le_lem_310, h.core_arithmetic_le_lem_4272⟩
  have e0 : (P.coreArithmeticDef_2134 linear_recurrence_eq_lem_844 (2 ^ (P.l + 1))).tensor_liouville_eq_lem = 3 * P.ConvexMeasureSitesNs := rfl
  have e1 : (P.coreArithmeticDef_2134 linear_recurrence_eq_lem_844 (P.tensorLiouvilleDef_56 k)).tensor_liouville_eq_lem = 3 * P.ConvexMeasureSitesNs := rfl
  have matrix_linear_eq_lem_662 : (P.IsCoreArithmeticLtPred24 linear_recurrence_eq_lem_844).tensor_liouville_eq_lem = P.lam := rfl
  have e2 : (P.coreArithmeticDef_2134 linear_recurrence_eq_lem_844 (P.tensorLiouvilleDef_56 k) + P.IsCoreArithmeticLtPred24 linear_recurrence_eq_lem_844).tensor_liouville_eq_lem = 3 * P.ConvexMeasureSitesNs + P.lam := rfl
  have matrix_linear_eq_lem_9940 : (P.artin_galois_eq_lem_2998 k linear_recurrence_eq_lem_844).tensor_liouville_eq_lem = 3 * P.ConvexMeasureSitesNs + (3 * P.ConvexMeasureSitesNs + P.lam) := rfl
  have hF := core_arithmetic_le_lem_6568 (k := k) (P := P) (P.r k linear_recurrence_eq_lem_844)
  have WittSubspaceNs1172 := X _ _ _ _ _ _ _ _ _ env i _ (P.T + P.T) (2 ^ (P.l + 1)) P.v P.ConvexMeasureSitesNs hi (by omega) rfl h.core_arithmetic_le_lem_728 h.core_arithmetic_le_lem_3762 h.core_arithmetic_le_lem_4026 h.core_arithmetic_le_lem_2336
    h.core_arithmetic_le_lem_2308 J₁ (Fin P.T ⊕ Fin P.T) (BitHypercube (P.l + 1)) h1 (by simp) (by simp)
  have SchemesCurvesNs650 := X _ _ _ _ _ _ _ _ _ env (i + (3 * P.ConvexMeasureSitesNs + 0)) (P.W₀ + P.CoreArithmeticNs632) (P.T + P.T) (P.tensorLiouvilleDef_56 k) P.v P.ConvexMeasureSitesNs (by omega)
    (by omega) rfl h.core_arithmetic_le_lem_4278 h.core_arithmetic_le_lem_4502 h.core_arithmetic_le_lem_3508 h.core_arithmetic_le_lem_2336 h.core_arithmetic_le_lem_2308 J₂ (Fin P.T ⊕ Fin P.T) Kv h2 (by simp) h3
  have CoreArithmeticNs626 := Y _ _ _ _ _ _ _ _ _ env (i + (3 * P.ConvexMeasureSitesNs + 0) + (3 * P.ConvexMeasureSitesNs + 0)) P.W₃ P.IsCoreArithmeticLePred110 P.kt P.z P.lam P.v (by omega)
    (by omega) h.core_arithmetic_le_lem_5934 h.core_arithmetic_le_lem_1500 h.core_arithmetic_le_lem_2868 h.core_arithmetic_le_lem_4816 h.core_arithmetic_le_lem_3286 h.core_arithmetic_le_lem_2686 h.core_arithmetic_le_lem_648 h.core_arithmetic_le_lem_2076 h.core_arithmetic_le_lem_638 (Fin P.W₃) (Fin (2 ^ (2 * P.IsCoreArithmeticLePred110)))
    (Fin (P.IsCoreArithmeticLePred110 - 2)) (Fin 2) (by simp) (by simp) (by have := h.core_arithmetic_le_lem_6374; simp; omega)
  have core_arithmetic_eq_lem_17984 : ∀ {J WittSubspaceNs754 Kv : Type} (x : BitHypercube P.T → J × ((Bool ⊕ WittSubspaceNs754) ⊕ Kv) → F), TensorLiouvilleNs178 (coreArithmeticDef_1132 x) := fun _ => TensorLiouvilleNs178.propIndicator _
  have IsCoreArithmeticEqPred2394 : ∀ x, TensorLiouvilleNs178 (prodDef_78 (T := P.T) (Q := Fin P.W₃) (J := Fin (2 ^ (2 * P.IsCoreArithmeticLePred110))) (WittSubspaceNs754 := Fin (P.IsCoreArithmeticLePred110 - 2))
    (Kv := Fin 2) x) := fun _ => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => TensorLiouvilleNs178.propIndicator _
  exact Box.both WittSubspaceNs1172 (Box.both SchemesCurvesNs650 CoreArithmeticNs626 core_arithmetic_eq_lem_17984 IsCoreArithmeticEqPred2394 (hF.core_arithmetic_prop_lem_12 (by omega) (by omega) (by omega))) core_arithmetic_eq_lem_17984
    (fun x => (core_arithmetic_eq_lem_17984 _).mul (IsCoreArithmeticEqPred2394 _)) (hF.core_arithmetic_prop_lem_12 hi (by omega) (by omega))

lemma card_le_lem_4 (h : ConvexMeasureNs1122 k linear_recurrence_eq_lem_844 P) (L : CoreArithmeticNs172 k.a k.e k.K k.n₀) (X : IsCoreArithmeticExistsPred204 linear_recurrence_eq_lem_844.x linear_recurrence_eq_lem_844.C linear_recurrence_eq_lem_844.C₂) (Y : CoreArithmeticNs198 linear_recurrence_eq_lem_844.e' linear_recurrence_eq_lem_844.x linear_recurrence_eq_lem_844.C linear_recurrence_eq_lem_844.C₃)
    (hK : 0 < linear_recurrence_eq_lem_844.K) {φ} (hφ : IsAbsLePred90 (linear_recurrence_eq_lem_844.x + 1) linear_recurrence_eq_lem_844.K P.C₀ P.C₀' linear_recurrence_eq_lem_844.β P.n φ) {V₁ : Val} {E : (P.tensorLiouvilleDef_78 k → F) → ConvexMeasureNs1494}
    (v1 : V₁.ConvexMeasureSitesNs2 P.D₁ 0 (1 + k.e * P.I₁)) (v2 : V₁.a = P.α k) (v3 : card V₁.IsPolynomialRingsExistsPred124 ≤ 2 * (k.e * P.I₁))
    (hE : @TensorLiouvilleNs122 V₁ _ (P.y₂ k) E) (ε ψ cn) (j : Fin (P.H + 1)) :
    @IsCoreArithmeticExistsPred160 (P.tensorLiouvilleDef_40 k linear_recurrence_eq_lem_844 φ) (P.MatrixLinearNs718 k) (P.tensorLiouvilleDef_52 k ε ψ cn) E P.h (1 + k.e * P.I₁ + j * P.k₁ k) (P.k₁ k) P.c
      ((P.pre k).S + (P.pre k).cm) (P.tensorLiouvilleDef_188 k + 1) (P.r k linear_recurrence_eq_lem_844) (P.p k linear_recurrence_eq_lem_844) := by
  have hj : (j : ℕ) * P.k₁ k + P.k₁ k ≤ (P.H + 1) * P.k₁ k := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.isLt
  have h_eq_hyp_5872 : 1 + k.e * P.I₁ + j * P.k₁ k + P.k₁ k ≤ P.tensorLiouvilleDef_188 k := by simp only [CombinatoricsGraphNs.tensorLiouvilleDef_188, CombinatoricsGraphNs.i₁]; omega
  have hk₁ : P.k₁ k = k.e * P.I₂ + 1 := rfl
  obtain ⟨ε₂⟩ := norm_sum_exists_lem_4 P.T₂ P.l₂
  obtain ⟨-, E', -, -, -, h_step_hyp_4904, h_le_hyp_810, -, hS⟩ := L V₁ P.D₁ (1 + k.e * P.I₁ + j * P.k₁ k) P.l₂ P.I₂ P.MatrixLinearNs356 P.val_fld_4370 P.core_arithmetic_eq_lem_18448
    (k.a * P.I₂ + 1) P.γ₂ P.prop_fld_1892 (v1.mono le_rfl le_rfl (by omega)) h.core_arithmetic_le_lem_4728 (by rw [v2]; exact h.core_arithmetic_le_lem_2850) h.core_arithmetic_le_lem_3670 h.core_arithmetic_le_lem_3792 h.core_arithmetic_le_lem_5312
    h.core_arithmetic_le_lem_5848 h.core_arithmetic_le_lem_5370 h.core_arithmetic_le_lem_5186 h.core_arithmetic_le_lem_2266 h.core_arithmetic_le_lem_6098 le_rfl (by
      rw [tensor_liouville_eq_lem_798, v2]; have := h.core_arithmetic_le_lem_1468; have := Nat.mul_le_mul_right (4 * 4 ^ P.α k) v3; omega)
  have hS' := hS P.T₂ (P.T₂ + P.l₂) (P.y₂ k) (P.n₂ k) P.σ₃ ε₂ (P.tensorLiouvilleDef_78 k)
    ⟨P.MatrixLinearNs718 k, P.val_fld_4052, 1 + k.e * P.I₁ + j * P.k₁ k, P.W₀ * 2 ^ P.T, P.c₂, P.σ₂⟩ P.convexMeasureDef_660 h.core_arithmetic_le_lem_5274 h.core_arithmetic_le_lem_3478
    (by rw [v2]; rfl) (by rw [v2]; exact h.core_arithmetic_le_lem_2594) h.core_arithmetic_le_lem_488 h.D1 rfl
    ((core_arithmetic_eq_lem_5730 h).core_arithmetic_prop_lem_12 (by simp only [CombinatoricsGraphNs.i₁]; omega) (by omega) (by omega)) h.core_arithmetic_le_lem_6274 h.core_arithmetic_eq_lem_4596 h.core_arithmetic_le_lem_336 h.core_arithmetic_le_lem_4968
    (fun x => ∏ g, E (x g)) (@ProdStruct10.loc V₁ (@matrixMatrixDef_14 V₁) _ _ _ _ hE)
  clear hS
  revert E'
  rw [v2]
  intro E' h_step_hyp_4904 h_le_hyp_810 hS'
  let e : BitHypercube (P.T₂ + P.l₂) × P.tensorLiouvilleDef_78 k ≃ (P.tensorLiouvilleDef_78 k × BitHypercube P.T₂) × BitHypercube P.l₂ :=
    { toFun := fun p => ((p.2, (ε₂.symm p.1).1), (ε₂.symm p.1).2)
      invFun := fun q => (ε₂ (q.1.2, q.2), q.1.1)
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  have hX : card (BitHypercube (P.T₂ + P.l₂) × P.tensorLiouvilleDef_78 k) = P.tensorLiouvilleDef_118 k := by simp [CombinatoricsGraphNs.tensorLiouvilleDef_118]
  have hN := tensor_liouville_eq_lem_894 (Λ := P.Λ) e (f := fun x : BitHypercube (P.T₂ + P.l₂) × P.tensorLiouvilleDef_78 k → F => ∏ g, E fun q => x (g, q)) hS'
    (fun b => by rw [hX]; exact h.abs_le_lem_1948 b) h.core_arithmetic_le_lem_6042 h.core_arithmetic_le_lem_2172
  let _ : Val := P.tensorLiouvilleDef_40 k linear_recurrence_eq_lem_844 φ
  have hR := tensor_liouville_prop_lem_178 (T := P.T) (CoreArithmeticNs632 := P.CoreArithmeticNs632) (x := P.x₂) (Q := Fin P.W₀) hN h_step_hyp_4904 h.MatrixLinearNs2180 (by simp) h.core_arithmetic_le_lem_2844
    (by simpa using h.core_arithmetic_le_lem_4686) h.core_arithmetic_le_lem_644 (by simpa [CombinatoricsGraphNs.tensorLiouvilleDef_186] using h.core_arithmetic_le_lem_6394)
  have h_le_hyp_668 := hR.mono (c' := P.c + (P.schemesCurvesDef_666 k + 0) * 2 ^ P.T + (0 + 0) * 2 ^ P.T) (by have := h.core_arithmetic_le_lem_4148; simp only [add_zero, zero_mul]; omega) rfl
    (q := P.p₂ k) (by simp only [Fintype.card_fin, hX]; exact CoreArithmeticNs3738.core_arithmetic_eq_lem_19264 _)
  have matrix_eq_zero_lem_168 : card (Fin P.W₀ × Fin (P.convexMeasureDef_660 false) ⊕ Fin P.CoreArithmeticNs632 × Fin (P.convexMeasureDef_660 true)) = P.tensorLiouvilleDef_34 := by simp [CombinatoricsGraphNs.tensorLiouvilleDef_34, CombinatoricsGraphNs.convexMeasureDef_660]
  have hs : (P.MatrixLinearNs718 k).s = P.s := rfl
  have abs_eq_lem_1044 : (P.p₂ k).cm = 0 := rfl
  have val_fld_4420 := tensor_liouville_prop_lem_132 (V := P.tensorLiouvilleDef_40 k linear_recurrence_eq_lem_844 φ) (MatrixLinearNs718 := P.MatrixLinearNs718 k) (T := P.T) (i := 1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂)
    (c := P.c + (P.schemesCurvesDef_666 k + 0) * 2 ^ P.T + (0 + 0) * 2 ^ P.T + ((P.p₂ k).S + (P.p₂ k).cm) * 2 ^ P.T)
    (h := P.val_fld_4052) (D₁ := P.D₁) (m := P.tensorLiouvilleDef_84 k) (d := P.d) (k := P.IsCoreArithmeticLePred110) (W := P.W₃)
    (J := Fin P.W₀ × Fin (P.convexMeasureDef_660 false) ⊕ Fin P.CoreArithmeticNs632 × Fin (P.convexMeasureDef_660 true)) (E := E')
    h_le_hyp_810 h.CoreArithmeticNs646 h.d1 h.d2 (fun j' hj' => (Val.abs_le_lem_316 (Nat.zero_le _) (by omega)).mono Val.tensor_liouville_eq_lem_388)
    (by
      show card (P.tensorLiouvilleDef_142 k) + (1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂ + 1) * (P.d + 1) + 3 ≤ P.IsCoreArithmeticLePred110
      have := h.d3
      have := Nat.mul_le_mul_right (P.d + 1) (show 1 + k.e * P.I₁ + j * P.k₁ k + k.e * P.I₂ + 1 ≤ P.tensorLiouvilleDef_188 k + 1 by omega)
      omega)
    (by rw [matrix_eq_zero_lem_168]; exact h.core_arithmetic_le_lem_3474) ((core_arithmetic_eq_lem_5730 h).core_arithmetic_prop_lem_12 (by simp only [CombinatoricsGraphNs.i₁]; omega) (by omega) (by omega))
    (by have := h.combinatorics_graph_eq_lem_3330; rw [matrix_eq_zero_lem_168, hs, abs_eq_lem_1044]; simp only [add_zero, zero_add, zero_mul, add_mul] at *; omega)
  have h_eq_hyp_6710 := (val_fld_4420.mono le_rfl rfl (q := P.p₃) (by rw [matrix_eq_zero_lem_168]; exact CoreArithmeticNs3738.core_arithmetic_eq_lem_19264 _)).both
    (k := coreArithmeticDef_1132 (T := P.T) (J := Fin P.W₀ ⊕ Fin P.CoreArithmeticNs632) (WittSubspaceNs754 := Fin P.T ⊕ Fin P.T)
      (Kv := Fin (P.tensorLiouvilleDef_186 k) ⊕ (BitHypercube (P.T₂ + P.l₂) × P.tensorLiouvilleDef_78 k))) (fun _ => TensorLiouvilleNs178.propIndicator _)
  have core_arithmetic_prop_lem_2620 := ((CoreArithmeticNs228.convexMeasureDef_16 (core_arithmetic_prop_lem_1450 (T := P.T) (Q := Fin P.W₀) (t := P.T₂ + P.l₂) E)).trans (h_le_hyp_668.trans h_eq_hyp_6710)).mono
    le_rfl (CoreArithmeticNs3738.core_arithmetic_le_lem_470 _) (CoreArithmeticNs3738.core_arithmetic_eq_lem_5322 _)
  have hP : CoreArithmeticNs228 (P.MatrixLinearNs718 k) (1 + k.e * P.I₁ + j * P.k₁ k) P.c (P.pre k) _ _ := (CoreArithmeticNs228.convexMeasureDef_16 (core_arithmetic_prop_lem_2180 (P.tensorLiouvilleDef_52 k ε ψ cn) (prodDef_24 E))).trans (core_arithmetic_prop_lem_2620.both (k := coreArithmeticDef_1132) (fun _ => TensorLiouvilleNs178.propIndicator _))
  have hpe : (P.pre k).tensor_liouville_eq_lem = P.k₁ k := by show 0 + (k.e * P.I₂ + 1) = _; omega
  have c1 : card (P.tensorLiouvilleDef_52 k ε ψ cn).MatrixLinearNs2282 ≤ card P.IsMatrixLinearExistsPred280 * card (P.tensorLiouvilleDef_178 k) + (P.π + (P.CombinatoricsGraphNs470 + (P.ArtinGaloisNs2632 * 2 + P.matrix_linear_prop_lem_860))) := by simp
  have matrix_linear_eq_lem_12938 : card (Fin (P.tensorLiouvilleDef_186 k) ⊕ (BitHypercube (P.T₂ + P.l₂) × P.tensorLiouvilleDef_78 k)) ≤ P.tensorLiouvilleDef_56 k := by
    rw [Fintype.card_sum, hX, Fintype.card_fin]; rfl
  have key := core_arithmetic_prop_lem_1264 (h := P.h) (r := P.r k linear_recurrence_eq_lem_844) (i₂ := P.tensorLiouvilleDef_188 k + 1) (q := P.artin_galois_eq_lem_2998 k linear_recurrence_eq_lem_844) hP
    (fun _ => (TensorLiouvilleNs178.propIndicator _).mul ((TensorLiouvilleNs178.propIndicator _).mul (TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => TensorLiouvilleNs178.sum_prod_mem_of_mvpoly_poly_lem fun _ => TensorLiouvilleNs178.propIndicator _)))
    (by rw [hpe]; omega) (fun i hi hr => core_arithmetic_prop_lem_420 h X Y hK hφ c1 (by simp) matrix_linear_eq_lem_12938 i hi hr)
  rw [hpe] at key
  exact key

end
end PlacedTensorLiouville.PlaquetteModels
