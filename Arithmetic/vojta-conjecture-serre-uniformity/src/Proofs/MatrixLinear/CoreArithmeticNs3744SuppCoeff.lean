module
public import Proofs.CoreArithmetic.CoreArithmeticNs3744ConvexMeasureEq
public import Proofs.MatrixLinear.CorollariesMatrixDetEq
public import Proofs.CoreArithmetic.CorollariesSumSumStructPart2

@[expose] public section

open Corollaries UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace AbelianHeightsNs304.CoreArithmeticNs3744
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def suppCoeffDef (S : matrixZmodDef_32 p → Prop) (m : ℕ) : ℕ × matrixZmodDef_32 p →₀ ℚ :=
  ∑ X, if S X ∧ (m : ZMod p) = X.det then Finsupp.single (m, X) 1 else 0

theorem coeff_eq_lem_636 (S : matrixZmodDef_32 p → Prop) (k m : ℕ) (X : matrixZmodDef_32 p) :
    suppCoeffDef S k (m, X) = if k = m ∧ S X ∧ (m : ZMod p) = X.det then 1 else 0 := by
  rw [suppCoeffDef, Finsupp.finsetSum_apply, Finset.sum_eq_single X]
  · by_cases h : k = m
    · subst h
      split_ifs <;> simp_all
    · split_ifs <;> simp_all
  · intro Y _ hY
    split_ifs <;> simp [hY]
  · simp

theorem sum_eq_lem_2160 {lam : (ℕ × matrixZmodDef_32 p →₀ ℚ) →ₗ[ℚ] ℚ}
    (val_fld_4140 : ∀ P ∈ IsSubmoduleMatrixAbsExistsPred4 p ⊔ IsSubmoduleMatrixDetExistsPred p, lam P = 0) (S : matrixZmodDef_32 p → Prop) (m : ℕ) :
    (∑ X, if S X then matrixDef_28 lam m X else 0) = ((lam (suppCoeffDef S m) : ℝ) : ℂ) := by
  rw [suppCoeffDef, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases h : (m : ZMod p) = X.det
  · by_cases h' : S X <;> simp [h, h', matrixDef_28]
  · have := val_fld_4140 _ (Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨m, X, h, rfl⟩)))
    simp [h, matrixDef_28, this]

def IsSubmoduleIffPred (U : Sub p) (j : ℕ) : ℕ × matrixZmodDef_32 p →₀ ℚ :=
  if j % 2 = 0 then suppCoeffDef (· ∈ U) (j / 2 + 1) else suppCoeffDef (ConvexMeasureNs724 U) (j / 2 + 1)
def matrixLinearDef_902 (p i y j : ℕ) : ℝ := if j % 2 = 0 then coreArithmeticDef_1110 y (j / 2 + 1) else IsFinrankHasSumSumExistsPred p i y (j / 2 + 1)

theorem matrix_linear_mem_lem_1544 (U : Sub p) (k : ℕ) : IsSubmoduleIffPred U (2 * k) = suppCoeffDef (· ∈ U) (k + 1) := by simp [IsSubmoduleIffPred]
theorem matrix_linear_eq_lem_6948 (U : Sub p) (k : ℕ) : IsSubmoduleIffPred U (2 * k + 1) = suppCoeffDef (ConvexMeasureNs724 U) (k + 1) := by
  rw [IsSubmoduleIffPred, ite_eq_right (by omega)]; congr 1; omega
theorem matrix_linear_eq_lem_256 (p i y k : ℕ) : matrixLinearDef_902 p i y (2 * k) = coreArithmeticDef_1110 y (k + 1) := by simp [matrixLinearDef_902]
theorem finrank_has_sum_zmod_eq_zero_lem (p i y k : ℕ) : matrixLinearDef_902 p i y (2 * k + 1) = IsFinrankHasSumSumExistsPred p i y (k + 1) := by
  rw [matrixLinearDef_902, ite_eq_right (by omega)]; congr 1; omega

theorem has_sum_mem_of_finrank_zmod_lem {lam : (ℕ × matrixZmodDef_32 p →₀ ℚ) →ₗ[ℚ] ℚ}
    (val_fld_4140 : ∀ P ∈ IsSubmoduleMatrixAbsExistsPred4 p ⊔ IsSubmoduleMatrixDetExistsPred p, lam P = 0) {G : matrixZmodDef_32 p → ℍ → ℂ}
    (hG : CoreArithmeticNs1922 G (matrixDef_28 lam)) {i y : ℕ}
    (hi : i ≤ 4) (hy : 1 ≤ y) {U : Sub p} (hU : finrank (ZMod p) U = i) :
    HasSum (fun j => matrixLinearDef_902 p i y j * (lam (IsSubmoduleIffPred U j) : ℝ))
      (-(lam (suppCoeffDef (· ∈ U) 0 + (y / p ^ (4 - i) : ℚ) • suppCoeffDef (ConvexMeasureNs724 U) 0) : ℝ)) := by
  obtain ⟨s, h1, h2⟩ := mvpolyPolyAbsDef_2 hG hi hy hU
  simp only [sum_eq_lem_2160 val_fld_4140] at h1 h2
  rw [← hasSum_nat_add_iff' 1] at h1 h2
  rw [← Complex.hasSum_ofReal]
  have h := HasSum.even_add_odd (f := fun j => ((matrixLinearDef_902 p i y j * (lam (IsSubmoduleIffPred U j) : ℝ) : ℝ) : ℂ))
    (by simpa only [matrix_linear_mem_lem_1544, matrix_linear_eq_lem_256, Complex.ofReal_mul] using h1)
    (by simpa only [matrix_linear_eq_lem_6948, finrank_has_sum_zmod_eq_zero_lem, Complex.ofReal_mul] using h2)
  convert h using 1
  simp [coreArithmeticDef_1110, IsFinrankHasSumSumExistsPred]
  ring

theorem sum_mem_lem_264 {A : Type*} [AddCommMonoid A] (f : ℕ → A) (M : ℕ) :
    ∑ j ∈ Finset.range (2 * M), f j = ∑ k ∈ Finset.range M, (f (2 * k) + f (2 * k + 1)) := by
  induction M with
  | zero => simp
  | succ M ih => rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

theorem MvpolyPolyCoeffStruct68 (hL : IsMatrixPrimeSumExistsPred) (hT : HasSumSumStruct) [FiniteDimensional ℚ (MatrixZmodStruct8 p)]
    (h_sum_hyp_218 : ∀ lam : (ℕ × matrixZmodDef_32 p →₀ ℚ) →ₗ[ℚ] ℚ, (∀ P ∈ IsSubmoduleMatrixAbsExistsPred4 p ⊔ IsSubmoduleMatrixDetExistsPred p, lam P = 0) →
      ∃ G, CoreArithmeticNs1922 G (matrixDef_28 lam)) {i y : ℕ} (hi : i ≤ 4) (hy : 1 ≤ y) :
    ∃ (M : ℕ) (a b : ℕ → ℚ), p ^ 2 ≤ M ∧ a 0 = 1 ∧ b 0 = y / p ^ (4 - i) ∧ (∀ m, M < m → a m = 0 ∧ b m = 0) ∧
      (∀ m, 0 < m → m ≤ M → (coreArithmeticDef_1110 y m / 2 ≤ a m ∧ a m ≤ 2 * coreArithmeticDef_1110 y m) ∧
        IsFinrankHasSumSumExistsPred p i y m / 2 ≤ b m ∧ b m ≤ 2 * IsFinrankHasSumSumExistsPred p i y m) ∧
      ∀ U : Sub p, finrank (ZMod p) U = i → ∃ F P, CoreArithmeticNs3774 F ∧ MatrixLinearNs930 F P ∧
        ∀ (m : ℕ) X, (m : ZMod p) = X.det →
          P (m, X) = (if X ∈ U then a m else 0) + if ConvexMeasureNs724 U X then b m else 0 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have : Finite (Sub p) := Finite.of_injective _ SetLike.coe_injective
  let I := {U : Sub p // finrank (ZMod p) U = i}
  have : Fintype I := Fintype.ofFinite _
  let mk := (IsSubmoduleMatrixAbsExistsPred4 p ⊔ IsSubmoduleMatrixDetExistsPred p).mkQ
  have hpos : ∀ j, 0 < matrixLinearDef_902 p i y j := fun j => by
    unfold matrixLinearDef_902 coreArithmeticDef_1110 IsFinrankHasSumSumExistsPred
    split_ifs <;> positivity
  obtain ⟨m₀, hm₀, ⟨M, hM⟩, w, hw, hrel⟩ := hT (I → MatrixZmodStruct8 p)
    (fun U => mk (suppCoeffDef (· ∈ U.1) 0 + (y / p ^ (4 - i) : ℚ) • suppCoeffDef (ConvexMeasureNs724 U.1) 0)) (fun j U => mk (IsSubmoduleIffPred U.1 j))
    (matrixLinearDef_902 p i y) hpos (fun f => by
      have e : ∀ v : I → MatrixZmodStruct8 p, (f v : ℝ) = ∑ U, (f (Pi.single U (v U)) : ℝ) := fun v => by
        conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
        push_cast; rfl
      rw [e, ← Finset.sum_neg_distrib]
      conv => enter [1, j]; rw [e, Finset.mul_sum]
      refine hasSum_sum fun U _ => ?_
      have val_fld_4140 : ∀ P ∈ IsSubmoduleMatrixAbsExistsPred4 p ⊔ IsSubmoduleMatrixDetExistsPred p,
          (f ∘ₗ LinearMap.single ℚ (fun _ : I => MatrixZmodStruct8 p) U ∘ₗ mk) P = 0 := fun P hP => by
        have : mk P = 0 := (Submodule.Quotient.mk_eq_zero _).2 hP
        simp [this]
      obtain ⟨G, hG⟩ := h_sum_hyp_218 _ val_fld_4140
      exact has_sum_mem_of_finrank_zmod_lem val_fld_4140 hG hi hy U.2) (2 * p ^ 2) 2 (by norm_num)
  refine ⟨M, fun m => if m = 0 then 1 else if m ≤ M then w (2 * (m - 1)) else 0,
    fun m => if m = 0 then y / p ^ (4 - i) else if m ≤ M then w (2 * (m - 1) + 1) else 0, ?_, by simp, by simp,
    fun m hm => ?_, fun m hm hmM => ?_, fun U hU => ?_⟩
  · generalize p ^ 2 = x at hm₀ ⊢
    omega
  · have h1 : m ≠ 0 := by omega
    have h2 : ¬ m ≤ M := by omega
    simp [h1, h2]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h1 := hw (2 * k) (by omega)
    have h2 := hw (2 * k + 1) (by omega)
    have h3 := hpos (2 * k)
    have h4 := hpos (2 * k + 1)
    rw [matrix_linear_eq_lem_256] at h1 h3
    rw [finrank_has_sum_zmod_eq_zero_lem] at h2 h4
    simp only [Nat.succ_ne_zero, hmM, ite_true, ite_false, Nat.add_sub_cancel]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · set P : ℕ × matrixZmodDef_32 p →₀ ℚ := suppCoeffDef (· ∈ U) 0 + (y / p ^ (4 - i) : ℚ) • suppCoeffDef (ConvexMeasureNs724 U) 0 +
      ∑ k ∈ Finset.range M, (w (2 * k) • suppCoeffDef (· ∈ U) (k + 1) + w (2 * k + 1) • suppCoeffDef (ConvexMeasureNs724 U) (k + 1)) with hP
    have hmem : P ∈ IsSubmoduleMatrixAbsExistsPred4 p ⊔ IsSubmoduleMatrixDetExistsPred p := by
      have h := congrFun hrel ⟨U, hU⟩
      rw [hM, sum_mem_lem_264] at h
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, matrix_linear_mem_lem_1544, matrix_linear_eq_lem_6948, Pi.zero_apply] at h
      rw [← Submodule.Quotient.mk_eq_zero]
      change mk P = 0
      rw [← h, hP, map_add mk _ (Finset.sum _ _), map_sum]
      simp only [map_add, map_smul]
    have diff_det_eq_of_matrix_lem_6 : ∀ X : matrixZmodDef_32 p, (-X).det = X.det := fun X => by simp [Matrix.det_neg]
    obtain ⟨F, hF, h_step_hyp_12104⟩ := matrix_linear_exists_of_matrix_det_lem_8 hL (P := P) (fun m X => by
        simp only [hP, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, coeff_eq_lem_636, diff_det_eq_of_matrix_lem_6,
          finrank_sum_zmod_iff_lem, neg_mem_iff])
      (fun m X coeff_ne_zero_of_val_lem => by
        by_contra hc
        apply coeff_ne_zero_of_val_lem
        simp [hP, coeff_eq_lem_636, hc]) hmem
    refine ⟨F, P, hF, h_step_hyp_12104, fun m X hX => ?_⟩
    simp only [hP, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, coeff_eq_lem_636, hX, and_true,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rcases m with _ | k
    · simp
    · by_cases h1 : X ∈ U <;> by_cases h2 : ConvexMeasureNs724 U X <;> by_cases h3 : k < M <;>
        simp [h1, h2, h3, Finset.sum_add_distrib]

end
end AbelianHeightsNs304.CoreArithmeticNs3744
