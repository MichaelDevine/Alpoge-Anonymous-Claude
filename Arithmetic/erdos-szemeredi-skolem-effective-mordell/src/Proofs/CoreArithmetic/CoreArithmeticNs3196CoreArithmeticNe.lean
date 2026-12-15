module

public import Proofs.MatrixLinear.MatrixLinearNs370ArtinGaloisStruct14

@[expose] public section

open Filter
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3196
variable {p : ℕ} [Fact p.Prime]

theorem core_arithmetic_ne_zero_lem_300 : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (IsZmodEventuallyPred p 0) h
theorem core_arithmetic_eq_lem_16370 : zmodDef_334 (e p 0 + e p 1) = IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1 := by rw [zmod_eq_lem_382, zmod_eq_lem_1004, zmod_eq_lem_1004]
theorem core_arithmetic_eq_lem_8044 : MatrixLinearNs2146 p (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1) := by
  rw [← core_arithmetic_eq_lem_16370]; exact matrix_linear_ne_zero_lem_766 core_arithmetic_ne_zero_lem_300
theorem zmod_iff_lem_2 : matrixLinearDef_976 (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1) = e p 0 + e p 1 := by
  rw [← core_arithmetic_eq_lem_16370, matrix_linear_ne_zero_lem_380 core_arithmetic_ne_zero_lem_300]
theorem zmod_iff_lem_20 {c : ZMod p} (hc : c ≠ 0) {φ : PolynomialRingsNs232 p} : MatrixLinearNs2146 p (c • φ) ↔ MatrixLinearNs2146 p φ :=
  ⟨fun h => by simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul (inv_ne_zero hc), fun h => h.smul hc⟩
theorem zmod_eq_lem_392 {c : ZMod p} (hc : c ≠ 0) {φ : PolynomialRingsNs232 p} (h : MatrixLinearNs2146 p φ) : matrixLinearDef_976 (c • φ) = c • matrixLinearDef_976 φ := by
  conv_lhs => rw [← matrix_linear_ne_zero_lem_460 h, ← matrix_linear_eq_of_zmod_lem_158]
  exact matrix_linear_ne_zero_lem_380 (smul_ne_zero hc (matrix_linear_ne_zero_lem_390 h))
theorem core_arithmetic_exists_of_zmod_lem_6 (ι : ℕ ↪ ℕ) (c : ZMod p) (φ : PolynomialRingsNs232 p) : matrixLinearDef_1534 ι (c • φ) = c • matrixLinearDef_1534 ι φ := rfl

theorem core_arithmetic_exists_lem_300 {v : ArtinGaloisStruct14 p} (core_arithmetic_eq_lem_15176 : v ≠ 0) : ∃ i, IsZmodEventuallyPred p i v ≠ 0 := Finsupp.ne_iff.1 core_arithmetic_eq_lem_15176
theorem core_arithmetic_exists_lem_1314 {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) : ∃ v, φ v ≠ 0 := DFunLike.ne_iff.1 hφ.1

theorem core_arithmetic_eq_lem_19906 {v : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (h : φ v ≠ 0) :
    ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = v ∧ IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0) = (φ v)⁻¹ • φ := by
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 (n := 1) (fun _ => v) (fun _ => (φ v)⁻¹ • φ)
    (fun _ => hφ.smul (inv_ne_zero h)) fun i j => by simp [Subsingleton.elim i j, inv_mul_cancel₀ h]
  exact ⟨g, hg 0⟩

theorem core_arithmetic_mem_lem_204 (ι : ℕ ↪ ℕ) : ∃ g : MatrixLinearNs2728 p,
    (∀ v ∈ [e p 0, e p 1, e p 0 + e p 1], g.1 v = zmodDef_72 ι v) ∧
    ∀ φ ∈ [IsZmodEventuallyPred p 0, IsZmodEventuallyPred p 1, IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1], IsAbsZmodEqPred2 g φ = matrixLinearDef_1534 ι φ := by
  obtain ⟨c, core_arithmetic_eq_lem_15176, hφ, -⟩ := witt_subspace_le_of_matrix_zmod_lem (p := p) ι
  obtain ⟨n, h⟩ := (((core_arithmetic_eq_lem_15176 (e p 0)).and ((core_arithmetic_eq_lem_15176 (e p 1)).and (core_arithmetic_eq_lem_15176 (e p 0 + e p 1)))).and
    ((hφ _ (convex_measure_eq_lem_5268 0)).and ((hφ _ (convex_measure_eq_lem_5268 1)).and (hφ _ core_arithmetic_eq_lem_8044)))).exists
  exact ⟨c n, by simpa only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] using h⟩

def matrix_lt_lem (p : ℕ) [Fact p.Prime] : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  .mkOfDetNeZero !![0, -1; 1, 0] (by simp)

theorem zmod_eq_lem_356 : matrix_lt_lem p • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) := by
  rw [OnePoint.smul_infty_eq_ite]; simp [matrix_lt_lem]
theorem zmod_ne_zero_lem_28 : matrix_lt_lem p • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := by
  rw [OnePoint.smul_some_eq_ite]; simp [matrix_lt_lem]
theorem zmod_exists_lem_48 {s : ZMod p} (hs : s ≠ 0) : matrix_lt_lem p • (s : OnePoint (ZMod p)) = (-s⁻¹ : ZMod p) := by
  rw [OnePoint.smul_some_eq_ite]; simp [matrix_lt_lem, hs, div_eq_mul_inv]

theorem zmod_ne_zero_lem_90 (s : OnePoint (ZMod p)) :
    (∃ c : ZMod p, c ≠ 0 ∧ zmodDef_334 (absZmodDef_34 s) = c • absZmodDef_42 (matrix_lt_lem p • s)) ∧
      ∃ c : ZMod p, c ≠ 0 ∧ absZmodDef_42 s = zmodDef_334 (c • absZmodDef_34 (matrix_lt_lem p • s)) := by
  induction s using OnePoint.rec with
  | infty =>
    rw [zmod_eq_lem_356]
    exact ⟨⟨-1, by simp, by simp [absZmodDef_34, absZmodDef_42]⟩, 1, one_ne_zero, by simp [absZmodDef_34, absZmodDef_42]⟩
  | coe s =>
    rcases eq_or_ne s 0 with rfl | hs
    · rw [zmod_ne_zero_lem_28]
      exact ⟨⟨1, one_ne_zero, by simp [absZmodDef_34, absZmodDef_42]⟩, -1, by simp,
        by rw [matrix_linear_eq_of_zmod_lem_158]; simp [absZmodDef_34, absZmodDef_42]⟩
    · rw [zmod_exists_lem_48 hs]
      refine ⟨⟨-s, by simpa, ?_⟩, s, hs, ?_⟩
      · simp [absZmodDef_34, absZmodDef_42, zmod_eq_lem_382, matrix_linear_eq_of_zmod_lem_158, smul_sub, smul_smul, hs]
      · rw [matrix_linear_eq_of_zmod_lem_158]
        simp only [absZmodDef_34, absZmodDef_42, zmod_eq_lem_382, matrix_linear_eq_of_zmod_lem_158, zmod_eq_lem_1004, smul_add, smul_smul, mul_neg,
          mul_inv_cancel₀ hs]
        rw [neg_one_smul, sub_eq_add_neg]

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3196
