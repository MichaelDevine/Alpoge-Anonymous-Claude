import Proofs.WittSubspace.WittSubspaceFieldNsLowWittSubspaceEq
import Proofs.WittSubspace.WittSubspaceNs696SuppLePred2
import Proofs.WittSubspace.WittSubspaceNs696WittTeichmullerEq

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

variable {p : ℕ} [Fact p.Prime]
section h_step_hyp_11378
variable (N q d t u : ℕ) {R : Type} [CommRing R]

theorem witt_subspace_mem_of_witt_lem_4 (hL : IsWittPrimeSuppLtPred) (i : Fin d)
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    {P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin N => coreArithmeticDef_1244 N q t + 1} {γ : ℝ}
    (hP : P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) (wittDef_112 p N q d (coreArithmeticDef_1244 N q t + 1) i a) P ∈
      IsSubmoduleAbsLePred p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ := by
  have h := witt_subspace_mem_of_coeff_lem_6 (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1)
      (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
    (wittDef_112 p N q d (coreArithmeticDef_1244 N q t + 1) i a) zero_le_one (fun l j hj => supp_iff_lem_50.2 fun a' ha' => by
      obtain ⟨_, hd⟩ := hL p (MatrixLinearNs370.AlgClosureLoc6 p) _ (coreArithmeticDef_1244 N q t + 1) (Fin (N - 1)) a
          (fun b => (MatrixLinearNs966.y b l, i)) j hj a' ha'
      rw [hd, one_mul]) hP
  rwa [one_mul] at h

theorem witt_matrix_abs_lt_lem {N : ℕ} : (Fin.cases 1 (fun _ => 1) : Fin (N + 1) → ℝ) = 1 := by
  funext l
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩ <;> simp

theorem witt_subspace_prop_of_witt_matrix_lem_10 (hL : IsWittPrimeSuppLtPred) (hS : IsPrimeSuppCoeffEqZeroPred) (hF : IsWittMatrixDetNeZeroPred4)
    (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (val_fld_3768 : Fin d → Fin q)
    (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) (γ : ℝ)
    (diff_det_eq_of_matrix_lem_6 : (σ i (B (val_fld_3768 ρ₀)).det).coeff 0 ≠ 0) (h_mem_hyp_528 : P ∈ submoduleAbsDef_16 p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ)
    (h_le_hyp_8336 : 0 ≤ γ)
    (hγ : γ ≤ coreArithmeticDef_1994 N q d t) (h_eq_hyp_6150 : (W : ℝ) = γ * (p : ℝ) ^ coreArithmeticDef_1244 N q t)
    (hWs : ∀ (S : Type) [CommRing S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (z : ArtinGaloisNs1088 p (Fin N) S) (x : S),
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1)
          (fun j => WittVector.teichmuller p x * z j) P =
        x ^ W * ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) z P)
    (core_arithmetic_mem_lem_832 : (coreArithmeticDef_1244 N q t + 1) * coreArithmeticDef_1994 N q d t + coreArithmeticDef_2268 N q d t ≤ cn ρ₀)
    (hsum : ∑ ρ, cn ρ = coreArithmeticDef_430 N q d t * coreArithmeticDef_2268 N q d t) :
    (∏ ρ, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
        (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i)) ^ cn ρ) *
        IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                (X (MatrixLinearNs966.mvpolyPolyDef_720, i)) ^ coreArithmeticDef_2268 N q d t *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) (wittDef_112 p N q d (coreArithmeticDef_1244 N q t + 1) i a) P -
      wittMatrixDef_14 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i ρ₀ cn W a P ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
          (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)) *
        IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 (artinGaloisDef_1394 N q d t) := by
  classical
  have h_mem_hyp_1064 : coreArithmeticDef_2268 N q d t ≤ cn ρ₀ := by omega
  have h_le_hyp_9018 : (coreArithmeticDef_1244 N q t + 1) * W ≤ p ^ coreArithmeticDef_1244 N q t * (cn ρ₀ - coreArithmeticDef_2268 N q d t) := by
    have h1 : (W : ℝ) ≤ coreArithmeticDef_1994 N q d t * (p : ℝ) ^ coreArithmeticDef_1244 N q t := by
      rw [h_eq_hyp_6150]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
    have h_eq_hyp_8490 : W ≤ coreArithmeticDef_1994 N q d t * p ^ coreArithmeticDef_1244 N q t := by exact_mod_cast h1
    have h2 : (coreArithmeticDef_1244 N q t + 1) * coreArithmeticDef_1994 N q d t ≤ cn ρ₀ - coreArithmeticDef_2268 N q d t := by omega
    calc (coreArithmeticDef_1244 N q t + 1) * W ≤ (coreArithmeticDef_1244 N q t + 1) * (coreArithmeticDef_1994 N q d t * p ^ coreArithmeticDef_1244 N q t) :=
          Nat.mul_le_mul_left _ h_eq_hyp_8490
      _ = p ^ coreArithmeticDef_1244 N q t * ((coreArithmeticDef_1244 N q t + 1) * coreArithmeticDef_1994 N q d t) := by ring
      _ ≤ p ^ coreArithmeticDef_1244 N q t * (cn ρ₀ - coreArithmeticDef_2268 N q d t) := Nat.mul_le_mul_left _ h2
  have h_le_hyp_11880 : IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ₀, i)) =
      X (wittDef_68 N q d t (MatrixLinearNs966.tensor_liouville_eq_lem ρ₀, i)) ^ p ^ coreArithmeticDef_1244 N q t := witt_subspace_eq_lem_1456 _ _
  have matrix_linear_eq_lem_5150 : p ^ coreArithmeticDef_1244 N q t * cn ρ₀ = (p ^ coreArithmeticDef_1244 N q t * (cn ρ₀ - coreArithmeticDef_2268 N q d t) - (coreArithmeticDef_1244 N q t + 1) * W) +
      (coreArithmeticDef_1244 N q t + 1) * W + p ^ coreArithmeticDef_1244 N q t * coreArithmeticDef_2268 N q d t := by
    rw [Nat.sub_add_cancel h_le_hyp_9018, ← Nat.mul_add, Nat.sub_add_cancel h_mem_hyp_1064]
  have hsplit : (∏ ρ, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
      (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i)) ^ cn ρ) *
        IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                (X (MatrixLinearNs966.mvpolyPolyDef_720, i)) ^ coreArithmeticDef_2268 N q d t *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) (wittDef_112 p N q d (coreArithmeticDef_1244 N q t + 1) i a) P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
          (MatrixLinearNs370.AlgClosureLoc6 p)
        (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i)) ^ cn ρ) *
        X (wittDef_68 N q d t (MatrixLinearNs966.tensor_liouville_eq_lem ρ₀, i)) ^ (p ^ coreArithmeticDef_1244 N q
            t * (cn ρ₀ - coreArithmeticDef_2268 N q d t) - (coreArithmeticDef_1244 N q t + 1) * W)) *
      ((IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ₀, i)) *
        IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                (X (MatrixLinearNs966.mvpolyPolyDef_720, i))) ^ coreArithmeticDef_2268 N q d t *
      (X (wittDef_68 N q d t (MatrixLinearNs966.tensor_liouville_eq_lem ρ₀, i)) ^ ((coreArithmeticDef_1244 N q t + 1) * W) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1)
            (wittDef_112 p N q d (coreArithmeticDef_1244 N q t + 1) i a) P)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ρ₀), mul_pow, h_le_hyp_11880, ← pow_mul,
        ← pow_mul, matrix_linear_eq_lem_5150,
      pow_add, pow_add]
    ring
  have hchain := witt_subspace_prop_of_witt_matrix_lem_12 N q d t hF σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i ρ₀ diff_det_eq_of_matrix_lem_6 a P W hWs
  have h_step_hyp_59266 := witt_subspace_mem_lem_368 hS (witt_subspace_mem_of_witt_matrix_lem_12 hL (wittMatrixWittDef_2 p N q d σ B i (val_fld_3768 ρ₀)) h_mem_hyp_528)
  have h_le_hyp_5806 : ((coreArithmeticDef_1244 N q t : ℝ) + 1) * γ ≤ polynomialRingsDef_92 N q d t u := by
    have h1 : (((coreArithmeticDef_1244 N q t + 1) * coreArithmeticDef_1994 N q d t : ℕ) : ℝ) ≤ polynomialRingsDef_92 N q d t u := by
      exact_mod_cast witt_subspace_le_lem_1020 N q d t u
    push_cast at h1
    nlinarith
  have h_step_hyp_61424 : ∀ j, ∀ l < coreArithmeticDef_1244 N q t + 1, (wittDef_74 p N q d t i ρ₀ a j).coeff l ∈
      IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 (1 * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (coreArithmeticDef_1244 N q t + 1))) := by
    intro j l hl
    have h := coeff_lt_of_witt_lem_2 N q d t hL i ρ₀ a 1 1 (fun _ => 1) rfl (fun _ _ => rfl) j l hl
    rwa [witt_matrix_abs_lt_lem] at h
  have hE : ∀ j, ∀ l < coreArithmeticDef_1244 N q t + 1, (wittDef_56 p N q d t i ρ₀ a j).coeff l ∈
      submoduleAbsDef_16 p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (coreArithmeticDef_1244 N q t + 1)) := by
    intro j l hl
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · simp only [wittDef_56, Fin.cases_zero, WittVector.zero_coeff]
      exact Submodule.zero_mem _
    · simp only [wittDef_56, Fin.cases_succ]
      exact supp_iff_lem_32.2 fun a' ha' =>
        (hL p (MatrixLinearNs370.AlgClosureLoc6 p) _ (coreArithmeticDef_1244 N q t + 1) (Fin (N - 1)) (fun b => -a b)
          (fun b => ((.inl (ρ₀, k, b) : MatrixLinearStruct120 N q d), i)) l hl a' ha').2
  have h_step_hyp_22448 : ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin (N + 1) => coreArithmeticDef_1244 N q t + 1)
      (wittDef_74 p N q d t i ρ₀ a + wittMatrixDef_24 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i ρ₀ a)
        (wittMatrixDef_36 p N q d t σ B i (val_fld_3768 ρ₀) P) - coreArithmeticDef_2824 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i ρ₀ a P ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
          (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)) *
        IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 (1 * (((coreArithmeticDef_1244 N q t : ℝ) + 1) * γ)) :=
    witt_subspace_prop_of_witt_coeff_lem_14 (wittMatrixDef_36 p N q d t σ B i (val_fld_3768 ρ₀) P) h_step_hyp_59266 h_le_hyp_5806 zero_le_one
      (wittDef_74 p N q d t i ρ₀ a) (wittMatrixDef_24 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i ρ₀ a)
      (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)) (wittDef_56 p N q d t i ρ₀ a) h_step_hyp_61424 hE
          (fun _ => rfl)
  have coreArithmeticDef_2274 : (∏ ρ, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
      (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i)) ^ cn ρ) *
        IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                (X (MatrixLinearNs966.mvpolyPolyDef_720, i)) ^ coreArithmeticDef_2268 N q d t *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) (wittDef_112 p N q d (coreArithmeticDef_1244 N q t + 1) i a) P -
      wittMatrixDef_14 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i ρ₀ cn W a P =
      ((∏ ρ ∈ Finset.univ.erase ρ₀, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
          (MatrixLinearNs370.AlgClosureLoc6 p)
        (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i)) ^ cn ρ) *
        X (wittDef_68 N q d t (MatrixLinearNs966.tensor_liouville_eq_lem ρ₀, i)) ^ (p ^ coreArithmeticDef_1244 N q
            t * (cn ρ₀ - coreArithmeticDef_2268 N q d t) - (coreArithmeticDef_1244 N q t + 1) * W)) *
      ((((IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ₀, i)) *
        IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
                (X (MatrixLinearNs966.mvpolyPolyDef_720, i))) ^ coreArithmeticDef_2268 N q d t -
        IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.n' ρ₀, i)) ^
          coreArithmeticDef_2268 N q d t)) *
      (X (wittDef_68 N q d t (MatrixLinearNs966.tensor_liouville_eq_lem ρ₀, i)) ^ ((coreArithmeticDef_1244 N q t + 1) * W) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1)
            (wittDef_112 p N q d (coreArithmeticDef_1244 N q t + 1) i a) P)) +
      (((∏ ρ ∈ Finset.univ.erase ρ₀, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
          (MatrixLinearNs370.AlgClosureLoc6 p)
        (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i)) ^ cn ρ) *
        X (wittDef_68 N q d t (MatrixLinearNs966.tensor_liouville_eq_lem ρ₀, i)) ^ (p ^ coreArithmeticDef_1244 N q
            t * (cn ρ₀ - coreArithmeticDef_2268 N q d t) - (coreArithmeticDef_1244 N q t + 1) * W)) *
        IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.n' ρ₀, i)) ^
          coreArithmeticDef_2268 N q d t) *
      (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin (N + 1) => coreArithmeticDef_1244 N q t + 1)
        (wittDef_74 p N q d t i ρ₀ a + wittMatrixDef_24 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i ρ₀ a)
          (wittMatrixDef_36 p N q d t σ B i (val_fld_3768 ρ₀) P) - coreArithmeticDef_2824 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i ρ₀ a
              P) := by
    rw [hsplit, wittMatrixDef_14, ← hchain]
    ring
  rw [coreArithmeticDef_2274]
  have schemes_curves_mem_lem_272 := witt_subspace_eq_lem_1826 h_eq_hyp_6150 h_mem_hyp_1064 h_le_hyp_9018
  have core_arithmetic_eq_lem_17460 : (∏ ρ ∈ Finset.univ.erase ρ₀, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
      (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i)) ^ cn ρ) *
      X (wittDef_68 N q d t (MatrixLinearNs966.tensor_liouville_eq_lem ρ₀, i)) ^ (p ^ coreArithmeticDef_1244 N q t * (cn ρ₀ - coreArithmeticDef_2268 N q d t) - (coreArithmeticDef_1244 N q t + 1) * W) ∈
      IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 (((coreArithmeticDef_430 N q d t * coreArithmeticDef_2268 N q d t : ℕ) : ℝ) - coreArithmeticDef_2268 N q d
              t - ((coreArithmeticDef_1244 N q t : ℝ) + 1) * γ) := by
    have h1 := sum_prod_mem_lem_50 (K := MatrixLinearNs370.AlgClosureLoc6 p) 1 (Finset.univ.erase ρ₀)
      (fun ρ => IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
          (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i)))
      cn (fun _ => 1) (fun ρ _ => witt_subspace_mem_lem_296 (coreArithmeticDef_1244 N q t) 1 _)
    have h2 := witt_subspace_mem_lem_440 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ι := MatrixLinearNs966 N q d × Fin d)
        (coreArithmeticDef_1244 N q t) 1 (MatrixLinearNs966.tensor_liouville_eq_lem ρ₀, i)
      (p ^ coreArithmeticDef_1244 N q t * (cn ρ₀ - coreArithmeticDef_2268 N q d t) - (coreArithmeticDef_1244 N q t + 1) * W)
    refine witt_subspace_mem_lem_468 (le_of_eq ?_) (witt_subspace_mem_lem_190 h1 h2)
    have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) =
        ((coreArithmeticDef_430 N q d t * coreArithmeticDef_2268 N q d t : ℕ) : ℝ) - cn ρ₀ := by
      have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
      rw [hsum] at this
      have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ =
          ((coreArithmeticDef_430 N q d t * coreArithmeticDef_2268 N q d t : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢
      linarith
    have e1 : ((p ^ coreArithmeticDef_1244 N q t * (cn ρ₀ - coreArithmeticDef_2268 N q d t) - (coreArithmeticDef_1244 N q t + 1) * W : ℕ) : ℝ) *
        ((1 : MatrixLinearNs966 N q d × Fin d → ℝ) (MatrixLinearNs966.tensor_liouville_eq_lem ρ₀, i) / (p : ℝ) ^ coreArithmeticDef_1244 N q t) =
        (cn ρ₀ : ℝ) - coreArithmeticDef_2268 N q d t - ((coreArithmeticDef_1244 N q t : ℝ) + 1) * γ := by
      rw [Pi.one_apply, mul_one_div, schemes_curves_mem_lem_272]
    rw [e1]
    simp only [mul_one, hs]
    try push_cast
    try ring
  have h_eq_hyp_4600 := witt_subspace_le_lem_1140 N q d t
  have h_le_hyp_13414 : (coreArithmeticDef_2268 N q d t : ℝ) * (coreArithmeticDef_430 N q d t + 1) + coreArithmeticDef_1994 N q d t + 1 ≤ artinGaloisDef_1394 N q d t := by
    exact_mod_cast h_eq_hyp_4600
  have val_fld_5822 : (1 : ℝ) ≤ coreArithmeticDef_2268 N q d t := by
    have := witt_subspace_le_lem_318 N q d t
    have h4 : 1 ≤ coreArithmeticDef_2268 N q d t := by omega
    exact_mod_cast h4
  have h_le_hyp_7238 : ((coreArithmeticDef_430 N q d t * coreArithmeticDef_2268 N q d t : ℕ) : ℝ) = (coreArithmeticDef_430 N q d t : ℝ) * coreArithmeticDef_2268 N q d t := by
    push_cast; ring
  refine add_mem ?_ ?_
  · have hx : IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
        (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ₀, i)) *
        IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.mvpolyPolyDef_720, i)) ∈
        IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 2 := by
      have h := witt_subspace_mem_lem_190 (witt_subspace_mem_lem_296 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p)
          (ι := MatrixLinearNs966 N q d × Fin d) (coreArithmeticDef_1244 N q t) 1 (MatrixLinearNs966.tensor_liouville_eq_lem ρ₀, i))
        (witt_subspace_mem_lem_296 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ι := MatrixLinearNs966 N q d × Fin d) (coreArithmeticDef_1244 N q t) 1
            (MatrixLinearNs966.mvpolyPolyDef_720, i))
      refine witt_subspace_mem_lem_468 (le_of_eq ?_) h
      simp only [Pi.one_apply]; norm_num
    have hy : IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
        (X (MatrixLinearNs966.n' ρ₀, i)) ∈
        IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 2 :=
      witt_subspace_mem_lem_468 (by simp only [Pi.one_apply]; norm_num)
          (witt_subspace_mem_lem_296 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ι := MatrixLinearNs966 N q d × Fin d)
              (coreArithmeticDef_1244 N q t) 1 _)
    have h_exp_le_hyp_114 : X (wittDef_68 N q d t (MatrixLinearNs966.tensor_liouville_eq_lem ρ₀, i)) ^ ((coreArithmeticDef_1244 N q t + 1) * W) *
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1) (wittDef_112 p N q d (coreArithmeticDef_1244 N q t + 1) i a) P ∈
        IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 (((coreArithmeticDef_1244 N q t : ℝ) + 1) * γ + γ) := by
      refine witt_subspace_mem_lem_468 (le_of_eq ?_) (witt_subspace_mem_lem_190
          (witt_subspace_mem_lem_440 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ι := MatrixLinearNs966 N q d × Fin d) (coreArithmeticDef_1244 N q t) 1
        (MatrixLinearNs966.tensor_liouville_eq_lem ρ₀, i) ((coreArithmeticDef_1244 N q t + 1) * W)) (witt_subspace_mem_of_witt_lem_4 N q d t hL i a
            (artin_galois_mem_lem_1048 h_mem_hyp_528)))
      have hp : (p : ℝ) ^ coreArithmeticDef_1244 N q t ≠ 0 := pow_ne_zero _
          (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      rw [Pi.one_apply, Nat.cast_mul, h_eq_hyp_6150]
      push_cast
      field_simp
    have hrel : IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
        (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ₀, i)) *
        IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.mvpolyPolyDef_720, i)) -
        IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.n' ρ₀, i)) ∈
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
          (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)) := by
      rw [← neg_sub]
      exact neg_mem (witt_subspace_eq_of_witt_matrix_lem_2 N q d t u σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i ρ₀)
    have h := witt_subspace_mem_of_submodule_lem_10 (witt_subspace_mem_of_submodule_lem_42 (by norm_num) hx hy h_exp_le_hyp_114 hrel
        (coreArithmeticDef_2268 N q d t)) core_arithmetic_eq_lem_17460
    refine witt_subspace_mem_of_submodule_lem_8 ?_ h
    nlinarith [h_le_hyp_7238, h_le_hyp_13414, hγ, val_fld_5822]
  · have h_eq_hyp_9310 := abs_mem_lem_232 (witt_subspace_mem_lem_296 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p)
        (ι := MatrixLinearNs966 N q d × Fin d) (coreArithmeticDef_1244 N q t) 1 (MatrixLinearNs966.n' ρ₀, i)) (coreArithmeticDef_2268 N q d t)
    have h := witt_subspace_mem_of_submodule_lem_10 h_step_hyp_22448 (witt_subspace_mem_lem_190 core_arithmetic_eq_lem_17460 h_eq_hyp_9310)
    refine witt_subspace_mem_of_submodule_lem_8 ?_ h
    simp only [Pi.one_apply, mul_one, one_mul]
    nlinarith [h_le_hyp_7238, h_le_hyp_13414, hγ, val_fld_5822]
end h_step_hyp_11378

section main

theorem sum_mem_lem_40 {m N : ℕ} {P' : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin N => m + 1} {D L S0 w : ℝ}
    (c : Fin N → ℝ) (hP' : P' ∈ submoduleAbsDef_16 p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 D)
    (hfr : ∀ k, P' ∈ IsSubmoduleAbsLePred4 p _ (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_564 {k}) L) (hD : D ≤ N * L + S0)
    (hc1 : ∀ k, c k ≤ 1) :
    P' ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (fun k => w + c k) (w * D + (L * ∑ k, c k + S0)) := by
  refine supp_iff_lem_50.2 fun b hb => ?_
  have hd : ∀ k, L ≤ deg_ne_lem p (wittSubspaceDef_564 {k}) b := fun k => supp_iff_lem_72.1 (hfr k) b hb
  have h_sum_hyp_180 : ∑ k, deg_ne_lem p (wittSubspaceDef_564 {k}) b = D := by
    rw [← supp_iff_lem_32.1 hP' b hb, sum_eq_lem_272 1 b]
    simp
  rw [sum_eq_lem_272]
  have hk : ∀ k, (w + c k) * deg_ne_lem p (wittSubspaceDef_564 {k}) b ≤
      w * deg_ne_lem p (wittSubspaceDef_564 {k}) b + (c k * L + (deg_ne_lem p (wittSubspaceDef_564 {k}) b - L)) :=
    fun k => by nlinarith [hd k, hc1 k]
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h_sum_hyp_180, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib,
    h_sum_hyp_180, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith

theorem witt_subspace_prop_lem_752 (hL : IsWittPrimeSuppLtPred) (hS : IsPrimeSuppCoeffEqZeroPred) (hR : IsWittPrimeInjNePred)
    (hT : IsWittTeichmullerPrimeExistsPred)
    (hF : IsWittMatrixDetNeZeroPred4) : IsWittMatrixDetNeZeroPred14 := by
  intro N q d t u hN hd p _ hpk R _ σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ diff_det_eq_of_matrix_lem_6 c h' hc hh' i a P γ hP hγ hfr
  classical
  by_cases hP0 : P = 0
  · refine ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, ?_⟩
    rw [hP0, wittDef_66, map_zero, mul_zero, sub_zero]
    exact Submodule.zero_mem _
  obtain ⟨W, h_eq_hyp_6150, hWs⟩ := hT p (MatrixLinearNs370.AlgClosureLoc6 p) N (coreArithmeticDef_1244 N q t) P γ hP
  have h_eq_hyp_6150 := h_eq_hyp_6150 hP0
  have h_le_hyp_8336 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := Finset.nonempty_of_ne_empty (mt MvPolynomial.support_eq_empty.1 hP0)
    rw [← supp_iff_lem_32.1 hP b hb]
    exact witt_subspace_le_lem_98 (fun _ => zero_le_one) b
  have h_step_hyp_51620 : ∀ f : Fin (coreArithmeticDef_430 N q d t * coreArithmeticDef_2268 N q d t) → Fin d,
      ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card = coreArithmeticDef_430 N q d t * coreArithmeticDef_2268 N q d t := fun f => by
    rw [← Finset.card_eq_sum_card_fiberwise (fun k _ => Finset.mem_univ (f k))]
    simp
  have h_step_hyp_29824 : ∀ f : Fin (coreArithmeticDef_430 N q d t * coreArithmeticDef_2268 N q d t) → Fin d, ∃ ρ,
      (coreArithmeticDef_1244 N q t + 1) * coreArithmeticDef_1994 N q d t + coreArithmeticDef_2268 N q d t ≤ (Finset.univ.filter fun k => f k = ρ).card := by
    intro f
    by_contra hcon
    push_neg at hcon
    have h1 : ∑ ρ, (Finset.univ.filter fun k => f k = ρ).card <
        ∑ h_step_hyp_38662 : Fin d, ((coreArithmeticDef_1244 N q t + 1) * coreArithmeticDef_1994 N q d t + coreArithmeticDef_2268 N q d t) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun ρ _ => hcon ρ
    rw [h_step_hyp_51620 f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, witt_subspace_le_lem_120] at h1
    exact lt_irrefl _ h1
  choose ρ₀ h_le_hyp_2296 using h_step_hyp_29824
  have he1 := witt_subspace_le_lem_528 N q t hd
  have heR : (0 : ℝ) < coreArithmeticDef_430 N q d t := by exact_mod_cast he1
  have val_fld_1524 : (4 : ℝ) + 4 * d * N ≤ coreArithmeticDef_2268 N q d t := by exact_mod_cast witt_subspace_le_lem_318 N q d t
  have h_eq_hyp_4600 := witt_subspace_le_lem_1140 N q d t
  have h_le_hyp_13414 : (coreArithmeticDef_2268 N q d t : ℝ) * (coreArithmeticDef_430 N q d t + 1) + coreArithmeticDef_1994 N q d t + 1 ≤ artinGaloisDef_1394 N q d t := by
    exact_mod_cast h_eq_hyp_4600
  have h_le_hyp_12310 : γ ≤ coreArithmeticDef_1994 N q d t := hγ
  have h_eq_hyp_7286 : (coreArithmeticDef_1994 N q d t : ℝ) = N * (kappa9 N q t + kappa8 N q) * coreArithmeticDef_2268 N q d t := by
    unfold coreArithmeticDef_1994; push_cast; ring
  refine ⟨∑ f, wittMatrixDef_14 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i (ρ₀ f)
    (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun f _ => ?_
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := witt_subspace_prop_of_witt_matrix_lem_14 N q d t hL hR σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i (ρ₀ f) a P 1 1 (fun _ => 1) 2 1 1
      (((coreArithmeticDef_1244 N q t : ℝ) + 1) * γ) rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => by norm_num)
          (by norm_num)
      (by norm_num) (fun l => by rw [witt_matrix_abs_lt_lem]; simp) (by norm_num)
      (by rw [witt_matrix_abs_lt_lem]; exact artin_galois_mem_lem_1048
            (witt_subspace_mem_lem_368 hS (witt_subspace_mem_of_witt_matrix_lem_12 hL _ hP)))
    have h := witt_subspace_prop_of_witt_matrix_lem_8 N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i (ρ₀ f) _ W a P 1 1 1 _
        (fun _ => rfl) rfl polynomial_rings_le_of_mvpoly_poly_lem_152 (h_step_hyp_51620 f)
    refine witt_subspace_mem_lem_468 ?_ h
    have h_mem_hyp_1064 : coreArithmeticDef_2268 N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by have := h_le_hyp_2296 f; omega
    have h_le_hyp_9018 : (coreArithmeticDef_1244 N q t + 1) * W ≤ p ^ coreArithmeticDef_1244 N q
        t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - coreArithmeticDef_2268 N q d t) := by
      have h1 : (W : ℝ) ≤ coreArithmeticDef_1994 N q d t * (p : ℝ) ^ coreArithmeticDef_1244 N q t := by
        rw [h_eq_hyp_6150]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have h_eq_hyp_8490 : W ≤ coreArithmeticDef_1994 N q d t * p ^ coreArithmeticDef_1244 N q t := by exact_mod_cast h1
      have h2 : (coreArithmeticDef_1244 N q t + 1) * coreArithmeticDef_1994 N q d t ≤
          (Finset.univ.filter fun k => f k = ρ₀ f).card - coreArithmeticDef_2268 N q d t := by
        have := h_le_hyp_2296 f; omega
      calc (coreArithmeticDef_1244 N q t + 1) * W ≤ (coreArithmeticDef_1244 N q t + 1) * (coreArithmeticDef_1994 N q d t * p ^ coreArithmeticDef_1244 N q t) :=
            Nat.mul_le_mul_left _ h_eq_hyp_8490
        _ = p ^ coreArithmeticDef_1244 N q t * ((coreArithmeticDef_1244 N q t + 1) * coreArithmeticDef_1994 N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have schemes_curves_mem_lem_272 := witt_subspace_eq_lem_1826 h_eq_hyp_6150 h_mem_hyp_1064 h_le_hyp_9018
    have e1 : ((p ^ coreArithmeticDef_1244 N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - coreArithmeticDef_2268 N q d t) - (coreArithmeticDef_1244 N
        q t + 1) * W : ℕ) : ℝ) *
        (1 / (p : ℝ) ^ coreArithmeticDef_1244 N q t) = ((Finset.univ.filter fun k => f k = ρ₀ f).card : ℝ) - coreArithmeticDef_2268
            N q d t -
          ((coreArithmeticDef_1244 N q t : ℝ) + 1) * γ := by rw [mul_one_div, schemes_curves_mem_lem_272]
    rw [e1]
    push_cast
    nlinarith [h_le_hyp_13414, h_le_hyp_12310, h_le_hyp_8336]
  · refine Submodule.sum_mem _ fun f _ => ?_
    set A : ℝ := ((kappa11 N q d t : ℕ) : ℝ) with hA
    set t0 : ℝ := 1 / (2 * (coreArithmeticDef_430 N q d t : ℝ)) with matrix_linear_exists_lem_1318
    have hA1 : (1 : ℝ) ≤ A := by
      have h : 1 ≤ kappa11 N q d t := by unfold kappa11; omega
      rw [hA]; exact_mod_cast h
    have h_step_hyp_12604 : t0 * coreArithmeticDef_430 N q d t = 1 / 2 := by rw [matrix_linear_exists_lem_1318]; field_simp
    have h_lt_hyp_1248 : 0 < t0 := by rw [matrix_linear_exists_lem_1318]; positivity
    set h_step_hyp_41918 : ℝ := ((coreArithmeticDef_1244 N q t : ℝ) + 1) * (2 * A + t0) * γ +
      ((kappa9 N q t : ℝ) * coreArithmeticDef_2268 N q d t * ∑ k, c (ρ₀ f) k + N * kappa8 N q * coreArithmeticDef_2268 N q d t) with h_step_hyp_57196
    have hP' := witt_subspace_mem_of_witt_matrix_lem_12 hL (wittMatrixWittDef_2 p N q d σ B i (val_fld_3768 (ρ₀ f))) hP
    have h_mem_hyp_2872 : wittMatrixDef_36 p N q d t σ B i (val_fld_3768 (ρ₀ f)) P ∈ IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p)
        (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) : Fin (N + 1) → ℝ) h_step_hyp_41918 := by
      refine witt_subspace_mem_lem_532 hS _ ?_
      have hw : (fun k : Fin N => (coreArithmeticDef_1244 N q t :
          ℝ) * (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) :
          Fin (N + 1) → ℝ) 0 + (Fin.cases (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0) :
              Fin (N + 1) → ℝ) k.succ) =
          fun k => ((coreArithmeticDef_1244 N q t : ℝ) + 1) * (2 * A + t0) + c (ρ₀ f) k := by
        funext k; simp only [Fin.cases_zero, Fin.cases_succ]; ring
      rw [hw]
      have h := sum_mem_lem_40 (w := ((coreArithmeticDef_1244 N q t : ℝ) + 1) * (2 * A + t0)) (c (ρ₀ f)) hP'
        (L := (kappa9 N q t : ℝ) * coreArithmeticDef_2268 N q d t) (S0 := N * kappa8 N q * coreArithmeticDef_2268 N q d t)
        (fun k => by have := hfr (val_fld_3768 (ρ₀ f)) k; push_cast at this; exact this)
        (by rw [h_eq_hyp_7286] at h_le_hyp_12310; nlinarith) (fun k => (hc (ρ₀ f) k).2)
      refine witt_subspace_mem_lem_468 (le_of_eq ?_) h
      rw [h_step_hyp_57196]
      try ring
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := witt_subspace_prop_of_witt_matrix_lem_14 N q d t hL hR σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i (ρ₀ f) a P
      (fun x => absSumDef_10 N q d t c h' x.1) (2 * A + t0) (fun k => 2 * A + c (ρ₀ f) k + t0)
          (2 * A + t0 + 2) 2
      (2 * A + t0 - 2 * d * N) h_step_hyp_41918 rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun k => by linarith [(hc (ρ₀ f) k).2]) (le_refl _) (by linarith)
      (fun l => by
        rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
        · simp only [Fin.cases_zero]; nlinarith
              [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]
        · simp only [Fin.cases_succ]; linarith [(hc (ρ₀ f) k).1])
      (by nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) N]) h_mem_hyp_2872
    have h := witt_subspace_prop_of_witt_matrix_lem_8 N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i (ρ₀ f) _ W a P
        (fun x => absSumDef_10 N q d t c h' x.1)
      (2 * A + t0) (3 * A - ((kappa9 N q t : ℝ) * ∑ k, c (ρ₀ f) k + N * kappa8 N q) + t0) _
          (fun _ => rfl) rfl polynomial_rings_le_of_mvpoly_poly_lem_152 (h_step_hyp_51620 f)
    refine witt_subspace_mem_lem_468 ?_ h
    rw [witt_subspace_eq_lem_2122 N q t u hd h']
    have h_mem_hyp_1064 : coreArithmeticDef_2268 N q d t ≤ (Finset.univ.filter fun k => f k = ρ₀ f).card := by have := h_le_hyp_2296 f; omega
    have h_le_hyp_9018 : (coreArithmeticDef_1244 N q t + 1) * W ≤ p ^ coreArithmeticDef_1244 N q
        t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - coreArithmeticDef_2268 N q d t) := by
      have h1 : (W : ℝ) ≤ coreArithmeticDef_1994 N q d t * (p : ℝ) ^ coreArithmeticDef_1244 N q t := by
        rw [h_eq_hyp_6150]; exact mul_le_mul_of_nonneg_right hγ (by positivity)
      have h_eq_hyp_8490 : W ≤ coreArithmeticDef_1994 N q d t * p ^ coreArithmeticDef_1244 N q t := by exact_mod_cast h1
      have h2 : (coreArithmeticDef_1244 N q t + 1) * coreArithmeticDef_1994 N q d t ≤
          (Finset.univ.filter fun k => f k = ρ₀ f).card - coreArithmeticDef_2268 N q d t := by
        have := h_le_hyp_2296 f; omega
      calc (coreArithmeticDef_1244 N q t + 1) * W ≤ (coreArithmeticDef_1244 N q t + 1) * (coreArithmeticDef_1994 N q d t * p ^ coreArithmeticDef_1244 N q t) :=
            Nat.mul_le_mul_left _ h_eq_hyp_8490
        _ = p ^ coreArithmeticDef_1244 N q t * ((coreArithmeticDef_1244 N q t + 1) * coreArithmeticDef_1994 N q d t) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have schemes_curves_mem_lem_272 := witt_subspace_eq_lem_1826 h_eq_hyp_6150 h_mem_hyp_1064 h_le_hyp_9018
    have e1 : ((p ^ coreArithmeticDef_1244 N q t * ((Finset.univ.filter fun k => f k = ρ₀ f).card - coreArithmeticDef_2268 N q d t) - (coreArithmeticDef_1244 N
        q t + 1) * W : ℕ) : ℝ) *
        ((2 * A + t0) / (p : ℝ) ^ coreArithmeticDef_1244 N q t) =
            (((Finset.univ.filter fun k => f k = ρ₀ f).card : ℝ) - coreArithmeticDef_2268 N q d t -
          ((coreArithmeticDef_1244 N q t : ℝ) + 1) * γ) * (2 * A + t0) := by rw [← schemes_curves_mem_lem_272]; ring
    rw [e1, h_step_hyp_57196, ← hA]
    push_cast
    have h_le_hyp_7238 : (coreArithmeticDef_430 N q d t : ℝ) * coreArithmeticDef_2268 N q d t * t0 = coreArithmeticDef_2268 N q d t / 2 := by
      rw [mul_comm (coreArithmeticDef_430 N q d t : ℝ), mul_assoc, mul_comm (coreArithmeticDef_430 N q d t : ℝ) t0, h_step_hyp_12604]; ring
    linarith [h_le_hyp_7238, val_fld_1524]
  · have IsConvexMeasureExistsPred82 : (∑ ρ, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
        (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i))) ^ (coreArithmeticDef_430 N q d t * coreArithmeticDef_2268 N q d t) =
        ∑ f : Fin (coreArithmeticDef_430 N q d t * coreArithmeticDef_2268 N q d t) → Fin d, ∏ ρ,
            IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1)
          (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i)) ^ (Finset.univ.filter fun k => f k = ρ).card := by
      rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_fiberwise Finset.univ f]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [Finset.prod_congr rfl (fun k hk => by rw [(Finset.mem_filter.1 hk).2]), Finset.prod_const]
    have coreArithmeticDef_2274 : wittDef_66 p N q d t (coreArithmeticDef_1244 N q t + 1) i a P - ∑ f,
        wittMatrixDef_14 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i (ρ₀ f)
        (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P =
        (IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
            (X (MatrixLinearNs966.IsSuppAbsLePred, i)) ^ coreArithmeticDef_2268 N q d t -
          ((∑ ρ, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
              (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i))) ^
            coreArithmeticDef_430 N q d t * IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
              (X (MatrixLinearNs966.mvpolyPolyDef_720, i))) ^ coreArithmeticDef_2268 N q d t) *
          ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1)
              (wittDef_112 p N q d (coreArithmeticDef_1244 N q t + 1) i a) P +
        ∑ f : Fin (coreArithmeticDef_430 N q d t * coreArithmeticDef_2268 N q d t) → Fin d,
          ((∏ ρ, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
            (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i)) ^ (Finset.univ.filter fun k => f k = ρ).card) *
            IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.mvpolyPolyDef_720, i)) ^
              coreArithmeticDef_2268 N q d t *
            ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : Fin N => coreArithmeticDef_1244 N q t + 1)
                (wittDef_112 p N q d (coreArithmeticDef_1244 N q t + 1) i a) P -
          wittMatrixDef_14 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i (ρ₀ f)
              (fun ρ => (Finset.univ.filter fun k => f k = ρ).card) W a P) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← IsConvexMeasureExistsPred82, wittDef_66, mul_pow, ← pow_mul]
      ring
    rw [coreArithmeticDef_2274]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ =>
        witt_subspace_prop_of_witt_matrix_lem_10 N q d t u hL hS hF σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i
      (ρ₀ f) _ W a P γ (diff_det_eq_of_matrix_lem_6 i (val_fld_3768 (ρ₀ f))) hP h_le_hyp_8336 hγ h_eq_hyp_6150 hWs (h_le_hyp_2296 f) (h_step_hyp_51620 f))
    have hx : IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.IsSuppAbsLePred, i)) ∈
        IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((coreArithmeticDef_430 N q d t : ℝ) + 1) :=
      witt_subspace_mem_lem_468 (by simp only [Pi.one_apply]; linarith)
          (witt_subspace_mem_lem_296 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ι := MatrixLinearNs966 N q d × Fin d)
              (coreArithmeticDef_1244 N q t) 1 _)
    have hs : ∑ ρ, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
        (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i)) ∈
        IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 := Submodule.sum_mem _ fun ρ _ =>
      witt_subspace_mem_lem_468 (by simp only [Pi.one_apply]; rfl)
          (witt_subspace_mem_lem_296 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (ι := MatrixLinearNs966 N q d × Fin d)
              (coreArithmeticDef_1244 N q t) 1 _)
    have hy : (∑ ρ, IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
        (X (MatrixLinearNs966.tensor_liouville_eq_lem ρ, i))) ^ coreArithmeticDef_430 N q d t *
          IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p) (X (MatrixLinearNs966.mvpolyPolyDef_720, i)) ∈
        IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((coreArithmeticDef_430 N q d t : ℝ) + 1) :=
      witt_subspace_mem_lem_468 (by simp only [Pi.one_apply, mul_one]; rfl)
        (witt_subspace_mem_lem_190 (abs_mem_lem_232 hs (coreArithmeticDef_430 N q d t)) (witt_subspace_mem_lem_296 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p)
            (ι := MatrixLinearNs966 N q d × Fin d) (coreArithmeticDef_1244 N q t) 1 (MatrixLinearNs966.mvpolyPolyDef_720, i)))
    have h := witt_subspace_mem_of_submodule_lem_42 (by positivity) hx hy
        (witt_subspace_mem_of_witt_lem_4 N q d t hL i a (artin_galois_mem_lem_1048 hP))
      (sum_eq_of_witt_matrix_lem_2 N q d t u σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i) (coreArithmeticDef_2268 N q d t)
    refine witt_subspace_mem_of_submodule_lem_8 ?_ h
    nlinarith [h_le_hyp_13414, h_le_hyp_12310, h_le_hyp_8336]
end main

theorem witt_subspace_eq_lem_3414 : IsWittMatrixDetNeZeroPred14 :=
  witt_subspace_prop_lem_752 witt_subspace_eq_lem_3132 witt_subspace_mem_lem_398 sum_mem_lem_772 supp_mem_lem_82
      det_eq_lem_68


end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
