import Mathlib
import Proofs.PolynomialRings.PolynomialRingsNs360AlgebraicNumbers
import Proofs.ArtinGalois.PolynomialRingsNs360ComplexAnalytic42
import Proofs.CombinatoricsGraph.PMatrixLinearNs1222
import Proofs.MatrixLinear.JMatrixLinearNs120
import Proofs.MatrixLinear.HProd94
import Proofs.MatrixLinear.IMatrixLinear730

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.E

noncomputable section

def mvpolyPolyDef_906 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (F : MvPolynomial (Fin n) K) : Set (Fin n → ℂ) :=
  {x | x ∈ mvpolyPolyDef_1024 p ∧ MvPolynomial.aeval x F = 0}

def toC {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K) : Fin n → ℂ :=
  fun k => algebraMap K ℂ (y k)

def IsAbsExistsPred224 {n : ℕ} (C : CoreArithmeticNs2430 n) (i k i' k' : Fin n) (X : ℝ) : Set (Fin n → ℂ) :=
  {x | x ∈ C.V ∧ ∃ N N' : ℕ, (N : ℝ) ≤ X ∧ (N' : ℝ) ≤ X ∧ MatrixLinearNs100 N x i k ∧ MatrixLinearNs100 N' x i' k'}

def IsMvpolyPolyTotDegExistsPred6 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ F : MvPolynomial (Fin n) K, F ∉ p →
          (mvpolyPolyDef_906 p F).Finite ∧ ∀ x ∈ mvpolyPolyDef_906 p F, ∃ y ∈ IsMvpolyPolyIdealEqZeroPred6 p, x = toC y

def IsMvpolyPolyTotDegLePred10 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∃ C : CoreArithmeticNs2430 n, C.V = mvpolyPolyDef_1024 p ∧
          (∀ k : Fin n, k ∈ C.S ↔ ∀ a : K, MvPolynomial.X k - MvPolynomial.C a ∉ p) ∧
            ∀ k : Fin n, k ∉ C.S → ∃ a : K, C.c k = algebraMap K ℂ a

def CoreArithmeticNs3744 : Prop := IsMvpolyPolyTotDegExistsPred6 ∧ IsMvpolyPolyTotDegLePred10

def EuclideanPlaneR2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ T : Finset (Fin n), IsMvpolyPolyPropPred132 T p →
          ∀ C : CoreArithmeticNs2430 n, C.V = mvpolyPolyDef_1024 p → ∀ P : ArtinGaloisNs1844 n, Over P C → Indep P (C.S ∩ T)

def IsPolynomialRingsExistsPred82 : Prop :=
  ∀ (n : ℕ) (C : CoreArithmeticNs2430 n) (i k i' k' : Fin n), s(i, k) ≠ s(i', k') →
    (∀ P : ArtinGaloisNs1844 n, Over P C → Indep P (PolynomialRingsNs360.H.CoreArithmeticNs38 C.S i k i' k')) →
    (∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∉ C.S → ¬ IsCM (C.c a)) →
    (∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), ∀ b ∈ ({i, k, i', k'} : Finset (Fin n)),
      a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ IsPolynomialRingsExistsPred266 N (C.c a) (C.c b)) →
    ∀ ε : ℝ, 0 < ε → ∃ C0 : ℝ, ∀ X : ℝ, 1 ≤ X →
      (IsAbsExistsPred224 C i k i' k' X).Finite ∧ ((IsAbsExistsPred224 C i k i' k' X).ncard : ℝ) ≤ C0 * X ^ ε

def PolynomialRingsNs606 : Prop := IsPolynomialRingsExistsPred82

def IsPolynomialRingsEqPred144 : Prop := CoreArithmeticNs3744 → EuclideanPlaneR2 → IsPolynomialRingsExistsPred82 → PolynomialRingsNs360.MvpolyPolyIdealStruct166

def IsPolynomialRingsEqPred1210 : Prop := CoreArithmeticNs3744 ∧ EuclideanPlaneR2 ∧ PolynomialRingsNs606

def IsPolynomialRingsEqPred634 : Prop :=
  PolynomialRingsNs360.I.MatrixLinearNs1428 → PolynomialRingsNs360.J.IsPolyIffPred → PolynomialRingsNs360.J.IsMatrixLinearEqPred152 → PolynomialRingsNs360.J.IsMatrixLinearEqPred1368 → PolynomialRingsNs360.P.ConvexMeasureNs1344 → PolynomialRingsNs360.P.CoreArithmeticNs820 → IsMvpolyPolyTotDegExistsPred6 → EuclideanPlaneR2

def IsMvpolyPolyIdealEqPred22 : Prop :=
  PolynomialRingsNs360.P.PolynomialRingsNs612 → PolynomialRingsNs360.J.IsMatrixLinearEqPred152 → PolynomialRingsNs360.J.IsMatrixLinearEqPred1368 → PolynomialRingsNs360.J.IsMatrixLinearEqPred882 → PolynomialRingsNs360.H.PolynomialRingsNs128 → IsPolynomialRingsExistsPred82

theorem polynomial_rings_eq_of_mvpoly_poly_lem_44 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : CoreArithmeticNs2430 n) (hC : C.V = mvpolyPolyDef_1024 p)
    (i k i' k' : Fin n) (X : ℝ) : mvpolyPolyDef_448 p i k i' k' X = IsAbsExistsPred224 C i k i' k' X := by
  unfold mvpolyPolyDef_448 IsAbsExistsPred224
  rw [hC]

theorem polynomial_rings_subset_lem_66 {n : ℕ} (C : CoreArithmeticNs2430 n) (i k i' k' : Fin n) {X X' : ℝ} (h : X ≤ X') :
    IsAbsExistsPred224 C i k i' k' X ⊆ IsAbsExistsPred224 C i k i' k' X' := by
  rintro x ⟨hx, N, N', hN, hN', hr, hr'⟩
  exact ⟨hx, N, N', hN.trans h, hN'.trans h, hr, hr'⟩

theorem polynomial_rings_eq_lem_3524 {n : ℕ} (C : CoreArithmeticNs2430 n) (i k i' k' : Fin n) {X : ℝ} (h : X < 1) :
    IsAbsExistsPred224 C i k i' k' X = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, N, N', hN, -, hr, -⟩
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hr.matrix_linear_le_lem_14
  linarith

theorem polynomial_rings_mem_of_mvpoly_poly_lem_192 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : CoreArithmeticNs2430 n) (hC : C.V = mvpolyPolyDef_1024 p)
    (y : Fin n → K) (hy : y ∈ IsMvpolyPolyIdealEqZeroPred6 p) : toC y ∈ C.V := by
  rw [hC]
  exact artin_galois_mem_of_mvpoly_poly_lem_48 p y hy

theorem polynomial_rings_eq_of_mvpoly_poly_lem_486 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (C : CoreArithmeticNs2430 n) (hC : C.V = mvpolyPolyDef_1024 p)
    (y : Fin n → K) (hy : y ∈ IsMvpolyPolyIdealEqZeroPred6 p) (a : Fin n) (ha : a ∉ C.S) :
    algebraMap K ℂ (y a) = C.c a :=
  C.const a ha (toC y) (polynomial_rings_mem_of_mvpoly_poly_lem_192 p C hC y hy)

theorem polynomial_rings_eq_lem_2102 : IsPolynomialRingsEqPred144 := by
  intro val_fld_2826 val_fld_1674 h_step_hyp_31332 K h_step_hyp_48996 h_eq_hyp_8884 iA n p hp hdim i k i' k' coeff_ne_zero_of_val_lem h_le_hyp_12420 ε hε
  obtain ⟨C, h_step_hyp_40454, -, -⟩ := val_fld_2826.2 K n p hp hdim
  have h_step_hyp_26658 : ∀ P : ArtinGaloisNs1844 n, Over P C → Indep P (PolynomialRingsNs360.H.CoreArithmeticNs38 C.S i k i' k') :=
    fun P hP => val_fld_1674 K n p hp hdim {i, k, i', k'} h_le_hyp_12420 C h_step_hyp_40454 P hP
  have h_step_hyp_39844 : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∉ C.S → ¬ IsCM (C.c a) := by
    intro a ha haS abs_eq_lem_1044
    obtain ⟨y, hy, hy'⟩ := h_le_hyp_12420.1 a ha (C.c a) abs_eq_lem_1044
    exact hy' (polynomial_rings_eq_of_mvpoly_poly_lem_486 p C h_step_hyp_40454 y hy a haS)
  have h_lt_hyp_276 : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), ∀ b ∈ ({i, k, i', k'} : Finset (Fin n)),
      a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ IsPolynomialRingsExistsPred266 N (C.c a) (C.c b) := by
    intro a ha b hb haS h_le_hyp_6578 hab N hN
    obtain ⟨y, hy, hy'⟩ := h_le_hyp_12420.2 a ha b hb N hab
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_486 p C h_step_hyp_40454 y hy a haS, polynomial_rings_eq_of_mvpoly_poly_lem_486 p C h_step_hyp_40454 y hy b h_le_hyp_6578] at hy'
    exact hy' hN
  obtain ⟨C0, val_fld_5594⟩ := h_step_hyp_31332 n C i k i' k' coeff_ne_zero_of_val_lem h_step_hyp_26658 h_step_hyp_39844 h_lt_hyp_276 ε hε
  refine ⟨C0, fun X hX => ?_⟩
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_44 p C h_step_hyp_40454]
  exact val_fld_5594 X hX

theorem polynomial_rings_exists_lem_502 : ∃ (C : CoreArithmeticNs2430 1) (P : ArtinGaloisNs1844 1), Over P C :=
  ⟨PolynomialRingsNs360.I.matrixLinearDef_656, PolynomialRingsNs360.I.matrixLinearDef_966, PolynomialRingsNs360.I.matrix_linear_eq_lem_4552⟩

end

end PolynomialRingsNs360.E
