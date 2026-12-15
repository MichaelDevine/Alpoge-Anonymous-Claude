module

public import Mathlib

@[expose] public section

open scoped OnePoint
open Matrix
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs1198

variable {K : Type*} [Field K]

def rep : OnePoint K → Fin 2 → K
  | OnePoint.infty => ![1, 0]
  | (s : K) => ![s, 1]

@[simp] theorem core_arithmetic_eq_lem_3634 : rep (∞ : OnePoint K) = ![1, 0] := rfl
@[simp] theorem artin_galois_iff_lem_880 (s : K) : rep (s : OnePoint K) = ![s, 1] := rfl

def finrankSubmoduleMatrixDef (x y : Fin 2 → K) : K := x 0 * y 1 - x 1 * y 0

theorem core_arithmetic_iff_lem_318 {s t : OnePoint K} : finrankSubmoduleMatrixDef (rep s) (rep t) = 0 ↔ s = t := by
  induction s using OnePoint.rec <;> induction t using OnePoint.rec <;> simp [finrankSubmoduleMatrixDef, sub_eq_zero]

theorem matrix_det_eq_lem_24 (r : K) (x y : Fin 2 → K) : finrankSubmoduleMatrixDef (r • x) y = r * finrankSubmoduleMatrixDef x y := by
  simp only [finrankSubmoduleMatrixDef, Pi.smul_apply, smul_eq_mul]
  ring

theorem det_eq_of_matrix_lem_34 (M : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → K) :
    finrankSubmoduleMatrixDef (M *ᵥ x) (M *ᵥ y) = M.det * finrankSubmoduleMatrixDef x y := by
  simp only [finrankSubmoduleMatrixDef, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

variable [DecidableEq K]

theorem core_arithmetic_ne_zero_lem_574 (γ : GL (Fin 2) K) (c : OnePoint K) :
    ∃ r : K, r ≠ 0 ∧ γ.val *ᵥ rep c = r • rep (γ • c) := by
  have hrep : ∀ c : OnePoint K, ∃ h, OnePoint.equivProjectivization K c = Projectivization.mk K (rep c) h :=
    fun c => by
      induction c using OnePoint.rec
      · exact ⟨_, OnePoint.equivProjectivization_apply_infinity K⟩
      · exact ⟨_, OnePoint.equivProjectivization_apply_coe K _⟩
  obtain ⟨h₁, e₁⟩ := hrep c
  obtain ⟨h₂, e₂⟩ := hrep (γ • c)
  rw [OnePoint.equivProjectivization_smul, e₁, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff] at e₂
  obtain ⟨r, hr⟩ := e₂
  exact ⟨r, r.ne_zero, hr.symm⟩

theorem core_arithmetic_eq_lem_1662 {γ : GL (Fin 2) K} {c d : OnePoint K} {r : K}
    (h : γ.val *ᵥ rep c = r • rep d) : γ • c = d := by
  obtain ⟨r', hr', h'⟩ := core_arithmetic_ne_zero_lem_574 γ c
  have hw : finrankSubmoduleMatrixDef (r' • rep (γ • c)) (rep d) = 0 := by
    rw [← h', h, matrix_det_eq_lem_24]
    simp [finrankSubmoduleMatrixDef, mul_comm]
  rw [matrix_det_eq_lem_24] at hw
  exact core_arithmetic_iff_lem_318.1 ((mul_eq_zero.1 hw).resolve_left hr')

theorem core_arithmetic_eq_lem_15594 {s t u : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    ∃ γ : GL (Fin 2) K, γ • (∞ : OnePoint K) = s ∧ γ • ((0 : K) : OnePoint K) = t ∧
      γ • ((1 : K) : OnePoint K) = u := by
  have hst : finrankSubmoduleMatrixDef (rep s) (rep t) ≠ 0 := fun h => h₁ (core_arithmetic_iff_lem_318.1 h)
  have ha : finrankSubmoduleMatrixDef (rep u) (rep t) ≠ 0 := fun h => h₃ (core_arithmetic_iff_lem_318.1 h).symm
  have hb : finrankSubmoduleMatrixDef (rep s) (rep u) ≠ 0 := fun h => h₂ (core_arithmetic_iff_lem_318.1 h)
  set a := finrankSubmoduleMatrixDef (rep u) (rep t) with ha'
  set b := finrankSubmoduleMatrixDef (rep s) (rep u) with hb'
  let M : Matrix (Fin 2) (Fin 2) K := !![a * rep s 0, b * rep t 0; a * rep s 1, b * rep t 1]
  have diff_det_eq_of_matrix_lem_6 : M.det ≠ 0 := by
    have : M.det = a * b * finrankSubmoduleMatrixDef (rep s) (rep t) := by
      simp only [M, det_fin_two_of, finrankSubmoduleMatrixDef]
      ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero ha hb) hst
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M diff_det_eq_of_matrix_lem_6, core_arithmetic_eq_lem_1662 (r := a) ?_,
    core_arithmetic_eq_lem_1662 (r := b) ?_, core_arithmetic_eq_lem_1662 (r := finrankSubmoduleMatrixDef (rep s) (rep t)) ?_⟩
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct]
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct]
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct, ha', hb', finrankSubmoduleMatrixDef] <;> ring

theorem core_arithmetic_eq_lem_13988 {s t u s' t' u' : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ γ : GL (Fin 2) K, γ • s = s' ∧ γ • t = t' ∧ γ • u = u' := by
  obtain ⟨γ, rfl, rfl, rfl⟩ := core_arithmetic_eq_lem_15594 h₁ h₂ h₃
  obtain ⟨γ', rfl, rfl, rfl⟩ := core_arithmetic_eq_lem_15594 h₁' h₂' h₃'
  exact ⟨γ' * γ⁻¹, by simp [mul_smul], by simp [mul_smul], by simp [mul_smul]⟩

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs1198
