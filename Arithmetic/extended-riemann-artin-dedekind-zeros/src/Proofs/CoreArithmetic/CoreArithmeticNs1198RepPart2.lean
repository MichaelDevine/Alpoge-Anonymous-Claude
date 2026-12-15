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
  cases s <;> cases t <;> simp [finrankSubmoduleMatrixDef, sub_eq_zero]

theorem matrix_det_eq_lem_24 (r : K) (x y : Fin 2 → K) : finrankSubmoduleMatrixDef (r • x) y = r * finrankSubmoduleMatrixDef x y := by
  simp only [finrankSubmoduleMatrixDef, Pi.smul_apply, smul_eq_mul]; ring

theorem det_eq_of_matrix_lem_34 (M : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → K) :
    finrankSubmoduleMatrixDef (M *ᵥ x) (M *ᵥ y) = M.det * finrankSubmoduleMatrixDef x y := by
  simp [finrankSubmoduleMatrixDef, det_fin_two]; ring

private theorem core_arithmetic_ne_zero_lem_240 (c : OnePoint K) : rep c ≠ 0 := by
  cases c <;> simp [← List.ofFn_inj]

private theorem core_arithmetic_ne_zero_lem_448 (γ : GL (Fin 2) K) (c : OnePoint K) :
    γ.val *ᵥ rep c ≠ 0 := by
  simpa [Units.smul_def, smul_eq_mulVec] using (smul_ne_zero_iff_ne γ).mpr (core_arithmetic_ne_zero_lem_240 c)

variable [DecidableEq K]

private theorem core_arithmetic_eq_lem_15734 (c : OnePoint K) :
    OnePoint.equivProjectivization K c = Projectivization.mk K (rep c) (core_arithmetic_ne_zero_lem_240 c) := by
  cases c <;> rfl

private theorem artin_galois_eq_lem_8576 (γ : GL (Fin 2) K) (c : OnePoint K) :
    OnePoint.equivProjectivization K (γ • c) =
      Projectivization.mk K (γ.val *ᵥ rep c) (core_arithmetic_ne_zero_lem_448 γ c) := by
  rw [OnePoint.equivProjectivization_smul, core_arithmetic_eq_lem_15734, Projectivization.smul_mk]
  simp [Units.smul_def, smul_eq_mulVec]

theorem core_arithmetic_ne_zero_lem_574 (γ : GL (Fin 2) K) (c : OnePoint K) :
    ∃ r : K, r ≠ 0 ∧ γ.val *ᵥ rep c = r • rep (γ • c) := by
  have h := (artin_galois_eq_lem_8576 γ c).symm.trans (core_arithmetic_eq_lem_15734 (γ • c))
  obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 h
  refine ⟨r, fun h0 => core_arithmetic_ne_zero_lem_448 γ c ?_, hr.symm⟩
  rw [← hr, h0, zero_smul]

theorem core_arithmetic_eq_lem_1662 {γ : GL (Fin 2) K} {c d : OnePoint K} {r : K}
    (h : γ.val *ᵥ rep c = r • rep d) : γ • c = d := by
  apply (OnePoint.equivProjectivization K).injective
  rw [artin_galois_eq_lem_8576, core_arithmetic_eq_lem_15734, Projectivization.mk_eq_mk_iff']
  exact ⟨r, h.symm⟩

theorem core_arithmetic_eq_lem_15594 {s t u : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    ∃ γ : GL (Fin 2) K, γ • (∞ : OnePoint K) = s ∧ γ • ((0 : K) : OnePoint K) = t ∧
      γ • ((1 : K) : OnePoint K) = u := by
  set x := rep s; set y := rep t
  have hw : finrankSubmoduleMatrixDef x y ≠ 0 := fun h => h₁ (core_arithmetic_iff_lem_318.1 h)
  set a := finrankSubmoduleMatrixDef (rep u) y / finrankSubmoduleMatrixDef x y; set b := finrankSubmoduleMatrixDef x (rep u) / finrankSubmoduleMatrixDef x y
  let M : Matrix (Fin 2) (Fin 2) K := !![a * x 0, b * y 0; a * x 1, b * y 1]
  have hM : M.det ≠ 0 := by
    rw [show M.det = a * b * finrankSubmoduleMatrixDef x y by simp [M, det_fin_two, finrankSubmoduleMatrixDef]; ring]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (fun h => h₃ (core_arithmetic_iff_lem_318.1 h).symm) hw)
      (div_ne_zero (fun h => h₂ (core_arithmetic_iff_lem_318.1 h)) hw)) hw
  have key : ∀ i, a * x i + b * y i = rep u i := by
    intro i
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hw]
    fin_cases i <;> simp [finrankSubmoduleMatrixDef] <;> ring
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M hM, core_arithmetic_eq_lem_1662 (r := a) ?_,
    core_arithmetic_eq_lem_1662 (r := b) ?_, core_arithmetic_eq_lem_1662 (r := 1) ?_⟩ <;>
    ext i <;> fin_cases i <;> simp [M, key]
  all_goals exact Or.inl rfl

theorem core_arithmetic_eq_lem_13988 {s t u s' t' u' : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ γ : GL (Fin 2) K, γ • s = s' ∧ γ • t = t' ∧ γ • u = u' := by
  obtain ⟨α, rfl, rfl, rfl⟩ := core_arithmetic_eq_lem_15594 h₁ h₂ h₃
  obtain ⟨β, rfl, rfl, rfl⟩ := core_arithmetic_eq_lem_15594 h₁' h₂' h₃'
  exact ⟨β * α⁻¹, by simp [mul_smul]⟩

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs1198
