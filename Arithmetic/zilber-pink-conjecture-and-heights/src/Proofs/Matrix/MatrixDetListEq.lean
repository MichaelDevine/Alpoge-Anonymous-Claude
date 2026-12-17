module

public import Mathlib

@[expose] public section

open scoped OnePoint
open Matrix
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2149

variable {K : Type*} [Field K]

def rep : OnePoint K → Fin 2 → K
  | OnePoint.infty => ![1, 0]
  | (s : K) => ![s, 1]

@[simp] theorem aux_eq_lem_2485 : rep (∞ : OnePoint K) = ![1, 0] := rfl

@[simp] theorem aux_eq_lem_16547 (s : K) : rep (s : OnePoint K) = ![s, 1] := rfl

def aux_sym_245 (x y : Fin 2 → K) : K := x 0 * y 1 - x 1 * y 0

theorem aux_iff_lem_569 {s t : OnePoint K} : aux_sym_245 (rep s) (rep t) = 0 ↔ s = t := by
  cases s <;> cases t <;> simp [aux_sym_245, sub_eq_zero]

theorem aux_eq_lem_1229 (r : K) (x y : Fin 2 → K) : aux_sym_245 (r • x) y = r * aux_sym_245 x y := by
  simp only [aux_sym_245, Pi.smul_apply, smul_eq_mul]; ring

theorem eq_of_matrix_lem_189 (M : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → K) :
    aux_sym_245 (M *ᵥ x) (M *ᵥ y) = M.det * aux_sym_245 x y := by
  simp [aux_sym_245, det_fin_two]; ring

private theorem aux_ne_zero_lem_338 (c : OnePoint K) : rep c ≠ 0 := by
  cases c <;> simp [← List.ofFn_inj]

private theorem aux_ne_zero_lem_649 (γ : GL (Fin 2) K) (c : OnePoint K) :
    γ.val *ᵥ rep c ≠ 0 := by
  simpa [Units.smul_def, smul_eq_mulVec] using (smul_ne_zero_iff_ne γ).mpr (aux_ne_zero_lem_338 c)

variable [DecidableEq K]

private theorem aux_eq_lem_10152 (c : OnePoint K) :
    OnePoint.equivProjectivization K c = Projectivization.mk K (rep c) (aux_ne_zero_lem_338 c) := by
  cases c <;> rfl

private theorem aux_lem_27042 (γ : GL (Fin 2) K) (c : OnePoint K) :
    OnePoint.equivProjectivization K (γ • c) =
      Projectivization.mk K (γ.val *ᵥ rep c) (aux_ne_zero_lem_649 γ c) := by
  rw [OnePoint.equivProjectivization_smul, aux_eq_lem_10152, Projectivization.smul_mk]
  simp [Units.smul_def, smul_eq_mulVec]

theorem aux_ne_zero_lem_876 (γ : GL (Fin 2) K) (c : OnePoint K) :
    ∃ r : K, r ≠ 0 ∧ γ.val *ᵥ rep c = r • rep (γ • c) := by
  have h := (aux_lem_27042 γ c).symm.trans (aux_eq_lem_10152 (γ • c))
  obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 h
  refine ⟨r, fun h0 => aux_ne_zero_lem_649 γ c ?_, hr.symm⟩
  rw [← hr, h0, zero_smul]

theorem aux_eq_lem_1189 {γ : GL (Fin 2) K} {c d : OnePoint K} {r : K}
    (h : γ.val *ᵥ rep c = r • rep d) : γ • c = d := by
  apply (OnePoint.equivProjectivization K).injective
  rw [aux_lem_27042, aux_eq_lem_10152, Projectivization.mk_eq_mk_iff']
  exact ⟨r, h.symm⟩

theorem aux_eq_lem_10069 {s t u : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    ∃ γ : GL (Fin 2) K, γ • (∞ : OnePoint K) = s ∧ γ • ((0 : K) : OnePoint K) = t ∧
      γ • ((1 : K) : OnePoint K) = u := by
  set x := rep s; set y := rep t
  have hw : aux_sym_245 x y ≠ 0 := fun h => h₁ (aux_iff_lem_569.1 h)
  set a := aux_sym_245 (rep u) y / aux_sym_245 x y; set b := aux_sym_245 x (rep u) / aux_sym_245 x y
  let M : Matrix (Fin 2) (Fin 2) K := !![a * x 0, b * y 0; a * x 1, b * y 1]
  have hM : M.det ≠ 0 := by
    rw [show M.det = a * b * aux_sym_245 x y by simp [M, det_fin_two, aux_sym_245]; ring]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (fun h => h₃ (aux_iff_lem_569.1 h).symm) hw)
      (div_ne_zero (fun h => h₂ (aux_iff_lem_569.1 h)) hw)) hw
  have key : ∀ i, a * x i + b * y i = rep u i := by
    intro i
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hw]
    fin_cases i <;> simp [aux_sym_245] <;> ring
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M hM, aux_eq_lem_1189 (r := a) ?_,
    aux_eq_lem_1189 (r := b) ?_, aux_eq_lem_1189 (r := 1) ?_⟩ <;>
    ext i <;> fin_cases i <;> simp [M, key]
  all_goals exact Or.inl rfl

theorem aux_lem_18095 {s t u s' t' u' : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ γ : GL (Fin 2) K, γ • s = s' ∧ γ • t = t' ∧ γ • u = u' := by
  obtain ⟨α, rfl, rfl, rfl⟩ := aux_eq_lem_10069 h₁ h₂ h₃
  obtain ⟨β, rfl, rfl, rfl⟩ := aux_eq_lem_10069 h₁' h₂' h₃'
  exact ⟨β * α⁻¹, by simp [mul_smul]⟩

end aux_sym_4249.aux_sym_1256.AuxNs2149
