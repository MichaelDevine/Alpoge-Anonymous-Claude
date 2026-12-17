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
  induction s using OnePoint.rec <;> induction t using OnePoint.rec <;> simp [aux_sym_245, sub_eq_zero]

theorem aux_eq_lem_1229 (r : K) (x y : Fin 2 → K) : aux_sym_245 (r • x) y = r * aux_sym_245 x y := by
  simp only [aux_sym_245, Pi.smul_apply, smul_eq_mul]
  ring

theorem eq_of_matrix_lem_189 (M : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → K) :
    aux_sym_245 (M *ᵥ x) (M *ᵥ y) = M.det * aux_sym_245 x y := by
  simp only [aux_sym_245, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

variable [DecidableEq K]

theorem aux_ne_zero_lem_876 (γ : GL (Fin 2) K) (c : OnePoint K) :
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

theorem aux_eq_lem_1189 {γ : GL (Fin 2) K} {c d : OnePoint K} {r : K}
    (h : γ.val *ᵥ rep c = r • rep d) : γ • c = d := by
  obtain ⟨r', hr', h'⟩ := aux_ne_zero_lem_876 γ c
  have hw : aux_sym_245 (r' • rep (γ • c)) (rep d) = 0 := by
    rw [← h', h, aux_eq_lem_1229]
    simp [aux_sym_245, mul_comm]
  rw [aux_eq_lem_1229] at hw
  exact aux_iff_lem_569.1 ((mul_eq_zero.1 hw).resolve_left hr')

theorem aux_eq_lem_10069 {s t u : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    ∃ γ : GL (Fin 2) K, γ • (∞ : OnePoint K) = s ∧ γ • ((0 : K) : OnePoint K) = t ∧
      γ • ((1 : K) : OnePoint K) = u := by
  have hst : aux_sym_245 (rep s) (rep t) ≠ 0 := fun h => h₁ (aux_iff_lem_569.1 h)
  have ha : aux_sym_245 (rep u) (rep t) ≠ 0 := fun h => h₃ (aux_iff_lem_569.1 h).symm
  have hb : aux_sym_245 (rep s) (rep u) ≠ 0 := fun h => h₂ (aux_iff_lem_569.1 h)
  set a := aux_sym_245 (rep u) (rep t) with ha'
  set b := aux_sym_245 (rep s) (rep u) with hb'
  let M : Matrix (Fin 2) (Fin 2) K := !![a * rep s 0, b * rep t 0; a * rep s 1, b * rep t 1]
  have aux_sym_6395 : M.det ≠ 0 := by
    have : M.det = a * b * aux_sym_245 (rep s) (rep t) := by
      simp only [M, det_fin_two_of, aux_sym_245]
      ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero ha hb) hst
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M aux_sym_6395, aux_eq_lem_1189 (r := a) ?_,
    aux_eq_lem_1189 (r := b) ?_, aux_eq_lem_1189 (r := aux_sym_245 (rep s) (rep t)) ?_⟩
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct]
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct]
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct, ha', hb', aux_sym_245] <;> ring

theorem aux_lem_18095 {s t u s' t' u' : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ γ : GL (Fin 2) K, γ • s = s' ∧ γ • t = t' ∧ γ • u = u' := by
  obtain ⟨γ, rfl, rfl, rfl⟩ := aux_eq_lem_10069 h₁ h₂ h₃
  obtain ⟨γ', rfl, rfl, rfl⟩ := aux_eq_lem_10069 h₁' h₂' h₃'
  exact ⟨γ' * γ⁻¹, by simp [mul_smul], by simp [mul_smul], by simp [mul_smul]⟩

end aux_sym_4249.aux_sym_1256.AuxNs2149
