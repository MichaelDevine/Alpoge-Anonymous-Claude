import Mathlib
import Proofs.Derivation.DerivationMvpolyPoly28

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.I

open scoped MatrixGroups

namespace AuxNs4069

theorem aux_eq_lem_15355 : aux_sym_1028 ![1, 0, 0] ![0, 0, 1] = (2 : ℚ) • ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [aux_sym_1028]

theorem aux_eq_lem_13034 : aux_sym_1028 ![1, 0, 0] ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [aux_sym_1028]

theorem eq_of_linear_map_lem_76 (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ)
    (h_step_42392 : ∀ p r, θ (aux_sym_1028 p r) = aux_sym_1028 (θ p) (θ r)) (hl : 0 < lam)
    (h1 : θ ![1, 0, 0] = lam • aux_sym_273 a c) (h2 : θ ![0, 0, 1] = mu • aux_sym_273 a' c') :
    lam * mu * (c * a' - a * c') ^ 2 = 1 ∧
      θ ![0, 1, 0] = (c * a' - a * c')⁻¹ • auxDef_4167 a c a' c' := by
  have aux_sym_5944 : θ ![0, 1, 0] = (lam * mu * (c * a' - a * c')) • auxDef_4167 a c a' c' := by
    have h_step_25585 : (2 : ℚ) • θ ![0, 1, 0] = aux_sym_1028 (lam • aux_sym_273 a c) (mu • aux_sym_273 a' c') := by
      rw [← map_smul, ← aux_eq_lem_15355, h_step_42392, h1, h2]
    have e : θ ![0, 1, 0] = (1 / 2 : ℚ) • ((2 : ℚ) • θ ![0, 1, 0]) := by
      rw [smul_smul]; norm_num
    rw [e, h_step_25585]
    ext j; fin_cases j <;> simp [aux_sym_1028, aux_sym_273, auxDef_4167] <;> ring
  have h3 : θ ![1, 0, 0] = aux_sym_1028 (θ ![1, 0, 0]) (θ ![0, 1, 0]) := by rw [← h_step_42392, aux_eq_lem_13034]
  rw [aux_sym_5944, h1] at h3
  have aux_sym_8036 : θ ![1, 0, 0] ≠ 0 := by
    intro h
    have h' := θ.injective (h.trans (map_zero θ).symm)
    have := congrFun h' 0
    simp at this
  rw [h1] at aux_sym_8036
  have c0 := congrFun h3 0
  have c2 := congrFun h3 2
  simp only [aux_sym_1028, aux_sym_273, auxDef_4167, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at c0 c2
  have hac : a ≠ 0 ∨ c ≠ 0 := by
    by_contra hh
    rw [not_or, not_not, not_not] at hh
    apply aux_sym_8036
    rw [hh.1, hh.2]
    ext j; fin_cases j <;> simp [aux_sym_273]
  have hW : lam * mu * (c * a' - a * c') ^ 2 = 1 := by
    rcases hac with ha | hc
    · have e : lam * a ^ 2 * (lam * mu * (c * a' - a * c') ^ 2 - 1) = 0 := by
        linear_combination -c0
      rcases mul_eq_zero.mp e with e | e
      · exfalso; exact (mul_ne_zero hl.ne' (pow_ne_zero 2 ha)) e
      · linarith
    · have e : lam * c ^ 2 * (lam * mu * (c * a' - a * c') ^ 2 - 1) = 0 := by
        linear_combination -c2
      rcases mul_eq_zero.mp e with e | e
      · exfalso; exact (mul_ne_zero hl.ne' (pow_ne_zero 2 hc)) e
      · linarith
  refine ⟨hW, ?_⟩
  rw [aux_sym_5944]
  have h_step_30850 : c * a' - a * c' ≠ 0 := by
    intro h0; rw [h0] at hW; simp at hW
  congr 1
  field_simp
  linear_combination hW

end AuxNs4069

theorem aux_lem_26638 : linearMapDef_111 := by
  intro θ lam mu a c a' c' h_step_42392 hl _ h1 h2
  exact AuxNs4069.eq_of_linear_map_lem_76 θ lam mu a c a' c' h_step_42392 hl h1 h2

end aux_sym_1422.I

namespace aux_sym_1422.I

open scoped MatrixGroups

namespace AuxNs4069

theorem aux_eq_lem_9438 : (Pi.single 0 1 : Fin 3 → ℚ) = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp
theorem aux_eq_lem_1483 : (Pi.single 1 1 : Fin 3 → ℚ) = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp
theorem aux_eq_lem_10453 : (Pi.single 2 1 : Fin 3 → ℚ) = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp

theorem complex_of_linear_map_lem (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ)
    (h_step_42392 : ∀ p r, θ (aux_sym_1028 p r) = aux_sym_1028 (θ p) (θ r)) (hl : 0 < lam)
    (h1 : θ ![1, 0, 0] = lam • aux_sym_273 a c) (h2 : θ ![0, 0, 1] = mu • aux_sym_273 a' c') (z w : ℂ) :
    AuxNs5395 θ z w =
      (lam : ℂ) * (((a' : ℂ) - (c' : ℂ) * w) / (((lam * (c * a' - a * c') : ℚ)) : ℂ) -
        z * ((a : ℂ) - (c : ℂ) * w)) ^ 2 := by
  obtain ⟨hW, aux_sym_5944⟩ := eq_of_linear_map_lem_76 θ lam mu a c a' c' h_step_42392 hl h1 h2
  have h_step_30850 : c * a' - a * c' ≠ 0 := by
    intro h0; rw [h0] at hW; simp at hW
  have h_step_53620 : mu = 1 / (lam * (c * a' - a * c') ^ 2) := by
    field_simp; linear_combination hW
  have h_step_16388 : ((c * a' - a * c' : ℚ) : ℂ) ≠ 0 := by exact_mod_cast h_step_30850
  have hlc : ((lam : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  simp only [AuxNs5395, aux_sym_1521, complexSumDef_48, Fin.sum_univ_three, aux_eq_lem_9438, aux_eq_lem_1483, aux_eq_lem_10453, h1, h2, aux_sym_5944, h_step_53620]
  simp only [aux_sym_273, auxDef_4167, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast at h_step_16388 hlc ⊢
  field_simp
  ring

theorem aux_lem_6562 (g : SL(2, ℤ)) (p r : Fin 3 → ℚ) :
    aux_sym_1028 (push g p) (push g r) =
      ((g 0 0 : ℚ) * (g 1 1 : ℚ) - (g 0 1 : ℚ) * (g 1 0 : ℚ)) • push g (aux_sym_1028 p r) := by
  ext j; fin_cases j <;> simp [aux_sym_1028, push] <;> ring

theorem aux_eq_lem_7406 (g : SL(2, ℤ)) : (g 0 0 : ℚ) * (g 1 1 : ℚ) - (g 0 1 : ℚ) * (g 1 0 : ℚ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  have h' : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ℚ) = 1 := by rw [h]; simp
  push_cast at h'
  exact h'

theorem aux_eq_lem_4806 (g h : SL(2, ℤ)) (p : Fin 3 → ℚ) : push (g * h) p = push g (push h p) := by
  ext j; fin_cases j <;> simp [push, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem aux_eq_lem_6625 (p : Fin 3 → ℚ) : push 1 p = p := by
  ext j; fin_cases j <;> simp [push]

theorem eq_of_finset_lem_250 {n : ℕ} (γ' γ : Fin n → SL(2, ℤ)) (P : AuxStruct203 n) (S0 : Finset (Fin n)) (k : S0) :
    push (γ' k) (finsetDef_92 γ P S0 k) = finsetDef_92 (γ' * γ) P S0 k := by
  ext j; fin_cases j <;> simp [push, finsetDef_92, aux_sym_273, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end AuxNs4069

theorem aux_lem_25277 : linearMapComplexDef_8 := by
  intro θ lam mu a c a' c' h_step_42392 hl _ h1 h2 z w
  exact AuxNs4069.complex_of_linear_map_lem θ lam mu a c a' c' h_step_42392 hl h1 h2 z w

theorem aux_lem_30509 : finsetDef_240 := by
  refine ⟨fun g p r => ?_, AuxNs4069.aux_eq_lem_4806, AuxNs4069.aux_eq_lem_6625,
    fun n γ' γ P S0 k => AuxNs4069.eq_of_finset_lem_250 γ' γ P S0 k⟩
  rw [AuxNs4069.aux_lem_6562, AuxNs4069.aux_eq_lem_7406, one_smul]

end aux_sym_1422.I
