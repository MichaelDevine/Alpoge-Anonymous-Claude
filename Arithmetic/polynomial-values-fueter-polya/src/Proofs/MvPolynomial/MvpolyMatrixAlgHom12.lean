module
public import Proofs.MvPolynomial.MvpolyCoeffFinsupp3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
namespace AuxNs2508
open MvPolynomial

def algHomAevalDef (α β γ δ : ℚ) : aux_sym_3199 →ₐ[ℚ] aux_sym_3199 :=
  aeval ![C α * X 0 + C β * X 1, C γ * X 0 + C δ * X 1]

theorem alg_hom_eq_lem_98 (α β γ δ α' β' γ' δ' : ℚ) (h₁ : α * α' + β * γ' = 1) (h₂ : α * β' + β * δ' = 0)
    (h₃ : γ * α' + δ * γ' = 0) (h₄ : γ * β' + δ * δ' = 1) :
    (algHomAevalDef α' β' γ' δ').comp (algHomAevalDef α β γ δ) = AlgHom.id ℚ aux_sym_3199 := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp only [algHomAevalDef, AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_add, map_mul, aeval_C,
      algebraMap_eq, aeval_X, Matrix.cons_val_one]
    refine MvPolynomial.funext fun x => ?_
    simp only [map_add, map_mul, eval_C, eval_X]
    linear_combination x 0 * h₁ + x 1 * h₂
  · simp only [algHomAevalDef, AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, map_add, map_mul,
      aeval_C, algebraMap_eq, aeval_X]
    refine MvPolynomial.funext fun x => ?_
    simp only [map_add, map_mul, eval_C, eval_X]
    linear_combination x 0 * h₃ + x 1 * h₄

def algHomDef_219 (α β γ δ : ℚ) (h : α * δ - β * γ ≠ 0) : aux_sym_3199 ≃ₐ[ℚ] aux_sym_3199 :=
  AlgEquiv.ofAlgHom (algHomAevalDef α β γ δ)
    (algHomAevalDef (δ / (α * δ - β * γ)) (-β / (α * δ - β * γ)) (-γ / (α * δ - β * γ))
      (α / (α * δ - β * γ)))
    (alg_hom_eq_lem_98 _ _ _ _ _ _ _ _ (by linear_combination mul_inv_cancel₀ h) (by ring) (by ring)
      (by linear_combination mul_inv_cancel₀ h))
    (alg_hom_eq_lem_98 _ _ _ _ _ _ _ _ (by linear_combination mul_inv_cancel₀ h) (by ring) (by ring)
      (by linear_combination mul_inv_cancel₀ h))

theorem aux_eq_lem_1681 (α β γ δ : ℚ) (h : α * δ - β * γ ≠ 0) (p : aux_sym_3199) :
    algHomDef_219 α β γ δ h p = algHomAevalDef α β γ δ p := rfl

theorem aux_le_lem_7444 (p₁ p₂ p₃ p₄ p₅ : ℚ) :
    degreeOf 0 (C p₁ * (X 0 * X 1) + C p₂ * X 1 ^ 2 + C p₃ * X 0 + C p₄ * X 1 + C p₅ : aux_sym_3199) ≤ 1 := by
  have h_step_54353 : degreeOf 0 (X 0 : aux_sym_3199) ≤ 1 := by simp
  have hX1 : degreeOf 0 (X 1 : aux_sym_3199) = 0 := degreeOf_X_of_ne (by decide)
  have h_step_31730 : degreeOf 0 (X 1 ^ 2 : aux_sym_3199) = 0 := degreeOf_X_pow_of_ne 2 (by decide)
  have hC : ∀ a : ℚ, degreeOf 0 (C a : aux_sym_3199) = 0 := fun a => degreeOf_C a 0
  have hmul : ∀ p q : aux_sym_3199, degreeOf 0 (p * q) ≤ degreeOf 0 p + degreeOf 0 q := degreeOf_mul_le 0
  have aux_sym_1264 : ∀ p q : aux_sym_3199, degreeOf 0 (p + q) ≤ max (degreeOf 0 p) (degreeOf 0 q) :=
    degreeOf_add_le 0
  have h₁ : degreeOf 0 (C p₁ * (X 0 * X 1) : aux_sym_3199) ≤ 1 :=
    (hmul _ _).trans (by have := hmul (X 0) (X 1); rw [hC]; omega)
  have h₂ : degreeOf 0 (C p₂ * X 1 ^ 2 : aux_sym_3199) ≤ 1 := (hmul _ _).trans (by rw [hC, h_step_31730]; omega)
  have h₃ : degreeOf 0 (C p₃ * X 0 : aux_sym_3199) ≤ 1 := (hmul _ _).trans (by rw [hC]; omega)
  have h₄ : degreeOf 0 (C p₄ * X 1 : aux_sym_3199) ≤ 1 := (hmul _ _).trans (by rw [hC, hX1]; omega)
  refine (aux_sym_1264 _ _).trans (max_le ((aux_sym_1264 _ _).trans (max_le ((aux_sym_1264 _ _).trans (max_le
    ((aux_sym_1264 _ _).trans (max_le h₁ h₂)) h₃)) h₄)) (by rw [hC]; omega))

theorem aux_lem_22250 (A B C' D E G α β γ δ : ℚ) (hz : A * α ^ 2 + B * α * γ + C' * γ ^ 2 = 0) :
    algHomAevalDef α β γ δ (aux_sym_1413 A B C' D E G) =
      C (2 * A * α * β + B * (α * δ + β * γ) + 2 * C' * γ * δ) * (X 0 * X 1) +
        C (A * β ^ 2 + B * β * δ + C' * δ ^ 2) * X 1 ^ 2 + C (D * α + E * γ) * X 0 +
        C (D * β + E * δ) * X 1 + C G := by
  simp only [aux_sym_1413, algHomAevalDef, map_add, map_mul, map_pow, aeval_C, algebraMap_eq, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine MvPolynomial.funext fun x => ?_
  simp only [map_add, map_mul, map_pow, eval_C, eval_X]
  linear_combination x 0 ^ 2 * hz

theorem aux_lem_8015 (A B C' D E G α β γ δ : ℚ) (aux_sym_6395 : α * δ - β * γ ≠ 0) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hz : A * α ^ 2 + B * α * γ + C' * γ ^ 2 = 0) :
    auxDef_12235 (aux_sym_1413 A B C' D E G) aux_sym_5642 := by
  refine ⟨algHomDef_219 α β γ δ aux_sym_6395, 0, ?_, ?_, ?_⟩
  · simp [aux_sym_3472, ev, aux_eq_lem_1681, algHomAevalDef]
  · rw [aux_eq_lem_1681, aux_lem_22250 A B C' D E G α β γ δ hz]
    exact aux_le_lem_7444 _ _ _ _ _
  · intro c hc
    refine ⟨0, fun t ht => ?_⟩
    simp only [aux_sym_3472, ev, aux_eq_lem_1681, algHomAevalDef, aeval_X, aux_sym_5642, Set.mem_ofPred_eq]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero, map_add,
      map_mul, eval_C, eval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> positivity

end AuxNs2508
end aux_sym_5167.AuxNs288.AuxNs4518
