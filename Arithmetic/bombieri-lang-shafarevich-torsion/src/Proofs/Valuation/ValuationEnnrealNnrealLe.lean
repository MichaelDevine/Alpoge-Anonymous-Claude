module
public import Proofs.General.AuxLemmas259

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open scoped NNReal ENNReal

public theorem ennreal_nnreal_le_of_valuation_lem {F : Type} [Field F] [Algebra aux_sym_7787 F] {g : ℕ} {s : aux_sym_3292} {φ : F} {x : Fin g → F}
    {v : Valuation F ℝ≥0} {t : ℝ≥0} (h : valuationNnrealDef_17 s v (aux_sym_198 aux_sym_7787 φ x) t) : (t : ℝ≥0∞) ≤ valuationEnnrealNnrealDef s φ x :=
  le_iSup₂_of_le v t (le_iSup (fun _ : valuationNnrealDef_17 s v (aux_sym_198 aux_sym_7787 φ x) t => (t : ℝ≥0∞)) h)

public theorem aux_lem_20409 : auxDef_8075 := by
  intro lift E F _ _ _ _ _ _ s l g φ x σ hl hd hσ
  refine ENNReal.mul_le_of_forall_lt fun a ha b hb => ?_
  lift b to ℝ≥0 using hb.ne_top
  obtain ⟨v, t, ρ, hn, h₁, h₂, -⟩ := lift E F s l g φ x σ b hl hd hσ hb
  refine (mul_le_mul_left ha.le _).trans (le_trans ?_ (ennreal_nnreal_le_of_valuation_lem hn))
  rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, mul_comm]
  exact (mul_le_mul_right h₂ _).trans h₁

end aux_sym_5167.aux_sym_6953.Dual
