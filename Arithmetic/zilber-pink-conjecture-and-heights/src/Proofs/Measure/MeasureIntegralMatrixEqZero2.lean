module
public import Proofs.Measure.MeasureZmodPrime188
public import Proofs.Measure.MeasurableMeasureIntegrableLe80
public import Proofs.Measure.MeasurableMeasureIntegral114

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.MeasureIntegralNs3
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] (D : AuxNs413 W)

theorem eq_zero_of_zmod_nnreal_lem_15 {e₁ e₂ : aux_sym_1797 → ZMod p} (he : AuxNs2909 (aux_sym_352 e₁ e₂)) (c : ZMod p)
    {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') :
    aux_sym_6129 (D.aux_sym_2265 γ fun ω => e₁ ω + c * e₂ ω) (D.aux_sym_2265 γ' e₂) = 0 := by
  obtain ⟨B, -, hl⟩ := AuxNs5807.zmod_log_eq_lem D he
  have h := AuxNs5099.integral_eq_lem_20 B hγ hγ' (c : OnePoint (ZMod p)) OnePoint.infty
  rw [(hl γ hγ).1, (hl γ' hγ').2] at h
  rw [h]
  simp

theorem aux_lem_14401 {e₁ e₂ : aux_sym_1797 → ZMod p} (he : AuxNs2909 (aux_sym_352 e₁ e₂)) (c : ZMod p) :
    AuxNs2909 (aux_sym_352 (fun ω => e₁ ω + c * e₂ ω) e₂) :=
  he.aux_lem_5600 fun x => c * x

theorem integral_of_zmod_nnreal_lem_4 {e₁ e₂ : aux_sym_1797 → ZMod p} (he : AuxNs2909 (aux_sym_352 e₁ e₂)) (c : ZMod p)
    {γ γ' h_step_32211 : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') (h_step_35563 : aux_sym_5666 p h_step_32211) :
    aux_sym_6129 (D.aux_sym_2265 γ fun ω => e₁ ω + c * e₂ ω)
             ((D.aux_sym_2265 γ' fun ω => e₁ ω + c * e₂ ω) ⊞₂ D.aux_sym_2265 h_step_32211 e₂) =
      ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  have hu := aux_lem_14401 he c
  obtain ⟨K, hK, hmem, -, -⟩ := D.flat hu.aux_sym_2781
  have h1 := hmem γ 0 hγ
  have h2 := hmem γ' 0 hγ'
  have h3 := hmem h_step_32211 1 h_step_35563
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2 h3
  rw [hK.add _ h2 _ h3 _ h1, D.aux_sym_4277 hγ hγ' hu.aux_decl_90, eq_zero_of_zmod_nnreal_lem_15 D he c hγ h_step_35563, add_zero]

theorem integral_of_zmod_nnreal_lem_3 {e₁ e₂ : aux_sym_1797 → ZMod p} (he : AuxNs2909 (aux_sym_352 e₁ e₂)) (c : ZMod p)
    {γ' h_step_32211 : ℝ → ℝ≥0} (hγ' : aux_sym_5666 p γ') (h_step_35563 : aux_sym_5666 p h_step_32211) :
    aux_sym_2804 ((D.aux_sym_2265 γ' fun ω => e₁ ω + c * e₂ ω) ⊞₂ D.aux_sym_2265 h_step_32211 e₂) ^ 2 =
      ∫ μ, (γ' μ : ℝ) ^ 2 ∂D.m + ∫ μ, (h_step_32211 μ : ℝ) ^ 2 ∂D.m := by
  have hu := aux_lem_14401 he c
  rw [aux_eq_lem_15214, ← aux_sym_2604, ← aux_sym_2604, D.aux_sym_4277 hγ' hγ' hu.aux_decl_90, D.aux_sym_4277 h_step_35563 h_step_35563 hu.snd,
    eq_zero_of_zmod_nnreal_lem_15 D he c hγ' h_step_35563]
  simp only [sq, mul_zero, add_zero]

end aux_sym_9833.MeasureIntegralNs3
