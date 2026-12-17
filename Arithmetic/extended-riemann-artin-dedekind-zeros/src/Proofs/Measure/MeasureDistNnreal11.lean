module
public import Proofs.Measure.MeasureZmodFilter25
public import Proofs.Measure.MeasureSubgroupFinsetEq
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.AuxNs4729
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020

theorem aux_lem_3356 {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 E E')) :
    AuxNs2909 fun ω => E ω + E' ω := by
  let e : Γ × Γ ≃ Γ × Γ :=
    { toFun := fun p => (p.1 + p.2, p.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h2 : AuxNs2909 (aux_sym_352 (fun ω => E ω + E' ω) E') := aux_lem_17925 h e
  exact aux_sym_9113 h2

theorem of_dist_lem_12 {K : Type} [Field K] {W : AuxStruct53 K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
    {x y : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E₀ h_step_21666 : aux_sym_1797 → Γ} (h₀ : AuxNs2909 (aux_sym_352 E₀ h_step_21666))
    {δ : ℝ} (hd : dist (x (fun ω => E₀ ω + h_step_21666 ω) ⊞₂ y h_step_21666) (x E₀ ⊞₂ y h_step_21666) ≤ δ) : distDef_23 δ x y := by
  intro E E' hE
  obtain ⟨g, hg, hg'⟩ := aux_lem_2523 h₀.1 hE.1 (aux_lem_22646 h₀ hE)
  subst hg hg'
  have e1 : x (fun ω => aux_decl_574 g E₀ ω + aux_decl_574 g h_step_21666 ω) = g • x (fun ω => E₀ ω + h_step_21666 ω) := by
    rw [hx g _ (aux_lem_3356 h₀)]
    rfl
  rw [e1, ← hx g E₀ (aux_sym_9113 h₀), ← hy g h_step_21666 (aux_sym_10511 h₀)]
  simp only [AuxStruct53.aux_eq_lem_22, ← AuxStruct53.aux_eq_lem_10995, (W.aux_lem_11934 g).dist_eq]
  exact hd

end aux_sym_10207.aux_sym_142.AuxNs4729
