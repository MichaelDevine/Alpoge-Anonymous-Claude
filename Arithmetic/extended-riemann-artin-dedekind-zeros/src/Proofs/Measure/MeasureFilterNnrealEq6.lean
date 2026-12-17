module
public import Proofs.Measure.MeasureZmodFilter22
public import Proofs.Measure.MeasureFilterNnrealEq4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.MeasureFilterNs11

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.Filter

variable {w : aux_sym_9833.AuxNs1686} {Γ Θ : Type} [Fintype Γ] [Fintype Θ]

theorem aux_eq_lem_9321 {y y' : AuxStruct302 w Γ} (h : y.Y = y'.Y) : y = y' := by
  obtain ⟨Y, e, m, f⟩ := y
  obtain ⟨Y', e', m', f'⟩ := y'
  dsimp only at h
  subst h
  rfl

theorem aux_lem_17280 {y y' y'' : AuxStruct302 w Γ} {e e' : ℝ} (h : AuxNs207.aux_sym_7087 y y' e) (h' : AuxNs207.aux_sym_7087 y' y'' e') :
    AuxNs207.aux_sym_7087 y y'' (e + e') := by
  intro X hX
  exact (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem aux_lem_22123 {y y' : AuxStruct302 w Γ} {e e' : ℝ} (h : AuxNs207.aux_sym_7087 y y' e) (he : e ≤ e') : AuxNs207.aux_sym_7087 y y' e' := by
  intro X hX
  exact (h X hX).trans he

theorem eq_of_nnreal_lem_512 (c ρ : ℝ≥0) (φ : Γ → Θ) (y : AuxStruct302 w Γ) :
    AuxStruct302.smul c (AuxNs207.nnreal_aux ρ φ y) = AuxNs207.nnreal_aux (c * ρ) φ (AuxStruct302.smul c y) := by
  apply aux_eq_lem_9321
  funext X
  show c • (y.Y X ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o)) =
    c • y.Y X ⊞₂ (c * ρ) • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o)
  rw [aux_sym_10020.aux_sym_7451, smul_smul]

theorem eq_of_nnreal_lem_350 (ρ ρ' : ℝ≥0) (φ : Γ → Θ) (y : AuxStruct302 w Γ) :
    AuxNs207.nnreal_aux ρ φ (AuxNs207.nnreal_aux ρ' φ y) = AuxNs207.nnreal_aux (ρ' + ρ) φ y := by
  apply aux_eq_lem_9321
  funext X
  exact aux_sym_4249.aux_sym_1256.eq_of_nnreal_lem_262 _ _ _ _

theorem eq_of_nnreal_lem_30 (ρ : ℝ≥0) (u : AuxStruct302 w Γ) : AuxNs207.nnreal_aux ρ id u = AuxNs207.add (AuxStruct302.aux_sym_8746 ρ) u := by
  apply aux_eq_lem_9321
  funext X
  exact aux_sym_10020.aux_sym_7494 _ _

theorem eq_of_nnreal_lem_216 (ρ : ℝ≥0) : (AuxStruct302.aux_sym_8746 ρ : AuxStruct302 w Γ) = AuxNs207.nnreal_aux ρ id AuxNs207.aux_sym_256 := by
  apply aux_eq_lem_9321
  funext X
  exact (aux_sym_10020.aux_sym_3680 _).symm

theorem eq_of_nnreal_lem_84 (P Q : AuxStruct302 w Γ) (a b : ℝ≥0) :
    AuxNs207.add (AuxNs207.add P (AuxStruct302.smul a Q)) (AuxStruct302.smul b Q) = AuxNs207.add P (AuxStruct302.smul (a + b) Q) := by
  apply aux_eq_lem_9321
  funext X
  exact aux_sym_4249.aux_sym_1256.eq_of_nnreal_lem_262 _ _ _ _

theorem of_nnreal_lem_58 (θ ρ : ℝ≥0) (hθ : 0 < θ) (h_step_170 : θ ≤ ρ) (y : AuxStruct302 w Γ) :
    AuxNs207.aux_sym_7087 (AuxNs207.aux_sym_1960 θ (AuxNs207.nnreal_aux ρ id y)) (AuxNs207.nnreal_aux (ρ - θ) id y) 0 := by
  set Z := AuxNs207.nnreal_aux (ρ - θ) id y with aux_sym_5944
  have hY : ∀ X, (AuxStruct302.smul θ (AuxStruct302.smul θ⁻¹ Z)).Y X = Z.Y X := by
    intro X
    show θ • θ⁻¹ • Z.Y X = Z.Y X
    rw [smul_smul, mul_inv_cancel₀ hθ.ne', one_smul]
  have h1 : AuxNs207.nnreal_aux ρ id y = AuxNs207.add (AuxStruct302.smul θ (AuxStruct302.smul θ⁻¹ Z)) (AuxStruct302.aux_sym_8746 θ) := by
    apply aux_eq_lem_9321
    funext X
    show _ = (AuxStruct302.smul θ (AuxStruct302.smul θ⁻¹ Z)).Y X ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X
    rw [hY X]
    show y.Y X ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 (fun o => id (X o)) =
      (y.Y X ⊞₂ (ρ - θ) • aux_sym_9505 w.A.toAuxStruct53 (fun o => id (X o))) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => id (X o))
    rw [aux_sym_4249.aux_sym_1256.eq_of_nnreal_lem_262, tsub_add_cancel_of_le h_step_170]
  have key := aux_sym_10207.Filter.AuxNs2086.of_nnreal_lem_159 (AuxStruct302.smul θ⁻¹ Z) θ
  rw [h1]
  intro X hX
  have h := key X hX
  rw [hY X] at h
  exact h

end aux_sym_10207.AuxNs77.MeasureFilterNs11
