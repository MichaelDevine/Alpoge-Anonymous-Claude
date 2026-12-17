module
public import Proofs.NumberField.NumberFieldKaehlerMvpoly2
public import Proofs.Measure.MeasurableMeasureIntegralLe7

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private theorem mvpoly_ne_zero_of_alg_hom_lem_3 {L : Type} [Field L] (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F)
    (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) :
    ∃ PQ : MvPolynomial (aux_sym_10374 g M) L × MvPolynomial (aux_sym_10374 g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := by
  have hle : intermediateFieldMvpolyAlgHomDef_5 hM ρ ≤ IntermediateField.adjoin L (Set.range ρ) := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨c, rfl⟩
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
  have hrange : Algebra.adjoin L (Set.range ρ) = ρ.range := by
    rw [← AlgHom.coe_range, Algebra.adjoin_eq]
  obtain ⟨r, hr, s, hs, hk⟩ := IntermediateField.mem_adjoin_iff_div.mp (hle k.2)
  rw [hrange] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  by_cases hQ : ρ Q = 0
  · refine ⟨(0, 1), by simp, ?_⟩
    simp [hk, hQ]
  · exact ⟨(P, Q), hQ, hk⟩

private theorem complex_eval_of_mvpoly_lem_10 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (aux_sym_10374 g M) L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => aux_sym_3667 M τ z c) P z =
      mvpolyMatrixRingHomDef_3 i τ (Equiv.refl _) (fun _ => 1) P z := by
  have h := eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => aux_sym_3667 M τ z c) P
  simp only [Pi.evalRingHom_apply] at h
  rw [coe_eval₂Hom, h]
  simp only [mvpolyMatrixRingHomDef_3, Equiv.refl_apply, one_mul]
  rfl

private theorem continuous_of_mvpoly_matrix_lem_2 {L : Type} [Field L] (i : L →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (P : MvPolynomial (aux_sym_10374 g M) L) :
    Continuous (mvpolyMatrixRingHomDef_3 i τ (Equiv.refl _) (fun _ => 1) P) := by
  have hθ : Continuous fun z : Fin g → ℂ =>
      fun c : aux_sym_10374 g M => (1 : ℂ) * aux_sym_3667 M τ z ((Equiv.refl _) c) :=
    continuous_pi fun c => continuous_const.mul
      (MeasurableMeasureNs59.complex_deriv_lem_25 hτ.2 c).continuous
  have h : mvpolyMatrixRingHomDef_3 i τ (Equiv.refl _) (fun _ => 1) P =
      fun z => eval (fun c => (1 : ℂ) * aux_sym_3667 M τ z ((Equiv.refl _) c)) (map i P) := by
    funext z
    exact eval₂_eq_eval_map _ _ _
  rw [h]
  exact (continuous_eval _).comp hθ

theorem aux_lem_19580 : numberFieldMvpolyMatrixDef_52 := by
  intro g M hM L _ _ i τ F _ _ ρ hτ hcone k hk
  have hex := mvpoly_ne_zero_of_alg_hom_lem_3 hM ρ k
  obtain ⟨hQ, h_step_7964⟩ := hex.choose_spec
  simp only [mvpolyMatrixRingHomDef_22, hex, ↓reduceDIte] at hk
  set P := hex.choose.1
  set Q := hex.choose.2
  have hcont : Continuous fun z => mvpolyMatrixRingHomDef_3 i τ (Equiv.refl _) (fun _ => 1) P z *
      mvpolyMatrixRingHomDef_3 i τ (Equiv.refl _) (fun _ => 1) Q z :=
    (continuous_of_mvpoly_matrix_lem_2 i hτ P).mul (continuous_of_mvpoly_matrix_lem_2 i hτ Q)
  have hae : (fun z => mvpolyMatrixRingHomDef_3 i τ (Equiv.refl _) (fun _ => 1) P z *
      mvpolyMatrixRingHomDef_3 i τ (Equiv.refl _) (fun _ => 1) Q z) =ᵐ[volume] fun _ => (0 : ℂ) := by
    filter_upwards [hk] with z hz
    rcases div_eq_zero_iff.mp hz with h | h <;> simp [h]
  have aux_sym_6647 := (hcont.ae_eq_iff_eq volume continuous_const).mp hae
  have hmem : P * Q ∈ mvpolyMatrixIdealDef_10 L i τ M := by
    rw [mvpolyMatrixIdealDef_10, RingHom.mem_ker]
    funext z
    rw [map_mul, Pi.mul_apply, complex_eval_of_mvpoly_lem_10,
      complex_eval_of_mvpoly_lem_10]
    exact congrFun aux_sym_6647 z
  rw [mvpolyMatrixRingHomDef_8] at hcone
  rw [← hcone, RingHom.mem_ker, map_mul] at hmem
  have hP : ρ P = 0 := (mul_eq_zero.mp hmem).resolve_right hQ
  apply Subtype.ext
  rw [h_step_7964, hP, zero_div]
  rfl

end aux_sym_5167.aux_sym_6953
