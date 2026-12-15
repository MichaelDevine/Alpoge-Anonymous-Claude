module
public import Proofs.WittSubspace.AbelianHeightsWittSubspace512
public import Proofs.MatrixLinear.MatrixLinearAnalyticNsAnalyticMatrixLinearAbs

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private theorem mvpoly_poly_ne_zero_lem_146 {L : Type} [Field L] (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F)
    (k : mvpolyPolyDef_804 hM ρ) :
    ∃ PQ : MvPolynomial (CoreArithmeticNs3768 g M) L × MvPolynomial (CoreArithmeticNs3768 g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := by
  have hle : mvpolyPolyDef_804 hM ρ ≤ IntermediateField.adjoin L (Set.range ρ) := by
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

private theorem artin_galois_eq_of_mvpoly_poly_lem_326 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (CoreArithmeticNs3768 g M) L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => matrixDef_362 M τ z c) P z =
      mvpolyPolyDef_88 i τ (Equiv.refl _) (fun _ => 1) P z := by
  have h := eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => matrixDef_362 M τ z c) P
  simp only [Pi.evalRingHom_apply] at h
  rw [coe_eval₂Hom, h]
  simp only [mvpolyPolyDef_88, Equiv.refl_apply, one_mul]
  rfl

private theorem cont_eq_of_mvpoly_poly_lem_24 {L : Type} [Field L] (i : L →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (P : MvPolynomial (CoreArithmeticNs3768 g M) L) :
    Continuous (mvpolyPolyDef_88 i τ (Equiv.refl _) (fun _ => 1) P) := by
  have hθ : Continuous fun z : Fin g → ℂ =>
      fun c : CoreArithmeticNs3768 g M => (1 : ℂ) * matrixDef_362 M τ z ((Equiv.refl _) c) :=
    continuous_pi fun c => continuous_const.mul
      (MatrixLinearAnalyticNs.diff_eq_lem_16 hτ.2 c).continuous
  have h : mvpolyPolyDef_88 i τ (Equiv.refl _) (fun _ => 1) P =
      fun z => eval (fun c => (1 : ℂ) * matrixDef_362 M τ z ((Equiv.refl _) c)) (map i P) := by
    funext z
    exact eval₂_eq_eval_map _ _ _
  rw [h]
  exact (continuous_eval _).comp hθ

theorem artin_galois_eq_lem_6092 : IsMvpolyPolyMatrixEqZeroPred14 := by
  intro g M hM L _ _ i τ F _ _ ρ hτ hcone k hk
  have hex := mvpoly_poly_ne_zero_lem_146 hM ρ k
  obtain ⟨hQ, h_step_hyp_9056⟩ := hex.choose_spec
  simp only [mvpolyPolyDef_1036, hex, ↓reduceDIte] at hk
  set P := hex.choose.1
  set Q := hex.choose.2
  have hcont : Continuous fun z => mvpolyPolyDef_88 i τ (Equiv.refl _) (fun _ => 1) P z *
      mvpolyPolyDef_88 i τ (Equiv.refl _) (fun _ => 1) Q z :=
    (cont_eq_of_mvpoly_poly_lem_24 i hτ P).mul (cont_eq_of_mvpoly_poly_lem_24 i hτ Q)
  have hae : (fun z => mvpolyPolyDef_88 i τ (Equiv.refl _) (fun _ => 1) P z *
      mvpolyPolyDef_88 i τ (Equiv.refl _) (fun _ => 1) Q z) =ᵐ[volume] fun _ => (0 : ℂ) := by
    filter_upwards [hk] with z hz
    rcases div_eq_zero_iff.mp hz with h | h <;> simp [h]
  have witt_subspace_eq_zero_lem_174 := (hcont.ae_eq_iff_eq volume continuous_const).mp hae
  have hmem : P * Q ∈ mvpolyPolyIdealDef_176 L i τ M := by
    rw [mvpolyPolyIdealDef_176, RingHom.mem_ker]
    funext z
    rw [map_mul, Pi.mul_apply, artin_galois_eq_of_mvpoly_poly_lem_326,
      artin_galois_eq_of_mvpoly_poly_lem_326]
    exact congrFun witt_subspace_eq_zero_lem_174 z
  rw [IsMvpolyPolyPropPred40] at hcone
  rw [← hcone, RingHom.mem_ker, map_mul] at hmem
  have hP : ρ P = 0 := (mul_eq_zero.mp hmem).resolve_right hQ
  apply Subtype.ext
  rw [h_step_hyp_9056, hP, zero_div]
  rfl

end Arithmetic2.AbelianHeights
