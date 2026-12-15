module
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsEqPart3
public import Proofs.CoreArithmetic.GeneratedCotangentTransportMatrixEqZero
public import Proofs.PolynomialRings.GeneratedCotangentCoreArithmetic8
public import Proofs.PolynomialRings.GeneratedCotangentSumMem2048

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

theorem polynomial_rings_prop_of_mvpoly_poly_lem_54 {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_hyp_20042 : Type}
    {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} (ω : ArtinGaloisHelpersNs4 ρ) (o : Fin (r + 1)) (Z : PolynomialRingsNs116 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} [Fintype ι] (T : Finset ι)
    (mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 T mvpoly_poly_fld_6 x)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_mem_hyp_3222 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvpoly_poly_fld_6 i) = 0) (wittSubspaceDef_1026 : Fin (r + 1) → ι)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (I₀ : Fin Z.n → Fin ω.g) {d : ℕ}
    (V' : Fin d → Derivation ℚ Z.K Z.K) (IsNormLePred22 : Fin d → T → MvPowerSeries T F)
    (h_exp_le_hyp_16 : ∀ j t, PolynomialRingsNs314 x w (IsNormLePred22 j t))
    (hV' : ∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (V' j y) = algebraMap _ _ (∑ t, IsNormLePred22 j t * MvPowerSeries.pderiv t Y))
    (h_step_hyp_42372 : ∀ j a,
      e (Z.sum_eq_lem_32 ω a (V' j)) = algebraMap _ _ (∑ t, IsNormLePred22 j t * derivSumDef_6 ω o w wittSubspaceDef_1026 a t))
    (h_step_hyp_23430 : ∀ j I, V' j (Z.artin_galois_eq_lem_56 ω I₀ I) = 0) (P : Fin d → Fin ω.g)
    (hP : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => ∑ t, IsNormLePred22 j t * derivSumDef_6 ω o w wittSubspaceDef_1026 (P i) t).det ≠ 0) :
    ∃ (V : Fin d → Derivation ℚ Z.K Z.K) (h_le_hyp_6934 : Fin d → T → MvPowerSeries T F),
      (∀ j t, PolynomialRingsNs314 x w (h_le_hyp_6934 j t)) ∧
      (∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
        e (V j y) = algebraMap _ _ (∑ t, h_le_hyp_6934 j t * MvPowerSeries.pderiv t Y)) ∧
      (∀ j I, V j (Z.artin_galois_eq_lem_56 ω I₀ I) = 0) ∧ ∀ i j, Z.sum_eq_lem_32 ω (P i) (V j) = if i = j then 1 else 0 := by
  classical
  set N : Matrix (Fin d) (Fin d) Z.K := Matrix.of fun i j => Z.sum_eq_lem_32 ω (P i) (V' j)
  set M : Matrix (Fin d) (Fin d) (MvPowerSeries T F) :=
    Matrix.of fun i j => ∑ t, IsNormLePred22 j t * derivSumDef_6 ω o w wittSubspaceDef_1026 (P i) t
  have hNM : ∀ i j,
      (e : Z.K →+* FractionRing (MvPowerSeries T F)) (N i j) = algebraMap _ _ (M i j) :=
    fun i j => h_step_hyp_42372 j (P i)
  have h_step_hyp_1040 : ∀ i j, PolynomialRingsNs314 x w (M i j) := fun i j =>
    PolynomialRingsNs314.core_arithmetic_prop_lem_8 _ fun t _ => (h_exp_le_hyp_16 j t).mul (polynomial_rings_prop_lem_1028 ω o hx hw0 h_mem_hyp_3222 hw wittSubspaceDef_1026 (P i) t)
  have h_det_hyp_42 : IsUnit M.det := det_prop_lem_10 hP
  have h_le_hyp_1094 : IsUnit N.det := isUnit_iff_ne_zero.mpr (det_ne_zero_lem_152 _ hNM h_det_hyp_42)
  have hinv : ∀ l j, e (N⁻¹ l j) = algebraMap _ _ (M⁻¹ l j) := fun l j =>
    core_arithmetic_eq_of_det_lem_6 (e : Z.K →+* FractionRing (MvPowerSeries T F)) hNM h_det_hyp_42 l j
  refine ⟨fun j => ∑ l, N⁻¹ l j • V' l, fun j t => ∑ l, M⁻¹ l j * IsNormLePred22 l t, ?_, ?_, ?_, ?_⟩
  · intro j t
    exact PolynomialRingsNs314.core_arithmetic_prop_lem_8 _ fun l _ => (PolynomialRingsNs314.polynomial_rings_prop_of_det_lem hw0 h_step_hyp_1040 hP l j).mul (h_exp_le_hyp_16 l t)
  · intro j y Y hy
    exact deriv_sum_eq_lem_32 Z hV' (fun l => hinv l j) hy
  · intro j I
    simp [h_step_hyp_23430]
  · intro i j
    rw [PolynomialRingsNs116.sum_eq_lem_318]
    calc ∑ l, N⁻¹ l j * Z.sum_eq_lem_32 ω (P i) (V' l) = (N * N⁻¹) i j := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      _ = if i = j then 1 else 0 := by
          rw [Matrix.mul_nonsing_inv _ h_le_hyp_1094, Matrix.one_apply]

end Corollaries.GeneratedCotangent
