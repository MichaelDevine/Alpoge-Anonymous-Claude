module
public import Proofs.NumberField.NumberFieldMvpolyMatrix75
public import Proofs.Matrix.MatrixDetRingHomEqZero4
public import Proofs.NumberField.NumberFieldMvpolyMatrixMem
public import Proofs.NumberField.NumberFieldDerivationMvpolyEq7

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

theorem derivation_mvpoly_eq_zero_of_number_field_lem {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_17734 : Type}
    {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs2798 ρ) (o : Fin (r + 1)) (Z : AuxNs455 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} [Fintype ι] (T : Finset ι)
    (aux_sym_6104 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : aux_sym_5167.V.aux_sym_7037.mvpolyFinsetAevalDef_14 T aux_sym_6104 x)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_step_41654 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (aux_sym_6104 i) = 0) (aux_sym_10735 : Fin (r + 1) → ι)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (I₀ : Fin Z.n → Fin ω.g) {d : ℕ}
    (V' : Fin d → Derivation ℚ Z.K Z.K) (aux_sym_3836 : Fin d → T → MvPowerSeries T F)
    (h_step_8070 : ∀ j t, AuxNs1037 x w (aux_sym_3836 j t))
    (hV' : ∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (V' j y) = algebraMap _ _ (∑ t, aux_sym_3836 j t * MvPowerSeries.pderiv t Y))
    (h_step_37389 : ∀ j a,
      e (Z.aux_sym_198 ω a (V' j)) = algebraMap _ _ (∑ t, aux_sym_3836 j t * aux_sym_7259 ω o w aux_sym_10735 a t))
    (h_step_20736 : ∀ j I, V' j (Z.aux_sym_177 ω I₀ I) = 0) (P : Fin d → Fin ω.g)
    (hP : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => ∑ t, aux_sym_3836 j t * aux_sym_7259 ω o w aux_sym_10735 (P i) t).det ≠ 0) :
    ∃ (V : Fin d → Derivation ℚ Z.K Z.K) (h_step_24890 : Fin d → T → MvPowerSeries T F),
      (∀ j t, AuxNs1037 x w (h_step_24890 j t)) ∧
      (∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
        e (V j y) = algebraMap _ _ (∑ t, h_step_24890 j t * MvPowerSeries.pderiv t Y)) ∧
      (∀ j I, V j (Z.aux_sym_177 ω I₀ I) = 0) ∧ ∀ i j, Z.aux_sym_198 ω (P i) (V j) = if i = j then 1 else 0 := by
  classical
  set N : Matrix (Fin d) (Fin d) Z.K := Matrix.of fun i j => Z.aux_sym_198 ω (P i) (V' j)
  set M : Matrix (Fin d) (Fin d) (MvPowerSeries T F) :=
    Matrix.of fun i j => ∑ t, aux_sym_3836 j t * aux_sym_7259 ω o w aux_sym_10735 (P i) t
  have hNM : ∀ i j,
      (e : Z.K →+* FractionRing (MvPowerSeries T F)) (N i j) = algebraMap _ _ (M i j) :=
    fun i j => h_step_37389 j (P i)
  have h_step_865 : ∀ i j, AuxNs1037 x w (M i j) := fun i j =>
    AuxNs1037.aux_sym_39 _ fun t _ => (h_step_8070 j t).mul (aux_lem_16605 ω o hx hw0 h_step_41654 hw aux_sym_10735 (P i) t)
  have h_step_19339 : IsUnit M.det := det_lem_14 hP
  have h_step_3933 : IsUnit N.det := isUnit_iff_ne_zero.mpr (det_ne_zero_of_alg_hom_lem _ hNM h_step_19339)
  have hinv : ∀ l j, e (N⁻¹ l j) = algebraMap _ _ (M⁻¹ l j) := fun l j =>
    alg_hom_eq_of_det_lem (e : Z.K →+* FractionRing (MvPowerSeries T F)) hNM h_step_19339 l j
  refine ⟨fun j => ∑ l, N⁻¹ l j • V' l, fun j t => ∑ l, M⁻¹ l j * aux_sym_3836 l t, ?_, ?_, ?_, ?_⟩
  · intro j t
    exact AuxNs1037.aux_sym_39 _ fun l _ => (AuxNs1037.of_det_lem hw0 h_step_865 hP l j).mul (h_step_8070 l t)
  · intro j y Y hy
    exact mvpoly_alg_hom_of_derivation_lem_2 Z hV' (fun l => hinv l j) hy
  · intro j I
    simp [h_step_20736]
  · intro i j
    rw [AuxNs455.sum_eq_of_derivation_lem_2]
    calc ∑ l, N⁻¹ l j * Z.aux_sym_198 ω (P i) (V' l) = (N * N⁻¹) i j := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      _ = if i = j then 1 else 0 := by
          rw [Matrix.mul_nonsing_inv _ h_step_3933, Matrix.one_apply]

end AuxNs3019.AuxNs4389
