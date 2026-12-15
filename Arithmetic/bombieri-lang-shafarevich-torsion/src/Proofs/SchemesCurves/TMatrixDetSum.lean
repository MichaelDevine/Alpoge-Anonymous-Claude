import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSpecMap
import Proofs.ComplexAnalytic.KAnalyticEqDiff

namespace SchemesCurvesNs286.T

open CategoryTheory AlgebraicGeometry Matrix ArtinGaloisNs790 CoreArithmeticNs1168.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgClosureLoc10} {e : AlgebraicNumbers →+* ℂ} {B : SchemesCurvesNs602 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ SchemesCurvesNs36.ArtinGaloisNs1088 B (e.comp (algebraMap M AlgebraicNumbers))} {σ : RingAut ℂ}
section WittSubspaceNs1056
variable {W : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {T : W →ₗ[ℚ] W}

def IsMatrixDetSumNeZeroPred4 (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) {κ : Type} [Fintype κ] (e f : κ → W) (w : W) : W :=
  w - (∑ i, β w (f i) • e i - ∑ i, β w (e i) • f i)

variable {κ : Type} [Fintype κ] [DecidableEq κ] {e f : κ → W} {s : Matrix κ κ ℤ}
end WittSubspaceNs1056

theorem det_ne_zero_of_matrix_lem_32 {E : Matrix (Fin g) (Fin g) ℂ} (h : H.PosDef) {c : ℝ} (hc : 0 < c)
    (artin_galois_prop_of_ideal_lem_22 : ∀ i j, ((Nᴴ * H * N) i j).im = 0) (complexAnalyticDef_42 : ∀ i j, ((Eᴴ * H * E) i j).im = 0)
    (coreArithmeticDef_570 : ∀ i j, ((Nᴴ * H * E) i j).im = if i = j then c else 0) :
    N.det ≠ 0 ∧ MatrixLinearNs1282 (N⁻¹ * E) := by
  have real : ∀ {A : Matrix (Fin g) (Fin g) ℂ}, (∀ i j, (A i j).im = 0) → A.map star = A :=
    fun hA => Matrix.ext fun i j => Complex.conj_eq_iff_im.2 (hA i j)
  have val_lt_lem_128 : ∀ (A : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ),
      star (A *ᵥ z) = A.map star *ᵥ star z := fun A z => by
    ext i; simp [mulVec, dotProduct]
  have mm : ∀ A B : Matrix (Fin g) (Fin g) ℂ, (A * B).map star = A.map star * B.map star :=
    fun A B => by ext i j; simp [mul_apply]
  have matrix_linear_le_lem_368 : ∀ A : Matrix (Fin g) (Fin g) ℂ, Aᴴ = (A.map star)ᵀ := fun A => rfl
  have c0 : (2 * Complex.I * c : ℂ) ≠ 0 := by simp [hc.ne']
  have convexMeasureDef_96 : Nᴴ * H * E - (Nᴴ * H * E).map star = (2 * Complex.I * c : ℂ) • 1 := by
    ext i j
    have := coreArithmeticDef_570 i j
    rw [Matrix.sub_apply, map_apply, Complex.star_def, Complex.sub_conj, this, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
    ring
  have inj : ∀ z, N *ᵥ z = 0 → z = 0 := fun z hz => by
    have h1 : (Nᴴ * H * N) *ᵥ star z = 0 := by
      rw [← real artin_galois_prop_of_ideal_lem_22, ← val_lt_lem_128, ← mulVec_mulVec, hz, mulVec_zero, star_zero]
    have h2 : N *ᵥ star z = 0 := by
      by_contra hn
      have := h.dotProduct_mulVec_pos hn
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h1] at this
      simp at this
    have h3 : ∀ y, N *ᵥ y = 0 → (Nᴴ * H * E)ᴴ *ᵥ y = 0 := fun y hy => by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← mulVec_mulVec,
        ← mulVec_mulVec, hy, mulVec_zero, mulVec_zero]
    have h4 := congrArg star (h3 _ h2)
    rw [val_lt_lem_128, star_star, star_zero] at h4
    have h5 : (Nᴴ * H * E)ᴴ.map star = (Nᴴ * H * E)ᵀ := Matrix.ext fun _ _ => star_star _
    have core_arithmetic_eq_lem_23628 := congrArg (fun A => Aᵀ *ᵥ z) convexMeasureDef_96
    simp only [transpose_sub, sub_mulVec] at core_arithmetic_eq_lem_23628
    rw [← h5, h4, ← matrix_linear_le_lem_368, h3 z hz, transpose_smul, transpose_one, smul_mulVec, one_mulVec,
      sub_zero] at core_arithmetic_eq_lem_23628
    exact (smul_eq_zero.1 core_arithmetic_eq_lem_23628.symm).resolve_left c0
  have inj' : Function.Injective N.mulVec :=
    (injective_iff_map_eq_zero N.mulVecLin).2 inj
  have d0 : N.det ≠ 0 := fun h0 => by
    obtain ⟨v, v0, core_arithmetic_eq_lem_15176⟩ := exists_mulVec_eq_zero_iff.2 h0
    exact v0 (inj v core_arithmetic_eq_lem_15176)
  have hG := h.conjTranspose_mul_mul_same inj'
  obtain ⟨Ω, rfl⟩ : ∃ Ω, E = N * Ω := ⟨N⁻¹ * E, by rw [mul_nonsing_inv_cancel_left _ _ d0.isUnit]⟩
  rw [nonsing_inv_mul_cancel_left _ _ d0.isUnit]
  refine ⟨d0, ?_⟩
  have e1 : Nᴴ * H * (N * Ω) = Nᴴ * H * N * Ω := by simp only [Matrix.mul_assoc]
  have e2 : (N * Ω)ᴴ * H * (N * Ω) = Ωᴴ * (Nᴴ * H * N * Ω) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e1] at convexMeasureDef_96
  rw [e2] at complexAnalyticDef_42
  have matrixLinearDef_1292 := real artin_galois_prop_of_ideal_lem_22
  generalize Nᴴ * H * N = G at *
  have subsetLogPrice : Gᵀ = G := by rw [← matrixLinearDef_1292, ← matrix_linear_le_lem_368, hG.1.eq, matrixLinearDef_1292]
  rw [mm, matrixLinearDef_1292] at convexMeasureDef_96
  have linear_recurrence_eq_lem_486 : G * Ω.map star = G * Ω - (2 * Complex.I * c : ℂ) • 1 := by rw [← convexMeasureDef_96]; abel
  have linear_recurrence_eq_lem_500 : Ωᴴ * G = Ωᵀ * G - (2 * Complex.I * c : ℂ) • 1 := by
    have := congrArg transpose linear_recurrence_eq_lem_486
    rwa [transpose_mul, transpose_sub, transpose_mul, subsetLogPrice, transpose_smul, transpose_one] at this
  have linear_recurrence_eq_lem_320 := real complexAnalyticDef_42
  have linear_recurrence_eq_lem_844 : Ωᴴ.map star = Ωᵀ := by ext; simp
  rw [mm, mm, matrixLinearDef_1292, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_486, ← Matrix.mul_assoc Ωᴴ, linear_recurrence_eq_lem_500, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc, sub_right_inj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul] at linear_recurrence_eq_lem_320
  have IsMatrixSumEqPred2 : Ωᵀ = Ω := smul_right_injective _ c0 linear_recurrence_eq_lem_320
  refine ⟨IsMatrixSumEqPred2, ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Fin g) (Fin g) ℂ, Y = (Ω.map Complex.im).map (↑) := ⟨_, rfl⟩
  have core_arithmetic_le_lem_1694 : Ω - Ω.map star = (2 * Complex.I : ℂ) • Y := by
    ext i j
    rw [Matrix.sub_apply, map_apply, Complex.star_def, Complex.sub_conj, hY]
    simp
    ring
  have y2 : G * Y = (c : ℂ) • 1 := by
    rw [← Matrix.mul_sub, core_arithmetic_le_lem_1694, Matrix.mul_smul, mul_smul _ (c : ℂ)] at convexMeasureDef_96
    exact smul_right_injective _ (by simp) convexMeasureDef_96
  have h_val_hyp_172 : Y = (c : ℂ) • G⁻¹ := by
    have := congrArg (G⁻¹ * ·) y2
    simpa only [nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 hG.isUnit),
      Matrix.mul_smul, Matrix.mul_one] using this
  have IsWittSubspaceLtPred50 : Y.PosDef := h_val_hyp_172 ▸ hG.inv.smul (by exact_mod_cast hc)
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simpa using congrArg Complex.im (congrFun (congrFun IsMatrixSumEqPred2 i) j)
  · have := IsWittSubspaceLtPred50.dotProduct_mulVec_pos (x := artinGaloisDef_132 x) fun h0 => hx (funext fun i => by
      simpa [artinGaloisDef_132] using congrFun h0 i)
    have e : star (artinGaloisDef_132 x) ⬝ᵥ Y *ᵥ artinGaloisDef_132 x = ((star x ⬝ᵥ Ω.map Complex.im *ᵥ x : ℝ) : ℂ) := by
      simp [hY, artinGaloisDef_132, dotProduct, mulVec]
    rw [e] at this
    exact_mod_cast this

theorem schemes_curves_eq_lem_946 (h : MatrixLinearNs1282 Ω) {a b : V (Fin g)} (e : convex_measure_exists_lem_240 Ω a = convex_measure_exists_lem_240 Ω b) : a = b := by
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  exact P.injective (by rwa [hP])

end SchemesCurvesNs286.T
