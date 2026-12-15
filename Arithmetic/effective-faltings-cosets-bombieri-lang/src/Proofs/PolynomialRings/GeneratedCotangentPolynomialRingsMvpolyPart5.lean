module
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsEqPart3
public import Proofs.CoreArithmetic.GeneratedCotangentTransportMatrixEqZero
public import Proofs.PolynomialRings.GeneratedCotangentCoreArithmetic8
public import Proofs.PolynomialRings.GeneratedCotangentSumMem2048


@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

theorem polynomial_rings_prop_of_mvpoly_poly_lem_400 {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_hyp_20042 : Type}
    {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} (ω : ArtinGaloisHelpersNs4 ρ) (o : Fin (r + 1)) (Z : PolynomialRingsNs116 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} [Fintype ι] (T : Finset ι)
    (mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 T mvpoly_poly_fld_6 x)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_mem_hyp_3222 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvpoly_poly_fld_6 i) = 0) (wittSubspaceDef_1026 : Fin (r + 1) → ι)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (h_mvpoly_poly_eq_hyp_4 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (I₀ : Fin Z.n → Fin ω.g)
    (sumDef_264 : ∀ a s, e (Z.sum_eq_lem_32 ω a (Z.D s)) = algebraMap _ _ (derivSumDef_6 ω o w wittSubspaceDef_1026 a (ν s)))
    (h_eq_hyp_4880 : ∀ I, e (Z.artin_galois_eq_lem_56 ω I₀ I) = algebraMap _ _ (polynomialRingsDef_152 ω o w wittSubspaceDef_1026 ν I₀ I))
    (h₀ : MvPowerSeries.constantCoeff (matrixDetDef_6 ω o w wittSubspaceDef_1026 ν I₀) ≠ 0) {c d : ℕ}
    (R : Fin c → Fin Z.n → Fin ω.g) (C : Fin c ⊕ Fin d ≃ Fin Z.n)
    (det_exists_lem_30 : ∀ δ : Derivation ℚ Z.K Z.K, (∀ i, δ (Z.artin_galois_eq_lem_56 ω I₀ (R i)) = 0) →
      ∀ I, δ (Z.artin_galois_eq_lem_56 ω I₀ I) = 0)
    (hμ : MvPowerSeries.constantCoeff (Matrix.of fun i j =>
      MvPowerSeries.pderiv (ν (C (.inl j))) (polynomialRingsDef_152 ω o w wittSubspaceDef_1026 ν I₀ (R i))).det ≠ 0) :
    ∃ (V' : Fin d → Derivation ℚ Z.K Z.K) (IsNormLePred22 : Fin d → T → MvPowerSeries T F),
      (∀ j t, PolynomialRingsNs314 x w (IsNormLePred22 j t)) ∧
      (∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
        e (V' j y) = algebraMap _ _ (∑ t, IsNormLePred22 j t * MvPowerSeries.pderiv t Y)) ∧
      (∀ j a, e (Z.sum_eq_lem_32 ω a (V' j)) =
        algebraMap _ _ (∑ t, IsNormLePred22 j t * derivSumDef_6 ω o w wittSubspaceDef_1026 a t)) ∧
      (∀ j I, V' j (Z.artin_galois_eq_lem_56 ω I₀ I) = 0) ∧
      ∀ j j', IsNormLePred22 j (ν (C (.inr j'))) = if j = j' then 1 else 0 := by
  classical
  let A : Matrix (Fin c) (Fin c ⊕ Fin d) Z.K := Matrix.of fun i b => Z.D (C b) (Z.artin_galois_eq_lem_56 ω I₀ (R i))
  let M : Matrix (Fin c) (Fin c ⊕ Fin d) (MvPowerSeries T F) :=
    Matrix.of fun i b => MvPowerSeries.pderiv (ν (C b)) (polynomialRingsDef_152 ω o w wittSubspaceDef_1026 ν I₀ (R i))
  have h_mem_hyp_2498 : ∀ i b, e (A i b) = algebraMap _ _ (M i b) := fun i b => h_mvpoly_poly_eq_hyp_4 _ _ _ (h_eq_hyp_4880 _)
  have h_step_hyp_1040 : ∀ i b, PolynomialRingsNs314 x w (M i b) := fun i b =>
    PolynomialRingsNs314.mvpoly_poly_eq_of_computable_lem hx hw0 h_mem_hyp_3222 hw (polynomial_rings_prop_lem_532 ω o hx hw0 h_mem_hyp_3222 hw wittSubspaceDef_1026 ν I₀ (R i) h₀) _
  let IsCoreArithmeticLePred128 : Matrix (Fin c) (Fin c) Z.K := Matrix.of fun i j => A i (.inl j)
  let IsExpNormAbsExistsPred2 : Matrix (Fin c) (Fin c) (MvPowerSeries T F) := Matrix.of fun i j => M i (.inl j)
  have h_step_hyp_17768 : ∀ i j,
      (e : Z.K →+* FractionRing (MvPowerSeries T F)) (IsCoreArithmeticLePred128 i j) = algebraMap _ _ (IsExpNormAbsExistsPred2 i j) :=
    fun i j => h_mem_hyp_2498 i (.inl j)
  have h_det_ne_zero_hyp_6 : MvPowerSeries.constantCoeff IsExpNormAbsExistsPred2.det ≠ 0 := hμ
  have h_det_hyp_56 : IsUnit IsExpNormAbsExistsPred2.det := det_prop_lem_10 h_det_ne_zero_hyp_6
  have h_det_ne_zero_hyp_42 : IsCoreArithmeticLePred128.det ≠ 0 := det_ne_zero_lem_152 _ h_step_hyp_17768 h_det_hyp_56
  have hinv : ∀ i j, e (IsCoreArithmeticLePred128⁻¹ i j) = algebraMap _ _ (IsExpNormAbsExistsPred2⁻¹ i j) :=
    core_arithmetic_eq_of_det_lem_6 _ h_step_hyp_17768 h_det_hyp_56
  have h_step_hyp_29966 : ∀ i j, PolynomialRingsNs314 x w (IsExpNormAbsExistsPred2⁻¹ i j) :=
    PolynomialRingsNs314.polynomial_rings_prop_of_det_lem hw0 (fun i j => h_step_hyp_1040 i (.inl j)) h_det_ne_zero_hyp_6
  let v : Fin d → Fin c ⊕ Fin d → Z.K := fun j =>
    Sum.elim (-(IsCoreArithmeticLePred128⁻¹.mulVec fun i => A i (.inr j))) (Pi.single j 1)
  let U : Fin d → Fin c ⊕ Fin d → MvPowerSeries T F := fun j =>
    Sum.elim (-(IsExpNormAbsExistsPred2⁻¹.mulVec fun i => M i (.inr j))) (Pi.single j 1)
  have hvU : ∀ j b, e (v j b) = algebraMap _ _ (U j b) := by
    intro j b
    rcases b with i | j'
    · simp only [v, U, Sum.elim_inl, Pi.neg_apply, Matrix.mulVec, dotProduct, map_neg, map_sum,
        map_mul, hinv, h_mem_hyp_2498]
    · simp only [v, U, Sum.elim_inr, Pi.single_apply]
      split_ifs <;> simp
  have h_step_hyp_58522 : ∀ (p : Prop) [Decidable p],
      PolynomialRingsNs314 x w (if p then 1 else 0 : MvPowerSeries T F) := fun p _ => by
    simpa [apply_ite] using schemes_curves_eq_lem_3922 (x := x) (w := w) (if p then 1 else 0)
  have h_step_hyp_730 : ∀ j b, PolynomialRingsNs314 x w (U j b) := by
    intro j b
    rcases b with i | j'
    · simp only [U, Sum.elim_inl, Pi.neg_apply, Matrix.mulVec, dotProduct]
      exact (PolynomialRingsNs314.core_arithmetic_prop_lem_8 _ fun l _ => (h_step_hyp_29966 i l).mul (h_step_hyp_1040 l (.inr j))).mvpoly_poly_eq_lem_14
    · simpa only [U, Sum.elim_inr, Pi.single_apply] using h_step_hyp_58522 _
  let V' : Fin d → Derivation ℚ Z.K Z.K := fun j => ∑ b, v j b • Z.D (C b)
  let IsNormLePred22 : Fin d → T → MvPowerSeries T F := fun j t => ∑ b, U j b * (if t = ν (C b) then 1 else 0)
  refine ⟨V', IsNormLePred22, ?_, ?_, ?_, ?_, ?_⟩
  · intro j t
    exact PolynomialRingsNs314.core_arithmetic_prop_lem_8 _ fun b _ => (h_step_hyp_730 j b).mul (h_step_hyp_58522 _)
  · intro j y Y hy
    exact deriv_sum_eq_lem_32 Z (fun b y Y hy => deriv_sum_eq_lem_12 Z h_mvpoly_poly_eq_hyp_4 (C b) hy) (hvU j) hy
  · intro j a
    exact sum_eq_lem_1814 Z ω (fun b a => sum_eq_lem_1316 Z ω sumDef_264 a (C b)) (hvU j) a
  · intro j
    refine det_exists_lem_30 (V' j) fun i => ?_
    have h := congrFun (matrix_eq_zero_of_det_lem_2 A h_det_ne_zero_hyp_42 j) i
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at h
    rw [← h]
    simp only [V']
    rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, mul_comm]
    rfl
  · intro j j'
    simp only [IsNormLePred22, ν.apply_eq_iff_eq, C.apply_eq_iff_eq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, U, Sum.elim_inr, Pi.single_apply]
    exact if_congr eq_comm rfl rfl

end Corollaries.GeneratedCotangent
