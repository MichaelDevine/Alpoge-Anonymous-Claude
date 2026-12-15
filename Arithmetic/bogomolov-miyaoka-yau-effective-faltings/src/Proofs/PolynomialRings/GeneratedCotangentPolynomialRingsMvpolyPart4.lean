module
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsMvpolyPart5
public import Proofs.MatrixLinear.GeneratedCotangentMatrixDetNePart2
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsMvpoly

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

theorem polynomial_rings_prop_of_mvpoly_poly_lem_686 {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_hyp_20042 : Type}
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
    ∃ (P : Fin d → Fin ω.g) (V : Fin d → Derivation ℚ Z.K Z.K)
      (h_le_hyp_6934 : Fin d → T → MvPowerSeries T F),
      (∀ j t, PolynomialRingsNs314 x w (h_le_hyp_6934 j t)) ∧
      (∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
        e (V j y) = algebraMap _ _ (∑ t, h_le_hyp_6934 j t * MvPowerSeries.pderiv t Y)) ∧
      (∀ j I, V j (Z.artin_galois_eq_lem_56 ω I₀ I) = 0) ∧
      ∀ i j, Z.sum_eq_lem_32 ω (P i) (V j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨V', IsNormLePred22, h_exp_le_hyp_16, hV', h_step_hyp_42372, h_step_hyp_23430, hδ⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_400 ω o Z T mvpoly_poly_fld_6 x hx w hw0 h_mem_hyp_3222 hw
    wittSubspaceDef_1026 e ν h_mvpoly_poly_eq_hyp_4 I₀ sumDef_264 h_eq_hyp_4880 h₀ R C det_exists_lem_30 hμ
  obtain ⟨P, hP⟩ := matrix_det_ne_zero_of_sum_lem_12
    (fun a t => MvPowerSeries.constantCoeff (derivSumDef_6 ω o w wittSubspaceDef_1026 a t)) I₀ ν
    (by rw [matrixDetDef_6, RingHom.map_det] at h₀; exact h₀) C
    (fun j t => MvPowerSeries.constantCoeff (IsNormLePred22 j t)) (fun j j' => by rw [hδ]; split_ifs <;> simp)
  refine ⟨P, polynomial_rings_prop_of_mvpoly_poly_lem_54 ω o Z T mvpoly_poly_fld_6 x hx w hw0 h_mem_hyp_3222 hw wittSubspaceDef_1026 e I₀ V' IsNormLePred22 h_exp_le_hyp_16 hV' h_step_hyp_42372
    h_step_hyp_23430 P ?_⟩
  rw [RingHom.map_det]
  convert hP using 2
  ext i j
  simp [map_sum]

end Corollaries.GeneratedCotangent
