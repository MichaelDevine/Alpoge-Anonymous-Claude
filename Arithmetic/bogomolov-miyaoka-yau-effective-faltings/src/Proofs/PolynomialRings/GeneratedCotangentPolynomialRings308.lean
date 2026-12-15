module
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRings1210
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsDeriv

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}

theorem polynomial_rings_prop_lem_308 [CharZero F] (hx : Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 T mvpoly_poly_fld_6 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_mem_hyp_3222 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvpoly_poly_fld_6 i) = 0) (wittSubspaceDef_1026 : Fin (r + 1) → ι)
    (h_le_hyp_6934 : Fin d → T → MvPowerSeries T F)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (h_step_hyp_7622 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (h_mem_hyp_1606 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, h_le_hyp_6934 j t * MvPowerSeries.pderiv t f))
    (ψ : polynomialRingsDef_1004 x w →ₐ[F] artinGaloisDef_1238 Φ w wittSubspaceDef_1026)
    (hψ : ∀ f, (ψ f : ArtinGaloisStruct652 F d) = algebraMap _ (ArtinGaloisStruct652 F d) (Φ f)) {c : ℕ}
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, PolynomialRingsNs314 x w (Q i))
    (h_le_hyp_1918 : ∀ i j, ∑ t, h_le_hyp_6934 j t * MvPowerSeries.pderiv t (Q i) = 0)
    (D : Derivation (AlgebraicClosure F) (artinGaloisDef_1238 Φ w wittSubspaceDef_1026) (artinGaloisDef_1238 Φ w wittSubspaceDef_1026)) (i : Fin c) :
    ∑ t : T, D (ψ ⟨w t, polynomial_rings_eq_lem_6770 (t : ι)⟩) *
      ψ ⟨MvPowerSeries.pderiv t (Q i), (hQ i).mvpoly_poly_eq_of_computable_lem hx hw0 h_mem_hyp_3222 hw t⟩ = 0 := by
  have hsum := polynomial_rings_prop_of_mvpoly_poly_lem_88 hx hw0 h_mem_hyp_3222 hw ψ (D.restrictScalars F) ⟨Q i, hQ i⟩
  have hconst : ψ ⟨Q i, hQ i⟩ = algebraMap (AlgebraicClosure F) (artinGaloisDef_1238 Φ w wittSubspaceDef_1026)
      (algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff (Q i))) :=
    polynomial_rings_prop_of_deriv_sum_lem wittSubspaceDef_1026 h_le_hyp_6934 Φ h_step_hyp_7622 h_mem_hyp_1606 ψ hψ ⟨Q i, hQ i⟩ fun j => h_le_hyp_1918 i j
  simp only [Derivation.coe_restrictScalars] at hsum
  rw [hconst, Derivation.map_algebraMap] at hsum
  exact hsum.symm

theorem polynomial_rings_prop_lem_788 (hx : Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 T mvpoly_poly_fld_6 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_mem_hyp_3222 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvpoly_poly_fld_6 i) = 0) (wittSubspaceDef_1026 : Fin (r + 1) → ι)
    (h_le_hyp_6934 : Fin d → T → MvPowerSeries T F) (hcU : ∀ j t, PolynomialRingsNs314 x w (h_le_hyp_6934 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : polynomialRingsDef_1004 x w →ₐ[F] artinGaloisDef_1238 Φ w wittSubspaceDef_1026)
    (Θ : Fin d → Derivation (AlgebraicClosure F) (artinGaloisDef_1238 Φ w wittSubspaceDef_1026) (artinGaloisDef_1238 Φ w wittSubspaceDef_1026))
    (hΘ : ∀ j f, Θ j (ψ f) = ψ ⟨∑ t, h_le_hyp_6934 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
      sum_prop_lem_28 (hcU j) fun t =>
        (polynomial_rings_iff_lem_302.mp f.2).mvpoly_poly_eq_of_computable_lem hx hw0 h_mem_hyp_3222 hw t⟩) (j : Fin d) (t : T) :
    Θ j (ψ ⟨w t, polynomial_rings_eq_lem_6770 (t : ι)⟩) = ψ ⟨h_le_hyp_6934 j t, hcU j t⟩ := by
  classical
  rw [hΘ j]
  congr 1
  apply Subtype.ext
  change ∑ s, h_le_hyp_6934 j s * MvPowerSeries.pderiv s (w t) = h_le_hyp_6934 j t
  have h_step_hyp_10856 : ∀ s : T, MvPowerSeries.pderiv s (w t) = if t = s then 1 else 0 := by
    intro s
    rw [h_mem_hyp_3222 t, map_add, Derivation.map_algebraMap, zero_add]
    split_ifs with h
    · subst h
      exact MvPowerSeries.pderiv_X_self
    · exact MvPowerSeries.pderiv_X_of_ne h
  simp only [h_step_hyp_10856, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem polynomial_rings_prop_lem_772 (hx : Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 T mvpoly_poly_fld_6 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_mem_hyp_3222 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvpoly_poly_fld_6 i) = 0) (wittSubspaceDef_1026 : Fin (r + 1) → ι)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : polynomialRingsDef_1004 x w →ₐ[F] artinGaloisDef_1238 Φ w wittSubspaceDef_1026) {c : ℕ} (C : Fin c ⊕ Fin d ≃ T)
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, PolynomialRingsNs314 x w (Q i))
    (h_step_hyp_13568 : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => MvPowerSeries.pderiv (C (.inl j)) (Q i)).det ≠ 0) :
    (Matrix.of fun i j =>
      ψ ⟨MvPowerSeries.pderiv (C (.inl j)) (Q i), (hQ i).mvpoly_poly_eq_of_computable_lem hx hw0 h_mem_hyp_3222 hw (C (.inl j))⟩).det
      ≠ 0 := by
  let M : Matrix (Fin c) (Fin c) (polynomialRingsDef_1004 x w) := Matrix.of fun i j =>
    ⟨MvPowerSeries.pderiv (C (.inl j)) (Q i), (hQ i).mvpoly_poly_eq_of_computable_lem hx hw0 h_mem_hyp_3222 hw (C (.inl j))⟩
  have hM : MvPowerSeries.constantCoeff (M.det : MvPowerSeries T F) ≠ 0 := by
    rw [show (M.det : MvPowerSeries T F) = (polynomialRingsDef_1004 x w).val.toRingHom M.det from rfl,
      RingHom.map_det]
    exact h_step_hyp_13568
  have coeff_ne_zero_of_val_lem : ψ M.det ≠ 0 := by
    intro h0
    have hinv : PolynomialRingsNs314 x w (M.det : MvPowerSeries T F)⁻¹ := PolynomialRingsNs314.core_arithmetic_eq_lem_90 hw0 M.det.2 hM
    have hunit : M.det * ⟨_, hinv⟩ = 1 := Subtype.ext (MvPowerSeries.mul_inv_cancel _ hM)
    have himage := congrArg ψ hunit
    rw [map_mul, h0, zero_mul, map_one] at himage
    exact zero_ne_one himage
  change ((ψ : polynomialRingsDef_1004 x w →+* artinGaloisDef_1238 Φ w wittSubspaceDef_1026).mapMatrix M).det ≠ 0
  rwa [← RingHom.map_det]

end Corollaries.GeneratedCotangent
