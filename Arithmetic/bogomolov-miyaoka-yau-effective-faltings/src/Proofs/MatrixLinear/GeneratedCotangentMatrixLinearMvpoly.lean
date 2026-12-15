module
public import Proofs.ArtinGalois.GeneratedCotangentSpecialise
public import Proofs.CoreArithmetic.GeneratedCotangentCoreArithmeticLePart2
public import Proofs.PolynomialRings.GeneratedCotangentSeriesArtinGaloisEq
public import Proofs.PolynomialRings.PolynomialRingsNs1740PolynomialRingsDeriv
public import Proofs.PolynomialRings.PolynomialRingsNs1740PolynomialRingsEq
public import Proofs.CoreArithmetic.PolynomialRingsNs1740CoreArithmeticLe
public import Proofs.PolynomialRings.PolynomialRingsNs1850MvpolyPolyMatrixPart2
import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisEq

@[expose] public section


noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

theorem matrix_linear_prop_of_mvpoly_poly_lem_442 {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k}
    {r : ℕ} {h_step_hyp_20042 : Type} [Fintype h_step_hyp_20042] {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} (ω : ArtinGaloisHelpersNs4 ρ)
    (hD : PolynomialRingsNs1504 g θ ρ ω) {F : Type} [Field F] [Algebra k F] (o : Fin (r + 1)) {ι : Type}
    [Fintype ι] (T : Finset ι)
    (mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 T mvpoly_poly_fld_6 x) (m : ℕ)
    (hm : ∀ i ∉ T, Arithmetic2.V.EffectiveForm.Bounded2 m (mvpoly_poly_fld_6 i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (wittSubspaceDef_1026 : Fin (r + 1) → ι) (h_step_hyp_11416 : ι) (h_step_hyp_17298 : x h_step_hyp_11416 = algebraMap k F θ) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_mem_hyp_3222 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvpoly_poly_fld_6 i) = 0) (h_step_hyp_10294 : w h_step_hyp_11416 = algebraMap F (MvPowerSeries T F) (x h_step_hyp_11416))
    (hnew : ∀ h : MvPolynomial ι ℤ, Arithmetic2.V.EffectiveForm.Bounded2 (EffectiveForm.IsCoreArithmeticLePred352 m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    {n : ℕ} (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) (hI : matrixDetDef_6 ω o w wittSubspaceDef_1026 ν I ≠ 0) :
    MvPowerSeries.constantCoeff (matrixDetDef_6 ω o w wittSubspaceDef_1026 ν I) ≠ 0 := by
  classical
  obtain ⟨J, A, matrix_eq_zero_lem_168, hA, hJx, h_mem_hyp_3576⟩ :=
    PolynomialRingsNs1850.mvpoly_poly_exists_lem_266 T mvpoly_poly_fld_6 x hx m hm hcard w h_mem_hyp_3222 hw
  have hn : n ≤ m := by
    rw [← Fintype.card_fin n, Fintype.card_congr ν, Fintype.card_coe]
    exact T.card_le_univ.trans hcard
  have hm1 : 1 ≤ m := by have := hD.artin_galois_le_lem_3206; omega
  have hs := PolynomialRingsNs1740.polynomial_rings_prop_of_deriv_lem_12 (PolynomialRingsNs1498 := A) hD hgm o wittSubspaceDef_1026 h_step_hyp_11416 h_step_hyp_17298 h_step_hyp_10294 hA h_mem_hyp_3576 ν I
  exact hs.polynomial_rings_ne_zero_of_mvpoly_poly_lem_36 hw0 hJx hI fun P hP =>
    hnew P (hP.mono (PolynomialRingsNs1740.core_arithmetic_le_lem_4596 hm1 hn))

theorem matrix_linear_prop_of_mvpoly_poly_lem_150 {g : ℕ} {k : Type} [Field k]
    [NumberField k] {θ : k} {r : ℕ} {h_step_hyp_20042 : Type} [Fintype h_step_hyp_20042]
    {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} (ω : ArtinGaloisHelpersNs4 ρ) (hD : PolynomialRingsNs1504 g θ ρ ω)
    {F : Type} [Field F] [Algebra k F] (o : Fin (r + 1)) {ι : Type} [Fintype ι] (T : Finset ι)
    (mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 T mvpoly_poly_fld_6 x) (m : ℕ) (hm : ∀ i ∉ T, Arithmetic2.V.EffectiveForm.Bounded2 m (mvpoly_poly_fld_6 i))
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) (wittSubspaceDef_1026 : Fin (r + 1) → ι) (h_step_hyp_11416 : ι)
    (h_step_hyp_17298 : x h_step_hyp_11416 = algebraMap k F θ) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_mem_hyp_3222 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvpoly_poly_fld_6 i) = 0) (h_step_hyp_10294 : w h_step_hyp_11416 = algebraMap F (MvPowerSeries T F) (x h_step_hyp_11416))
    (hnew : ∀ h : MvPolynomial ι ℤ, Arithmetic2.V.EffectiveForm.Bounded2 (EffectiveForm.IsCoreArithmeticLePred352 m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    {n : ℕ} (ν : Fin n ≃ T) (I₀ : Fin n → Fin ω.g)
    (h₀ : MvPowerSeries.constantCoeff (matrixDetDef_6 ω o w wittSubspaceDef_1026 ν I₀) ≠ 0) {c : ℕ}
    (R : Fin c → Fin n → Fin ω.g) (C : Fin c → T)
    (hR : (Matrix.of fun i j =>
      MvPowerSeries.pderiv (C j) (polynomialRingsDef_152 ω o w wittSubspaceDef_1026 ν I₀ (R i))).det ≠ 0) :
    MvPowerSeries.constantCoeff (Matrix.of fun i j =>
      MvPowerSeries.pderiv (C j) (polynomialRingsDef_152 ω o w wittSubspaceDef_1026 ν I₀ (R i))).det ≠ 0 := by
  classical
  obtain ⟨J, A, matrix_eq_zero_lem_168, hA, hJx, h_mem_hyp_3576⟩ :=
    PolynomialRingsNs1850.mvpoly_poly_exists_lem_266 T mvpoly_poly_fld_6 x hx m hm hcard w h_mem_hyp_3222 hw
  have hTm : T.card ≤ m := T.card_le_univ.trans hcard
  have hn : n ≤ m := by
    rw [← Fintype.card_fin n, Fintype.card_congr ν, Fintype.card_coe]
    exact hTm
  have hm1 : 1 ≤ m := by have := hD.artin_galois_le_lem_3206; omega
  have hC : Function.Injective C := by
    intro i j hij
    by_contra coeff_ne_zero_of_val_lem
    exact hR (Matrix.det_zero_of_column_eq coeff_ne_zero_of_val_lem fun l => by simp [hij])
  have hc : c ≤ m := by
    have h := Fintype.card_le_of_injective C hC
    rw [Fintype.card_fin, Fintype.card_coe] at h
    exact h.trans hTm
  set μ := matrixDetDef_6 ω o w wittSubspaceDef_1026 ν
  have hs := fun I => PolynomialRingsNs1740.polynomial_rings_prop_of_deriv_lem_12 (PolynomialRingsNs1498 := A) hD hgm o wittSubspaceDef_1026 h_step_hyp_11416 h_step_hyp_17298 h_step_hyp_10294 hA h_mem_hyp_3576 ν I
  have diff_det_eq_of_matrix_lem_6 := PolynomialRingsNs1740.Sized2.det (M := Matrix.of fun i j =>
      μ I₀ * MvPowerSeries.pderiv (C j) (μ (R i)) - μ (R i) * MvPowerSeries.pderiv (C j) (μ I₀))
    fun i j => ((hs I₀).mul ((hs (R i)).mvpoly_poly_eq_of_computable_lem hcard matrix_eq_zero_lem_168 hA h_mem_hyp_3576 (C j))).core_arithmetic_prop_lem_12
      ((hs (R i)).mul ((hs I₀).mvpoly_poly_eq_of_computable_lem hcard matrix_eq_zero_lem_168 hA h_mem_hyp_3576 (C j)))
  have heq : (Matrix.of fun i j =>
      μ I₀ * MvPowerSeries.pderiv (C j) (μ (R i)) - μ (R i) * MvPowerSeries.pderiv (C j) (μ I₀)) =
      (μ I₀ ^ 2) • Matrix.of fun i j =>
        MvPowerSeries.pderiv (C j) (polynomialRingsDef_152 ω o w wittSubspaceDef_1026 ν I₀ (R i)) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, polynomialRingsDef_152]
    rw [PolynomialRingsNs1740.deriv_eq_lem_406 h₀]
  rw [heq, Matrix.det_smul, Fintype.card_fin] at diff_det_eq_of_matrix_lem_6
  have hu : IsUnit ((μ I₀ ^ 2) ^ c) :=
    ((MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h₀)).pow 2).pow c
  have hcc := diff_det_eq_of_matrix_lem_6.polynomial_rings_ne_zero_of_mvpoly_poly_lem_36 hw0 hJx (fun h0 => hR (hu.mul_right_eq_zero.mp h0))
    fun P hP =>
      hnew P (hP.mono (PolynomialRingsNs1740.core_arithmetic_le_lem_364 hm1 hn hc))
  rw [map_mul] at hcc
  exact right_ne_zero_of_mul hcc

end Corollaries.GeneratedCotangent
