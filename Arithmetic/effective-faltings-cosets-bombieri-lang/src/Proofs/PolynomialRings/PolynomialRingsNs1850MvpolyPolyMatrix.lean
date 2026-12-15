module
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.PolynomialRingsNs1850
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def mvpolyPolyMatrixDef_122 {A : Type} [CommRing A] [Algebra ℤ A] (T : Finset ι) (mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ)
    (x : ι → A) :
    Matrix {i // i ∉ T} {i // i ∉ T} A :=
  Matrix.of fun i l => aeval x (pderiv l.1 (mvpoly_poly_fld_6 i.1))

private lemma witt_subspace_eq_of_mvpoly_poly_lem_132 {σ A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A]
    [Algebra ℤ B] (φ : A →+* B) (w : σ → A) (p : MvPolynomial σ ℤ) :
    aeval (φ ∘ w) p = φ (aeval w p) := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private lemma polynomial_rings_prop_of_sum_lem_4 {M : Type} [AddCommMonoid M] (T : Finset ι)
    (f : ι → M) (hf : ∀ l ∈ T, f l = 0) :
    ∑ l, f l = ∑ l : {l // l ∉ T}, f l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f,
    Finset.sum_eq_zero (fun l _ => hf l.1 l.2), zero_add]

private lemma det_iff_of_mvpoly_poly_lem {F : Type} [Field F] [Algebra ℤ F] (T : Finset ι)
    (mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ) (x : ι → F) :
    IsMvpolyPolyPropPred238 T mvpoly_poly_fld_6 x ↔ (∀ i ∉ T, aeval x (mvpoly_poly_fld_6 i) = 0) ∧ (mvpolyPolyMatrixDef_122 T mvpoly_poly_fld_6 x).det ≠ 0 := by
  refine and_congr_right fun _ => ⟨fun h diff_det_eq_of_matrix_lem_6 => ?_, fun diff_det_eq_of_matrix_lem_6 v core_arithmetic_eq_lem_15176 hs => ?_⟩
  · obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr diff_det_eq_of_matrix_lem_6
    let v : ι → F := fun l => if h : l ∈ T then 0 else u ⟨l, h⟩
    have core_arithmetic_eq_lem_15176 : v = 0 := by
      refine h v (fun l hl => by simp [v, hl]) (fun i hi => ?_)
      rw [polynomial_rings_prop_of_sum_lem_4 T _ (fun l hl => by simp [v, hl])]
      have := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, mvpolyPolyMatrixDef_122, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, mul_comm]
    exact hu0 (funext fun d => by simpa [v, d.2] using congrFun core_arithmetic_eq_lem_15176 d.1)
  · by_contra coeff_ne_zero_of_val_lem
    let u : {i // i ∉ T} → F := fun d => v d.1
    have hu : (mvpolyPolyMatrixDef_122 T mvpoly_poly_fld_6 x).mulVec u = 0 := by
      funext i
      have := hs i.1 i.2
      rw [polynomial_rings_prop_of_sum_lem_4 T _ (fun l hl => by simp [core_arithmetic_eq_lem_15176 l hl])] at this
      simp only [Matrix.mulVec, dotProduct, mvpolyPolyMatrixDef_122, Matrix.of_apply, Pi.zero_apply, u]
      rw [← this]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hu0 : u ≠ 0 := by
      intro h0
      refine coeff_ne_zero_of_val_lem (funext fun l => ?_)
      by_cases hl : l ∈ T
      · exact core_arithmetic_eq_lem_15176 l hl
      · exact congrFun h0 ⟨l, hl⟩
    exact diff_det_eq_of_matrix_lem_6 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu0, hu⟩)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_290 {ι F : Type} [Fintype ι] [Field F] (T : Finset ι)
    (mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : IsMvpolyPolyPropPred238 T mvpoly_poly_fld_6 x) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l) (hw : ∀ i ∉ T, aeval w (mvpoly_poly_fld_6 i) = 0) :
    IsMvpolyPolyPropPred238 T mvpoly_poly_fld_6
      (fun i => algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F)) (w i)) := by
  classical
  set φ := algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  have hW : (fun i => φ (w i)) = φ ∘ w := rfl
  have hx0 : (MvPowerSeries.constantCoeff : MvPowerSeries T F →+* F) ∘ w = x := funext hw0
  rw [det_iff_of_mvpoly_poly_lem] at hx ⊢
  refine ⟨fun i hi => by rw [hW, witt_subspace_eq_of_mvpoly_poly_lem_132, hw i hi, map_zero], ?_⟩
  have h_le_hyp_6852 : mvpolyPolyMatrixDef_122 T mvpoly_poly_fld_6 (φ ∘ w) = φ.mapMatrix (mvpolyPolyMatrixDef_122 T mvpoly_poly_fld_6 w) := by
    ext i l
    simp [mvpolyPolyMatrixDef_122, witt_subspace_eq_of_mvpoly_poly_lem_132]
  have h_step_hyp_34420 : (MvPowerSeries.constantCoeff : MvPowerSeries T F →+* F).mapMatrix
      (mvpolyPolyMatrixDef_122 T mvpoly_poly_fld_6 w) = mvpolyPolyMatrixDef_122 T mvpoly_poly_fld_6 x := by
    ext i l
    simp [mvpolyPolyMatrixDef_122, ← hx0, witt_subspace_eq_of_mvpoly_poly_lem_132]
  rw [hW, h_le_hyp_6852, ← RingHom.map_det]
  intro h0
  apply hx.2
  have hinj := IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  rw [← h_step_hyp_34420, ← RingHom.map_det, hinj (h0.trans (map_zero φ).symm), map_zero]

end Corollaries.GeneratedCotangent.PolynomialRingsNs1850
