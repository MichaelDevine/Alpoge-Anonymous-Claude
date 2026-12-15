module
public import Proofs.MatrixLinear.LogCotangentMatrixLinear1216
public import Proofs.ArtinGalois.LogCotangentArtinGaloisEqPart5
public import Proofs.SchemesCurves.LogCotangentSchemesCurvesMvpoly
public import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisMvpoly

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial GeneratedCotangent

theorem PolynomialRingsNs1216.artin_galois_prop_of_mvpoly_poly_lem_318 (h_le_hyp_14450 : SumStruct54)
    {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {h_step_hyp_20042 : Type}
    {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} (ω : PolynomialRingsNs1216 ρ) (hω : ω.Closed2)
    (hD : GeneratedCotangent.PolynomialRingsNs1504 g θ _ ω.mvpolyPolyDef_616)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1))
    (h_coeff_ne_hyp : z o = 1) (hΛ : ω.Λ o = ∅) {ι : Type} [Fintype ι] (T : Finset ι)
    (mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 T mvpoly_poly_fld_6 x) (m : ℕ)
    (hm : ∀ i ∉ T, Arithmetic2.V.EffectiveForm.Bounded2 m (mvpoly_poly_fld_6 i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (wittSubspaceDef_1026 : Fin (r + 1) → ι) (h_step_hyp_11416 : ι) (hxc : ∀ l, x (wittSubspaceDef_1026 l) = z l) (h_step_hyp_17298 : x h_step_hyp_11416 = algebraMap k F θ)
    (hcov : ∀ i, i = h_step_hyp_11416 ∨ ∃ l, i = wittSubspaceDef_1026 l)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_mem_hyp_3222 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvpoly_poly_fld_6 i) = 0) (h_step_hyp_10294 : w h_step_hyp_11416 = algebraMap F (MvPowerSeries T F) (x h_step_hyp_11416))
    (Z : PolynomialRingsNs116 k r) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (h_mem_hyp_336 : Z.o = o) (h_step_hyp_41830 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (wittSubspaceDef_1026 l)))
    (h_mvpoly_poly_eq_hyp_4 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (h_step_hyp_4080 : ∀ i, aeval Z.ξ (ρ i) = 0) (I₀ : Fin Z.n → Fin ω.g)
    (hI₀ : Z.mvpolyPolyMvpolyDef (fun a i => Z.sum_eq_lem_32 ω.mvpolyPolyDef_616 a (Z.D i)) I₀ ≠ 0)
    (hnew : ∀ h : MvPolynomial ι ℤ, Arithmetic2.V.EffectiveForm.Bounded2 (EffectiveForm.IsCoreArithmeticLePred352 m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    (hnot : ¬ (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.mvpolyPolyMvpolyDef (fun a i => Z.sum_eq_lem_32 ω.mvpolyPolyDef_616 a (Z.D i)) I / Z.mvpolyPolyMvpolyDef (fun a i => Z.sum_eq_lem_32 ω.mvpolyPolyDef_616 a (Z.D i)) I₀))
        (Z.ξ l))) :
    ω.WittSubspaceNs904 fun l => algebraMap F (AlgebraicClosure F) (z l) := by
  classical
  have hinj : Function.Injective
      (algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))) :=
    IsFractionRing.injective _ _
  have he : Function.Injective e := (e : Z.K →+* FractionRing (MvPowerSeries T F)).injective
  have IsConvexMeasureExistsPred82 : ω.IsAbelianHeightsEqZeroPred8 Z.o Z.ξ := ⟨by rw [h_mem_hyp_336]; exact hΛ, Z.one, h_step_hyp_4080⟩
  have hnot' : ¬ ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Z.artin_galois_eq_lem_56 ω.mvpolyPolyDef_616 I₀))) (Z.ξ l) :=
    hnot
  obtain ⟨c, d, R, C, hd, hμK, det_exists_lem_30, h_step_hyp_43754⟩ :=
    matrix_exists_lem_304 (ω := ω.mvpolyPolyDef_616) (Z := Z) h_le_hyp_14450 (ω.matrix_linear_eq_lem_1958 hω Z IsConvexMeasureExistsPred82) I₀ hI₀ hnot'
  have sumDef_264 := polynomial_rings_prop_of_mvpoly_poly_lem_646 ω.mvpolyPolyDef_616 o Z T w wittSubspaceDef_1026 e h_mem_hyp_336 h_step_hyp_41830 ν h_mvpoly_poly_eq_hyp_4
  have hf₀ : matrixDetDef_6 ω.mvpolyPolyDef_616 o w wittSubspaceDef_1026 ν I₀ ≠ 0 := by
    intro h
    apply hI₀
    apply he
    rw [polynomial_rings_prop_of_mvpoly_poly_lem_46 ω.mvpolyPolyDef_616 o Z T w wittSubspaceDef_1026 e h_mem_hyp_336 h_step_hyp_41830 ν h_mvpoly_poly_eq_hyp_4, h, map_zero, map_zero]
  have h₀ := matrix_linear_prop_of_mvpoly_poly_lem_442 ω.mvpolyPolyDef_616 hD o T mvpoly_poly_fld_6 x hx m hm hcard hgm wittSubspaceDef_1026 h_step_hyp_11416 h_step_hyp_17298 w hw0
    h_mem_hyp_3222 hw h_step_hyp_10294 hnew ν I₀ hf₀
  have h_eq_hyp_4880 := fun I => polynomial_rings_prop_of_mvpoly_poly_lem_998 ω.mvpolyPolyDef_616 o Z T w wittSubspaceDef_1026 e h_mem_hyp_336 h_step_hyp_41830 ν h_mvpoly_poly_eq_hyp_4 I₀ I h₀
  have hμ0 : (Matrix.of fun i j =>
      MvPowerSeries.pderiv (ν (C (.inl j))) (polynomialRingsDef_152 ω.mvpolyPolyDef_616 o w wittSubspaceDef_1026 ν I₀ (R i))).det ≠ 0 := by
    intro h
    apply hμK
    apply he
    rw [map_zero, AlgHom.map_det]
    have hM : e.mapMatrix (Matrix.of fun i j => Z.D (C (.inl j)) (Z.artin_galois_eq_lem_56 ω.mvpolyPolyDef_616 I₀ (R i))) =
        (algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))).mapMatrix
          (Matrix.of fun i j =>
            MvPowerSeries.pderiv (ν (C (.inl j))) (polynomialRingsDef_152 ω.mvpolyPolyDef_616 o w wittSubspaceDef_1026 ν I₀ (R i))) := by
      ext i j
      exact h_mvpoly_poly_eq_hyp_4 _ _ _ (h_eq_hyp_4880 _)
    rw [hM, ← RingHom.map_det, h, map_zero]
  have hμ := matrix_linear_prop_of_mvpoly_poly_lem_150 ω.mvpolyPolyDef_616 hD o T mvpoly_poly_fld_6 x hx m hm hcard hgm wittSubspaceDef_1026 h_step_hyp_11416
    h_step_hyp_17298 w hw0 h_mem_hyp_3222 hw h_step_hyp_10294 hnew ν I₀ h₀ R (fun j => ν (C (.inl j))) hμ0
  obtain ⟨P, V, h_le_hyp_6934, hcU, hV, h_eq_hyp_646, h_dvd_hyp_170⟩ :=
    polynomial_rings_prop_of_mvpoly_poly_lem_686 ω.mvpolyPolyDef_616 o Z T mvpoly_poly_fld_6 x hx w hw0 h_mem_hyp_3222 hw wittSubspaceDef_1026 e ν h_mvpoly_poly_eq_hyp_4 I₀ sumDef_264 h_eq_hyp_4880 h₀ R C det_exists_lem_30 hμ
  obtain ⟨hcomm, hconst⟩ := h_step_hyp_43754 P V h_eq_hyp_646 h_dvd_hyp_170
  have h_step_hyp_40776 := polynomial_rings_prop_lem_898 Z T w wittSubspaceDef_1026 e h_step_hyp_41830 h_step_hyp_11416 hcov x h_mem_hyp_3222 h_step_hyp_10294 V h_le_hyp_6934 hV hcomm
  let U : Fin d → Derivation F (MvPowerSeries T F) (MvPowerSeries T F) :=
    fun j => ∑ t, h_le_hyp_6934 j t • MvPowerSeries.pderiv t
  have hU (j : Fin d) (f : MvPowerSeries T F) : U j f = ∑ t, h_le_hyp_6934 j t * MvPowerSeries.pderiv t f := by
    simp [U]
  have hUc : ∀ i j f, U i (U j f) = U j (U i f) := deriv_sum_prop_lem h_le_hyp_6934 h_step_hyp_40776
  let ε : MvPowerSeries T F →ₐ[F] AlgebraicClosure F :=
    { (algebraMap F (AlgebraicClosure F)).comp MvPowerSeries.constantCoeff with
      commutes' := fun a => by simp [MvPowerSeries.algebraMap_apply] }
  obtain ⟨Φ, h_step_hyp_7622, h_mem_hyp_1606⟩ := deriv_eq_lem_78 U hUc ε
  have h_le_hyp_1918 : ∀ i j, ∑ t, h_le_hyp_6934 j t * MvPowerSeries.pderiv t (polynomialRingsDef_152 ω.mvpolyPolyDef_616 o w wittSubspaceDef_1026 ν I₀ (R i)) = 0 := by
    intro i j
    apply hinj
    rw [← hV j _ _ (h_eq_hyp_4880 _), h_eq_hyp_646, map_zero, map_zero]
  have hP : ∀ i j, ∑ t, h_le_hyp_6934 j t * derivSumDef_6 ω.mvpolyPolyDef_616 o w wittSubspaceDef_1026 (P i) t = if i = j then 1 else 0 := by
    intro i j
    apply hinj
    rw [← polynomial_rings_prop_of_mvpoly_poly_lem_350 ω.mvpolyPolyDef_616 o Z T w wittSubspaceDef_1026 e h_mem_hyp_336 h_step_hyp_41830 (V j) (h_le_hyp_6934 j) (hV j), h_dvd_hyp_170]
    split_ifs <;> simp
  have hκ : ∀ i j a,
      ∑ t, h_le_hyp_6934 i t * MvPowerSeries.pderiv t (∑ t', h_le_hyp_6934 j t' * derivSumDef_6 ω.mvpolyPolyDef_616 o w wittSubspaceDef_1026 a t') = 0 := by
    intro i j a
    apply hinj
    rw [← hV i _ _ (polynomial_rings_prop_of_mvpoly_poly_lem_350 ω.mvpolyPolyDef_616 o Z T w wittSubspaceDef_1026 e h_mem_hyp_336 h_step_hyp_41830 (V j) (h_le_hyp_6934 j) (hV j) a), hconst,
      map_zero, map_zero]
  have h_weighted_homog_hyp : ∀ i, aeval (fun l => w (wittSubspaceDef_1026 l)) (ρ i) = 0 := by
    intro i
    apply hinj
    have h1 := MvPolynomial.comp_aeval_apply (fun l => w (wittSubspaceDef_1026 l))
      (IsScalarTower.toAlgHom k (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))) (ρ i)
    have h2 := MvPolynomial.comp_aeval_apply Z.ξ e (ρ i)
    rw [IsScalarTower.coe_toAlgHom'] at h1
    rw [map_zero, h1, ← map_zero e, ← h_step_hyp_4080 i, h2]
    simp only [h_step_hyp_41830]
  have hwo : w (wittSubspaceDef_1026 o) = 1 := by
    apply hinj
    rw [map_one, ← h_step_hyp_41830, ← h_mem_hyp_336, Z.one, map_one]
  exact ω.schemes_curves_prop_of_mvpoly_poly_lem_92 z o h_coeff_ne_hyp hΛ T mvpoly_poly_fld_6 x hx wittSubspaceDef_1026 h_step_hyp_11416 hxc hcov w hw0 h_mem_hyp_3222 hw h_step_hyp_10294 hwo h_weighted_homog_hyp hd (C.trans ν)
    h_le_hyp_6934 hcU Φ (fun f => h_step_hyp_7622 f) (fun j f => by rw [h_mem_hyp_1606, hU])
    (fun i => polynomialRingsDef_152 ω.mvpolyPolyDef_616 o w wittSubspaceDef_1026 ν I₀ (R i))
    (fun i => polynomial_rings_prop_lem_532 ω.mvpolyPolyDef_616 o hx hw0 h_mem_hyp_3222 hw wittSubspaceDef_1026 ν I₀ (R i) h₀) h_le_hyp_1918 hμ P hP hκ

end Corollaries.LogCotangent
