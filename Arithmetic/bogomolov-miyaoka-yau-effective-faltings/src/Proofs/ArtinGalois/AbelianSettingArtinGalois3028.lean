import Proofs.SchemesCurves.AbelianSettingPolynomialRingsEq
import Proofs.CoreArithmetic.AbelianSettingArtinGaloisNs2900
import Proofs.AbelianHeights.PolynomialRingsNs106DiscrAbsLe

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries.LogCotangent Arithmetic2.V.EffectiveForm

namespace ArtinGaloisNs2900

variable {K : Ground} {A : AbelianVariety K} {r m : ℕ} {c : A.WittSubspaceNs1084 (r + 1)}
  {ρ : Fin m → MvPolynomial (Fin (r + 1)) K} {ω : PolynomialRingsNs1216 ρ} {G₁ : ω.PolynomialRingsNs1508}
  {f : Additive (A.CoreArithmeticNs62 (algebraMap K Algebraic2)) ≃+ G₁.CoreArithmeticNs62 Algebraic2}

theorem artin_galois_prop_lem_3028 {τ L : Type} [CommRing L] {a a' : ℕ} {y : τ → L} {x : L} (h : a ≤ a')
    (hx : AlgOfSize a y x) : AlgOfSize a' y x := by
  obtain ⟨H, hH, hb, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hx
  exact ⟨H, hH, SchemesCurvesNs834.witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, matrix_linear_eq_of_mvpoly_poly_lem_12⟩

theorem artin_galois_prop_lem_2186 (hf : ∀ P x, (f (.ofMul P)).ConvexMeasureNs74 x ↔ c.SchemesCurvesNs798 P x) {a a' : ℕ} (ha : a ≤ a')
    {H : AddSubgroup (G₁.CoreArithmeticNs62 Algebraic2)} (hH : G₁.IsMvpolyPolyPropPred158 a H) :
    c.IsMvpolyPolyPropPred158 a' (SchemesCurvesNs818.matrixLinearDef_40 f H) := by
  obtain ⟨L, _, _, _, _, δ, o, b, T, hδ, hbo, hind, hsize, hmem⟩ := hH
  refine ⟨L, inferInstance, inferInstance, o, b, T, hbo, hind, fun l => artin_galois_prop_lem_3028 ha (hsize l),
    fun P y hy => ?_⟩
  rw [SchemesCurvesNs818.schemes_curves_iff_of_ideal_scheme_lem_32, hmem]
  have hP := (hf P y).2 hy
  refine forall_congr' fun q => forall_congr' fun e => forall_congr' fun hq => ?_
  rw [SchemesCurvesNs834.tensor_liouville_iff_of_mvpoly_poly_lem_6 hδ hq, SchemesCurvesNs834.tensor_liouville_iff_of_mvpoly_poly_lem_6 hP hq]

theorem ideal_iff_lem_104 {κ : Type} {σ : κ → MvPolynomial (Fin (r + 1)) K} (hσ : Homogeneous2 σ)
    (hf : ∀ P x, (f (.ofMul P)).ConvexMeasureNs74 x ↔ c.SchemesCurvesNs798 P x) {P : A.CoreArithmeticNs62 (algebraMap K Algebraic2)}
    {x : Fin (r + 1) → Algebraic2} (hx : c.SchemesCurvesNs798 P x) : (f (.ofMul P)).ArtinGaloisNs2186 σ ↔ ∀ i, aeval x (σ i) = 0 :=
  forall_congr' fun i => by
    obtain ⟨e, he⟩ := hσ i
    exact SchemesCurvesNs834.tensor_liouville_iff_of_mvpoly_poly_lem_6 ((hf P x).2 hx) he

end ArtinGaloisNs2900

open ArtinGaloisNs2900 SchemesCurvesNs834 in
theorem artin_galois_eq_lem_1310 : ArtinGaloisNs2900 := by
  intro val_fld_2044 presentation core_arithmetic_eq_lem_16682 G G' matrix_eq_zero_lem_168 resize val_fld_756 g K _ θ A r c hc κ σ hσ h_ne_zero_hyp_1246 F _ h_le_hyp_5402 P x n z hPx h_step_hyp_32424
    hn hz
  obtain ⟨m, ρ, ω, G₁, f, L, _, _, o, ζ, hρ, span, closed, hΛ, h_step_hyp_17138, h_eq_hyp_9320, hgen, hf⟩ :=
    matrix_linear_prop_lem val_fld_2044 presentation core_arithmetic_eq_lem_16682 resize hc
  letI : Algebra K F := (IntermediateField.inclusion h_le_hyp_5402).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  have h_mem_hyp_1824 : (f (.ofMul P)).ArtinGaloisNs2186 σ := (ideal_iff_lem_104 hσ hf hPx).2 h_step_hyp_32424
  have h_le_hyp_10786 : (n • f (.ofMul P)).ConvexMeasureNs74 fun l => algebraMap F Algebraic2 (z l) := by
    rw [← map_nsmul, ← ofMul_pow]
    exact (hf _ _).2 hz
  obtain ⟨H, Q, F'', _, y, hsize, hQ, hPQ, hcos, IsPolyCoeffNatDegLePred6, h_eq_hyp_7622⟩ :=
    val_fld_756 (G g) K θ r (Fin m) κ ρ hρ ω G₁ span closed hΛ h_step_hyp_17138 (schemes_curves_prop_of_mvpoly_poly_lem_30 (abelian_heights_le_lem_8 matrix_eq_zero_lem_168 g) h_eq_hyp_9320) L o ζ
      hgen σ hσ (fun i => polynomial_rings_prop_lem_1226 (abelian_heights_le_lem_8 matrix_eq_zero_lem_168 g) (h_ne_zero_hyp_1246 i)) F Algebraic2 (f (.ofMul P)) n z h_mem_hyp_1824 hn h_le_hyp_10786
  have hrank : finrank ℚ F * finrank F F'' = finrank ℚ (F''.restrictScalars ℚ) := Module.finrank_mul_finrank ℚ F F''
  refine ⟨SchemesCurvesNs818.matrixLinearDef_40 f H, (f.symm Q).toMul, F''.restrictScalars ℚ, ‹NumberField F''›, y,
    artin_galois_prop_lem_2186 hf (schemes_curves_le_lem_34 matrix_eq_zero_lem_168 g _) hsize, fun t ht => F''.algebraMap_mem ⟨t, ht⟩,
    (hf _ _).1 (by rw [ofMul_toMul, AddEquiv.apply_symm_apply]; exact hQ), ?_, fun b hb w hw => ?_, ?_, ?_⟩
  · rw [SchemesCurvesNs818.schemes_curves_iff_of_ideal_scheme_lem_32, ofMul_mul, ofMul_inv, map_add, map_neg, ofMul_toMul, AddEquiv.apply_symm_apply,
      neg_add_eq_sub]
    exact hPQ
  · have h1 := hcos _ ((SchemesCurvesNs818.schemes_curves_iff_of_ideal_scheme_lem_32 f H b).1 hb)
    rw [← AddEquiv.apply_symm_apply f Q, ← map_add, ← ofMul_toMul (f.symm Q), ← ofMul_mul] at h1
    exact (ideal_iff_lem_104 hσ hf hw).1 h1
  · rw [← hrank]
    exact (Nat.mul_le_mul_left _ IsPolyCoeffNatDegLePred6).trans (schemes_curves_le_lem_246 matrix_eq_zero_lem_168 g _)
  · refine h_eq_hyp_7622.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast schemes_curves_le_lem_34 matrix_eq_zero_lem_168 g _) ?_)
    linarith [Arithmetic2.V.PolynomialRingsNs106.discr_abs_le_lem_22 F]

end AbelianSetting
