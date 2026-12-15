import Proofs.SchemesCurves.AbelianSettingSchemesCurvesNs398
import Proofs.SchemesCurves.AbelianSettingSchemesCurvesNs708
import Proofs.ArtinGalois.LogCotangentMatrixLinearNs902
import Proofs.SchemesCurves.AbelianSettingMatrixLinearNe
import Proofs.ArtinGalois.AbelianSettingArtinGaloisEqPart3
import Proofs.ArtinGalois.LogCotangentWittSubspaceEq

namespace AbelianSetting.SchemesCurvesNs232.SchemesCurvesNs748

open CategoryTheory AlgebraicGeometry MonObj Corollaries.LogCotangent MvPolynomial

private theorem mvpoly_poly_exists_lem_286 (S : MatrixLinearNs708) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {P : S.G.CoreArithmeticNs62 K} {p : S.G.CoreArithmeticNs62 S.E} (hp : p ∉ S.abelianHeightsDef_224 P) :
    ∃ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e ∧
      (∀ p' ∈ S.abelianHeightsDef_224 P, aeval p'.1.rep q = 0) ∧ aeval p.1.rep q ≠ 0 := by
  have h : ¬ S.IsMvpolyPolyEqZeroPred46 (S.abelianHeightsDef_224 P) p := fun h => hp ((S.matrix_linear_iff_lem_322 P p).1 h)
  unfold MatrixLinearNs708.IsMvpolyPolyEqZeroPred46 at h
  push Not at h
  exact h

theorem schemes_curves_eq_lem_3830 (S : MatrixLinearNs708) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.CoreArithmeticNs62 K₀} (IsConvexMeasureExistsPred82 : S.abelianHeightsDef_224 Z = Set.univ) {H₀ : AddSubgroup (S.G.CoreArithmeticNs62 S.E)}
    (h_step_hyp_334 : S.PolynomialRingsNs1150 H₀ ⊤) : H₀ = ⊤ := by
  classical
  obtain ⟨-, hfi, -, K₁, _, _, _, _, Z₀, -, h_le_hyp_14048⟩ := h_step_hyp_334
  have hrel : H₀.relIndex ⊤ ≠ 0 := hfi.index_ne_zero
  rw [AddSubgroup.relIndex_top_right] at hrel
  have : H₀.FiniteIndex := ⟨hrel⟩
  let : Fintype (S.G.CoreArithmeticNs62 S.E ⧸ H₀) := Fintype.ofFinite _
  have h_step_hyp_26852 : ∀ c p : S.G.CoreArithmeticNs62 S.E, p ∈ S.abelianHeightsDef_224 (Z₀ + S.const K₁ c) ↔ -c + p ∈ H₀ := by
    intro c p
    rw [MatrixLinearNs708.ArtinGaloisNs2250.artin_galois_eq_lem_1690, h_le_hyp_14048]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨-c + p, h, by simp⟩
  have matrix_linear_le_lem_796 : ∃ c : S.G.CoreArithmeticNs62 S.E, ∀ y, -c + y ∈ H₀ := by
    by_contra hno
    push Not at hno
    choose y hyc using hno
    choose q e hq hqc h_step_hyp_36240 using fun c => mvpoly_poly_exists_lem_286 S ((h_step_hyp_26852 c (y c)).not.2 (hyc c))
    let T := (Finset.univ : Finset (S.G.CoreArithmeticNs62 S.E ⧸ H₀)).image Quotient.out
    have hZT : aeval Z.1.rep (∏ c ∈ T, q c) = 0 := by
      refine (S.matrix_linear_iff_lem_322 Z Z).2 (fun _ _ _ h0 => h0) _ _
        (IsHomogeneous.prod T q e fun c _ => hq c) fun p _ => ?_
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ (p : S.G.CoreArithmeticNs62 S.E ⧸ H₀)))
        (hqc _ p ((h_step_hyp_26852 _ p).2 ?_))
      exact QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)
    rw [map_prod, Finset.prod_eq_zero_iff] at hZT
    obtain ⟨c, -, hc⟩ := hZT
    have hmem : y c ∈ S.abelianHeightsDef_224 Z := IsConvexMeasureExistsPred82 ▸ Set.mem_univ _
    exact h_step_hyp_36240 c (hmem (q c) (e c) (hq c) hc)
  obtain ⟨c, hc⟩ := matrix_linear_le_lem_796
  have hc0 : -c ∈ H₀ := by simpa using hc 0
  exact eq_top_iff.2 fun y _ => by simpa using H₀.add_mem (H₀.neg_mem hc0) (hc y)

theorem schemes_curves_exists_lem_26 (core_arithmetic_eq_lem_8948 : IsSchemesCurvesExistsPred54) (val_fld_2044 : SchemesCurvesNs398) (presentation : WittSubspaceNs72)
    (core_arithmetic_eq_lem_16682 : SchemesCurvesNs708) (artin_galois_eq_lem_730 : ArtinGaloisNs1264) (K : Ground) [NumberField K] (A : AbelianVariety K)
    (m : ℕ) (hm : m ≠ 0) (P : A.CoreArithmeticNs62 (algebraMap K Algebraic2)) : ∃ Q, Q ^ m = P := by
  obtain ⟨_, ⟨c⟩⟩ := core_arithmetic_eq_lem_8948 K A
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (SchemesCurvesNs818.matrix_linear_ne_zero_lem_18 c)
  obtain ⟨n, ρ, ω, G', f, hρ, span, closed, hΛ, hf⟩ := SchemesCurvesNs818.polynomial_rings_prop_of_mvpoly_poly_lem_454 val_fld_2044 presentation c
  have hirr := MatrixLinearNs2172.polynomial_rings_prop_lem_1138 core_arithmetic_eq_lem_16682 hρ hΛ hf
  obtain ⟨MvpolyPolyStruct378, _, _, o, ξ, h_step_hyp_59752, h_step_hyp_7446, hadj, hξ⟩ := MatrixLinearNs2172.mvpoly_poly_eq_zero_lem_108 (E := Algebraic2) hρ hirr
  have hgen := MatrixLinearNs2172.artin_galois_eq_lem_10544 (ω := ω) hρ hΛ h_step_hyp_59752 h_step_hyp_7446 hadj
    fun q e hq => MatrixLinearNs2172.artin_galois_eq_zero_of_mvpoly_poly_lem_80 hρ hirr h_step_hyp_59752 hξ hq
  have : IsAlgClosure K Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  let S : MatrixLinearNs708 :=
    { k := K, r := r, «ι» := Fin n, ρ := ρ, homogeneous := hρ, ω := ω, G := G', spanning := span
      closed := closed, E := Algebraic2 }
  obtain ⟨K₀, _, _, _, _, Z, -, IsConvexMeasureExistsPred82⟩ := S.ArtinGaloisStruct656 artin_galois_eq_lem_730 (K := MvpolyPolyStruct378) hgen
  obtain ⟨H₀, h_step_hyp_334⟩ := artin_galois_eq_lem_730 S ⊤ fun p _ => AddSubgroup.mem_top p
  have htop := schemes_curves_eq_lem_3830 S IsConvexMeasureExistsPred82 h_step_hyp_334
  obtain ⟨-, -, log_height_le_lem_26, -⟩ := h_step_hyp_334
  obtain ⟨s, -, hs⟩ := log_height_le_lem_26 m hm (f (.ofMul P)) (htop ▸ AddSubgroup.mem_top _)
  refine ⟨(f.symm s).toMul, Additive.ofMul.injective ?_⟩
  rw [ofMul_pow, ofMul_toMul, ← map_nsmul]
  change f.symm (m • s) = _
  rw [hs, f.symm_apply_apply]

end AbelianSetting.SchemesCurvesNs232.SchemesCurvesNs748
