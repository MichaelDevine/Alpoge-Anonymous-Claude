import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134
import Proofs.SchemesCurves.SchemesCurvesNs522StatementTypeBridge

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V Module Polynomial Height
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12 SchemesCurvesNs522

namespace CoreArithmeticNs1900

theorem mono {K L : Type} [Field K] [Field L] [Algebra K L] {g m N : ℕ} {x : CoreArithmeticNs226 K L} {y : Fin m → CoreArithmeticNs226 K L} {τ : L}
    {T : Finset (ArtinGaloisNs88 K L)} {h h' : ℝ} (H : IsInfPlaceFinPlaceNormIffPred g x y τ T N h) (le : h ≤ h') : IsInfPlaceFinPlaceNormIffPred g x y τ T N h' := by
  obtain ⟨s, hs⟩ := H
  refine ⟨s, fun E _ _ σ hσ => ?_⟩
  obtain ⟨μ, μ', h₁, h₂, h₃⟩ := hs E σ hσ
  exact ⟨μ, μ', h₁, h₂, h₃.trans (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))⟩

theorem core_arithmetic_iff_of_poly_prod_lem {F E K : Type} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K] (ψ : E →ₐ[F] K) {f : F[X]}
    {n : ℕ} {α : Fin n → E} (h : f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i))) (a : K) :
    aeval a f = 0 ↔ ∃ i, a = ψ (α i) := by
  have e : aeval a f = eval₂ (ψ : E →+* K) a (f.map (algebraMap F E)) := by
    rw [eval₂_map, ψ.comp_algebraMap, aeval_def]
  rw [e, h, eval₂_finsetProd, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

end CoreArithmeticNs1900
open CoreArithmeticNs1900

theorem polynomial_rings_eq_lem_1062 (h : WittSubspaceStruct142) : MatrixLinearNs2012.TensorLiouvilleTellNs := by
  intro g m hyp Φ₀ ν ν' s r k core_arithmetic_eq_lem_17060 pos val_exists_of_deriv_coeff_lem
  let Φ : CoreArithmeticStruct470 := ⟨Φ₀, ν, ν', s, r, k, core_arithmetic_eq_lem_17060, pos, val_exists_of_deriv_coeff_lem⟩
  obtain ⟨N, hN⟩ := h.val_fld_1098 Φ g m hyp
  obtain ⟨c₁, hc₁⟩ := h.val_fld_1130 N N.pos
  obtain ⟨c₂, hc₂⟩ := h.val_fld_5468 N N.pos
  refine ⟨2 * Real.log N + max c₁ c₂, fun F _ _ P w hg hw => ?_⟩
  let K := AlgebraicClosure F
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  obtain ⟨L, _, _, _, ι, x, y, d, S, E, _, _, σ, a, b, polynomial_rings_eq_lem_2166, top, low, size, mvpoly_poly_tot_deg_exists_lem_18, IsCoreArithmeticEqPred2272, e⟩ := h.val_fld_4190 Φ m F K P w hw
  obtain ⟨T, good, hT⟩ := hN K L d S x y (polynomial_rings_eq_lem_2166.genus.trans hg) top polynomial_rings_eq_lem_2166.IsMatrixLePred24 low
  have polyCoeffSumDef : ∀ τ, x.nat_deg_exists_lem τ = 1 → ∀ c ≤ max c₁ c₂,
      IsInfPlaceFinPlaceNormIffPred g x y τ T N (w + (2 * Real.log N + max c₁ c₂) - c) := fun τ hτ c hc => by
    obtain ⟨l, convexMeasureDef_642, hl⟩ := h.val_fld_216 K L Φ d S x τ _ _ hτ (size τ hτ) mvpoly_poly_tot_deg_exists_lem_18 IsCoreArithmeticEqPred2272
    let : Algebra E K := σ.toAlgebra
    have : Algebra.IsAlgebraic E K := .tower_top (K := ℚ) E
    refine mono (h.val_fld_3498 K L E g m _ _ Φ.k N x y τ T a b l pos (SchemesCurvesNs522.CoreArithmeticNs1900.matrix_linear_ne_zero_of_matrix_lem_2 mvpoly_poly_tot_deg_exists_lem_18.1) (SchemesCurvesNs522.CoreArithmeticNs1900.matrix_linear_ne_zero_of_matrix_lem_2 IsCoreArithmeticEqPred2272.1) convexMeasureDef_642
      fun β hβ => ?_) (by rw [← e]; linarith)
    obtain ⟨Δ, hΔ, wi, submoduleDef_50⟩ := hT β hβ
    exact ⟨Δ, hΔ, wi, hl _ _ (good Δ hΔ).1.ord submoduleDef_50⟩
  refine ⟨fun E' _ _ _ u f n α hu hf => ?_, fun j I matrixLinearDef_936 hj hI => ?_⟩
  · obtain ⟨z, mem, ord, inj, root⟩ := h.val_fld_2880 K L F P ι m x y u f polynomial_rings_eq_lem_2166 hu
    obtain rfl : g = 0 := hg.symm.trans z
    have : Algebra.IsAlgebraic F E' := Algebra.IsAlgebraic.tower_top (K := ℚ) F
    let ψ : E' →ₐ[F] K := IsAlgClosed.lift
    let : Algebra E' K := ψ.toRingHom.toAlgebra
    have : Algebra.IsAlgebraic E' K := .tower_top (K := ℚ) E'
    have o : x.nat_deg_exists_lem (ι u)⁻¹ = 1 := by rw [← zpow_neg_one, x.artin_galois_eq_zero_lem_668, ord]; rfl
    have two : ∃ i i', α i ≠ α i' := by
      obtain ⟨i, hi⟩ := (core_arithmetic_iff_of_poly_prod_lem ψ hf _).1 ((root _).2 ⟨⟨0, by omega⟩, rfl⟩)
      obtain ⟨i', hi'⟩ := (core_arithmetic_iff_of_poly_prod_lem ψ hf _).1 ((root _).2 ⟨⟨1, by omega⟩, rfl⟩)
      exact ⟨i, i', fun c => zero_ne_one (congrArg Fin.val (inj (hi.trans (c ▸ hi'.symm))))⟩
    have := hc₁ K L E' m n x y (ι u) T _ α mem ord polynomial_rings_eq_lem_2166.IsMatrixLePred24 two
      (fun i => (root _).1 ((core_arithmetic_iff_of_poly_prod_lem ψ hf _).2 ⟨i, rfl⟩))
      (fun Δ hΔ => (good Δ hΔ).1) (polyCoeffSumDef _ o c₁ (le_max_left _ _))
    rwa [sub_add_cancel] at this
  · obtain ⟨ψ, τ, ring, deg, matrix_det_eq_lem_252⟩ := h.val_fld_3472 K L F P ι m x y j I polynomial_rings_eq_lem_2166 hj hI
    subst hg
    have := hc₂ K L F _ I ψ _ m x y τ T _ matrixLinearDef_936 deg ring polynomial_rings_eq_lem_2166.IsMatrixLePred24 matrix_det_eq_lem_252 good (polyCoeffSumDef τ ring.param c₂ (le_max_right _ _))
    rwa [sub_add_cancel] at this

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
