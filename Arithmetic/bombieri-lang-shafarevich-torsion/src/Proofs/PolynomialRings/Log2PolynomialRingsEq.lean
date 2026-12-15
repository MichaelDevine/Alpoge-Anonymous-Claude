import Proofs.PolynomialRings.PolynomialRingsNs2278ArtinGaloisNs64
import Proofs.MatrixLinear.PolynomialRingsNs2278ConvexMeasureNe
import Proofs.PolynomialRings.PolynomialRingsNs2278MvpolyPoly328
import Proofs.PolynomialRings.PolynomialRingsNs2278EuclidDerivEq
import Proofs.MatrixLinear.HyperbolicMatrixDetNe

noncomputable section

open MvPolynomial Filter Topology

namespace Arithmetic2.Hyperbolic.Log2

namespace PolynomialRingsNs2278

open Arithmetic2.Hyperbolic.PolynomialRingsNs2278 (mvpolyPolyDef_328 polynomial_rings_eq_zero_of_mvpoly_poly_lem_16 witt_subspace_exists_lem_6
  poly_ne_zero_lem_48 deriv_eq_of_diff_lem_78 diff_eq_of_mvpoly_poly_lem_12)
open Arithmetic2.Hyperbolic.MatrixLinearNs1580 (matrix_det_ne_zero_of_lin_indep_lem_8 lin_indep_prop_lem_6)

theorem polynomial_rings_eq_lem_6586 {n : ℕ} (v : Space2 n) : matrixNormSumDef (Fin.cons 1 v : Fin (n + 1) → ℂ) = 1 + matrixNormSumDef v := by
  simp [matrixNormSumDef, Fin.sum_univ_succ]

theorem polynomial_rings_prop_lem_1094 (h_eq_hyp_4872 : CoreArithmeticStruct482) (h_step_hyp_13218 : IsMvpolyPolyCompactIffPred) (h_step_hyp_42626 : IsTensorLiouvilleExistsPred)
    (h_step_hyp_38680 : MvpolyPolyDerivStruct42) (h_step_hyp_44092 : MvpolyPolyNormStruct) : MvpolyPolyStruct334 := by
  intro k K _ _ _ _ n Y C ω ε ξ D l ζ h hP hN hh
  obtain ⟨hC, σ, θ, u, hσ, hθ, hu, h_step_hyp_3686⟩ := hP
  obtain ⟨hξ, hD, hζ, h_step_hyp_12916, h_step_hyp_14482⟩ := hN
  choose c hcx h_poly_hyp_82 using fun j => h_step_hyp_3686 (D j)
  obtain ⟨β, hβ⟩ := matrix_det_ne_zero_of_lin_indep_lem_8 (schemesCurvesDef_514 Y.x D) (lin_indep_prop_lem_6 Y hD)
  set s := mvpolyPolyMvpolyDef_48 (R := C.R) Y.x ξ D c ζ (aeval Y.x h) (mvpolyPolyMvpolyDef (schemesCurvesDef_514 Y.x D) β) with hs
  obtain ⟨t, Δ, Z, IsConvexMeasureExistsPred82, hS0⟩ := h_step_hyp_42626 k K (ArtinGaloisNs64 n Y.M C.R) n ξ s ⟨Y⟩ hξ
  choose S₀ h_eq_hyp_2056 using hS0
  obtain ⟨S, hS, h_le_hyp_15096⟩ : ∃ S : ArtinGaloisNs64 n Y.M C.R → Polynomial (MvPolynomial (Fin n) k),
      (∀ v, mvpolyPolyDef_778 ξ t (S v) = aeval ξ Δ * s v) ∧ S (.frame 0 0) = Polynomial.C Δ := by
    refine ⟨fun v => if v = .frame 0 0 then Polynomial.C Δ else S₀ v, fun v => ?_, by simp⟩
    by_cases core_arithmetic_eq_lem_15176 : v = .frame 0 0
    · subst core_arithmetic_eq_lem_15176
      simp [hs, mvpolyPolyMvpolyDef_48, schemesCurvesDef_514, Y.x_zero, poly_eq_of_mvpoly_lem_40]
    · simp only [core_arithmetic_eq_lem_15176, ↓reduceIte]
      exact h_eq_hyp_2056 v
  have hsx : (fun i => s (.frame 0 i)) = Y.x := by
    funext i
    simp [hs, mvpolyPolyMvpolyDef_48, schemesCurvesDef_514]
  set w := mvpolyPolyDef_328 Δ S with hw
  have hΔ : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, mvpolyPolyDef_1128 p (Polynomial.C Δ) ≠ 0 := fun p hp => poly_ne_zero_lem_48 IsConvexMeasureExistsPred82 hp
  have hrel : ∀ G : MvPolynomial (ArtinGaloisNs64 n Y.M C.R) k, aeval s G = 0 → ∀ p ∈ Z.matrix_linear_nonempty_lem_12,
      aeval (w p) G = 0 :=
    fun G hG p hp => polynomial_rings_eq_zero_of_mvpoly_poly_lem_16 IsConvexMeasureExistsPred82 hS hG hp
  have h_eq_hyp_4880 : ∀ {ι : Type} (e : ι → ArtinGaloisNs64 n Y.M C.R) (p : Space2 n × ℂ),
      Z.artin_galois_eq_lem_56 (fun i => mvpolyPolyMvpolyDef_172 (S (e i))) 1 p = fun i => w p (e i) := by
    intro ι e p
    funext i
    simp only [CombinatoricsGraphNs30.artin_galois_eq_lem_56, hw, mvpolyPolyDef_328, pow_one]
    rw [IsConvexMeasureExistsPred82.poly_eq_lem_346, polynomial_rings_eq_of_mvpoly_poly_lem_610]
  have h_eq_hyp_5876 : (fun b a => aeval s (mvpolyPolyMvpolyDef_66 θ u b a)) = schemesCurvesDef_146 ω ε D := by
    rw [sum_eq_of_mvpoly_poly_lem_4, hsx]
    funext b a
    cases b using Fin.cases with
    | zero => simp [schemesCurvesDef_146, (hu a).2]
    | succ j => simp [schemesCurvesDef_146, hs, mvpolyPolyMvpolyDef_48, h_poly_hyp_82 j a]
  have h_step_hyp_36054 : ∀ p, C.mvpolyPolyCoeffDef (fun i => w p (.frame 0 i)) (fun j r => w p (.lift j r)) =
      fun b a => aeval (w p) (mvpolyPolyMvpolyDef_66 θ u b a) := by
    intro p
    rw [sum_eq_of_mvpoly_poly_lem_4]
    funext b a
    cases b using Fin.cases with
    | zero => simp [Pair.mvpolyPolyCoeffDef, (hu a).1, aeval_def]
    | succ j => simp [Pair.mvpolyPolyCoeffDef, schemes_curves_prop_lem_8, hθ, aeval_def]
  have h_step_hyp_49946 : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, w p (.frame 0 0) = 1 := fun p hp => by
    simp only [hw, mvpolyPolyDef_328, h_le_hyp_15096, div_self (hΔ p hp)]
  have h_step_hyp_46074 : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, (fun j => w p (.coord j)) = p.1 := by
    intro p hp
    funext j
    have h1 := IsConvexMeasureExistsPred82.polynomial_rings_eq_of_mvpoly_poly_lem_1086 (S := S (.coord j)) (S' := Polynomial.C (Δ * X j))
      (by rw [polynomial_rings_eq_of_mvpoly_poly_lem_1280, polynomial_rings_eq_of_mvpoly_poly_lem_1280, hS, poly_eq_of_mvpoly_lem_40]; simp [hs, mvpolyPolyMvpolyDef_48, mul_comm]) hp
    have h2 := hΔ p hp
    rw [poly_eq_of_mvpoly_lem_48] at h2
    simp only [hw, mvpolyPolyDef_328, h1, poly_eq_of_mvpoly_lem_48, map_mul, map_X, eval_X]
    exact mul_div_cancel_left₀ _ h2
  have matrix_linear_exists_lem_288 : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, (fun i => w p (.frame 0 i)) ∈ C.matrix_linear_nonempty_lem_12 := by
    intro p hp
    refine (hC _).2 ⟨fun h0 => by simpa [h_step_hyp_49946 p hp] using congrFun h0 0, fun G e _ hG => ?_⟩
    have hG' : aeval s (rename (ArtinGaloisNs64.frame 0) G) = 0 := by
      rw [aeval_rename]
      exact (congrArg (aeval · G) hsx).trans hG
    have h1 := hrel _ hG' p hp
    rwa [aeval_rename] at h1
  have h_mem_hyp_1016 : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, aeval (fun i => w p (.frame 0 i)) h ≠ 0 := by
    intro p hp h0
    have h1 := hrel (rename (ArtinGaloisNs64.frame 0) h * X ArtinGaloisNs64.zmod_eq_lem_242 - 1) (by
      rw [map_sub, map_mul, aeval_rename, aeval_X, map_one]
      rw [show s ∘ ArtinGaloisNs64.frame 0 = Y.x from hsx]
      simp [hs, mvpolyPolyMvpolyDef_48, hh]) p hp
    rw [map_sub, map_mul, aeval_rename, aeval_X, map_one] at h1
    rw [show w p ∘ ArtinGaloisNs64.frame 0 = fun i => w p (.frame 0 i) from rfl, h0] at h1
    simp at h1
  have h_ne_zero_hyp_48 : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, w p .zeta ≠ 0 := by
    intro p hp h0
    have h1 := hrel (X ArtinGaloisNs64.zeta * X ArtinGaloisNs64.val_fld_4686 - 1) (by simp [hs, mvpolyPolyMvpolyDef_48, hζ]) p hp
    simp [h0] at h1
  have h_step_hyp_22058 : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, mvpolyPolyMvpolyDef (fun a i => w p (.frame a i)) β ≠ 0 := by
    intro p hp h0
    have h1 := hrel (mvpolyPolyMvpolyDef (fun a i => X (ArtinGaloisNs64.frame a i)) β * X ArtinGaloisNs64.val_fld_5430 - 1) (by
      rw [map_sub, map_mul, map_one, aeval_X]
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_562]
      simp [hs, mvpolyPolyMvpolyDef_48, hβ]) p hp
    rw [map_sub, map_mul, map_one, aeval_X] at h1
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_562] at h1
    simp [h0] at h1
  have hdx : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ∀ j i, w p (.frame j.succ i) =
      schemes_curves_prop_lem_8 C.field (fun i => w p (.frame 0 i)) (fun r => w p (.lift j r)) i := by
    intro p hp j i
    have h1 := hrel (X (ArtinGaloisNs64.frame j.succ i) -
        ∑ r, X (ArtinGaloisNs64.lift j r) * rename (ArtinGaloisNs64.frame 0) (σ r i)) (by
      simp only [map_sub, map_sum, map_mul, aeval_X, aeval_rename]
      rw [show s ∘ ArtinGaloisNs64.frame 0 = Y.x from hsx]
      simp [hs, mvpolyPolyMvpolyDef_48, schemesCurvesDef_514, hcx j i]) p hp
    simp only [map_sub, map_sum, map_mul, aeval_X, aeval_rename, sub_eq_zero] at h1
    rw [h1]
    simp [schemes_curves_prop_lem_8, hσ, aeval_def, Function.comp_def]
  have h_step_hyp_18170 : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ∀ i, derivDef_2 (fun a α => algebraMap k ℂ (l i a α))
      (fun a => w p (.frame 0 a))
        (C.mvpolyPolyCoeffDef (fun a => w p (.frame 0 a)) fun j r => w p (.lift j r)) =
        (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro p hp i
    have h1 := hrel (derivDef_2 (fun a α => MvPolynomial.C (l i a α)) (fun a => X (ArtinGaloisNs64.frame 0 a))
        (mvpolyPolyMvpolyDef_66 θ u) - mvpolyPolyDef_226 k i * X ArtinGaloisNs64.zeta) (by
      rw [map_sub, map_mul, aeval_X, polynomial_rings_eq_lem_3732, sub_eq_zero]
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_714]
      simp only [aeval_C, aeval_X]
      rw [hsx, h_eq_hyp_5876]
      simpa [hs, mvpolyPolyMvpolyDef_48] using h_step_hyp_12916 i) p hp
    rw [map_sub, map_mul, aeval_X, polynomial_rings_eq_lem_3732, sub_eq_zero] at h1
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_714] at h1
    simp only [aeval_C, aeval_X] at h1
    rw [h_step_hyp_36054, ← h_step_hyp_46074 p hp]
    exact h1
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ a α, ∃ B : ℝ, ∀ p ∈ Z.matrix_linear_nonempty_lem_12,
      ‖w p (.frame 0 a) * mvpolyPolyMvpolyDef (C.mvpolyPolyCoeffDef (fun a => w p (.frame 0 a))
        fun j r => w p (.lift j r)) α‖ ^ 2 ≤
        B * matrixNormSumDef fun i => (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro a α
    obtain ⟨B, hB⟩ := witt_subspace_exists_lem_6 IsConvexMeasureExistsPred82 h_step_hyp_44092 hS (X (ArtinGaloisNs64.frame 0 a) * mvpolyPolyMvpolyDef (mvpolyPolyMvpolyDef_66 θ u) α)
      (fun i => mvpolyPolyDef_226 k i * X ArtinGaloisNs64.zeta) (by
        simp only [map_mul, aeval_X, polynomial_rings_eq_lem_3732]
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_562]
        rw [h_eq_hyp_5876]
        simpa [hs, mvpolyPolyMvpolyDef_48, schemesCurvesDef_514] using h_step_hyp_14482 a α)
    refine ⟨B, fun p hp => ?_⟩
    have h1 := hB p hp
    simp only [map_mul, aeval_X, polynomial_rings_eq_lem_3732] at h1
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_562] at h1
    rw [h_step_hyp_36054, ← h_step_hyp_46074 p hp]
    exact h1
  choose B hB using supp_coeff_le_of_mvpoly_poly_lem_80
  obtain ⟨B', hB'⟩ := norm_le_lem_778 h_eq_hyp_4872 (fun i a α => algebraMap k ℂ (l i a α)) B
  have hinner : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, (fun i => w p (.frame 0 i)) ∈ C.tot_deg_ne_zero_lem_2 := by
    intro p hp
    have hy := matrix_linear_exists_lem_288 p hp
    obtain ⟨h_step_hyp_61014, -, -, ⟨IsSumEqPred54, h_step_hyp_39136, -⟩, h_step_hyp_21574⟩ := C.fibre _ hy
    have hB : ∀ a, ∃ c', schemes_curves_prop_lem_8 C.field (fun i => w p (.frame 0 i)) c' =
        fun i => w p (.frame a i) := by
      intro a
      cases a using Fin.cases with
      | zero => exact ⟨IsSumEqPred54, h_step_hyp_39136⟩
      | succ j => exact ⟨fun r => w p (.lift j r), funext fun i => (hdx p hp j i).symm⟩
    have hframe : C.IsFrame (fun i => w p (.frame 0 i)) fun a i => w p (.frame a i) := by
      refine ⟨hy, fun a => ?_, lin_indep_prop_lem_80 h_eq_hyp_4872 (h_step_hyp_22058 p hp)⟩
      obtain ⟨c', hc'⟩ := hB a
      change C.ConvexMeasureConeNs6 _ (fun i => w p (.frame a i))
      rw [← hc']
      exact h_step_hyp_61014 c'
    refine ⟨hy, h_step_hyp_21574.1 fun V hV => ?_⟩
    exact matrix_linear_exists_of_mvpoly_poly_lem_58 C.field _ _ hB
      ((((h_step_hyp_13218 _ _ C.toCone).2.2 _ hy).2.2.1) _ hframe V hV)
  refine ⟨t, Δ, Z, ⟨fun i => mvpolyPolyMvpolyDef_172 (S (.frame 0 i)), fun j r => mvpolyPolyMvpolyDef_172 (S (.lift j r)),
      fun i α => algebraMap k ℂ (l 0 i α), ?_, ?_, ?_, ?_⟩,
    ⟨IsConvexMeasureExistsPred82, fun i => ⟨S (.frame 0 i), rfl, by rw [hS]; simp [hs, mvpolyPolyMvpolyDef_48, schemesCurvesDef_514]⟩⟩, ?_⟩
  · rw [h_le_hyp_15096, mvpolyPolyMvpolyDef_172, Polynomial.map_C, ← IsConvexMeasureExistsPred82.1, pow_one]
  · intro p hp
    rw [h_eq_hyp_4880 (ArtinGaloisNs64.frame 0) p]
    simp only [h_eq_hyp_4880]
    refine ⟨hinner p hp, matrix_linear_exists_lem_288 p hp, lin_indep_prop_lem_102 h_eq_hyp_4872
      (c := fun i α => algebraMap k ℂ (l 0 i α)) (y := fun a => w p (.frame 0 a)) ?_⟩
    rw [h_step_hyp_18170 p hp 0]
    simpa using h_ne_zero_hyp_48 p hp
  · intro U τ hU y hy j
    have hq : (y, τ y) ∈ Z.matrix_linear_nonempty_lem_12 := hU.2.2 y hy
    funext i
    have hd := h_step_hyp_38680 k K n ξ t Δ Z (D j) j (Y.x i) (S (.frame 0 i)) (S (.frame j.succ i)) IsConvexMeasureExistsPred82
      (fun i' => hD i' j) (by rw [hS]; simp [hs, mvpolyPolyMvpolyDef_48, schemesCurvesDef_514])
      (by rw [hS]; simp [hs, mvpolyPolyMvpolyDef_48, schemesCurvesDef_514]) U τ hU y hy
    have e0 : (fun z => Z.artin_galois_eq_lem_56 (fun i => mvpolyPolyMvpolyDef_172 (S (.frame 0 i))) 1 (z, τ z) i) =
        fun z => abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 (S (.frame 0 i))) (z, τ z) / eval z Z.matrix_linear_eq_lem_10600 := by
      funext z
      simp [CombinatoricsGraphNs30.artin_galois_eq_lem_56]
    have e1 : abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 (S (.frame j.succ i))) (y, τ y) / eval y Z.matrix_linear_eq_lem_10600 =
        w (y, τ y) (.frame j.succ i) := by
      simpa [CombinatoricsGraphNs30.artin_galois_eq_lem_56] using congrFun (h_eq_hyp_4880 (ArtinGaloisNs64.frame j.succ) (y, τ y)) i
    rw [deriv_eq_of_diff_lem_78 (fun i' => by
      simpa [CombinatoricsGraphNs30.artin_galois_eq_lem_56] using diff_eq_of_mvpoly_poly_lem_12 Z (mvpolyPolyMvpolyDef_172 (S (.frame 0 i'))) hU hy)]
    rw [e0, hd, e1, h_eq_hyp_4880 (ArtinGaloisNs64.frame 0), h_eq_hyp_4880 (ArtinGaloisNs64.lift j), hdx _ hq]
  · refine ⟨B', fun p hp W hW => ?_⟩
    subst hW
    rw [h_eq_hyp_4880 (ArtinGaloisNs64.frame 0) p]
    simp only [h_eq_hyp_4880]
    rw [← polynomial_rings_eq_lem_6586]
    exact hB' _ _ _ _ (by simp) (h_step_hyp_18170 p hp) fun a α => hB a α p hp
  · intro p hp
    rw [h_eq_hyp_4880 (ArtinGaloisNs64.frame 0) p]
    exact h_mem_hyp_1016 p hp

end PolynomialRingsNs2278

theorem polynomial_rings_eq_lem_4818 : IsCoreArithmeticEqPred2296 :=
  fun h_eq_hyp_4872 h_step_hyp_13218 _ h_step_hyp_42626 h_step_hyp_38680 h_step_hyp_44092 =>
    PolynomialRingsNs2278.polynomial_rings_prop_lem_1094 h_eq_hyp_4872 h_step_hyp_13218 h_step_hyp_42626 h_step_hyp_38680 h_step_hyp_44092

end Arithmetic2.Hyperbolic.Log2
