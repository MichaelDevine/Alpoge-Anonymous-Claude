import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart3
import Proofs.PolynomialRings.PolynomialRingsNs2278ArtinGaloisNs64Part2
import Proofs.PolynomialRings.PolynomialRingsNs2278MvpolyPoly328
import Proofs.PolynomialRings.PolynomialRingsNs2278EuclidDerivEq
import Proofs.MatrixLinear.PolynomialRingsNs2278SumLe350

noncomputable section

open MvPolynomial Filter Topology

namespace Arithmetic2.Hyperbolic

namespace PolynomialRingsNs2278

theorem polynomial_rings_eq_lem_6586 {n : ℕ} (v : Space2 n) : matrixNormSumDef (Fin.cons 1 v : Fin (n + 1) → ℂ) = 1 + matrixNormSumDef v := by
  simp [matrixNormSumDef, Fin.sum_univ_succ]

theorem polynomial_rings_prop_lem_1094 (h_eq_hyp_4872 : CoreArithmeticStruct482) (h_step_hyp_9720 : LinearRecurrenceNs140) (h_step_hyp_42626 : IsTensorLiouvilleExistsPred)
    (h_step_hyp_38680 : MvpolyPolyDerivStruct42) (h_step_hyp_44092 : MvpolyPolyNormStruct) : MvpolyPolyStruct334 := by
  intro k K _ _ _ _ n Y C ξ D l ζ h h_step_hyp_47220 hN hh
  obtain ⟨hξ, hD, hζ, h_step_hyp_12916, h_step_hyp_14482⟩ := hN
  obtain ⟨t, Δ, Z, IsConvexMeasureExistsPred82, hS0⟩ := h_step_hyp_42626 k K (ArtinGaloisNs64 n Y.M) n ξ (mvpolyPolyMvpolyDef_48 Y.x ξ D ζ (aeval Y.x h))
      ⟨Y⟩ hξ
  choose S₀ h_eq_hyp_2056 using hS0
  obtain ⟨S, hS, h_le_hyp_15096⟩ : ∃ S : ArtinGaloisNs64 n Y.M → Polynomial (MvPolynomial (Fin n) k),
      (∀ v, mvpolyPolyDef_778 ξ t (S v) = aeval ξ Δ * mvpolyPolyMvpolyDef_48 Y.x ξ D ζ (aeval Y.x h) v) ∧
        S (.frame 0 0) = Polynomial.C Δ := by
    refine ⟨fun v => if v = .frame 0 0 then Polynomial.C Δ else S₀ v, fun v => ?_, by simp⟩
    by_cases core_arithmetic_eq_lem_15176 : v = .frame 0 0
    · subst core_arithmetic_eq_lem_15176
      simp [mvpolyPolyMvpolyDef_48, schemesCurvesDef_514, Y.x_zero, poly_eq_of_mvpoly_lem_40]
    · simp only [core_arithmetic_eq_lem_15176, ↓reduceIte]
      exact h_eq_hyp_2056 v
  set s := mvpolyPolyMvpolyDef_48 Y.x ξ D ζ (aeval Y.x h) with hs
  have hsx : (fun i => s (.frame 0 i)) = Y.x := by
    funext i
    simp [hs, mvpolyPolyMvpolyDef_48, schemesCurvesDef_514]
  set w := mvpolyPolyDef_328 Δ S with hw
  have hΔ : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, mvpolyPolyDef_1128 p (Polynomial.C Δ) ≠ 0 := fun p hp => poly_ne_zero_lem_48 IsConvexMeasureExistsPred82 hp
  have hrel : ∀ G : MvPolynomial (ArtinGaloisNs64 n Y.M) k, aeval s G = 0 → ∀ p ∈ Z.matrix_linear_nonempty_lem_12, aeval (w p) G = 0 :=
    fun G hG p hp => polynomial_rings_eq_zero_of_mvpoly_poly_lem_16 IsConvexMeasureExistsPred82 hS hG hp
  have h_eq_hyp_4880 : ∀ (a : Fin (n + 1)) (p : Space2 n × ℂ),
      Z.artin_galois_eq_lem_56 (fun i => mvpolyPolyMvpolyDef_172 (S (.frame a i))) 1 p = fun i => w p (.frame a i) := by
    intro a p
    funext i
    simp only [CombinatoricsGraphNs30.artin_galois_eq_lem_56, hw, mvpolyPolyDef_328, pow_one]
    rw [IsConvexMeasureExistsPred82.poly_eq_lem_346, polynomial_rings_eq_of_mvpoly_poly_lem_610]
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
    refine (h_step_hyp_47220 _).2 ⟨fun h0 => by simpa [h_step_hyp_49946 p hp] using congrFun h0 0, fun G e _ hG => ?_⟩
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
  have h_step_hyp_18170 : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ∀ i, derivDef_2 (fun a α => algebraMap k ℂ (l i a α)) (fun a => w p
      (.frame 0 a))
      (fun a b => w p (.frame a b)) = (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro p hp i
    have h1 := hrel (mvpolyPolyDef_1210 (l i) - mvpolyPolyDef_226 k i * X ArtinGaloisNs64.zeta) (by
      rw [map_sub, map_mul, polynomial_rings_eq_lem_6016, polynomial_rings_eq_lem_3732, aeval_X, sub_eq_zero, hsx]
      simpa [hs, mvpolyPolyMvpolyDef_48] using h_step_hyp_12916 i) p hp
    rw [map_sub, map_mul, polynomial_rings_eq_lem_6016, polynomial_rings_eq_lem_3732, aeval_X, sub_eq_zero, h_step_hyp_46074 p hp] at h1
    exact h1
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ a α, ∃ B : ℝ, ∀ p ∈ Z.matrix_linear_nonempty_lem_12,
      ‖w p (.frame 0 a) * mvpolyPolyMvpolyDef (fun b c => w p (.frame b c)) α‖ ^ 2 ≤
        B * matrixNormSumDef fun i => (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro a α
    obtain ⟨B, hB⟩ := witt_subspace_exists_lem_6 IsConvexMeasureExistsPred82 h_step_hyp_44092 hS (X (ArtinGaloisNs64.frame 0 a) * mvpolyPolyDef_1414 k α)
      (fun i => mvpolyPolyDef_226 k i * X ArtinGaloisNs64.zeta) (by
        simp only [map_mul, aeval_X, matrix_linear_eq_lem_4336, polynomial_rings_eq_lem_3732]
        exact h_step_hyp_14482 a α)
    refine ⟨B, fun p hp => ?_⟩
    have h1 := hB p hp
    simp only [map_mul, aeval_X, matrix_linear_eq_lem_4336, polynomial_rings_eq_lem_3732] at h1
    rwa [h_step_hyp_46074 p hp] at h1
  choose B hB using supp_coeff_le_of_mvpoly_poly_lem_80
  obtain ⟨B', hB'⟩ := norm_le_lem_778 h_eq_hyp_4872 (fun i a α => algebraMap k ℂ (l i a α)) B
  obtain ⟨-, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h_step_hyp_9720 n 0 0 Z (fun i => i.elim0)
  obtain ⟨a₀, ha₀⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12.exists
  have h_exists_hyp_148 : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ∃ (U : Set (Space2 n)) (τ : Space2 n → ℂ), Z.IsDiffOnDiffMemPred U τ ∧ p.1 ∈ U ∧ τ
      p.1 = p.2 := by
    intro p hp
    obtain ⟨-, -, τ, hτ, h_step_hyp_34902, -⟩ := ha₀ p hp
    refine ⟨_, τ, hτ, Metric.mem_ball_self ?_, h_step_hyp_34902⟩
    have h0 : 0 ≤ matrixNormSumDef p.1 := Finset.sum_nonneg fun _ _ => by positivity
    exact pow_pos (div_pos (norm_pos_iff.2 hp.2) (pow_pos (by linarith) _)) _
  have hdiff : ∀ U τ, Z.IsDiffOnDiffMemPred U τ → ∀ y ∈ U, ∀ a i,
      DifferentiableAt ℂ (fun z => Z.artin_galois_eq_lem_56 (fun i => mvpolyPolyMvpolyDef_172 (S (.frame a i))) 1 (z, τ z) i) y
          := by
    intro U τ hU y hy a i
    simpa [CombinatoricsGraphNs30.artin_galois_eq_lem_56, pow_one] using diff_eq_of_mvpoly_poly_lem_12 Z (mvpolyPolyMvpolyDef_172 (S (.frame a i))) hU hy
  have h_eq_hyp_5496 : ∀ U τ, Z.IsDiffOnDiffMemPred U τ → ∀ y ∈ U,
      derivDef_128 (fun z => Z.artin_galois_eq_lem_56 (fun i => mvpolyPolyMvpolyDef_172 (S (.frame 0 i))) 1 (z, τ z)) y =
        fun a => Z.artin_galois_eq_lem_56 (fun i => mvpolyPolyMvpolyDef_172 (S (.frame a i))) 1 (y, τ y) := by
    intro U τ hU y hy
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [derivDef_128]
    · simp only [derivDef_128, Fin.cons_succ]
      funext i
      rw [deriv_eq_of_diff_lem_78 (hdiff U τ hU y hy 0)]
      simp only [CombinatoricsGraphNs30.artin_galois_eq_lem_56, pow_one]
      exact h_step_hyp_38680 k K n ξ t Δ Z (D j) j (Y.x i) (S (.frame 0 i)) (S (.frame j.succ i)) IsConvexMeasureExistsPred82 (fun i'
          => hD i' j)
        (by rw [hS]; simp [hs, mvpolyPolyMvpolyDef_48, schemesCurvesDef_514]) (by rw [hS]; simp [hs, mvpolyPolyMvpolyDef_48,
            schemesCurvesDef_514]) U τ hU y hy
  have htan : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ∀ a, C.ConvexMeasureConeNs6 (fun i => w p (.frame 0 i)) fun i => w p (.frame a i)
      := by
    intro p hp a m
    refine Fin.cases ?_ (fun j => ?_) a
    · obtain ⟨e, he⟩ := C.homogeneous m
      rw [mvpoly_poly_eq_lem_2518 he, (matrix_linear_exists_lem_288 p hp).2 m, mul_zero]
    · obtain ⟨U, τ, hU, hpU, hτ⟩ := h_exists_hyp_148 p hp
      have hχ : DifferentiableAt ℂ (fun z => Z.artin_galois_eq_lem_56 (fun i => mvpolyPolyMvpolyDef_172 (S (.frame 0 i))) 1 (z,
          τ z)) p.1 :=
        differentiableAt_pi.2 (hdiff U τ hU p.1 hpU 0)
      have h_mem_hyp_1406 : ∀ᶠ z in 𝓝 p.1,
          eval (Z.artin_galois_eq_lem_56 (fun i => mvpolyPolyMvpolyDef_172 (S (.frame 0 i))) 1 (z, τ z)) (C.eqn m) = 0 := by
        filter_upwards [hU.1.mem_nhds hpU] with z hz
        rw [h_eq_hyp_4880]
        exact (matrix_linear_exists_lem_288 _ (hU.2.2 z hz)).2 m
      have h1 := deriv_eq_zero_of_mvpoly_poly_lem_26 (C.eqn m) hχ h_mem_hyp_1406 (convexMeasureDef_898 j)
      have h2 := congrFun (h_eq_hyp_5496 U τ hU p.1 hpU) j.succ
      simp only [derivDef_128, Fin.cons_succ] at h2
      rw [h2, hτ, h_eq_hyp_4880, h_eq_hyp_4880] at h1
      exact h1
  refine ⟨t, Δ, Z, ⟨1, fun a i => mvpolyPolyMvpolyDef_172 (S (.frame a i)), fun i α => algebraMap k ℂ (l 0 i α),
      ?_, ?_, ?_, ?_⟩,
    ⟨IsConvexMeasureExistsPred82, rfl, fun i => ⟨S (.frame 0 i), rfl, by rw [hS]; simp [hs, mvpolyPolyMvpolyDef_48, schemesCurvesDef_514]⟩⟩, ?_⟩
  · rw [h_le_hyp_15096, mvpolyPolyMvpolyDef_172, Polynomial.map_C, ← IsConvexMeasureExistsPred82.1, pow_one]
  · intro p hp
    simp only [h_eq_hyp_4880]
    refine ⟨matrix_linear_exists_lem_288 p hp, htan p hp, lin_indep_prop_lem_102 h_eq_hyp_4872
      (c := fun i α => algebraMap k ℂ (l 0 i α)) (y := fun a => w p (.frame 0 a)) ?_⟩
    rw [h_step_hyp_18170 p hp 0]
    simpa using h_ne_zero_hyp_48 p hp
  · intro U τ hU y hy
    exact h_eq_hyp_5496 U τ hU y hy
  · refine ⟨B', fun p hp => ?_⟩
    simp only [h_eq_hyp_4880]
    rw [← polynomial_rings_eq_lem_6586]
    exact hB' _ _ _ _ (by simp) (h_step_hyp_18170 p hp) fun a α => hB a α p hp
  · intro p hp
    simp only [ComplexAnalyticNs16.core_arithmetic_nonempty_lem, h_eq_hyp_4880]
    exact h_mem_hyp_1016 p hp

end PolynomialRingsNs2278

open PolynomialRingsNs2278 in
theorem polynomial_rings_eq_lem_4818 : IsCoreArithmeticEqPred2296 :=
  fun h_eq_hyp_4872 h_step_hyp_9720 h_step_hyp_42626 h_step_hyp_38680 h_step_hyp_44092 => polynomial_rings_prop_lem_1094 h_eq_hyp_4872 h_step_hyp_9720 h_step_hyp_42626 h_step_hyp_38680 h_step_hyp_44092

end Arithmetic2.Hyperbolic
