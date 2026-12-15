import Proofs.TensorLiouville.CoreArithmeticNs3214Det6
import Proofs.MatrixLinear.CoreArithmeticNs3214TacStep4

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214
open MatrixLinearNs2638

theorem matrix_linear_eq_lem_13132 : TensorLiouvilleStruct12 → IsMatrixExistsPred258 → IsTensorLiouvilleExistsPred66 := by
  intro w tg n N d a J _ θ ha hθ
  have of := w.ConvexMeasureNs388
  have hg := w.C1
  have mvpoly_poly_ideal_mem_lem_34 := w.MatrixLinearNs1582
  have polynomial_rings_eq_lem_1228 := w.MatrixLinearNs2568
  have tg := fun k => tg n N d a J θ ha hθ k
  obtain ⟨m, 𝒢, Z, Y, ε, Γ, π, Ω, K, h⟩ := hθ
  have h := fun {k : ℕ} {U : Set (E k)} {G} (F : ProjectiveVarieties.ComplexAnalyticStruct8 n d a 0 U G) t (ht : t ∈ U) => h (G t) (by
    obtain ⟨Z', ε', p⟩ := w.PolynomialRingsNs1896 n N _ d a 0 J _ _ F t ht
    obtain ⟨e, γ, -, c⟩ := F.canonical
    obtain ⟨Γ', q, -⟩ := w.MatrixLinearNs1718 n N d a e J _ Z' ε' (γ t) ha p (c t ht)
    exact ⟨Z', ε', Γ', p, q⟩)
  have pj : ∀ {k : ℕ} {U : Set (E k)} {G}, ProjectiveVarieties.ComplexAnalyticStruct8 n d a 0 U G → ∀ t ∈ U, MatrixLinearNs80 d (G t) (Z (G t)) (ε (G t)) :=
    fun F t ht => (h F t ht).1
  have up := fun {k : ℕ} {U : Set (E k)} {G} (F : ProjectiveVarieties.ComplexAnalyticStruct8 n d a 0 U G) t (ht : t ∈ U) =>
    (w.CoreArithmeticNs3740 n a _ _ _ _ _ (h F t ht).2.1).2.2.2.2.1
  have key : ∀ {k : ℕ} {U : Set (E k)} {G}, ProjectiveVarieties.ComplexAnalyticStruct8 n d a 0 U G → ∀ t ∈ U, ∀ v, ∃ μ, IsTensorLiouvilleExistsPred34 d (G t) (derivCoeffSumDef d G t v) (ε (G t)) μ ∧
      IsConvexMeasureExistsPred108 (μ ∘ π (G t)) ∧ ∃ β : Fin (K (G t)).artinGaloisDef_56 → Completion (K (G t)).S, (K (G t)).P.IsFrame β ∧
        ‖mvpolyPolyDef_720 d θ G t v‖ = (√((K (G t)).artinGaloisDef_56 : ℝ))⁻¹ * ‖suppCoeffDef (matrixLinearDef_1188 β ((K (G t)).sumDef_80 (μ ∘ π (G t))))‖ := fun {k U G} F t ht v => by
    obtain ⟨μ, hμ⟩ := (polynomial_rings_eq_lem_1228.2 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) t ht v).1
    obtain ⟨β, ι, f, e⟩ := (h F t ht).2.2 _ rfl
    refine ⟨μ, hμ, (up F t ht μ).1 ((polynomial_rings_eq_lem_1228.1 n N d J _ _ _ _ (pj F t ht)).2.2 μ hμ).1, β, f, ?_⟩
    rw [mvpolyPolyDef_720, e _ μ hμ, norm_smul, ι.norm_map, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨4 / ((n : ℝ) + 1) ^ 2, by positivity, fun k U G F v w s hs => ?_, fun k U G F y hy p v => ?_,
    fun k U G G' g F F' g1 g2 y hy v => ?_, ?_⟩
  · obtain ⟨r, O, θ', 𝓗, o, H, e⟩ := tg k U G F s hs
    exact ((continuousAt_const.mul (((hg _ n r O θ' 𝓗 H).2 s o).1 v w)).congr
      (eventually_of_mem (H.isOpen.mem_nhds o) fun t ht => (e t ht v w).symm)).continuousWithinAt
  · obtain ⟨r, O, θ', 𝓗, o, H, e⟩ := tg k U G F y hy
    have e1 : ∀ t ∈ O, convex_measure_eq_lem_7024 d θ G t = (r : ℝ)⁻¹ ^ k * matrixDetDef_84 fun i => suppCoeffDef (θ' t (Pi.single i 1)) := fun t ht => tac_step_4 fun i j => e t ht _ _
    have matrix_linear_eq_lem_6810 : AnalyticAt ℂ (fun s : ℂ => y + s • v) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have e2 : deriv (fun s : ℂ => y + s • v) 0 = v := (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y).deriv.trans (one_smul _ _)
    have matrix_linear_eq_lem_9940 : y + (0 : ℂ) • v = y := by rw [zero_smul, add_zero]
    rw [e1 y o] at p
    have p1 := (mul_pos_iff.1 p).resolve_right fun u => u.1.not_ge (by positivity)
    have := mvpoly_poly_ideal_mem_lem_34 _ n r O θ' 𝓗 H k (fun s : ℂ => y + s • v) (fun i _ => Pi.single i 1) 0 matrix_linear_eq_lem_6810
    simp only [e2, matrix_linear_eq_lem_9940] at this
    rw [matrixNormSumDef (e y o v v)]
    refine abs_eq_lem_14 ((this o (fun _ => analyticAt_const) p1.2).2 ?_) p1.1
      ((matrix_linear_eq_lem_6810.continuousAt.eventually (H.isOpen.mem_nhds (show y + (0 : ℂ) • v ∈ O by rwa [matrix_linear_eq_lem_9940]))).mono fun t ht => e1 _ ht)
    rw [pi_eq_sum_univ' v, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨μ, v1, -, β, f, e⟩ := key F y hy v
    obtain ⟨μ', v1', k', β', f', e'⟩ := key F' y hy v
    obtain ⟨Φ, μ₀, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := w.PolynomialRingsNs1272 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) G' g y v _ _ μ μ'
      F' g1 g2 hy (pj F' y hy) v1 v1'
    have IsNormLePred22 := (h F y hy).2.1
    have h_eq_hyp_5924 := (h F' y hy).2.1
    obtain ⟨Ψ, hΨ⟩ := w.MatrixLinearNs1676 n a _ _ _ _ _ IsNormLePred22 _ _ _ _ _ Φ h_eq_hyp_5924 ((w.MatrixLinearNs2614 n a _ _ _ _ Φ h_eq_hyp_5924.idealMatrixDetDef IsNormLePred22.idealMatrixDetDef).1 mvpoly_poly_eq_lem_1986)
    obtain ⟨l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := w.PolynomialRingsNs1568 n a _ _ _ _ _ IsNormLePred22 _ _ _ _ _ Φ Ψ h_eq_hyp_5924 hΨ
    have core_arithmetic_le_lem_1308 := core_arithmetic_le_lem_1308 μ μ₀ polynomial_rings_eq_lem_3516
    have polynomial_rings_exists_lem_690 : IsConvexMeasureExistsPred22 (μ₀ ∘ π (G' y) - μ' ∘ π (G' y)) := (up F' y hy (μ₀ - μ')).2.1 polynomial_rings_exists_lem_690
    obtain ⟨c1, c2⟩ := w.CoreArithmeticNs1448 n _ 𝒢 _ (K (G y)) _ (K (G' y)) Ψ (l1 mvpoly_poly_eq_lem_1986) (sqrtNormIntegralDef polynomial_rings_eq_lem_4406)
    rw [e, e', c2 _ _ β β' f f' _ _ core_arithmetic_le_lem_1308, (of n _ 𝒢 _ (K (G' y)) _ β' f' _ _
      (fun x => (core_arithmetic_le_lem_1308 x).elim fun _ u => u.elim fun W u => ⟨_, W, u.2⟩) k').2.1 polynomial_rings_exists_lem_690]
    exact congrArg (fun r : ℕ => (√(r : ℝ))⁻¹ * _) c1.symm
  · obtain ⟨B, e, constantZero, hB⟩ := w.MatrixLinearNs924 n N d
    refine ⟨n * B, e, 2, fun k U G F y hy v R ρ ArtinGaloisNs1956 IsCoreArithmeticExistsPred468 h1 h2 => ?_⟩
    have MatrixLinearNs1918 : 0 ≤ R := zero_le_one.trans ArtinGaloisNs1956
    rcases IsCoreArithmeticExistsPred468.eq_or_lt with rfl | h_step_hyp_18308
    · rw [zero_pow two_ne_zero, mul_zero]
      positivity
    obtain ⟨μ, v1, linear_recurrence_eq_lem_486, β, f, e⟩ := key F y hy v
    rw [← le_div_iff₀ (by positivity), e, mul_assoc, mul_div_assoc]
    refine IsMvpolyPolyCoeffNeZeroPred (Nat.cast_nonneg _) (by positivity) ((of n _ 𝒢 _ (K (G y)) _ β f _ _ linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_486).2.2 _ (by positivity) fun x u => ?_)
    rw [(h F y hy).2.1.g]
    exact hB J _ _ _ _ μ R ρ (pj F y hy) v1 ArtinGaloisNs1956 h_step_hyp_18308 h1 h2 _ u

end ProjectiveVarieties.CoreArithmeticNs3214
