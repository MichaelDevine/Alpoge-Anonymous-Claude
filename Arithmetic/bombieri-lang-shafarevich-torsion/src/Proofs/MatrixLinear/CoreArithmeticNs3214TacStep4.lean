import Proofs.TensorLiouville.CoreArithmeticNs3214TensorLiouville126

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214

namespace MatrixLinearNs2638
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem tac_step_4 {p r : ℕ} {x : Fin p → V} {y : Fin p → W} (h : ∀ i j, ⟪x i, x j⟫_ℂ = (r : ℂ)⁻¹ * ⟪y i, y j⟫_ℂ) :
    matrixDetDef_84 x = (r : ℝ)⁻¹ ^ p * matrixDetDef_84 y := by
  have e : Matrix.gram ℂ x = (r : ℂ)⁻¹ • Matrix.gram ℂ y := Matrix.ext h
  rw [matrixDetDef_84, e, det_smul, Fintype.card_fin, matrixDetDef_84, ← Complex.re_ofReal_mul]
  push_cast
  rfl

theorem matrixNormSumDef {r : ℕ} {x : V} {y : W} (h : ⟪x, x⟫_ℂ = (r : ℂ)⁻¹ * ⟪y, y⟫_ℂ) : ‖x‖ ^ 2 = ‖y‖ ^ 2 / r := by
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  refine Complex.ofReal_injective ?_
  push_cast
  exact h.trans (div_eq_inv_mul _ _).symm

theorem abs_eq_lem_14 {Ψ h_step_hyp_19362 : ℂ → ℝ} {t₀ : ℂ} {κ l : ℝ} (h : IsEuclidExpNormEventuallyPred Ψ t₀ κ) (p : 0 < l) (e : ∀ᶠ t in 𝓝 t₀, h_step_hyp_19362 t = l * Ψ t) :
    IsEuclidExpNormEventuallyPred h_step_hyp_19362 t₀ κ := by
  obtain ⟨g, C, a, b, c⟩ := h
  refine ⟨fun t => (Real.log l : ℂ) + g t, C, analyticAt_const.add a, ?_, (c.and e).mono fun t u => ?_⟩
  · rw [Complex.add_re, Complex.ofReal_re, Real.exp_add, Real.exp_log p, b, e.self_of_nhds]
  · rw [Complex.add_re, Complex.ofReal_re, add_assoc, add_sub_assoc, Real.exp_add, Real.exp_log p, u.2]
    exact mul_le_mul_of_nonneg_left u.1 p.le

theorem IsMvpolyPolyCoeffNeZeroPred {r x y : ℝ} (p : 0 ≤ r) (q : 0 ≤ y) (h : x ^ 2 ≤ r * y ^ 2) : (√r)⁻¹ * x ≤ y :=
  inv_mul_le_of_le_mul₀ (Real.sqrt_nonneg r) q ((abs_le_of_sq_le_sq' (by rwa [mul_pow, Real.sq_sqrt p]) (by positivity)).2)
end MatrixLinearNs2638
open MatrixLinearNs2638

theorem matrix_linear_eq_lem_11498 : IsNormLePred → IsNormExistsPred84 → IsContAbsMemPred2 → IsSubmoduleDerivLtPred → IsTensorLiouvilleExistsPred68 → IsTensorLiouvilleExistsPred46 → IsAnalyticDetIffPred2 → IsCoeffNormExistsPred2 → IsMatrixExistsPred158 → IsTensorLiouvilleExistsPred54 := by
  intro of sum_mem_lem_736 hg mvpoly_poly_ideal_mem_lem_34 combinatorics_graph_eq_lem_5482 polynomial_rings_eq_lem_1228 core_arithmetic_iff_lem_206 vb tg n N d J _ θ hθ a b
  have tg := fun k => tg n N d J θ hθ k a b
  obtain ⟨m, Γ, Z, ε, K, h⟩ := hθ
  have pj : ∀ {k : ℕ} {U : Set (E k)} {G}, ProjectiveVarieties.ComplexAnalyticStruct8 n d a b U G → ∀ t ∈ U, MatrixLinearNs80 d (G t) (Z (G t)) (ε (G t)) := fun F t ht =>
    (h _ (combinatorics_graph_eq_lem_5482 n N _ d a b J _ _ F t ht)).1
  have key : ∀ {k : ℕ} {U : Set (E k)} {G}, ProjectiveVarieties.ComplexAnalyticStruct8 n d a b U G → ∀ t ∈ U, ∀ v, ∃ μ, IsTensorLiouvilleExistsPred34 d (G t) (derivCoeffSumDef d G t v) (ε (G t)) μ ∧ IsConvexMeasureExistsPred108 μ ∧
      ∃ β : Fin (K (G t)).artinGaloisDef_56 → Completion (K (G t)).S, (K (G t)).P.IsFrame β ∧
        ‖mvpolyPolyDef_720 d θ G t v‖ = (√((K (G t)).artinGaloisDef_56 : ℝ))⁻¹ * ‖suppCoeffDef (matrixLinearDef_1188 β ((K (G t)).sumDef_80 μ))‖ := fun {k U G} F t ht v => by
    obtain ⟨μ, hμ⟩ := (polynomial_rings_eq_lem_1228.2 n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) t ht v).1
    obtain ⟨β, ι, f, e⟩ := (h _ (combinatorics_graph_eq_lem_5482 n N _ d a b J _ _ F t ht)).2 _ rfl
    refine ⟨μ, hμ, ((polynomial_rings_eq_lem_1228.1 n N d J _ _ _ _ (pj F t ht)).2.2 μ hμ).1, β, f, ?_⟩
    rw [mvpolyPolyDef_720, e _ μ hμ, norm_smul, ι.norm_map, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨4 / ((n : ℝ) + 1) ^ 2, by positivity, fun k U G F v w s hs => ?_, fun k U G F y hy p v => ?_, fun k U G G' g F F' g1 g2 y hy v => ?_, ?_⟩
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
    obtain ⟨Φ, μ₀, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := core_arithmetic_iff_lem_206 n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) G' g y v _ _ μ μ' F' g1 g2 hy (pj F' y hy) v1 v1'
    obtain ⟨c1, c2⟩ := sum_mem_lem_736 n _ Γ _ (K (G y)) _ (K (G' y)) Φ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    rw [e, e', c2 _ _ β β' f f' μ μ₀ polynomial_rings_eq_lem_3516, (of n _ Γ _ (K (G' y)) _ β' f' μ₀ μ' (fun x => (polynomial_rings_eq_lem_3516 x).elim fun _ u => u.elim fun W u => ⟨_, W, u.2⟩) k').2.1 polynomial_rings_exists_lem_690]
    exact congrArg (fun r : ℕ => (√(r : ℝ))⁻¹ * _) c1.symm
  · obtain ⟨B, e, constantZero, hB⟩ := vb n N d
    refine ⟨n * B, e, 2, fun k U G F y hy v R ρ ArtinGaloisNs1956 IsCoreArithmeticExistsPred468 h1 h2 => ?_⟩
    have MatrixLinearNs1918 : 0 ≤ R := zero_le_one.trans ArtinGaloisNs1956
    rcases IsCoreArithmeticExistsPred468.eq_or_lt with rfl | h_step_hyp_18308
    · rw [zero_pow two_ne_zero, mul_zero]
      positivity
    obtain ⟨μ, v1, linear_recurrence_eq_lem_486, β, f, e⟩ := key F y hy v
    rw [← le_div_iff₀ (by positivity), e, mul_assoc, mul_div_assoc]
    exact IsMvpolyPolyCoeffNeZeroPred (Nat.cast_nonneg _) (by positivity) ((of n _ Γ _ (K (G y)) _ β f μ μ linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_486).2.2 _ (by positivity) (hB J _ _ _ _ μ R ρ (pj F y hy) v1 ArtinGaloisNs1956 h_step_hyp_18308 h1 h2))

end ProjectiveVarieties.CoreArithmeticNs3214
