import Proofs.MvPolynomial.MvpolyMatrixDet30

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701

namespace AuxNs6189
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem aux_sym_1573 {p r : ℕ} {x : Fin p → V} {y : Fin p → W} (h : ∀ i j, ⟪x i, x j⟫_ℂ = (r : ℂ)⁻¹ * ⟪y i, y j⟫_ℂ) :
    matrixDetComplexDef_69 x = (r : ℝ)⁻¹ ^ p * matrixDetComplexDef_69 y := by
  have e : Matrix.gram ℂ x = (r : ℂ)⁻¹ • Matrix.gram ℂ y := Matrix.ext h
  rw [matrixDetComplexDef_69, e, det_smul, Fintype.card_fin, matrixDetComplexDef_69, ← Complex.re_ofReal_mul]
  push_cast
  rfl

theorem aux_sym_1914 {r : ℕ} {x : V} {y : W} (h : ⟪x, x⟫_ℂ = (r : ℂ)⁻¹ * ⟪y, y⟫_ℂ) : ‖x‖ ^ 2 = ‖y‖ ^ 2 / r := by
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  refine Complex.ofReal_injective ?_
  push_cast
  exact h.trans (div_eq_inv_mul _ _).symm

theorem aux_decl_213 {Ψ h_step_17131 : ℂ → ℝ} {t₀ : ℂ} {κ l : ℝ} (h : complexAnalyticEventuallyDef_2 Ψ t₀ κ) (p : 0 < l) (e : ∀ᶠ t in 𝓝 t₀, h_step_17131 t = l * Ψ t) :
    complexAnalyticEventuallyDef_2 h_step_17131 t₀ κ := by
  obtain ⟨g, C, a, b, c⟩ := h
  refine ⟨fun t => (Real.log l : ℂ) + g t, C, analyticAt_const.add a, ?_, (c.and e).mono fun t u => ?_⟩
  · rw [Complex.add_re, Complex.ofReal_re, Real.exp_add, Real.exp_log p, b, e.self_of_nhds]
  · rw [Complex.add_re, Complex.ofReal_re, add_assoc, add_sub_assoc, Real.exp_add, Real.exp_log p, u.2]
    exact mul_le_mul_of_nonneg_left u.1 p.le

theorem aux_sym_638 {r x y : ℝ} (p : 0 ≤ r) (q : 0 ≤ y) (h : x ^ 2 ≤ r * y ^ 2) : (√r)⁻¹ * x ≤ y :=
  inv_mul_le_of_le_mul₀ (Real.sqrt_nonneg r) q ((abs_le_of_sq_le_sq' (by rwa [mul_pow, Real.sq_sqrt p]) (by positivity)).2)
end AuxNs6189
open AuxNs6189

theorem aux_lem_27243 : complexNormDef → normDef_29 → complexContinuousDef_6 → submoduleComplexAnalyticDef → auxDef_13457 → complexAnalyticDerivDef_12 → detComplexDef_8 → normCoeffEvalDef → matrixLinearMapComplexDef_15 → auxDef_9687 := by
  intro of aux_sym_4208 hg aux_sym_6786 aux_sym_9551 aux_sym_2124 aux_sym_1850 vb tg n N d J _ θ hθ a b
  have tg := fun k => tg n N d J θ hθ k a b
  obtain ⟨m, Γ, Z, ε, K, h⟩ := hθ
  have pj : ∀ {k : ℕ} {U : Set (E k)} {G}, aux_sym_7646.aux_decl_738 n d a b U G → ∀ t ∈ U, AuxNs244 d (G t) (Z (G t)) (ε (G t)) := fun F t ht =>
    (h _ (aux_sym_9551 n N _ d a b J _ _ F t ht)).1
  have key : ∀ {k : ℕ} {U : Set (E k)} {G}, aux_sym_7646.aux_decl_738 n d a b U G → ∀ t ∈ U, ∀ v, ∃ μ, auxDef_6963 d (G t) (aux_sym_2737 d G t v) (ε (G t)) μ ∧ auxDef_9328 μ ∧
      ∃ β : Fin (K (G t)).aux_sym_332 → Completion (K (G t)).S, (K (G t)).P.AuxNs564 β ∧
        ‖aux_sym_5344 d θ G t v‖ = (√((K (G t)).aux_sym_332 : ℝ))⁻¹ * ‖aux_sym_317 (auxDef_10385 β ((K (G t)).aux_sym_1211 μ))‖ := fun {k U G} F t ht v => by
    obtain ⟨μ, hμ⟩ := (aux_sym_2124.2 n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) t ht v).1
    obtain ⟨β, ι, f, e⟩ := (h _ (aux_sym_9551 n N _ d a b J _ _ F t ht)).2 _ rfl
    refine ⟨μ, hμ, ((aux_sym_2124.1 n N d J _ _ _ _ (pj F t ht)).2.2 μ hμ).1, β, f, ?_⟩
    rw [aux_sym_5344, e _ μ hμ, norm_smul, ι.norm_map, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨4 / ((n : ℝ) + 1) ^ 2, by positivity, fun k U G F v w s hs => ?_, fun k U G F y hy p v => ?_, fun k U G G' g F F' g1 g2 y hy v => ?_, ?_⟩
  · obtain ⟨r, O, θ', 𝓗, o, H, e⟩ := tg k U G F s hs
    exact ((continuousAt_const.mul (((hg _ n r O θ' 𝓗 H).2 s o).1 v w)).congr
      (eventually_of_mem (H.isOpen.mem_nhds o) fun t ht => (e t ht v w).symm)).continuousWithinAt
  · obtain ⟨r, O, θ', 𝓗, o, H, e⟩ := tg k U G F y hy
    have e1 : ∀ t ∈ O, aux_sym_10069 d θ G t = (r : ℝ)⁻¹ ^ k * matrixDetComplexDef_69 fun i => aux_sym_317 (θ' t (Pi.single i 1)) := fun t ht => aux_sym_1573 fun i j => e t ht _ _
    have aux_sym_5420 : AnalyticAt ℂ (fun s : ℂ => y + s • v) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have e2 : deriv (fun s : ℂ => y + s • v) 0 = v := (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y).deriv.trans (one_smul _ _)
    have aux_sym_7858 : y + (0 : ℂ) • v = y := by rw [zero_smul, add_zero]
    rw [e1 y o] at p
    have p1 := (mul_pos_iff.1 p).resolve_right fun u => u.1.not_ge (by positivity)
    have := aux_sym_6786 _ n r O θ' 𝓗 H k (fun s : ℂ => y + s • v) (fun i _ => Pi.single i 1) 0 aux_sym_5420
    simp only [e2, aux_sym_7858] at this
    rw [aux_sym_1914 (e y o v v)]
    refine aux_decl_213 ((this o (fun _ => analyticAt_const) p1.2).2 ?_) p1.1
      ((aux_sym_5420.continuousAt.eventually (H.isOpen.mem_nhds (show y + (0 : ℂ) • v ∈ O by rwa [aux_sym_7858]))).mono fun t ht => e1 _ ht)
    rw [pi_eq_sum_univ' v, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨μ, v1, -, β, f, e⟩ := key F y hy v
    obtain ⟨μ', v1', k', β', f', e'⟩ := key F' y hy v
    obtain ⟨Φ, μ₀, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := aux_sym_1850 n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) G' g y v _ _ μ μ' F' g1 g2 hy (pj F' y hy) v1 v1'
    obtain ⟨c1, c2⟩ := aux_sym_4208 n _ Γ _ (K (G y)) _ (K (G' y)) Φ aux_sym_8407 aux_sym_6691
    rw [e, e', c2 _ _ β β' f f' μ μ₀ aux_sym_5404, (of n _ Γ _ (K (G' y)) _ β' f' μ₀ μ' (fun x => (aux_sym_5404 x).elim fun _ u => u.elim fun W u => ⟨_, W, u.2⟩) k').2.1 aux_sym_9087]
    exact congrArg (fun r : ℕ => (√(r : ℝ))⁻¹ * _) c1.symm
  · obtain ⟨B, e, aux_sym_9577, hB⟩ := vb n N d
    refine ⟨n * B, e, 2, fun k U G F y hy v R ρ aux_sym_6736 aux_sym_9724 h1 h2 => ?_⟩
    have aux_sym_7579 : 0 ≤ R := zero_le_one.trans aux_sym_6736
    rcases aux_sym_9724.eq_or_lt with rfl | h_step_16186
    · rw [zero_pow two_ne_zero, mul_zero]
      positivity
    obtain ⟨μ, v1, aux_sym_5336, β, f, e⟩ := key F y hy v
    rw [← le_div_iff₀ (by positivity), e, mul_assoc, mul_div_assoc]
    exact aux_sym_638 (Nat.cast_nonneg _) (by positivity) ((of n _ Γ _ (K (G y)) _ β f μ μ aux_sym_5336 aux_sym_5336).2.2 _ (by positivity) (hB J _ _ _ _ μ R ρ (pj F y hy) v1 aux_sym_6736 h_step_16186 h1 h2))

end aux_sym_7646.aux_sym_8701
