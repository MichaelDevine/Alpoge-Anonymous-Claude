import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEqPart3

noncomputable section

open Metric Set Topology

namespace Arithmetic2.MilnorWood.MatrixLinearNs110
open Hyperbolic (Space2 matrixNormSumDef)

section Points
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

private def IsPolynomialRingsLePred154 {A R : Subalgebra k K} (h : A ≤ R) (φ : PolynomialRingsNs1702 R) : PolynomialRingsNs1702 A :=
  (show R →ₐ[k] ℂ from φ).comp (Subalgebra.inclusion h)

private lemma polynomial_rings_eq_lem_1030 {A R : Subalgebra k K} (h : A ≤ R) (φ : PolynomialRingsNs1702 R) {s : K} (hs : s ∈ A) :
    (IsPolynomialRingsLePred154 h φ).val s = φ.val s := by
  simp only [PolynomialRingsNs1702.val, dite_eq_left hs, dite_eq_left (h hs)]
  rfl

private lemma polynomial_rings_eq_lem_716 {R : Subalgebra k K} (φ : PolynomialRingsNs1702 R) {s t : K} (hs : s ∈ R) (ht : t ∈ R) :
    φ.val (s * t) = φ.val s * φ.val t := by
  simp only [PolynomialRingsNs1702.val, dite_eq_left hs, dite_eq_left ht, dite_eq_left (R.mul_mem hs ht)]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma tensor_liouville_eq_zero_lem_2 {R : Subalgebra k K} (φ : PolynomialRingsNs1702 R) : φ.val (1 : K) = 1 := by
  simp only [PolynomialRingsNs1702.val, dite_eq_left R.one_mem]
  exact map_one (show R →ₐ[k] ℂ from φ)

end Points

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {n d c : ℕ} {y : Fin (d + 2) → K}

private lemma polynomial_rings_exists_lem_786 (connected : IsMvpolyPolyConvexNeZeroPred) (space : MvpolyPolyClosedStruct) (inverse : PolynomialRingsStruct150)
    (finite : IsContCompactExistsPred) (extend : MvpolyPolyContStruct8) (projection : PolynomialRingsNs82) (A : MatrixLinearNs52 k y n)
    (R : Subalgebra k K) (U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n) (matrix_linear_prop_lem_1252 : A.IsPolynomialRingsExistsPred340 c) (convex_measure_eq_zero_lem_160 : A.MatrixLinearNs364 R)
    (core_arithmetic_eq_lem_5708 : PolynomialRingsStruct86 U A.polynomialRingsDef_44 A.D) (b : Fin A.N) (B : ℝ) :
    ∃ (V : MatrixLinearNs626 (PolynomialRingsNs1702 R) n) (N : ℕ) (T : Fin N → ArtinGaloisNs88 (PolynomialRingsNs1702 R) n), (∀ γ, (T γ).V = V) ∧
      (∀ γ, (∃ ζ ∈ (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2, (T γ).ι ζ ∈ U.Ω) → (T γ).ConvexMeasureNs1992 U ∧ A.IsDisc b (T γ)) ∧
      (∃ γ, ∃ ζ ∈ (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2, (T γ).ι ζ ∈ U.Ω) ∧
      (∀ x ∈ V.Ω, MvPolynomial.eval (V.p x) V.Δ ≠ 0) ∧
      ∀ x ∈ U.Ω, x ∈ V.Ω → (∀ i, ‖x.val (A.w i / A.σ b)‖ ≤ B) →
        ∃ γ, V.p x ∈ ball (T γ).c (T γ).r ∧ (T γ).ι (V.p x) = x := by
  have h_step_hyp_11562 : A.ring b ≤ R := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    show A.w i / A.σ b ∈ R
    rw [div_eq_mul_inv]
    exact R.mul_mem (convex_measure_eq_zero_lem_160.1 i) (convex_measure_eq_zero_lem_160.2.2 b).1)
  have : IsFractionRing (A.ring b) K := (matrix_linear_prop_lem_1252.2 b).2.2.1
  have hFG : (A.ring b).FG := Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩
  have val_prod_le_lem_4 : IsTranscendenceBasis k (A.z b) := (matrix_linear_prop_lem_1252.2 b).2.1
  have h_mem_hyp_1534 : ∀ i, A.z b i ∈ A.ring b := fun i => ((A.artin_galois_eq_lem_7100 b).2.mem i).1
  have hloc := inverse k K n (d + 2) y (A.ring b) (A.z b) (A.a b) hFG (A.artin_galois_eq_lem_7100 b) val_prod_le_lem_4
  have : Nonempty (PolynomialRingsNs1702 R) := ⟨core_arithmetic_eq_lem_5708.core_arithmetic_prop_lem_162.2.nonempty.some⟩
  obtain ⟨H, e, hH, artin_galois_eq_lem_7246, he⟩ := extend k K n (A.ring b) R (A.z b) h_step_hyp_11562 core_arithmetic_eq_lem_5708.fg h_mem_hyp_1534 val_prod_le_lem_4
  obtain ⟨V, J, hch, h_subset_hyp_188, h_le_hyp_10642, h_step_hyp_34172⟩ := (projection k K n R U A.polynomialRingsDef_44 (A.z b) A.D core_arithmetic_eq_lem_5708
    (fun i => h_step_hyp_11562 (h_mem_hyp_1534 i)) (matrix_linear_prop_lem_1252.2 b).1 (convex_measure_eq_zero_lem_160.2.2 b).2.2.1).2 H hH
  obtain ⟨x₀, hx₀⟩ := hch.2.1
  obtain ⟨h_eq_hyp_2418, -⟩ := space k K (Fin A.M) (A.ring b) (fun i => A.w i / A.σ b) rfl
  set h_eq_hyp_6376 := IsPolynomialRingsLePred154 h_step_hyp_11562 x₀
  set Q : Set (PolynomialRingsNs1702 (A.ring b)) :=
    PolynomialRingsNs1702.suppCoeffDef (fun i => A.w i / A.σ b) ⁻¹' univ.pi (fun _ => closedBall 0 B) ∪ {h_eq_hyp_6376} with h_step_hyp_55996
  have hQ : IsCompact Q :=
    (h_eq_hyp_2418.isCompact_preimage (isCompact_univ_pi fun _ => isCompact_closedBall 0 B)).union isCompact_singleton
  obtain ⟨M, cc, r, Φ, hΦ, h_step_hyp_41634⟩ := finite n _ (PolynomialRingsNs1702.suppCoeffDef (A.z b)) Q hloc hQ
  have h_submodule_mem_hyp_26 : ∀ φ ∈ V.Ω, φ ∈ U.Ω ∧ MvPolynomial.eval (φ.suppCoeffDef (A.z b)) V.Δ ≠ 0 := fun φ hφ => by
    rw [h_subset_hyp_188] at hφ
    exact hφ
  have schemes_curves_eq_lem_3492 : ∀ ψ : PolynomialRingsNs1702 (A.ring b), MvPolynomial.eval (ψ.suppCoeffDef (A.z b)) H ≠ 0 →
      ∀ s ∈ A.ring b, (e ψ).val s = ψ.val s := fun ψ h => (he ψ h (e ψ)).1 rfl
  have abelianHeightsDef_556 : ∀ ψ : PolynomialRingsNs1702 (A.ring b), MvPolynomial.eval (ψ.suppCoeffDef (A.z b)) H ≠ 0 →
      (e ψ).suppCoeffDef (A.z b) = ψ.suppCoeffDef (A.z b) := fun ψ h => funext fun i => schemes_curves_eq_lem_3492 ψ h _ (h_mem_hyp_1534 i)
  have hres : ∀ φ : PolynomialRingsNs1702 R, (IsPolynomialRingsLePred154 h_step_hyp_11562 φ).suppCoeffDef (A.z b) = φ.suppCoeffDef (A.z b) := fun φ =>
    funext fun i => polynomial_rings_eq_lem_1030 h_step_hyp_11562 φ (h_mem_hyp_1534 i)
  have huniq : ∀ φ ∈ V.Ω, e (IsPolynomialRingsLePred154 h_step_hyp_11562 φ) = φ := by
    intro φ hφ
    have h : MvPolynomial.eval ((IsPolynomialRingsLePred154 h_step_hyp_11562 φ).suppCoeffDef (A.z b)) H ≠ 0 := by
      rw [hres]
      exact h_le_hyp_10642 _ (h_submodule_mem_hyp_26 φ hφ).2
    exact ((he _ h φ).2 fun s hs => (polynomial_rings_eq_lem_1030 h_step_hyp_11562 φ hs).symm).symm
  let T : Fin M → ArtinGaloisNs88 (PolynomialRingsNs1702 R) n := fun γ => ⟨V, J, cc γ, r γ, e ∘ Φ γ⟩
  have h_mem_hyp_2006 : ∀ γ, ∀ ζ ∈ (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2, (Φ γ ζ).suppCoeffDef (A.z b) = ζ := fun γ ζ hζ =>
    (hΦ γ).2.2 ζ (ball_subset_closedBall hζ.1)
  have h_mem_hyp_2682 : ∀ γ, ∀ ζ ∈ (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2, MvPolynomial.eval ((Φ γ ζ).suppCoeffDef (A.z b)) H ≠ 0 := fun γ ζ hζ => by
    rw [h_mem_hyp_2006 γ ζ hζ]
    exact h_le_hyp_10642 ζ hζ.2
  have h_mem_hyp_3548 : ∀ γ, ∀ ζ ∈ (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2, ((T γ).ι ζ).suppCoeffDef (A.z b) = ζ := fun γ ζ hζ => by
    show (e (Φ γ ζ)).suppCoeffDef (A.z b) = ζ
    rw [abelianHeightsDef_556 _ (h_mem_hyp_2682 γ ζ hζ), h_mem_hyp_2006 γ ζ hζ]
  have hcont : ∀ γ, ContinuousOn (T γ).ι (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2 := fun γ =>
    artin_galois_eq_lem_7246.comp ((hΦ γ).2.1.mono fun ζ hζ => ball_subset_closedBall hζ.1) fun ζ hζ => h_mem_hyp_2682 γ ζ hζ
  have hopen : ∀ γ, IsOpen (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2 := fun γ =>
    isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  have hpre : ∀ γ, IsPreconnected (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2 := fun γ =>
    (connected n (ball (cc γ) (2 * r γ)) V.Δ isOpen_ball hch.1.1).2.2 (convex_ball _ _)
  have hdom : ∀ x ∈ V.Ω, ∀ γ, x.suppCoeffDef (A.z b) ∈ ball (cc γ) (r γ) → x.suppCoeffDef (A.z b) ∈ (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2 :=
    fun x hx γ h => ⟨ball_subset_ball (by linarith [(hΦ γ).1]) h, (h_submodule_mem_hyp_26 x hx).2⟩
  refine ⟨V, M, T, fun _ => rfl, ?_, ?_, hch.1.2.1, ?_⟩
  · rintro γ ⟨h_step_hyp_11688, h_norm_hyp_150, hU⟩
    have hsub : (T γ).ι '' (T γ).matrix_linear_prop_of_mvpoly_poly_lem_2 ⊆ U.Ω :=
      ((hpre γ).image _ (hcont γ)).subset_isClopen core_arithmetic_eq_lem_5708.combinatorics_graph_ne_zero_of_cont_card_lem ⟨_, ⟨h_step_hyp_11688, h_norm_hyp_150, rfl⟩, hU⟩
    refine ⟨⟨hch, (hΦ γ).1, hopen γ, hcont γ, fun ζ hζ => ?_⟩,
      ⟨h_step_hyp_34172, Φ γ, (hΦ γ).2.1, (hΦ γ).2.2, fun ζ hζ s hs => schemes_curves_eq_lem_3492 _ (h_mem_hyp_2682 γ ζ hζ) s hs⟩⟩
    have hV : (T γ).ι ζ ∈ V.Ω := by
      rw [h_subset_hyp_188]
      exact ⟨hsub ⟨ζ, hζ, rfl⟩, by rw [h_mem_hyp_3548 γ ζ hζ]; exact hζ.2⟩
    exact ⟨hV, by rw [(h_step_hyp_34172 _ hV).1, h_mem_hyp_3548 γ ζ hζ]⟩
  · obtain ⟨γ, hγ, h_step_hyp_8848⟩ := h_step_hyp_41634 h_eq_hyp_6376 (Or.inr rfl)
    rw [hres] at hγ h_step_hyp_8848
    refine ⟨γ, _, hdom x₀ hx₀ γ hγ, ?_⟩
    show e (Φ γ (x₀.suppCoeffDef (A.z b))) ∈ U.Ω
    rw [h_step_hyp_8848, huniq x₀ hx₀]
    exact (h_submodule_mem_hyp_26 x₀ hx₀).1
  · intro x hx hxV hB
    have hψ : IsPolynomialRingsLePred154 h_step_hyp_11562 x ∈ Q := Or.inl fun i _ => by
      rw [mem_closedBall, dist_zero_right]
      show ‖(IsPolynomialRingsLePred154 h_step_hyp_11562 x).val (A.w i / A.σ b)‖ ≤ B
      rw [polynomial_rings_eq_lem_1030 h_step_hyp_11562 x (Algebra.subset_adjoin ⟨i, rfl⟩)]
      exact hB i
    obtain ⟨γ, hγ, h_step_hyp_8848⟩ := h_step_hyp_41634 _ hψ
    rw [hres] at hγ h_step_hyp_8848
    rw [(h_step_hyp_34172 x hxV).1]
    refine ⟨γ, hγ, ?_⟩
    show e (Φ γ (x.suppCoeffDef (A.z b))) = x
    rw [h_step_hyp_8848, huniq x hxV]

theorem norm_exists_lem_114 : IsCoreArithmeticEqPred2284 := by
  intro connected _ space inverse finite extend projection k K _ _ _ _ n d c y A R U _ _ _ matrix_linear_prop_lem_1252 convex_measure_eq_zero_lem_160 core_arithmetic_eq_lem_5708
  have hbound : ∀ i, ∃ C : ℝ, ∀ φ : PolynomialRingsNs1702 R, ‖φ.val (A.w i)‖ ^ 2 ≤ C * matrixNormSumDef (φ.suppCoeffDef A.σ) := fun i =>
    core_arithmetic_eq_lem_5708.polynomial_rings_prop_of_finrank_lem (Fin A.N) A.σ (A.w i) (fun b' => convex_measure_eq_zero_lem_160.1 (A.s b')) (convex_measure_eq_zero_lem_160.1 i) (A.dom i).2
  choose C hC using hbound
  choose V N T hV h_step_hyp_58940 h_step_hyp_54034 hΔ hcov using fun b =>
    polynomial_rings_exists_lem_786 connected space inverse finite extend projection A R U matrix_linear_prop_lem_1252 convex_measure_eq_zero_lem_160 core_arithmetic_eq_lem_5708 b
      (Real.sqrt ((∑ i, |C i|) * A.N))
  classical
  let ι := {p : Σ b, Fin (N b) // ∃ ζ ∈ (T p.1 p.2).matrix_linear_prop_of_mvpoly_poly_lem_2, (T p.1 p.2).ι ζ ∈ U.Ω}
  let f := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun γ => (f.symm γ).1.1, fun γ => T (f.symm γ).1.1 (f.symm γ).1.2,
    ⟨fun γ => (h_step_hyp_58940 _ _ (f.symm γ).2).1, ?_⟩, fun γ => (h_step_hyp_58940 _ _ (f.symm γ).2).2⟩
  intro x hx core_arithmetic_eq_lem_7230
  have hxV : ∀ b, x ∈ (V b).Ω := by
    intro b
    obtain ⟨γ, hγ⟩ := h_step_hyp_54034 b
    have h := core_arithmetic_eq_lem_7230 (f ⟨⟨b, γ⟩, hγ⟩)
    rw [hV, Equiv.symm_apply_apply] at h
    exact h
  have : Nonempty (Fin A.N) := by
    obtain ⟨b, -⟩ := matrix_linear_prop_lem_1252.1 ⊤ fun _ => trivial
    exact ⟨b⟩
  obtain ⟨b, -, hb⟩ :=
    Finset.exists_max_image Finset.univ (fun b => ‖x.val (A.σ b)‖) Finset.univ_nonempty
  have h_step_hyp_18358 : A.σ b ∈ R := convex_measure_eq_zero_lem_160.1 (A.s b)
  have h_step_hyp_22660 : A.σ b ≠ 0 := A.ne b
  have hσ : x.val (A.σ b) ≠ 0 := by
    intro h0
    have h1 := polynomial_rings_eq_lem_716 x h_step_hyp_18358 (convex_measure_eq_zero_lem_160.2.2 b).1
    rw [mul_inv_cancel₀ h_step_hyp_22660, tensor_liouville_eq_zero_lem_2, h0, zero_mul] at h1
    exact one_ne_zero h1
  have hs : 0 < ‖x.val (A.σ b)‖ := norm_pos_iff.2 hσ
  have h_eq_hyp_4880 : ∀ i, ‖x.val (A.w i / A.σ b)‖ ≤ Real.sqrt ((∑ i, |C i|) * A.N) := by
    intro i
    have hmul : x.val (A.w i / A.σ b) * x.val (A.σ b) = x.val (A.w i) := by
      have h_step_hyp_28538 : A.w i / A.σ b ∈ R := by
        rw [div_eq_mul_inv]
        exact R.mul_mem (convex_measure_eq_zero_lem_160.1 i) (convex_measure_eq_zero_lem_160.2.2 b).1
      rw [← polynomial_rings_eq_lem_716 x h_step_hyp_28538 h_step_hyp_18358,
        div_mul_cancel₀ _ h_step_hyp_22660]
    have h_step_hyp_41780 : matrixNormSumDef (x.suppCoeffDef A.σ) ≤ A.N * ‖x.val (A.σ b)‖ ^ 2 := by
      calc matrixNormSumDef (x.suppCoeffDef A.σ) = ∑ b', ‖x.val (A.σ b')‖ ^ 2 := rfl
        _ ≤ ∑ _b' : Fin A.N, ‖x.val (A.σ b)‖ ^ 2 :=
          Finset.sum_le_sum fun b' _ => pow_le_pow_left₀ (norm_nonneg _) (hb b' (Finset.mem_univ _)) 2
        _ = A.N * ‖x.val (A.σ b)‖ ^ 2 := by simp
    have h_step_hyp_44032 : |C i| ≤ ∑ j, |C j| := Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)
    have hwi : ‖x.val (A.w i)‖ ^ 2 ≤ (∑ j, |C j|) * A.N * ‖x.val (A.σ b)‖ ^ 2 :=
      calc ‖x.val (A.w i)‖ ^ 2 ≤ C i * matrixNormSumDef (x.suppCoeffDef A.σ) := hC i x
        _ ≤ |C i| * matrixNormSumDef (x.suppCoeffDef A.σ) := mul_le_mul_of_nonneg_right (le_abs_self _) (by unfold matrixNormSumDef; positivity)
        _ ≤ |C i| * (A.N * ‖x.val (A.σ b)‖ ^ 2) := mul_le_mul_of_nonneg_left h_step_hyp_41780 (abs_nonneg _)
        _ ≤ (∑ j, |C j|) * (A.N * ‖x.val (A.σ b)‖ ^ 2) := mul_le_mul_of_nonneg_right h_step_hyp_44032 (by positivity)
        _ = (∑ j, |C j|) * A.N * ‖x.val (A.σ b)‖ ^ 2 := by ring
    apply Real.le_sqrt_of_sq_le
    rw [← hmul, norm_mul, mul_pow] at hwi
    exact le_of_mul_le_mul_right hwi (by positivity)
  obtain ⟨γ, h_step_hyp_3590, h_eq_hyp_414⟩ := hcov b x hx (hxV b) h_eq_hyp_4880
  have hk : ∃ ζ ∈ (T b γ).matrix_linear_prop_of_mvpoly_poly_lem_2, (T b γ).ι ζ ∈ U.Ω := by
    refine ⟨(V b).p x, ⟨ball_subset_ball ?_ h_step_hyp_3590, ?_⟩, by rw [h_eq_hyp_414]; exact hx⟩
    · linarith [pos_of_mem_ball h_step_hyp_3590]
    · rw [hV]
      exact hΔ b x (hxV b)
  let p : ι := ⟨⟨b, γ⟩, hk⟩
  refine ⟨f p, ?_⟩
  show (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).V.p x ∈
      ball (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).c (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).r ∧
    (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).ι ((T (f.symm (f p)).1.1 (f.symm (f p)).1.2).V.p x) = x
  rw [Equiv.symm_apply_apply, hV]
  exact ⟨h_step_hyp_3590, h_eq_hyp_414⟩

end Arithmetic2.MilnorWood.MatrixLinearNs110
