import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEqPart3
import Proofs.PolynomialRings.PolynomialRingsNs2028MvpolyPolyNorm
import Proofs.PolynomialRings.PolynomialRingsNs1278PolynomialRingsNs1056Part2

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic2.MilnorWood.MatrixLinearNs110
open Hyperbolic (Space2 matrixNormSumDef CombinatoricsGraphNs30 LinearRecurrenceNs140 abelianHeightsDef_36 mvpolyPolyDef_778 mvpolyPolyMvpolyDef_172)

variable {n : ℕ}

private theorem abs_mem_lem_222 (Z : CombinatoricsGraphNs30 n) (h_poly_hyp_58 : Space2 n) :
    {p : Space2 n × ℂ | p.1 = h_poly_hyp_58 ∧ abelianHeightsDef_36 Z.eqn p = 0}.Finite := by
  refine ((Polynomial.finite_setOfPred_isRoot ((Z.monic.map (MvPolynomial.eval h_poly_hyp_58)).ne_zero)).image
    fun s => (h_poly_hyp_58, s)).subset ?_
  rintro ⟨ξ, s⟩ ⟨rfl, hs⟩
  refine ⟨s, ?_, rfl⟩
  simpa [Polynomial.IsRoot, Polynomial.eval_map, abelianHeightsDef_36] using hs

private theorem polynomial_rings_prop_of_cont_lem_4 {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {g : E → X}
    (hg : Continuous g) (h : ∀ x : E, ∃ B : Set X, IsOpen B ∧ g x ∈ B ∧ ∃ σ : X → E, ContinuousOn σ B ∧
      (∀ y ∈ B, g (σ y) = y) ∧ ∀ᶠ x' in 𝓝 x, σ (g x') = x') : IsLocalHomeomorph g := by
  refine IsLocalHomeomorph.mk g fun x => ?_
  obtain ⟨B, hB, hxB, σ, h_cont_hyp_160, h_step_hyp_31686, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h x
  obtain ⟨V, h_scheme_hyp_2, hV, hxV⟩ := mem_nhds_iff.1 matrix_linear_eq_of_mvpoly_poly_lem_12
  let e : OpenPartialHomeomorph E X :=
    { toFun := g
      invFun := σ
      source := V ∩ g ⁻¹' B
      target := B ∩ σ ⁻¹' V
      map_source' := fun x' hx' => ⟨hx'.2, by
        show σ (g x') ∈ V
        rw [show σ (g x') = x' from h_scheme_hyp_2 hx'.1]; exact hx'.1⟩
      map_target' := fun y hy => ⟨hy.2, by
        show g (σ y) ∈ B
        rw [h_step_hyp_31686 y hy.1]; exact hy.1⟩
      left_inv' := fun x' hx' => h_scheme_hyp_2 hx'.1
      right_inv' := fun y hy => h_step_hyp_31686 y hy.1
      open_source := hV.inter (hB.preimage hg)
      open_target := h_cont_hyp_160.isOpen_inter_preimage hB hV
      continuousOn_toFun := hg.continuousOn
      continuousOn_invFun := h_cont_hyp_160.mono inter_subset_left }
  exact ⟨e, ⟨hxV, hxB⟩, fun _ _ => rfl⟩

private theorem separable_abs_eq_lem (hS : LinearRecurrenceNs140) (Z : CombinatoricsGraphNs30 n) :
    IsCoveringMapOn (fun q : Z.matrix_linear_nonempty_lem_12 => q.1.1) {ξ | MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600 ≠ 0} := by
  set S : Set (Space2 n) := {ξ | MvPolynomial.eval ξ Z.matrix_linear_eq_lem_10600 ≠ 0}
  have hSo : IsOpen S := isOpen_ne_fun (MvPolynomial.continuous_eval Z.matrix_linear_eq_lem_10600) continuous_const
  have hcont : Continuous (abelianHeightsDef_36 Z.eqn) := (Hyperbolic.PolynomialRingsNs1278.diff_eq_of_mvpoly_poly_lem_2 Z.eqn).continuous
  refine IsCoveringMapOn.of_isCoveringMap_subtype hSo (fun q => q.2.2) ?_
  set g : Z.matrix_linear_nonempty_lem_12 → S := fun q => ⟨q.1.1, q.2.2⟩
  have matrix_linear_mem_lem_2216 : Continuous g := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hclosed : IsClosedMap g := by
    refine (isProperMap_iff_isCompact_preimage.2 ⟨matrix_linear_mem_lem_2216, fun K hK => ?_⟩).isClosedMap
    have hK' : IsCompact (Subtype.val '' K : Set (Space2 n)) := hK.image continuous_subtype_val
    obtain ⟨ArtinGaloisNs842, MatrixLinearRingNs4, h_mem_hyp_258, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := Hyperbolic.PolynomialRingsNs1278.mvpoly_poly_norm_eq_zero_lem_2 Z.eqn Z.monic
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hK'.isBounded
    have himage : Subtype.val '' (g ⁻¹' K) = {p : Space2 n × ℂ | p.1 ∈ Subtype.val '' K ∧ abelianHeightsDef_36 Z.eqn p = 0} := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨g q, hq, rfl⟩, q.2.1⟩
      · rintro ⟨⟨y, hy, hyp⟩, hp⟩
        have hmem : p ∈ Z.matrix_linear_nonempty_lem_12 := ⟨hp, by rw [← hyp]; exact y.2⟩
        refine ⟨⟨p, hmem⟩, ?_, rfl⟩
        have : g ⟨p, hmem⟩ = y := Subtype.ext hyp.symm
        show g ⟨p, hmem⟩ ∈ K
        rw [this]; exact hy
    rw [Subtype.isCompact_iff, himage]
    refine Metric.isCompact_of_isClosed_isBounded
      ((hK'.isClosed.preimage continuous_fst).inter (isClosed_eq hcont continuous_const)) ?_
    refine (hK'.isBounded.prod (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := ArtinGaloisNs842 * (1 + M) ^ MatrixLinearRingNs4))).subset ?_
    rintro p ⟨hp1, hp2⟩
    refine ⟨hp1, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (witt_subspace_prop_of_mvpoly_poly_lem_138 p.1 p.2 hp2).trans ?_
    have := hM p.1 hp1
    gcongr
  have hfin : ∀ y ∈ (univ : Set S), (g ⁻¹' {y}).Finite := by
    intro y _
    refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
    refine (abs_mem_lem_222 Z y.1).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨congrArg Subtype.val hq, q.2.1⟩
  have hloc : IsLocalHomeomorph g := by
    classical
    refine polynomial_rings_prop_of_cont_lem_4 matrix_linear_mem_lem_2216 fun q => ?_
    obtain ⟨a, ha⟩ := ((hS n 0 0 Z Fin.elim0).2.2).exists
    obtain ⟨-, -, t, h_exists_hyp_148, polynomial_rings_le_lem_1402, -⟩ := ha q.1 q.2
    set r := Z.abelian_heights_eq_lem_3072 a q.1.1
    have h_step_hyp_41780 : 0 ≤ matrixNormSumDef q.1.1 := Finset.sum_nonneg fun _ _ => by positivity
    have hr0 : 0 < r := pow_pos (div_pos (norm_pos_iff.2 q.2.2) (pow_pos (by linarith) _)) _
    have huniq := (hS n 0 0 Z Fin.elim0).2.1 q.1 q.2 _ t h_exists_hyp_148 (mem_ball_self hr0) polynomial_rings_le_lem_1402
    let σ : S → Z.matrix_linear_nonempty_lem_12 := fun y => if h : y.1 ∈ ball q.1.1 r then ⟨(y.1, t y.1), h_exists_hyp_148.2.2 y.1 h⟩ else q
    refine ⟨Subtype.val ⁻¹' ball q.1.1 r, isOpen_ball.preimage continuous_subtype_val, mem_ball_self hr0, σ,
      ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : (Subtype.val ⁻¹' ball q.1.1 r).domRestrict σ =
          fun y => ⟨(y.1.1, t y.1.1), h_exists_hyp_148.2.2 y.1.1 y.2⟩ := by
        funext y
        have hy : dist y.1.1 q.1.1 < r := y.2
        simp [σ, Set.domRestrict, hy]
      rw [heq]
      exact ((continuous_subtype_val.comp continuous_subtype_val).prodMk
        (h_exists_hyp_148.2.1.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2)).subtype_mk _
    · intro y hy
      apply Subtype.ext
      have hy' : dist y.1 q.1.1 < r := hy
      simp [σ, g, hy']
    · rw [nhdsWithin_eq_map_subtype_coe q.2, Filter.eventually_map] at huniq
      filter_upwards [huniq, (isOpen_ball.preimage (continuous_fst.comp continuous_subtype_val)).mem_nhds
        (show q.1.1 ∈ ball q.1.1 r from mem_ball_self hr0)] with q' h1 h2
      apply Subtype.ext
      simp only [σ, g, show q'.1.1 ∈ ball q.1.1 r from h2, dite_true]
      exact Prod.ext rfl h1
  refine isCoveringMap_iff_isCoveringMapOn_univ.2
    (hclosed.isCoveringMapOn_of_isLocalHomeomorphOn hfin ?_)
  simpa using hloc.isLocalHomeomorphOn

private theorem diff_on_diff_prop_of_cont_lem (hS : LinearRecurrenceNs140) (Z : CombinatoricsGraphNs30 n) {O : Set (Space2 n)} {τ : Space2 n → ℂ}
    (hO : IsOpen O) (hτ : ContinuousOn τ O) (hmem : ∀ ζ ∈ O, (ζ, τ ζ) ∈ Z.matrix_linear_nonempty_lem_12) : DifferentiableOn ℂ τ O := by
  intro h_step_hyp_11688 h_norm_hyp_150
  obtain ⟨-, hloc, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hS n 0 0 Z Fin.elim0
  obtain ⟨a, ha⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12.exists
  obtain ⟨-, -, t', ht', h_ne_zero_hyp_1562, -⟩ := ha (h_step_hyp_11688, τ h_step_hyp_11688) (hmem h_step_hyp_11688 h_norm_hyp_150)
  have h_step_hyp_41780 : 0 ≤ matrixNormSumDef h_step_hyp_11688 := Finset.sum_nonneg fun _ _ => by positivity
  have hr : 0 < Z.abelian_heights_eq_lem_3072 a h_step_hyp_11688 :=
    pow_pos (div_pos (norm_pos_iff.2 (hmem h_step_hyp_11688 h_norm_hyp_150).2) (pow_pos (by linarith) _)) _
  have h_step_hyp_32146 := hloc (h_step_hyp_11688, τ h_step_hyp_11688) (hmem h_step_hyp_11688 h_norm_hyp_150) _ t' ht' (mem_ball_self hr) h_ne_zero_hyp_1562
  have htend : Tendsto (fun ζ => (ζ, τ ζ)) (𝓝 h_step_hyp_11688) (𝓝[Z.matrix_linear_nonempty_lem_12] (h_step_hyp_11688, τ h_step_hyp_11688)) :=
    tendsto_nhdsWithin_iff.2 ⟨continuousAt_id.prodMk (hτ.continuousAt (hO.mem_nhds h_norm_hyp_150)),
      Filter.mem_of_superset (hO.mem_nhds h_norm_hyp_150) fun ζ hζ => hmem ζ hζ⟩
  have heq : τ =ᶠ[𝓝 h_step_hyp_11688] t' := (htend.eventually h_step_hyp_32146).mono fun _ h => h.symm
  have hd : DifferentiableAt ℂ t' h_step_hyp_11688 :=
    (ht'.2.1 h_step_hyp_11688 (mem_ball_self hr)).differentiableAt (ball_mem_nhds _ hr)
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

private theorem norm_le_lem_1024 (x : Space2 n) (i : Fin n) : ‖x i‖ ≤ 1 + matrixNormSumDef x := by
  have h : ‖x i‖ ^ 2 ≤ matrixNormSumDef x := by
    unfold matrixNormSumDef
    exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg (x i)]

private theorem norm_le_lem_32 (x : Space2 n) : ‖x‖ ≤ 1 + matrixNormSumDef x :=
  (pi_norm_le_iff_of_nonneg (by unfold matrixNormSumDef; positivity)).2 fun i => norm_le_lem_1024 x i

private theorem mvpoly_poly_supp_le_lem_88 (D : MvPolynomial (Fin n) ℂ) (x : Space2 n) :
    ‖MvPolynomial.eval x D‖ ≤ (∑ d ∈ D.support, ‖D.coeff d‖) * (1 + matrixNormSumDef x) ^ D.totalDegree := by
  have hm : 1 ≤ 1 + matrixNormSumDef x := by unfold matrixNormSumDef; linarith [show 0 ≤ ∑ i, ‖x i‖ ^ 2 by positivity]
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i ∈ d.support, ‖x i ^ d i‖ ≤ ∏ i ∈ d.support, (1 + matrixNormSumDef x) ^ d i := by
        refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_lem_1024 x i) _
    _ = (1 + matrixNormSumDef x) ^ (d.sum fun _ e => e) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + matrixNormSumDef x) ^ D.totalDegree := pow_le_pow_right₀ hm (MvPolynomial.le_totalDegree hd)

private theorem mvpoly_poly_tot_deg_le_lem_226 (Z : CombinatoricsGraphNs30 n) (S : Polynomial (MvPolynomial (Fin n) ℂ)) (e : ℕ) :
    ∃ (a : ℕ) (C : ℝ), ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ∀ v : ℂ, MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600 ^ e * v = abelianHeightsDef_36 S p →
      ‖MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600‖ ^ a * ‖v‖ ≤ C * (1 + matrixNormSumDef p.1) ^ (a * (Z.matrix_linear_eq_lem_10600.totalDegree + 1)) := by
  obtain ⟨C₁, k, hC₁⟩ := Hyperbolic.ConvexMeasureNs1032.PolynomialRingsNs1950.PolynomialRingsNs2028.mvpoly_poly_norm_exists_lem_10 S
  obtain ⟨C₂, D₂, hC₂, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := Hyperbolic.PolynomialRingsNs1278.mvpoly_poly_norm_eq_zero_lem_2 Z.eqn Z.monic
  set c := ∑ d ∈ Z.matrix_linear_eq_lem_10600.support, ‖Z.matrix_linear_eq_lem_10600.coeff d‖
  set T := Z.matrix_linear_eq_lem_10600.totalDegree
  set N := k + k * D₂
  set B := max C₁ 0 * (1 + C₂) ^ k * 2 ^ N
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨e + N, c ^ N * B, fun p hp v core_arithmetic_eq_lem_15176 => ?_⟩
  set x := p.1
  set m := 1 + matrixNormSumDef x
  have hm : 1 ≤ m := by
    simp only [m, matrixNormSumDef]; linarith [show 0 ≤ ∑ i, ‖x i‖ ^ 2 by positivity]
  have val_fld_5668 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hL : 1 + ‖x‖ ≤ 2 * m := by linarith [norm_le_lem_32 x]
  have hs : ‖p.2‖ ≤ C₂ * (1 + ‖x‖) ^ D₂ := witt_subspace_prop_of_mvpoly_poly_lem_138 x p.2 hp.1
  have hs' : 1 + ‖p.2‖ ≤ (1 + C₂) * (1 + ‖x‖) ^ D₂ := by
    have : 1 ≤ (1 + ‖x‖) ^ D₂ := one_le_pow₀ val_fld_5668
    nlinarith
  have hSp : ‖abelianHeightsDef_36 S p‖ ≤ B * m ^ N := by
    have h1 : ‖abelianHeightsDef_36 S p‖ ≤ max C₁ 0 * (1 + ‖x‖) ^ k * (1 + ‖p.2‖) ^ k :=
      (hC₁ x p.2).trans (by gcongr; exact le_max_left _ _)
    calc ‖abelianHeightsDef_36 S p‖ ≤ max C₁ 0 * (1 + ‖x‖) ^ k * ((1 + C₂) * (1 + ‖x‖) ^ D₂) ^ k := by
          refine h1.trans ?_
          gcongr
      _ = max C₁ 0 * (1 + C₂) ^ k * (1 + ‖x‖) ^ N := by
          simp only [N, mul_pow, ← pow_mul, pow_add, mul_comm D₂ k]; ring_nf
      _ ≤ max C₁ 0 * (1 + C₂) ^ k * (2 * m) ^ N := by gcongr
      _ = B * m ^ N := by simp only [B]; ring_nf
  have hB : 0 ≤ B := by positivity
  have hΔ : ‖MvPolynomial.eval x Z.matrix_linear_eq_lem_10600‖ ≤ c * m ^ T := mvpoly_poly_supp_le_lem_88 Z.matrix_linear_eq_lem_10600 x
  have hv' : ‖MvPolynomial.eval x Z.matrix_linear_eq_lem_10600‖ ^ e * ‖v‖ = ‖abelianHeightsDef_36 S p‖ := by
    rw [← norm_pow, ← norm_mul, core_arithmetic_eq_lem_15176]
  calc ‖MvPolynomial.eval x Z.matrix_linear_eq_lem_10600‖ ^ (e + N) * ‖v‖
        = ‖MvPolynomial.eval x Z.matrix_linear_eq_lem_10600‖ ^ N * (‖MvPolynomial.eval x Z.matrix_linear_eq_lem_10600‖ ^ e * ‖v‖) := by ring_nf
    _ ≤ (c * m ^ T) ^ N * (B * m ^ N) := by
        rw [hv']
        gcongr
    _ = c ^ N * B * m ^ (T * N + N) := by ring_nf
    _ ≤ c ^ N * B * m ^ ((e + N) * (T + 1)) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by nlinarith)) (by positivity)

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

private theorem artin_galois_mem_lem_24 {R : Subalgebra k K} (φ : PolynomialRingsNs1702 R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x * y) = φ.val x * φ.val y := by
  simp only [PolynomialRingsNs1702.val, hx, hy, R.mul_mem hx hy, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨x, hx⟩ ⟨y, hy⟩

private theorem artin_galois_eq_zero_lem_8 {R : Subalgebra k K} (φ : PolynomialRingsNs1702 R) {x : K} (hx : x ∈ R) (m : ℕ) :
    φ.val (x ^ m) = φ.val x ^ m := by
  induction m with
  | zero =>
    simp only [PolynomialRingsNs1702.val, pow_zero, R.one_mem, ↓reduceDIte]
    exact map_one (show R →ₐ[k] ℂ from φ)
  | succ m ih => rw [pow_succ, artin_galois_mem_lem_24 φ (R.pow_mem hx m) hx, ih, pow_succ]

theorem polynomial_rings_eq_lem_6970 : IsCoreArithmeticEqPred2636 := by
  intro hS hP k K _ _ _ _ n ξ t Δ Z IsConvexMeasureExistsPred82
  obtain ⟨h_eq_hyp_2418, hrange, -, zmodDef_48, matrix_linear_eq_of_mvpoly_poly_lem_444⟩ := hP k K n ξ t Δ Z IsConvexMeasureExistsPred82
  have hdisc : Z.matrix_linear_eq_lem_10600 = MvPolynomial.map (algebraMap k ℂ) Δ := IsConvexMeasureExistsPred82.1
  have h_mem_hyp_2430 : ∀ φ : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ), (φ.suppCoeffDef ξ, φ.val t) ∈ Z.matrix_linear_nonempty_lem_12 := fun φ => hrange ▸ ⟨φ, rfl⟩
  have h_ne_zero_hyp_1774 : MvPolynomial.aeval ξ Δ ∈ mvpolyPolyMvpolyDef_406 ξ t Δ := by
    simpa [mvpolyPolyDef_778] using (zmodDef_48 (Polynomial.C Δ)).1
  have hD : ∀ φ : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ), φ.val (MvPolynomial.aeval ξ Δ) = MvPolynomial.eval (φ.suppCoeffDef ξ) Z.matrix_linear_eq_lem_10600 := by
    intro φ
    have := (zmodDef_48 (Polynomial.C Δ)).2 φ
    simpa [mvpolyPolyDef_778, mvpolyPolyMvpolyDef_172, abelianHeightsDef_36, hdisc] using this
  let H : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ) ≃ₜ Z.matrix_linear_nonempty_lem_12 := h_eq_hyp_2418.toHomeomorph.trans (Homeomorph.setCongr hrange)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show MvPolynomial.map (algebraMap k ℂ) Δ ≠ 0
    rw [← hdisc]
    exact Z.matrix_linear_ne_zero_lem_192
  · intro φ _
    show MvPolynomial.eval (φ.suppCoeffDef ξ) (MvPolynomial.map (algebraMap k ℂ) Δ) ≠ 0
    rw [← hdisc]
    exact (h_mem_hyp_2430 φ).2
  · have h := (separable_abs_eq_lem hS Z).comp_homeomorph ((Homeomorph.Set.univ _).trans H)
    rw [hdisc] at h
    exact h
  · intro h_poly_hyp_58
    refine Set.Finite.of_finite_image (f := fun φ : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ) => (φ.suppCoeffDef ξ, φ.val t)) ?_
      (h_eq_hyp_2418.injective.injOn)
    refine (abs_mem_lem_222 Z h_poly_hyp_58).subset ?_
    rintro _ ⟨φ, ⟨-, hφ⟩, rfl⟩
    exact ⟨hφ, (h_mem_hyp_2430 φ).1⟩
  · obtain ⟨p, hp⟩ := (hS n 0 0 Z Fin.elim0).1
    rw [← hrange] at hp
    obtain ⟨φ, -⟩ := hp
    exact ⟨φ⟩
  · intro s hs
    obtain ⟨m, S, hS'⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_444 s hs).exists
    have h_step_hyp_864 : ∀ φ : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ),
        MvPolynomial.eval (φ.suppCoeffDef ξ) Z.matrix_linear_eq_lem_10600 ^ m * φ.val s = abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 S) (φ.suppCoeffDef ξ, φ.val t) := by
      intro φ
      rw [← (zmodDef_48 S).2 φ, hS', artin_galois_mem_lem_24 φ (Subalgebra.pow_mem _ h_ne_zero_hyp_1774 m) hs, artin_galois_eq_zero_lem_8 φ h_ne_zero_hyp_1774, hD]
    refine ⟨?_, ?_⟩
    · intro O σ hσ
      obtain ⟨hO, h_cont_hyp_160, h_mem_hyp_918⟩ := hσ
      have abelianHeightsDef_556 : ∀ ζ ∈ O, (σ ζ).suppCoeffDef ξ = ζ := fun ζ hζ => (h_mem_hyp_918 ζ hζ).2
      have hcont : Continuous fun φ : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ) => φ.val t :=
        continuous_snd.comp h_eq_hyp_2418.continuous
      have hτ : DifferentiableOn ℂ (fun ζ => (σ ζ).val t) O := by
        refine diff_on_diff_prop_of_cont_lem hS Z hO (hcont.comp_continuousOn h_cont_hyp_160) fun ζ hζ => ?_
        simpa [abelianHeightsDef_556 ζ hζ] using h_mem_hyp_2430 (σ ζ)
      intro ζ hζ
      have h_step_hyp_54396 : MvPolynomial.eval ζ Z.matrix_linear_eq_lem_10600 ≠ 0 := by simpa [abelianHeightsDef_556 ζ hζ] using (h_mem_hyp_2430 (σ ζ)).2
      have h1 : DifferentiableAt ℂ (fun ζ' => abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 S) (ζ', (σ ζ').val t)) ζ :=
        Hyperbolic.ConvexMeasureNs1032.PolynomialRingsNs1950.PolynomialRingsNs2028.mvpoly_poly_diff_eq_lem_8 (mvpolyPolyMvpolyDef_172 S)
          ((hτ ζ hζ).differentiableAt (hO.mem_nhds hζ))
      have h2 : DifferentiableAt ℂ (fun ζ' => MvPolynomial.eval ζ' Z.matrix_linear_eq_lem_10600 ^ m) ζ :=
        (Hyperbolic.ConvexMeasureNs1032.PolynomialRingsNs1950.PolynomialRingsNs2028.mvpoly_poly_eq_lem_712 Z.matrix_linear_eq_lem_10600 ζ).pow m
      have coeff_ne_zero_of_val_lem : (fun ζ' => MvPolynomial.eval ζ' Z.matrix_linear_eq_lem_10600 ^ m) ζ ≠ 0 := pow_ne_zero m h_step_hyp_54396
      have hf : DifferentiableAt ℂ (fun ζ' => abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 S) (ζ', (σ ζ').val t) *
          (MvPolynomial.eval ζ' Z.matrix_linear_eq_lem_10600 ^ m)⁻¹) ζ := h1.mul (h2.inv coeff_ne_zero_of_val_lem)
      refine (hf.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hO.mem_nhds hζ] with ζ' hζ'
      have h := h_step_hyp_864 (σ ζ')
      rw [abelianHeightsDef_556 ζ' hζ'] at h
      have h_step_hyp_55418 : MvPolynomial.eval ζ' Z.matrix_linear_eq_lem_10600 ≠ 0 := by simpa [abelianHeightsDef_556 ζ' hζ'] using (h_mem_hyp_2430 (σ ζ')).2
      simp only [Function.comp_apply]
      rw [← div_eq_mul_inv, eq_div_iff (pow_ne_zero m h_step_hyp_55418), mul_comm, h]
    · obtain ⟨a, C, hC⟩ := mvpoly_poly_tot_deg_le_lem_226 Z (mvpolyPolyMvpolyDef_172 S) m
      refine ⟨a, C, fun φ _ => ?_⟩
      have := hC _ (h_mem_hyp_2430 φ) (φ.val s) (h_step_hyp_864 φ)
      rw [hdisc] at this
      exact this

end Arithmetic2.MilnorWood.MatrixLinearNs110
