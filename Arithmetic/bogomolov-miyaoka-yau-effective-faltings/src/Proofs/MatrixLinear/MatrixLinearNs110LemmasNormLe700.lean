import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEqPart3

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.MatrixLinearNs110
open Hyperbolic

section Lemmas

variable {n : ℕ}

private lemma norm_le_lem_700 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma norm_eq_lem_12 {ι : Type} [Fintype ι] (d : ℂ) (v : ι → ℂ) :
    matrixNormSumDef (fun i => d * v i) = ‖d‖ ^ 2 * matrixNormSumDef v := by
  simp only [matrixNormSumDef, norm_mul, mul_pow, Finset.mul_sum]

private lemma mvpoly_poly_eq_lem_712 (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ζ : Space2 n => MvPolynomial.eval ζ P := fun ζ =>
  ((AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (Space2 n)) P) ζ
    (mem_univ _)).differentiableAt

private lemma mvpoly_poly_lin_indep_exists_lem_2 (k : Type) [Field k] [Algebra k ℂ]
    (S : Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (N : ℕ) (c : Fin N → ℂ) (F : Fin N → Polynomial (MvPolynomial (Fin n) k)), LinearIndependent k c ∧
      S = ∑ i, Polynomial.C (MvPolynomial.C (c i)) * mvpolyPolyMvpolyDef_172 (F i) := by
  classical
  set T : Finset ℂ := S.support.biUnion fun r => (S.coeff r).support.image fun m => (S.coeff r).coeff m
  set V : Submodule k ℂ := Submodule.span k (T : Set ℂ)
  set b := Module.finBasis k V
  set co : ℂ → Fin (Module.finrank k V) → k := fun z i => if hz : z ∈ V then b.repr ⟨z, hz⟩ i else 0
  have matrix_linear_eq_lem_10524 : ∀ z ∈ V, ∑ i, (b i : ℂ) * algebraMap k ℂ (co z i) = z := by
    intro z hz
    have h2 := congrArg Subtype.val (b.sum_repr ⟨z, hz⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    conv_rhs => rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [co, hz, ↓reduceDIte]
    rw [Algebra.smul_def, mul_comm]
  let W : AddSubmonoid (Polynomial (MvPolynomial (Fin n) ℂ)) :=
    { carrier := {P | ∃ F : Fin (Module.finrank k V) → Polynomial (MvPolynomial (Fin n) k),
        P = ∑ i, Polynomial.C (MvPolynomial.C (b i : ℂ)) * mvpolyPolyMvpolyDef_172 (F i)}
      add_mem' := by
        rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩
        exact ⟨F + G, by simp [mvpolyPolyMvpolyDef_172, Polynomial.map_add, mul_add, Finset.sum_add_distrib]⟩
      zero_mem' := ⟨0, by simp [mvpolyPolyMvpolyDef_172]⟩ }
  have hmono : ∀ (r : ℕ) (v : Fin n →₀ ℕ) (z : ℂ), z ∈ V →
      Polynomial.monomial r (MvPolynomial.monomial v z) ∈ W := by
    intro r v z hz
    refine ⟨fun i => Polynomial.monomial r (MvPolynomial.monomial v (co z i)), ?_⟩
    simp only [mvpolyPolyMvpolyDef_172, Polynomial.map_monomial, MvPolynomial.map_monomial, Polynomial.C_mul_monomial,
      MvPolynomial.C_mul_monomial]
    rw [← map_sum, ← map_sum, matrix_linear_eq_lem_10524 z hz]
  have hS : S ∈ W := by
    rw [S.as_sum_support]
    refine AddSubmonoid.sum_mem _ fun r hr => ?_
    rw [(S.coeff r).as_sum, map_sum]
    refine AddSubmonoid.sum_mem _ fun v core_arithmetic_eq_lem_15176 => hmono r v _ (Submodule.subset_span ?_)
    exact Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_image.2 ⟨v, core_arithmetic_eq_lem_15176, rfl⟩⟩
  obtain ⟨F, hF⟩ := hS
  exact ⟨Module.finrank k V, fun i => (b i : ℂ), F, b.linearIndependent.map' V.subtype V.ker_subtype, hF⟩

private lemma matrix_linear_eq_of_diff_on_diff_lem {X : Type} [TopologicalSpace X] [Nonempty X] (Z : CombinatoricsGraphNs30 n)
    (e : X → Space2 n × ℂ) (he : Topology.IsEmbedding e) (hrange : range e = Z.matrix_linear_nonempty_lem_12) {Ω : Set X}
    (h_step_hyp_61992 : IsClopen Ω) (H : X → ℂ)
    (hH : ∀ (O : Set (Space2 n)) (σ : Space2 n → X), IsOpen O → ContinuousOn σ O →
      (∀ ζ ∈ O, σ ζ ∈ Ω ∧ (e (σ ζ)).1 = ζ) → DifferentiableOn ℂ (H ∘ σ) O) :
    Z.IsDiffOnDiffEqPred fun p => Ω.indicator H (Function.invFun e p) := by
  intro U' t' ⟨hU', ht', h_step_hyp_22722⟩
  set σ : Space2 n → X := fun ζ => Function.invFun e (ζ, t' ζ) with hσ
  have h_mem_hyp_322 : ∀ ζ ∈ U', e (σ ζ) = (ζ, t' ζ) := fun ζ hζ =>
    Function.invFun_eq (show (ζ, t' ζ) ∈ range e from hrange ▸ h_step_hyp_22722 ζ hζ)
  have h_cont_hyp_160 : ContinuousOn σ U' :=
    he.isInducing.continuousOn_iff.2 ((continuousOn_id.prodMk ht'.continuousOn).congr fun ζ hζ => h_mem_hyp_322 ζ hζ)
  intro ζ hζ
  by_cases h_mem_hyp_904 : σ ζ ∈ Ω
  · have hO : IsOpen (U' ∩ σ ⁻¹' Ω) := h_cont_hyp_160.isOpen_inter_preimage hU' h_step_hyp_61992.isOpen
    have hd := hH _ σ hO (h_cont_hyp_160.mono inter_subset_left) fun ζ' h' => ⟨h'.2, by rw [h_mem_hyp_322 ζ' h'.1]⟩
    refine ((hd.differentiableAt (hO.mem_nhds ⟨hζ, h_mem_hyp_904⟩)).congr_of_eventuallyEq ?_).differentiableWithinAt
    exact Filter.eventually_of_mem (hO.mem_nhds ⟨hζ, h_mem_hyp_904⟩) fun ζ' h' => Set.indicator_of_mem (show σ ζ' ∈ Ω from h'.2) H
  · have hO : IsOpen (U' ∩ σ ⁻¹' Ωᶜ) := h_cont_hyp_160.isOpen_inter_preimage hU' h_step_hyp_61992.isClosed.isOpen_compl
    refine ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_).differentiableWithinAt
    exact Filter.eventually_of_mem (hO.mem_nhds ⟨hζ, h_mem_hyp_904⟩) fun ζ' h' => Set.indicator_of_notMem (show σ ζ' ∉ Ω from h'.2) H

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_834 (ξ : Fin n → K) (t : K) (A B : Polynomial (MvPolynomial (Fin n) k)) :
    mvpolyPolyDef_778 ξ t (A * B) = mvpolyPolyDef_778 ξ t A * mvpolyPolyDef_778 ξ t B := by
  simp only [mvpolyPolyDef_778, Polynomial.eval₂_mul]

private lemma poly_eq_of_mvpoly_lem_40 (ξ : Fin n → K) (t : K) (q : MvPolynomial (Fin n) k) :
    mvpolyPolyDef_778 ξ t (Polynomial.C q) = MvPolynomial.aeval ξ q := by
  simp only [mvpolyPolyDef_778, Polynomial.eval₂_C]; rfl

variable [Algebra k ℂ]

private lemma matrix_linear_eq_zero_lem_1702 {R : Subalgebra k K} (φ : PolynomialRingsNs1702 R) : φ.val (0 : K) = 0 := by
  unfold PolynomialRingsNs1702.val
  simp only [R.zero_mem, ↓reduceDIte]
  exact map_zero (show R →ₐ[k] ℂ from φ)

private lemma matrix_linear_eq_lem_1698 {R : Subalgebra k K} (φ : PolynomialRingsNs1702 R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x * y) = φ.val x * φ.val y := by
  unfold PolynomialRingsNs1702.val
  simp only [R.mul_mem hx hy, hx, hy, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨x, hx⟩ ⟨y, hy⟩

private lemma matrix_linear_eq_lem_4782 {R : Subalgebra k K} (φ : PolynomialRingsNs1702 R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) (m : ℕ) :
    φ.val (x ^ m * y) = φ.val x ^ m * φ.val y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, matrix_linear_eq_lem_1698 φ hx (R.mul_mem (R.pow_mem hx m) hy), ih, pow_succ', mul_assoc]

end Lemmas

theorem matrix_linear_eq_lem_650 : IsCoreArithmeticEqPred2844 := by
  intro abelian_heights_le_lem_190 artin_galois_ne_lem_98 points k K _ _ _ _ n ξ t Δ Z IsConvexMeasureExistsPred82 Ω h_step_hyp_61992 h absDef_164 coeff_ne_zero_of_val_lem
  obtain ⟨h_eq_hyp_2418, hrange, hΔ, zmodDef_48, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := points k K n ξ t Δ Z IsConvexMeasureExistsPred82
  obtain ⟨φ₀, h_step_hyp_22292, hφ₀⟩ := coeff_ne_zero_of_val_lem
  have : Nonempty (PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ)) := ⟨φ₀⟩
  set e : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ) → Space2 n × ℂ := fun φ => (φ.suppCoeffDef ξ, φ.val t) with h_step_hyp_55846
  have hinj : Function.Injective e := h_eq_hyp_2418.injective
  have hdisc : Z.matrix_linear_eq_lem_10600 = MvPolynomial.map (algebraMap k ℂ) Δ := IsConvexMeasureExistsPred82.1
  have h_mem_hyp_2430 : ∀ φ, e φ ∈ Z.matrix_linear_nonempty_lem_12 := fun φ => hrange ▸ mem_range_self φ
  have h_ne_zero_hyp_358 : ∀ φ, MvPolynomial.eval (e φ).1 Z.matrix_linear_eq_lem_10600 ≠ 0 := fun φ => (h_mem_hyp_2430 φ).2
  have h_ne_zero_hyp_1774 : MvPolynomial.aeval ξ Δ ∈ mvpolyPolyMvpolyDef_406 ξ t Δ := by
    simpa [poly_eq_of_mvpoly_lem_40] using (zmodDef_48 (Polynomial.C Δ)).1
  have hδ : ∀ φ : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ), φ.val (MvPolynomial.aeval ξ Δ) = MvPolynomial.eval (e φ).1 Z.matrix_linear_eq_lem_10600 := by
    intro φ
    have h1 := (zmodDef_48 (Polynomial.C Δ)).2 φ
    rw [poly_eq_of_mvpoly_lem_40] at h1
    rw [h1, hdisc]
    simp [abelianHeightsDef_36, mvpolyPolyMvpolyDef_172, e]
  obtain ⟨e₀, he₀⟩ := abelian_heights_le_lem_190 n Z
  obtain ⟨h_step_hyp_59684, a, C, hC⟩ := absDef_164
  set H₀ : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ) → ℂ := fun φ => MvPolynomial.eval (e φ).1 Z.matrix_linear_eq_lem_10600 ^ a * h φ with h_step_hyp_334
  set H : Space2 n × ℂ → ℂ := fun p => Ω.indicator H₀ (Function.invFun e p) with hH
  have h_mem_hyp_2294 : ∀ φ, H (e φ) = Ω.indicator H₀ φ := fun φ => by
    simp only [H, Function.leftInverse_invFun hinj φ]
  have h_step_hyp_27366 : Z.IsDiffOnDiffEqPred H := by
    refine matrix_linear_eq_of_diff_on_diff_lem Z e h_eq_hyp_2418 hrange h_step_hyp_61992 H₀ fun O σ hO hσ h_mem_hyp_918 => ?_
    have hs : DifferentiableOn ℂ (h ∘ σ) O :=
      h_step_hyp_59684 O σ ⟨hO, hσ, fun ζ hζ => ⟨(h_mem_hyp_918 ζ hζ).1, (h_mem_hyp_918 ζ hζ).2⟩⟩
    refine (((mvpoly_poly_eq_lem_712 Z.matrix_linear_eq_lem_10600).pow a).differentiableOn.mul hs).congr fun ζ hζ => ?_
    simp only [Function.comp_apply, H₀, (h_mem_hyp_918 ζ hζ).2]
    rfl
  have h_exists_hyp_206 : ∃ (B : ℝ) (b : ℕ), ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ‖H p‖ ≤ B * (1 + matrixNormSumDef p.1) ^ b := by
    refine ⟨max C 0, a * ((MvPolynomial.map (algebraMap k ℂ) Δ).totalDegree + 1), ?_⟩
    intro p hp
    rw [← hrange] at hp
    obtain ⟨φ, rfl⟩ := hp
    have hpos : 0 ≤ (1 + matrixNormSumDef (e φ).1) ^ (a * ((MvPolynomial.map (algebraMap k ℂ) Δ).totalDegree + 1)) := by
      have := norm_le_lem_700 (e φ).1
      positivity
    rw [h_mem_hyp_2294]
    by_cases hφ : φ ∈ Ω
    · rw [Set.indicator_of_mem hφ]
      have h1 := hC φ hφ
      simp only [H₀, norm_mul, norm_pow, hdisc]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos)
    · rw [Set.indicator_of_notMem hφ, norm_zero]
      exact mul_nonneg (le_max_right _ _) hpos
  obtain ⟨S, -, hS⟩ := he₀ H h_step_hyp_27366 h_exists_hyp_206
  obtain ⟨N, c, F, hc, h_mem_hyp_232⟩ := mvpoly_poly_lin_indep_exists_lem_2 k S
  have hsum : ∀ φ : PolynomialRingsNs1702 (mvpolyPolyMvpolyDef_406 ξ t Δ), ∑ i, c i * φ.val (mvpolyPolyDef_778 ξ t (F i)) =
      MvPolynomial.eval (e φ).1 Z.matrix_linear_eq_lem_10600 ^ e₀ * Ω.indicator H₀ φ := by
    intro φ
    have h1 := hS (e φ) (h_mem_hyp_2430 φ)
    rw [h_mem_hyp_2294] at h1
    rw [← h1, h_mem_hyp_232]
    simp only [abelianHeightsDef_36, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C, MvPolynomial.eval_C]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(zmodDef_48 (F i)).2 φ]
    rfl
  obtain ⟨i₀, hi₀⟩ : ∃ i, mvpolyPolyDef_778 ξ t (F i) ≠ 0 := by
    by_contra! core_arithmetic_eq_lem_7230
    have h1 := hsum φ₀
    have h_mem_hyp_1626 : φ₀ ∈ Ω := h_step_hyp_22292
    rw [Set.indicator_of_mem h_mem_hyp_1626, show H₀ φ₀ = MvPolynomial.eval (e φ₀).1 Z.matrix_linear_eq_lem_10600 ^ a * h φ₀ from rfl] at h1
    simp only [core_arithmetic_eq_lem_7230, matrix_linear_eq_zero_lem_1702, mul_zero, Finset.sum_const_zero] at h1
    exact mul_ne_zero (pow_ne_zero _ (h_ne_zero_hyp_358 φ₀)) (mul_ne_zero (pow_ne_zero _ (h_ne_zero_hyp_358 φ₀)) hφ₀) h1.symm
  refine ⟨mvpolyPolyDef_778 ξ t (F i₀) / MvPolynomial.aeval ξ Δ ^ (e₀ + a), div_ne_zero hi₀ (pow_ne_zero _ hΔ), ?_⟩
  intro ι _ _ g s B hg hs hB
  obtain ⟨m, ⟨WittSubspaceNs628, h_mem_hyp_4196⟩, hG⟩ := ((matrix_linear_eq_of_mvpoly_poly_lem_12 s hs).and (eventually_all.2 fun j => matrix_linear_eq_of_mvpoly_poly_lem_12 (g j) (hg j))).exists
  choose G hG using hG
  have h_step_hyp_31844 : ∀ i, mvpolyPolyDef_778 ξ t (F i * WittSubspaceNs628) = mvpolyPolyDef_778 ξ t (F i) * (MvPolynomial.aeval ξ Δ ^ m * s) := fun i => by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_834, h_mem_hyp_4196]
  have h_step_hyp_7080 : ∀ j, mvpolyPolyDef_778 ξ t (Polynomial.C (Δ ^ (e₀ + a)) * G j) =
      MvPolynomial.aeval ξ Δ ^ (e₀ + a + m) * g j := fun j => by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_834, poly_eq_of_mvpoly_lem_40, hG j, map_pow, pow_add _ (e₀ + a) m, mul_assoc]
  have hbound : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ‖∑ i, c i * abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 (F i * WittSubspaceNs628)) p‖ ^ 2 ≤
      max B 0 * matrixNormSumDef fun j => abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 (Polynomial.C (Δ ^ (e₀ + a)) * G j)) p := by
    intro p hp
    rw [← hrange] at hp
    obtain ⟨φ, rfl⟩ := hp
    have hL : ∑ i, c i * abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 (F i * WittSubspaceNs628)) (e φ) =
        MvPolynomial.eval (e φ).1 Z.matrix_linear_eq_lem_10600 ^ e₀ * Ω.indicator H₀ φ *
          (MvPolynomial.eval (e φ).1 Z.matrix_linear_eq_lem_10600 ^ m * φ.val s) := by
      rw [← hsum φ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (zmodDef_48 (F i * WittSubspaceNs628)).2 φ, h_step_hyp_31844, matrix_linear_eq_lem_1698 φ (zmodDef_48 (F i)).1 (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ h_ne_zero_hyp_1774 m) hs),
        matrix_linear_eq_lem_4782 φ h_ne_zero_hyp_1774 hs, hδ, mul_assoc]
    have hR : (fun j => abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 (Polynomial.C (Δ ^ (e₀ + a)) * G j)) (e φ)) =
        fun j => MvPolynomial.eval (e φ).1 Z.matrix_linear_eq_lem_10600 ^ (e₀ + a + m) * φ.val (g j) := by
      funext j
      rw [← (zmodDef_48 _).2 φ, h_step_hyp_7080, matrix_linear_eq_lem_4782 φ h_ne_zero_hyp_1774 (hg j), hδ]
    rw [hL, hR, norm_eq_lem_12]
    have hpos : 0 ≤ ‖MvPolynomial.eval (e φ).1 Z.matrix_linear_eq_lem_10600 ^ (e₀ + a + m)‖ ^ 2 := by positivity
    by_cases hφ : φ ∈ Ω
    · rw [Set.indicator_of_mem hφ, show H₀ φ = MvPolynomial.eval (e φ).1 Z.matrix_linear_eq_lem_10600 ^ a * h φ from rfl]
      have h1 : ∀ δ : ℂ, δ ^ e₀ * (δ ^ a * h φ) * (δ ^ m * φ.val s) = δ ^ (e₀ + a + m) * (h φ * φ.val s) :=
        fun δ => by ring
      rw [h1, norm_mul, mul_pow]
      calc ‖MvPolynomial.eval (e φ).1 Z.matrix_linear_eq_lem_10600 ^ (e₀ + a + m)‖ ^ 2 * ‖h φ * φ.val s‖ ^ 2
          ≤ ‖MvPolynomial.eval (e φ).1 Z.matrix_linear_eq_lem_10600 ^ (e₀ + a + m)‖ ^ 2 * (max B 0 * matrixNormSumDef (φ.suppCoeffDef g)) :=
            mul_le_mul_of_nonneg_left ((hB φ hφ).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_le_lem_700 _))) hpos
        _ = _ := by rw [show matrixNormSumDef (φ.suppCoeffDef g) = matrixNormSumDef fun j => φ.val (g j) from rfl]; ring
    · rw [Set.indicator_of_notMem hφ, mul_zero, zero_mul, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (le_max_right _ _) (mul_nonneg hpos (norm_le_lem_700 _))
  have hD := artin_galois_ne_lem_98 k K ι (Fin N) n ξ t Δ Z c (fun i => F i * WittSubspaceNs628)
    (fun j => Polynomial.C (Δ ^ (e₀ + a)) * G j) (max B 0) IsConvexMeasureExistsPred82 hc hbound i₀
  intro O hO
  obtain ⟨j, hj⟩ := hD O hO
  refine ⟨j, ?_⟩
  simp only [h_step_hyp_31844, h_step_hyp_7080] at hj
  have hx : O.valuation (MvPolynomial.aeval ξ Δ ^ (e₀ + a + m)) ≠ 0 := by
    exact (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hΔ)
  have e1 : mvpolyPolyDef_778 ξ t (F i₀) * (MvPolynomial.aeval ξ Δ ^ m * s) =
      mvpolyPolyDef_778 ξ t (F i₀) / MvPolynomial.aeval ξ Δ ^ (e₀ + a) * s * MvPolynomial.aeval ξ Δ ^ (e₀ + a + m) := by
    field_simp
    ring
  rw [e1, mul_comm (MvPolynomial.aeval ξ Δ ^ (e₀ + a + m)) (g j), map_mul, map_mul] at hj
  exact le_of_mul_le_mul_right hj (zero_lt_iff.2 hx)

end Arithmetic2.MilnorWood.MatrixLinearNs110
