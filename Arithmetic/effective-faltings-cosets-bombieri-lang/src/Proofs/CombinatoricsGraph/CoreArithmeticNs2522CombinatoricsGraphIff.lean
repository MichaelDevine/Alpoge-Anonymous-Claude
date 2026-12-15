import Proofs.ComplexAnalytic.CoreArithmeticNs2522PolynomialRingsEventually
import Proofs.MatrixLinear.MatrixLinearNs122LogHeightSum
import Proofs.WittSubspace.CoreArithmeticNs2522LogHeightExistsPart2

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem combinatorics_graph_iff_lem_76 {z : Fin g → ℂ} :
    z ∈ matrixMatrixDef_12 Ω ↔ ∃ l, matrixDef_640 Ω (wittSubspaceDef_170 l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i =>
    (v i : ℂ)) =
      matrixDef_640 Ω (wittSubspaceDef_170 (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [matrixDef_640, wittSubspaceDef_170, matrixDef_856, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, core_arithmetic_eq_lem_15176⟩ => ⟨_, (e v).symm.trans core_arithmetic_eq_lem_15176⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

private theorem diff_prop_lem_12 (h : ComplexAnalyticNs12 Ω) :
    Differentiable ℂ (matrixDef_642 2 Ω) :=
  differentiableOn_univ.1 (analytic_eq_of_diff_on_diff_lem_4 (E := Fin g →
    ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn

theorem combinatorics_graph_prop_lem_1326 (h : ComplexAnalyticNs12 Ω) :
    ComplexAnalyticNs28 (matrixDef_642 2 Ω) (matrixMatrixDef_12 Ω) := by
  obtain ⟨P, hP⟩ := h.complex_analytic_eq_lem_676
  have e : ∀ a,
    matrixDef_642 2 Ω (P a) = wittSubspaceDef_304
    (-((2 : ℕ) ^ 2 * (matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a))) • combinatoricsGraphDef_348 2 Ω a := fun a => by
    rw [h.complex_analytic_eq_lem_366, smul_smul, ← matrix_linear_eq_lem_13108, neg_add_cancel,
      matrix_linear_ne_zero_lem_794, one_smul, hP]
  refine ⟨diff_prop_lem_12 h, fun z => ?_, fun _ _ _ =>
    h.complex_analytic_eq_zero_of_deriv_lem_2, fun z w => ?_,
    P '' Metric.closedBall 0 1, (isCompact_closedBall 0 1).image P.continuous, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (matrix_linear_ne_zero_lem_250 _) (h.complex_analytic_ne_zero_lem_2 even_two two_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    rw [combinatorics_graph_iff_lem_76, e, e]
    constructor
    · rintro ⟨c, hc⟩
      rw [← eq_inv_smul_iff₀ (matrix_linear_ne_zero_lem_250 _), smul_smul, smul_smul] at hc
      obtain ⟨l, rfl⟩ := h.complex_analytic_exists_lem_4 hc
      exact ⟨l, by rw [map_add, add_sub_cancel_left, hP]⟩
    · rintro ⟨l, hl⟩
      rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
      rw [← hl, h.complex_analytic_eq_lem_894 even_two, smul_smul]
      exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (matrix_linear_ne_zero_lem_250 _)]⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    refine ⟨P (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ⟨_, ?_, rfl⟩,
      combinatorics_graph_iff_lem_76.2 ⟨(fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), ?_⟩⟩
    · have hx : ∀ x : Fin g → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      exact mem_closedBall_zero_iff.2 (max_le (hx _) (hx _))
    · rw [← hP, ← map_sub]
      congr 1
      ext i <;> simp [wittSubspaceDef_170]

theorem combinatorics_graph_ne_zero_lem_378 (h : ComplexAnalyticNs12 Ω) (a : MatrixStruct42 (Fin g)) :
    ∃ c : ℂ, c ≠ 0 ∧ core_arithmetic_nonempty_lem 2 Ω ((2 : ℝ) • a) = c • matrixDef_642 2 Ω (matrixDef_640 Ω a) := by
  refine ⟨_, matrix_linear_ne_zero_lem_250 _, Eq.trans (funext fun b =>
    ?_) (h.complex_analytic_eq_lem_366 2 a)⟩
  rw [witt_subspace_eq_lem_3402 h, combinatoricsGraphDef_348, Nat.cast_ofNat]

private theorem polynomial_rings_exists_of_matrix_det_lem {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {A : Matrix α β ℂ}
    (h : ∀ I : β → α, (A.submatrix I id).det = 0) : ∃ v ≠ 0, A *ᵥ v = 0 := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨L, hL⟩ := A.toLin'.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v core_arithmetic_eq_lem_15176 => by_contra fun v0 => hn v v0 core_arithmetic_eq_lem_15176)
  have e : LinearMap.toMatrix' L * A = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]
  have e' : (LinearMap.toMatrix' L * A).det =
      detRowAlternating.toMultilinearMap fun k => ∑ b, LinearMap.toMatrix' L k b • A b := by
    refine congrArg det ?_
    ext k j
    simp [mul_apply]
  rw [e, det_one, MultilinearMap.map_sum] at e'
  refine one_ne_zero (e'.trans (Finset.sum_eq_zero fun I _ => ?_))
  rw [MultilinearMap.map_smul_univ]
  exact smul_eq_zero_of_right _ (h I)

private theorem deriv_eq_lem_834 (h : ComplexAnalyticNs12 Ω) (a : MatrixStruct42 (Fin g))
    (b : CoreArithmeticStruct10 (Fin g) 2) (i : Fin g) :
    2 * Real.pi * Complex.I * matrixDef_10 2 Ω a b (some i) = wittSubspaceDef_304 (matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a)
      *
      (2 * Real.pi * Complex.I * a.1 i * matrixDef_642 2 Ω ((2 : ℂ)⁻¹ • matrixDef_640 Ω a) b +
        fderiv ℂ (matrixDef_642 2 Ω) ((2 : ℂ)⁻¹ • matrixDef_640 Ω a)
          (Pi.single i 2⁻¹) b) := by
  have d₁ := (has_deriv_sum_eq_lem_4 h (a + matrixDef_680 b) i).const_mul
    (wittSubspaceDef_304 (wittSubspaceDef_82 (matrixDef_680 b) a))
  have d₂ := (has_deriv_eq_lem_74
    ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * (a.1 i : ℂ))).const_add
    (matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a)))).fun_mul
      (hasDerivAt_pi.1 (has_deriv_deriv_eq_of_diff_lem (diff_prop_lem_12 h)
        ((2 : ℂ)⁻¹ • matrixDef_640 Ω a) 0 (Pi.single i 2⁻¹)) b)
  have e := HasDerivAt.unique (d₁.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)) d₂
  · simp only [id, mul_zero, add_zero, zero_smul, mul_one] at e
    simp only [matrixDef_10, of_apply]
    linear_combination e
  · have e₁ : ((2 : ℕ) : ℂ) • ((2 : ℂ)⁻¹ • matrixDef_640 Ω a + s • (Pi.single i 2⁻¹ : Fin g →
      ℂ) + 0) =
        matrixDef_640 Ω a + Pi.single i s := by
      funext j
      simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    have e₂ := matrix_linear_eq_lem_1098 h.1 a (matrixDef_680 b)
    simp only [matrixDef_642, matrixSumMatrixDef_28, id, mul_smul, e₁, ← tsum_mul_left, ← matrix_linear_eq_lem_13108]
    refine tsum_congr fun l => congrArg wittSubspaceDef_304 ?_
    rw [core_arithmetic_eq_lem_7336 h.1 (a + matrixDef_680 b) fun i => l i,
      matrix_linear_eq_lem_2926 a (matrixDef_680 b)]
    simp only [matrix_linear_eq_lem_7166, Prod.fst_add, matrix_linear_eq_lem_12696, two_smul, dotProduct_add,
      add_dotProduct, dotProduct_single,
      Pi.add_apply, e₂, matrixDef_856]
    push_cast
    ring

theorem polynomial_rings_eq_lem_1196 (g : ℕ) : IsMatrixNeZeroPred2 g 2 := by
  intro Ω h a h0
  obtain ⟨v, v0, core_arithmetic_eq_lem_15176⟩ := polynomial_rings_exists_of_matrix_det_lem (A := matrixDef_10 2 Ω a) (congrFun h0)
  set z : Fin g → ℂ := (2 : ℂ)⁻¹ • matrixDef_640 Ω a with hz
  set E : ℂ := wittSubspaceDef_304 (matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a) with hE
  have PolynomialRingsNs1206 : E ≠ 0 := matrix_linear_ne_zero_lem_250 _
  have hn : ∀ b, matrixDef_10 2 Ω a b none = E * matrixDef_642 2 Ω z b := fun b => by
    have e := congrFun (h.complex_analytic_eq_lem_366 2 ((2 : ℝ)⁻¹ • a)) b
    rw [combinatoricsGraphDef_348, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero, ← witt_subspace_eq_lem_3402 h,
      matrix_linear_eq_lem_10492, Prod.smul_fst,
      matrix_linear_eq_lem_13950] at e
    rw [hz, hE]
    refine e.trans ?_
    push_cast
    rw [Pi.smul_apply, smul_eq_mul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    congr 2
    ring
  have hb : ∀ b, v none * (E * matrixDef_642 2 Ω z b) + ∑ i,
    matrixDef_10 2 Ω a b (some i) * v (some i) = 0 := fun b => by
    have e := congrFun core_arithmetic_eq_lem_15176 b
    rwa [mulVec, dotProduct, Fintype.sum_option, hn, mul_comm] at e
  have ht : (fun i => v (some i) * 2⁻¹) = ∑ i, v (some i) • (Pi.single i 2⁻¹ : Fin g → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : (fun i => v (some i) * 2⁻¹) = 0 := by
    refine h.complex_analytic_eq_zero_of_deriv_lem_2 (z := z)
      (c := -(2 * Real.pi * Complex.I * (v none + ∑ i, v (some i) * a.1 i))) ?_
    funext b
    refine mul_left_cancel₀ PolynomialRingsNs1206 ?_
    have e : E * ∑ i, v (some i) * fderiv ℂ (matrixDef_642 2 Ω) z (Pi.single i 2⁻¹) b =
        2 * Real.pi * Complex.I * ∑ i, matrixDef_10 2 Ω a b (some i) * v (some i) -
          2 * Real.pi * Complex.I * (E * matrixDef_642 2 Ω z b) * ∑ i,
            v (some i) * a.1 i := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination -v (some i) * deriv_eq_lem_834 h a b i
    rw [ht, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination e + 2 * Real.pi * Complex.I * hb b
  have h2 : ∀ i, v (some i) = 0 := fun i => by simpa using congrFun h1 i
  obtain ⟨b, matrix_linear_eq_lem_4104⟩ := Function.ne_iff.1 ((combinatorics_graph_prop_lem_1326 h).ne_zero z)
  refine v0 (funext fun j => ?_)
  obtain _ | i := j
  · simpa [h2, PolynomialRingsNs1206, show matrixDef_642 2 Ω z b ≠ 0 from matrix_linear_eq_lem_4104] using hb b
  · exact h2 i

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem polynomial_rings_eq_lem_2182 {N : ℕ} (h : ComplexAnalyticNs12 Ω) (h' : ComplexAnalyticNs12 Ω')
    (M₀ : M ≠ 0) (hN : N ∣ M) {κ : ℂ}
    (k : matrixMatrixDef_44 M Ω = κ • matrixMatrixDef_44 M Ω') (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    core_arithmetic_nonempty_lem N Ω (core_arithmetic_eq_lem_118 M l) = κ • core_arithmetic_nonempty_lem N Ω' (core_arithmetic_eq_lem_118 M l) := by
  have e (W : Matrix (Fin g) (Fin g) ℂ) : combinatoricsGraphDef_348 M W 0 = matrixMatrixDef_44 M W :=
    funext fun b => by simp [combinatoricsGraphDef_348, complex_analytic_prop_lem_48, wittSubspaceDef_82, matrix_linear_ne_zero_lem_794, matrixMatrixDef_44]
  have key := (h.core_arithmetic_iff_lem_844 h' M₀ κ).1 (by rwa [e, e])
  obtain ⟨j, hj⟩ := hN
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  funext b
  obtain ⟨u, hu⟩ : ∃ u, matrixDef_680 b = (M : ℝ)⁻¹ • wittSubspaceDef_170 u :=
    ⟨(j : ℤ) • coreArithmeticDef_2590 b, by
    rw [core_arithmetic_eq_lem_22874, core_arithmetic_eq_zero_lem_986, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  have sum : core_arithmetic_eq_lem_118 M l + matrixDef_680 b = (M : ℝ)⁻¹ • wittSubspaceDef_170 (l + u) := by
    rw [core_arithmetic_eq_lem_118, hu, ← smul_add, ← core_arithmetic_lt_lem_298]
  rw [Pi.smul_apply, witt_subspace_eq_lem_3402 h, witt_subspace_eq_lem_3402 h', complex_analytic_prop_lem_48,
    complex_analytic_prop_lem_48, sum, key, smul_eq_mul, mul_left_comm]

omit [Fintype ι] in
private theorem polynomial_rings_exists_of_mvpoly_poly_lem_20 {N n : ℕ} (h : ComplexAnalyticNs12 Ω) (hN : Even N) (M₀ : M ≠ 0)
    (T : Finset ι)
    (hM : N * (T.card * n).factorial ∣ M) {P : ι → MvPolynomial (CoreArithmeticStruct10 (Fin g) N) ℂ}
    (hP : ∀ b ∈ T, (P b).IsHomogeneous n ∧ ∃ a, eval (core_arithmetic_nonempty_lem N Ω a) (P b) ≠ 0) :
    ∃ l, ∀ b ∈ T, eval (core_arithmetic_nonempty_lem N Ω (core_arithmetic_eq_lem_118 M l)) (P b) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ :=
    witt_subspace_exists_lem_28 g N M (T.card * n) 1 Ω (T.image fun b => rename (Prod.mk 0) (P b)) h hN M₀ hM
    ((Finset.sum_image_le_of_nonneg fun _ _ =>
      Nat.zero_le _).trans ((Finset.sum_le_card_nsmul _ _ n fun b hb =>
      (hP b hb).1.rename_isHomogeneous.totalDegree_le).trans_eq (smul_eq_mul ..)))
    fun H hH => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hH
      obtain ⟨hom, a, ha⟩ := hP b hb
      refine ⟨⟨fun _ => n, fun d hd => funext fun j => ?_⟩, fun _ => a, by rwa [eval_rename]⟩
      rw [← hom.rename_isHomogeneous hd]
      simp [Finsupp.weight_apply, Finsupp.sum, Pi.single_apply, eq_iff_true_of_subsingleton]
  refine ⟨l 0, fun b hb => ?_⟩
  have := hl _ (Finset.mem_image_of_mem _ hb)
  rwa [eval_rename] at this

private theorem combinatorics_graph_eq_zero_of_mvpoly_poly_lem_4 (h : ComplexAnalyticNs12 Ω) {n : ℕ}
    {Q : MvPolynomial (CoreArithmeticStruct10 (Fin g) 2) ℂ} (hQ : Q.IsHomogeneous n)
    (k : ∀ a, eval (core_arithmetic_nonempty_lem 2 Ω a) Q = 0) (w : Fin g → ℂ) :
      eval (matrixDef_642 2 Ω w) Q = 0 := by
  obtain ⟨P, hP⟩ := h.complex_analytic_eq_lem_676
  obtain ⟨a, rfl⟩ := hP ▸ P.surjective w
  obtain ⟨c, c₀, hc⟩ := combinatorics_graph_ne_zero_lem_378 h a
  simpa [hc, mvpoly_poly_eq_lem_864 hQ, c₀] using k ((2 : ℝ) • a)

theorem polynomial_rings_eq_lem_7380 {L : Type} [Field L] [NumberField L] (z : WittSubspaceNs800 g M L) (M₀ : M ≠ 0)
    (hM : polynomialRingsDef_776 g ∣ M)
    (h : ComplexAnalyticNs12 Ω') {κ : ℂ} (k : matrixMatrixDef_44 M z.Ω = κ • matrixMatrixDef_44 M Ω') :
    ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), (∀ v, T v ∈ matrixMatrixDef_12 Ω' ↔ v ∈ matrixMatrixDef_12 z.Ω) ∧
      ∀ w, ∃ a : ℂ, matrixDef_642 2 z.Ω w = a • matrixDef_642 2 Ω' (T w) := by
  have h_step_hyp_61992 := z.absDef_314
  have level {n : ℕ} (hn : n ≤ (4 ^ g + 1) * computableDef_38 g 2) : 2 * n.factorial ∣ M :=
    (mul_dvd_mul_left 2 (Nat.factorial_dvd_factorial hn)).trans hM
  have statement_type_bridge := polynomial_rings_eq_lem_2182 h_step_hyp_61992 h M₀ ((dvd_mul_right _ _).trans hM : 2 ∣ M) k
  have inf_place_fld_8 : κ ≠ 0 := fun q => abs_ne_zero_lem_314 h_step_hyp_61992 even_two two_ne_zero _ (by rw [statement_type_bridge 0, q, zero_smul])
  have det_eq_lem_278 (l) :
    ∃ a, (2 : ℝ) • a = core_arithmetic_eq_lem_118 M l ∧ ∃ c : ℂ,
    matrixDef_642 2 z.Ω (matrixDef_640 z.Ω a) = c • matrixDef_642 2 Ω'
    (matrixDef_640 Ω' a) ∧
      (l = 0 → a = 0) := by
    obtain ⟨c, c₀, hc⟩ := combinatorics_graph_ne_zero_lem_378 h_step_hyp_61992 ((2 : ℝ)⁻¹ • core_arithmetic_eq_lem_118 M l)
    obtain ⟨c', -, hc'⟩ := combinatorics_graph_ne_zero_lem_378 h ((2 : ℝ)⁻¹ • core_arithmetic_eq_lem_118 M l)
    rw [smul_inv_smul₀ two_ne_zero] at hc hc'
    refine ⟨_, smul_inv_smul₀ two_ne_zero _, c⁻¹ * (κ * c'), ?_, fun q => by
      simp [q, core_arithmetic_eq_lem_118, core_arithmetic_eq_zero_lem_726]⟩
    rw [mul_smul, mul_smul, ← hc', ← statement_type_bridge, hc, inv_smul_smul₀ c₀]
  obtain ⟨e, d, ρ, hd, free, -, hρ⟩ :=
    witt_subspace_prop_lem_376 witt_subspace_ne_zero_lem_184 abelian_heights_eq_lem_2260 witt_subspace_exists_lem_28 g 2 M L z even_two
    (polynomial_rings_eq_lem_1196 g) M₀ (level (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have he : Function.Injective e := fun s t q => X_injective (R := ℂ) (sub_eq_zero.1
    (free _ 1 ((isHomogeneous_X ℂ s).sub (isHomogeneous_X ℂ t)) fun a => by simp [q]))
  let Q (b : CoreArithmeticStruct10 (Fin g) 2) : MvPolynomial (CoreArithmeticStruct10 (Fin g) 2) ℂ :=
    ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b e)
  have hom (b) : (Q b).IsHomogeneous d := IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
      isHomogeneous_X ℂ ((m j).elim b e)) _
  classical
  obtain ⟨l, hl⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_20 (n := d - 1) h_step_hyp_61992 even_two M₀ {b | b ∉ Set.range e}
    (level (Nat.mul_le_mul ((Finset.card_le_univ _).trans (by
      simp [← mul_pow])) (d.sub_le 1 |>.trans hd)))
    (P := fun b => pderiv b (Q b)) fun b hb => ⟨(hom b).pderiv, (hρ b (Finset.mem_filter.1 hb).2).2⟩
  obtain ⟨a, ha, c, hc, -⟩ := det_eq_lem_278 l
  obtain ⟨a₀, -, c₀, hc₀, zero⟩ := det_eq_lem_278 0
  have sum_ne_zero_of_abs_lem := (combinatorics_graph_prop_lem_1326 h_step_hyp_61992).polynomial_rings_eq_of_mvpoly_poly_lem_1008
    (combinatorics_graph_prop_lem_1326 h) he (d := d) (Q := Q) hc fun b hb => by
    refine ⟨hom b, fun i hi => ?_, combinatorics_graph_eq_zero_of_mvpoly_poly_lem_4 h_step_hyp_61992 (hom b) (hρ b hb).1,
      combinatorics_graph_eq_zero_of_mvpoly_poly_lem_4 h (hom b) fun a => ?_, ?_⟩
    · rw [show Q b = rename (·.elim b e) (∑ m, C (z.i (ρ b m)) * ∏ j, X (m j)) by simp [Q]] at hi
      obtain ⟨_ | o, -, rfl⟩ := mem_vars_rename _ _ hi
      exacts [Or.inl rfl, Or.inr ⟨o, rfl⟩]
    · have := MatrixLinearNs122.sum_prod_eq_zero_lem_2 witt_subspace_exists_lem_28 h even_two M₀
        (level (hd.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))) (fun o =>
          o.elim b e) (fun m => z.i (ρ b m))
        (fun l => by
          have q : eval _ (Q b) = 0 := (hρ b hb).1 (core_arithmetic_eq_lem_118 M l)
          rw [statement_type_bridge, mvpoly_poly_eq_lem_864 (hom b),
            mul_eq_zero_iff_left (pow_ne_zero _ inf_place_fld_8)] at q
          simpa [Q] using q) a
      simpa [Q] using this
    · obtain ⟨t, -, ht⟩ := combinatorics_graph_ne_zero_lem_378 h_step_hyp_61992 a
      have := hl b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
      rw [← ha, ht, mvpoly_poly_eq_lem_864 (hom b).pderiv] at this
      exact right_ne_zero_of_mul this
  exact (combinatorics_graph_prop_lem_1326 h_step_hyp_61992).complex_analytic_eq_lem_242 (combinatorics_graph_prop_lem_1326 h)
    ((combinatorics_graph_prop_lem_1326 h_step_hyp_61992).abs_mem_lem_404 (combinatorics_graph_prop_lem_1326 h) sum_ne_zero_of_abs_lem) ⟨c₀, by
      have origin (W : Matrix (Fin g) (Fin g) ℂ) : matrixDef_640 W 0 = 0 := by
        funext i
        simp [matrixDef_640, matrixDef_856, mulVec, dotProduct]
      rwa [zero rfl, origin, origin] at hc₀⟩

theorem polynomial_rings_prop_lem_1320 {L : Type} [Field L] [NumberField L] (z : WittSubspaceNs800 g M L) (M₀ : M ≠ 0)
    (hM : polynomialRingsDef_776 g ∣ M)
    (h : ComplexAnalyticNs12 Ω') {κ : ℂ} (k : matrixMatrixDef_44 M z.Ω = κ • matrixMatrixDef_44 M Ω') :
      IsPolynomialRingsIffPred28 (matrixMatrixDef_12 z.Ω) (matrixMatrixDef_12 Ω') :=
  (polynomial_rings_eq_lem_7380 z M₀ hM h k).imp fun _ hT => hT.1

end CoreArithmeticNs2522

end

section

open ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Module Height

variable {g M H k : ℕ} {Λ Λ' h_step_hyp_26960 : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ}

open Polynomial in
theorem sum_iff_lem_92 (R : List (List ℤ)) : ∃ Z : Finset ℂ, Z.card ≤ (R.map List.length).sum ∧
    ∀ x : ℂ, ∀ l ∈ R, (∃ a ∈ l, a ≠ 0) → l.foldr (fun (a : ℤ) s => a + x * s) 0 = 0 → x ∈ Z := by
  classical
  have one (l : List ℤ) : ∃ P : ℂ[X], P.natDegree ≤ l.length ∧ (P = 0 → ∀ a ∈ l, a = 0) ∧
      ∀ x, P.eval x = l.foldr (fun (a : ℤ) s => a + x * s) 0 := by
    induction l with
    | nil => exact ⟨0, le_rfl, by simp, by simp⟩
    | cons a l ih =>
      obtain ⟨P, d, z, e⟩ := ih
      refine ⟨C (a : ℂ) + X * P, ?_, fun o => ?_, fun x => by simp [e]⟩
      · rw [natDegree_C_add, List.length_cons, add_comm]
        exact natDegree_mul_le.trans (add_le_add natDegree_X_le d)
      · obtain rfl : a = 0 := by simpa using congrArg (eval 0) o
        exact List.forall_mem_cons.2 ⟨rfl, z (by simpa using o)⟩
  induction R with
  | nil => exact ⟨∅, le_rfl, by simp⟩
  | cons l R ih =>
    obtain ⟨Z, c, m⟩ := ih
    obtain ⟨P, d, z, e⟩ := one l
    refine ⟨P.roots.toFinset ∪ Z, (Finset.card_union_le _ _).trans (add_le_add
      ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans d)) c), fun x =>
        List.forall_mem_cons.2
        ⟨fun ⟨a, h, o⟩ r => ?_, fun l h o r => Finset.mem_union_right _ (m x l h o r)⟩⟩
    exact Finset.mem_union_left _ (Multiset.mem_toFinset.2 ((mem_roots fun q =>
      o (z q a h)).2 ((e x).trans r)))

theorem finrank_matrix_card_exists_lem_2 (M₀ : M ≠ 0) (h_dvd_hyp_98 : 8 ∣ M) (level : polynomialRingsDef_776 g ∣ M) (H : ℕ) :
    ∃ S : Finset (Matrix (Fin g) (Fin g) ℂ),
      S.card ≤ ((IsWittSubspaceLePred60 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map
      List.length).sum ^ (M ^ g * M ^ g * (M ^ g * M ^ g)) ∧ ∀ (L : Type) [Field L] [NumberField L]
      (z : WittSubspaceNs800 g M L), finrank ℚ L ≤ H → mulHeight z.y ≤ H → ∃ Ω ∈ S,
        IsPolynomialRingsIffPred28 (matrixMatrixDef_12 z.Ω) (matrixMatrixDef_12 Ω) := by
  classical
  obtain ⟨Z, c, m⟩ := sum_iff_lem_92 (IsWittSubspaceLePred60 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  let code (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // ComplexAnalyticNs12 Ω})
    (b : CoreArithmeticStruct10 (Fin g) M × CoreArithmeticStruct10 (Fin g) M) :=
    matrixMatrixDef_44 M Ω.1 b.1 / matrixMatrixDef_44 M Ω.1 b.2
  refine ⟨(Fintype.piFinset fun _ => Z).image fun x => if h : ∃ Ω,
    code Ω = x then h.choose.1 else 0,
    Finset.card_image_le.trans ?_, fun L _ _ z hd hy => ?_⟩
  · simpa using Nat.pow_le_pow_left c _
  have h : ∃ Ω, code Ω = code ⟨_, z.absDef_314⟩ := ⟨_, rfl⟩
  refine ⟨h.choose.1, Finset.mem_image.2 ⟨_, Fintype.mem_piFinset.2 fun b => ?_, dite_eq_left h⟩,
    ?_⟩
  · obtain ⟨κ, inf_place_fld_8, e⟩ := z.core_arithmetic_prop_of_matrix_lem_110
    obtain ⟨l, a, o, r⟩ := witt_subspace_exists_of_finrank_lem_2 z.i hd ((matrix_le_lem_192 z.y b.1 b.2).trans hy)
    refine m _ l a o ?_
    simpa only [code, e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ inf_place_fld_8,
      Function.comp_apply] using r
  obtain ⟨b, hb⟩ :=
    Function.ne_iff.1 (abs_ne_zero_lem_314 z.absDef_314 (even_iff_two_dvd.2 (.trans (by decide) h_dvd_hyp_98)) M₀ 0)
  replace hb : matrixMatrixDef_44 M z.Ω b ≠ 0 := fun q => hb (by
    rw [witt_subspace_eq_lem_3402 z.absDef_314, complex_analytic_prop_lem_48, zero_add, show matrixDef_518 _ _ = 0 from q,
      mul_zero, Pi.zero_apply])
  refine polynomial_rings_prop_lem_1320 z M₀ level h.choose.2 (κ := matrixMatrixDef_44 M z.Ω b / matrixMatrixDef_44 M h.choose.1 b) (funext fun a =>
    ?_)
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun h.choose_spec (a,
    b),
    div_mul_cancel₀ _ hb]

end CoreArithmeticNs2522

end
