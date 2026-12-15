import Proofs.MatrixLinear.AbelianHeightsNs16PolynomialRingsMem
import Proofs.PolynomialRings.MatrixLinearNs806MvpolyPolyDeriv

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.MatrixLinearNs806.PolynomialRingsNs860
open Matrix Complex Set Filter Topology MvPolynomial Metric PureShimura.AbelianHeightsNs16
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2)
open CoreArithmeticNs192.PolynomialRingsNs1144 (linear_recurrence_iff_lem_94)
variable {D : PolynomialRingsNs280} {Λ : Subgroup (matrixLinearDef_768 D.n)}

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_8 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {x : σ → ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = 0)
    (k : ℕ) : eval x (homogeneousComponent k P) = 0 := by
  classical
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent j P)) * Polynomial.X ^ j
  have hQ : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s u => ?_)
    have a := h s u
    rw [← sum_homogeneousComponent P, map_sum] at a
    simp only [mem_ofPred_eq, Polynomial.IsRoot, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact (Finset.sum_congr rfl fun j _ => by rw [polynomial_rings_eq_of_mvpoly_poly_lem_856 (homogeneousComponent_isHomogeneous j P), mul_comm]).trans a
  by_cases hk : k ∈ Finset.range (P.totalDegree + 1)
  · simpa [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hk] using
      congrArg (fun p : Polynomial ℂ => p.coeff k) hQ
  · rw [homogeneousComponent_eq_zero k P (by simpa [Nat.lt_succ_iff] using hk), map_zero]
theorem sum_exists_of_mvpoly_poly_lem_4 {ι κ : Type} (q : ι → MvPolynomial κ ℂ) (z : κ → ℂ) (R : MvPolynomial ι ℂ) :
    eval z (aeval q R) = eval (fun i => eval z (q i)) R :=
  show aeval z (aeval q R) = aeval (fun i => aeval z (q i)) R by rw [comp_aeval_apply]
theorem matrix_linear_eq_lem_426 {y} (h : y ∈ D.X) : D.ArtinGaloisNs1668 ⊤ y := ⟨h, fun _ _ _ _ => trivial, fun _ _ => L.matrix_linear_mem_lem_2534⟩
theorem polynomial_rings_ne_zero_lem_52 (y) : D.submoduleAbsDef ⊤ y = D.X := sep_eq_self_iff_mem_true.2 fun _ _ => L.matrix_linear_mem_lem_2534
theorem artin_galois_exists_lem_382 {M k : ℕ} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} (B : MvpolyPolyDerivStruct34 D M Λ k θ) {y} (h : y ∈ D.X) :
    θ y ≠ 0 := fun z => by
  obtain ⟨j, P, ideal_zmod_eventually_lem, p, a, -⟩ := B.matrix_linear_prop_lem_1924 y h
  exact a (by rw [z, ← zero_smul ℂ (0 : κ → ℂ), polynomial_rings_eq_of_mvpoly_poly_lem_856 p, zero_pow ideal_zmod_eventually_lem.ne', zero_mul])

theorem polynomial_rings_prop_of_mvpoly_poly_lem_892 {κ κ' : Type} {S : Set (κ ⊕ κ' → ℂ)} {n : ℕ} (p : (vanishingIdeal ℂ S).IsPrime) (h : ∀ i,
    ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧ ∀ x ∈ S, (P.map (eval (x ∘ Sum.inl))).eval (x (.inr i)) = 0)
    (r : PolynomialRingsNs2058 ((· ∘ Sum.inl) '' S) n) : PolynomialRingsNs2058 S n := finrank_prop_lem_6 p Sum.inl (by
  rintro (i | i)
  · exact polynomial_rings_prop_lem_1002 _ i
  obtain ⟨P, m, h⟩ := h i
  refine matrix_linear_prop_lem_304 _ _ P m ?_
  have e : (aeval (R := ℂ) fun i => Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (X (Sum.inl i))).toRingHom =
      (Ideal.Quotient.mk _).comp (rename Sum.inl).toRingHom := ringHom_ext
    (fun c => (aeval_C _ c).trans (congrArg (Ideal.Quotient.mk _) (rename_C _ c)).symm)
    fun i => (aeval_X _ i).trans (congrArg (Ideal.Quotient.mk _) (rename_X _ i)).symm
  rw [e, Ideal.Quotient.mkₐ_eq_mk, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
  refine fun x u => (Polynomial.hom_eval₂ P _ (eval x) _).trans ?_
  rw [← h x u, Polynomial.eval_map, eval_X]
  congr 1
  exact ringHom_ext (fun c => by simp) fun i => by simp) fun j => (r fun i => X (j i)).imp fun R a => ⟨a.1, fun x u => by
    have := a.2 _ ⟨x, u, rfl⟩
    rw [comp_aeval_apply] at this
    simpa using this⟩
theorem finrank_le_of_nat_deg_lem_4 (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (abelianHeightsDef_526 : IsComplexAnalyticEqPred316) (it : CoreArithmeticNs1416) (ir : D.IsMvpolyPolyEqZeroPred22 D.X) {M k : ℕ} (m0 : 0 < M) (abelian_heights_eq_lem_2914 : 3 ∣ M) (f : IsNcardAbsEqZeroPred D M Λ)
    (linear_recurrence_eq_lem_476 : 0 < k) {κ : Type} {b : κ → ℕ} {u : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ}
    (h : ∀ i, (fun y => u y i) ∈ D.IsNormAbsExistsPred8 ∧ CoreArithmeticNs1810 D Λ (k * b i) fun y => u y i) : PolynomialRingsNs2058 (combinatoricsGraphDef_36 b u D.X) (D.finrankDef_12 ⊤ D.y₀ + 1) := by
  obtain ⟨r, Θ, 𝒯, B⟩ := poly_prop_of_coeff_lem_4 D M m0 abelian_heights_eq_lem_2914
  obtain ⟨w, polynomial_rings_lt_lem_158, matrixLinearDef_580⟩ := B.full
  have p := prime_eventually_lem b (fun i => (h i).1.1) ir ⟨_, ArtinGaloisStruct12 D⟩
  have matrix_linear_le_lem_562 := fun i => (finrankDef_12 D).pow_mem (h i).1 w
  have a := abelianHeightsDef_526 D M _ Θ 𝒯 m0 abelian_heights_eq_lem_2914 B ⊤ _ (matrix_linear_eq_lem_426 (ArtinGaloisStruct12 D))
  rw [polynomial_rings_ne_zero_lem_52] at a
  generalize D.finrankDef_12 ⊤ D.y₀ + 1 = m at a ⊢
  replace a : PolynomialRingsNs2058 (combinatoricsGraphDef_36 (Sum.elim (fun _ => 1) fun i => k * b i) (fun y => Sum.elim (Θ y) fun i => u y i ^ w) D.X) m :=
    polynomial_rings_prop_of_mvpoly_poly_lem_892 (prime_eventually_lem _ (Sum.rec (fun i => (B.artin_galois_prop_lem_1672 i).1) fun i => (matrix_linear_le_lem_562 i).1) ir ⟨_, ArtinGaloisStruct12 D⟩) (fun i =>
      (it D M _ Θ 𝒯 m0 abelian_heights_eq_lem_2914 B w (k * b i) Λ _ (matrix_linear_le_lem_562 i) ⟨polynomial_rings_lt_lem_158, matrixLinearDef_580⟩ f (matrix_linear_eq_lem_7852 (h i).2 w)).imp fun P c => ⟨c.1,
        fun z ⟨s, _, q, v, e⟩ => by
          rw [show z ∘ Sum.inl = s • Θ q from _root_.funext fun i => by simpa using e (.inl i), e]
          exact c.2 s q v⟩) fun q => (a q).imp fun R c => ⟨c.1, fun _ ⟨z, ⟨s, s0, q, v, e⟩, t⟩ =>
      c.2 _ ⟨s, s0, q, v, fun i => t ▸ e (.inl i)⟩⟩
  refine finrank_prop_lem_6 p (fun i => i) (fun i => polynomial_rings_prop_lem_1002 (fun i => Ideal.Quotient.mkₐ ℂ _ (X i)) i) fun j => ?_
  obtain ⟨R, r1, r2⟩ := a fun i => X (.inr (j i))
  refine ⟨aeval (fun i => X i ^ w) R, fun z => r1 (MvPolynomial.funext fun x => ?_), fun x ⟨s, s0, y, v, e⟩ => ?_⟩
  · choose t ht using fun i => IsAlgClosed.exists_pow_nat_eq (x i) polynomial_rings_lt_lem_158
    have := sum_exists_of_mvpoly_poly_lem_4 (fun i => X i ^ w) t R
    simp only [z, map_pow, eval_X, ht, map_zero] at this ⊢
    exact this.symm
  · obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w) linear_recurrence_eq_lem_476
    refine (sum_exists_of_mvpoly_poly_lem_4 _ _ R).trans (Eq.trans (congrArg (eval · R) (_root_.funext fun i => ?_)) ((sum_exists_of_mvpoly_poly_lem_4 _ _ R).symm.trans
      (r2 _ ⟨t, fun z => pow_ne_zero w s0 (by rw [← ht, z, zero_pow linear_recurrence_eq_lem_476.ne']), y, v, fun _ => rfl⟩)))
    rw [map_pow, eval_X, eval_X, e, Sum.elim_inr, pow_mul, ht, mul_pow, pow_right_comm]
    rfl

theorem artinGaloisDef_14 (fl : MatrixLinearNs2372.MvpolyPolyIdealStruct116) (hc : Lie.IsFinrankClosedConvexExistsPred) (co : Lie.CoreArithmeticNs1244) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (fr : IsMatrixLinearExistsPred404) (ch : AbelianHeightsNs16.IsDiffExistsPred10) (ho : IsAnalyticContNormExistsPred)
    (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (abelianHeightsDef_526 : IsComplexAnalyticEqPred316) (it : CoreArithmeticNs1416) {M k b j : ℕ} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} (B : MvpolyPolyDerivStruct34 D M Λ k θ) {u}
    (matrix_linear_le_lem_562 : u ∈ D.IsNormAbsExistsPred8 ∧ CoreArithmeticNs1810 D Λ (k * b) u) {h : MvPolynomial κ ℂ} (ideal_zmod_eventually_lem : 0 < j) (h1 : h.IsHomogeneous j) (h2 : ∀ ε : ℝ, 0 < ε →
      ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖θ y‖ ^ j ≤ ‖eval (θ y) h‖ → θ y ≠ 0 → y ∈ abelian_heights_le_lem_94 Λ K)
    {A} (hA : A = combinatoricsGraphDef_36 (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) D.X) :
    ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ A), eval (x ∘ Sum.inl) h ≠ 0 → x ∈ A := by
  subst hA
  obtain ⟨linear_recurrence_eq_lem_476, m0, abelian_heights_eq_lem_2914, mm, polynomial_rings_iff_lem_218⟩ := B.polynomial_rings_iff_lem_218
  have hU : ∀ i : κ ⊕ Unit, (fun x => Sum.elim (θ x) (fun _ => u x) i) ∈ D.IsNormAbsExistsPred8 ∧
      CoreArithmeticNs1810 D Λ (k * Sum.elim (fun _ => 1) (fun _ => b) i) fun x => Sum.elim (θ x) (fun _ => u x) i :=
    Sum.rec (fun i => (mul_one k).symm ▸ polynomial_rings_iff_lem_218 i :) fun _ => matrix_linear_le_lem_562
  have ir : D.IsMvpolyPolyEqZeroPred22 D.X := polynomial_rings_ne_zero_lem_52 D.y₀ ▸ (core_arithmetic_le_lem_6338 D ⊤ _ (matrix_linear_eq_lem_426 (ArtinGaloisStruct12 D))).2.2.2.2.2.2.2.1
  have p := prime_eventually_lem (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun i => (hU i).1.1) ir ⟨_, ArtinGaloisStruct12 D⟩
  have a1 : ∀ {z : κ ⊕ Unit → ℂ} {s : ℂ} {q}, (∀ i, z i = s ^ Sum.elim (fun _ => 1) (fun _ => b) i *
      Sum.elim (θ q) (fun _ => u q) i) → z ∘ Sum.inl = s • θ q := fun e => _root_.funext fun i => by simpa using e (.inl i)
  refine fun x hx n => fl _ _ (rename Sum.inl h) _ _ p rfl (finrank_le_of_nat_deg_lem_4 poly_prop_of_coeff_lem_4 abelianHeightsDef_526 it ir m0 abelian_heights_eq_lem_2914 mm linear_recurrence_eq_lem_476 hU) (fun x hx e => ?_) ?_ x hx
    ((eval_rename _ _ h).trans_ne n)
  · rw [eval_rename] at e
    obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt (norm_pos_iff.2 e) (‖x ∘ Sum.inl‖ ^ j)
    obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := h2 ε ε0
    have matrix_linear_le_lem_368 := fun i => ((ho D).2.1 _ (hU i).1.1).1.mono linear_recurrence_eq_lem_486
    obtain ⟨δ, δ0, hδ⟩ := linear_recurrence_eq_lem_500.exists_forall_le' (f := fun q => ‖θ q‖) (continuousOn_pi.2 fun i => matrix_linear_le_lem_368 (.inl i)).norm
      fun q v => norm_pos_iff.2 (artin_galois_exists_lem_382 B (linear_recurrence_eq_lem_486 v))
    obtain ⟨⟨s, q⟩, ⟨-, v⟩, rfl⟩ := (((isCompact_closedBall (0 : ℂ) ((‖x ∘ Sum.inl‖ + 1) / δ)).prod linear_recurrence_eq_lem_500).image_of_continuousOn
      (f := fun a i => a.1 ^ Sum.elim (fun _ => 1) (fun _ : Unit => b) i * Sum.elim (θ a.2) (fun _ => u a.2) i)
      (continuousOn_pi.2 fun i => (continuous_fst.pow _).continuousOn.mul
        ((matrix_linear_le_lem_368 i).comp continuousOn_snd fun _ v => v.2))).isClosed.closure_subset (closure_mono (by
        rintro z ⟨⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, s, s0, q, v, t⟩
        replace matrix_linear_mem_lem_1776 : ‖z ∘ Sum.inl‖ ^ j * ε < ‖eval (z ∘ Sum.inl) h‖ := matrix_linear_mem_lem_1776
        rw [a1 t, polynomial_rings_eq_of_mvpoly_poly_lem_856 h1, norm_smul, norm_mul, norm_pow, mul_pow, mul_assoc] at matrix_linear_mem_lem_1776
        obtain ⟨γ, g, q', v', rfl⟩ := linear_recurrence_eq_lem_320 q v ((mul_comm _ _).trans_le (lt_of_mul_lt_mul_left matrix_linear_mem_lem_1776 (by positivity)).le) (artin_galois_exists_lem_382 B v)
        simp only [fun i => (hU i).2 γ g q' (linear_recurrence_eq_lem_486 v'), pow_mul, ← mul_assoc, ← mul_pow] at t
        refine ⟨(_, q'), ⟨mem_closedBall_zero_iff.2 ((le_div_iff₀ δ0).2 ?_), v'⟩, (_root_.funext t).symm⟩
        exact (mul_le_mul_of_nonneg_left (hδ _ v') (norm_nonneg _)).trans
          (((norm_smul _ _).symm.trans (congrArg _ (a1 t).symm)).trans_le (le_of_lt matrix_linear_ne_zero_lem_38)))
      (((isOpen_lt (f := fun z : κ ⊕ Unit → ℂ => ‖z ∘ Sum.inl‖ ^ j * ε) (g := fun z => ‖eval (z ∘ Sum.inl) h‖)
        (by fun_prop) (h.continuous_eval.comp (by fun_prop)).norm).inter (isOpen_lt (f := fun z : κ ⊕ Unit → ℂ =>
          ‖z ∘ Sum.inl‖) (g := fun _ => ‖x ∘ Sum.inl‖ + 1) (by fun_prop) (by fun_prop))).inter_closure
            ⟨⟨hε, lt_add_one ‖x ∘ Sum.inl‖⟩, hx⟩))
    exact ⟨s, fun z => e (by rw [a1 fun _ => rfl, polynomial_rings_eq_of_mvpoly_poly_lem_856 h1, show (s, q).1 = 0 from z, zero_pow ideal_zmod_eventually_lem.ne', zero_mul]), q, linear_recurrence_eq_lem_486 v,
      fun _ => rfl⟩
  rintro x ⟨s, s0, q, v, e⟩ -
  rw [← ((val_fld_3436 D ⊤ _ (matrix_linear_eq_lem_426 (ArtinGaloisStruct12 D))).1 q ((polynomial_rings_ne_zero_lem_52 _).ge v)).2]
  obtain ⟨r, Φ, abelianHeightsDef_526, linear_recurrence_eq_lem_96, f1, f2, linear_recurrence_eq_lem_228⟩ := core_arithmetic_exists_of_deriv_lem hc co core_arithmetic_le_lem_6338 fr ch (fun i => (polynomial_rings_iff_lem_218 i).1.1) B.core_arithmetic_eq_lem_19028 (fun _ => artin_galois_exists_lem_382 B) ⊤ q (matrix_linear_eq_lem_426 v)
  generalize D.finrankDef_12 ⊤ q = m at Φ linear_recurrence_eq_lem_96 f1 f2 linear_recurrence_eq_lem_228 ⊢
  have r1 := lt_min abelianHeightsDef_526 (norm_pos_iff.2 s0)
  have IsMatrixLinearExistsPred212 : ∀ z ∈ ball (0 : Fin (m + 1) → ℂ) (min r ‖s‖), Fin.tail z ∈ ball (0 : Fin m → ℂ) r :=
    fun z t => mem_ball_zero_iff.2 (((pi_norm_le_iff_of_nonneg (x := Fin.tail z) (norm_nonneg z)).2 fun i =>
      norm_le_pi_norm z (Fin.succ i)).trans_lt ((mem_ball_zero_iff.1 t).trans_le (min_le_left _ _)))
  have d : DifferentiableOn ℂ (fun (z : Fin (m + 1) → ℂ) i => (s + z 0) ^ Sum.elim (fun _ => 1) (fun _ : Unit => b) i *
      Sum.elim (θ (Φ (Fin.tail z))) (fun _ => u (Φ (Fin.tail z))) i) (ball 0 (min r ‖s‖)) :=
    differentiableOn_pi.2 fun i => (((differentiable_apply 0).const_add s).pow _).differentiableOn.mul
      ((f2 _ (hU i).1.1).comp (differentiable_pi.2 fun j => differentiable_apply j.succ).differentiableOn IsMatrixLinearExistsPred212)
  refine ⟨_, _, r1, _root_.funext fun i => ?_, d, ?_, fun z t => ⟨_, fun c => ?_, _, (f1 _ (IsMatrixLinearExistsPred212 z t)).1, fun _ => rfl⟩⟩
  · rw [e, ← linear_recurrence_eq_lem_96, Pi.zero_apply, add_zero]
    rfl
  · let π : (κ ⊕ Unit → ℂ) →L[ℂ] (κ → ℂ) := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (.inl j)
    have h := linear_recurrence_eq_lem_228 s s0
    rw [((π.hasFDerivAt.comp 0 (d.differentiableAt (ball_mem_nhds 0 r1)).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (a1 fun _ => rfl).symm)).fderiv, ContinuousLinearMap.coe_comp'] at h
    exact h.of_comp
  · exact ((norm_le_pi_norm z 0).trans_lt ((mem_ball_zero_iff.1 t).trans_le (min_le_right _ _))).ne
      (by rw [eq_neg_of_add_eq_zero_right c, norm_neg])

theorem IsMvpolyPolyLtPred (fl : MatrixLinearNs2372.MvpolyPolyIdealStruct116) (hc : Lie.IsFinrankClosedConvexExistsPred) (co : Lie.CoreArithmeticNs1244) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (fr : IsMatrixLinearExistsPred404) (ch : AbelianHeightsNs16.IsDiffExistsPred10)
    (ho : IsAnalyticContNormExistsPred) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred14) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (abelianHeightsDef_526 : IsComplexAnalyticEqPred316) (it : CoreArithmeticNs1416) : ArtinGaloisStruct120 := fun D M Λ k κ _ θ B W w => by
  obtain ⟨s, c, -⟩ := mvpolyPolyIdealDef_138 D (D.core_arithmetic_eq_of_matrix_lem_476 M) fun _ u => matrix_linear_iff_lem_886 lv (polynomial_rings_eq_lem_90 lv u)
  have abelianHeightsDef_260 := (linear_recurrence_iff_lem_94.1 w.1).1
  refine linear_recurrence_iff_lem_94.2 ⟨abelianHeightsDef_260, fun q hq n => ?_⟩
  obtain ⟨g, g1, g2, coreArithmeticDef_2204⟩ := (linear_recurrence_iff_lem_94.1 ((c W).2 w)).2 q hq n
  obtain ⟨b, -, l, -⟩ := id g1
  obtain ⟨j, h, ideal_zmod_eventually_lem, h1, h2, h3⟩ := B.matrix_linear_prop_lem_1924 q hq
  have linear_recurrence_eq_lem_476 := B.polynomial_rings_iff_lem_218.1.ne'
  have a := artinGaloisDef_14 fl hc co core_arithmetic_le_lem_6338 val_fld_3436 fr ch ho poly_prop_of_coeff_lem_4 abelianHeightsDef_526 it B (u := g ^ k) ⟨(finrankDef_12 D).pow_mem (s g1) k, fun γ u =>
    matrix_linear_eq_lem_7852 l k γ (B.polynomial_rings_iff_lem_218.2.2.2.1.1 u)⟩ ideal_zmod_eventually_lem h1 h3 rfl (Sum.elim (θ q) fun _ => 0)
  by_contra z
  obtain ⟨t, t0, x, hx, e⟩ := a (fun R hR => by
    have e : ∀ x : κ → ℂ, eval x (aeval (Sum.elim X fun _ => 0) R) = aeval (Sum.elim x fun _ => 0) R := fun x =>
      (sum_exists_of_mvpoly_poly_lem_4 _ x R).trans (congrArg (eval · R) (_root_.funext (Sum.rec (fun _ => eval_X _) fun _ => map_zero _)))
    rw [← e, ← sum_homogeneousComponent (aeval _ R), map_sum]
    exact Finset.sum_eq_zero fun i _ => by_contra fun v => z ⟨_, ⟨i, _, homogeneousComponent_isHomogeneous i _,
      fun _ => trivial, rfl⟩, v, fun y u => artin_galois_eq_zero_of_mvpoly_poly_lem_8 (fun s s0 => (e _).trans (hR _ ⟨s, s0, y, abelianHeightsDef_260 u,
        Sum.rec (fun _ => by simp) fun _ => by simp [coreArithmeticDef_2204 y u, linear_recurrence_eq_lem_476]⟩)) i⟩) h2
  obtain ⟨γ, u, _, rfl, rfl⟩ := B.sep x hx q hq ⟨t, t0, _root_.funext fun i => by simpa using e (.inl i)⟩
  exact g2 ((l γ u _ hx).trans (mul_eq_zero_of_right _ (by simpa [t0, linear_recurrence_eq_lem_476] using e (.inr ()))))

end PureShimura.MatrixLinearNs806.PolynomialRingsNs860
