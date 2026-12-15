import Proofs.MatrixLinear.MatrixLinearNs2118MvpolyPolyCoeff
import Proofs.PolynomialRings.PolynomialRingsNs860ArtinGaloisEq
import Proofs.PolynomialRings.FinitelyGeneratedOfDegreAbsNeZero
import Proofs.ComplexAnalytic.ZLinearRecurrenceNs138
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.MatrixLinearNs2118
open Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs1676.MatrixLinearNs2072 MatrixLinearNs2372.CurveReduction MvPolynomial
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 WittSubspaceNs304 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint SchemesCurvesNs450 norm_integral_eq_of_measurable_lem CoreArithmeticNs4008 deriv_eq_zero_lem Int CoreArithmeticNs146 CoreArithmeticNs86 CombinatoricsGraphNs186)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 matrixMatrixDef_4 IsDiffAbsExistsPred)
open AbelianHeightsNs16 (combinatoricsGraphDef_36 IsNcardAbsEqZeroPred CoreArithmeticNs1810)
variable {D : PolynomialRingsNs280} {κ : Type}

theorem co (z : κ → ℂ) (P : MvPolynomial κ ℂ) (d : ℕ) :
    (aeval (fun i => Polynomial.C (z i) * Polynomial.X) P).coeff d = eval z (homogeneousComponent d P) := by
  have e : ∀ P, aeval (fun i => Polynomial.C (z i)) P = Polynomial.C (eval z P) := fun P =>
    (comp_aeval_apply z (Polynomial.CAlgHom (R := ℂ)) P).symm
  conv_lhs => rw [← P.sum_homogeneousComponent]
  simp only [map_sum, CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.artin_galois_eq_of_mvpoly_poly_lem _ _ (homogeneousComponent_isHomogeneous _ P), e, Polynomial.finset_sum_coeff,
    Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]
theorem poly_eq_of_mvpoly_lem_20 (z : κ → ℂ) (l : ℂ) : (Polynomial.evalRingHom l).comp (aeval fun i => Polynomial.C (z i) * Polynomial.X).toRingHom =
    eval (l • z) := ringHom_ext (fun c => by simp) fun i => by simpa using mul_comm _ _
theorem core_arithmetic_eq_zero_lem_70 {p : Polynomial ℂ} (h : ∀ l ≠ 0, p.eval l = 0) : p = 0 :=
  p.eq_zero_of_infinite_isRoot ((Set.finite_singleton 0).infinite_compl.mono h)
theorem tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2 {A : Type} {Y : Set A} {z : A → κ → ℂ} (i : CoreArithmeticNs146 Y z) {P : MvPolynomial κ ℂ}
    (h : ∀ y ∈ Y, ∀ l : ℂ, l ≠ 0 → eval (l • z y) P = 0) : P = 0 := by
  rw [← P.sum_homogeneousComponent]
  exact Finset.sum_eq_zero fun d _ => i d _ (homogeneousComponent_isHomogeneous d P) fun y m => by
    rw [← co, core_arithmetic_eq_zero_lem_70 (p := aeval (fun i => Polynomial.C (z y i) * Polynomial.X) P) fun l n =>
      (RingHom.congr_fun (poly_eq_of_mvpoly_lem_20 _ l) P).trans (h y m l n), Polynomial.coeff_zero]
theorem hint {A : Type} {Y : Set A} {z : A → κ → ℂ} {f : A → ℂ} {k : ℕ} {Q : Polynomial (MvPolynomial κ ℂ)} (m : Q.Monic)
    (h : ∀ y ∈ Y, ∀ l : ℂ, l ≠ 0 → Q.eval₂ (eval (l • z y)) (l ^ k * f y) = 0) : Int Y Set.univ k f z := by
  let c := fun i => homogeneousComponent ((Q.natDegree - i) * k) (Q.coeff i)
  have e : ∀ i, (∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial i (c i)).coeff i = c i := fun i => by
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with l
    · rfl
    · simp only [c, Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega), map_zero]
  have e1 := (e Q.natDegree).trans (show _ = 1 by simp [c, m.coeff_natDegree])
  have l := Polynomial.natDegree_sum_le_of_forall_le (n := Q.natDegree) (Finset.range (Q.natDegree + 1))
    (fun i => Polynomial.monomial i (c i)) fun i a => (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 a))
  refine ⟨_, Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ l e1, fun i => ⟨?_, fun _ => trivial⟩, fun y a => ?_⟩
  · rw [e, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero l (e1.trans_ne one_ne_zero)]
    exact homogeneousComponent_isHomogeneous _ _
  have := congrArg (·.coeff (Q.natDegree * k)) (core_arithmetic_eq_zero_lem_70 (p := Q.eval₂ (aeval fun i => Polynomial.C (z y i) * Polynomial.X).toRingHom
    (Polynomial.monomial k (f y))) fun l n => (Polynomial.hom_eval₂ Q _ (Polynomial.evalRingHom l) _).trans (by
      rw [poly_eq_of_mvpoly_lem_20, Polynomial.coe_evalRingHom, Polynomial.eval_monomial, mul_comm, h y a l n]))
  simp only [Polynomial.eval₂_eq_sum_range, Polynomial.finset_sum_coeff, Polynomial.monomial_pow, Polynomial.coeff_zero] at this
  rw [Polynomial.eval₂_finset_sum, ← this]
  refine Finset.sum_congr rfl fun i t => ?_
  rw [Polynomial.eval₂_monomial, ← co, ← Polynomial.coeff_mul_monomial _ (k * i), mul_comm k, ← add_mul,
    Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 t))]
  rfl
theorem polynomial_rings_iff_lem_290 [Fintype κ] {ι : Type} [Countable ι] (v : ι → κ → ℂ) (h : ∀ β, ∃ i, v i ⬝ᵥ β = 0) : ∃ i, v i = 0 :=
  (nonempty_interior_of_iUnion_of_closed (fun i => (LinearMap.ker (dotProductBilin ℂ ℂ (v i))).closed_of_finiteDimensional)
    (Set.eq_univ_of_forall fun β => Set.mem_iUnion.2 (h β))).imp fun i n => dotProduct_eq_zero _ fun β =>
      (Submodule.eq_top_of_nonempty_interior' _ n).ge (Submodule.mem_top (x := β))
theorem mvpoly_poly_mem_lem_38 (H : Z.MvpolyPolyIdealStruct8) {σ : Type} [Fintype σ] {P : Ideal (MvPolynomial σ ℂ)} (pr : P.IsPrime) {h} (hn : h ∉ P) (i : κ → σ) (j : σ)
    (IsMvpolyPolyCardExistsPred10 : ∀ B : ℝ, ∃ C : ℝ, ∀ y ∈ zeroLocus ℂ P, eval y h ≠ 0 → (∀ a, ‖y (i a)‖ ≤ B) → ‖y j‖ ≤ C) :
    ∃ Q : Polynomial (MvPolynomial κ ℂ), Q.Monic ∧ Q.eval₂ (rename i).toRingHom (X j) ∈ P := by
  obtain ⟨Q, mvpolyPolyDef_182, ev⟩ := H σ P (X j * h) h (Set.range i) pr hn fun B => (IsMvpolyPolyCardExistsPred10 B).imp fun C c y hy ne b => by
    rw [map_mul, mul_div_cancel_right₀ _ ne, eval_X]
    exact c y hy ne fun a => b _ ⟨a, rfl⟩
  let g : Set.range i → κ := fun r => r.2.choose
  have hg : ∀ r, i (g r) = r := fun r => r.2.choose_spec
  refine ⟨Q.map (rename g).toRingHom, mvpolyPolyDef_182.map _, (pr.mem_or_mem (x := h) ?_).resolve_left hn⟩
  rw [← pr.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
  intro y hy
  show eval y _ = 0
  rw [map_mul]
  rcases eq_or_ne (eval y h) 0 with z | ne
  · rw [z, zero_mul]
  have := ev y hy ne
  rw [map_mul, mul_div_cancel_right₀ _ ne, eval_X] at this
  have q : (eval y).comp ((rename i : MvPolynomial κ ℂ →ₐ[ℂ] _).toRingHom.comp (rename g).toRingHom) =
      eval fun r : Set.range i => y r := ringHom_ext (fun _ => by simp) fun r => by simp [hg]
  rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, eval_X, q, this, mul_zero]
theorem cont_eventually_lem_4 {σ : Type} (i : κ → σ) (x : σ → ℂ) (Q : Polynomial (MvPolynomial κ ℂ)) (g : MvPolynomial σ ℂ) :
    eval x (Q.eval₂ (rename i).toRingHom g) = Q.eval₂ (eval (x ∘ i)) (eval x g) := by
  rw [Polynomial.hom_eval₂]; congr 1; exact ringHom_ext (fun _ => by simp) fun r => by simp
theorem core_arithmetic_eq_lem_19028 {e r : ℕ} {F : (Fin e → ℂ) → Fin r → ℂ} {ρ : ℝ} (IsCoreArithmeticExistsPred468 : 0 < ρ) (h : ∀ j, DifferentiableOn ℂ (F · j) (Metric.ball 0 ρ))
    (i : Function.Injective (fderiv ℂ (fun v : Fin (e + 1) → ℂ => (1 + v 0) • F (Fin.tail v)) 0)) :
    ∃ L : Matrix (Fin (e + 1)) (Fin r) ℂ, ∀ P : MvPolynomial _ ℂ, (∀ s : ℂ, s ≠ 0 → ∀ v ∈ Metric.ball 0 ρ,
      eval (L *ᵥ (s • F v)) P = 0) → P = 0 := by
  obtain ⟨L, hL⟩ := (fderiv ℂ _ 0).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  refine ⟨LinearMap.toMatrix' L, fun P PolynomialRingsNs244 => by_contra fun P0 => ?_⟩
  have IsMatrixLinearExistsPred212 : Differentiable ℂ fun v : Fin (e + 1) → ℂ => (Fin.tail v : Fin e → ℂ) := differentiable_pi.2 fun i => differentiable_apply _
  have U : {v : Fin (e + 1) → ℂ | Fin.tail v ∈ Metric.ball 0 ρ} ∈ nhds 0 :=
    IsMatrixLinearExistsPred212.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ IsCoreArithmeticExistsPred468)
  have matrix_linear_eq_lem_6810 : AnalyticAt ℂ (fun v : Fin (e + 1) → ℂ => (1 + v 0) • F (Fin.tail v)) 0 := analyticAt_pi_iff.2 fun j =>
    MatrixLinearNs642.MatrixLinearNs844.matrix_linear_eq_lem_6810 (((differentiable_apply 0).const_add 1).differentiableOn.mul ((h j).comp IsMatrixLinearExistsPred212.differentiableOn fun _ => id)) U
  have mp := ((LinearMap.toContinuousLinearMap L).hasStrictFDerivAt.comp 0 matrix_linear_eq_lem_6810.hasStrictFDerivAt).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 fun v => ⟨v, LinearMap.congr_fun hL v⟩)
  refine mem_closure_iff_frequently.1 (CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.abs_ne_zero_lem_106 P0 _) (mp ▸ Filter.eventually_map.2 ?_)
  filter_upwards [U, ContinuousAt.eventually_ne (g := fun v : Fin (e + 1) → ℂ => 1 + v 0) (y := 0)
    (continuous_const.add (continuous_apply 0)).continuousAt (by simp)] with v v1 v2
  exact not_not.2 ((congrArg (eval · P) (LinearMap.toMatrix'_mulVec L _).symm).trans (PolynomialRingsNs244 _ v2 _ v1))
theorem norm_exists_lem_92 : D.finrankDef_12 ⊤ D.y₀ = deriv_eq_zero_lem D := by rw [PolynomialRingsNs280.finrankDef_12, (eq_top_iff.2 fun _ _ => matrix_linear_mem_lem_2534 : matrixLinearDef_666 ⊤ = ⊤), top_inf_eq]; rfl

theorem polynomial_rings_eq_of_inj_lem_26 (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (con : AbelianHeightsNs16.IsNcardExistsPred28) (it : AbelianHeightsNs16.CoreArithmeticNs1416) (card_norm_prod_iff_lem : AbelianHeightsNs16.IsDiffOnDiffDerivExistsPred4) (ib : Z.MvpolyPolyIdealStruct8) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) {M w k : ℕ} (m0 : 0 < M) (abelian_heights_eq_lem_2914 : 3 ∣ M)
    {Λ : Subgroup (matrixLinearDef_768 D.n)} (artin_galois_mem_lem_526 : IsNcardAbsEqZeroPred D M Λ) (polynomial_rings_lt_lem_158 : 0 < w) [Fintype κ] {z : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} (hz : ∀ i, CoreArithmeticStepNs2 D Λ 1 w (z · i))
    (IsMvpolyPolyCardExistsPred10 : ∀ k f, D.ArtinGaloisNs1316 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : CoreArithmeticStepNs2 D Λ 1 (w * k) f) :
    (∃ I : Fin (deriv_eq_zero_lem D + 1) → κ, CoreArithmeticNs146 D.X fun y => z y ∘ I) ∧ Int D.X Set.univ k f z := by
  simp only [core_arithmetic_iff_lem_556] at hz hf
  obtain ⟨r, θ, 𝒯, B⟩ := poly_prop_of_coeff_lem_4 D M m0 abelian_heights_eq_lem_2914
  obtain ⟨a, a0, matrixLinearDef_580⟩ := B.full
  obtain ⟨T, t1, t2⟩ := B.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ mvpoly_poly_coeff_le_lem_62
  obtain ⟨j₀, matrix_linear_le_lem_2088⟩ := Function.ne_iff.1 (B.model.ne _ mvpoly_poly_coeff_le_lem_62)
  have N : D.ArtinGaloisNs1668 ⊤ D.y₀ := ⟨mvpoly_poly_coeff_le_lem_62, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534⟩
  let S := combinatoricsGraphDef_36 (Sum.elim (Sum.elim (fun _ => a) fun _ : Unit => w * k) fun _ => w)
    (fun y => Sum.elim (Sum.elim (θ y) fun _ => f y) (z y)) D.X
  let ι : Fin r → (Fin r ⊕ Unit) ⊕ κ := fun j => .inl (.inl j)
  have p : (vanishingIdeal ℂ S).IsPrime := AbelianHeightsNs16.prime_eventually_lem _ (by
    rintro ((i | i) | i); exacts [(B.artin_galois_prop_lem_1672 i).1, hf.1.1, (hz i).1.1]) (complex_analytic_eq_zero_of_mvpoly_poly_lem_12 core_arithmetic_le_lem_6338 D) ⟨_, mvpoly_poly_coeff_le_lem_62⟩
  choose C hC using fun j => IsMvpolyPolyCardExistsPred10 a _ (mul_comm a w ▸ (matrixLinearDef_580 w fun y => θ y j ^ w).2 ⟨X j ^ w, by
    simpa using (isHomogeneous_X ℂ j).pow w, fun _ _ => by simp⟩)
  have linear_recurrence_eq_lem_486 : ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ S), eval x (X (ι j₀) * ∏ i ∈ T, X (ι i)) ≠ 0 → ∃ (s : ℂ), ∃ y ∈ D.X,
      x ∘ ι = s • θ y ∧ ∀ i, x (.inr i) ^ a = s ^ w * z y i ^ a := fun x x1 core_arithmetic_le_lem_5742 => by
    simp only [map_mul, map_prod, eval_X] at core_arithmetic_le_lem_5742
    choose s s0 y core_arithmetic_le_lem_1694 y2 using fun β : κ → ℂ => con D M _ θ 𝒯 m0 abelian_heights_eq_lem_2914 B a w Λ ⊤ D.y₀ (fun y => ∑ i, z y i ^ a * β i)
      (artin_galois_lt_of_sum_lem _ fun i => (CoreArithmeticNs3660 D).mul_mem ((CoreArithmeticNs3660 D).pow_mem (hz i).1 a) ((CoreArithmeticNs3660 D).algebraMap_mem _)) ⟨a0, matrixLinearDef_580⟩ artin_galois_mem_lem_526 (fun γ g y m => by
        simp only [(hz _).2 γ g y m, Finset.mul_sum, mul_pow, ← pow_mul, mul_assoc, mul_comm a w]) N
      (fun o => eval x (Sum.elim (fun j => X (ι j)) (fun _ => ∑ i, X (.inr i) ^ a * MvPolynomial.C (β i)) o)) (fun F q =>
        (comp_aeval_apply _ (aeval x) F).symm.trans (x1 _ fun x' ⟨s, s0, y, m, e⟩ => (comp_aeval_apply _ (aeval x') F).trans
          (q _ ⟨s ^ a, pow_ne_zero _ s0, y, ⟨m, matrix_linear_mem_lem_2534⟩, by
            rintro (j | j) <;> simp [e, ι, Finset.mul_sum, mul_pow, ← pow_mul, mul_assoc, mul_comm a w]⟩)))
      (fun z => left_ne_zero_of_mul core_arithmetic_le_lem_5742 (by simpa using congrFun z j₀)) ⟨T, t1, by simpa using right_ne_zero_of_mul core_arithmetic_le_lem_5742⟩
    have e : ∀ β, x ∘ ι = s β • θ (y β) := fun β => funext fun j => by simpa using y2 β (.inl j)
    haveI : Countable (matrixLinearDef_768 D.n) := Function.Injective.countable (β := Fin D.n → Fin D.n → ℤ) (Units.val_injective (α := CoreArithmeticNs1920 D.n ℤ))
    obtain ⟨⟨γ, β⟩, q⟩ := polynomial_rings_iff_lem_290 (ι := {γ : matrixLinearDef_768 D.n // ∃ β, y β = arithmeticAction γ (y 0)}) (fun γ i => x (.inr i) ^ a -
        s γ.2.choose ^ w * z (y γ.2.choose) i ^ a) fun β => by
      obtain ⟨γ, -, g⟩ := (B.sep _ (core_arithmetic_le_lem_1694 0).1 _ (core_arithmetic_le_lem_1694 β).1).1 ⟨(s β)⁻¹ * s 0, mul_ne_zero (inv_ne_zero (s0 β)) (s0 0), by
        rw [mul_smul, ← e, e β, inv_smul_smul₀ (s0 β)]⟩
      refine ⟨⟨γ, β, g⟩, ?_⟩
      have u := (Exists.choose_spec (⟨β, g⟩ : ∃ β, y β = arithmeticAction γ (y 0))).trans g.symm
      generalize Exists.choose _ = β' at u ⊢
      have v := y2 β (.inr ())
      rw [u, smul_left_injective ℂ (B.model.ne _ (core_arithmetic_le_lem_1694 β).1) (show s β' • θ (y β) = s β • θ (y β) by rw [← e, ← u, ← e])]
      simpa [dotProduct, sub_mul, Finset.mul_sum, mul_assoc, sub_eq_zero] using v
    exact ⟨_, _, (core_arithmetic_le_lem_1694 _).1, e _, fun i => sub_eq_zero.1 (congrFun q i)⟩
  have linear_recurrence_eq_lem_500 : ∀ B : ℝ, ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ S), eval x (X (ι j₀) * ∏ i ∈ T, X (ι i)) ≠ 0 → (∀ i, ‖x (.inr i)‖ ≤ B) →
      ‖x ∘ ι‖ ≤ 1 + ‖C‖ * |B| ^ a := fun B x x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
    obtain ⟨s, y, m, e, e'⟩ := linear_recurrence_eq_lem_486 x x1 core_arithmetic_le_lem_5742
    obtain ⟨ρ, q⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w) a0
    have u : ‖ρ • z y‖ ≤ |B| := (pi_norm_le_iff_of_nonneg (abs_nonneg B)).2 fun i => le_trans (le_of_pow_le_pow_left₀ a0.ne'
      (norm_nonneg _) (by rw [← norm_pow, ← norm_pow, e', ← q, ← mul_pow]; rfl)) ((core_arithmetic_le_lem_5916 i).trans (le_abs_self B))
    have v : ‖(x ∘ ι) j‖ ^ w ≤ ‖C‖ * |B| ^ a := by
      rw [e, Pi.smul_apply, ← norm_pow, smul_eq_mul, mul_pow, ← q, norm_mul, norm_pow]
      refine (mul_le_mul_of_nonneg_left (hC j y m) (by positivity)).trans ?_
      rw [mul_left_comm, ← mul_pow, ← norm_smul]
      exact mul_le_mul ((le_abs_self _).trans (norm_le_pi_norm C j)) (pow_le_pow_left₀ (norm_nonneg _) u a) (by positivity) (norm_nonneg _)
    exact (le_total _ 1).elim (fun l => l.trans (le_add_of_nonneg_right (by positivity)))
      fun l => ((le_self_pow₀ l polynomial_rings_lt_lem_158.ne').trans v).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨R, r1, r2⟩ := it D M _ θ 𝒯 m0 abelian_heights_eq_lem_2914 B a (w * k) Λ _ ((CoreArithmeticNs3660 D).pow_mem hf.1 a) ⟨a0, matrixLinearDef_580⟩ artin_galois_mem_lem_526 fun γ g y m => by
    rw [Pi.pow_apply, hf.2 γ g y m, mul_pow, ← pow_mul, mul_comm a]; rfl
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using fun o => mvpoly_poly_mem_lem_38 ib p (h := X (ι j₀) * ∏ i ∈ T, X (ι i)) (fun z => mul_ne_zero matrix_linear_le_lem_2088 t2 (by
      simpa [ι] using z _ ⟨1, one_ne_zero, _, mvpoly_poly_coeff_le_lem_62, fun _ => rfl⟩)) Sum.inr o fun B => by
    rcases o with (j | j) | j
    · exact ⟨_, fun x x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 => (norm_le_pi_norm (x ∘ ι) j).trans (linear_recurrence_eq_lem_500 B x x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916)⟩
    · obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Fin r → ℂ) (1 + ‖C‖ * |B| ^ a)).bddAbove_image (f := fun v =>
        (R.natDegree + 1) * (1 + ∑ i ∈ Finset.range R.natDegree, ‖eval v (R.coeff i)‖) * ‖eval v 1‖) (Continuous.continuousOn
          ((continuous_const.mul (continuous_const.add (continuous_finset_sum _ fun i _ => (continuous_eval _).norm))).mul
            (continuous_eval _).norm))
      refine ⟨K, fun x x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 => (IsMvpolyPolyCoeffNeZeroPred r1 a0 ?_).trans (hK ⟨_, mem_closedBall_zero_iff.2 (linear_recurrence_eq_lem_500 B x x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916), rfl⟩)⟩
      rw [one_pow, Polynomial.scaleRoots_one, ← eval_X (f := x) (.inl (.inr j)), ← map_pow, ← cont_eventually_lem_4]
      refine x1 _ fun x' ⟨s, _, y, m, e⟩ => (cont_eventually_lem_4 ι x' R _).trans ?_
      rw [← r2 (s ^ a) y m, Polynomial.eval_map, show x' ∘ ι = s ^ a • θ y from funext fun j => e _, map_pow, eval_X, e, mul_pow,
        pow_right_comm]
      rfl
    · exact ⟨B, fun _ _ _ x => x j⟩
  refine ⟨by_contra fun n => ?_, hint (witt_subspace_eq_lem_336 (.inl (.inr ()))) fun y m l convexMeasureDef_642 => ?_⟩
  swap
  · obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l polynomial_rings_lt_lem_158
    have := (cont_eventually_lem_4 _ _ _ _).symm.trans (core_arithmetic_exists_lem_182 (.inl (.inr ())) _ ⟨s, fun z => convexMeasureDef_642 (by rw [z, zero_pow polynomial_rings_lt_lem_158.ne']), y, m, fun _ => rfl⟩)
    rw [eval_X] at this
    rw [← pow_mul]
    exact this
  have rk : AbelianHeightsNs16.PolynomialRingsNs2058 S (deriv_eq_zero_lem D) := AbelianHeightsNs16.finrank_prop_lem_6 p Sum.inr (fun o => AbelianHeightsNs16.matrix_linear_prop_lem_304 _ _ (Q o) (witt_subspace_eq_lem_336 o) (by
      have e : (aeval (R := ℂ) fun i => Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (X (Sum.inr i))).toRingHom =
          (Ideal.Quotient.mk _).comp (rename Sum.inr).toRingHom := ringHom_ext
        (fun c => (aeval_C _ c).trans (congrArg (Ideal.Quotient.mk _) (rename_C _ c)).symm)
        fun i => (aeval_X _ i).trans (congrArg (Ideal.Quotient.mk _) (rename_X _ i)).symm
      rw [e, Ideal.Quotient.mkₐ_eq_mk, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
      exact core_arithmetic_exists_lem_182 o)) fun I => by_contra fun c => n ⟨I, fun j P g v => by_contra fun o => c ⟨P, o, fun x ⟨s, _, y, m, e⟩ => by
        rw [show (fun i => x (.inr (I i))) = s ^ w • z y ∘ I from funext fun i => e _, AbelianHeightsNs16.polynomial_rings_eq_of_mvpoly_poly_lem_856 g, v y m, mul_zero]⟩⟩
  obtain ⟨ρ, Φ, IsCoreArithmeticExistsPred468, -, c1, c2, matrix_linear_eq_lem_12938⟩ := card_norm_prod_iff_lem D M _ θ 𝒯 m0 abelian_heights_eq_lem_2914 B ⊤ _ N
  obtain ⟨L, hL⟩ := core_arithmetic_eq_lem_19028 (F := fun v => θ (Φ v)) IsCoreArithmeticExistsPred468 (fun j => c2 _ (B.artin_galois_prop_lem_1672 j).1) (matrix_linear_eq_lem_12938 1 one_ne_zero)
  obtain ⟨P, P0, PolynomialRingsNs244⟩ := (norm_exists_lem_92.symm ▸ rk : AbelianHeightsNs16.PolynomialRingsNs2058 S (D.finrankDef_12 ⊤ D.y₀)) fun i => ∑ j, MvPolynomial.C (L i j) * X (ι j)
  refine P0 (hL P fun l convexMeasureDef_642 v v1 => ?_)
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l a0
  refine Eq.trans ?_ ((comp_aeval_apply _ (aeval _) P).symm.trans (PolynomialRingsNs244 _ ⟨s, fun z => convexMeasureDef_642 (by
    rw [z, zero_pow a0.ne']), _, (c1 _ v1).1, fun _ => rfl⟩))
  refine congrArg (eval · P) (funext fun i => ?_)
  simp only [map_sum, map_mul, aeval_C, aeval_X, ι, Sum.elim_inl]
  rfl
theorem matrix_linear_ne_zero_lem_266 {Γ : Subgroup (matrixLinearDef_768 D.n)} {Y M : ℕ} (L : ConvexMeasureCellNs8 D Γ Y) (m : 3 ∣ M) : IsNcardAbsEqZeroPred D M (Γ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M) := ⟨inf_le_right, ⟨by
  change Subgroup.relIndex _ _ ≠ 0
  rw [Subgroup.inf_relIndex_right]
  exact fun z => L.2.1.ne' (Subgroup.relIndex_eq_zero_of_le_right (Subgroup.closure_mono fun _ h =>
    ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 m).trans (h.2 i j)⟩) z)⟩⟩
theorem matrix_linear_le_lem_1314 {Γ Γ' : Subgroup (matrixLinearDef_768 D.n)} {Y Y' : ℕ} (L : ConvexMeasureCellNs8 D Γ Y) (L' : ConvexMeasureCellNs8 D Γ' Y') : ConvexMeasureCellNs8 D (Γ ⊓ Γ') (Y * Y') :=
  ⟨inf_le_left.trans L.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero L.2.1.ne' L'.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (Nat.mul_le_mul L.2.2 L'.2.2)⟩
theorem matrix_linear_eq_lem_10288 {Γ Γ' : Subgroup (matrixLinearDef_768 D.n)} {l k f} (h : CoreArithmeticStepNs2 D Γ l k f) (m : Γ' ≤ Γ) : CoreArithmeticStepNs2 D Γ' l k f := ⟨h.1, fun γ g => h.2 γ (m g)⟩
variable (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (con : AbelianHeightsNs16.IsNcardExistsPred28) (it : AbelianHeightsNs16.CoreArithmeticNs1416) (card_norm_prod_iff_lem : AbelianHeightsNs16.IsDiffOnDiffDerivExistsPred4) (ib : Z.MvpolyPolyIdealStruct8) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992)
include poly_prop_of_coeff_lem_4 con it card_norm_prod_iff_lem ib core_arithmetic_le_lem_6338
theorem matrix_linear_eq_lem_822 : IsNormExistsPred60 := fun D Γ Y w κ _ z _ L polynomial_rings_lt_lem_158 hz IsMvpolyPolyCardExistsPred10 =>
  have k := fun Γ' Y' k f (L' : ConvexMeasureCellNs8 D Γ' Y') (h : CoreArithmeticStepNs2 D Γ' 1 (w * k) f) => polynomial_rings_eq_of_inj_lem_26 poly_prop_of_coeff_lem_4 con it card_norm_prod_iff_lem ib core_arithmetic_le_lem_6338 three_pos dvd_rfl
    (matrix_linear_ne_zero_lem_266 (matrix_linear_le_lem_1314 L L') dvd_rfl) polynomial_rings_lt_lem_158 (fun i => matrix_linear_eq_lem_10288 (hz i) (inf_le_left.trans inf_le_left)) IsMvpolyPolyCardExistsPred10
      (matrix_linear_eq_lem_10288 h (inf_le_left.trans inf_le_right))
  ⟨(k Γ Y 0 0 L matrix_linear_le_lem_686).1, fun Γ' Y' j f L' h => (k Γ' Y' j f L' h).2⟩
theorem log_supp_eq_of_matrix_lem (abelianHeightsDef_526 : AbelianHeightsNs16.IsComplexAnalyticEqPred316) : IsMatrixNormExistsPred := fun D M w r z m0 abelian_heights_eq_lem_2914 polynomial_rings_lt_lem_158 hz IsMvpolyPolyCardExistsPred10 => by
  haveI : Nonempty D.X := ⟨⟨_, mvpoly_poly_coeff_le_lem_62⟩⟩
  obtain ⟨m, η, C, C0, h1, h2, h3⟩ := CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.mvpoly_poly_submodule_exists_lem_4 r fun i (y : D.X) => z y i
  choose A hA using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h1 i)
  have e : ∀ y : D.X, (fun i => η i y) = of A *ᵥ z y := fun y => funext fun i => by rw [← hA, Finset.sum_apply]; rfl
  have s : ∀ i, CoreArithmeticStepNs2 D (D.core_arithmetic_eq_of_matrix_lem_476 M) 1 w fun y => (of A *ᵥ z y) i := fun i => core_arithmetic_iff_lem_556.2 ⟨artin_galois_lt_of_sum_lem Finset.univ fun j =>
    (CoreArithmeticNs3660 D).smul_mem (hz j).1 (A i j), fun γ q y m => by
      beta_reduce
      rw [show z (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ w • z y from funext fun j => (hz j).2 γ q y m, mulVec_smul]; rfl⟩
  have i : CoreArithmeticNs146 D.X fun y => of A *ᵥ z y := fun j P p v => h3 j P p (funext fun y => by rw [CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.mvpoly_poly_submodule_exists_lem_14, e, v y y.2]; rfl)
  have k := fun Γ Y k f (L : ConvexMeasureCellNs8 D Γ Y) (h : CoreArithmeticStepNs2 D Γ 1 (w * k) f) => polynomial_rings_eq_of_inj_lem_26 poly_prop_of_coeff_lem_4 con it card_norm_prod_iff_lem ib core_arithmetic_le_lem_6338 m0 abelian_heights_eq_lem_2914 (matrix_linear_ne_zero_lem_266 L abelian_heights_eq_lem_2914) polynomial_rings_lt_lem_158
    (fun i => matrix_linear_eq_lem_10288 (s i) inf_le_right) (fun k f h => (IsMvpolyPolyCardExistsPred10 k f h).elim fun K q => ⟨|K| * C ^ k, fun y a => (q y a).trans (by
      rw [mul_assoc, ← mul_pow, ← e ⟨y, a⟩]
      exact mul_le_mul (le_abs_self K) (pow_le_pow_left₀ (norm_nonneg _) (h2 ⟨y, a⟩) k) (by positivity) (abs_nonneg K))⟩)
    (matrix_linear_eq_lem_10288 h inf_le_left)
  have L : ConvexMeasureCellNs8 D (D.core_arithmetic_eq_of_matrix_lem_476 3) 1 := ⟨le_rfl, by simp⟩
  obtain ⟨⟨I, hI⟩, -⟩ := k _ _ 0 0 L matrix_linear_le_lem_686
  obtain rfl : m = deriv_eq_zero_lem D + 1 := le_antisymm (le_of_not_gt fun l => by
    obtain ⟨R, MatrixLinearNs1918, ArtinGaloisNs1956⟩ := (norm_exists_lem_92 ▸ MatrixLinearNs806.PolynomialRingsNs860.finrank_le_of_nat_deg_lem_4 poly_prop_of_coeff_lem_4 abelianHeightsDef_526 it (complex_analytic_eq_zero_of_mvpoly_poly_lem_12 core_arithmetic_le_lem_6338 D) m0 abelian_heights_eq_lem_2914 (matrix_linear_ne_zero_lem_266 L abelian_heights_eq_lem_2914) polynomial_rings_lt_lem_158 (b := fun _ => 1) fun i =>
      core_arithmetic_iff_lem_556.1 (matrix_linear_eq_lem_10288 ((mul_one w).symm ▸ s i) inf_le_right)) fun j => X (Fin.castLE l j)
    exact MatrixLinearNs1918 (rename_injective _ (Fin.castLE_injective l) ((tot_deg_abs_eq_zero_of_mvpoly_poly_lem_2 i fun y a t t0 => (eval_rename _ _ _).trans (Eq.trans
      (congrArg (eval · R) (funext fun j => by simp)) ((comp_aeval_apply _ (aeval _) R).symm.trans (ArtinGaloisNs1956 _ ⟨t, t0, y, a, fun j => rfl⟩)))).trans
      (map_zero _).symm))) (by
    simpa using Fintype.card_le_of_injective I fun a b q => X_injective (sub_eq_zero.1 (hI 1 _ ((isHomogeneous_X ℂ a).sub
      (isHomogeneous_X ℂ b)) fun y _ => by simp [q])))
  exact ⟨of A, i, fun Γ Y j f L h => (k Γ Y j f L h).2⟩
end PureShimura.MatrixLinearNs1676.MatrixLinearNs2118
