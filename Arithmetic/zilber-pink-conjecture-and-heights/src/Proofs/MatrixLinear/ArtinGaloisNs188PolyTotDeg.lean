import Proofs.PolynomialRings.PolynomialRingsNs1402CoreArithmeticNs1934
import Proofs.WittSubspace.KSumIff54
import Proofs.PolynomialRings.MatrixLinearNs2118PolynomialRingsLt

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.ArtinGaloisNs188
open PureShimura Matrix MvPolynomial PureShimura.W PureShimura.W.PolynomialRingsNs1122 PureShimura.PolynomialRingsNs1568 PureShimura.PolynomialRingsNs1568.A PureShimura.PolynomialRingsNs1568.K Filter Topology
open MatrixLinearNs2372 (ConvexMeasureNs1122)

theorem poly_tot_deg_sum_eq_zero_lem_2 {Y κ : Type} {X : Set Y} {s : Y → κ → ℂ} {p : κ → ℂ} (h : CoreArithmeticNs1934 X s p) : p ∈ MatrixLinearNs332 X 1 s := fun P hP => by
  rw [← P.sum_homogeneousComponent, map_sum]
  refine Finset.sum_eq_zero fun j hj => h j _ (homogeneousComponent_isHomogeneous j P) fun y hy => ?_
  have e : (∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval (s y) (homogeneousComponent i P))) = 0 :=
    Polynomial.funext fun l => by
      have := hP _ ⟨y, hy, l, rfl⟩
      rw [← P.sum_homogeneousComponent, map_sum] at this
      rw [Polynomial.eval_finset_sum, Polynomial.eval_zero, ← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_monomial, mul_comm]
      exact (ArtinGaloisNs3004.tensorLiouvilleDef_6 (RingHom.id ℂ) (homogeneousComponent_isHomogeneous i P) l _).symm
  have := congrArg (·.coeff j) e
  simpa only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', hj, if_true, Polynomial.coeff_zero] using this

variable {D : PolynomialRingsNs280} {M w : ℕ} {σ : Type} [Fintype σ] {u : IsPolynomialRingsEqPred490 D.n ℝ → σ → ℂ} {β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ} {cd : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D) → ℂ}
theorem matrixLinearDef_496 (polynomial_rings_lt_lem_158 : 0 < w) {e : ℕ} {L : Matrix (Fin e) σ ℂ} (it : ∀ k f, D.ArtinGaloisNs1316 M (w * k) f → Int D.X Set.univ k f fun y => L *ᵥ u y)
    {κ : Type} {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {k : ℕ} (val_fld_632 : ∀ i, D.ArtinGaloisNs1316 M (k * 1) (θ · i)) {v : σ → ℂ} (core_arithmetic_eq_lem_15176 : v ∈ MatrixLinearNs332 D.X 1 u) :
    ∃ v' ∈ MatrixLinearNs332 D.X (Sum.elim (fun _ => w * 1) fun _ => k) fun y => Sum.elim (u y) (θ y), ∀ o, eval v' (X (.inl o)) = v o := by
  have := up (Y := D.X) (w := Sum.elim (fun _ => w * 1) fun _ : κ => k) (u := fun y => Sum.elim (u y) (θ y))
    fun o : σ => (X (Sum.inl o) : MvPolynomial (σ ⊕ κ) ℂ)
  refine this (fun T hT hs => gen T fun o => ?_) v fun F hF => core_arithmetic_eq_lem_15176 F ?_
  · cases o with
    | inl o => exact hs o
    | inr i =>
      refine witt_subspace_eq_lem_2496 hT polynomial_rings_lt_lem_158 ?_
      rw [← map_pow (ConvexMeasureNs736 D.X _ _)]
      refine matrix_linear_mem_of_mvpoly_poly_lem_196 (a := w) (k := k) (g := fun j : Fin e => ∑ o, L j o • (X (Sum.inl o) : MvPolynomial (σ ⊕ κ) ℂ)) (fun j => ?_) ?_ ?_ hT
        fun j => ?_
      · refine (weightedHomogeneousSubmodule ℂ _ w).sum_mem fun o _ => Submodule.smul_mem _ _ ?_
        exact (congrArg _ (mul_one w)).mp (isWeightedHomogeneous_X ℂ (Sum.elim (fun _ : σ => w * 1) fun _ : κ => k) (.inl o))
      · have := (isWeightedHomogeneous_X ℂ (Sum.elim (fun _ : σ => w * 1) fun _ : κ => k) (.inr i)).pow w
        rwa [Sum.elim_inr, smul_eq_mul] at this
      · have := mvpoly_poly_weighted_homog_eq_lem_16 (val_fld_632 i) w
        rw [mul_one] at this
        simp only [map_pow, map_sum, smul_eval, eval_X, Sum.elim_inl, Sum.elim_inr]
        exact it k _ this
      · rw [map_sum]
        exact T.sum_mem fun o _ => (map_smul (ConvexMeasureNs736 D.X _ _) _ _).symm ▸ T.smul_mem (hs o) _
  · rintro _ ⟨y, hy, l, rfl⟩
    obtain ⟨l, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l polynomial_rings_lt_lem_158
    have := cont_iff_lem.1 hF _ ⟨y, hy, l, rfl⟩
    rw [sum_exists_of_mvpoly_poly_lem_4] at this
    simpa only [eval_X, Sum.elim_inl, pow_mul, Pi.one_apply] using this
theorem IsAbsExistsPred156 (c : MatrixLinearNs1998 D β cd) (deriv_norm_integral_le_lem_2 : MvpolyPolyIdealStruct6) {r' : ℕ} {θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r' → ℂ} {𝒯} (b : D.Base M θ 𝒯) (polynomial_rings_lt_lem_158 : 0 < w) (polynomial_rings_iff_lem_218 : ∀ o, D.ArtinGaloisNs1316 M w (u · o))
    {e : ℕ} {L : Matrix (Fin e) σ ℂ} (it : ∀ k f, D.ArtinGaloisNs1316 M (w * k) f → Int D.X Set.univ k f fun y => L *ᵥ u y) (n0 : u D.y₀ ≠ 0) :
    MatrixLinearNs332 D.X 1 u ⊆ closure (ArtinGaloisNs2926 D.X 1 u) := by
  classical
  intro v core_arithmetic_eq_lem_15176
  obtain ⟨k, linear_recurrence_eq_lem_476, hk⟩ := b.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero linear_recurrence_eq_lem_476.ne'
  have val_fld_632 : ∀ i, D.ArtinGaloisNs1316 M ((k + 1) * 1) (θ · i) := fun i => (hk 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X _).symm⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 n0
  have S : PolynomialRingsNs1568.K.PolynomialRingsNs2078 M w (fun y (_ : Fin 1) => u y i) 1 u fun _ => i := ⟨fun o => (mul_one w).symm ▸ polynomial_rings_iff_lem_218 o, fun _ => rfl, fun _ _ => rfl⟩
  set w' : σ ⊕ Fin r' → ℕ := Sum.elim (fun _ => w * 1) fun _ => k + 1 with hw'
  set u' : IsPolynomialRingsEqPred490 D.n ℝ → σ ⊕ Fin r' → ℂ := fun y => Sum.elim (u y) (θ y) with hu'
  have := c.matrix_linear_prop_of_mvpoly_poly_lem_2 (M := M) (k := 1) (wt := w') (u := u') fun o => by
    cases o
    · rw [one_mul]; exact S.polynomial_rings_iff_lem_218 _
    · rw [mul_comm]; exact val_fld_632 _
  obtain ⟨v', v1, v2⟩ := matrixLinearDef_496 polynomial_rings_lt_lem_158 it val_fld_632 core_arithmetic_eq_lem_15176
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (b.model.ne _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62)
  obtain ⟨T, t1, t2⟩ := b.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62
  have h1 := deriv_norm_integral_le_lem_2 _ _ (RingHom.ker_isPrime (ConvexMeasureNs736 D.X w' u')) (X (.inl i) * X (.inr j) * ∏ i ∈ T, X (.inr i)) (fun h => by
    have := cont_iff_lem.1 h _ ⟨_, CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62, 1, rfl⟩
    simp only [map_mul, map_prod, eval_X, one_pow, one_mul, hu', Sum.elim_inl, Sum.elim_inr] at this
    exact mul_ne_zero (mul_ne_zero hi hj) t2 this) (show v' ∈ _ from fun P hP => v1 P (cont_iff_lem.1 hP))
  rw [show v = v' ∘ .inl from funext fun o => (v2 o).symm.trans (eval_X _)]
  refine map_mem_closure (f := fun x : σ ⊕ Fin r' → ℂ => x ∘ .inl) (by fun_prop) h1 fun x hx => ?_
  have h2 := hx.2
  simp only [map_mul, map_prod, eval_X] at h2
  exact witt_subspace_mem_of_mvpoly_poly_lem_92 S b.model (fun j f => (hk j f).1) (fun P hP => hx.1 P (cont_iff_lem.2 hP)) (i := 0) (left_ne_zero_of_mul (left_ne_zero_of_mul h2) :)
    (fun e => right_ne_zero_of_mul (left_ne_zero_of_mul h2) (congrFun e j)) ⟨T, t1, right_ne_zero_of_mul h2⟩

theorem val_iff_lem_392 : IsPolynomialRingsEqPred524 := fun bs deriv_norm_integral_le_lem_2 matrix_linear_le_of_matrix_lem_2 f1 D M w κ _ s M0 d3 polynomial_rings_lt_lem_158 ⟨polynomial_rings_iff_lem_218, matrixLinearDef_510⟩ => by
  obtain ⟨r', θ, 𝒯, b⟩ := bs D M M0 d3
  obtain ⟨β, hβ⟩ := (matrix_linear_le_of_matrix_lem_2 D).1
  obtain ⟨cd, c⟩ := ex matrix_linear_le_of_matrix_lem_2 hβ
  have nz : ∀ y ∈ D.X, s y ≠ 0 := fun y hy e => by
    obtain ⟨k, linear_recurrence_eq_lem_476, hk⟩ := b.full
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (b.model.ne y hy)
    obtain ⟨C, h⟩ := matrixLinearDef_510 k _ (mul_one k ▸ mvpoly_poly_weighted_homog_eq_lem_16 ((hk 1 (θ · j)).2 ⟨X j, isHomogeneous_X _ j, fun _ _ => (eval_X _).symm⟩) w)
    have := h y hy
    rw [e, norm_zero, zero_pow linear_recurrence_eq_lem_476.ne', mul_zero, norm_le_zero_iff] at this
    exact pow_ne_zero w hj this
  let e := Fintype.equivFin κ
  obtain ⟨L, l1, sqrtNormIntegralDef⟩ := f1 D M w _ (fun y => s y ∘ e.symm) M0 d3 polynomial_rings_lt_lem_158 (fun _ => polynomial_rings_iff_lem_218 _) fun k f h => (matrixLinearDef_510 k f h).imp fun C h y hy => by
    rw [e.symm.surjective.pi_norm_comp]; exact h y hy
  have eL : (fun y => L *ᵥ (s y ∘ e.symm)) = fun y => L.submatrix id e *ᵥ s y := funext fun y => (submatrix_mulVec_equiv L (s y) id e).symm
  rw [eL] at l1 sqrtNormIntegralDef
  refine ⟨nz, ⟨_, l1⟩, fun a p ε K linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 hp e0 => ?_⟩
  have matrix_linear_le_lem_368 : ContinuousOn s K := (continuousOn_pi.2 fun i => c.cont_eq_lem (polynomial_rings_iff_lem_218 i).1.1).mono linear_recurrence_eq_lem_486
  obtain ⟨δ, δ0, hδ⟩ := linear_recurrence_eq_lem_500.exists_forall_le' matrix_linear_le_lem_368.norm fun k hk => norm_pos_iff.2 (nz k (linear_recurrence_eq_lem_486 hk))
  have hO : IsOpen {x : κ → ℂ | ε * ‖x‖ < ‖a ⬝ᵥ x‖ ∧ ‖x‖ < ‖p‖ + 1} :=
    (isOpen_lt (f := fun x : κ → ℂ => ε * ‖x‖) (g := fun x => ‖a ⬝ᵥ x‖) (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (f := fun x : κ → ℂ => ‖x‖) continuous_norm continuous_const)
  have hC := (linear_recurrence_eq_lem_500.prod (isCompact_closedBall (0 : ℂ) ((‖p‖ + 1) / δ))).image_of_continuousOn
    (f := fun q => q.2 • s q.1) (continuousOn_snd.smul (matrix_linear_le_lem_368.comp continuousOn_fst fun q hq => hq.1))
  obtain ⟨q, hq, eq⟩ := hC.isClosed.closure_subset_iff.2 (by
    rintro _ ⟨⟨a1, a2⟩, y, hy, l, rfl⟩
    rw [show (fun o => l ^ (1 : κ → ℕ) o * s y o) = l • s y from funext fun o => by simp] at a1 a2 ⊢
    obtain ⟨γ, hγ, x, hx, rfl⟩ : y ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) K := by
      by_contra hn
      rw [dotProduct_smul, norm_smul, norm_smul, mul_left_comm] at a1
      exact absurd (mul_le_mul_of_nonneg_left (linear_recurrence_eq_lem_320 y ⟨hy, hn⟩) (norm_nonneg _)) (not_le.2 a1)
    rw [show s (arithmeticAction γ x) = D.detDef_26 (γ.1.map Int.cast) x ^ w • s x from funext fun o => (polynomial_rings_iff_lem_218 o).2 γ hγ x (linear_recurrence_eq_lem_486 hx), smul_smul] at a2 ⊢
    rw [norm_smul] at a2
    exact ⟨(x, _), ⟨hx, mem_closedBall_zero_iff.2 ((le_div_iff₀ δ0).2 ((mul_le_mul_of_nonneg_left (hδ x hx)
      (norm_nonneg _)).trans a2.le))⟩, rfl⟩) (hO.inter_closure ⟨⟨e0, lt_add_one _⟩,
        IsAbsExistsPred156 c deriv_norm_integral_le_lem_2 b polynomial_rings_lt_lem_158 polynomial_rings_iff_lem_218 (fun k f h => sqrtNormIntegralDef _ _ k f (MatrixLinearNs1676.MatrixLinearNs2118.polynomial_rings_prop_lem_952 M0 d3) (MatrixLinearNs1676.MatrixLinearNs2118.core_arithmetic_iff_lem_556.2 h)) (nz _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62) (poly_tot_deg_sum_eq_zero_lem_2 hp)⟩)
  refine ⟨q.1, hq.1, q.2, fun z => ?_, eq.symm⟩
  rw [← eq] at e0
  simp [z] at e0

end PureShimuraBounds.PolynomialRingsNs1402.ArtinGaloisNs188
