import Proofs.MatrixLinear.CanonicalHeightsSubmodule172
import Proofs.MatrixLinear.MatrixLinearNs1078MatrixLinearEq
set_option autoImplicit false

noncomputable section
open Matrix
open Fintype (card)

theorem CanonicalHeights.P.matrix_linear_prop_lem_1014 (core_arithmetic_eq_lem_17394 : CanonicalHeights.IsMatrixLinearLePred100) (hk : CanonicalHeights.IsMatrixLinearExistsPred430) (ql : CanonicalHeights.ArtinGaloisRelNs) (lin : CanonicalHeights.SumStruct4) (mod : CanonicalHeights.ArtinGaloisStruct8) (core_arithmetic_eq_lem_8388 : CanonicalHeights.IsMatrixLinearLePred122) (core_arithmetic_eq_lem_16508 : CanonicalHeights.MatrixLinearStruct84) (tac_step_34 : CanonicalHeights.IsAbsEventuallyPred4) :
    CanonicalHeights.IsMatrixLinearExistsPred404 := by
  intro ι T D _ _ _ k R β x ξ τ m S t U matrix_linear_le_lem_2338 den
  classical
  obtain ⟨L, G, eq, artin_galois_eq_lem_252, -⟩ := mod ι T D k R β x ξ τ m
  have matrix_linear_eq_lem_3360 := (core_arithmetic_eq_lem_8388 ι T D k R β x ξ τ m L G eq).1.2
  have ne : Nonempty ι := Fintype.card_pos_iff.1 (lt_of_lt_of_le two_pos m.le.2.2)
  have matrix_linear_eventually_lem_124 : ∀ a ∈ AddSubgroup.closure S, ArtinGaloisNs2824 k (x a) := fun a h => by
    have c := (tac_step_34 ι T x L eq.convexMeasureDef_696).2 k eq.prop_fld_1972
    induction h using AddSubgroup.closure_induction with
    | mem a h => exact (matrix_linear_le_lem_2338.2.2.1 a h).1
    | zero => exact artin_galois_eq_lem_252
    | add a b _ _ ha hb => exact (c a b ha hb).1
    | neg a _ ha => exact zero_sub a ▸ (c 0 a artin_galois_eq_lem_252 ha).2
  obtain ⟨N, hN⟩ : ∃ N, N = (2 * card ι + 1) ^ card ι := ⟨_, rfl⟩
  have wd : ∀ a ∈ ArtinGaloisJoinNs S N, a ∈ AddSubgroup.closure S := by
    rintro _ ⟨l, -, h, rfl⟩
    exact list_sum_mem fun b c => (h b c).elim (fun d => AddSubgroup.subset_closure d) fun d =>
      neg_mem_iff.1 (AddSubgroup.subset_closure d)
  obtain ⟨γ, w, b, g₀, u₀, hw, IsSubmoduleMatrixMatrixIffPred⟩ := MatrixLinearNs1078.matrixDef_10 (fun a : ArtinGaloisJoinNs S N => x a) fun l convexMeasureDef_642 => by
    obtain ⟨a, ha⟩ := MatrixLinearNs1078.gen x (PolynomialRingsNs2168 x) (fun _ => Iff.rfl) m.matrix_linear_eq_of_mvpoly_poly_lem_274.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 m.matrix_linear_eq_of_mvpoly_poly_lem_274.lin (l ∘ (Fintype.equivFin ι).symm) fun _ => convexMeasureDef_642 _
    by_contra! n
    have e : ∀ (p : ArtinGaloisNs1316 (card ι) ι) (z : ι → Q), (fun q : (Fin (card ι) → ι) × (Fin 0 → ι) => p q.1) ⬝ᵥ sum_iff_lem_44 (prod_eq_lem_2 _ z) (prod_eq_lem_2 0 z) = p ⬝ᵥ prod_eq_lem_2 _ z :=
      fun p z => by simp [dotProduct, Fintype.sum_prod_type, sum_iff_lem_44, prod_eq_lem_2]
    refine ha ((MatrixLinearNs1078.card_prod_le_lem_40 _ _).symm.trans (den a _ _ fun a' h' => (e _ _).symm.trans
      (core_arithmetic_eq_lem_16508 ι ι T x x L L (card ι) 0 _ S eq.convexMeasureDef_696 eq.convexMeasureDef_696 (fun a'' h'' => ?_) a' h')))
    rw [mul_zero, zero_add, one_pow, mul_one, ← hN] at h''
    obtain ⟨j, hj⟩ := n ⟨a'', h''⟩
    exact (e _ _).trans ((MatrixLinearNs1078.card_prod_le_lem_40 _ _).trans (Finset.prod_eq_zero (Finset.mem_univ (Fintype.equivFin ι j))
      (by rw [Function.comp_apply, Equiv.symm_apply_apply]; exact hj)))
  obtain ⟨F, f1, f2, linear_recurrence_eq_lem_228⟩ := lin γ (ι × ι) k (fun q => sum_iff_lem_44 (w q) (x (b q))) fun s q => by
    obtain ⟨y, core_arithmetic_le_lem_1694, c, c0, e⟩ := matrix_linear_eventually_lem_124 _ (wd _ (b q).2)
    refine ⟨q, s c / c, div_ne_zero ((map_ne_zero s).2 c0) c0, funext fun p => ?_⟩
    have a1 : s (y p.2) = y p.2 := s.commutes ⟨_, core_arithmetic_le_lem_1694 p.2⟩
    have a2 : s (w q p.1) = w q p.1 := by rcases hw q p.1 with a | a | a <;> simp [a]
    simp only [Function.comp_apply, sum_iff_lem_44, e, Pi.smul_apply, smul_eq_mul, map_mul, a1, a2]
    field_simp
  have dt : ∀ (P : ι × ι → Q) q, P ⬝ᵥ sum_iff_lem_44 (w q) (x (b q)) = w q ⬝ᵥ (of fun i j => P (i, j)) *ᵥ x (b q) := fun P q => MatrixLinearNs1078.sum_eq_lem_42 P _ _
  obtain ⟨r, hr⟩ : ∃ r, F r ≠ 0 := by
    by_contra! n
    have a := (f2 fun p => g₀ p.1 p.2).1 fun q => (dt _ q).trans ((IsSubmoduleMatrixMatrixIffPred g₀).2 ⟨1, (one_smul _ _).symm⟩ q)
    rw [Submodule.span_eq_bot.2 (Set.forall_mem_range.2 n), Submodule.mem_bot] at a
    exact u₀.ne_zero (Matrix.ext fun i j => congrFun a (i, j))
  obtain ⟨g, hg⟩ : ∃ g : Matrix ι ι Q, g = of fun i j => F r (i, j) := ⟨_, rfl⟩
  have s0 : ∀ q, w q ⬝ᵥ g *ᵥ x (b q) = 0 := fun q => by
    rw [hg, ← dt]
    exact (f2 _).2 (Submodule.subset_span ⟨r, rfl⟩) q
  obtain ⟨c, hc⟩ := (IsSubmoduleMatrixMatrixIffPred g).1 s0
  have c0 : c ≠ 0 := by
    rintro rfl
    exact hr (funext fun p => congrFun (congrFun (hg.symm.trans (hc.trans (zero_smul _ _))) p.1) p.2)
  have u : IsUnit g.det := by
    rw [hc, det_smul]
    exact (pow_ne_zero _ c0).isUnit.mul ((isUnit_iff_isUnit_det _).1 u₀)
  obtain ⟨E, hE⟩ : ∃ E : (ι → Q) ≃ₗ[Q] ι → Q, ∀ y, E y = g *ᵥ y := ⟨g.toLinearEquiv' (invertibleOfIsUnitDet g u), fun _ => rfl⟩
  refine ⟨E, fun y => ?_, ⟨ht (fun p : ι × ι => g⁻¹ p.1 p.2) + Real.log (card ι), fun y => ?_⟩, fun k₁ h₁ a ha => ?_⟩
  · have a1 := (hk ι ι y y).2.2.2.2.2.2.2 g
    have a2 : ht (fun p : ι × ι => g p.1 p.2) ≤ ht (mvpoly_poly_eq_lem (F r)) := (hk _ _ _ _).2.2.2.2.2.1 fun p =>
      .inr ⟨some p, 1, IsOfFinOrder.one, by rw [hg, one_mul]; rfl⟩
    have a3 := linear_recurrence_eq_lem_228 (N ^ 2 * t + U) (add_nonneg (mul_nonneg (sq_nonneg _) matrix_linear_le_lem_2338.1) (zero_le_one.trans matrix_linear_le_lem_2338.2.1)) (fun q => le_trans
      ((hk _ _ (x (b q)) _).2.2.2.2.2.1 fun p => ?_) ((matrix_linear_le_lem_2338.2.2.2 _).trans (add_le_add_left
        ((ql T _ matrix_linear_eq_lem_3360).2.2 S N t matrix_linear_le_lem_2338.1 (fun a h => (matrix_linear_le_lem_2338.2.2.1 a h).2) _ (b q).2) _))) r
    · have polynomial_rings_le_lem_1128 := MatrixLinearNs1078.abelian_heights_le_lem_14 (n := card ι) (by have := m.le.1; omega) (core_arithmetic_eq_lem_17394.2.2.1 0 R (R + 65536) (core_arithmetic_eq_lem_17394.2.1 0 R)) matrix_linear_le_lem_2338.1 matrix_linear_le_lem_2338.2.1
      rw [← hN, zero_add] at polynomial_rings_le_lem_1128
      rw [Fintype.card_prod] at a3
      rw [hE]
      generalize absDef_436 1 R = W at polynomial_rings_le_lem_1128 ⊢
      linarith
    · rcases hw q p.1 with a | a | a
      · exact .inl (by rw [sum_iff_lem_44, a, zero_mul])
      · exact .inr ⟨p.2, 1, IsOfFinOrder.one, by rw [sum_iff_lem_44, a]⟩
      · exact .inr ⟨p.2, -1, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩, by rw [sum_iff_lem_44, a]⟩
  · have a1 := (hk ι ι (g *ᵥ y) y).2.2.2.2.2.2.2 g⁻¹
    rw [mulVec_mulVec, nonsing_inv_mul g u, one_mulVec] at a1
    rw [hE]
    linarith
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ((map_ne_zero_iff E E.injective).2 (eq.convexMeasureDef_696.ne a))
    rw [hE] at hj ⊢
    refine ⟨fun i => (g *ᵥ x a) i / (g *ᵥ x a) j, fun i => h₁ _ ?_ ?_, _, hj, funext fun i => (mul_div_cancel₀ _ hj).symm⟩
    · obtain ⟨y, core_arithmetic_le_lem_1694, d, d0, e⟩ := matrix_linear_eventually_lem_124 a ha
      have a1 : ∀ i, (g *ᵥ y) i ∈ k := fun i => sum_mem fun l _ => mul_mem (by rw [hg]; exact f1 r (i, l)) (core_arithmetic_le_lem_1694 l)
      show (g *ᵥ x a) i / (g *ᵥ x a) j ∈ k
      rw [e, mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ d0]
      exact div_mem (a1 i) (a1 j)
    · rintro s ⟨M, hM⟩
      refine MatrixLinearNs1078.galois_mem_lem_4 s hw s0 (fun g' h' => ?_) (fun q => hM _ (wd _ (b q).2)) (hM a ha) i j
      obtain ⟨c', e⟩ := (IsSubmoduleMatrixMatrixIffPred g').1 h'
      exact ⟨c' / c, by rw [e, hc, smul_smul, div_mul_cancel₀ _ c0]⟩
