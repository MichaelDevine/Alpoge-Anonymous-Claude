import Proofs.MatrixLinear.CanonicalHeightsArtinGaloisNs220
import Proofs.CoreArithmetic.CoreArithmeticNs1952AbelianHeightsLe
set_option autoImplicit false

open CanonicalHeights Matrix in
theorem CanonicalHeights.P.core_arithmetic_le_lem_5018 (core_arithmetic_eq_lem_17394 : CanonicalHeights.IsMatrixLinearLePred100) (hk : CanonicalHeights.IsMatrixLinearExistsPred430) (matrixLinearDef_900 : CanonicalHeights.LogStruct6) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 : CanonicalHeights.IsAbsNeZeroPred40) : CanonicalHeights.IsConvexMeasureEventuallyPred8 := by
  classical
  intro ι T D _ _ _ k R β x ξ τ M H ⟨u, r, F, G, hH, nz, hy⟩
  have c0 : 0 ≤ ht (co F G) := (hk _ _ (co F G) (co F G)).1
  refine ⟨c0.trans hH, fun m a => ?_⟩
  obtain ⟨Δ, h_ne_zero_hyp_52, -, hΔ⟩ := matrix_linear_eq_zero_of_mvpoly_poly_lem_124 ι ι (Fin r) R 4 β F G (by have := M.le.1; omega) nz
  obtain ⟨o, n, t, n0, nR, h1, h2⟩ := M.tor.coreArithmeticDef_1336
  have l1 : n ≤ absDef_436 2 R := nR.trans ((Nat.le_add_right _ _).trans (core_arithmetic_eq_lem_17394.2.1 2 R))
  have sqrtNormIntegralDef : absDef_436 2 R ≤ absDef_436 3 R := core_arithmetic_eq_lem_17394.1 2 3 R R (by omega) le_rfl
  generalize absDef_436 2 R = N at hΔ l1 sqrtNormIntegralDef
  generalize absDef_436 3 R = N' at sqrtNormIntegralDef ⊢
  obtain ⟨l, hl⟩ : ∃ l, u (Pi.single o 1) l ≠ 0 := Function.ne_iff.1 ((LinearEquiv.map_ne_zero_iff u).2 fun e => by simpa using congrFun e o)
  have mvpoly_poly_supp_eq_zero_lem_18 : co F G ≠ 0 := fun e => one_ne_zero (congrFun e none)
  refine CoreArithmeticNs1952.abelian_heights_le_lem_14 n0 l1 sqrtNormIntegralDef c0 hH (matrixLinearDef_900 _ _ _ _ (co F G) (co F G) (Δ * (n * u (Pi.single o 1) l) ^ 3) 3 N (n ^ 3 * N)
    (mul_ne_zero h_ne_zero_hyp_52 (pow_ne_zero 3 (mul_ne_zero (Nat.cast_ne_zero.2 n0.ne') hl))) mvpoly_poly_supp_eq_zero_lem_18 mvpoly_poly_supp_eq_zero_lem_18 (mul_pos (pow_pos n0 3) (n0.trans_le l1)) fun v => ?_)
  have m0 : ∀ {α : Type} (y : α → Q), 0 ≤ val_iff_lem_8 v y := fun y => Real.iSup_nonneg fun _ => v.nonneg _
  have polynomial_rings_lt_lem_158 : ∀ C, 0 ≤ wt v C := fun C => by unfold wt; split_ifs <;> positivity
  have CoreArithmeticNs2152 : 0 ≤ wt v N * val_iff_lem_8 v (co F G) ^ N := mul_nonneg (polynomial_rings_lt_lem_158 N) (pow_nonneg (m0 _) N)
  have linear_recurrence_eq_lem_486 := CoreArithmeticNs1952.abelian_heights_le_lem_94 (fun b => val_iff_lem_8 v (u (ξ b))) (v Δ) _ (fun _ => m0 _) (v.nonneg Δ) CoreArithmeticNs2152
    (fun b => ((M.tor.fin b).image fun y => val_iff_lem_8 v (u y)).subset (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, rfl⟩)) fun b => by
      by_cases e : u (ξ b) = 0
      · have : val_iff_lem_8 v (u (ξ b)) = 0 := by rw [e]; simp [val_iff_lem_8]
        show v Δ * val_iff_lem_8 v (u (ξ b)) ^ 4 ≤ _
        rw [this, zero_pow (by norm_num),     mul_zero]
        exact mul_nonneg CoreArithmeticNs2152 (m0 _)
      · have := (hΔ v).2 _ e (hy b).1
        rwa [(hy b).2] at this
  have abelianHeightsDef_260 : wt v (n ^ 3 * N) = wt v n ^ 3 * wt v N := by unfold wt; split_ifs <;> simp
  have c1 : 1 ≤ val_iff_lem_8 v (co F G) := Finite.le_ciSup_of_le none (map_one v).ge
  have CoreArithmeticNs1616 : 0 ≤ wt v n ^ 3 * (wt v N * val_iff_lem_8 v (co F G) ^ N) := mul_nonneg (pow_nonneg (polynomial_rings_lt_lem_158 n) 3) CoreArithmeticNs2152
  rw [abelianHeightsDef_260, mul_assoc (wt v n ^ 3)]
  refine le_trans (CoreArithmeticNs1952.matrix_card_le_lem_2 v _ _ _ CoreArithmeticNs1616 fun p => ?_) (le_mul_of_one_le_right CoreArithmeticNs1616 c1)
  obtain ⟨b, h_step_hyp_11688, h_norm_hyp_150, e⟩ := h1 (a p.1) p.2
  obtain ⟨ζ, hζ, e1, e2⟩ := h2 b
  show _ * v (ξ (a p.1) p.2) ^ 3 ≤ _
  rw [e, map_mul v h_step_hyp_11688, CoreArithmeticNs1952.matrix_linear_exists_of_poly_lem v h_norm_hyp_150, one_mul]
  have := CoreArithmeticNs1952.mvpoly_poly_eq_lem v n0 u o l (fun j => ξ (b + t j)) ζ (ξ b o) Δ _ hζ e1 e2 fun j => linear_recurrence_eq_lem_486 (b + t j)
  first | exact this | (unfold wt; convert this)
