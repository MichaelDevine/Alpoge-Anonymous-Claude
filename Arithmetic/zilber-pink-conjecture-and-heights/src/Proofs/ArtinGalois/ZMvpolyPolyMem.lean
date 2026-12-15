import Proofs.ArtinGalois.ZArtinGaloisLe
import Proofs.AbelianHeights.MatrixLinearNs466LogHeightFinrank
import Proofs.PolynomialRings.CoreArithmeticNs226AbelianHeightsLe

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.Z
open PureShimura PureShimura.Z PureShimura.H PureShimura.Z.ConvexMeasureSitesNs MvPolynomial
open MatrixLinearNs2372.F (AlgebraicNumbers IsMvpolyPolyIdealEqZeroPred2 linear_recurrence_le_lem)
open OptimalSubvarieties.MatrixLinearNs1842 (absDef_560 discrFinrankLogDef_6)
open Module (finrank)
theorem mvpoly_poly_mem_of_card_lem_2 {κ ι : Type} [Fintype κ] {R : ℕ} (b : ContainsSpecialLinear R) (n : Fintype.card κ ≤ R) (e : ι → κ) {T : Finset ι} (c : T.card ≤ R) :
    PolynomialRingsNs8 (A 1 R) (∏ j ∈ T, X (e j) : MvPolynomial κ ℂ) := mvpoly_poly_inj_le_lem (PolynomialRingsNs274.card_prod_mem_lem_46 n c fun _ _ => PolynomialRingsNs274.mvpoly_poly_eq_lem_2430 (K.P.IsCoreArithmeticEqPred2 b) _) (PolynomialRingsNs274.mvpoly_poly_le_lem_174 b)
theorem polynomial_rings_ne_zero_lem_160 {κ α : Type} {θ : α → κ → ℂ} {p c} {T : Finset κ} (t : ∏ j ∈ T, θ p j ≠ 0) (n : θ p c ≠ 0) : ∏ j ∈ T, linear_recurrence_le_lem θ c p j ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j m => div_ne_zero (Finset.prod_ne_zero_iff.1 t j m) n
theorem card_le_of_norm_prod_lem {D : PolynomialRingsNs280} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯 T p c} {B : ℝ} (m : T ∈ 𝒯) (n : θ p c ≠ 0)
    (t : ∏ j ∈ T, linear_recurrence_le_lem θ c p j ≠ 0) (h : ∀ j, ‖linear_recurrence_le_lem θ c p j‖ ≤ B) (h' : ‖(∏ j ∈ T, linear_recurrence_le_lem θ c p j)⁻¹‖ ≤ B) :
    1 ≤ B ^ (T.card + 1) * normSumProdDef D θ 𝒯 p := by
  have n0 := norm_pos_iff.2 n
  have n1 := n0.trans_le (norm_le_pi_norm _ c)
  have constantZero := (norm_nonneg _).trans h'
  have a : ‖θ p‖ ≤ B * ‖θ p c‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (div_le_iff₀ n0).1 ((norm_div _ _).ge.trans (h j))
  have b : ‖∏ j ∈ T, linear_recurrence_le_lem θ c p j‖ ≤ B ^ T.card * ∏ j ∈ T, ‖θ p j‖ / ‖θ p‖ := by
    rw [norm_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    gcongr with j
    rw [linear_recurrence_le_lem, norm_div, ← mul_div_assoc, div_le_div_iff₀ n0 n1]
    nlinarith [mul_le_mul_of_nonneg_left a (norm_nonneg (θ p j))]
  rw [← norm_one (α := ℂ), ← inv_mul_cancel₀ t, norm_mul, pow_succ', mul_assoc]
  exact mul_le_mul h' (b.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun T => ∏ j ∈ T, ‖θ p j‖ / ‖θ p‖)
    (fun _ _ => by positivity) m) (by positivity))) (norm_nonneg _) constantZero
theorem matrix_linear_prop_of_mvpoly_poly_lem_14 {h l r : ℝ} {a b c d : ℕ} (abelianHeightsDef_526 : 0 ≤ r) (h1 : h ≤ a * l) (h2 : l ≤ (d + 2) ^ b * (r + 1)) (e : a + b + 1 ≤ c) :
    h * d ≤ (d + 2) ^ c * (r + 1) := by
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have a1 : (a : ℝ) ≤ (d + 2) ^ a := by exact_mod_cast (Nat.lt_pow_self (by omega)).le
  have := mul_le_mul ((h1.trans (mul_le_mul_of_nonneg_left h2 a.cast_nonneg)).trans (mul_le_mul_of_nonneg_right a1 (by positivity)))
    (show (d : ℝ) ≤ d + 2 by linarith) d0 (by positivity)
  exact (this.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) e) (by positivity))
theorem prod_eq_lem_6 {x y z G : ℕ} (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) : x + y + 1 ≤ A 1 G ∧ x * y ≤ A 1 G ∧ x + (y + 1) * (z * z) ≤ A 1 G :=
  ⟨polyDef_8 (by nlinarith [Nat.zero_le (G ^ 3), Nat.zero_le (G ^ 2)]), polyDef_8 (by nlinarith [Nat.mul_le_mul a b, Nat.zero_le (G ^ 3)]),
    polyDef_8 (by nlinarith [Nat.mul_le_mul c c, Nat.mul_le_mul b (Nat.mul_le_mul c c)])⟩
theorem norm_prod_le_lem {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) {R i : ℕ} (h : i ≤ 2 ^ R) : F^[25] ((F^[60])^[i] (F^[9] R)) ≤ artinGaloisDef (IsCombinatoricsGraphLePred60 F) R := by
  have : 2 ^ R ≤ IsCombinatoricsGraphLePred60 F R := (tensorPower (by omega) (by omega)).trans ((card_abs_le_lem_6 g (by omega) R).trans (polynomial_rings_le_lem_860 (j := 1) g (by omega) R))
  have := @Nat.one_le_two_pow R
  rw [artinGaloisDef, ← Function.iterate_mul, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
  exact (polynomial_rings_le_lem_860 g (by omega) R).trans_eq (congrFun (Function.iterate_mul F 99 _) R)
attribute [local irreducible] A
theorem matrix_linear_le_lem_4 (core_arithmetic_eq_of_matrix_lem_476 : CoreArithmeticNs2850) (h0 : OptimalSubvarieties.MatrixLinearNs1842.CardStruct) (linear_recurrence_eq_lem_228 : MatrixLinearNs790.PolynomialRingsNs2176) : IsArtinGaloisEqPred950 := by
  intro artin_galois_exists_lem_806 core_arithmetic_eq_lem_18510 artin_galois_le_of_submodule_sum_lem core_arithmetic_eq_lem_18274 core_arithmetic_lt_lem_330 complex_analytic_prop_of_mvpoly_poly_lem_14 plus matrix_linear_ne_zero_lem_198 ncard_abs_exists_lem D C c F R g core_arithmetic_prop_lem_1676
  classical
  refine ⟨_, le_rfl, fun y k _ r hi hr => ?_⟩
  obtain ⟨h_le_hyp_9428, sz, -⟩ := core_arithmetic_prop_lem_1676.sz
  obtain ⟨c₁, n₁⟩ := Function.ne_iff.1 ((polynomial_rings_eq_lem_3516 C).model.ne y hi.1)
  obtain ⟨i, hi', s, I, η, pre, wittSubspaceDef_836, ind⟩ := artin_galois_exists_lem_806 _ (linear_recurrence_le_lem (C.θ 3) c₁ y) F^[60] (F^[9] R) (polynomial_rings_le_lem_736 h_le_hyp_9428 (polynomial_rings_le_lem_860 g (Nat.zero_le 9) R))
    (fun j => IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨_, hi.2.2.2 j c₁⟩ : k)))
    fun n => (card_abs_le_lem_6 g (by omega) n).trans (polynomial_rings_le_lem_860 (j := 1) g (by omega) n)
  have matrixDef_284 : Fintype.card (Fin (C.r 3)) ≤ R := (Fintype.card_fin _).trans_le (le_add_self.trans sz)
  have fin := norm_prod_le_lem g (hi'.trans (Nat.pow_le_pow_right two_pos matrixDef_284))
  have h_step_hyp_14454 : F^[9] R ≤ (F^[60])^[i] (F^[9] R) := Function.id_le_iterate_of_id_le (polynomial_rings_le_lem_860 g (Nat.zero_le 60)) i _
  rw [Function.iterate_succ_apply'] at ind
  generalize (F^[60])^[i] (F^[9] R) = Y at pre ind fin h_step_hyp_14454
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, ∀ j, F^[j] Y = G j := ⟨_, fun _ => rfl⟩
  have up : ∀ {i j}, i ≤ j → G i ≤ G j := fun h => by rw [← hG, ← hG]; exact polynomial_rings_le_lem_860 g h Y
  have st : ∀ t {k} j {l}, k ≤ 9 * t → t + j ≤ l → A k (G j) ≤ G l := fun t k j l h h' =>
    le_trans (by rw [← hG, ← hG]; exact artin_galois_le_lem_1810 g t j Y h) (up h')
  have IsPolynomialRingsExistsPred146 : Y = G 0 := hG 0
  have h_eq_hyp_860 : F^[9] (G 4) = G 13 := by rw [← hG, ← hG]; exact (Function.iterate_add_apply F 9 4 Y).symm
  rw [hG] at ind fin
  rw [IsPolynomialRingsExistsPred146] at pre h_step_hyp_14454
  have mvpolyPolyDef_1148 : ∀ j, R ≤ G j := fun j => (polynomial_rings_le_lem_860 g (Nat.zero_le 9) R).trans (h_step_hyp_14454.trans (up j.zero_le))
  have bG := fun j => polynomial_rings_le_lem_736 h_le_hyp_9428 (mvpolyPolyDef_1148 j)
  have cr := fun j => matrixDef_284.trans (mvpolyPolyDef_1148 j)
  obtain ⟨_, _, _, l1, -⟩ := core_arithmetic_prop_lem_1676.fin 1 one_pos
  have supp_coeff_eq_lem_16 := artin_galois_le_lem_1798 (matrix_linear_ne_zero_lem_198 D C _ _ _ _ (bG 0) (l1.mono ((g.mono ((prod_eq_lem_6 le_rfl (Nat.zero_le R) le_rfl).1.trans (card_abs_le_lem_6 g (by omega) R))).trans
    ((polynomial_rings_le_lem_860 (j := 2) g (by omega) R).trans h_step_hyp_14454))) c₁).1 (st 1 0 (by omega) le_rfl)
  replace pre := pre.mono (st 1 0 (by omega) le_rfl)
  obtain ⟨p₀, hp₀, n₀, rfl⟩ := supp_coeff_eq_lem_16 _ _ _ _ (core_arithmetic_eq_lem_18274 s _ η I _ (bG 1) (cr 1) pre _ wittSubspaceDef_836 (polynomial_rings_le_lem_1634 ind (st 1 1 le_rfl (by omega)))) ⟨y, hi.1, n₁, rfl⟩
  obtain ⟨T, hT, t0⟩ := (polynomial_rings_eq_lem_3516 C).model.polynomial_rings_prop_of_mvpoly_poly_lem_412 p₀ hp₀
  have convexMeasureDef_830 := T.card_le_univ.trans matrixDef_284
  obtain ⟨τ, h_le_hyp_8912, h_le_hyp_5996⟩ := core_arithmetic_lt_lem_330 s _ _ _ _ (bG 2) (Fintype.card_sum.trans_le ((prod_eq_lem_6 (cr 0) (Nat.zero_le _) le_rfl).1.trans (st 1 0 (by omega) (by omega))))
    ((pre.core_arithmetic_eq_lem_90 core_arithmetic_eq_lem_18510 (bG 1) (cr 1) (P := fun _ : Unit => ∏ j ∈ T, X j) fun _ => ⟨mvpoly_poly_inj_le_lem (mvpoly_poly_mem_of_card_lem_2 (bG 0) (cr 0) id (convexMeasureDef_830.trans (mvpolyPolyDef_1148 0)))
      (st 1 0 (by omega) le_rfl), by simpa only [map_prod, eval_X] using polynomial_rings_ne_zero_lem_160 t0 n₀⟩).mono (st 1 1 (by omega) le_rfl))
  obtain ⟨p', hp', n', e'⟩ := (K.CoreArithmeticNs186.artin_galois_eq_lem_6632 _ _ _ (bG 1) (cr 1) supp_coeff_eq_lem_16).2.2 τ (fun z a => h_le_hyp_8912 z (polynomial_rings_mem_lem_318 a)) _ ⟨p₀, hp₀, n₀, rfl⟩
  have h_step_hyp_44558 : ∏ j ∈ T, linear_recurrence_le_lem (C.θ 3) c₁ p' j = τ (∏ j ∈ T, linear_recurrence_le_lem (C.θ 3) c₁ p₀ j) := by rw [e', map_prod]; rfl
  have low := card_le_of_norm_prod_lem hT n' (h_step_hyp_44558.trans_ne ((map_ne_zero τ).2 (polynomial_rings_ne_zero_lem_160 t0 n₀))) (B := A 1 (G 2)) (fun j => by rw [e']; exact h_le_hyp_5996 (.inl j)) (by
    rw [h_step_hyp_44558, ← map_inv₀]; simpa only [Sum.elim_inr, map_prod (eval _), eval_X] using h_le_hyp_5996 (.inr ()))
  obtain ⟨γ, hγ, matrix_linear_le_lem_2338⟩ := (core_arithmetic_prop_lem_1676.con p' hp').2
  have pr := core_arithmetic_prop_lem_226 (polynomial_rings_eq_lem_3516 C) hγ hp'
  have e1 : IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers (linear_recurrence_le_lem (C.θ 3) c₁ (arithmeticAction γ p')) = IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers (linear_recurrence_le_lem (C.θ 3) c₁ p₀) := by
    rw [show linear_recurrence_le_lem (C.θ 3) c₁ (arithmeticAction γ p') = linear_recurrence_le_lem (C.θ 3) c₁ p' from funext (core_arithmetic_eq_lem_20128 pr c₁), e', mvpoly_poly_eq_lem_2488 τ h_le_hyp_8912]
  have x1 : A 1 (G 2) ^ (T.card + 1) * R ≤ G 3 := ((prod_eq_lem_6 (tensorPower (b := A 1 (G 2)) le_self_add (Nat.add_le_add ((convexMeasureDef_830.trans (mvpolyPolyDef_1148 2)).trans (matrix_linear_le_lem_576 1 _))
    (by omega))) ((mvpolyPolyDef_1148 2).trans ((matrix_linear_le_lem_576 1 _).trans (matrix_linear_le_lem_576 1 _))) le_rfl).2.1.trans_eq (by rw [mono_eq_lem_66, mono_eq_lem_66])).trans (st 1 2 (by omega) le_rfl)
  obtain ⟨p, hp, p1, e2, M, a, 𝒜, c₀, CoreArithmeticNs1946, p0, h_step_hyp_53772⟩ := plus D C c F R g core_arithmetic_prop_lem_1676 _ (polynomial_rings_mem_lem_224 hγ hp') c₁ s (G 3) I ((core_arithmetic_ne_zero_lem_678 pr c₁).2 n') (by
    refine le_trans ?_ (Nat.cast_le.2 x1)
    push_cast
    exact (le_mul_of_one_le_left (norm_nonneg _) low).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left matrix_linear_le_lem_2338 (by positivity))))
    (pre.convexMeasureDef_16 e1).matrix_linear_eq_of_mvpoly_poly_lem
  replace CoreArithmeticNs1946 := CoreArithmeticNs1946.mono h_step_hyp_14454
  replace pre := pre.convexMeasureDef_16 (e2.trans e1)
  obtain ⟨L, PolynomialRingsNs498⟩ := CoreArithmeticNs1946.lv
  have h_step_hyp_3768 := fun x => PureShimura.Z.CoreArithmeticNs226.polynomial_rings_eq_lem_2382 (c₀ := c₀) PolynomialRingsNs498 c₁ x
  have combinatoricsGraphDef_556 : (IsConvexMeasureLePred C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = linear_recurrence_le_lem (C.θ 3) c₁ p ∘ I := congrArg (· ∘ I) (h_step_hyp_3768 p)
  have pm : CoreArithmeticNs228 (G 2) (IsConvexMeasureLePred C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
    rw [CoreArithmeticNs228, combinatoricsGraphDef_556]
    exact ⟨pre.1, fun j => (core_arithmetic_eq_lem_18510 s _ _ I _ (bG 1) (cr 1) pre _ (matrix_linear_le_lem_814 ((matrix_linear_ne_zero_lem_198 D C _ _ _ _ (bG 0) CoreArithmeticNs1946 c₁).2 p hp p1 c₀ j)
      (st 1 0 (by omega) le_rfl))).mono (st 1 1 (by omega) le_rfl)⟩
  have z := CoreArithmeticNs1946.sz.1
  have matrixDef_390 : Fintype.card (Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3)) ≤ G 1 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (prod_eq_lem_6 (by omega) (by omega) (by omega)).2.2.trans (st 1 0 (by omega) le_rfl)
  obtain ⟨T', hT', t1⟩ := (PureShimura.Z.CoreArithmeticNs226.IsAbsAbsLePred L C).model.polynomial_rings_prop_of_mvpoly_poly_lem_412 p hp
  obtain ⟨y', core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := pm.ext core_arithmetic_eq_lem_18510 (bG 2) (matrixDef_390.trans (up (by omega))) (P := fun _ : Unit => ∏ j ∈ T', X (.inl j)) (fun _ =>
    ⟨mvpoly_poly_inj_le_lem (mvpoly_poly_mem_of_card_lem_2 (bG 1) matrixDef_390 _ ((card_finset_fin_le T').trans (le_trans (by omega) (up (Nat.zero_le 1))))) (st 1 1 (by omega) le_rfl), by
      rw [map_prod]; simp only [eval_X]; exact polynomial_rings_ne_zero_lem_160 t1 p0⟩) artin_galois_le_of_submodule_sum_lem (K.P.IsCoreArithmeticEqPred2 (bG 2) (k := 1)) (fun j => .inr (0, c₁, j)) (I' := I) rfl
    (x := linear_recurrence_le_lem (C.θ 3) c₁ y) (by rw [h_step_hyp_3768, IsArtinGaloisLtPred22, e2.trans e1]; exact wittSubspaceDef_836) (polynomial_rings_le_lem_1634 ind (st 1 2 (by omega) (by omega)))
  obtain ⟨x, hx, x0, rfl⟩ := (core_arithmetic_eq_of_matrix_lem_476 D C M _ 𝒜 c₀ L p hp p0).1 y' core_arithmetic_le_lem_1694 ⟨T', hT', by simpa only [map_prod, eval_X] using h_val_hyp_172 ()⟩
  have IsWittSubspaceLtPred50 := (h_step_hyp_3768 x).symm.trans y2
  obtain ⟨k', _, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := ncard_abs_exists_lem D C _ M a 𝒜 (bG 20) (CoreArithmeticNs1946.mono (up (by omega))) y k r hi hr x hx (matrix_linear_prop_lem_1048 n₁ (fun u => one_ne_zero
    ((div_self n₁).symm.trans ((congrFun IsWittSubspaceLtPred50 c₁).symm.trans (by rw [linear_recurrence_le_lem, u, div_zero])))) (congrFun IsWittSubspaceLtPred50)) c₀
  have abelianHeightsDef_526 : 0 ≤ r := by simpa using hr ∅ (by simp)
  obtain ⟨h, Ξ, m, l, e, B, b, h_step_hyp_53772⟩ := h_step_hyp_53772
  have key := complex_analytic_prop_of_mvpoly_poly_lem_14 s _ _ _ _ (bG 13) (matrixDef_390.trans (up (by omega))) (pm.mono (up (by omega)))
    _ (fun j => .inr (0, c₁, j)) k' (fun j => ⟨_, linear_recurrence_eq_lem_486 j⟩) (cr 13) (fun b => ⟨I b, rfl⟩) ⟨c₁, (congrFun (h_step_hyp_3768 p) c₁).trans (div_self p1)⟩
    ⟨h, Ξ, m, l, e, B, b.trans ((g.mono.iterate 9 ((le_self_add.trans (prod_eq_lem_6 (mvpolyPolyDef_1148 3) le_rfl le_rfl).1).trans
      (st 1 3 (by omega) le_rfl))).trans_eq h_eq_hyp_860), h_step_hyp_53772⟩ core_arithmetic_le_lem_1694 (artin_galois_iff_lem_816.2 (by
        rw [← y2] at ind; exact polynomial_rings_le_lem_1634 ind (st 8 13 (by omega) (by omega)))) fun z a => linear_recurrence_eq_lem_500 z (matrix_linear_le_lem_554 a (st 7 13 (by omega) le_rfl))
  exact PureShimura.Z.MatrixLinearNs466.mvpoly_poly_coeff_le_lem_2 h0 linear_recurrence_eq_lem_228 hi n₁ (by positivity) (matrix_linear_prop_of_mvpoly_poly_lem_14 abelianHeightsDef_526 ((congrArg absDef_560 y2).ge.trans key) linear_recurrence_eq_lem_320
    (((prod_eq_lem_6 (st 8 13 (l := 24) (by omega) (by omega)) (st 4 20 (by omega) le_rfl) le_rfl).1.trans (st 1 24 (by omega) le_rfl)).trans fin))
end PureShimuraBounds.Z
