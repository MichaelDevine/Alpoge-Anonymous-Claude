import Proofs.PolynomialRings.PolynomialRingsNs1194AbelianHeightsEq
import Proofs.ComplexAnalytic.AbAbsLe1194
import Proofs.CoreArithmetic.PMatrixLinearLe
import Proofs.ArtinGalois.OptimalSubvarietiesCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1194.ArtinGaloisNs1958
open Matrix MvPolynomial PureShimura PureShimura.PolynomialRingsNs280 PolynomialRingsNs120 Filter Topology
open MatrixLinearNs2372 (ConvexMeasureNs1122)
variable {D : PolynomialRingsNs280} {r r' s b b' M : ℕ} {ζ : V s}

def norm_sum_eq_lem_28 (i : Fin r) (x : V r) : V r := (x i)⁻¹ • x
theorem polynomial_rings_ne_zero_lem_464 {i : Fin r} {x : V r} (h : x i ≠ 0) : norm_sum_eq_lem_28 i x i = 1 := inv_mul_cancel₀ h
theorem polynomial_rings_ne_zero_lem_132 {i : Fin r} {x x' : V r} (h : ConvexMeasureNs1122 x x') : norm_sum_eq_lem_28 i x' = norm_sum_eq_lem_28 i x ∧ (x i ≠ 0 → x' i ≠ 0) := by
  obtain ⟨t, t0, rfl⟩ := h
  exact ⟨by rw [norm_sum_eq_lem_28, norm_sum_eq_lem_28, smul_smul, Pi.smul_apply, smul_eq_mul, _root_.mul_inv_rev, inv_mul_cancel_right₀ t0], mul_ne_zero t0⟩
theorem core_arithmetic_eq_lem_1368 {i : Fin r} {x : V r} {t : ℂ} (h : (t • x) i = 1) : norm_sum_eq_lem_28 i x = t • x ∧ x i ≠ 0 :=
  ⟨congrArg (· • x) (eq_inv_of_mul_eq_one_left h).symm, right_ne_zero_of_mul_eq_one h⟩
theorem polynomial_rings_eventually_lem_8 (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) {θ : IsPolynomialRingsEqPred490 D.n ℝ → V r} (m : ∀ l, (θ · l) ∈ D.IsNormAbsExistsPred8) {y} (u : y ∈ D.X) {i} (h : θ y i ≠ 0) :
    (∀ᶠ v in 𝓝 (c.cd y), θ (c.pt v) i ≠ 0) ∧ ∀ l, AnalyticAt ℂ (fun v => norm_sum_eq_lem_28 i (θ (c.pt v)) l) (c.cd y) := by
  have a := fun l => ((finrankDef_12 D c).choose_spec.2.2.2 _).1 (m l).1 _ (c.bij.2 y u).1
  rw [← (c.bij.2 y u).2.1] at h
  exact ⟨(a i).continuousAt.eventually_ne h, fun l => ((a i).inv h).mul (a l)⟩
theorem polynomial_rings_le_lem_1942 {x w : ℝ} {c : ℕ} (l : c ≤ b) (mvpoly_poly_eq_lem_1986 : 1 ≤ b) (x0 : 0 ≤ x) (h : w ≤ c * (1 + x)) : w ≤ tensorPower b x :=
  have : (1 : ℝ) ≤ b := Nat.one_le_cast.2 mvpoly_poly_eq_lem_1986
  (h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (by positivity))).trans (le_self_pow₀ (by nlinarith) (by omega))

variable (θ : IsPolynomialRingsEqPred490 D.n ℝ → V r) (θ' : IsPolynomialRingsEqPred490 D.n ℝ → V r') (i : Fin r) (i' : Fin r') (h : Fin 2 → MvPolynomial (Fin r) ℂ)
def CoreArithmeticNs16 : Set (IsPolynomialRingsEqPred490 D.n ℝ) := {y ∈ D.X | θ y i ≠ 0 ∧ θ' y i' ≠ 0 ∧ ∀ m, eval (norm_sum_eq_lem_28 i (θ y)) (h m) ≠ 0}
def ψ (y : IsPolynomialRingsEqPred490 D.n ℝ) : V (2 + (r + r')) :=
  Fin.append (fun m => (eval (norm_sum_eq_lem_28 i (θ y)) (h m))⁻¹) (Fin.append (norm_sum_eq_lem_28 i (θ y)) (norm_sum_eq_lem_28 i' (θ' y)))
variable {θ θ' i i' h}
theorem polynomial_rings_eq_lem_1186 (y m) : ψ θ θ' i i' h y (Fin.castAdd _ m) = (eval (norm_sum_eq_lem_28 i (θ y)) (h m))⁻¹ := Fin.append_left ..
theorem polynomial_rings_eq_lem_4440 (y l) : ψ θ θ' i i' h y (Fin.natAdd 2 l) = Fin.append (norm_sum_eq_lem_28 i (θ y)) (norm_sum_eq_lem_28 i' (θ' y)) l := Fin.append_right _ _ l
theorem polynomial_rings_eq_lem_7434 (y l) : ψ θ θ' i i' h y (Fin.natAdd 2 (Fin.castAdd _ l)) = norm_sum_eq_lem_28 i (θ y) l := (Fin.append_right ..).trans (Fin.append_left ..)
theorem norm_abs_exists_lem_14 (y l) : ψ θ θ' i i' h y (Fin.natAdd 2 (Fin.natAdd _ l)) = norm_sum_eq_lem_28 i' (θ' y) l := (Fin.append_right ..).trans (Fin.append_right ..)

theorem ac (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (lv : PureShimura.F.CanonicalHeights) (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) {𝒯 h_step_hyp_59978} (B : D.Base 3 θ 𝒯) (B' : D.Base M θ' h_step_hyp_59978) (LinearRecurrenceNs110 : 3 ∣ M) (l : 2 + (r + r') ≤ b')
    (l' : b + 1 + 1 + 1 ≤ b') (z : ∀ m, PolynomialRingsNs1074 ζ (b + 1) (h m)) (g : CoreArithmeticNs2564 ζ b {p | ∃ u u', IsPolynomialRingsExistsPred280 D.X θ θ' (u, u') ∧ p = Fin.append u u'})
    (n : ∀ y ∈ CoreArithmeticNs16 θ θ' i i' h, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ‖arithmeticAction γ y‖ ≤ tensorPower b' ‖ψ θ θ' i i' h y‖) : MatrixLinearNs2194 D M θ' ζ b' (CoreArithmeticNs16 θ θ' i i' h) (ψ θ θ' i i' h) := by
  refine ⟨⟨l, fun y ⟨u, v, v', w⟩ => ?_⟩, fun γ a y ⟨u, v, v', w⟩ => ?_, ⟨fun k => Fin.natAdd 2 (Fin.natAdd _ k), fun y u =>
    ⟨_, u.2.2.1, fun k => by rw [norm_abs_exists_lem_14]; exact (mul_inv_cancel_left₀ u.2.2.1 _).symm⟩⟩, fun y ⟨u, v, v', w⟩ p e => ?_, n⟩
  · obtain ⟨a1, a2⟩ := polynomial_rings_eventually_lem_8 finrankDef_12 c B.artin_galois_prop_lem_1672 u v
    obtain ⟨a3, polynomial_rings_le_lem_1128⟩ := polynomial_rings_eventually_lem_8 finrankDef_12 c B'.artin_galois_prop_lem_1672 u v'
    have polynomial_rings_le_lem_1056 : ∀ m, AnalyticAt ℂ (fun x => eval (norm_sum_eq_lem_28 i (θ (c.pt x))) (h m)) (c.cd y) := fun m => .aeval_mvPolynomial a2 _
    rw [← (c.bij.2 y u).2.1] at w
    refine ⟨u, Eventually.and self_mem_nhdsWithin ((MatrixLinearNs826.Ab.poly_iff_lem_26 c u).2 (a1.and (a3.and (eventually_all.2 fun m =>
      (polynomial_rings_le_lem_1056 m).continuousAt.eventually_ne (w m))))), fun k => (MatrixLinearNs826.Ab.complex_analytic_iff_lem_56 c u).2 ?_⟩
    refine Fin.addCases (fun m => ?_) (Fin.addCases (fun k => ?_) fun k => ?_) k
    · simp only [polynomial_rings_eq_lem_1186]; exact (polynomial_rings_le_lem_1056 m).inv (w m)
    · simp only [polynomial_rings_eq_lem_7434]; exact a2 k
    · simp only [norm_abs_exists_lem_14]; exact polynomial_rings_le_lem_1128 k
  · have m : arithmeticAction γ y ∈ D.X := (((lv D M).1 γ).1 a).1.2.le ⟨y, u, rfl⟩
    obtain ⟨e, f⟩ := polynomial_rings_ne_zero_lem_132 (i := i) ((B.sep y u _ m).2 ⟨γ, MatrixLinearNs806.core_arithmetic_le_lem_6248 LinearRecurrenceNs110 a, rfl⟩)
    obtain ⟨e', f'⟩ := polynomial_rings_ne_zero_lem_132 (i := i') ((B'.sep y u _ m).2 ⟨γ, a, rfl⟩)
    exact ⟨⟨m, f v, f' v', e ▸ w⟩, by rw [ψ, ψ, e, e']⟩
  have k : ∀ j P, PolynomialRingsNs1074 ζ (b + 1) P → ψ θ θ' i i' h y j * eval (ψ θ θ' i i' h y) P = 1 → p j * eval p P = 1 := fun j P a => by
    simpa only [map_sub, map_mul, eval_X, map_one, sub_eq_zero] using (e _ (abelian_heights_eq_lem_1156 (polynomial_rings_eq_lem_4628 (mvpoly_poly_coeff_mem_lem_62 j a) abs_eq_lem_216) l')).1
  have linear_recurrence_eq_lem_486 : ∀ j, ψ θ θ' i i' h y j = 1 → p j = 1 := fun j => by
    simpa only [map_one, mul_one] using k j 1 (abelian_heights_eq_lem_1156 abs_eq_lem_216 (by omega))
  obtain ⟨_, _, ⟨x, m, t, t', -, -, ⟨⟩⟩, q⟩ := g (ψ θ θ' i i' h y ∘ Fin.natAdd 2)
    ⟨_, _, ⟨y, u, _, _, inv_ne_zero v, inv_ne_zero v', rfl⟩, _root_.funext (polynomial_rings_eq_lem_4440 y)⟩ (p ∘ Fin.natAdd 2) fun Q a => by
      simpa only [eval_rename] using e _ (abelian_heights_eq_lem_1156 (polynomial_rings_eq_of_inj_lem_2 (Fin.natAdd_injective _ 2) a) (by omega))
  have witt_subspace_eq_lem_336 : ∀ j, p (Fin.natAdd 2 (Fin.castAdd _ j)) = (t • θ x) j := fun j => (congrFun q _).trans (Fin.append_left ..)
  have core_arithmetic_exists_lem_182 : ∀ j, p (Fin.natAdd 2 (Fin.natAdd _ j)) = (t' • θ' x) j := fun j => (congrFun q _).trans (Fin.append_right ..)
  obtain ⟨e1, f1⟩ := core_arithmetic_eq_lem_1368 ((witt_subspace_eq_lem_336 i).symm.trans (linear_recurrence_eq_lem_486 _ ((polynomial_rings_eq_lem_7434 y i).trans (polynomial_rings_ne_zero_lem_464 v))))
  obtain ⟨e2, f2⟩ := core_arithmetic_eq_lem_1368 ((core_arithmetic_exists_lem_182 i').symm.trans (linear_recurrence_eq_lem_486 _ ((norm_abs_exists_lem_14 y i').trans (polynomial_rings_ne_zero_lem_464 v'))))
  have linear_recurrence_eq_lem_500 : ∀ j, p (Fin.castAdd _ j) * eval (norm_sum_eq_lem_28 i (θ x)) (h j) = 1 := fun j => by
    have := k (Fin.castAdd _ j) _ (polynomial_rings_eq_of_inj_lem_2 (f := fun l => Fin.natAdd 2 (Fin.castAdd r' l))
      ((Fin.natAdd_injective _ 2).comp (Fin.castAdd_injective r r')) (z j))
    rw [eval_rename, eval_rename, show p ∘ _ = _ from _root_.funext witt_subspace_eq_lem_336, show ψ θ θ' i i' h y ∘ _ = _ from _root_.funext (polynomial_rings_eq_lem_7434 y), polynomial_rings_eq_lem_1186, ← e1] at this
    exact this (inv_mul_cancel₀ (w j))
  refine ⟨x, ⟨m, f1, f2, fun j => right_ne_zero_of_mul_eq_one (linear_recurrence_eq_lem_500 j)⟩, _root_.funext (Fin.addCases (fun j => ?_) (Fin.addCases (fun j => ?_) fun j => ?_))⟩
  · rw [polynomial_rings_eq_lem_1186]; exact (eq_inv_of_mul_eq_one_left (linear_recurrence_eq_lem_500 j)).symm
  · rw [polynomial_rings_eq_lem_7434, witt_subspace_eq_lem_336, e1]
  · rw [norm_abs_exists_lem_14, core_arithmetic_exists_lem_182, e2]

theorem norm_integral_eq_of_measurable_lem {y} (u : y ∈ CoreArithmeticNs16 θ θ' i i' h) : ‖norm_sum_eq_lem_28 i (θ y)‖ ≤ ‖ψ θ θ' i i' h y‖ ∧ 1 ≤ ‖norm_sum_eq_lem_28 i (θ y)‖ :=
  ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => polynomial_rings_eq_lem_7434 (θ' := θ') (i' := i') (h := h) y l ▸ norm_le_pi_norm _ _,
    (norm_one.symm.trans (congrArg _ (polynomial_rings_ne_zero_lem_464 u.2.1).symm)).trans_le (norm_le_pi_norm _ i)⟩
theorem matrix_linear_eq_of_finrank_lem {y 𝒯} {T : Finset (Fin r)} (m : T ∈ 𝒯) (l : r ≤ b) (e : h 1 = ∏ l ∈ T, X l) (u : y ∈ CoreArithmeticNs16 θ θ' i i' h) :
    Real.exp (-((b + 1 : ℕ) * ‖ψ θ θ' i i' h y‖)) ≤ H.normSumProdDef D θ 𝒯 y := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun T => ∏ l ∈ T, ‖θ y l‖ / ‖θ y‖) (fun _ _ => by positivity) m)
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := norm_integral_eq_of_measurable_lem u
  have convexMeasureDef_106 := (polynomial_rings_eq_lem_1186 y 1).symm ▸ norm_le_pi_norm (ψ θ θ' i i' h y) (Fin.castAdd _ 1)
  have polynomial_rings_le_lem_1608 := norm_pos_iff.2 (u.2.2.2 1)
  have q : ∀ l, ‖θ y l‖ / ‖θ y‖ = ‖norm_sum_eq_lem_28 i (θ y) l‖ / ‖norm_sum_eq_lem_28 i (θ y)‖ := fun l => by
    rw [norm_sum_eq_lem_28, Pi.smul_apply, norm_smul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 (inv_ne_zero u.2.1))]
  simp only [polynomial_rings_eq_lem_1186, e, map_prod, eval_X, norm_inv, norm_prod] at convexMeasureDef_106 polynomial_rings_le_lem_1608
  simp only [q, Finset.prod_div_distrib, Finset.prod_const]
  generalize ‖ψ θ θ' i i' h y‖ = x at *
  have x1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg, Real.exp_nat_mul, pow_succ', mul_inv, div_eq_mul_inv]
  exact mul_le_mul (inv_le_of_inv_le₀ polynomial_rings_le_lem_1608 (convexMeasureDef_106.trans x1)) (inv_anti₀ (by positivity) ((pow_le_pow_right₀ polynomial_rings_not_lem_24
    ((Finset.card_le_univ T).trans ((Fintype.card_fin r).trans_le l))).trans (pow_le_pow_left₀ (norm_nonneg _) (n1.trans x1) b)))
    (by positivity) polynomial_rings_le_lem_1608.le

theorem core_arithmetic_eq_lem_4136 (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (lv : PureShimura.F.CanonicalHeights) (wz : MatrixLinearNs806.IsMatrixLinearExistsPred20) (fr : MvpolyPolyCoeffStruct60) (artin_galois_le_lem_2234 : IsMatrixLinearEqPred912) : IsPolynomialRingsLePred46 := by
  rintro D C K M s ζ b b' ⟨⟨B, matrix_linear_le_lem_2338, ⟨M0, LinearRecurrenceNs110, -⟩, r1, r2, mvpoly_poly_eq_zero_of_prime_val_lem⟩, ⟨k, linear_recurrence_eq_lem_486, wt, t, Q, t1, hQ⟩, ⟨nu, artin_galois_le_lem_818⟩, co, matrixLinearDef_1292⟩ l
  classical
  have CoreArithmeticNs626 := (C.base 3 three_pos dvd_rfl).1
  have ConvexMeasureNs2218 := (C.base M M0 LinearRecurrenceNs110).1
  have c : ∀ {a j}, a ≤ 65536 → a ≤ A j b := ArtinGaloisNs2270.IsAbelianHeightsLePred24 B
  have mvpoly_poly_eq_lem_1986 : 1 ≤ b := le_trans (by decide) B
  have t0 : t ≠ 0 := by rintro rfl; norm_num at t1
  have WittSubspaceWeightNs10 : K.N ≤ b := le_trans (by simpa using LinearMap.finrank_le_finrank_of_injective (f := K.B.mulVecLin) K.op.2.2.2.1) matrix_linear_le_lem_2338.1
  have W : ∀ J, ∀ y ∈ D.X, C.θ 3 y (J 0) ≠ 0 → polynomialRingsDef_892 K.toComplexAnalyticNs30 (C.θ 3) k y J =
      t * (C.θ 3 y (J 0) ^ (k * (K.N + 1) + 1) * eval (norm_sum_eq_lem_28 (J 0) (C.θ 3 y)) (Q J)) := fun J y u v => by
    rw [← OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (hQ J).1, norm_sum_eq_lem_28, smul_inv_smul₀ v, (hQ J).2.2 y u]
  refine ⟨(Finset.univ ×ˢ C.𝒯 3 ×ˢ Finset.univ).image fun a : (Fin (K.N + 1) → _) × _ => CoreArithmeticNs16 (C.θ 3) (C.θ M) (a.1 0) a.2.2 ![Q a.1, ∏ l ∈ a.2.1, X l],
    Finset.card_image_le.trans (le_trans ?_ l), fun y u => ?_, Finset.forall_mem_image.2 fun ⟨J, T, i⟩ m => ?_⟩
  · simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    exact ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.tensorPower B (ArtinGaloisNs2270.IsIdealAbsExistsPred r1) (ArtinGaloisNs2270.ad (j := 0) B WittSubspaceWeightNs10 mvpoly_poly_eq_lem_1986)) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B ((Finset.card_le_univ _).trans (by
      rw [Fintype.card_finset, Fintype.card_fin]; exact ArtinGaloisNs2270.tensorPower (j := 0) B (c (by decide)) r1)) (ArtinGaloisNs2270.IsIdealAbsExistsPred r2))
  · obtain ⟨I, w⟩ := (wz D 3 _ _ _ three_pos dvd_rfl CoreArithmeticNs626 K.toComplexAnalyticNs30 y u).2
    obtain ⟨j, v⟩ := not_forall.1 fun a => w (det_eq_zero_of_column_eq_zero 0 a)
    obtain ⟨T, m, x⟩ := CoreArithmeticNs626.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 y u
    obtain ⟨i, i0⟩ := Function.ne_iff.1 (ConvexMeasureNs2218.model.ne y u)
    have v : C.θ 3 y ((I ∘ Equiv.swap 0 j) 0) ≠ 0 := by rwa [Function.comp, Equiv.swap_apply_left]
    refine ⟨_, Finset.mem_image_of_mem _ (a := (I ∘ Equiv.swap 0 j, T, i)) (by simpa using m), u, v, i0, Fin.forall_fin_two.2 ⟨fun a => ?_, ?_⟩⟩
    · refine mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) w ((det_permute (Equiv.swap 0 j) _).symm.trans
        (eq_zero_of_pow_eq_zero ((W _ y u v).trans ?_)))
      exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ a)
    · change eval _ (∏ l ∈ T, X l) ≠ 0
      simp only [map_prod, eval_X]
      exact Finset.prod_ne_zero_iff.2 fun l a => mul_ne_zero (inv_ne_zero v) (Finset.prod_ne_zero_iff.1 x l a)
  replace m := (Finset.mem_product.1 (Finset.mem_product.1 m).2).1
  have a := ac (i := J 0) (i' := i) (h := ![Q J, ∏ l ∈ T, X l]) finrankDef_12 lv K.toComplexAnalyticNs30 CoreArithmeticNs626 ConvexMeasureNs2218 LinearRecurrenceNs110
    ((ArtinGaloisNs2270.ad B (c (by decide)) (ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.IsIdealAbsExistsPred r1) (ArtinGaloisNs2270.IsIdealAbsExistsPred r2))).trans l) ((ArtinGaloisNs2270.ad (b := 3) B (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl) (c (by decide))).trans l)
    (Fin.forall_fin_two.2 ⟨abelian_heights_eq_lem_1156 (hQ J).2.1 b.le_succ, abelian_heights_eq_lem_1156 (mvpoly_poly_card_le_lem_16 T) (Nat.succ_le_succ
      ((Finset.card_le_univ T).trans ((Fintype.card_fin _).trans_le r1)))⟩) matrixLinearDef_1292 fun y u => by
    obtain ⟨γ, g1, g2⟩ := artin_galois_le_lem_818 y u.1 _ (by positivity) (matrix_linear_eq_of_finrank_lem m r1 rfl u)
    obtain ⟨τ, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := co γ g1
    refine ⟨_, artin_galois_eq_lem_10278, polynomial_rings_le_lem_1942 ((ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsIdealAbsExistsPred matrix_linear_le_lem_2338.1) (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl) (ArtinGaloisNs2270.ad (j := 0) (a := b) B le_rfl mvpoly_poly_eq_lem_1986))).trans l)
      ((c (by decide)).trans l) (norm_nonneg _) ?_⟩
    rw [WittSubspaceNs26.core_arithmetic_eq_lem_24950, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc, mul_assoc]
    refine (matrix_norm_abs_le_lem_8 (artin_galois_lt_lem_930 coreArithmeticDef_2204) _).trans ?_
    gcongr
    refine g2.trans ?_
    rw [mul_add ((b + 1 : ℕ) : ℝ), mul_one]
    gcongr
    exact_mod_cast b.succ_pos
  obtain ⟨-, q, G, G', S₀, S₁, f⟩ := fr D K 3 b k _ (C.θ 3) J B matrix_linear_le_lem_2338 mvpoly_poly_eq_zero_of_prime_val_lem wt.1 linear_recurrence_eq_lem_486 r1
    (fun i => by simpa only [mul_one] using (wt.2 1 (C.θ 3 · i)).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X _).symm⟩)
    (fun j f => (wt.2 j f).1) nu
  refine ⟨_, q, _, G, G', S₀, S₁, a, artin_galois_le_lem_2234 D 3 M _ _ _ q _ _ _ _ G G' S₀ S₁
    (Fin.cons (MvPolynomial.C t⁻¹ * X (Fin.castAdd _ 0)) fun l => X (Fin.natAdd 2 (Fin.castAdd _ l))) (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) LinearRecurrenceNs110
    (by exact fun y u => ⟨u.1, u.2.1, ne_zero_pow wt.1.ne' ((W J y u.1 u.2.1).trans_ne
      (mul_ne_zero t0 (mul_ne_zero (pow_ne_zero _ u.2.1) (u.2.2.2 0))))⟩) f
    (Fin.cases ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]; exact c (by decide)))
      fun l => (totalDegree_X _).trans_le (c (by decide))) (fun y u => ?_) b' (ArtinGaloisNs2270.core_arithmetic_le_lem_2860.trans_le ((ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)).trans l))⟩
  have e0 : C.θ 3 y (J 0) ^ (k * (K.N + 1) + 1) / polynomialRingsDef_892 K.toComplexAnalyticNs30 (C.θ 3) k y J =
      t⁻¹ * ψ (C.θ 3) (C.θ M) (J 0) i ![Q J, ∏ l ∈ T, X l] y (Fin.castAdd _ 0) := by
    rw [W J y u.1 u.2.1, polynomial_rings_eq_lem_1186, mul_left_comm, div_mul_cancel_left₀ (pow_ne_zero _ u.2.1), mul_inv]; rfl
  have e1 := fun l => (div_eq_inv_mul (C.θ 3 y l) _).trans (polynomial_rings_eq_lem_7434 (θ' := C.θ M) (i := J 0) (i' := i) (h := ![Q J, ∏ l ∈ T, X l]) y l).symm
  have p : (1 : ℝ) ≤ b := Nat.one_le_cast.2 mvpoly_poly_eq_lem_1986
  refine ⟨u.1, (a.op.2 y u).2.2, Fin.cases (e0.trans (by simp)) fun l => (e1 l).trans (eval_X _).symm,
    polynomial_rings_le_lem_1942 (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl) (c (by decide)) (by positivity) (le_trans ((pi_norm_le_iff_of_nonneg (by positivity)).2
      (Fin.cases ?_ fun l => ?_)) (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (norm_nonneg y)).trans
        (le_add_of_nonneg_left zero_le_one)) b.cast_nonneg))⟩
  · refine (congrArg _ e0).trans_le ((norm_mul _ _).trans_le (mul_le_mul ?_ (norm_le_pi_norm _ _) (norm_nonneg _) b.cast_nonneg))
    rw [norm_inv]; exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 t0)).2 t1
  · exact (congrArg _ (e1 l)).trans_le ((norm_le_pi_norm _ _).trans (le_mul_of_one_le_left (norm_nonneg _) p))

end PureShimuraBounds.PolynomialRingsNs1194.ArtinGaloisNs1958
