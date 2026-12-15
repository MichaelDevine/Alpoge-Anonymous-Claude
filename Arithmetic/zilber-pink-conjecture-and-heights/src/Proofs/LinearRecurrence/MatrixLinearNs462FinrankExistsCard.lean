import Proofs.LinearRecurrence.MatrixLinearNs462Matrix892

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.MatrixLinearNs462
open Matrix Polynomial PureShimura.L
open PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open CoreArithmeticNs2568 (Val MatrixLinearNs2280)
variable {n : ℕ}

theorem finrank_exists_of_card_abs_lem {M B : CoreArithmeticNs1920 n ℚ} {P : ℂ[X]} (h : aeval (polynomial_rings_eq_of_matrix_lem_166 M) P = polynomial_rings_eq_of_matrix_lem_166 B) : B ∈ Algebra.adjoin ℚ {M} := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have : B = ∑ k ∈ Finset.range (P.natDegree + 1), φ (P.coeff k) • M ^ k := by
    ext i j
    have a := congrArg (fun A => φ (A i j)) h
    simp only [aeval_eq_sum_range, Matrix.sum_apply, map_sum] at a
    rw [Matrix.sum_apply]
    refine (LinearMap.congr_fun e (B i j)).symm.trans (a.symm.trans (Finset.sum_congr rfl fun k _ => ?_))
    rw [← show polynomial_rings_eq_of_matrix_lem_166 (M ^ k) = polynomial_rings_eq_of_matrix_lem_166 M ^ k from map_pow matrixDef_892 M k, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (φ _),
      ← smul_eq_mul ((M ^ k) i j), ← map_smul, Rat.smul_def]
    rfl
  exact this ▸ sum_mem fun k _ => Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ M) k) _
theorem prod_mem_of_submodule_lem_12 {A : CoreArithmeticNs1920 n ℚ} (a : (minpoly ℚ A).Separable) : ∃ S : Finset ℂ, S.card ≤ n ∧ aeval (polynomial_rings_eq_of_matrix_lem_166 A) (∏ z ∈ S, (X - C z)) = 0 := by
  obtain ⟨S, c, -, e⟩ := computable_abs_exists_lem ((minpoly.monic (Matrix.isIntegral A)).map (algebraMap ℚ ℂ)) a.map
  refine ⟨S, c.trans (natDegree_map_le.trans (matrix_linear_le_lem_882 A)), ?_⟩
  rw [← e, aeval_map_algebraMap]
  exact (aeval_algHom_apply matrixDef_892 A _).trans (by rw [minpoly.aeval, map_zero])
theorem deriv_val_exists_of_mvpoly_poly_lem {A B : CoreArithmeticNs1920 n ℚ} (c : Commute A B) (a : (minpoly ℚ A).Separable) (b : (minpoly ℚ B).Separable) :
    ∃ k : ℕ, k ≤ n ^ 4 ∧ B ∈ Algebra.adjoin ℚ {A + (k : ℚ) • B} := by
  obtain ⟨S, cS, coreArithmeticDef_1410⟩ := prod_mem_of_submodule_lem_12 a
  obtain ⟨T, convexMeasureDef_830, eT⟩ := prod_mem_of_submodule_lem_12 b
  obtain ⟨s1, s2⟩ := norm_le_lem_1096 coreArithmeticDef_1410
  obtain ⟨t1, t2⟩ := norm_le_lem_1096 eT
  obtain ⟨_, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ((S ×ˢ T) ×ˢ (S ×ˢ T)).image fun q => (q.1.1 - q.2.1) / (q.2.2 - q.1.2))
    (t := (Finset.range (n ^ 4 + 1)).image (Nat.cast : ℕ → ℂ)) (by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      refine Nat.lt_succ_of_le (Finset.card_image_le.trans ?_)
      rw [Finset.card_product, Finset.card_product]
      exact (Nat.mul_le_mul (Nat.mul_le_mul cS convexMeasureDef_830) (Nat.mul_le_mul cS convexMeasureDef_830)).trans_eq (by ring))
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 linear_recurrence_eq_lem_486
  have j : Set.InjOn (fun q : ℂ × ℂ => q.1 + k * q.2) (S ×ˢ T : Finset _) := fun q h q' h' (e : q.1 + k * q.2 = q'.1 + k * q'.2) => by
    by_cases o : q'.2 - q.2 = 0
    · exact Prod.ext (by linear_combination e + k * o) (sub_eq_zero.1 o).symm
    · exact (linear_recurrence_eq_lem_500 (Finset.mem_image.2 ⟨(q, q'), Finset.mem_product.2 ⟨h, h'⟩, by rw [div_eq_iff o]; linear_combination e⟩)).elim
  refine ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), finrank_exists_of_card_abs_lem (P := Lagrange.interpolate (S ×ˢ T) (fun q => q.1 + k * q.2) Prod.snd) ?_⟩
  have o : ∑ q ∈ S ×ˢ T, MatrixLinearNs2828 S (polynomial_rings_eq_of_matrix_lem_166 A) q.1 * MatrixLinearNs2828 T (polynomial_rings_eq_of_matrix_lem_166 B) q.2 = 1 := by
    rw [Finset.sum_product' (f := fun z w => MatrixLinearNs2828 S (polynomial_rings_eq_of_matrix_lem_166 A) z * MatrixLinearNs2828 T (polynomial_rings_eq_of_matrix_lem_166 B) w), ← Finset.sum_mul_sum, s1, t1, one_mul]
  refine (mul_one _).symm.trans (Eq.trans ?_ (mul_one _))
  rw [← o, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q h => ext_iff_mulVec.2 fun u => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 h
  have e2 : polynomial_rings_eq_of_matrix_lem_166 B * (MatrixLinearNs2828 S (polynomial_rings_eq_of_matrix_lem_166 A) q.1 * MatrixLinearNs2828 T (polynomial_rings_eq_of_matrix_lem_166 B) q.2) = q.2 • (MatrixLinearNs2828 S (polynomial_rings_eq_of_matrix_lem_166 A) q.1 * MatrixLinearNs2828 T (polynomial_rings_eq_of_matrix_lem_166 B) q.2) := by
    rw [← mul_assoc, (s2 _ h1).2 (polynomial_rings_eq_of_matrix_lem_166 B) (c.symm.map matrixDef_892), mul_assoc]
    exact (congrArg _ (t2 _ h2).1).trans (mul_smul_comm _ _ _)
  rw [e2, ← mulVec_mulVec, ev (z := q.1 + k * q.2), Lagrange.eval_interpolate_at_node _ j h, smul_mulVec]
  rw [show polynomial_rings_eq_of_matrix_lem_166 (A + (k : ℚ) • B) = polynomial_rings_eq_of_matrix_lem_166 A + polynomial_rings_eq_of_matrix_lem_166 ((k : ℚ) • B) from map_add matrixDef_892 _ _, linear_recurrence_eq_lem_484, mulVec_mulVec, add_mul, smul_mul_assoc, e2,
    ← mul_assoc, (s2 _ h1).1, smul_mul_assoc, smul_smul, ← add_smul, smul_mulVec]

variable {D : PolynomialRingsNs280} {𝔱 : MatrixLinearNs1520 D.n} {x : IsPolynomialRingsEqPred490 D.n ℝ}
theorem den (o : D.ConvexMeasureNs1540 𝔱 x) {δ : CoreArithmeticNs1920 D.n ℚ} {N : ℕ} (h : D.Hom D δ) (d : CoreArithmeticNs3878 N δ) (fx : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) :
    ∃ d ≤ (2 * N) ^ ((D.n + 1) * (D.n + 1)), D.SchemesCurvesNs30 𝔱 d := by
  obtain ⟨p, u, A, -, eA, -⟩ := d
  have f : submoduleMatrixMatrixDef_2 δ *ᵥ x = x := sub_eq_zero.1 (WittSubspaceNs26.submodule_mem_lem_98 ((submoduleMatrixMatrixDef_2 δ).mulVecLin - LinearMap.id) ⊥
    (fun a m => sub_eq_zero.2 ((matrix_eq_lem_1592 δ a).trans (congrArg matrix_linear_prop_of_prime_lem_26 ((fx a).1 m)))) o.2.2)
  obtain ⟨s, b⟩ := prime_spectrum_ideal_norm_ideal_le_lem_2 o.1 h.1 u (by rw [submodule_abs_mem_lem_16 h, f]) N
  obtain ⟨g, G, e⟩ := linear_recurrence_exists_of_separable_norm_lem (eA ▸ (Matrix.isIntegral A).map matrixDef_634) s b
  obtain ⟨k, K, r, e'⟩ := G.matrix_linear_exists_of_poly_lem N (by simp)
  obtain ⟨d, d0, d1, v, w, e1⟩ := K.matrix_linear_eq_lem_10600 p
  have i := mul_nonsing_inv δ u.isUnit
  have q : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p.ne'
  have c : ∀ a, submoduleDef_248 (aeval A (k * C (w.eval (N : ℤ))) *ᵥ a) = aeval ((N : ℚ) • δ) (k * C (w.eval (N : ℤ))) *ᵥ submoduleDef_248 a := fun a => by
    rw [WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974, ← eA]
    exact congrArg (· *ᵥ submoduleDef_248 a) (aeval_algHom_apply matrixDef_634 A _).symm
  refine ⟨d, d1, d0, fun a => ⟨_, (congrArg (· ∈ 𝔱) (c a)).mpr ((fx _).2 ?_), fun y m => ?_⟩⟩
  · have := congrArg (fun p => aeval ((N : ℚ) • δ) (p * C (w.eval (N : ℤ))) *ᵥ submoduleDef_248 a) e'
    beta_reduce at this
    rw [mul_assoc, mul_assoc g, map_mul, map_mul _ g, e, zero_mul, zero_mulVec, ← mulVec_mulVec, map_sub, aeval_X, aeval_C, sub_mulVec,
      sub_eq_zero, map_natCast, smul_mulVec, natCast_mulVec] at this
    exact smul_right_injective _ q this
  · have a1 : ((N : ℚ) • δ)ᵀ * matrix_linear_mem_lem_2370 D.L ℚ = matrix_linear_mem_lem_2370 D.L ℚ * (N : ℚ) • δ⁻¹ := by
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← mul_one (_ * matrix_linear_mem_lem_2370 D.L ℚ), ← i, ← mul_assoc, MatrixLinearNs2814.matrix_linear_mem_lem_2370 h.1 i]
    have a2 : ((N : ℚ) • δ⁻¹) *ᵥ y = (N : ℚ) • y := by
      rw [smul_mulVec]
      congr 1
      conv_lhs => rw [← (fx y).1 m, mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec]
    have a3 : k.eval (N : ℤ) * w.eval (N : ℤ) = d := by
      have := congrArg (eval (N : ℤ)) e1
      simpa [mul_comm] using this
    rw [c, sub_dotProduct, matrixMatrixDef_250, matrix_linear_eventually_lem_2 a1, ← mulVec_mulVec, ← aeval_map_algebraMap ℚ, ev a2, mulVec_smul, dotProduct_smul, smul_dotProduct,
      eval_natCast_map, eval_mul, eval_C]
    exact sub_eq_zero.2 (congrArg (· • _) (((congrArg (algebraMap ℤ ℚ) a3).trans (map_natCast _ d)).symm))
theorem matrixLinearDef_1370 (o : D.ConvexMeasureNs1540 𝔱 x) (ce : D.cen 𝔱 = 𝔱) {b : IsPolynomialRingsEqPred490 D.n ℚ} (m : b ∈ 𝔱) : (minpoly ℚ (ad D.L ℚ b)).Separable := by
  have c : Commute (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 b)) (ad D.L ℝ x) := by
    have := matrix_linear_eq_lem_4996 (L := D.L) x (matrix_linear_prop_of_prime_lem_26 b)
    rw [matrix_linear_iff_lem_1038.1 (submodule_iff_lem_144 (ce.ge m)) x o.2.2, sum_eq_zero_lem_176] at this
    exact (sub_eq_zero.1 this.symm).symm
  refine separable_prop_lem_24 (R' := -ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 b)) (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 o.1) ?_ ?_ <;> rw [← matrix_eq_lem_2154]
  · rw [PolynomialRingsNs280.exp_norm_exists_lem_6, mul_neg, neg_mul_neg, ← mul_assoc, matrix_linear_eq_lem_290, neg_mul, neg_neg, mul_assoc, mul_assoc,
      ((Commute.one_right _).add_right ((c.pow_right 2).smul_right (2 : ℝ))).eq]
  · exact (Commute.refl _).neg_right

theorem core_arithmetic_eq_lem_246 (matrix_linear_exists_lem_470 : IsArtinGaloisExistsPred504) (artin_galois_le_lem_820 : IsAbsExistsPred70) : combinatoricsGraphDef_604 := fun D => by
  obtain ⟨c, PP, c0, R⟩ := matrix_linear_exists_lem_470 D
  choose C hC using fun P => MatrixLinearNs806.MatrixLinearNs160.abs_exists_lem_68 (D := D) artin_galois_le_lem_820 P c0
  obtain ⟨K, hK⟩ := (Set.finite_range fun q : Fin D.n × Fin D.n × Fin D.n => (D.L.c q.1 q.2.1 q.2.2).natAbs).bddAbove
  generalize hm : (D.n + 1) * (D.n + 1) = m
  generalize IsConvexMeasureExistsPred82 : 2 * (D.n ^ 7 * K * PP.sup C + 1) = Z
  refine ⟨(Z + 4 * m) * m, fun 𝔱 x δ N o ce h deriv_norm_integral_le_lem_2 fx => ?_⟩
  obtain ⟨d₁, b₁, mvpoly_poly_det_exists_lem_2⟩ := den o h deriv_norm_integral_le_lem_2 fx
  obtain ⟨γ, hγ, P, hP, r⟩ := R x o.1
  have artinGaloisDef_260 := ((card_abs_eq_lem_4 D 3).1 γ).1 hγ |>.1
  have norm_sum_eq_lem_28 := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 card_abs_eq_lem_4 matrix_linear_eq_lem_10740 artinGaloisDef_260 (abelian_heights_eq_lem_404 o)).1
  obtain ⟨-, v, pj, bv⟩ := hC P _ _ _ r norm_sum_eq_lem_28 (WittSubspaceNs26.matrix_linear_eq_lem_7278 artinGaloisDef_260 mvpoly_poly_det_exists_lem_2)
  have matrixLinearDef_184 : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => matrix_linear_iff_lem_1120.1 (ce.ge q) a p
  have gi : ∀ y, submoduleDef_162 γ⁻¹ *ᵥ submoduleDef_162 γ *ᵥ y = y := fun y => by rw [mulVec_mulVec]; exact (congrArg (· *ᵥ y) (matrix_linear_eq_lem_8980 γ).2).trans (one_mulVec y)
  have tm : ∀ w, submoduleDef_248 (γ⁻¹.1 *ᵥ v *ᵥ w) ∈ 𝔱 := fun w => by
    obtain ⟨y, p, e⟩ := (pj.2 w).1
    rw [WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974, ← e]
    exact (congrArg (· ∈ 𝔱) (gi y)).mpr p
  have I : ∀ s : Finset (Fin D.n), ∃ w : IsPolynomialRingsEqPred490 D.n ℤ, (∀ i, |((v *ᵥ w) i : ℝ)| ≤ s.card * (D.n ^ 4 * (C P * d₁ ^ 2 : ℕ))) ∧ ∀ j ∈ s,
      ad D.L ℚ (submoduleDef_248 (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1)) ∈ Algebra.adjoin ℚ {ad D.L ℚ (submoduleDef_248 (γ⁻¹.1 *ᵥ v *ᵥ w))} := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | insert j s IsAbsExistsPred342 ih =>
      obtain ⟨w, logFinPlaceDef, matrix_linear_iff_lem_906⟩ := ih
      obtain ⟨k, matrixLinearDef_962, abelian_heights_le_lem_112⟩ := deriv_val_exists_of_mvpoly_poly_lem (sub_eq_zero.1 (by rw [← matrix_linear_eq_lem_4996, matrixLinearDef_184 _ (tm w) _ (tm (Pi.single j 1)), sum_eq_zero_lem_176])) (matrixLinearDef_1370 o ce (tm w))
        (matrixLinearDef_1370 o ce (tm (Pi.single j 1)))
      refine ⟨w + (k : ℤ) • Pi.single j 1, fun i => ?_, ?_⟩
      · rw [mulVec_add, mulVec_smul, Finset.card_insert_of_notMem IsAbsExistsPred342, mulVec_single_one, Pi.add_apply, Int.cast_add, Nat.cast_succ,
          add_one_mul]
        refine (abs_add_le _ _).trans (add_le_add (logFinPlaceDef i) ?_)
        rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
        exact mul_le_mul (by exact_mod_cast matrixLinearDef_962) (bv i j) (abs_nonneg _) (by positivity)
      · rw [show submoduleDef_248 (γ⁻¹.1 *ᵥ v *ᵥ (w + (k : ℤ) • Pi.single j 1)) = submoduleDef_248 (γ⁻¹.1 *ᵥ v *ᵥ w) + (k : ℚ) • submoduleDef_248 (γ⁻¹.1 *ᵥ v *ᵥ Pi.single j 1) by
          rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul]; ext i; simp only [submoduleDef_248, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rfl,
          matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314]
        refine Finset.forall_mem_insert _ _ _ |>.2 ⟨abelian_heights_le_lem_112, fun i p => Algebra.adjoin_singleton_le ?_ (matrix_linear_iff_lem_906 i p)⟩
        exact (add_mem_cancel_right (Subalgebra.smul_mem _ abelian_heights_le_lem_112 (k : ℚ))).1 (Algebra.self_mem_adjoin_singleton ℚ _)
  obtain ⟨w, logFinPlaceDef, matrix_linear_iff_lem_906⟩ := I Finset.univ
  have ta := tm w
  have ga : γ.1 *ᵥ γ⁻¹.1 *ᵥ v *ᵥ w = v *ᵥ w := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  generalize γ⁻¹.1 *ᵥ v *ᵥ w = a at ta ga matrix_linear_iff_lem_906
  have al : ∀ b ∈ 𝔱, ad D.L ℚ b ∈ Algebra.adjoin ℚ {ad D.L ℚ (submoduleDef_248 a)} := fun b p => gi b ▸ MatrixLinearNs806.MatrixLinearNs160.computable_le_lem_16 pj norm_sum_eq_lem_28
    (W := (Algebra.adjoin ℚ {ad D.L ℚ (submoduleDef_248 a)}).toSubmodule.comap (matrixDef_478 D.L ℚ ∘ₗ (submoduleDef_162 γ⁻¹).mulVecLin))
    (fun j => by have := matrix_linear_iff_lem_906 j (Finset.mem_univ j); rwa [WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974] at this) ⟨b, p, rfl⟩
  have zc : matrixDef_634 (ad D.L ℤ a) = ad D.L ℚ (submoduleDef_248 a) := by
    ext i j; change ((ad D.L ℤ a i j : ℤ) : ℚ) = _; simp [ad, submoduleDef_248, Matrix.sum_apply, -zsmul_eq_mul]
  obtain ⟨g, G, e⟩ := linear_recurrence_exists_of_separable_norm_lem (R := D.n ^ 7 * K * (C P * d₁ ^ 2) + 1) (zc ▸ (Matrix.isIntegral _).map matrixDef_634) (matrixLinearDef_1370 o ce ta) fun z u ne e => by
    rw [show polynomial_rings_eq_of_matrix_lem_166 (ad D.L ℚ (submoduleDef_248 a)) = ad D.L ℂ fun i => a i by ext i j; simp [polynomial_rings_eq_of_matrix_lem_166, ad, submoduleDef_248, Matrix.sum_apply]] at e
    have e' : artinGaloisDef_1108 ℂ γ *ᵥ _ = artinGaloisDef_1108 ℂ γ *ᵥ _ := congrArg (artinGaloisDef_1108 ℂ γ *ᵥ ·) e
    rw [mulVec_mulVec, matrix_linear_eq_lem_11240 artinGaloisDef_260, ← mulVec_mulVec, mulVec_smul, show artinGaloisDef_1108 ℂ γ *ᵥ (fun i => (a i : ℂ)) = fun i => ((v *ᵥ w) i : ℂ) by
      rw [← ga]; ext i; simp [mulVec, dotProduct]] at e'
    refine (linear_recurrence_le_lem_74 (Y := D.n * (D.n * (D.n ^ 4 * (C P * d₁ ^ 2 : ℕ)) * K)) (by positivity) (fun i j => ?_) (fun z => ne ?_) e').trans ?_
    · rw [ad, Matrix.sum_apply]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (D.n * (D.n ^ 4 * (C P * d₁ ^ 2 : ℕ)) * K : ℝ) fun k _ => ?_).trans_eq
        (by simp))
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Matrix.map_apply, Complex.norm_intCast, Complex.norm_intCast]
      refine mul_le_mul (by simpa using logFinPlaceDef k) ?_ (abs_nonneg _) (by positivity)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hK ⟨(k, i, j), rfl⟩
    · rw [← one_mulVec u, ← (matrix_linear_eq_lem_8980 γ).2, ← mulVec_mulVec, z, mulVec_zero]
    · push_cast; linarith
  obtain ⟨k, F, s, e'⟩ := G.matrix_linear_exists_of_poly_lem 0 (by rw [Int.cast_zero, norm_zero]; positivity)
  obtain ⟨d, d0, d1, u, u', e1⟩ := F.matrix_linear_eq_lem_10600 (Nat.succ_pos _)
  have B : 2 * (D.n ^ 7 * K * (C P * d₁ ^ 2) + 1) ≤ (N + 2) ^ (Z + 4 * m) := by
    have a1 : d₁ ^ 2 ≤ (N + 2) ^ (4 * m) := (Nat.pow_le_pow_left (b₁.trans (Nat.pow_le_pow_left
      (show 2 * N ≤ (N + 2) ^ 2 by nlinarith) _)) 2).trans_eq (by rw [hm, ← pow_mul, ← pow_mul]; congr 1; omega)
    have a2 : Z ≤ (N + 2) ^ Z := (Nat.lt_pow_self (by omega)).le
    have a3 := Nat.mul_le_mul_left (D.n ^ 7 * K) (Nat.mul_le_mul_right (d₁ ^ 2) (Finset.le_sup (f := C) hP))
    have polynomial_rings_le_lem_1128 := Nat.pow_pos (n := 2) mvpoly_poly_det_exists_lem_2.1
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul a2 a1)
    rw [← IsConvexMeasureExistsPred82]; nlinarith
  refine ⟨a, _, d, fun b => ⟨⟨matrixLinearDef_184 _ ta b, fun z => ce.le (matrix_linear_iff_lem_1120.2 fun y p => ?_)⟩, al b⟩, ⟨F.mvpolyPolyDef_182, F.dg, by simp, ?_, fun z p => ?_⟩,
    d0, d1.trans ?_, Ideal.mem_span_pair.2 ⟨u, u', e1⟩⟩
  · obtain ⟨q, e⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℚ _).le (al y p)
    have e : aeval (ad D.L ℚ (submoduleDef_248 a)) q = ad D.L ℚ y := e
    have a1 := ev ((matrixLinearDef_184 _ ta y p).trans (zero_smul ℚ y).symm) q
    have a2 := ev (z.trans (zero_smul ℚ b).symm) q
    rw [e] at a1 a2
    obtain h0 | rfl := smul_eq_zero.1 (a1.symm.trans (matrix_linear_eq_zero_lem_986 y))
    · rw [a2, h0, zero_smul]
    · rw [sum_eq_zero_lem_176, zero_mulVec]
  · refine Matrix.map_injective (Int.cast_injective (α := ℚ)) ((aeval_algHom_apply matrixDef_634 _ _).symm.trans (Eq.trans ?_ (map_zero matrixDef_634).symm))
    rw [zc, e', map_mul, e, zero_mul]
  · refine (F.IsMvpolyPolyCoeffNeZeroPred z (aeval_eq_zero_of_mem_rootSet p)).trans (Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ two_pos).trans (B.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by rw [← hm]; positivity))))))
  · rw [hm, pow_mul]; exact Nat.pow_le_pow_left B m
end PureShimura.ArtinGaloisNs896.MatrixLinearNs462
