import Proofs.MatrixLinear.CCoreArithmeticLe
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs1172.C
open MvPolynomial Module Matrix ArtinGaloisNs2890.PolynomialRingsNs1370
open PolynomialRingsNs (ArtinGaloisStruct462 MatrixLinearNs2040 PolynomialRingsNs232)
open ArtinGaloisNs3042 (affineHeight)
noncomputable section
attribute [local irreducible] PolynomialRingsNs1172.absDef_436

theorem PolynomialRingsNs1532.mono {f : CoreArithmeticNs2062 2} {J β β' : ℕ} {H H' : ℝ} (h : PolynomialRingsNs1532 f J β H) (a : β ≤ β') (b : H ≤ H') : PolynomialRingsNs1532 f J β' H' :=
  let ⟨E, V, ⟨e1, e2⟩, v⟩ := h
  ⟨E, V, ⟨fun i => ⟨(e1 i).1, (e1 i).2.1, (e1 i).2.2.trans a⟩, e2⟩, fun i =>
    ⟨⟨(v i).1.1, (v i).1.2.trans a⟩, (v i).2.1.trans b, (v i).2.2⟩⟩
theorem PolynomialRingsNs1778.mono {f : CoreArithmeticNs2062 2} {E : CombinatoricsGraphNs8 2} {L L' : ℕ} (h : PolynomialRingsNs1778 f E L) (a : L' ≤ L) : PolynomialRingsNs1778 f E L' :=
  ⟨h.1, h.2.1, fun s t x y => h.2.2 s t x (y.trans a)⟩
theorem polynomial_rings_le_lem_452 {k x y : ℕ} (h : k + x + 4 ≤ y) : T k x ≤ absDef_436 y 1 := (core_arithmetic_le_lem_5216 k x).trans (core_arithmetic_le_lem_1846 h 1)

theorem polynomial_rings_eq_lem_3028 (one : IsMatrixLinearNeZeroPred4) (val_fld_2352 : MatrixLinearNs1352) (a7 : PolynomialRingsNs2220) (h_step_hyp_12812 : IsMatrixLinearEqPred612) (witt_subspace_le_of_fin_place_lem_18 : IsMatrixLinearIffPred96) (val_mem_lem_44 : PolynomialRingsNs1328) (h_step_hyp_43614 : IsLinIndepLePred2) : IsMatrixLinearLePred110 := by
  intro f n J c j hn hj w
  have d2 := c.matrix_linear_le_lem_2338.1
  obtain ⟨L, hL⟩ : ∃ L, L = T (220 * f.d) f.d := ⟨_, rfl⟩
  rw [← hL] at w
  have matrixLinearDef_724 : f.d ≤ L := hL ▸ core_arithmetic_le_lem_3080 _ _
  have bL : 65536 ≤ L := hL ▸ core_arithmetic_le_lem_6122 _ _
  have CoreArithmeticNs1946 : ∀ k ≤ 150, T k L ≤ n := fun k a => (core_arithmetic_le_lem_1264 (core_arithmetic_le_lem_6424 hL.le)).trans hn
  have MatrixLinearNs2280 : ∀ k ≤ 150, T k L ≤ c.m j := fun k a => (polynomial_rings_le_lem_452 ((show k + L + 4 ≤ L + 65536 by omega).trans
    (core_arithmetic_le_lem_5336 25 _))).trans w.2.2.1
  have L1 : L + f.d ≤ T 1 L := tensorLiouvilleDef_134 1 0 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 L)).add (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 matrixLinearDef_724)))
  have IsArtinGaloisEqPred1428 : 0 ≤ c.U := zero_le_one.trans c.matrix_linear_le_lem_2338.2.1
  have ConvexMeasureNs1344 : 15 * T 34 L ≤ J := c.matrix_linear_exists_lem_1164 (tensorLiouvilleDef_134 1 34 (Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 le_rfl)) le_rfl) (core_arithmetic_le_lem_5026 _ matrixLinearDef_724) (CoreArithmeticNs1946 _ (by omega))
  have CoreArithmeticNs820 : 65536 ≤ T 34 L := core_arithmetic_le_lem_6122 _ _
  have src : ∀ β k : ℕ, β ≤ T 34 L → k ≤ T 34 L → ¬ PolynomialRingsNs1532 f J β (k * c.U) := fun β k a b h => val_mem_lem_44 f n J c _ j (core_arithmetic_le_lem_5026 _ matrixLinearDef_724)
    ((core_arithmetic_le_lem_6424 le_rfl).trans (CoreArithmeticNs1946 _ (by omega))) (by omega) (h.mono a (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) IsArtinGaloisEqPred1428))
    ((core_arithmetic_le_lem_6424 le_rfl).trans (MatrixLinearNs2280 _ (by omega)))
  by_cases matrixLinearDef_900 : ∃ E, E ∣ f.matrix_linear_eq_lem_128 ∧ PolynomialRingsNs1778 f E L
  · obtain ⟨E, e1, e2⟩ := matrixLinearDef_900
    by_cases abs_sum_le_of_matrix_det_lem : ∀ i ≤ 4, (T 20 f.d : ℕ) * (PolynomialRingsNs988 (c.ι (j + i)) E).encard ≤ c.m (j + i)
    · obtain ⟨e, he, P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := a7 f _ c.toCoreArithmeticNs812 j E d2 (by omega) (e2.mono (by omega)) e1
        ((core_arithmetic_le_lem_3260 le_rfl matrixLinearDef_724).trans (MatrixLinearNs2280 30 (by omega))) abs_sum_le_of_matrix_det_lem
      have matrix_linear_eq_lem_9940 : f.d + 1 + e ≤ T 12 L := by
        have := core_arithmetic_le_lem_1264 he le_rfl matrixLinearDef_724
        exact tensorLiouvilleDef_134 2 10 (((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 _ matrixLinearDef_724)).add Le.abelian_heights_le_lem_14).add (Le.coreArithmeticDef_56 this))
      have := (h_step_hyp_43614 f n J c 1 e P one_pos ((core_arithmetic_le_lem_6424 matrix_linear_eq_lem_9940).trans (CoreArithmeticNs1946 _ (by omega))) p1 p2 (by rwa [f.matrix_linear_eq_lem_90]) j (by omega)).le (c.pr j) p1 p2
      have := MatrixLinearNs2280 12 (by omega)
      omega
    push Not at abs_sum_le_of_matrix_det_lem
    obtain ⟨i, core_arithmetic_le_lem_3792, hi⟩ := abs_sum_le_of_matrix_det_lem
    obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := val_fld_2352 f _ c.toCoreArithmeticNs812 _ L j (j + i) E d2 (le_trans (core_arithmetic_le_lem_1384 _ (tensorLiouvilleDef_134 1 20
      ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 _ _)).add (Le.coreArithmeticDef_56 le_rfl)) le_rfl)) hL.ge) w (by omega) (by omega) e2 e1 hi
    have := (core_arithmetic_le_lem_3080 _ _).trans mvpoly_poly_eq_lem_1986
    exact src _ _ (core_arithmetic_le_lem_5026 _) (core_arithmetic_le_lem_1264 (polynomial_rings_le_lem_1844 (j := 10) mvpoly_poly_eq_lem_1986)) (h_step_hyp_12812 f _ B E J c.matrix_linear_le_lem_2338 (e2.mono mvpoly_poly_eq_lem_1986) polynomial_rings_eq_lem_4406)
  rcases witt_subspace_le_of_fin_place_lem_18 f _ L J c.matrix_linear_le_lem_2338 (by omega) (fun E a b => matrixLinearDef_900 ⟨E, a, b⟩) with h | ⟨G, g1, ⟨G', g2⟩, coreArithmeticDef_2204⟩
  · exact src _ _ (core_arithmetic_le_lem_1384 34 L1) (core_arithmetic_le_lem_1384 34 L1) h
  obtain ⟨linear_recurrence_eq_lem_486, a, a0, linear_recurrence_eq_lem_500⟩ := val_mem_lem f _ c.toCoreArithmeticNs812 j J (by omega)
  have linear_recurrence_eq_lem_320 := one _ _ _ _ _ _ a (c.pr j) a0 linear_recurrence_eq_lem_500 ((c.one j (by omega) 1 _ G {y | eval y G = 0} one_pos g1 ((tensorLiouvilleDef_134 3 3
    ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_3260 le_rfl matrixLinearDef_724)).mul ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 _ matrixLinearDef_724)).pow Le.abelian_heights_le_lem_14)) le_rfl).trans (CoreArithmeticNs1946 6 (by omega))) (fun _ => id)
    (fun y h x => (ArtinGaloisNs2890.matrix_linear_eq_lem_136 g1.1.2 x y).trans (mul_eq_zero_of_right _ h)) (by rw [f.matrix_linear_eq_lem_90]; exact coreArithmeticDef_2204)).anti fun t h => by
      obtain ⟨s, h⟩ := matrix_linear_exists_lem_1032 f h
      replace h : eval (f.matrix_linear_exists_lem_20^[s] (IsConvexMeasureExistsPred2 (c.ι j) t.rep)) G = 0 := by rw [g2, map_mul, h, zero_mul]
      induction s with
      | zero => exact h
      | succ s ih => exact ih ((coreArithmeticDef_2204 _).2 (by rwa [Function.iterate_succ_apply'] at h)))
  have linear_recurrence_eq_lem_844 := c.le (j + J) (by omega)
  have linear_recurrence_eq_lem_372 : 2 * c.D ≤ f.d ^ J := (Nat.mul_le_mul (by have := CoreArithmeticNs1946 34 (by omega); omega)
    (Nat.le_self_pow (show ex f.d ≠ 0 by rw [ex]; omega) _)).trans c.matrix_linear_mem_of_mvpoly_poly_lem_134
  exact ((Nat.mul_le_mul_right _ linear_recurrence_eq_lem_372).trans (linear_recurrence_eq_lem_486.ge.trans (Nat.mul_le_mul_left _ linear_recurrence_eq_lem_844))).not_gt
    ((Nat.mul_lt_mul_of_pos_right linear_recurrence_eq_lem_320 c.matrix_linear_le_lem_2436).trans_eq (mul_right_comm _ _ _))

theorem jump {m : ℕ → ℕ} {δ D M R : ℕ} (h2 : 2 ≤ δ) (h : ∀ j ≤ R, m j ≤ D) (r j : ℕ) (a : D < δ ^ r * m j) (b : j + r * M ≤ R) :
    ∃ j', j ≤ j' ∧ j' + M ≤ R ∧ m j ≤ m j' ∧ ∀ i ≤ M, m (j' + i) ≤ δ * m j' := by
  induction r generalizing j with
  | zero => rw [pow_zero, one_mul] at a; exact absurd (h j (by omega)) (by omega)
  | succ r ih =>
    rw [Nat.succ_mul] at b
    by_cases e : ∀ i ≤ M, m (j + i) ≤ δ * m j
    · exact ⟨j, le_rfl, by omega, le_rfl, e⟩
    push Not at e
    obtain ⟨i, e1, e2⟩ := e
    obtain ⟨j', c, c1, c2, c'⟩ := ih (j + i) (a.trans_le (by rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ e2.le)) (by omega)
    exact ⟨j', by omega, c1, ((Nat.le_mul_of_pos_left _ (by omega)).trans e2.le).trans c2, c'⟩

theorem polynomial_rings_exists_lem_718 : IsMatrixLinearEqPred214 := fun matrix_linear_le_of_matrix_lem_2 matrix_linear_eq_lem_1818 core_arithmetic_lt_lem_330 δ h2 => by
  obtain ⟨L, hL⟩ : ∃ L, L = T (220 * δ) δ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = absDef_436 (T 25 L) 1 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = T 120 b := ⟨_, rfl⟩
  have matrixLinearDef_724 : δ ≤ T 0 L := core_arithmetic_le_lem_5026 0 (hL ▸ core_arithmetic_le_lem_3080 _ _)
  have mvpoly_poly_eq_lem_1986 : T (300 * δ) δ ≤ b := hb ▸ polynomial_rings_le_lem_452 (tensorLiouvilleDef_134 3 0 (((Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 matrixLinearDef_724)).add (Le.coreArithmeticDef_56 matrixLinearDef_724)).add Le.abelian_heights_le_lem_14))
  have MatrixLinearNs380 : L ≤ b := hL ▸ (core_arithmetic_le_lem_3260 (by omega) le_rfl).trans mvpoly_poly_eq_lem_1986
  have cont_sum_eq_lem_2 : δ ≤ b := (core_arithmetic_le_lem_3080 _ _).trans mvpoly_poly_eq_lem_1986
  have norm_iff_lem_82 : b ≤ n := hn ▸ core_arithmetic_le_lem_3080 _ _
  refine ⟨n * n, ?_, ⟨fun d => ?_⟩⟩
  · have l : Le (120 + (0 + 1)) b n := hn ▸ (Le.coreArithmeticDef_56 le_rfl).T 120
    refine ((l.mul l) ((core_arithmetic_le_lem_6122 _ _).mono mvpoly_poly_eq_lem_1986)).trans ?_
    rw [hb, abs_le_lem_1250]
    exact core_arithmetic_le_lem_1846 (tensorLiouvilleDef_134 1 (220 * δ + 26) (Le.add Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_1384 _ hL.le)))) 1
  obtain ⟨F, rfl, ⟨c⟩⟩ := matrix_linear_le_of_matrix_lem_2 δ n h2 (((core_arithmetic_le_lem_3260 (by omega) le_rfl).trans mvpoly_poly_eq_lem_1986).trans norm_iff_lem_82) d
  generalize d.J = J at c
  have w : F.d ^ (L + T 60 b + L) ≤ n := le_trans (tensorLiouvilleDef_134 4 60 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 _ cont_sum_eq_lem_2)).pow
    (((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 _ MatrixLinearNs380)).add (Le.coreArithmeticDef_56 le_rfl)).add (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 _ MatrixLinearNs380))))) hn.ge
  have w' := c.core_arithmetic_eq_of_matrix_lem_476 w
  obtain ⟨i, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := core_arithmetic_lt_lem_330 F n J c b L cont_sum_eq_lem_2 hn.ge (by omega)
  have a : L + T 60 b + L + Nat.log F.d c.D * L ≤ J := (Nat.pow_le_pow_iff_right h2).1 (le_trans (by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul w ((Nat.pow_le_pow_left (Nat.pow_log_le_self _ c.matrix_linear_le_lem_2436.ne') L).trans
      (Nat.pow_le_pow_right c.matrix_linear_le_lem_2436 hL.le))) c.matrix_linear_mem_of_mvpoly_poly_lem_134)
  obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064⟩ := jump (R := J) (M := L) h2 (fun j e => c.le j (by omega)) (Nat.log F.d c.D + 1) (L + i)
    ((Nat.lt_pow_succ_log_self h2 _).trans_le (Nat.le_mul_of_pos_right _ (c.pr _).nat_deg_exists_lem_2)) (by rw [Nat.succ_mul]; omega)
  exact matrix_linear_eq_lem_1818 F n J c j (mvpoly_poly_eq_lem_1986.trans norm_iff_lem_82) (by omega) (hL ▸ ⟨by omega, by omega, by omega, prop_fld_1064⟩)

end
end PolynomialRingsNs1172.C
