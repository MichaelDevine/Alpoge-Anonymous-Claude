import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart12
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticMatrixPart2
import Proofs.MatrixLinear.CoreArithmeticNs2522CardEq178

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem CoreArithmeticNs194.combinatorics_graph_eq_lem_5444 (T : CoreArithmeticNs194 (Fin g)) : ∃ γ : CombinatoricsGraphNs704 (Fin g),
    (∀ a, γ.map a = T.map a + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) ∧ ∀ a, γ.phase a = ex (sym (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map a)) := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (core_arithmetic_eq_lem_118 n l) = core_arithmetic_eq_lem_118 n l' := fun n l =>
    (T.prop_fld_302 l).imp fun l' e => by rw [core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278)),
    fun a => ex (sym (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map a)), fun n a a' => ?_, ⟨T.det_eq_lem_278, by simp⟩,
    fun a => card_norm_sum_ne_zero_lem _, fun M l _ => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · simp only [CoreArithmeticNs22, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.prop_fld_32 l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, PolynomialRingsNs1402.matrix_linear_eq_lem_5380, PolynomialRingsNs1402.matrix_linear_eq_lem_7888, PolynomialRingsNs1402.matrix_linear_eq_lem_4696, ex, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.det_eq_lem_278.1 ⬝ᵥ l'.2 - T.det_eq_lem_278.2 ⬝ᵥ l'.1)]
    generalize T.det_eq_lem_278.1 ⬝ᵥ l'.2 - T.det_eq_lem_278.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring

theorem combinatorics_graph_eq_lem_5174 {b b' : MatrixLinearNs1568 (Fin g) M} (h : CoreArithmeticNs22 1 (IsConvexMeasureExistsPred2 b) (IsConvexMeasureExistsPred2 b')) : b = b' := by
  obtain ⟨l, hl⟩ := h
  have key (u v : Fin M) (k : ℤ) (e : (u : ℝ) / M - (v : ℝ) / M = k) : u = v := by
    have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 u.pos.ne'
    rw [← sub_div, div_eq_iff M0] at e
    have e' : ((u : ℕ) : ℤ) - (v : ℕ) = k * M := by exact_mod_cast e
    have := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left k e'.symm) (abs_lt.2 (by omega))
    omega
  exact Prod.ext (funext fun i => key _ _ (l.1 i) (by simpa [IsConvexMeasureExistsPred2, core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem] using congrFun (congrArg Prod.fst hl) i))
    (funext fun i => key _ _ (l.2 i) (by simpa [IsConvexMeasureExistsPred2, core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem] using congrFun (congrArg Prod.snd hl) i))

theorem combinatorics_graph_eq_lem_5814 (hM : M ≠ 0) (b : MatrixLinearNs1568 (Fin g) M) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym (IsConvexMeasureExistsPred2 b) (polynomial_rings_ne_zero_of_matrix_abs_lem l)) ^ (2 * M) = 1 := by
  have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [PolynomialRingsNs1402.witt_eq_of_prime_lem_20, PolynomialRingsNs1402.matrix_linear_eq_lem_5380, PolynomialRingsNs1402.matrix_linear_eq_lem_4696]
  generalize (PolynomialRingsNs1402.up b).1 ⬝ᵥ l.2 - (PolynomialRingsNs1402.up b).2 ⬝ᵥ l.1 = k
  generalize l.1 ⬝ᵥ l.2 = m
  rw [ex, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (M * m + k)]
  congr 1
  push_cast
  field_simp

theorem CoreArithmeticNs194.combinatorics_graph_prop_lem_666 (T : CoreArithmeticNs194 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : CoreArithmeticNs160 g M, ∀ Ω W κ, MatrixLinearNs1282 Ω → MatrixLinearNs1282 W → T.MatrixLinearNs1850 Ω W κ → s.CoreArithmeticNs3616 Ω W := by
  obtain ⟨γ, hγ, hφ⟩ := T.combinatorics_graph_eq_lem_5444
  have h₁ (b : MatrixLinearNs1568 (Fin g) M) : ∃ (b' : MatrixLinearNs1568 (Fin g) M) (l : _), γ.map (IsConvexMeasureExistsPred2 b) = IsConvexMeasureExistsPred2 b' + polynomial_rings_ne_zero_of_matrix_abs_lem l := by
    obtain ⟨b', l, e⟩ := (((γ.prop_fld_1958 M _ _).2 (matrix_linear_eq_lem_5776 hM dvd_rfl b)).trans
      (γ.map_zero.core_arithmetic_prop_lem_3772 h₂ hM)).convex_measure_eq_zero_lem_962 hM
    exact ⟨b', l, by simpa [core_arithmetic_eq_lem_118, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₁
  have h₃ (b) : CoreArithmeticNs22 1 (γ.map (IsConvexMeasureExistsPred2 b)) (IsConvexMeasureExistsPred2 (σ b)) := ⟨l b, by simp [hσ, core_arithmetic_eq_lem_118]⟩
  have h₄ (b : MatrixLinearNs1568 (Fin g) M) : coreArithmeticDef_2526 b ≠ 0 := PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _
  refine ⟨⟨σ, fun b => coreArithmeticDef_2526 b * γ.phase (IsConvexMeasureExistsPred2 b) * ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (IsConvexMeasureExistsPred2 (σ b)) (polynomial_rings_ne_zero_of_matrix_abs_lem (l b))) /
    coreArithmeticDef_2526 (σ b), fun b => ?_, fun b => ?_, fun χ hχ q hq => ?_⟩, fun Ω W κ h_step_hyp_61992 hW h => ?_⟩
  · obtain ⟨b', e⟩ := γ.core_arithmetic_prop_lem_3702 hM h₂ (matrix_linear_eq_lem_5776 hM dvd_rfl b)
    exact ⟨b', combinatorics_graph_eq_lem_5174 ((h₃ b').symm.trans e)⟩
  · have k (b : MatrixLinearNs1568 (Fin g) M) : coreArithmeticDef_2526 b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, abs_ne_zero_lem_282, one_pow]
    have k' : γ.phase (IsConvexMeasureExistsPred2 b) ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 4 * M * M by ring, pow_mul, PolynomialRingsNs1402.witt_eq_of_prime_lem_20, ← core_arithmetic_eq_lem_118, γ.combinatorics_graph_eq_lem_258 M _ h₂, one_pow]
    rw [div_pow, mul_pow, mul_pow, k, k, k', show 4 * M ^ 2 = 2 * M * (2 * M) by ring, pow_mul, combinatorics_graph_eq_lem_5814 hM]
    simp
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc⟩ := hχ q ((γ.prop_fld_1958 4 _ _).1 (hq.trans (γ.map_zero.core_arithmetic_prop_lem_3772 (by decide) four_ne_zero).symm))
    exact ⟨c, ((h₃ _).symm.polynomial_rings_eq_lem_88 two_ne_zero (one_dvd 2)).trans ((γ.prop_fld_1958 2 _ _).2 hc)⟩
  obtain ⟨B, hB, hj⟩ := h.matrix_det_eq_lem_260 h_step_hyp_61992 hW
  refine ⟨κ, h.1, funext fun b => ?_, funext fun f => ?_⟩
  · have := h₄ (σ b)
    rw [Pi.smul_apply, CoreArithmeticNs160.null, core_arithmetic_eq_lem_9660 h_step_hyp_61992.1, core_arithmetic_eq_lem_9660 hW.1,
      h.2.2, mvpoly_poly_eq_lem_4, ofReal_one, one_mul, ← hφ, ← hγ, hσ, ← core_arithmetic_eq_lem_7624 hW.1, core_arithmetic_eq_lem_21730, core_arithmetic_eq_lem_7624 hW.1,
      smul_eq_mul]
    field_simp
  · have e : (of fun i j => matrixMatrixDef_232 Ω (IsConvexMeasureExistsPred2 (f i)) j) = of (fun i j => (κ * (γ.phase (IsConvexMeasureExistsPred2 (f i)) *
        ex (((l (f i)).1 ⬝ᵥ (l (f i)).2 : ℤ) + sym (IsConvexMeasureExistsPred2 (σ (f i))) (polynomial_rings_ne_zero_of_matrix_abs_lem (l (f i)))))) *
          ((of fun i j => matrixMatrixDef_232 W (IsConvexMeasureExistsPred2 (σ (f i))) j) * B) i j) := by
      ext i j
      simp only [of_apply, hj, ← hφ, ← hγ, hσ, Pi.smul_apply, vecMul, dotProduct, mul_apply, core_arithmetic_eq_lem_21730,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have k : ∏ i, coreArithmeticDef_2526 (σ (f i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h₄ _
    rw [Pi.smul_apply, CoreArithmeticNs160.sum_eq_lem_32, prod_eq_lem_154 h_step_hyp_61992, prod_eq_lem_154 hW, detMatrixDef_2, e, det_mul_column,
      det_mul, detMatrixDef_2, smul_eq_mul]
    simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_option, card_eq_lem_556, Function.comp_apply, abelianHeightsDef_282]
    rw [← mul_assoc (_ / _), div_mul_cancel₀ _ k, ← mul_assoc, ← mul_assoc, mul_pow _ B.det, hB]
    ring

theorem CoreArithmeticNs160.core_arithmetic_eq_lem_7642 : ∃ s : CoreArithmeticNs160 g M, s.CoreArithmeticNs44 ∧ ∀ Ω, s.null Ω = matrixDef_668 M Ω ∧
    s.sum_eq_lem_32 Ω = fun f => matrixDetMatrixDef_8 M Ω f ^ 4 := by
  let s : CoreArithmeticNs160 g M := ⟨id, fun _ => 1, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩
  have h (Ω) : s.null Ω = matrixDef_668 M Ω ∧ s.sum_eq_lem_32 Ω = fun f => matrixDetMatrixDef_8 M Ω f ^ 4 :=
    ⟨funext fun b => one_mul _, funext fun f => by simp [CoreArithmeticNs160.sum_eq_lem_32, s]⟩
  have k (Ω) : s.CoreArithmeticNs3616 Ω Ω := ⟨1, one_ne_zero, by simp [h], by simp [h]⟩
  exact ⟨s, ⟨fun Ω h_step_hyp_61992 => ⟨Ω, h_step_hyp_61992, k Ω⟩, fun Ω h_step_hyp_61992 => ⟨Ω, h_step_hyp_61992, k Ω⟩⟩, h⟩

theorem CoreArithmeticNs160.core_arithmetic_prop_lem_3570 (r s : CoreArithmeticNs160 g M) :
    ∃ u : CoreArithmeticNs160 g M, ∀ Ω W Z, r.CoreArithmeticNs3616 Ω W → s.CoreArithmeticNs3616 W Z → u.CoreArithmeticNs3616 Ω Z := by
  refine ⟨⟨s.map ∘ r.map, fun b => r.phase b * s.phase (r.map b), s.surjective.comp r.surjective,
    fun b => by rw [mul_pow, r.combinatorics_graph_eq_lem_258, s.combinatorics_graph_eq_lem_258, one_mul], fun χ h => s.IsAbsExistsPred210 _ (r.IsAbsExistsPred210 χ h)⟩, ?_⟩
  rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
  refine ⟨c * d, mul_ne_zero c0 d0, funext fun b => ?_, funext fun f => ?_⟩
  · simp only [h₁, Pi.smul_apply, CoreArithmeticNs160.null, k₁, smul_eq_mul, Function.comp_apply]
    ring
  · have k := congrFun k₂ (r.map ∘ f)
    rw [congrFun h₂ f]
    simp only [Pi.smul_apply, CoreArithmeticNs160.sum_eq_lem_32, smul_eq_mul, Function.comp_apply, mul_pow, Finset.prod_mul_distrib,
      Function.comp_assoc] at k ⊢
    rw [k]
    ring

theorem CoreArithmeticNs24.matrix_exists_lem_276 {W : Matrix (Fin g) (Fin g) ℂ} (s : CoreArithmeticNs24 Ω W) :
    ∃ (T : CoreArithmeticNs194 (Fin g)) (f : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ), f Ω = W ∧
      ∀ Z, MatrixLinearNs1282 Z → MatrixLinearNs1282 (f Z) ∧ (∃ Y, MatrixLinearNs1282 Y ∧ f Y = Z) ∧ ∃ κ, T.MatrixLinearNs1850 Z (f Z) κ := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := matrix_prop_lem_66 hS
    exact ⟨T, fun Z => Z + S.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨matrix_det_eq_lem_116 k hS, matrix_eq_lem_2428 k hS, _, hT Z k⟩⟩
  | rotate U hU =>
    obtain ⟨T, hT⟩ := matrix_prop_of_det_lem_6 hU
    exact ⟨T, fun Z => (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨core_arithmetic_eq_of_matrix_det_lem_46 k hU, matrix_eq_of_det_lem_2 k hU, _, hT Z k⟩⟩
  | invert i =>
    exact ⟨_, matrixDetAbsDef i, rfl, fun Z k =>
      ⟨combinatorics_graph_prop_of_matrix_lem_26 k i, matrix_linear_exists_lem_1062 k i, _, core_arithmetic_prop_lem_1750 k i⟩⟩

theorem combinatorics_graph_prop_lem_666 (hM : M ≠ 0) (h₂ : Even M) (h : MatrixLinearNs1282 Ω) {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen CoreArithmeticNs24 Ω W) : ∃ s : CoreArithmeticNs160 g M, s.CoreArithmeticNs44 ∧ s.CoreArithmeticNs3616 Ω W := by
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := CoreArithmeticNs160.core_arithmetic_eq_lem_7642 (g := g) (M := M)
    exact ⟨s, hs, 1, one_ne_zero, by simp [k], by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.matrix_exists_lem_276
    obtain ⟨s, hs⟩ := T.combinatorics_graph_prop_lem_666 hM h₂
    have k (Z) (IsConvexMeasureExistsPred82 : MatrixLinearNs1282 Z) : s.CoreArithmeticNs3616 Z (f Z) := (hf Z IsConvexMeasureExistsPred82).2.2.elim fun κ => hs _ _ κ IsConvexMeasureExistsPred82 (hf Z IsConvexMeasureExistsPred82).1
    obtain ⟨u, hu⟩ := r.core_arithmetic_prop_lem_3570 s
    refine ⟨u, ⟨fun X hX => ?_, fun Z IsConvexMeasureExistsPred82 => ?_⟩, hu _ _ _ r₂ (k _ (abs_eq_lem_1432 c h))⟩
    · obtain ⟨Y, hY, e⟩ := r₁.1 X hX
      exact ⟨_, (hf Y hY).1, hu _ _ _ e (k Y hY)⟩
    · obtain ⟨Y, hY, rfl⟩ := (hf Z IsConvexMeasureExistsPred82).2.1
      obtain ⟨X, hX, e⟩ := r₁.2 Y hY
      exact ⟨X, hX, hu _ _ _ e (k Y hY)⟩

end CoreArithmeticNs2522
