import Proofs.ComplexAnalytic.CoreArithmeticNs2522CoreArithmeticLe
import Proofs.PolynomialRings.CoreArithmeticNs2522MvpolyPolyEqPart2
import Proofs.PolynomialRings.CoreArithmeticNs2522MatrixIff8

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

open CoreArithmeticNs1168.K.PolynomialRingsNs1402 in
private theorem polynomial_rings_eq_lem_2182 {N : ℕ} (h : MatrixLinearNs1282 Ω) (h' : MatrixLinearNs1282 Ω') (M₀ : M ≠ 0) (hN : N ∣ M) {κ : ℂ}
    (k : matrixMatrixDef_44 M Ω = κ • matrixMatrixDef_44 M Ω') (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    core_arithmetic_nonempty_lem N Ω (core_arithmetic_eq_lem_118 M l) = κ • core_arithmetic_nonempty_lem N Ω' (core_arithmetic_eq_lem_118 M l) := by
  have e (W : Matrix (Fin g) (Fin g) ℂ) : CoreArithmeticNs1168.K.suppCoeffDef M W 0 = matrixMatrixDef_44 M W :=
    funext fun b => by simp [CoreArithmeticNs1168.K.suppCoeffDef, mvpoly_poly_eq_lem_4, sym, torus_fourier_ne_zero_lem, matrixMatrixDef_44]
  have key := (h.matrix_linear_iff_lem_12 h' M₀ κ).1 (by rwa [e, e])
  obtain ⟨j, hj⟩ := hN
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  funext b
  obtain ⟨u, hu⟩ : ∃ u, IsConvexMeasureExistsPred2 b = (M : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem u := ⟨(j : ℤ) • up b, by
    rw [witt_eq_of_prime_lem_20, matrix_linear_eq_zero_lem_1018, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  have sum : core_arithmetic_eq_lem_118 M l + IsConvexMeasureExistsPred2 b = (M : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem (l + u) := by rw [core_arithmetic_eq_lem_118, hu, ← smul_add, ← matrix_linear_lt_lem_124]
  rw [Pi.smul_apply, witt_subspace_ne_zero_lem_248 h, witt_subspace_ne_zero_lem_248 h', mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, sum, key, smul_eq_mul, mul_left_comm]

omit [Fintype ι] in
private theorem polynomial_rings_exists_of_mvpoly_poly_lem_20 {N n : ℕ} (h : MatrixLinearNs1282 Ω) (hN : Even N) (M₀ : M ≠ 0) (T : Finset ι)
    (hM : N * (T.card * n).factorial ∣ M) {P : ι → MvPolynomial (MatrixLinearNs1568 (Fin g) N) ℂ}
    (hP : ∀ b ∈ T, (P b).IsHomogeneous n ∧ ∃ a, eval (core_arithmetic_nonempty_lem N Ω a) (P b) ≠ 0) :
    ∃ l, ∀ b ∈ T, eval (core_arithmetic_nonempty_lem N Ω (core_arithmetic_eq_lem_118 M l)) (P b) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ := witt_subspace_exists_lem_28 g N M (T.card * n) 1 Ω (T.image fun b => rename (Prod.mk 0) (P b)) h hN M₀ hM
    ((Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans ((Finset.sum_le_card_nsmul _ _ n fun b hb =>
      (hP b hb).1.rename_isHomogeneous.totalDegree_le).trans_eq (smul_eq_mul ..)))
    fun H hH => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hH
      obtain ⟨hom, a, ha⟩ := hP b hb
      refine ⟨⟨fun _ => n, fun d hd => funext fun j => ?_⟩, fun _ => a, by rwa [eval_rename]⟩
      rw [← hom.rename_isHomogeneous hd]
      simp [Finsupp.weight_apply, Finsupp.sum, Pi.single_apply, eq_iff_true_of_subsingleton]
  refine ⟨l 0, fun b hb => ?_⟩
  have := hl _ (Finset.mem_image_of_mem _ hb)
  rwa [eval_rename] at this

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_34 (h : MatrixLinearNs1282 Ω) {n : ℕ} {Q : MvPolynomial (MatrixLinearNs1568 (Fin g) 2) ℂ} (hQ : Q.IsHomogeneous n)
    (k : ∀ a, eval (core_arithmetic_nonempty_lem 2 Ω a) Q = 0) (w : Fin g → ℂ) : eval (abelianHeightsDef_556 2 Ω w) Q = 0 := by
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  obtain ⟨a, rfl⟩ := hP ▸ P.surjective w
  obtain ⟨c, c₀, hc⟩ := polynomial_rings_ne_zero_lem_350 h a
  simpa [hc, mvpoly_poly_eq_lem_864 hQ, c₀] using k ((2 : ℝ) • a)

theorem polynomial_rings_eq_lem_7380 {L : Type} [Field L] [NumberField L] (z : WittSubspaceNs800 g M L) (M₀ : M ≠ 0) (hM : polynomialRingsDef_776 g ∣ M)
    (h : MatrixLinearNs1282 Ω') {κ : ℂ} (k : matrixMatrixDef_44 M z.Ω = κ • matrixMatrixDef_44 M Ω') :
    ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), (∀ v, T v ∈ matrixMatrixDef_12 Ω' ↔ v ∈ matrixMatrixDef_12 z.Ω) ∧
      ∀ w, ∃ a : ℂ, abelianHeightsDef_556 2 z.Ω w = a • abelianHeightsDef_556 2 Ω' (T w) := by
  have h_step_hyp_61992 := z.absDef_314
  have level {n : ℕ} (hn : n ≤ (4 ^ g + 1) * computableDef_38 g 2) : 2 * n.factorial ∣ M :=
    (mul_dvd_mul_left 2 (Nat.factorial_dvd_factorial hn)).trans hM
  have statement_type_bridge := polynomial_rings_eq_lem_2182 h_step_hyp_61992 h M₀ ((dvd_mul_right _ _).trans hM : 2 ∣ M) k
  have inf_place_fld_8 : κ ≠ 0 := fun q => abs_ne_zero_lem_314 h_step_hyp_61992 even_two two_ne_zero _ (by rw [statement_type_bridge 0, q, zero_smul])
  have det_eq_lem_278 (l) : ∃ a, (2 : ℝ) • a = core_arithmetic_eq_lem_118 M l ∧ ∃ c : ℂ, abelianHeightsDef_556 2 z.Ω (convex_measure_exists_lem_240 z.Ω a) = c • abelianHeightsDef_556 2 Ω' (convex_measure_exists_lem_240 Ω' a) ∧
      (l = 0 → a = 0) := by
    obtain ⟨c, c₀, hc⟩ := polynomial_rings_ne_zero_lem_350 h_step_hyp_61992 ((2 : ℝ)⁻¹ • core_arithmetic_eq_lem_118 M l)
    obtain ⟨c', -, hc'⟩ := polynomial_rings_ne_zero_lem_350 h ((2 : ℝ)⁻¹ • core_arithmetic_eq_lem_118 M l)
    rw [smul_inv_smul₀ two_ne_zero] at hc hc'
    refine ⟨_, smul_inv_smul₀ two_ne_zero _, c⁻¹ * (κ * c'), ?_, fun q => by simp [q, core_arithmetic_eq_lem_118, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_854]⟩
    rw [mul_smul, mul_smul, ← hc', ← statement_type_bridge, hc, inv_smul_smul₀ c₀]
  obtain ⟨e, d, ρ, hd, free, -, hρ⟩ := witt_subspace_prop_lem_376 witt_subspace_ne_zero_lem_184 abelian_heights_eq_lem_2260 witt_subspace_exists_lem_28 g 2 M L z even_two
    (polynomial_rings_eq_lem_1196 g) M₀ (level (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have he : Function.Injective e := fun s t q => X_injective (R := ℂ) (sub_eq_zero.1
    (free _ 1 ((isHomogeneous_X ℂ s).sub (isHomogeneous_X ℂ t)) fun a => by simp [q]))
  let Q (b : MatrixLinearNs1568 (Fin g) 2) : MvPolynomial (MatrixLinearNs1568 (Fin g) 2) ℂ := ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b e)
  have hom (b) : (Q b).IsHomogeneous d := IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ ((m j).elim b e)) _
  classical
  obtain ⟨l, hl⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_20 (n := d - 1) h_step_hyp_61992 even_two M₀ {b | b ∉ Set.range e}
    (level (Nat.mul_le_mul ((Finset.card_le_univ _).trans (by simp [← mul_pow])) (d.sub_le 1 |>.trans hd)))
    (P := fun b => pderiv b (Q b)) fun b hb => ⟨(hom b).pderiv, (hρ b (Finset.mem_filter.1 hb).2).2⟩
  obtain ⟨a, ha, c, hc, -⟩ := det_eq_lem_278 l
  obtain ⟨a₀, -, c₀, hc₀, zero⟩ := det_eq_lem_278 0
  have sum_ne_zero_of_abs_lem := (polynomial_rings_eq_lem_1352 h_step_hyp_61992).polynomial_rings_eq_of_mvpoly_poly_lem_1008 (polynomial_rings_eq_lem_1352 h) he (d := d) (Q := Q) hc fun b hb => by
    refine ⟨hom b, fun i hi => ?_, polynomial_rings_eq_zero_of_mvpoly_poly_lem_34 h_step_hyp_61992 (hom b) (hρ b hb).1, polynomial_rings_eq_zero_of_mvpoly_poly_lem_34 h (hom b) fun a => ?_, ?_⟩
    · rw [show Q b = rename (·.elim b e) (∑ m, C (z.i (ρ b m)) * ∏ j, X (m j)) by simp [Q]] at hi
      obtain ⟨_ | o, -, rfl⟩ := mem_vars_rename _ _ hi
      exacts [Or.inl rfl, Or.inr ⟨o, rfl⟩]
    · have := MatrixLinearNs122.sum_prod_eq_zero_lem_2 witt_subspace_exists_lem_28 h even_two M₀
        (level (hd.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))) (fun o => o.elim b e) (fun m => z.i (ρ b m))
        (fun l => by
          have q : eval _ (Q b) = 0 := (hρ b hb).1 (core_arithmetic_eq_lem_118 M l)
          rw [statement_type_bridge, mvpoly_poly_eq_lem_864 (hom b), mul_eq_zero_iff_left (pow_ne_zero _ inf_place_fld_8)] at q
          simpa [Q] using q) a
      simpa [Q] using this
    · obtain ⟨t, -, ht⟩ := polynomial_rings_ne_zero_lem_350 h_step_hyp_61992 a
      have := hl b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
      rw [← ha, ht, mvpoly_poly_eq_lem_864 (hom b).pderiv] at this
      exact right_ne_zero_of_mul this
  exact (polynomial_rings_eq_lem_1352 h_step_hyp_61992).complex_analytic_eq_lem_242 (polynomial_rings_eq_lem_1352 h)
    ((polynomial_rings_eq_lem_1352 h_step_hyp_61992).abs_mem_lem_404 (polynomial_rings_eq_lem_1352 h) sum_ne_zero_of_abs_lem) ⟨c₀, by
      have origin (W : Matrix (Fin g) (Fin g) ℂ) : convex_measure_exists_lem_240 W 0 = 0 := by
        funext i
        simp [convex_measure_exists_lem_240, artinGaloisDef_132, mulVec, dotProduct]
      rwa [zero rfl, origin, origin] at hc₀⟩

theorem polynomial_rings_prop_lem_1320 {L : Type} [Field L] [NumberField L] (z : WittSubspaceNs800 g M L) (M₀ : M ≠ 0) (hM : polynomialRingsDef_776 g ∣ M)
    (h : MatrixLinearNs1282 Ω') {κ : ℂ} (k : matrixMatrixDef_44 M z.Ω = κ • matrixMatrixDef_44 M Ω') : IsPolynomialRingsIffPred28 (matrixMatrixDef_12 z.Ω) (matrixMatrixDef_12 Ω') :=
  (polynomial_rings_eq_lem_7380 z M₀ hM h k).imp fun _ hT => hT.1

end CoreArithmeticNs2522
