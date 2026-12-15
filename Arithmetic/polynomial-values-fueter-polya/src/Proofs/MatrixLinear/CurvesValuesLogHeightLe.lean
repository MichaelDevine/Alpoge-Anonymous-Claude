module
public import Proofs.WittSubspace.CurvesFinPlaceFinite
public import Proofs.ArtinGalois.CurvesAlgebraArtinGalois2

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Finset

section ConvexMeasureNs2232
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem log_height_le_lem_88 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem abs_le_lem_1116 {x : F} (h : x = 0 ∨ x = 1) : ht x ≤ 0 := by
  rcases h with rfl | rfl <;> simp [ht]

private theorem artin_galois_prop_lem_2054 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : CoreArithmeticNs42 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : CoreArithmeticNs42 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_hyp_16512, h_step_hyp_20170, h_mvpoly_poly_ne_zero_hyp, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_hyp_16512.trans hg,
    fun i j => (h_step_hyp_20170 i j).trans hH, fun j => (h_mvpoly_poly_ne_zero_hyp j).trans hH, he⟩

private theorem matrix_linear_le_lem_1758 {t y f : K} {g : ℕ} {H : ℝ} (h : CoreArithmeticNs42 F t y g H f) : 0 ≤ H := by
  obtain ⟨A, -, -, -, -, h_step_hyp_20170, -, -⟩ := h
  have := h_step_hyp_20170 (A.natDegree + 1) 0
  rwa [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), coeff_zero, ht, Height.logHeight₁_zero,
    zero_div] at this

private theorem coeff_lt_lem_66 (t y : K) : CoreArithmeticNs42 F t y 1 0 t := by
  refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => abs_le_lem_1116 ?_,
    fun j => abs_le_lem_1116 ?_, by simp⟩
  · rw [coeff_C]; split_ifs <;> simp
  · rw [coeff_C]; split_ifs
    · rw [coeff_X]; split_ifs <;> simp
    · simp
  · rw [coeff_one]; split_ifs <;> simp

private theorem coeff_nat_deg_le_lem_102 (t y : K) : CoreArithmeticNs42 F t y 1 0 y := by
  refine ⟨X, 1, one_ne_zero, ⟨natDegree_X_le, fun i => ?_⟩, by simp, fun i j => abs_le_lem_1116 ?_,
    fun j => abs_le_lem_1116 ?_, by simp⟩
  · rw [coeff_X]; split_ifs <;> simp
  · rw [coeff_X]; split_ifs
    · rw [coeff_one]; split_ifs <;> simp
    · simp
  · rw [coeff_one]; split_ifs <;> simp

private theorem artin_galois_prop_lem_2042 {t y f : K} {g j : ℕ} {H : ℝ} (h : CoreArithmeticNs42 F t y g H f) (hj : j ≤ g) :
    CoreArithmeticNs42 F t y (2 * g) H (t ^ j * f) := by
  have hH : 0 ≤ H := matrix_linear_le_lem_1758 h
  obtain ⟨A, B, hB, hA, h_step_hyp_16512, h_step_hyp_20170, h_mvpoly_poly_ne_zero_hyp, he⟩ := h
  refine ⟨C (X ^ j) * A, B, hB, ⟨?_, fun i => ?_⟩, h_step_hyp_16512.trans (by omega), fun i l => ?_, h_mvpoly_poly_ne_zero_hyp, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (by omega))
  · rw [coeff_C_mul]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    have := hA.2 i
    omega
  · rw [coeff_C_mul, coeff_X_pow_mul']
    split_ifs
    · exact h_step_hyp_20170 _ _
    · rw [ht, Height.logHeight₁_zero, zero_div]; exact hH
  · rw [eval₂_mul, eval₂_C, ← he]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, aeval_X]
    ring

omit [NumberField F] in
private theorem artin_galois_mem_of_mvpoly_poly_lem_90 (O : points_2 F K) {t : K} (h_mem_hyp_2992 : t ∈ O.1) (p : F[X]) : aeval t p ∈ O.1 :=
    by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (O.2.1 c) (O.1.pow_mem h_mem_hyp_2992 n)

omit [NumberField F] in
private theorem eval₂_mem (O : points_2 F K) {t y : K} (h_mem_hyp_2992 : t ∈ O.1) (h_mem_hyp_2612 : y ∈ O.1) (A : F[X][X]) :
    A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ O.1 := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
  | monomial n c => rw [eval₂_monomial]; exact mul_mem (artin_galois_mem_of_mvpoly_poly_lem_90 O h_mem_hyp_2992 c) (O.1.pow_mem h_mem_hyp_2612 n)

private theorem matrix_linear_ne_zero_lem_128 (hV : SchemesCurvesNs258) {t y f : K} {g : ℕ} {H : ℝ} (h : CoreArithmeticNs42 F t y g H f)
    (ht : Transcendental F t) : ∃ b : K, b ≠ 0 ∧ CoreArithmeticNs42 F t y g H b ∧
      ∀ O : points_2 F K, t ∈ O.1 → y ∈ O.1 → value_2 O b ≠ 0 → f ∈ O.1 := by
  have hH : 0 ≤ H := matrix_linear_le_lem_1758 h
  obtain ⟨A, B, hB, hA, h_step_hyp_16512, h_step_hyp_20170, h_mvpoly_poly_ne_zero_hyp, he⟩ := h
  have h_exists_hyp_30 : aeval t B ≠ 0 := fun h0 => ht ⟨B, hB, h0⟩
  refine ⟨aeval t B, h_exists_hyp_30, ⟨C B, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i l => ?_,
    fun l => ?_, by simp⟩, ?_⟩
  · rw [coeff_C]; split_ifs <;> simp [h_step_hyp_16512]
  · rw [coeff_C]; split_ifs
    · exact h_mvpoly_poly_ne_zero_hyp l
    · rw [coeff_zero, AbcStatement.ht, Height.logHeight₁_zero, zero_div]; exact hH
  · exact (abs_le_lem_1116 (by rw [coeff_one]; split_ifs <;> simp)).trans hH
  · intro O h_mem_hyp_2992 h_mem_hyp_2612 hb
    obtain ⟨-, -, -, hinv⟩ := (hV F K).1 O
    have hf : f = (aeval t B)⁻¹ * A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      rw [← he, inv_mul_cancel_left₀ h_exists_hyp_30]
    rw [hf]
    exact mul_mem (hinv _ hb) (eval₂_mem O h_mem_hyp_2992 h_mem_hyp_2612 A)

end ConvexMeasureNs2232

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem core_arithmetic_ne_zero_lem_250 (hV : SchemesCurvesNs258) (O : points_2 F K) {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1)
    :
    value_2 O (a * b) = value_2 O a * value_2 O b := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have h := map_mul φ ⟨a, ha⟩ ⟨b, hb⟩
  rw [hφ, hφ, hφ] at h
  exact h

private theorem core_arithmetic_eq_lem_24068 (hV : SchemesCurvesNs258) (O : points_2 F K) {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1)
    (polynomial_rings_eq_lem_496 : value_2 O b ≠ 0) : b⁻¹ ∈ O.1 ∧ value_2 O (a / b) = value_2 O a / value_2 O b := by
  obtain ⟨-, -, hc, hinv⟩ := (hV F K).1 O
  have matrix_linear_eq_lem_7622 : b⁻¹ ∈ O.1 := hinv b polynomial_rings_eq_lem_496
  refine ⟨matrix_linear_eq_lem_7622, ?_⟩
  have hb' : b ≠ 0 := by
    rintro rfl
    apply polynomial_rings_eq_lem_496
    simpa using hc 0
  have hv1 : value_2 O (1 : K) = 1 := by simpa using hc 1
  have h1 := core_arithmetic_ne_zero_lem_250 hV O hb matrix_linear_eq_lem_7622
  rw [mul_inv_cancel₀ hb', hv1] at h1
  rw [div_eq_mul_inv, core_arithmetic_ne_zero_lem_250 hV O ha matrix_linear_eq_lem_7622, div_eq_mul_inv, eq_inv_of_mul_eq_one_right h1.symm]

end Values

section Counting

private theorem ncard_le_of_card_lem {ι α : Type} (T : Finset ι) (s : ι → Set α) (c : ℕ∞)
    (h : ∀ i ∈ T, (s i).encard ≤ c) : (⋃ i ∈ T, s i).encard ≤ T.card * c := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
    calc (s a ∪ ⋃ i ∈ T, s i).encard
        ≤ (s a).encard + (⋃ i ∈ T, s i).encard := Set.encard_union_le _ _
      _ ≤ c + T.card * c := add_le_add (h a (Finset.mem_insert_self _ _))
          (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
      _ = ((T.card + 1 : ℕ) : ℕ∞) * c := by push_cast; ring

private theorem det_nat_deg_le_of_poly_matrix_lem_2 {F n : Type} [Field F] [Fintype n] [DecidableEq n] (M : Matrix n n
    F[X]) (e : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ e) : M.det.natDegree ≤ Fintype.card n * e := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_smul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : n, e := Finset.sum_le_sum fun i _ => h _ _
    _ = Fintype.card n * e := by simp

end Counting


section Bounds

private theorem matrix_linear_le_lem_1468 (h_step_hyp_30772 : IsPolynomialRingsLePred138) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) :
    (∀ i j x, i ≤ j → x ≤ G^[i] b → x ≤ G^[j] b) ∧
    (∀ i x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧
      x ^ y ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b) ∧ 4 ≤ G^[1] b := by
  obtain ⟨-, -, -, hmono, h_mem_hyp_2968, -⟩ := h_step_hyp_30772 G hG
  refine ⟨fun i j x hij hx => hx.trans (hmono i j b b hij le_rfl), fun i x y hx hy => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -, -, core_arithmetic_eq_lem_23628⟩ := h_mem_hyp_2968 i b x y hx hy
    exact ⟨h1, h2, h3, core_arithmetic_eq_lem_23628⟩
  · rw [Function.iterate_one]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b

private theorem matrix_linear_prop_of_poly_inj_lem (h_step_hyp_30772 : IsPolynomialRingsLePred138) {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) :
    G g + g * G g + g * G g + 2 * g * g * (2 * g) + G (2 * g) + G (G (G (2 * g))) + G (G (G (2 *
        g))) ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hlift
  obtain ⟨up, cl, h4⟩ := matrix_linear_le_lem_1468 h_step_hyp_30772 hG g
  have matrixLinearDef_936 : g ≤ G^[0] g := le_rfl
  have g1 : g ≤ G^[1] g := up 0 1 g (by norm_num) matrixLinearDef_936
  have a1 : G g ≤ G^[1] g := (cl 0 g g matrixLinearDef_936 matrixLinearDef_936).2.2.2
  have h_eq_hyp_4508 : 2 ≤ G^[1] g := le_trans (by norm_num) h4
  have a2 : g * G g ≤ G^[2] g := (cl 1 g (G g) g1 a1).2.1
  have h_le_hyp_9392 : 2 * g ≤ G^[2] g := (cl 1 2 g h_eq_hyp_4508 g1).2.1
  have h_le_hyp_15016 : 2 * g * g ≤ G^[3] g := (cl 2 (2 * g) g h_le_hyp_9392 (up 0 2 g (by norm_num) matrixLinearDef_936)).2.1
  have polynomial_rings_le_lem_1128 : 2 * g * g * (2 * g) ≤ G^[4] g := (cl 3 _ _ h_le_hyp_15016 (up 2 3 _ (by norm_num) h_le_hyp_9392)).2.1
  have polynomial_rings_le_lem_1056 : G (2 * g) ≤ G^[3] g := (cl 2 _ _ h_le_hyp_9392 h_le_hyp_9392).2.2.2
  have val_fld_2500 : G (G (2 * g)) ≤ G^[4] g := (cl 3 _ _ polynomial_rings_le_lem_1056 polynomial_rings_le_lem_1056).2.2.2
  have polynomial_rings_exists_lem_148 : G (G (G (2 * g))) ≤ G^[5] g := (cl 4 _ _ val_fld_2500 val_fld_2500).2.2.2
  have s1 : G g + g * G g ≤ G^[6] g := (cl 5 _ _ (up 1 5 _ (by norm_num) a1) (up 2 5 _ (by norm_num)
      a2)).1
  have s2 : G g + g * G g + g * G g ≤ G^[7] g := (cl 6 _ _ s1 (up 2 6 _ (by norm_num) a2)).1
  have witt_subspace_eq_lem_2272 : G g + g * G g + g * G g + 2 * g * g * (2 * g) ≤ G^[8] g :=
    (cl 7 _ _ s2 (up 4 7 _ (by norm_num) polynomial_rings_le_lem_1128)).1
  have witt_subspace_eq_lem_3180 : G g + g * G g + g * G g + 2 * g * g * (2 * g) + G (2 * g) ≤ G^[9] g :=
    (cl 8 _ _ witt_subspace_eq_lem_2272 (up 3 8 _ (by norm_num) polynomial_rings_le_lem_1056)).1
  have witt_subspace_le_lem_560 : G g + g * G g + g * G g + 2 * g * g * (2 * g) + G (2 * g) + G (G (G (2 * g))) ≤ G^[10] g
      :=
    (cl 9 _ _ witt_subspace_eq_lem_3180 (up 5 9 _ (by norm_num) polynomial_rings_exists_lem_148)).1
  have core_arithmetic_eq_lem_5898 := (cl 10 _ _ witt_subspace_le_lem_560 (up 5 10 _ (by norm_num) polynomial_rings_exists_lem_148)).1
  exact (up 11 99 _ (by norm_num) core_arithmetic_eq_lem_5898).trans (hG' g)

private theorem abelian_heights_le_lem_6 (h_step_hyp_30772 : IsPolynomialRingsLePred138) {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) :
    2 * G (G (G (2 * g))) * (2 + G (G (2 * g)) * (1 + G (2 * g)) + G g + G g ^ 3) ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hlift
  obtain ⟨up, cl, h4⟩ := matrix_linear_le_lem_1468 h_step_hyp_30772 hG g
  have matrixLinearDef_936 : g ≤ G^[0] g := le_rfl
  have g1 : g ≤ G^[1] g := up 0 1 g (by norm_num) matrixLinearDef_936
  have a1 : G g ≤ G^[1] g := (cl 0 g g matrixLinearDef_936 matrixLinearDef_936).2.2.2
  have h_eq_hyp_4508 : 2 ≤ G^[1] g := le_trans (by norm_num) h4
  have core_arithmetic_eq_lem_7168 : 1 ≤ G^[1] g := le_trans (by norm_num) h4
  have core_arithmetic_exists_lem_462 : 3 ≤ G^[1] g := le_trans (by norm_num) h4
  have h_le_hyp_9392 : 2 * g ≤ G^[2] g := (cl 1 2 g h_eq_hyp_4508 g1).2.1
  have polynomial_rings_le_lem_1056 : G (2 * g) ≤ G^[3] g := (cl 2 _ _ h_le_hyp_9392 h_le_hyp_9392).2.2.2
  have val_fld_2500 : G (G (2 * g)) ≤ G^[4] g := (cl 3 _ _ polynomial_rings_le_lem_1056 polynomial_rings_le_lem_1056).2.2.2
  have polynomial_rings_exists_lem_148 : G (G (G (2 * g))) ≤ G^[5] g := (cl 4 _ _ val_fld_2500 val_fld_2500).2.2.2
  have c1 : 2 * G (G (G (2 * g))) ≤ G^[6] g := (cl 5 _ _ (up 1 5 _ (by norm_num) h_eq_hyp_4508) polynomial_rings_exists_lem_148).2.1
  have c2 : 1 + G (2 * g) ≤ G^[4] g := (cl 3 _ _ (up 1 3 _ (by norm_num) core_arithmetic_eq_lem_7168) polynomial_rings_le_lem_1056).1
  have matrix_linear_eq_lem_12938 : G (G (2 * g)) * (1 + G (2 * g)) ≤ G^[5] g := (cl 4 _ _ val_fld_2500 c2).2.1
  have combinatoricsGraphDef_634 : 2 + G (G (2 * g)) * (1 + G (2 * g)) ≤ G^[6] g := (cl 5 _ _ (up 1 5 _ (by norm_num) h_eq_hyp_4508)
      matrix_linear_eq_lem_12938).1
  have combinatoricsGraphDef_290 : 2 + G (G (2 * g)) * (1 + G (2 * g)) + G g ≤ G^[7] g :=
    (cl 6 _ _ combinatoricsGraphDef_634 (up 1 6 _ (by norm_num) a1)).1
  have polynomial_rings_prop_lem_1164 : G g ^ 3 ≤ G^[2] g := (cl 1 _ _ a1 core_arithmetic_exists_lem_462).2.2.1
  have matrix_linear_prop_lem_1382 : 2 + G (G (2 * g)) * (1 + G (2 * g)) + G g + G g ^ 3 ≤ G^[8] g :=
    (cl 7 _ _ combinatoricsGraphDef_290 (up 2 7 _ (by norm_num) polynomial_rings_prop_lem_1164)).1
  have matrix_linear_prop_lem_1058 := (cl 8 _ _ (up 6 8 _ (by norm_num) c1) matrix_linear_prop_lem_1382).2.1
  exact (up 9 99 _ (by norm_num) matrix_linear_prop_lem_1058).trans (hG' g)

private theorem matrix_linear_le_lem_310 (h_step_hyp_30772 : IsPolynomialRingsLePred138) {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) : G g ≤ G' g :=
    by
  obtain ⟨hG, hG'⟩ := hlift
  obtain ⟨up, -, -⟩ := matrix_linear_le_lem_1468 h_step_hyp_30772 hG g
  have a1 : G g ≤ G^[1] g := by rw [Function.iterate_one]
  exact (up 1 99 _ (by norm_num) a1).trans (hG' g)

end Bounds


section MatrixLinearNs1410
variable {L F : Type} [Field L] [Field F]

private theorem tensor_liouville_eq_zero_lem_2 (z : CoreArithmeticNs62 L F) : z.val 1 = 1 := by
  simp only [CoreArithmeticNs62.val, z.A.one_mem, dite_true]
  exact map_one z.φ

private theorem artin_galois_mem_lem_24 (z : CoreArithmeticNs62 L F) {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [CoreArithmeticNs62.val, hx, hy, z.A.mul_mem hx hy, dite_true]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private theorem abs_ne_zero_lem (z : CoreArithmeticNs62 L F) {x : L} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) :
    z.val x⁻¹ = (z.val x)⁻¹ := by
  have h : z.val x * z.val x⁻¹ = 1 := by rw [← artin_galois_mem_lem_24 z hx hx', mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2]
  exact eq_inv_of_mul_eq_one_right h

private theorem polynomial_rings_mem_lem_6 (z : CoreArithmeticNs62 L F) {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A)
    (h0 : y ≠ 0) :
    z.val (x / y) = z.val x / z.val y := by
  rw [div_eq_mul_inv, artin_galois_mem_lem_24 z hx hy', abs_ne_zero_lem z hy hy' h0, div_eq_mul_inv]

end MatrixLinearNs1410

theorem matrix_linear_eq_lem_3558 : IsArtinGaloisEqPred1926 := by
  classical
  intro h_step_hyp_30772 hV h_mem_hyp_2074 G G' hlift hrep hcov F K _ _ _ _ 𝓑 P₀ y g H₀ hS hgen
  have hK := hS.polynomial_rings_mem_of_has_deriv_deriv_lem
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have h_step_hyp_334 : 0 ≤ H₀ := by
    have h0 : 0 ≤ height_2 P₀ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => log_height_le_lem_88 _
    exact h0.trans hS.height_le
  obtain ⟨hlt, -, -, -, -⟩ := h_step_hyp_30772 G hlift.1
  obtain ⟨hli, -, h_step_hyp_3412, -, -⟩ := h_mem_hyp_2074 F K 𝓑
  have h_step_hyp_8424 : 1 < Fintype.card 𝓑.WittSubspaceNs16 := lt_of_lt_of_le (by norm_num) (hgen.trans h_step_hyp_3412)
  obtain ⟨a₀, a₁, ha⟩ := Fintype.exists_pair_of_one_lt_card h_step_hyp_8424
  have h_ne_zero_hyp_664 : 𝓑.s a₀ ≠ 0 := hli.ne_zero a₀
  have hr : Transcendental F (𝓑.s a₁ * (𝓑.s a₀)⁻¹) := by
    intro halg
    obtain ⟨c, hc⟩ := hK.2 _ halg
    have h2 : LinearIndependent F ![𝓑.s a₀, 𝓑.s a₁] := by
      have := hli.comp ![a₀, a₁] (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
          [eq_comm])
      convert this using 1
      ext i; fin_cases i <;> rfl
    have := (LinearIndependent.pair_iff.1 h2 c (-1) (by
      rw [Algebra.smul_def, hc, inv_mul_cancel_right₀ h_ne_zero_hyp_664, neg_one_smul, add_neg_cancel])).2
    norm_num at this
  have h_le_hyp_5952 : 𝓑.D (𝓑.s a₁ * (𝓑.s a₀)⁻¹) ≠ 0 := artin_galois_ne_zero_lem_816 hK 𝓑.D 𝓑.prop_fld_716 hr
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.model.natDegree_eq
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    rw [← h1]
    exact hS.degree.1
  have hg2 : 2 ≤ g := (hgen.trans h_step_hyp_3412).trans hS.card_le
  have h_step_hyp_13878 : ∀ a, CoreArithmeticNs42 F 𝓑.t y (2 * g) H₀ (𝓑.s a) := fun a =>
    artin_galois_prop_lem_2042 (hS.basis a.1).2 (by have := a.2.isLt; have := hS.card_le_lem_162 a.1; omega)
  have h_step_hyp_9804 : CoreArithmeticNs42 F 𝓑.t y (2 * g) H₀ 𝓑.t := artin_galois_prop_lem_2054 (coeff_lt_lem_66 _ _) (by omega) h_step_hyp_334
  have h_step_hyp_11284 : CoreArithmeticNs42 F 𝓑.t y (2 * g) H₀ y := artin_galois_prop_lem_2054 (coeff_nat_deg_le_lem_102 _ _) (by omega) h_step_hyp_334
  have IsPolyCoeffNatDegLePred6 : ∀ n, g ≤ n → DegreeLe P₀ n := fun n hn =>
    ⟨hS.degree.1.trans hn, fun i => (hS.degree.2 i).trans hn⟩
  have hR := fun (n : ℕ) (H : ℝ) (hn : g ≤ n) (hH : H₀ ≤ H) =>
    hrep F K P₀ 𝓑.t y 𝓑.D n H hS.model 𝓑.prop_fld_716 (IsPolyCoeffNatDegLePred6 n hn) (hS.height_le.trans hH)
  have hg₂ : 2 * g ≤ G (2 * g) := (hlt _).le
  have hg₃ : G (2 * g) ≤ G (G (2 * g)) := (hlt _).le
  have hG₂ : (1 : ℝ) ≤ G (2 * g) := by exact_mod_cast (Nat.zero_lt_of_lt (hlt (2 * g)))
  have h_le_hyp_9182 : (1 : ℝ) ≤ G (G (2 * g)) := by exact_mod_cast (Nat.zero_lt_of_lt (hlt _))
  have hH₂ : H₀ ≤ G (2 * g) * (1 + H₀) := by nlinarith
  have h_le_hyp_5880 : G (2 * g) * (1 + H₀) ≤ G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀)) := by nlinarith
  have hinv : CoreArithmeticNs42 F 𝓑.t y (G (2 * g)) (G (2 * g) * (1 + H₀)) (𝓑.s a₀)⁻¹ :=
    ((hR (2 * g) H₀ (by omega) le_rfl).2 _ _ (h_step_hyp_13878 a₀) (h_step_hyp_13878 a₀)).1 _ (Or.inr (Or.inr (Or.inl
        rfl)))
  have h_eq_hyp_2206 : CoreArithmeticNs42 F 𝓑.t y (G (G (2 * g))) (G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀)))
      (𝓑.s a₁ * (𝓑.s a₀)⁻¹) :=
    ((hR (G (2 * g)) (G (2 * g) * (1 + H₀)) (by omega) hH₂).2 _ _
      (artin_galois_prop_lem_2054 (h_step_hyp_13878 a₁) hg₂ hH₂) hinv).1 _ (Or.inr (Or.inl rfl))
  have h_le_hyp_12424 := hR (G (G (2 * g))) (G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀))) (by omega) (hH₂.trans
      h_le_hyp_5880)
  have h_step_hyp_35400 := (h_le_hyp_12424.2 _ _ h_eq_hyp_2206 (artin_galois_prop_lem_2054 h_step_hyp_9804 (hg₂.trans hg₃) (hH₂.trans h_le_hyp_5880))).2.2 h_le_hyp_5952
  have h_step_hyp_35504 := (h_le_hyp_12424.2 _ _ h_eq_hyp_2206 (artin_galois_prop_lem_2054 h_step_hyp_11284 (hg₂.trans hg₃) (hH₂.trans h_le_hyp_5880))).2.2 h_le_hyp_5952
  have h_le_hyp_14048 := ((hR (2 * g) H₀ (by omega) le_rfl).2 _ _ (h_step_hyp_13878 a₀) (h_step_hyp_13878 a₀)).2.1 h_ne_zero_hyp_664
  have hR₁ := hR g H₀ le_rfl le_rfl
  choose h_eq_hyp_3246 h_step_hyp_12088 h_step_hyp_39492 h_step_hyp_44670 using fun l => matrix_linear_ne_zero_lem_128 hV (hS.basis l).1 𝓑.transcendental
  choose IsMvpolyPolyCardExistsPred10 h_step_hyp_45490 h_step_hyp_12500 h_step_hyp_32364 using fun l => matrix_linear_ne_zero_lem_128 hV (hS.basis l).2 𝓑.transcendental
  obtain ⟨Ξ, S, hcard, h_step_hyp_60028, hSc, hcov'⟩ := hcov F K 𝓑 P₀ y g H₀ hS
  set Δ := (Matrix.of fun l l' => 𝓑.table l l' 0).det with hΔ
  set r' := 𝓑.s a₁ * (𝓑.s a₀)⁻¹ with hr'
  set g₃ := G (G (2 * g)) with h_step_hyp_47824
  set H₃ : ℝ := G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀)) with h_step_hyp_49410
  let B₁ : Set (points_2 F K) := {O | ¬ (𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1)}
  let B₂ : Set (points_2 F K) := ⋃ l ∈ (Finset.univ : Finset (Fin (𝓑.m + 1))), {O | value_2 O (h_eq_hyp_3246 l) = 0
      ∨
    (G g : ℝ) * (1 + H₀ + ht (value_2 O 𝓑.t) + ht (value_2 O y)) < ht (value_2 O (h_eq_hyp_3246 l))}
  let B₃ : Set (points_2 F K) := ⋃ l ∈ (Finset.univ : Finset (Fin (𝓑.m + 1))), {O | value_2 O (IsMvpolyPolyCardExistsPred10 l) = 0
      ∨
    (G g : ℝ) * (1 + H₀ + ht (value_2 O 𝓑.t) + ht (value_2 O y)) < ht (value_2 O (IsMvpolyPolyCardExistsPred10 l))}
  let B₄ : Set (points_2 F K) := {O | Δ.eval (value_2 O 𝓑.t) = 0}
  let h_step_hyp_1694 : Set (points_2 F K) := {O | value_2 O (𝓑.s a₀) = 0 ∨
    (G (2 * g) : ℝ) * (1 + H₀ + ht (value_2 O 𝓑.t) + ht (value_2 O y)) < ht (value_2 O (𝓑.s a₀))}
  let h_step_hyp_57492 : Set (points_2 F K) := {O | (G g₃ : ℝ) * (1 + H₃ + ht (value_2 O r')) < ht (value_2 O 𝓑.t)}
  let h_step_hyp_22246 : Set (points_2 F K) := {O | (G g₃ : ℝ) * (1 + H₃ + ht (value_2 O r')) < ht (value_2 O y)}
  have hfin : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hrank : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have hc₁ : B₁.encard ≤ G g := hR₁.1
  have hc₂ : B₂.encard ≤ (g : ℕ∞) * G g := by
    refine (ncard_le_of_card_lem _ _ _ fun l _ => (hR₁.2 _ _ (h_step_hyp_39492 l) (h_step_hyp_39492 l)).2.1 (h_step_hyp_12088 l)).trans
        ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_left (by exact_mod_cast hm) _
  have hc₃ : B₃.encard ≤ (g : ℕ∞) * G g := by
    refine (ncard_le_of_card_lem _ _ _ fun l _ => (hR₁.2 _ _ (h_step_hyp_12500 l) (h_step_hyp_12500 l)).2.1 (h_step_hyp_45490 l)).trans
        ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_left (by exact_mod_cast hm) _
  have hc₄ : B₄.encard ≤ ((2 * g * g * (2 * g) : ℕ) : ℕ∞) := by
    have hsub : B₄ ⊆ ⋃ c ∈ Δ.roots.toFinset, {O : points_2 F K | value_2 O 𝓑.t = c} := by
      intro O hO
      have h_eq_hyp_4800 : Δ.eval (value_2 O 𝓑.t) = 0 := hO
      exact Set.mem_biUnion (Multiset.mem_toFinset.2 ((mem_roots (CombinatoricsGraphNs10.matrix_det_ne_zero_lem_78 𝓑)).2
          h_eq_hyp_4800)) rfl
    have h_nat_deg_le_hyp_96 : Δ.natDegree ≤ (𝓑.m + 1) * (2 * g) := by
      have := det_nat_deg_le_of_poly_matrix_lem_2 (Matrix.of fun l l' => 𝓑.table l l' 0) (2 * g) (by
        intro l l'
        by_cases h0 : 𝓑.table l l' 0 = 0
        · simp [h0]
        · have h1 := 𝓑.nat_deg_ne_zero_fld l l' 0 h0
          have h2 := hS.card_le_lem_162 l
          have h3 := hS.card_le_lem_162 l'
          simp only [Matrix.of_apply]
          omega)
      rwa [Fintype.card_fin] at this
    have hroots : Δ.roots.toFinset.card ≤ (𝓑.m + 1) * (2 * g) :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans h_nat_deg_le_hyp_96)
    refine (Set.encard_le_encard hsub).trans ((ncard_le_of_card_lem _ _ _ fun c _ => (hV F K).2 _
      𝓑.transcendental hfin c).trans ?_)
    rw [hrank]
    have : Δ.roots.toFinset.card * (2 * (𝓑.m + 1)) ≤ 2 * g * g * (2 * g) := by
      calc Δ.roots.toFinset.card * (2 * (𝓑.m + 1)) ≤ ((𝓑.m + 1) * (2 * g)) * (2 * (𝓑.m + 1)) :=
            Nat.mul_le_mul_right _ hroots
        _ ≤ (g * (2 * g)) * (2 * g) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) (by omega)
        _ = 2 * g * g * (2 * g) := by ring
    exact_mod_cast this
  have h_step_hyp_29520 : h_step_hyp_1694.encard ≤ G (2 * g) := h_le_hyp_14048
  have h_ne_zero_hyp_1800 : h_step_hyp_57492.encard ≤ G g₃ := h_step_hyp_35400
  have h_step_hyp_2458 : h_step_hyp_22246.encard ≤ G g₃ := h_step_hyp_35504
  have ideal_mem_lem_130 := matrix_linear_le_lem_310 h_step_hyp_30772 hlift g
  have hN1 : (1 : ℝ) ≤ G g := by exact_mod_cast (Nat.zero_lt_of_lt (hlt g))
  refine ⟨Ξ, S, B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ h_step_hyp_1694 ∪ h_step_hyp_57492 ∪ h_step_hyp_22246, hcard.trans ideal_mem_lem_130, fun u hu => ⟨(h_step_hyp_60028 u hu).1,
    artin_galois_prop_lem_2054 (h_step_hyp_60028 u hu).2 ideal_mem_lem_130 (mul_le_mul_of_nonneg_right (by exact_mod_cast ideal_mem_lem_130) (by
        linarith))⟩,
    fun c hc => ⟨(hSc c hc).1, (hSc c hc).2.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast ideal_mem_lem_130) (by linarith))⟩, ?_, ?_⟩
  · have hu : ∀ (s t : Set (points_2 F K)) (a b : ℕ∞), s.encard ≤ a → t.encard ≤ b → (s ∪ t).encard ≤
      a + b :=
      fun s t a b hs ht => (Set.encard_union_le s t).trans (add_le_add hs ht)
    refine le_trans ?_ (Nat.cast_le.2 (matrix_linear_prop_of_poly_inj_lem h_step_hyp_30772 hlift g))
    push_cast
    push_cast at hc₄
    exact hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ hc₁ hc₂) hc₃) hc₄)
        h_step_hyp_29520) h_ne_zero_hyp_1800) h_step_hyp_2458
  · intro L _ _ D ι z O S' E hO h_mem_hyp_2126 deriv_card_coeff_prop_lem hD h_eq_hyp_722 h_ne_zero_hyp_624 hS' hE h_step_hyp_47216
    simp only [Set.mem_union, not_or] at hO
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, core_arithmetic_eq_lem_23628⟩, h7⟩ := hO
    obtain ⟨h_mem_hyp_2992, h_mem_hyp_2612, prop_fld_2140⟩ : 𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1 := not_not.1 h1
    have h_mem_hyp_572 : ∀ l, 𝓑.ω l ∈ O.1 := fun l =>
      h_step_hyp_44670 l O h_mem_hyp_2992 h_mem_hyp_2612 fun hz => h2 (Set.mem_iUnion₂.2 ⟨l, Finset.mem_univ l, Or.inl hz⟩)
    have h_step_hyp_58820 : ∀ l, 𝓑.dual l ∈ O.1 := fun l =>
      h_step_hyp_32364 l O h_mem_hyp_2992 h_mem_hyp_2612 fun hz => h3 (Set.mem_iUnion₂.2 ⟨l, Finset.mem_univ l, Or.inl hz⟩)
    have h_mem_hyp_48 : Δ.eval (value_2 O 𝓑.t) ≠ 0 := h4
    have h_step_hyp_55736 : value_2 O (𝓑.s a₀) ≠ 0 := fun hz => h5 (Or.inl hz)
    have h_step_hyp_3794 : ht (value_2 O 𝓑.t) ≤ G g₃ * (1 + H₃ + ht (value_2 O r')) := not_lt.1 core_arithmetic_eq_lem_23628
    have h_step_hyp_61490 : ht (value_2 O y) ≤ G g₃ * (1 + H₃ + ht (value_2 O r')) := not_lt.1 h7
    have h_eq_hyp_2826 : ∀ a, 𝓑.s a ∈ O.1 := fun a => show 𝓑.t ^ (a.2 : ℕ) * 𝓑.dual a.1 ∈ O.1 from
      O.1.toSubring.mul_mem (O.1.toSubring.pow_mem h_mem_hyp_2992 _) (h_step_hyp_58820 _)
    have h_step_hyp_25914 : WittSubspaceSystemNs 𝓑 y (ht (value_2 O 𝓑.t) + ht (value_2 O y) + ∑ l, ht (value_2 O (𝓑.ω l)) +
        ∑ l, ht (value_2 O (𝓑.dual l))) O := by
      have h_step_hyp_2520 : 0 ≤ ∑ l, ht (value_2 O (𝓑.ω l)) := Finset.sum_nonneg fun _ _ => log_height_le_lem_88 _
      have core_arithmetic_exists_lem_828 : 0 ≤ ∑ l, ht (value_2 O (𝓑.dual l)) := Finset.sum_nonneg fun _ _ => log_height_le_lem_88 _
      have matrix_linear_exists_lem_1318 := log_height_le_lem_88 (value_2 O 𝓑.t)
      have hy0 := log_height_le_lem_88 (value_2 O y)
      refine ⟨prop_fld_2140, h_mem_hyp_48, ?_⟩
      rintro f (rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩)
      · exact ⟨h_mem_hyp_2992, by linarith⟩
      · exact ⟨h_mem_hyp_2612, by linarith⟩
      · have := Finset.single_le_sum (f := fun l => ht (value_2 O (𝓑.ω l))) (fun _ _ => log_height_le_lem_88 _)
          (Finset.mem_univ l)
        exact ⟨h_mem_hyp_572 l, by linarith⟩
      · have := Finset.single_le_sum (f := fun l => ht (value_2 O (𝓑.dual l))) (fun _ _ => log_height_le_lem_88
          _)
          (Finset.mem_univ l)
        exact ⟨h_step_hyp_58820 l, by linarith⟩
    have hq : ∀ u ∈ Ξ, value_2 O (𝓑.D u / u) = value_2 O (𝓑.D u) / value_2 O u := fun u hu =>
      (core_arithmetic_eq_lem_24068 hV O (h_ne_zero_hyp_624 u hu).2.1 (h_ne_zero_hyp_624 u hu).1 (h_ne_zero_hyp_624 u hu).2.2).2
    have h_step_hyp_8582 : value_2 O (0 : K) = 0 := by
      obtain ⟨-, -, hc0, -⟩ := (hV F K).1 O
      have := hc0 0
      rwa [map_zero] at this
    have hc := hcov' O _ h_step_hyp_25914 fun u hu => (h_ne_zero_hyp_624 u hu).2.2
    have h_eq_hyp_4880 := witt_subspace_prop_of_inf_place_lem_2 Ξ (fun u => value_2 O (𝓑.D u) / value_2 O u) (fun u w => w
        (value_2 O u) = 1)
      (x₁ := value_2 O (𝓑.s a₁)) h_step_hyp_55736 S (N := G g) (Nat.zero_lt_of_lt (hlt g)) E
      (fun w ν hν h_sum_hyp_278 => by
        obtain ⟨u, hu, hb⟩ := (hc w).1 ν hν h_sum_hyp_278
        refine ⟨u, hu, ?_, ?_⟩ <;> rw [← hq u hu] <;> exact hb _)
      (fun w hw hS1 => by
        obtain ⟨u, hu, hu1, hb⟩ := (hc w).2 hw hS1
        refine ⟨u, hu, ?_, ?_, hu1⟩ <;> rw [map_div₀, hu1, div_one] <;> exact (hb _ a₀).1)
      (fun a b ha hb hU => by
        have h_step_hyp_57614 : ∀ u ∈ Ξ, z.val (D (ι u) / ι u) = value_2 O (𝓑.D u) / value_2 O u := by
          intro u hu
          obtain ⟨h_mem_hyp_922, h_mem_hyp_642, hu0⟩ := h_ne_zero_hyp_624 u hu
          have e1 := h_mem_hyp_2126 u h_mem_hyp_922
          have e2 := h_mem_hyp_2126 _ h_mem_hyp_642
          have h_ne_zero_hyp_446 : u ≠ 0 := fun h => hu0 (by rw [h, h_step_hyp_8582])
          have h_lt_hyp_2068 : ι u ≠ 0 := (map_ne_zero ι).2 h_ne_zero_hyp_446
          rw [hD u, polynomial_rings_mem_lem_6 z e2.1 e1.1 (h_eq_hyp_722 _ e1.1 (by rw [e1.2]; exact hu0)) h_lt_hyp_2068, e1.2, e2.2]
        have polynomial_rings_eq_of_mvpoly_poly_lem_560 := h_step_hyp_47216 (fun _ v => ι (a v)) (fun _ w => ι (b w))
          (fun _ v => Finset.mem_map_of_mem _ (ha v)) (fun _ w => Finset.mem_map_of_mem _ (hb w))
              (by
            intro w hw _
            have hu := hU w fun c hc => by
              have := hw _ (hS' c hc)
              rw [(deriv_card_coeff_prop_lem c).2] at this
              exact this.le
            rw [(h_mem_hyp_2126 _ (h_ne_zero_hyp_624 _ (hb w)).1).2]
            exact hu)
        simp only [Finset.univ_unique, Finset.sum_singleton] at polynomial_rings_eq_of_mvpoly_poly_lem_560
        convert polynomial_rings_eq_of_mvpoly_poly_lem_560 using 2 <;> funext v
        · exact (h_step_hyp_57614 _ (ha v)).symm
        · exact (h_step_hyp_57614 _ (hb v)).symm)
    have hrv : value_2 O r' = value_2 O (𝓑.s a₁) / value_2 O (𝓑.s a₀) := by
      rw [hr', ← div_eq_mul_inv]
      exact (core_arithmetic_eq_lem_24068 hV O (h_eq_hyp_2826 a₁) (h_eq_hyp_2826 a₀) h_step_hyp_55736).2
    have val_fld_4070 : (0 : ℝ) ≤ G g := by positivity
    have h_log_sum_mem_hyp_26 : ∑ c ∈ S, ht c ≤ G g * (G g * (1 + H₀)) := by
      calc ∑ c ∈ S, ht c ≤ ∑ c ∈ S, ((G g : ℝ) * (1 + H₀)) := Finset.sum_le_sum fun c hc => (hSc c
          hc).2
        _ = S.card * (G g * (1 + H₀)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ G g * (G g * (1 + H₀)) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Nat.le_add_left S.card Ξ.card).trans hcard) (mul_nonneg val_fld_4070 (by
                linarith))
    have diff_on_diff_exists_lem_8 : Real.log (G g) ≤ G g := (Real.log_le_sub_one_of_pos (by linarith)).trans (by
        linarith)
    have h_mem_hyp_3644 : ht (value_2 O r') ≤ G g + G g * (G g * (G g * (1 + H₀))) + E := by
      rw [hrv]
      nlinarith [mul_le_mul_of_nonneg_left h_log_sum_mem_hyp_26 val_fld_4070]
    have hconst' : (2 : ℝ) * G g₃ * (2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) ≤ G' g := by
      exact_mod_cast abelian_heights_le_lem_6 h_step_hyp_30772 hlift g
    have h_le_hyp_12602 : (0 : ℝ) ≤ g₃ := by positivity
    have h_le_hyp_2390 : (0 : ℝ) ≤ G (2 * g) := by positivity
    have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ G g₃ := by positivity
    have key : 1 + H₃ + ht (value_2 O r') ≤ (2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) * (1 + H₀ + E)
        := by
      rw [h_step_hyp_49410]
      nlinarith [mul_nonneg h_le_hyp_12602 h_step_hyp_334, mul_nonneg h_le_hyp_12602 hE, mul_nonneg (mul_nonneg h_le_hyp_12602 h_le_hyp_2390) hE,
        mul_nonneg val_fld_4070 h_step_hyp_334, mul_nonneg val_fld_4070 hE, mul_nonneg (pow_nonneg val_fld_4070 3) hE]
    calc ht (value_2 O 𝓑.t) + ht (value_2 O y) ≤ 2 * G g₃ * (1 + H₃ + ht (value_2 O r')) := by linarith
      _ ≤ 2 * G g₃ * ((2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) * (1 + H₀ + E)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 2 * G g₃ * (2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) * (1 + H₀ + E) := by ring
      _ ≤ G' g * (1 + H₀ + E) := mul_le_mul_of_nonneg_right hconst' (by linarith)

end Corollaries.Curves
