import Proofs.MatrixLinear.ContainsSpecialLinearMatrixLinearNs1270
import Proofs.MatrixLinear.ArtinGaloisNs3042AbelianHeightsNs314
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs2312.ContainsSpecialLinear.MatrixLinearNs1338
open ArtinGaloisNs2890 MvPolynomial Module ArtinGaloisNs3042 PolynomialRingsNs2312.ContainsSpecialLinear
noncomputable section
variable {κ K : Type} [Field κ] [CharZero κ] [Field K] [Algebra κ K] {ν : ℕ} {y : Fin ν → K} {D : Fin ν → Derivation κ K K}

theorem sum_mem_lem_1160 {ι : Type} (M : ι → K) (D' : ι → Derivation κ K K) (s : Finset ι) (g : K) :
    (∑ c ∈ s, M c • D' c) g = ∑ c ∈ s, M c * D' c g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    rw [Finset.sum_insert hc, Finset.sum_insert hc, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]

theorem polynomial_rings_eq_lem_1680 (hy : IsTranscendenceBasis κ y) (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) {u : Fin ν → K}
    (hu : matrix_linear_eq_lem_128 D u ≠ 0) : ∃ D' : Fin ν → Derivation κ K K, (∀ a b, D' a (u b) = if a = b then 1 else 0) ∧ ConvexMeasureNs1104 D' ∧
      ∀ u', matrix_linear_eq_lem_128 D u' = matrix_linear_eq_lem_128 D u * matrix_linear_eq_lem_128 D' u' := by
  classical
  set M : Matrix (Fin ν) (Fin ν) K := Matrix.of fun a b => D a (u b) with hM
  have diff_det_eq_of_matrix_lem_6 : IsUnit M.det := isUnit_iff_ne_zero.mpr hu
  set Q := M⁻¹ with hQ
  have h_le_hyp_2852 : Q * M = 1 := Matrix.nonsing_inv_mul M diff_det_eq_of_matrix_lem_6
  have h_step_hyp_5328 : M * Q = 1 := Matrix.mul_nonsing_inv M diff_det_eq_of_matrix_lem_6
  have h_sum_hyp_218 : ∀ a b, (∑ c, Q a c • D c) (u b) = if a = b then 1 else 0 := by
    intro a b
    rw [sum_mem_lem_1160]
    have := congrFun (congrFun h_le_hyp_2852 a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  refine ⟨fun a => ∑ c, Q a c • D c, h_sum_hyp_218, ?_, ?_⟩
  · intro a b g
    show (∑ c, Q a c • D c) ((∑ c, Q b c • D c) g) = (∑ c, Q b c • D c) ((∑ c, Q a c • D c) g)
    set E := ⁅(∑ c, Q a c • D c), (∑ c, Q b c • D c)⁆ with h_step_hyp_46612
    have h_step_hyp_57612 : ∀ b', E (u b') = 0 := by
      intro b'
      rw [h_step_hyp_46612, Derivation.commutator_apply, h_sum_hyp_218 a b', h_sum_hyp_218 b b']
      split_ifs <;> simp
    let e : Fin ν → K := fun c => E (y c)
    have h0 : Matrix.vecMul e M = 0 := by
      funext b'
      show ∑ c, E (y c) * D c (u b') = 0
      rw [← (sum_eq_lem_1048 hy hD).2 E (u b')]
      exact h_step_hyp_57612 b'
    have he : e = Matrix.vecMul (Matrix.vecMul e M) Q := by
      rw [Matrix.vecMul_vecMul, h_step_hyp_5328, Matrix.vecMul_one]
    rw [h0, Matrix.zero_vecMul] at he
    have h_le_hyp_1616 : E g = 0 := by
      rw [(sum_eq_lem_1048 hy hD).2 E g]
      have : ∀ c, E (y c) = 0 := fun c => congrFun he c
      simp [this]
    rw [h_step_hyp_46612, Derivation.commutator_apply, sub_eq_zero] at h_le_hyp_1616
    exact h_le_hyp_1616
  · intro u'
    have hm : (Matrix.of fun a b => (∑ c, Q a c • D c) (u' b)) = Q * Matrix.of fun a b => D a (u' b) := by
      ext a b
      rw [Matrix.of_apply, sum_mem_lem_1160, Matrix.mul_apply]
      rfl
    show (Matrix.of fun a b => D a (u' b)).det = M.det * (Matrix.of fun a b => (∑ c, Q a c • D c) (u' b)).det
    rw [hm, Matrix.det_mul, ← mul_assoc, ← Matrix.det_mul, h_step_hyp_5328, Matrix.det_one, one_mul]

theorem polynomial_rings_eq_lem_3864 (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) (c : Fin (ν + 1)) :
    matrix_linear_eq_lem_128 D (fun b => (Fin.cons 1 y : Fin (ν + 1) → K) (c.succAbove b) / (Fin.cons 1 y : Fin (ν + 1) → K) c) *
      (Fin.cons 1 y : Fin (ν + 1) → K) c ^ (ν + 1) = (-1) ^ (c : ℕ) := by
  have hy0 : ∀ b, y b ≠ 0 := fun b hb => by
    have h := hD b b
    rw [hb, map_zero, if_pos rfl] at h
    exact zero_ne_one h
  cases c using Fin.cases with
  | zero =>
    have e : matrix_linear_eq_lem_128 D (fun b => (Fin.cons 1 y : Fin (ν + 1) → K) ((0 : Fin (ν + 1)).succAbove b) /
        (Fin.cons 1 y : Fin (ν + 1) → K) 0) = 1 := by
      unfold matrix_linear_eq_lem_128
      convert (Matrix.det_one : (1 : Matrix (Fin ν) (Fin ν) K).det = 1) using 2
      ext a b
      simp [hD, Matrix.one_apply]
    rw [e]
    simp
  | succ c' =>
    obtain ⟨n, rfl⟩ : ∃ n, ν = n + 1 := ⟨ν - 1, by have := c'.2; omega⟩
    have matrix_linear_exists_lem_1318 : y c' ≠ 0 := hy0 c'
    have hxc : (Fin.cons 1 y : Fin (n + 1 + 1) → K) c'.succ = y c' := Fin.cons_succ _ _ _
    rw [hxc]
    have e : matrix_linear_eq_lem_128 D (fun b => (Fin.cons 1 y : Fin (n + 1 + 1) → K) (c'.succ.succAbove b) / y c') =
        (-1) ^ (c' : ℕ) * (-((y c')⁻¹ ^ 2)) * ((y c')⁻¹ ^ n) := by
      unfold matrix_linear_eq_lem_128
      rw [Matrix.det_succ_column_zero, Finset.sum_eq_single c']
      · have artin_galois_exists_of_submodule_matrix_lem : (Matrix.of fun a b => D a ((Fin.cons 1 y : Fin (n + 1 + 1) → K) (c'.succ.succAbove b) / y c')).submatrix
            c'.succAbove Fin.succ = (y c')⁻¹ • (1 : Matrix (Fin n) (Fin n) K) := by
          ext a b
          have coeff_ne_zero_of_val_lem : c'.succAbove a ≠ c' := Fin.succAbove_ne c' a
          simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succ_succAbove_succ, Fin.cons_succ,
            Derivation.leibniz_div, smul_eq_mul, hD, if_neg coeff_ne_zero_of_val_lem, Fin.succAbove_right_inj, Matrix.smul_apply,
            Matrix.one_apply, mul_zero, sub_zero]
          split_ifs <;> simp only [mul_one, mul_zero, sub_zero, zero_mul] <;> field_simp
        rw [artin_galois_exists_of_submodule_matrix_lem, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
        simp only [Matrix.of_apply, Fin.succ_succAbove_zero, Fin.cons_zero, Derivation.leibniz_div, smul_eq_mul,
          Derivation.map_one_eq_zero, hD, if_pos rfl, ↓reduceIte]
        ring
      · intro i _ hi
        simp [Fin.succ_succAbove_zero, Derivation.leibniz_div, hD, hi]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [e, Fin.val_succ, pow_succ]
    have h2 : (y c')⁻¹ ^ (2 + n) * y c' ^ (2 + n) = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ matrix_linear_exists_lem_1318)]
    linear_combination (-(-1 : K) ^ (c' : ℕ)) * h2

theorem polynomial_rings_eq_zero_lem_336 (D' : Fin ν → Derivation κ K K) (a : κ) (l : List (Fin ν)) (hl : l ≠ []) :
    deriv_sum_eq_of_coeff_lem D' l (algebraMap κ K a) = 0 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons i l ih =>
    rw [combinatorics_graph_eq_lem_1308]
    by_cases h : l = []
    · subst h
      rw [combinatorics_graph_eq_lem_3290]
      exact (D' i).map_algebraMap a
    · rw [ih h, map_zero]
theorem card_deg_eq_lem_2 (α : Fin ν →₀ ℕ) : α.toMultiset.toList.length = α.degree := by
  rw [Multiset.length_toList, Finsupp.card_toMultiset, Finsupp.degree_apply]
  rfl
theorem coeff_deg_exists_lem (ρ : K) (α : Fin ν →₀ ℕ) : (α.prod fun _ m => ρ ^ m) = ρ ^ α.degree := by
  rw [Finsupp.degree_apply, Finsupp.prod]
  exact Finset.prod_pow_eq_pow_sum _ _ _
theorem artin_galois_iff_lem_274 {D' : Fin ν → Derivation κ K K} (h : ConvexMeasureNs1104 D') (ρ : K) : ∃ T : K →+* MatrixLinearNs1270 ν K,
    (∀ a : κ, T (algebraMap κ K a) = MvPowerSeries.C (algebraMap κ K a)) ∧ (∀ g, (T g).coeff 0 = g) ∧
    (∀ g a, (T g).coeff (Finsupp.single a 1) = ρ * D' a g) ∧ ∀ (O : ValuationSubring K) (N : ℕ) (g : K), (∀ q : ℚ, (q : K) ∈ O) →
      (∀ l : List (Fin ν), l.length ≤ N → O.valuation (ρ ^ l.length * deriv_sum_eq_of_coeff_lem D' l g) ≤ 1) → AbelianHeightsNs314 O N (T g) 1 := by
  obtain ⟨MatrixLinearNs2180, val_fld_2864⟩ := core_arithmetic_exists_lem_1138 (k := κ) h
  have := combinatorics_graph_eq_lem_1106 κ K
  have hc : ∀ g (α : Fin ν →₀ ℕ), MvPowerSeries.coeff α (MatrixLinearNs2180 g) =
      deriv_sum_eq_of_coeff_lem D' α.toMultiset.toList g / ((α.prod fun _ n => n.factorial : ℕ) : K) := fun g α => by
    rw [eq_div_iff (combinatorics_graph_ne_zero_lem_434 κ K α), mul_comm, val_fld_2864]
  refine ⟨(MvPowerSeries.rescale (fun _ => ρ)).comp MatrixLinearNs2180, ?_, ?_, ?_, ?_⟩
  · intro a
    ext α
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C, hc]
    by_cases hα : α = 0
    · subst hα
      simp [combinatorics_graph_eq_lem_3290]
    · simp only [hα, ↓reduceIte]
      rw [polynomial_rings_eq_zero_lem_336 D' a _ (fun h' => hα (by simpa using congrArg Multiset.toFinsupp (Multiset.toList_eq_nil.mp h'))), zero_div, mul_zero]
  · intro g
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, hc]
    simp [combinatorics_graph_eq_lem_3290]
  · intro g a
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, hc, Finsupp.toMultiset_single]
    simp [combinatorics_graph_eq_lem_1308, combinatorics_graph_eq_lem_3290]
  · intro O N g hq hg α hα
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, hc, coeff_deg_exists_lem, mul_div_assoc', div_eq_mul_inv]
    have h1 := hg α.toMultiset.toList (by rw [card_deg_eq_lem_2]; exact hα)
    rw [card_deg_eq_lem_2] at h1
    have h2 : (((α.prod fun _ n => n.factorial : ℕ) : K))⁻¹ ∈ O := by
      have := hq (((α.prod fun _ n => n.factorial : ℕ) : ℚ))⁻¹
      push_cast at this ⊢
      exact this
    exact (O.valuation_le_one_iff _).2 (mul_mem ((O.valuation_le_one_iff _).1 h1) h2)
theorem prod_eq_lem_308 (D₁ : Fin ν → Derivation κ K K) (u : Fin ν → K) :
    IsInfPlaceFinPlaceExistsPred4 D₁ u = (∏ i, (u i)⁻¹) * matrix_linear_eq_lem_128 D₁ u := by
  rw [IsInfPlaceFinPlaceExistsPred4, matrix_linear_eq_lem_128, ← Matrix.det_mul_row]
  congr 1
  ext a i
  simp [div_eq_inv_mul]
theorem polynomial_rings_ne_zero_lem_218 (D₁ : Fin ν → Derivation κ K K) (u : Fin ν → K) (h : IsInfPlaceFinPlaceExistsPred4 D₁ u ≠ 0) :
    matrix_linear_eq_lem_128 D₁ u ≠ 0 ∧ ∀ i, u i ≠ 0 := by
  rw [prod_eq_lem_308] at h
  refine ⟨right_ne_zero_of_mul h, fun i hi => ?_⟩
  apply left_ne_zero_of_mul h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, inv_zero])
theorem val_eq_lem_278 (O : ValuationSubring K) (D₁ : Fin ν → Derivation κ K K) (u : Fin ν → K)
    (h : ∀ i, O.valuation (u i) = 1) : O.valuation (IsInfPlaceFinPlaceExistsPred4 D₁ u) = O.valuation (matrix_linear_eq_lem_128 D₁ u) := by
  rw [prod_eq_lem_308, map_mul, map_prod]
  simp [map_inv₀, h]
theorem val_le_lem_112 (O : ValuationSubring K) (a b : K) (n : ℕ) (ha : a ≠ 0)
    (h : O.valuation b ≤ O.valuation a ^ (2 * n)) : O.valuation (((a ^ 2)⁻¹) ^ n * b) ≤ 1 := by
  have core_arithmetic_eq_lem_15176 : O.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  rw [map_mul, map_pow, map_inv₀, map_pow]
  calc ((O.valuation a ^ 2)⁻¹) ^ n * O.valuation b ≤ ((O.valuation a ^ 2)⁻¹) ^ n * O.valuation a ^ (2 * n) :=
        by gcongr
    _ = 1 := by rw [inv_pow, ← pow_mul, inv_mul_cancel₀ (pow_ne_zero _ core_arithmetic_eq_lem_15176)]
theorem det_eq_of_coeff_lem (T : K →+* MatrixLinearNs1270 ν K) (ρ : K) (D₁ : Fin ν → Derivation κ K K)
    (h0 : ∀ g, (T g).coeff 0 = g) (h1 : ∀ g a, (T g).coeff (Finsupp.single a 1) = ρ * D₁ a g)
    (r : Fin (ν + 1) → K) (c : Fin (ν + 1)) (hr : r c = 1) :
    (ideal_deg_exists_of_mvpoly_poly_lem fun a => T (r a)).det = (-1) ^ (c : ℕ) * ρ ^ ν * matrix_linear_eq_lem_128 D₁ (fun b => r (c.succAbove b)) := by
  rw [Matrix.det_succ_row _ c, Finset.sum_eq_single 0]
  · have artin_galois_le_lem_3434 : (ideal_deg_exists_of_mvpoly_poly_lem fun a => T (r a)) c 0 = 1 := by simp [ideal_deg_exists_of_mvpoly_poly_lem, h0, hr]
    have hsub : (ideal_deg_exists_of_mvpoly_poly_lem fun a => T (r a)).submatrix c.succAbove (0 : Fin (ν + 1)).succAbove =
        Matrix.transpose (ρ • Matrix.of fun a b => D₁ a      (r (c.succAbove b))) := by
      ext b i
      rw [Matrix.submatrix_apply, Matrix.transpose_apply,    Matrix.smul_apply, Fin.succAbove_zero]
      simp only [ideal_deg_exists_of_mvpoly_poly_lem, Matrix.of_apply, Fin.cons_succ,    h1, smul_eq_mul]
    rw [artin_galois_le_lem_3434, hsub, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin]
    simp only [Fin.val_zero, add_zero, mul_one, matrix_linear_eq_lem_128]
    ring
  · intro j _ hj
    cases j using Fin.cases with
    | zero => exact absurd rfl hj
    | succ i => simp [ideal_deg_exists_of_mvpoly_poly_lem, h1, hr]
  · intro h
    exact absurd (Finset.mem_univ _) h
theorem det_eq_of_coeff_lem_2 (T : K →+* MatrixLinearNs1270 ν K) (ρ : K) (D₁ : Fin ν → Derivation κ K K)
    (h0 : ∀ g, (T g).coeff 0 = g) (h1 : ∀ g a, (T g).coeff (Finsupp.single a 1) = ρ * D₁ a g)
    (x : Fin (ν + 1) → K) (c : Fin (ν + 1)) (hc : x c ≠ 0) :
    (ideal_deg_exists_of_mvpoly_poly_lem fun a => T (x a / x c)).det = (-1) ^ (c : ℕ) * ρ ^ ν * matrix_linear_eq_lem_128 D₁ (fun b => x (c.succAbove b) / x c) :=
  det_eq_of_coeff_lem T ρ D₁ h0 h1 (fun a => x a / x c) c (div_self hc)
theorem polynomial_rings_le_lem_1136 (O : ValuationSubring K) (W r a b : O.ValueGroup) (j : ℕ)
    (h : W * r ^ (2 * ν) * a = 1) (hr : r ^ j ≤ b) (ha : a ≤ b) : 1 ≤ W ^ j * b ^ (j + 2 * ν) := by
  calc (1 : O.ValueGroup) = (W * r ^ (2 * ν) * a) ^ j := by rw [h, one_pow]
    _ = W ^ j * (r ^ j) ^ (2 * ν) * a ^ j := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 * ν) j]
    _ ≤ W ^ j * b ^ (2 * ν) * b ^ j := by gcongr
    _ = W ^ j * b ^ (j + 2 * ν) := by rw [pow_add, mul_assoc, mul_comm (b ^ (2 * ν))]

theorem coeff_eq_of_val_lem (hy : IsTranscendenceBasis κ y) (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) (S₀ : Set K)
    (hS : S₀.Finite) (N j : ℕ) (hj : 0 < j) (x : Fin (ν + 1) → K) (hx : x = Fin.cons 1 y) : ∃ U : Finset (Fin ν → K),
    (∀ u ∈ U, IsInfPlaceFinPlaceExistsPred4 D u ≠ 0) ∧ ∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → ∀ c, (∀ a, x a / x c ∈ O) → ∃ u ∈ U,
      (∀ i, O.valuation (u i) = 1) ∧ ∃ T : K →+* MatrixLinearNs1270 ν K, (∀ a : κ, T (algebraMap κ K a) = MvPowerSeries.C (algebraMap κ K a)) ∧
        (∀ g, (T g).coeff 0 = g) ∧ (∀ a, AbelianHeightsNs314 O N (T (x a / x c)) 1) ∧ (∀ g ∈ S₀, g ∈ O → AbelianHeightsNs314 O N (T g) 1) ∧
        1 ≤ O.valuation (ideal_deg_exists_of_mvpoly_poly_lem fun a => T (x a / x c)).det ^ j * O.valuation (IsInfPlaceFinPlaceExistsPred4 D u * x c ^ (ν + 1)) ^ (j + 2 * ν) := by
  classical
  subst hx
  set x : Fin (ν + 1) → K := Fin.cons 1 y with hxd
  have hy0 : ∀ b, y b ≠ 0 := fun b hb => by
    have h := hD b b
    rw [hb, map_zero, if_pos rfl] at h
    exact zero_ne_one h
  have hx0 : ∀ a, x a ≠ 0 := fun a => by
    refine Fin.cases ?_ (fun b => ?_) a
    · simp [x]
    · simp [x, hy0]
  have hjc : ∀ c : Fin (ν + 1), matrix_linear_eq_lem_128 D (fun b => x (c.succAbove b) / x c) * x c ^ (ν + 1) = (-1) ^ (c : ℕ) :=
    fun c => polynomial_rings_eq_lem_3864 hD c
  have h_step_hyp_2012 : ∀ c : Fin (ν + 1), matrix_linear_eq_lem_128 D (fun b => x (c.succAbove b) / x c) ≠ 0 := fun c h => by
    have h' := hjc c
    rw [h, zero_mul] at h'
    exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero) h'.symm
  choose abelianHeightsDef_396 h_eq_zero_hyp_150 h_log_le_hyp_832 h_log_le_hyp_200 using
    (fun u hu => polynomial_rings_eq_lem_1680 hy hD hu : ∀ u : Fin ν → K, matrix_linear_eq_lem_128 D u ≠ 0 → ∃ D' : Fin ν → Derivation κ K K,
      (∀ a b, D' a (u b) = if a = b then 1 else 0) ∧ ConvexMeasureNs1104 D' ∧ ∀ u', matrix_linear_eq_lem_128 D u' = matrix_linear_eq_lem_128 D u * matrix_linear_eq_lem_128 D' u')
  obtain ⟨S', hS'⟩ : ∃ S' : Set K, S' = S₀ ∪ {1} ∪ Set.range (fun q : Fin (ν + 1) × Fin (ν + 1) => x q.1 / x q.2) :=
    ⟨_, rfl⟩
  have h_finite_hyp_130 : S'.Finite := hS' ▸ (hS.union (Set.finite_singleton 1)).union (Set.finite_range _)
  have h_mem_hyp_2350 : (1 : K) ∈ S' := by rw [hS']; exact Or.inl (Or.inr rfl)
  have h_mem_hyp_1358 : ∀ a c, x a / x c ∈ S' := fun a c => by rw [hS']; exact Or.inr ⟨(a, c), rfl⟩
  have h_mem_hyp_3072 : ∀ g ∈ S₀, g ∈ S' := fun g hg => by rw [hS']; exact Or.inl (Or.inl hg)
  choose MatrixLinearNs814 h_step_hyp_53476 h_step_hyp_8228 using fun (u : Fin ν → K) (hu : matrix_linear_eq_lem_128 D u ≠ 0) =>
    matrix_linear_le_of_val_lem_4 (abelianHeightsDef_396 u hu) u (h_eq_zero_hyp_150 u hu) ⊤ (fun _ _ _ => Subfield.mem_top _) (fun _ => Subfield.mem_top _) S' h_finite_hyp_130
      (fun _ _ => Subfield.mem_top _) N
  obtain ⟨core_arithmetic_prop_lem_1306, h_step_hyp_16376⟩ : ∃ core_arithmetic_prop_lem_1306 : (Fin ν → K) → Finset (Fin ν → K),
      core_arithmetic_prop_lem_1306 = fun u => if hu : matrix_linear_eq_lem_128 D u ≠ 0 then MatrixLinearNs814 u hu else ∅ := ⟨_, rfl⟩
  have h_exists_hyp_216 : ∀ u u', u' ∈ core_arithmetic_prop_lem_1306 u → ∃ hu : matrix_linear_eq_lem_128 D u ≠ 0, u' ∈ MatrixLinearNs814 u hu := fun u u' h => by
    by_cases hu : matrix_linear_eq_lem_128 D u ≠ 0
    · refine ⟨hu, ?_⟩
      have e : core_arithmetic_prop_lem_1306 u = MatrixLinearNs814 u hu := by rw [h_step_hyp_16376]; exact dif_pos hu
      rwa [e] at h
    · have e : core_arithmetic_prop_lem_1306 u = ∅ := by rw [h_step_hyp_16376]; exact dif_neg hu
      rw [e] at h
      simp at h
  obtain ⟨Lv, h_log_le_hyp_436, h_step_hyp_45150⟩ : ∃ Lv : Fin (ν + 1) → ℕ → Finset (Fin ν → K),
      (∀ c, Lv c 0 = {fun b => x (c.succAbove b) / x c}) ∧ ∀ c i, Lv c (i + 1) = (Lv c i).biUnion core_arithmetic_prop_lem_1306 :=
    ⟨fun c i => Nat.rec {fun b => x (c.succAbove b) / x c} (fun _ s => s.biUnion core_arithmetic_prop_lem_1306) i, fun _ => rfl, fun _ _ => rfl⟩
  have hinv : ∀ c i, ∀ u ∈ Lv c i, matrix_linear_eq_lem_128 D u ≠ 0 ∧ ∀ k, u k ≠ 0 := by
    intro c i
    induction i with
    | zero =>
      intro u hu
      rw [h_log_le_hyp_436, Finset.mem_singleton] at hu
      subst hu
      exact ⟨h_step_hyp_2012 c, fun k => div_ne_zero (hx0 _) (hx0 _)⟩
    | succ i ih =>
      intro u' hu'
      rw [h_step_hyp_45150, Finset.mem_biUnion] at hu'
      obtain ⟨u, hu, h'⟩ := hu'
      obtain ⟨hu0, h''⟩ := h_exists_hyp_216 u u' h'
      obtain ⟨h1, h2⟩ := polynomial_rings_ne_zero_lem_218 _ _ (h_step_hyp_53476 u hu0 u' h'').1
      exact ⟨by rw [h_log_le_hyp_200 u hu0 u']; exact mul_ne_zero hu0 h1, h2⟩
  refine ⟨Finset.univ.biUnion fun c => Lv c j, fun u hu => ?_, fun O hO c hc => ?_⟩
  · rw [Finset.mem_biUnion] at hu
    obtain ⟨c, -, hu⟩ := hu
    obtain ⟨h1, h2⟩ := hinv c j u hu
    rw [prod_eq_lem_308]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => inv_ne_zero (h2 k)) h1
  have core_arithmetic_exists_lem_630 : ∀ u : Fin ν → K, ∃ u' : Fin ν → K, matrix_linear_eq_lem_128 D u ≠ 0 → (∀ k, u k ∈ O) → ∃ hu : matrix_linear_eq_lem_128 D u ≠ 0,
      u' ∈ core_arithmetic_prop_lem_1306 u ∧ (∀ k, O.valuation (u' k) = 1) ∧ 1 ≤ O.valuation (IsInfPlaceFinPlaceExistsPred4 (abelianHeightsDef_396 u hu) u') ∧
      ∀ l : List (Fin ν), l.length ≤ N → ∀ g ∈ S', g ∈ O →
        O.valuation (deriv_sum_eq_of_coeff_lem (abelianHeightsDef_396 u hu) l g) ≤ O.valuation (IsInfPlaceFinPlaceExistsPred4 (abelianHeightsDef_396 u hu) u') ^ (2 * l.length) := by
    intro u
    by_cases hu : matrix_linear_eq_lem_128 D u ≠ 0
    · by_cases h_eq_hyp_4800 : ∀ k, u k ∈ O
      · obtain ⟨u', hu', h1, h2, h3⟩ := h_step_hyp_8228 u hu O h_eq_hyp_4800 1 h_mem_hyp_2350 one_ne_zero
        refine ⟨u', fun _ _ => ⟨hu, ?_, fun k => ?_, h2, fun l hl g hg h_mem_hyp_4208 => (h3 l hl).1 g hg h_mem_hyp_4208⟩⟩
        · have e : core_arithmetic_prop_lem_1306 u = MatrixLinearNs814 u hu := by rw [h_step_hyp_16376]; exact dif_pos hu
          rw [e]
          exact hu'
        · rcases h1 k with e | e
          · exact e
          · rw [e, map_one]
      · exact ⟨u, fun _ h => absurd h h_eq_hyp_4800⟩
    · exact ⟨u, fun h => absurd h hu⟩
  choose f hf using core_arithmetic_exists_lem_630
  obtain ⟨p, hp0, hpS⟩ : ∃ p : ℕ → Fin ν → K, p 0 = (fun b => x (c.succAbove b) / x c) ∧ ∀ i, p (i + 1) = f (p i) :=
    ⟨fun i => f^[i] (fun b => x (c.succAbove b) / x c), rfl, fun i => Function.iterate_succ_apply' f i _⟩
  have hQ : ∀ i, p i ∈ Lv c i ∧ ∀ k, p i k ∈ O := by
    intro i
    induction i with
    | zero => exact ⟨by rw [hp0, h_log_le_hyp_436]; exact Finset.mem_singleton_self _, fun k => by rw [hp0]; exact hc _⟩
    | succ i ih =>
      obtain ⟨hu, h1, h2, -⟩ := hf (p i) (hinv c i _ ih.1).1 ih.2
      rw [hpS]
      refine ⟨?_, fun k => (O.valuation_le_one_iff _).1 (h2 k).le⟩
      rw [h_step_hyp_45150, Finset.mem_biUnion]
      exact ⟨p i, ih.1, h1⟩
  have hG : ∀ i, ∃ hu : matrix_linear_eq_lem_128 D (p i) ≠ 0, p (i + 1) ∈ core_arithmetic_prop_lem_1306 (p i) ∧ (∀ k, O.valuation (p (i + 1) k) = 1) ∧
      1 ≤ O.valuation (IsInfPlaceFinPlaceExistsPred4 (abelianHeightsDef_396 (p i) hu) (p (i + 1))) ∧ ∀ l : List (Fin ν), l.length ≤ N → ∀ g ∈ S', g ∈ O →
        O.valuation (deriv_sum_eq_of_coeff_lem (abelianHeightsDef_396 (p i) hu) l g) ≤ O.valuation (IsInfPlaceFinPlaceExistsPred4 (abelianHeightsDef_396 (p i) hu) (p (i + 1))) ^ (2 * l.length) :=
    fun i => by rw [hpS]; exact hf (p i) (hinv c i _ (hQ i).1).1 (hQ i).2
  choose hu hnx hunit hR1 diff_deriv_eq_lem_12 using hG
  obtain ⟨ComplexAnalyticNs166, h_supp_mem_hyp_58⟩ : ∃ ComplexAnalyticNs166 : ℕ → O.ValueGroup, ∀ i, ComplexAnalyticNs166 i = O.valuation (IsInfPlaceFinPlaceExistsPred4 (abelianHeightsDef_396 (p i) (hu i)) (p (i + 1))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J : ℕ → O.ValueGroup, ∀ i, J i = O.valuation (matrix_linear_eq_lem_128 D (p i)) * O.valuation (x c) ^ (ν + 1) :=
    ⟨_, fun _ => rfl⟩
  have hv1 : O.valuation ((-1 : K) ^ (c : ℕ)) = 1 := by rw [map_pow, Valuation.map_neg, map_one, one_pow]
  have h_lt_hyp_1466 : J 0 = 1 := by rw [matrix_eq_zero_lem_168, hp0, ← map_pow, ← map_mul, hjc, hv1]
  have h_step_hyp_21432 : ∀ i, J (i + 1) = J i * ComplexAnalyticNs166 i := fun i => by
    rw [matrix_eq_zero_lem_168, matrix_eq_zero_lem_168, h_supp_mem_hyp_58, h_log_le_hyp_200 (p i) (hu i) (p (i + 1)), map_mul, ← val_eq_lem_278 O _ _ (hunit i)]
    exact mul_right_comm _ _ _
  have h_le_hyp_10906 : ∀ i, 1 ≤ ComplexAnalyticNs166 i := fun i => by rw [h_supp_mem_hyp_58]; exact hR1 i
  have h_step_hyp_27556 : ∀ m, J m = ∏ i ∈ Finset.range m, ComplexAnalyticNs166 i := by
    intro m
    induction m with
    | zero => rw [h_lt_hyp_1466, Finset.prod_range_zero]
    | succ m ih => rw [h_step_hyp_21432, ih, Finset.prod_range_succ]
  have h_mono_hyp_32 : Monotone J := monotone_nat_of_le_succ fun i => by
    rw [h_step_hyp_21432]
    exact le_mul_of_one_le_right' (h_le_hyp_10906 i)
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390, artin_galois_exists_of_submodule_matrix_lem⟩ := (Finset.range (j' + 1)).exists_min_image ComplexAnalyticNs166 ⟨0, by simp⟩
  have deriv_coeff_nat_deg_le_lem_6 : ComplexAnalyticNs166 i0 ^ (j' + 1) ≤ J (j' + 1) := by
    rw [h_step_hyp_27556]
    have h := Finset.pow_card_le_prod (Finset.range (j' + 1)) ComplexAnalyticNs166 (ComplexAnalyticNs166 i0) artin_galois_exists_of_submodule_matrix_lem
    rwa [Finset.card_range] at h
  have h_le_hyp_12792 : J i0 ≤ J (j' + 1) := h_mono_hyp_32 (Finset.mem_range.1 matrix_linear_eq_zero_lem_1390).le
  have h_step_hyp_54830 : IsInfPlaceFinPlaceExistsPred4 (abelianHeightsDef_396 (p i0) (hu i0)) (p (i0 + 1)) ≠ 0 := by
    obtain ⟨hu', h'⟩ := h_exists_hyp_216 _ _ (hnx i0)
    exact (h_step_hyp_53476 (p i0) hu' _ h').1
  obtain ⟨T, h_lt_hyp_1882, val_fld_2864, val_fld_5822, h_step_hyp_44922⟩ := artin_galois_iff_lem_274 (h_log_le_hyp_832 (p i0) (hu i0)) ((IsInfPlaceFinPlaceExistsPred4 (abelianHeightsDef_396 (p i0) (hu i0)) (p (i0 + 1)) ^ 2)⁻¹)
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ g ∈ S', g ∈ O → AbelianHeightsNs314 O N (T g) 1 := fun g hg h_mem_hyp_4208 =>
    h_step_hyp_44922 O N g hO fun l hl => val_le_lem_112 O _ _ _ h_step_hyp_54830 (diff_deriv_eq_lem_12 i0 l hl g hg h_mem_hyp_4208)
  refine ⟨p (j' + 1), Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, (hQ _).1⟩, hunit j', T, h_lt_hyp_1882, val_fld_2864,
    fun a => supp_coeff_le_of_mvpoly_poly_lem_80 _ (h_mem_hyp_1358 a c) (hc a), fun g hg h_mem_hyp_4208 => supp_coeff_le_of_mvpoly_poly_lem_80 g (h_mem_hyp_3072 g hg) h_mem_hyp_4208, ?_⟩
  have hlast : O.valuation (IsInfPlaceFinPlaceExistsPred4 D (p (j' + 1)) * x c ^ (ν + 1)) = J (j' + 1) := by
    rw [matrix_eq_zero_lem_168, map_mul, val_eq_lem_278 O _ _ (hunit j'), map_pow]
  rw [hlast]
  refine polynomial_rings_le_lem_1136 O _ (ComplexAnalyticNs166 i0) (J i0) _ _ ?_ deriv_coeff_nat_deg_le_lem_6 h_le_hyp_12792
  rw [det_eq_of_coeff_lem_2 T _ _ val_fld_2864 val_fld_5822 x c (hx0 c), matrix_eq_zero_lem_168, h_supp_mem_hyp_58]
  have hch := hjc c
  rw [h_log_le_hyp_200 (p i0) (hu i0) (fun b => x (c.succAbove b) / x c)] at hch
  have core_arithmetic_eq_lem_15176 := congrArg O.valuation hch
  rw [hv1, map_mul, map_mul, map_pow] at core_arithmetic_eq_lem_15176
  have hr0 : O.valuation (IsInfPlaceFinPlaceExistsPred4 (abelianHeightsDef_396 (p i0) (hu i0)) (p (i0 + 1))) ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_hyp_54830
  simp only [map_mul, map_pow, map_inv₀, Valuation.map_neg, map_one, one_pow, one_mul]
  calc ((O.valuation (IsInfPlaceFinPlaceExistsPred4 (abelianHeightsDef_396 (p i0) (hu i0)) (p (i0 + 1))) ^ 2)⁻¹) ^ ν *
        O.valuation (matrix_linear_eq_lem_128 (abelianHeightsDef_396 (p i0) (hu i0)) fun b => x (c.succAbove b) / x c) *
        O.valuation (IsInfPlaceFinPlaceExistsPred4 (abelianHeightsDef_396 (p i0) (hu i0)) (p (i0 + 1))) ^ (2 * ν) *
        (O.valuation (matrix_linear_eq_lem_128 D (p i0)) * O.valuation (x c) ^ (ν + 1))
      = (((O.valuation (IsInfPlaceFinPlaceExistsPred4 (abelianHeightsDef_396 (p i0) (hu i0)) (p (i0 + 1))) ^ 2)⁻¹) ^ ν *
          O.valuation (IsInfPlaceFinPlaceExistsPred4 (abelianHeightsDef_396 (p i0) (hu i0)) (p (i0 + 1))) ^ (2 * ν)) *
        (O.valuation (matrix_linear_eq_lem_128 D (p i0)) * O.valuation (matrix_linear_eq_lem_128 (abelianHeightsDef_396 (p i0) (hu i0)) fun b => x (c.succAbove b) / x c) *
          O.valuation (x c) ^ (ν + 1)) := by ac_rfl
    _ = 1 := by rw [core_arithmetic_eq_lem_15176, mul_one, inv_pow, ← pow_mul, inv_mul_cancel₀ (pow_ne_zero _ hr0)]

end
end PolynomialRingsNs2312.ContainsSpecialLinear.MatrixLinearNs1338
