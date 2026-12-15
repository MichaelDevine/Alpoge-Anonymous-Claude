import Proofs.ArtinGalois.ArtinGaloisNs1284AbsSumNe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1284

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 IntermediateField

namespace ArtinGaloisNs800

def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem artin_galois_eq_lem_10274 {x : Γ} (hx : x ≠ 0) : x = mk (matrixLinearDef_900 x) (-IsPolynomialRingsIffPred48 x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [mk, matrixLinearDef_900, IsPolynomialRingsIffPred48, hx, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem artin_galois_eq_lem_9110 (r : ℝ) (n : ℤ) : matrixLinearDef_900 (mk r n) = r := by
  simp [matrixLinearDef_900, mk]

theorem artin_galois_ne_zero_lem_282 (r : ℝ) (n : ℤ) : IsPolynomialRingsIffPred48 (mk r n) = -n := by
  simp [IsPolynomialRingsIffPred48, mk]

theorem artin_galois_iff_lem_20 {r r' : ℝ} {n n' : ℤ} : mk r n ≤ mk r' n' ↔ r < r' ∨ (r = r' ∧ n ≤ n') := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex

theorem artin_galois_iff_lem_6 {r r' : ℝ} {n n' : ℤ} : mk r n < mk r' n' ↔ r < r' ∨ (r = r' ∧ n < n') := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  exact Prod.Lex.toLex_lt_toLex

theorem abs_sum_ne_zero_lem_16 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

theorem artin_galois_eq_zero_of_abs_sum_lem {ι : Type} (f : ι → ℤ) (hfin : {d | f d ≠ 0}.Finite) (hsum : ∑ᶠ d, f d = 0)
    (hpos : ∀ d, 0 ≤ f d) (d0 : ι) : f d0 = 0 := by
  classical
  set s : Finset ι := hfin.toFinset ∪ {d0} with hs
  have hsub : Function.support f ⊆ ↑s := by
    intro d hd
    exact Finset.mem_union_left _ (hfin.mem_toFinset.mpr hd)
  rw [finsum_eq_sum_of_support_subset f hsub] at hsum
  have h1 := Finset.single_le_sum (fun i _ => hpos i) (show d0 ∈ s by simp [hs])
  have h2 := hpos d0
  have h3 := Finset.sum_nonneg (fun i (_ : i ∈ s) => hpos i)
  omega

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem norm_iff_lem_90 (S : CoreArithmeticNs212 2 K F D) {x y : F} (h : S.polynomial_rings_lt_lem_158 x < S.polynomial_rings_lt_lem_158 y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  by_cases hx : x = 0
  · subst hx
    simp only [map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  have e1 := artin_galois_eq_lem_10274 ((Valuation.ne_zero_iff S.polynomial_rings_lt_lem_158).mpr hx)
  have e2 := artin_galois_eq_lem_10274 ((Valuation.ne_zero_iff S.polynomial_rings_lt_lem_158).mpr hy)
  rw [S.prop_fld_810] at e1 e2
  rw [e1, e2, artin_galois_iff_lem_6] at h
  have matrix_linear_eq_lem_9940 := artin_galois_eq_lem_10274 ((Valuation.ne_zero_iff (S.w d)).mpr hx)
  have matrix_linear_eq_lem_662 := artin_galois_eq_lem_10274 ((Valuation.ne_zero_iff (S.w d)).mpr hy)
  rw [S.size] at matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
  rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, artin_galois_iff_lem_6]
  rcases h with h | ⟨_, h⟩
  · exact Or.inl h
  · simp at h

theorem artin_galois_le_lem_1410 (S : CoreArithmeticNs212 2 K F D) {g : F} (hg : g ≠ 0) (d : S.Dir)
    (h : S.w d g ≤ S.polynomial_rings_lt_lem_158 g) : 0 ≤ IsPolynomialRingsIffPred48 (S.w d g) := by
  have e1 := artin_galois_eq_lem_10274 ((Valuation.ne_zero_iff S.polynomial_rings_lt_lem_158).mpr hg)
  rw [S.prop_fld_810] at e1
  have matrix_linear_eq_lem_9940 := artin_galois_eq_lem_10274 ((Valuation.ne_zero_iff (S.w d)).mpr hg)
  rw [S.size] at matrix_linear_eq_lem_9940
  rw [matrix_linear_eq_lem_9940, e1, artin_galois_iff_lem_20] at h
  rcases h with h | ⟨_, h⟩
  · exact absurd h (lt_irrefl _)
  · omega

theorem artin_galois_eq_lem_1002 (S : CoreArithmeticNs212 2 K F D) {g : F} (hg : g ≠ 0) (d : S.Dir) (h : IsPolynomialRingsIffPred48 (S.w d g) = 0) :
    S.w d g = S.polynomial_rings_lt_lem_158 g := by
  have e1 := artin_galois_eq_lem_10274 ((Valuation.ne_zero_iff S.polynomial_rings_lt_lem_158).mpr hg)
  rw [S.prop_fld_810] at e1
  have matrix_linear_eq_lem_9940 := artin_galois_eq_lem_10274 ((Valuation.ne_zero_iff (S.w d)).mpr hg)
  rw [S.size] at matrix_linear_eq_lem_9940
  rw [matrix_linear_eq_lem_9940, h]
  exact e1.symm

def prod_eq_lem_6 (w : Valuation F Γ) (a : Fin 4 → F) : Γ := max (w (a 0)) (w (a 1))

def log_sum_prod_exists_lem (w : Valuation F Γ) (a : Fin 4 → F) : Γ := max (w (a 2)) (w (a 3))

def submoduleDef_184 (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) : Γ :=
  Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)

def primeDef_224 (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : F := mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)

theorem core_arithmetic_iff_lem_402 (w : Valuation F Γ) (a : Fin 4 → F) : norm_le_lem w a = max (prod_eq_lem_6 w a) (log_sum_prod_exists_lem w a) := by
  unfold norm_le_lem prod_eq_lem_6 log_sum_prod_exists_lem
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    rcases abs_sum_ne_zero_lem_16 i with rfl | rfl | rfl | rfl <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem matrix_eq_lem_378 (w : Valuation F Γ) (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) :
    sumDef_20 D w a = submoduleDef_184 D w a / (prod_eq_lem_6 w a * log_sum_prod_exists_lem w a) := by
  have h1 : prod_eq_lem_6 w a ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).mpr (h 0)) (le_max_left _ _))
  have h2 : log_sum_prod_exists_lem w a ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).mpr (h 2)) (le_max_left _ _))
  have hN : max (prod_eq_lem_6 w a) (log_sum_prod_exists_lem w a) ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr h1) (le_max_left _ _))
  have hn : min (prod_eq_lem_6 w a) (log_sum_prod_exists_lem w a) ≠ 0 := by
    rcases min_choice (prod_eq_lem_6 w a) (log_sum_prod_exists_lem w a) with e | e <;> rw [e] <;> assumption
  show submoduleDef_184 D w a / norm_le_lem w a ^ 2 / (min (prod_eq_lem_6 w a) (log_sum_prod_exists_lem w a) / norm_le_lem w a) = _
  rw [core_arithmetic_iff_lem_402, ← max_mul_min (prod_eq_lem_6 w a) (log_sum_prod_exists_lem w a)]
  field_simp

theorem artin_galois_lt_lem_294 (w : Valuation F Γ) {a : Fin 4 → F} (hs : CoreArithmeticOneNs D a) : 0 < submoduleDef_184 D w a :=
  lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.core_arithmetic_exists_lem_1016 0 1 (by decide)))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) (Finset.mem_univ (0, 1)))

theorem artin_galois_le_lem_1986 (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ submoduleDef_184 D w a :=
  Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem artin_galois_eq_zero_lem_404 (a : Fin 4 → F) (i : Fin 4) : mvpoly_poly_coeff_ne_zero_lem D a i i = 0 := by
  simp only [mvpoly_poly_coeff_ne_zero_lem]; ring

theorem artin_galois_eq_lem_4534 (a : Fin 4 → F) (i j : Fin 4) : mvpoly_poly_coeff_ne_zero_lem D a j i = -mvpoly_poly_coeff_ne_zero_lem D a i j := by
  simp only [mvpoly_poly_coeff_ne_zero_lem]; ring

theorem wittSubspaceDef_430 (a : Fin 4 → F) (i j k : Fin 4) :
    a k * mvpoly_poly_coeff_ne_zero_lem D a i j = a i * mvpoly_poly_coeff_ne_zero_lem D a k j - a j * mvpoly_poly_coeff_ne_zero_lem D a k i := by
  simp only [mvpoly_poly_coeff_ne_zero_lem]; ring

theorem artin_galois_eq_lem_3052 (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) (i j k l : Fin 4) :
    primeDef_224 D a k l - primeDef_224 D a i j = primeDef_224 D a j l - primeDef_224 D a i k := by
  unfold primeDef_224 mvpoly_poly_coeff_ne_zero_lem
  have := h i; have := h j; have := h k; have := h l
  field_simp
  ring

theorem artin_galois_eq_lem_2570 [CharZero F] {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h := congrArg D he
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat] at h
  have h_dvd_hyp_98 : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h_dvd_hyp_98
  linear_combination h

theorem artin_galois_eq_lem_3740 {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 2 ^ 7 * b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 - b 0 ^ 7 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 = artinGaloisDef_44 b * mvpoly_poly_coeff_ne_zero_lem D b 1 3 := by
  unfold artinGaloisDef_44 mvpoly_poly_coeff_ne_zero_lem
  linear_combination (-(b 1 * D (b 3))) * he + (b 1 * b 3) * hD

theorem artin_galois_eq_lem_7932 {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 3 ^ 7 * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 - b 1 ^ 7 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 = artinGaloisDef_44 b * mvpoly_poly_coeff_ne_zero_lem D b 0 2 := by
  unfold artinGaloisDef_44 mvpoly_poly_coeff_ne_zero_lem
  linear_combination (-(b 0 * D (b 2))) * he + (b 0 * b 2) * hD

end ArtinGaloisNs800

namespace ArtinGaloisNs800

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem artin_galois_iff_lem_190 {x m T N : Γ} (hN : 0 < N) : x / N ^ 2 < m / N * (T / N ^ 2) ↔ N * x < m * T := by
  rw [div_mul_div_comm, div_lt_div_iff₀ (pow_pos hN 2) (mul_pos hN (pow_pos hN 2))]
  rw [show x * (N * N ^ 2) = (N * x) * N ^ 2 by ac_rfl]
  exact mul_lt_mul_iff_of_pos_right (pow_pos hN 2)

theorem artin_galois_eq_lem_5864 (w : Valuation F Γ) {x y : F} {N : Γ} (hmax : max (w x) (w y) = N)
    (h : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hmax ▸ le_max_left _ _
  have hy : w y ≤ N := hmax ▸ le_max_right _ _
  rcases max_choice (w x) (w y) with e | e
  · have h_step_hyp_16150 : w x = N := e ▸ hmax
    refine ⟨h_step_hyp_16150, ?_⟩
    by_contra coeff_ne_zero_of_val_lem
    have hlt : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, h_step_hyp_16150]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hy coeff_ne_zero_of_val_lem) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w hlt, map_pow, h_step_hyp_16150] at h
    exact lt_irrefl _ h
  · have h_le_hyp_5110 : w y = N := e ▸ hmax
    refine ⟨?_, h_le_hyp_5110⟩
    by_contra coeff_ne_zero_of_val_lem
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, h_le_hyp_5110]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hx coeff_ne_zero_of_val_lem) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w hlt, map_pow, h_le_hyp_5110] at h
    exact lt_irrefl _ h

theorem artin_galois_eq_lem_1660 (w : Valuation F Γ) (a : Fin 4 → F) : norm_le_lem w (core_arithmetic_prop_lem_170 a) = norm_le_lem w a := by
  rw [core_arithmetic_iff_lem_402, core_arithmetic_iff_lem_402, max_comm]
  rfl

theorem combinatorics_graph_lt_lem_516 (a : Fin 4 → F) : core_arithmetic_prop_lem_170 a = fun i => a (i + 2) := by
  funext i
  rcases abs_sum_ne_zero_lem_16 i with rfl | rfl | rfl | rfl <;> rfl

theorem artin_galois_eq_lem_6872 (w : Valuation F Γ) (a : Fin 4 → F) : submoduleDef_184 D w (core_arithmetic_prop_lem_170 a) = submoduleDef_184 D w a := by
  have e : ∀ i : Fin 4, i + 2 + 2 = i := by decide
  unfold submoduleDef_184
  rw [combinatorics_graph_lt_lem_516]
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · apply Finset.sup_le
    intro q _
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D (fun i => a (i + 2)) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
    have h2 : mvpoly_poly_coeff_ne_zero_lem D (fun i => a (i + 2)) (q.1 + 2) (q.2 + 2) = mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2 := by
      simp only [mvpoly_poly_coeff_ne_zero_lem, e]
    rw [h2] at this
    exact this

theorem det_eq_lem_278 [CharZero F] (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F}
    (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (coeff_ne_zero_of_val_lem : ∀ i, b i ≠ 0) (hT : 0 < submoduleDef_184 D w b)
    (hR : CombinatoricsGraphNs72 D w δ b) :
    log_sum_prod_exists_lem w b * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) < prod_eq_lem_6 w b * submoduleDef_184 D w b ∧ prod_eq_lem_6 w b * w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) < log_sum_prod_exists_lem w b * submoduleDef_184 D w b ∧
    w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) < submoduleDef_184 D w b ∧ w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) < submoduleDef_184 D w b := by
  have hx : ∀ i, 0 < w (b i) := fun i => (Valuation.pos_iff w).mpr (coeff_ne_zero_of_val_lem i)
  have hm1 : 0 < prod_eq_lem_6 w b := lt_of_lt_of_le (hx 0) (le_max_left _ _)
  have hNe : norm_le_lem w b = max (prod_eq_lem_6 w b) (log_sum_prod_exists_lem w b) := core_arithmetic_iff_lem_402 w b
  have hN : 0 < norm_le_lem w b := by rw [hNe]; exact lt_of_lt_of_le hm1 (le_max_left _ _)
  have h_zmod_mem_hyp : prod_eq_lem_6 w b ≤ norm_le_lem w b := hNe ▸ le_max_left _ _
  have h_le_hyp_4962 : log_sum_prod_exists_lem w b ≤ norm_le_lem w b := hNe ▸ le_max_right _ _
  unfold CombinatoricsGraphNs72 at hR
  split_ifs at hR with hem
  · have h_step_hyp_8160 : prod_eq_lem_6 w b < norm_le_lem w b := by
      have h := hem
      unfold IsCoreArithmeticEqPred at h
      rw [div_lt_iff₀ hN, one_mul] at h
      exact h
    have h1 : norm_le_lem w b * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) < prod_eq_lem_6 w b * submoduleDef_184 D w b := by
      have h := hR.1
      unfold suppCoeffSumDef_2 IsCoreArithmeticEqPred tensor_liouville_eq_lem at h
      exact (artin_galois_iff_lem_190 hN).mp h
    have matrix_linear_eq_zero_lem_508 : log_sum_prod_exists_lem w b = norm_le_lem w b := by
      rcases lt_max_iff.mp (hNe ▸ h_step_hyp_8160) with h | h
      · exact absurd h (lt_irrefl _)
      · rw [hNe, max_eq_right h.le]
    have PolynomialRingsNs244 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) < submoduleDef_184 D w b :=
      (mul_lt_mul_iff_of_pos_left hN).mp (h1.trans_le (mul_le_mul' h_zmod_mem_hyp le_rfl))
    have hbe : w (artinGaloisDef_44 b) ≤ prod_eq_lem_6 w b ^ 8 := by
      unfold artinGaloisDef_44
      refine (w.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_pow]
      · exact pow_le_pow_left' (le_max_left _ _) 8
      · exact pow_le_pow_left' (le_max_right _ _) 8
    have h_eq_hyp_6716 : prod_eq_lem_6 w b ^ 8 < norm_le_lem w b ^ 8 := pow_lt_pow_left₀ h_step_hyp_8160 zero_le (by norm_num)
    have h_exists_hyp_8 := artin_galois_eq_lem_5864 w (x := b 2) (y := b 3) (N := norm_le_lem w b) matrix_linear_eq_zero_lem_508 (by
      rw [show b 2 ^ 8 - b 3 ^ 8 = artinGaloisDef_44 b by unfold artinGaloisDef_44; linear_combination -he]
      exact hbe.trans_lt h_eq_hyp_6716)
    have hD := artin_galois_eq_lem_2570 (D := D) he
    have hB : norm_le_lem w b ^ 7 * (prod_eq_lem_6 w b * w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) ≤ prod_eq_lem_6 w b ^ 8 * submoduleDef_184 D w b := by
      have polynomial_rings_eq_of_mvpoly_poly_lem_560 : prod_eq_lem_6 w b ^ 7 * (norm_le_lem w b * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) < prod_eq_lem_6 w b ^ 8 * submoduleDef_184 D w b := by
        rw [show prod_eq_lem_6 w b ^ 8 * submoduleDef_184 D w b = prod_eq_lem_6 w b ^ 7 * (prod_eq_lem_6 w b * submoduleDef_184 D w b) by
          rw [pow_succ, mul_assoc]]
        exact mul_lt_mul_of_pos_left h1 (pow_pos hm1 7)
      by_cases hk : w (b 0) ≤ w (b 1)
      · have hx1 : w (b 1) = prod_eq_lem_6 w b := (max_eq_right hk).symm
        have e := artin_galois_eq_lem_3740 he hD
        have core_arithmetic_eq_lem_15176 := w.map_add (b 0 ^ 7 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1) (artinGaloisDef_44 b * mvpoly_poly_coeff_ne_zero_lem D b 1 3)
        rw [← eq_add_of_sub_eq' e] at core_arithmetic_eq_lem_15176
        simp only [map_mul, map_pow, h_exists_hyp_8.1, h_exists_hyp_8.2, hx1] at core_arithmetic_eq_lem_15176
        rw [show norm_le_lem w b ^ 7 * (prod_eq_lem_6 w b * w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) =
          norm_le_lem w b ^ 7 * prod_eq_lem_6 w b * w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) from (mul_assoc _ _ _).symm]
        refine core_arithmetic_eq_lem_15176.trans (max_le ?_ ?_)
        · refine le_trans ?_ polynomial_rings_eq_of_mvpoly_poly_lem_560.le
          rw [show prod_eq_lem_6 w b ^ 7 * (norm_le_lem w b * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) =
            prod_eq_lem_6 w b ^ 7 * norm_le_lem w b * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) from (mul_assoc _ _ _).symm]
          exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' (le_max_left _ _) 7) le_rfl) le_rfl
        · exact mul_le_mul' hbe (artin_galois_le_lem_1986 w b 1 3)
      · have hx0 : w (b 0) = prod_eq_lem_6 w b := (max_eq_left (le_of_not_ge hk)).symm
        have e := artin_galois_eq_lem_7932 he hD
        have core_arithmetic_eq_lem_15176 := w.map_add (b 1 ^ 7 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 0 1) (artinGaloisDef_44 b * mvpoly_poly_coeff_ne_zero_lem D b 0 2)
        rw [← eq_add_of_sub_eq' e] at core_arithmetic_eq_lem_15176
        simp only [map_mul, map_pow, h_exists_hyp_8.1, h_exists_hyp_8.2, hx0] at core_arithmetic_eq_lem_15176
        rw [show norm_le_lem w b ^ 7 * (prod_eq_lem_6 w b * w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) =
          norm_le_lem w b ^ 7 * prod_eq_lem_6 w b * w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) from (mul_assoc _ _ _).symm]
        refine core_arithmetic_eq_lem_15176.trans (max_le ?_ ?_)
        · refine le_trans ?_ polynomial_rings_eq_of_mvpoly_poly_lem_560.le
          rw [show prod_eq_lem_6 w b ^ 7 * (norm_le_lem w b * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) =
            prod_eq_lem_6 w b ^ 7 * norm_le_lem w b * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) from (mul_assoc _ _ _).symm]
          exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' (le_max_right _ _) 7) le_rfl) le_rfl
        · exact mul_le_mul' hbe (artin_galois_le_lem_1986 w b 0 2)
    have val_fld_5110 : 0 < norm_le_lem w b ^ 7 := pow_pos hN 7
    have h_le_hyp_5024 : prod_eq_lem_6 w b ^ 7 < norm_le_lem w b ^ 7 := pow_lt_pow_left₀ h_step_hyp_8160 zero_le (by norm_num)
    have BinaryPolynomial : w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) < submoduleDef_184 D w b := by
      have h2 : norm_le_lem w b ^ 7 * (prod_eq_lem_6 w b * w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) < norm_le_lem w b ^ 7 * (prod_eq_lem_6 w b * submoduleDef_184 D w b) := by
        refine hB.trans_lt ?_
        rw [show prod_eq_lem_6 w b ^ 8 * submoduleDef_184 D w b = prod_eq_lem_6 w b ^ 7 * (prod_eq_lem_6 w b * submoduleDef_184 D w b) by
          rw [pow_succ, mul_assoc]]
        exact mul_lt_mul_of_pos_right h_le_hyp_5024 (mul_pos hm1 hT)
      exact (mul_lt_mul_iff_of_pos_left hm1).mp ((mul_lt_mul_iff_of_pos_left val_fld_5110).mp h2)
    have A2 : prod_eq_lem_6 w b * w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) < log_sum_prod_exists_lem w b * submoduleDef_184 D w b := by
      rw [matrix_linear_eq_zero_lem_508]
      have h2 : norm_le_lem w b ^ 7 * (prod_eq_lem_6 w b * w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) < norm_le_lem w b ^ 7 * (norm_le_lem w b * submoduleDef_184 D w b) := by
        refine hB.trans_lt ?_
        rw [show norm_le_lem w b ^ 7 * (norm_le_lem w b * submoduleDef_184 D w b) = norm_le_lem w b ^ 8 * submoduleDef_184 D w b by
          rw [pow_succ (norm_le_lem w b) 7, mul_assoc]]
        exact mul_lt_mul_of_pos_right h_eq_hyp_6716 hT
      exact (mul_lt_mul_iff_of_pos_left val_fld_5110).mp h2
    exact ⟨by rw [matrix_linear_eq_zero_lem_508]; exact h1, A2, PolynomialRingsNs244, BinaryPolynomial⟩
  · have h_step_hyp_21722 : prod_eq_lem_6 w b = norm_le_lem w b := by
      refine le_antisymm h_zmod_mem_hyp ?_
      have h := not_lt.mp hem
      unfold IsCoreArithmeticEqPred at h
      rw [le_div_iff₀ hN, one_mul] at h
      exact h
    have h_step_hyp_55684 : log_sum_prod_exists_lem w b = norm_le_lem w b := by
      have h := hR.1
      unfold IsCoreArithmeticEqPred at h
      rw [artin_galois_eq_lem_1660] at h
      exact (div_eq_one_iff_eq hN.ne').mp h
    have hnn : max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) < submoduleDef_184 D w b := by
      have h := hR.2.2.1
      unfold polynomial_rings_eq_lem_2 tensor_liouville_eq_lem at h
      exact (div_lt_div_iff_of_pos_right (pow_pos hN 2)).mp h
    have PolynomialRingsNs244 := lt_of_le_of_lt (le_max_left _ _) hnn
    have BinaryPolynomial := lt_of_le_of_lt (le_max_right _ _) hnn
    rw [h_step_hyp_21722, h_step_hyp_55684]
    exact ⟨mul_lt_mul_of_pos_left PolynomialRingsNs244 hN, mul_lt_mul_of_pos_left BinaryPolynomial hN, PolynomialRingsNs244, BinaryPolynomial⟩

theorem combinatoricsGraphDef_342 [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} (hs : CoreArithmeticOneNs D a)
    (s : Bool) (hR : CombinatoricsGraphNs72 D w δ (fourCycleEndpoints s a)) :
    log_sum_prod_exists_lem w a * w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) < prod_eq_lem_6 w a * submoduleDef_184 D w a ∧ prod_eq_lem_6 w a * w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) < log_sum_prod_exists_lem w a * submoduleDef_184 D w a ∧
    w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) < submoduleDef_184 D w a ∧ w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) < submoduleDef_184 D w a := by
  cases s
  · exact det_eq_lem_278 w δ hs.eq hs.ne (artin_galois_lt_lem_294 w hs) hR
  · have he : core_arithmetic_prop_lem_170 a 0 ^ 8 + core_arithmetic_prop_lem_170 a 3 ^ 8 = core_arithmetic_prop_lem_170 a 1 ^ 8 + core_arithmetic_prop_lem_170 a 2 ^ 8 := by
      show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
      linear_combination -hs.eq
    have coeff_ne_zero_of_val_lem : ∀ i, core_arithmetic_prop_lem_170 a i ≠ 0 := by
      intro i
      rcases abs_sum_ne_zero_lem_16 i with rfl | rfl | rfl | rfl <;> exact hs.ne _
    have hT : 0 < submoduleDef_184 D w (core_arithmetic_prop_lem_170 a) := by rw [artin_galois_eq_lem_6872]; exact artin_galois_lt_lem_294 w hs
    have h := det_eq_lem_278 w δ he coeff_ne_zero_of_val_lem hT hR
    rw [artin_galois_eq_lem_6872] at h
    exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

end ArtinGaloisNs800

namespace ArtinGaloisNs800

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem artin_galois_le_lem_1270 (w : Valuation F Γ) (a : Fin 4 → F) {i : Fin 4} (hi : i = 0 ∨ i = 1) :
    w (a i) ≤ prod_eq_lem_6 w a := by
  rcases hi with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem artin_galois_le_lem_3032 (w : Valuation F Γ) (a : Fin 4 → F) {i : Fin 4} (hi : i = 2 ∨ i = 3) :
    w (a i) ≤ log_sum_prod_exists_lem w a := by
  rcases hi with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem artin_galois_eq_lem_5794 (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    w (mvpoly_poly_coeff_ne_zero_lem D a j i) = w (mvpoly_poly_coeff_ne_zero_lem D a i j) := by
  rw [artin_galois_eq_lem_4534 a i j, Valuation.map_neg]

theorem artin_galois_eq_lem_724 (w : Valuation F Γ) {a : Fin 4 → F} (coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0) (hT : 0 < submoduleDef_184 D w a)
    (A1 : log_sum_prod_exists_lem w a * w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) < prod_eq_lem_6 w a * submoduleDef_184 D w a)
    (A2 : prod_eq_lem_6 w a * w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) < log_sum_prod_exists_lem w a * submoduleDef_184 D w a)
    (PolynomialRingsNs244 : w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) < submoduleDef_184 D w a) (BinaryPolynomial : w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) < submoduleDef_184 D w a)
    (k l : Fin 4) (hk : k = 0 ∨ k = 1) (hl : l = 2 ∨ l = 3) (hxk : w (a k) = prod_eq_lem_6 w a)
    (hxl : w (a l) = log_sum_prod_exists_lem w a) : submoduleDef_184 D w a = w (mvpoly_poly_coeff_ne_zero_lem D a k l) := by
  have hm1 : 0 < prod_eq_lem_6 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (coeff_ne_zero_of_val_lem 0)) (le_max_left _ _)
  have matrix_linear_eq_zero_lem_508 : 0 < log_sum_prod_exists_lem w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (coeff_ne_zero_of_val_lem 2)) (le_max_left _ _)
  have hp1 : ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) →
      w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) := by
    rintro i j (rfl | rfl) (rfl | rfl)
    · simp [artin_galois_eq_zero_lem_404]
    · exact le_rfl
    · rw [artin_galois_eq_lem_5794 w a 0 1]
    · simp [artin_galois_eq_zero_lem_404]
  have hp2 : ∀ i j : Fin 4, (i = 2 ∨ i = 3) → (j = 2 ∨ j = 3) →
      w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) := by
    rintro i j (rfl | rfl) (rfl | rfl)
    · simp [artin_galois_eq_zero_lem_404]
    · exact le_rfl
    · rw [artin_galois_eq_lem_5794 w a 2 3]
    · simp [artin_galois_eq_zero_lem_404]
  have hc : ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
      w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ w (mvpoly_poly_coeff_ne_zero_lem D a k l) ∨ w (mvpoly_poly_coeff_ne_zero_lem D a i j) < submoduleDef_184 D w a := by
    intro i j hi hj
    have s1 : prod_eq_lem_6 w a * w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ prod_eq_lem_6 w a * w (mvpoly_poly_coeff_ne_zero_lem D a k j) ∨
        prod_eq_lem_6 w a * w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ log_sum_prod_exists_lem w a * w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) := by
      have core_arithmetic_eq_lem_15176 := w.map_sub (a i * mvpoly_poly_coeff_ne_zero_lem D a k j) (a j * mvpoly_poly_coeff_ne_zero_lem D a k i)
      rw [← wittSubspaceDef_430 a i j k, map_mul, map_mul, map_mul, hxk] at core_arithmetic_eq_lem_15176
      rcases le_max_iff.mp core_arithmetic_eq_lem_15176 with h | h
      · exact Or.inl (h.trans (mul_le_mul' (artin_galois_le_lem_1270 w a hi) le_rfl))
      · exact Or.inr (h.trans (mul_le_mul' (artin_galois_le_lem_3032 w a hj) (hp1 k i hk hi)))
    have s2 : log_sum_prod_exists_lem w a * w (mvpoly_poly_coeff_ne_zero_lem D a k j) ≤ prod_eq_lem_6 w a * w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) ∨
        log_sum_prod_exists_lem w a * w (mvpoly_poly_coeff_ne_zero_lem D a k j) ≤ log_sum_prod_exists_lem w a * w (mvpoly_poly_coeff_ne_zero_lem D a k l) := by
      have core_arithmetic_eq_lem_15176 := w.map_sub (a k * mvpoly_poly_coeff_ne_zero_lem D a l j) (a j * mvpoly_poly_coeff_ne_zero_lem D a l k)
      rw [← wittSubspaceDef_430 a k j l, map_mul, map_mul, map_mul, hxl, hxk] at core_arithmetic_eq_lem_15176
      rcases le_max_iff.mp core_arithmetic_eq_lem_15176 with h | h
      · exact Or.inl (h.trans (mul_le_mul' le_rfl (hp2 l j hl hj)))
      · refine Or.inr (h.trans (mul_le_mul' (artin_galois_le_lem_3032 w a hj) ?_))
        rw [artin_galois_eq_lem_5794 w a k l]
    rcases s1 with s1 | s1
    · rcases s2 with s2 | s2
      · right
        have h3 : w (mvpoly_poly_coeff_ne_zero_lem D a k j) < submoduleDef_184 D w a :=
          (mul_lt_mul_iff_of_pos_left matrix_linear_eq_zero_lem_508).mp (s2.trans_lt A2)
        exact (mul_lt_mul_iff_of_pos_left hm1).mp
          (s1.trans_lt (mul_lt_mul_of_pos_left h3 hm1))
      · left
        have h3 : w (mvpoly_poly_coeff_ne_zero_lem D a k j) ≤ w (mvpoly_poly_coeff_ne_zero_lem D a k l) := le_of_mul_le_mul_left s2 matrix_linear_eq_zero_lem_508
        exact le_of_mul_le_mul_left (s1.trans (mul_le_mul' le_rfl h3)) hm1
    · right
      exact (mul_lt_mul_iff_of_pos_left hm1).mp (s1.trans_lt A1)
  have hc' : ∀ i j : Fin 4, (j = 0 ∨ j = 1) → (i = 2 ∨ i = 3) →
      w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ w (mvpoly_poly_coeff_ne_zero_lem D a k l) ∨ w (mvpoly_poly_coeff_ne_zero_lem D a i j) < submoduleDef_184 D w a := by
    intro i j hj hi
    rw [artin_galois_eq_lem_5794 w a j i]
    exact hc j i hj hi
  have core_arithmetic_eq_lem_7230 : ∀ i j : Fin 4, w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ w (mvpoly_poly_coeff_ne_zero_lem D a k l) ∨ w (mvpoly_poly_coeff_ne_zero_lem D a i j) < submoduleDef_184 D w a := by
    intro i j
    rcases abs_sum_ne_zero_lem_16 i with rfl | rfl | rfl | rfl <;> rcases abs_sum_ne_zero_lem_16 j with rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl (by rw [artin_galois_eq_zero_lem_404, map_zero]; exact zero_le)
      | exact Or.inr PolynomialRingsNs244
      | exact Or.inr (by rw [artin_galois_eq_lem_5794 w a 0 1]; exact PolynomialRingsNs244)
      | exact Or.inr BinaryPolynomial
      | exact Or.inr (by rw [artin_galois_eq_lem_5794 w a 2 3]; exact BinaryPolynomial)
      | exact hc _ _ (by decide) (by decide)
      | exact hc' _ _ (by decide) (by decide)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
  have hq' : submoduleDef_184 D w a = w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) := hq
  refine le_antisymm ?_ (artin_galois_le_lem_1986 w a k l)
  rcases core_arithmetic_eq_lem_7230 q.1 q.2 with h | h
  · rw [hq']; exact h
  · rw [← hq'] at h; exact absurd h (lt_irrefl _)

theorem artin_galois_eq_lem_4260 (w : Valuation F Γ) {a : Fin 4 → F} (hs : CoreArithmeticOneNs D a)
    (A1 : log_sum_prod_exists_lem w a * w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) < prod_eq_lem_6 w a * submoduleDef_184 D w a)
    (A2 : prod_eq_lem_6 w a * w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) < log_sum_prod_exists_lem w a * submoduleDef_184 D w a)
    (PolynomialRingsNs244 : w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) < submoduleDef_184 D w a) (BinaryPolynomial : w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) < submoduleDef_184 D w a)
    (k l : Fin 4) (hk : k = 0 ∨ k = 1) (hl : l = 2 ∨ l = 3) (hxk : w (a k) = prod_eq_lem_6 w a)
    (hxl : w (a l) = log_sum_prod_exists_lem w a) : sumDef_20 D w a = w (primeDef_224 D a k l) := by
  rw [matrix_eq_lem_378 w a hs.ne, primeDef_224, Valuation.map_div, map_mul, hxk, hxl,
    artin_galois_eq_lem_724 w hs.ne (artin_galois_lt_lem_294 w hs) A1 A2 PolynomialRingsNs244 BinaryPolynomial k l hk hl hxk hxl]

def IsCoreArithmeticLePred110 (w : Valuation F Γ) (a : Fin 4 → F) : Fin 4 := if w (a 0) ≤ w (a 1) then 1 else 0

def matrix_linear_eq_lem_6526 (w : Valuation F Γ) (a : Fin 4 → F) : Fin 4 := if w (a 2) ≤ w (a 3) then 3 else 2

theorem artin_galois_eq_zero_lem_782 (w : Valuation F Γ) (a : Fin 4 → F) :
    (IsCoreArithmeticLePred110 w a = 0 ∨ IsCoreArithmeticLePred110 w a = 1) ∧ w (a (IsCoreArithmeticLePred110 w a)) = prod_eq_lem_6 w a := by
  unfold IsCoreArithmeticLePred110 prod_eq_lem_6
  split_ifs with h
  · exact ⟨Or.inr rfl, (max_eq_right h).symm⟩
  · exact ⟨Or.inl rfl, (max_eq_left (le_of_not_ge h)).symm⟩

theorem artin_galois_eq_lem_10148 (w : Valuation F Γ) (a : Fin 4 → F) :
    (matrix_linear_eq_lem_6526 w a = 2 ∨ matrix_linear_eq_lem_6526 w a = 3) ∧ w (a (matrix_linear_eq_lem_6526 w a)) = log_sum_prod_exists_lem w a := by
  unfold matrix_linear_eq_lem_6526 log_sum_prod_exists_lem
  split_ifs with h
  · exact ⟨Or.inr rfl, (max_eq_right h).symm⟩
  · exact ⟨Or.inl rfl, (max_eq_left (le_of_not_ge h)).symm⟩

theorem artin_galois_ne_zero_lem_528 {a : Fin 4 → F} (hs : CoreArithmeticOneNs D a) {k l : Fin 4} (hk : k = 0 ∨ k = 1)
    (hl : l = 2 ∨ l = 3) : primeDef_224 D a k l ≠ 0 := by
  have artin_galois_exists_lem_838 : k ≠ l := by
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> decide
  exact div_ne_zero (hs.core_arithmetic_exists_lem_1016 k l artin_galois_exists_lem_838) (mul_ne_zero (hs.ne k) (hs.ne l))

theorem artin_galois_prop_lem_1508 (w : Valuation F Γ) {a : Fin 4 → F} (hs : CoreArithmeticOneNs D a)
    (A1 : log_sum_prod_exists_lem w a * w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) < prod_eq_lem_6 w a * submoduleDef_184 D w a)
    (A2 : prod_eq_lem_6 w a * w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) < log_sum_prod_exists_lem w a * submoduleDef_184 D w a)
    (PolynomialRingsNs244 : w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) < submoduleDef_184 D w a) (BinaryPolynomial : w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) < submoduleDef_184 D w a)
    (linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_486 convexMeasureDef_642 : Fin 4) (core_arithmetic_exists_lem_758 : linear_recurrence_eq_lem_476 = 0 ∨ linear_recurrence_eq_lem_476 = 1) (schemes_curves_mem_lem_272 : linear_recurrence_eq_lem_486 = 0 ∨ linear_recurrence_eq_lem_486 = 1) (h_ne_zero_hyp_608 : convexMeasureDef_642 = 2 ∨ convexMeasureDef_642 = 3)
    (hx0 : w (a linear_recurrence_eq_lem_476) = prod_eq_lem_6 w a) (hx1 : w (a linear_recurrence_eq_lem_486) = prod_eq_lem_6 w a) (hxl : w (a convexMeasureDef_642) = log_sum_prod_exists_lem w a) :
    w (primeDef_224 D a linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_486) < w (primeDef_224 D a linear_recurrence_eq_lem_476 convexMeasureDef_642) := by
  have hpos : 0 < w (primeDef_224 D a linear_recurrence_eq_lem_476 convexMeasureDef_642) := (Valuation.pos_iff w).mpr (artin_galois_ne_zero_lem_528 hs core_arithmetic_exists_lem_758 h_ne_zero_hyp_608)
  have hm1 : 0 < prod_eq_lem_6 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 0)) (le_max_left _ _)
  have matrix_linear_eq_zero_lem_508 : 0 < log_sum_prod_exists_lem w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 2)) (le_max_left _ _)
  have hr : w (primeDef_224 D a linear_recurrence_eq_lem_476 convexMeasureDef_642) = submoduleDef_184 D w a / (prod_eq_lem_6 w a * log_sum_prod_exists_lem w a) := by
    rw [← artin_galois_eq_lem_4260 w hs A1 A2 PolynomialRingsNs244 BinaryPolynomial linear_recurrence_eq_lem_476 convexMeasureDef_642 core_arithmetic_exists_lem_758 h_ne_zero_hyp_608 hx0 hxl, matrix_eq_lem_378 w a hs.ne]
  have h_eq_hyp_1326 : w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) / (prod_eq_lem_6 w a * prod_eq_lem_6 w a) < submoduleDef_184 D w a / (prod_eq_lem_6 w a * log_sum_prod_exists_lem w a) := by
    rw [div_lt_div_iff₀ (mul_pos hm1 hm1) (mul_pos hm1 matrix_linear_eq_zero_lem_508)]
    have h := mul_lt_mul_of_pos_left A1 hm1
    calc w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) * (prod_eq_lem_6 w a * log_sum_prod_exists_lem w a) = prod_eq_lem_6 w a * (log_sum_prod_exists_lem w a * w (mvpoly_poly_coeff_ne_zero_lem D a 0 1)) := by ac_rfl
      _ < prod_eq_lem_6 w a * (prod_eq_lem_6 w a * submoduleDef_184 D w a) := h
      _ = submoduleDef_184 D w a * (prod_eq_lem_6 w a * prod_eq_lem_6 w a) := by ac_rfl
  rcases core_arithmetic_exists_lem_758 with rfl | rfl <;> rcases schemes_curves_mem_lem_272 with rfl | rfl
  · simp only [primeDef_224, artin_galois_eq_zero_lem_404, zero_div, map_zero]; exact hpos
  · rw [primeDef_224, Valuation.map_div, map_mul, hx0, hx1, hr]; exact h_eq_hyp_1326
  · rw [primeDef_224, Valuation.map_div, map_mul, hx0, hx1, hr, artin_galois_eq_lem_5794 w a 0 1]; exact h_eq_hyp_1326
  · simp only [primeDef_224, artin_galois_eq_zero_lem_404, zero_div, map_zero]; exact hpos

theorem artin_galois_prop_lem_2328 (w : Valuation F Γ) {a : Fin 4 → F} (hs : CoreArithmeticOneNs D a)
    (A1 : log_sum_prod_exists_lem w a * w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) < prod_eq_lem_6 w a * submoduleDef_184 D w a)
    (A2 : prod_eq_lem_6 w a * w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) < log_sum_prod_exists_lem w a * submoduleDef_184 D w a)
    (PolynomialRingsNs244 : w (mvpoly_poly_coeff_ne_zero_lem D a 0 1) < submoduleDef_184 D w a) (BinaryPolynomial : w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) < submoduleDef_184 D w a)
    (linear_recurrence_eq_lem_476 convexMeasureDef_642 l1 : Fin 4) (core_arithmetic_exists_lem_758 : linear_recurrence_eq_lem_476 = 0 ∨ linear_recurrence_eq_lem_476 = 1) (h_ne_zero_hyp_608 : convexMeasureDef_642 = 2 ∨ convexMeasureDef_642 = 3) (val_fld_1682 : l1 = 2 ∨ l1 = 3)
    (hx0 : w (a linear_recurrence_eq_lem_476) = prod_eq_lem_6 w a) (hy0 : w (a convexMeasureDef_642) = log_sum_prod_exists_lem w a) (hy1 : w (a l1) = log_sum_prod_exists_lem w a) :
    w (primeDef_224 D a convexMeasureDef_642 l1) < w (primeDef_224 D a linear_recurrence_eq_lem_476 convexMeasureDef_642) := by
  have hpos : 0 < w (primeDef_224 D a linear_recurrence_eq_lem_476 convexMeasureDef_642) := (Valuation.pos_iff w).mpr (artin_galois_ne_zero_lem_528 hs core_arithmetic_exists_lem_758 h_ne_zero_hyp_608)
  have hm1 : 0 < prod_eq_lem_6 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 0)) (le_max_left _ _)
  have matrix_linear_eq_zero_lem_508 : 0 < log_sum_prod_exists_lem w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 2)) (le_max_left _ _)
  have hr : w (primeDef_224 D a linear_recurrence_eq_lem_476 convexMeasureDef_642) = submoduleDef_184 D w a / (prod_eq_lem_6 w a * log_sum_prod_exists_lem w a) := by
    rw [← artin_galois_eq_lem_4260 w hs A1 A2 PolynomialRingsNs244 BinaryPolynomial linear_recurrence_eq_lem_476 convexMeasureDef_642 core_arithmetic_exists_lem_758 h_ne_zero_hyp_608 hx0 hy0, matrix_eq_lem_378 w a hs.ne]
  have h_eq_hyp_1326 : w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) / (log_sum_prod_exists_lem w a * log_sum_prod_exists_lem w a) < submoduleDef_184 D w a / (prod_eq_lem_6 w a * log_sum_prod_exists_lem w a) := by
    rw [div_lt_div_iff₀ (mul_pos matrix_linear_eq_zero_lem_508 matrix_linear_eq_zero_lem_508) (mul_pos hm1 matrix_linear_eq_zero_lem_508)]
    have h := mul_lt_mul_of_pos_left A2 matrix_linear_eq_zero_lem_508
    calc w (mvpoly_poly_coeff_ne_zero_lem D a 2 3) * (prod_eq_lem_6 w a * log_sum_prod_exists_lem w a) = log_sum_prod_exists_lem w a * (prod_eq_lem_6 w a * w (mvpoly_poly_coeff_ne_zero_lem D a 2 3)) := by ac_rfl
      _ < log_sum_prod_exists_lem w a * (log_sum_prod_exists_lem w a * submoduleDef_184 D w a) := h
      _ = submoduleDef_184 D w a * (log_sum_prod_exists_lem w a * log_sum_prod_exists_lem w a) := by ac_rfl
  rcases h_ne_zero_hyp_608 with rfl | rfl <;> rcases val_fld_1682 with rfl | rfl
  · simp only [primeDef_224, artin_galois_eq_zero_lem_404, zero_div, map_zero]; exact hpos
  · rw [primeDef_224, Valuation.map_div, map_mul, hy0, hy1, hr]; exact h_eq_hyp_1326
  · rw [primeDef_224, Valuation.map_div, map_mul, hy0, hy1, hr, artin_galois_eq_lem_5794 w a 2 3]; exact h_eq_hyp_1326
  · simp only [primeDef_224, artin_galois_eq_zero_lem_404, zero_div, map_zero]; exact hpos

end ArtinGaloisNs800

namespace ArtinGaloisNs800

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem artin_galois_eq_lem_3992 (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (d : S.Dir) :
    S.polynomial_rings_lt_lem_158 (a (IsCoreArithmeticLePred110 (S.w d) a)) = prod_eq_lem_6 S.polynomial_rings_lt_lem_158 a := by
  obtain ⟨hk, hxk⟩ := artin_galois_eq_zero_lem_782 S.polynomial_rings_lt_lem_158 a
  obtain ⟨hk', h_step_hyp_3318⟩ := artin_galois_eq_zero_lem_782 (S.w d) a
  refine le_antisymm (artin_galois_le_lem_1270 S.polynomial_rings_lt_lem_158 a hk') (not_lt.mp fun hlt => ?_)
  rw [← hxk] at hlt
  have h := norm_iff_lem_90 S hlt d
  rw [h_step_hyp_3318] at h
  exact absurd (artin_galois_le_lem_1270 (S.w d) a hk) (not_le.mpr h)

theorem artin_galois_eq_lem_10574 (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (d : S.Dir) :
    S.polynomial_rings_lt_lem_158 (a (matrix_linear_eq_lem_6526 (S.w d) a)) = log_sum_prod_exists_lem S.polynomial_rings_lt_lem_158 a := by
  obtain ⟨hl, hxl⟩ := artin_galois_eq_lem_10148 S.polynomial_rings_lt_lem_158 a
  obtain ⟨hl', h_step_hyp_4164⟩ := artin_galois_eq_lem_10148 (S.w d) a
  refine le_antisymm (artin_galois_le_lem_3032 S.polynomial_rings_lt_lem_158 a hl') (not_lt.mp fun hlt => ?_)
  rw [← hxl] at hlt
  have h := norm_iff_lem_90 S hlt d
  rw [h_step_hyp_4164] at h
  exact absurd (artin_galois_le_lem_3032 (S.w d) a hl) (not_le.mpr h)

end ArtinGaloisNs800

theorem ArtinGaloisNs800 : CoreArithmeticNs228 IsArtinGaloisLePred188 := by
  intro _ _ _ K F _ _ _ _ _ D S a z X _ hs hF hmax
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨_, _, ⟨⟨s, hR, _⟩, _⟩, _⟩ := hF
  obtain ⟨A1, A2, PolynomialRingsNs244, BinaryPolynomial⟩ := ArtinGaloisNs800.combinatoricsGraphDef_342 S.polynomial_rings_lt_lem_158 S.δ0 hs s hR
  obtain ⟨hk, hxk⟩ := ArtinGaloisNs800.artin_galois_eq_zero_lem_782 S.polynomial_rings_lt_lem_158 a
  obtain ⟨hl, hxl⟩ := ArtinGaloisNs800.artin_galois_eq_lem_10148 S.polynomial_rings_lt_lem_158 a
  have hg0 := ArtinGaloisNs800.artin_galois_ne_zero_lem_528 hs hk hl
  have hw0 : sumDef_20 D S.polynomial_rings_lt_lem_158 a =
      S.polynomial_rings_lt_lem_158 (ArtinGaloisNs800.primeDef_224 D a (ArtinGaloisNs800.IsCoreArithmeticLePred110 S.polynomial_rings_lt_lem_158 a) (ArtinGaloisNs800.matrix_linear_eq_lem_6526 S.polynomial_rings_lt_lem_158 a)) :=
    ArtinGaloisNs800.artin_galois_eq_lem_4260 S.polynomial_rings_lt_lem_158 hs A1 A2 PolynomialRingsNs244 BinaryPolynomial _ _ hk hl hxk hxl
  have h_eq_hyp_322 : ∀ d, S.w d (ArtinGaloisNs800.primeDef_224 D a (ArtinGaloisNs800.IsCoreArithmeticLePred110 S.polynomial_rings_lt_lem_158 a) (ArtinGaloisNs800.matrix_linear_eq_lem_6526 S.polynomial_rings_lt_lem_158 a)) ≤
      sumDef_20 D (S.w d) a := by
    intro d
    obtain ⟨hk', h_step_hyp_3318⟩ := ArtinGaloisNs800.artin_galois_eq_zero_lem_782 (S.w d) a
    obtain ⟨hl', h_step_hyp_4164⟩ := ArtinGaloisNs800.artin_galois_eq_lem_10148 (S.w d) a
    have hm1 : 0 < ArtinGaloisNs800.prod_eq_lem_6 (S.w d) a :=
      lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hs.ne 0)) (le_max_left _ _)
    have matrix_linear_eq_zero_lem_508 : 0 < ArtinGaloisNs800.log_sum_prod_exists_lem (S.w d) a :=
      lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hs.ne 2)) (le_max_left _ _)
    have h1 : S.w d (ArtinGaloisNs800.primeDef_224 D a (ArtinGaloisNs800.IsCoreArithmeticLePred110 (S.w d) a) (ArtinGaloisNs800.matrix_linear_eq_lem_6526 (S.w d) a)) ≤
        sumDef_20 D (S.w d) a := by
      rw [ArtinGaloisNs800.matrix_eq_lem_378 _ _ hs.ne, ArtinGaloisNs800.primeDef_224, Valuation.map_div, map_mul, h_step_hyp_3318, h_step_hyp_4164]
      exact (div_le_div_iff_of_pos_right (mul_pos hm1 matrix_linear_eq_zero_lem_508)).mpr (ArtinGaloisNs800.artin_galois_le_lem_1986 _ _ _ _)
    refine le_of_eq_of_le ?_ h1
    apply Valuation.map_eq_of_sub_lt
    rw [ArtinGaloisNs800.artin_galois_eq_lem_3052 a hs.ne]
    refine lt_of_le_of_lt ((S.w d).map_sub _ _) (max_lt ?_ ?_)
    · exact ArtinGaloisNs800.norm_iff_lem_90 S (ArtinGaloisNs800.artin_galois_prop_lem_2328 S.polynomial_rings_lt_lem_158 hs A1 A2 PolynomialRingsNs244 BinaryPolynomial _ _ _ hk' hl' hl
        (ArtinGaloisNs800.artin_galois_eq_lem_3992 S a d) (ArtinGaloisNs800.artin_galois_eq_lem_10574 S a d) hxl) d
    · exact ArtinGaloisNs800.norm_iff_lem_90 S (ArtinGaloisNs800.artin_galois_prop_lem_1508 S.polynomial_rings_lt_lem_158 hs A1 A2 PolynomialRingsNs244 BinaryPolynomial _ _ _ hk' hk hl'
        (ArtinGaloisNs800.artin_galois_eq_lem_3992 S a d) hxk (ArtinGaloisNs800.artin_galois_eq_lem_10574 S a d)) d
  have matrix_linear_eq_lem_1488 : ∀ d, IsPolynomialRingsIffPred48 (S.w d (ArtinGaloisNs800.primeDef_224 D a (ArtinGaloisNs800.IsCoreArithmeticLePred110 S.polynomial_rings_lt_lem_158 a)
      (ArtinGaloisNs800.matrix_linear_eq_lem_6526 S.polynomial_rings_lt_lem_158 a))) = 0 := by
    have hnn : ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (S.w d (ArtinGaloisNs800.primeDef_224 D a (ArtinGaloisNs800.IsCoreArithmeticLePred110 S.polynomial_rings_lt_lem_158 a)
        (ArtinGaloisNs800.matrix_linear_eq_lem_6526 S.polynomial_rings_lt_lem_158 a))) :=
      fun d => ArtinGaloisNs800.artin_galois_le_lem_1410 S hg0 d ((h_eq_hyp_322 d).trans ((hmax d).trans hw0.le))
    intro d
    exact ArtinGaloisNs800.artin_galois_eq_zero_of_abs_sum_lem _ (S.fin _) (S.sum _) hnn d
  have heq : ∀ d, S.w d (ArtinGaloisNs800.primeDef_224 D a (ArtinGaloisNs800.IsCoreArithmeticLePred110 S.polynomial_rings_lt_lem_158 a) (ArtinGaloisNs800.matrix_linear_eq_lem_6526 S.polynomial_rings_lt_lem_158 a)) =
      S.polynomial_rings_lt_lem_158 (ArtinGaloisNs800.primeDef_224 D a (ArtinGaloisNs800.IsCoreArithmeticLePred110 S.polynomial_rings_lt_lem_158 a) (ArtinGaloisNs800.matrix_linear_eq_lem_6526 S.polynomial_rings_lt_lem_158 a)) :=
    fun d => ArtinGaloisNs800.artin_galois_eq_lem_1002 S hg0 d (matrix_linear_eq_lem_1488 d)
  refine ⟨rfl, fun d => le_antisymm (hmax d) ?_, ?_⟩
  · rw [hw0, ← heq d]
    exact h_eq_hyp_322 d
  intro matrix_linear_le_lem_662 h23
  have mvpolyPolyDef_862 : ArtinGaloisNs800.IsCoreArithmeticLePred110 S.polynomial_rings_lt_lem_158 a = 1 := by
    unfold ArtinGaloisNs800.IsCoreArithmeticLePred110
    rw [if_pos matrix_linear_le_lem_662.le]
  have el : ArtinGaloisNs800.matrix_linear_eq_lem_6526 S.polynomial_rings_lt_lem_158 a = 3 := by
    unfold ArtinGaloisNs800.matrix_linear_eq_lem_6526
    rw [if_pos h23.le]
  rw [mvpolyPolyDef_862, el] at heq hg0
  obtain ⟨c, hc⟩ := S.scale (ArtinGaloisNs800.primeDef_224 D a 1 3)
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc
    exact hg0 ((Valuation.zero_iff _).mp hc)
  have h_step_hyp_8830 : S.polynomial_rings_lt_lem_158 (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hcd : ∀ d, S.w d (algebraMap K F c) = S.polynomial_rings_lt_lem_158 (algebraMap K F c) :=
    fun d => ArtinGaloisNs800.artin_galois_eq_lem_1002 S hc0 d (S.const d c)
  have hreg : ∀ d, S.w d (ArtinGaloisNs800.primeDef_224 D a 1 3 / algebraMap K F c) ≤ 1 := by
    intro d
    rw [Valuation.map_div, heq d, hcd d, hc, div_self h_step_hyp_8830]
  obtain ⟨c', hc'⟩ := S.regular _ hreg
  have h_step_hyp_26740 : S.polynomial_rings_lt_lem_158 (ArtinGaloisNs800.primeDef_224 D a 1 3 / algebraMap K F c) = 1 := by
    rw [Valuation.map_div, hc, div_self h_step_hyp_8830]
  have h_step_hyp_16896 : S.polynomial_rings_lt_lem_158 (algebraMap K F c') = 1 := by
    rw [← h_step_hyp_26740]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, h_step_hyp_26740]
    exact hc'
  refine ⟨-(c * c'), ?_⟩
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have e : lam D a - algebraMap K F (-(c * c')) =
      -(algebraMap K F c * (ArtinGaloisNs800.primeDef_224 D a 1 3 / algebraMap K F c - algebraMap K F c')) := by
    unfold lam ArtinGaloisNs800.primeDef_224
    rw [ArtinGaloisNs800.artin_galois_eq_lem_4534 a 1 3, map_neg, map_mul]
    field_simp
    ring
  rw [e]
  simp only [Valuation.map_neg, map_neg, map_mul, h_step_hyp_16896, mul_one]
  calc S.polynomial_rings_lt_lem_158 (algebraMap K F c) * S.polynomial_rings_lt_lem_158 (ArtinGaloisNs800.primeDef_224 D a 1 3 / algebraMap K F c -
        algebraMap K F c') < S.polynomial_rings_lt_lem_158 (algebraMap K F c) * 1 :=
        mul_lt_mul_of_pos_left hc' (zero_lt_iff.mpr h_step_hyp_8830)
    _ = S.polynomial_rings_lt_lem_158 (algebraMap K F c) := mul_one _

end Arithmetic2.ArtinGaloisNs1284
