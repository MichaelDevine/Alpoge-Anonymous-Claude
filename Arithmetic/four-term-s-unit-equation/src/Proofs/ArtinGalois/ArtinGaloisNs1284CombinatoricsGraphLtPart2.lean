import Proofs.ArtinGalois.ArtinGaloisNs1284AbsSumNe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1284

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 IntermediateField

namespace ArtinGaloisNs608


theorem combinatorics_graph_lt_lem_342 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 x = IsPolynomialRingsIffPred48 y) (h : x < y) : matrixLinearDef_900 x < matrixLinearDef_900 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at matrix_linear_eq_lem_1488 ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt] at h
  have h2 : (ofLex (Multiplicative.toAdd x')).2 = (ofLex (Multiplicative.toAdd y')).2 := by omega
  rcases Prod.Lex.lt_iff.mp h with h | ⟨_, h⟩
  · exact h
  · exact absurd h2 (ne_of_lt h)

theorem abs_eq_zero_lem_464 {x y : Γ} (hy : y ≠ 0) (h : matrixLinearDef_900 x < matrixLinearDef_900 y) (hx : x ≠ 0) : x < y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem combinatorics_graph_lt_lem_84 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) {x y : F} (h : S.polynomial_rings_lt_lem_158 x < S.polynomial_rings_lt_lem_158 y) (d : S.Dir) : S.w d x < S.w d y := by
  have hy0 : S.polynomial_rings_lt_lem_158 y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  have hy : y ≠ 0 := fun h' => hy0 (by simp [h'])
  have hdy : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  by_cases hx : x = 0
  · subst hx; simpa using zero_lt_iff.mpr hdy
  have hx0 : S.polynomial_rings_lt_lem_158 x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hl := combinatorics_graph_lt_lem_342 hx0 hy0 (by rw [S.prop_fld_810, S.prop_fld_810]) h
  rw [← S.size d x, ← S.size d y] at hl
  exact abs_eq_zero_lem_464 hdy hl ((Valuation.ne_zero_iff _).mpr hx)

theorem core_arithmetic_le_lem_884 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (e : S.Dir → Γ) (g : F) (k : ℕ)
    (hd : ∀ d, ∃ H, S.w d H * norm_le_lem (S.w d) a ^ k ≤ e d ∧ S.polynomial_rings_lt_lem_158 (g - H) < S.polynomial_rings_lt_lem_158 g) :
    ∀ d, S.w d g * norm_le_lem (S.w d) a ^ k ≤ e d := by
  intro d
  obtain ⟨H, hH, hc⟩ := hd d
  have h1 := combinatorics_graph_lt_lem_84 S hc d
  have h2 : S.w d g ≤ max (S.w d H) (S.w d (g - H)) := by
    simpa using Valuation.map_add (S.w d) H (g - H)
  rcases le_max_iff.mp h2 with h | h
  · exact le_trans (mul_le_mul_left h _) hH
  · exact absurd h (not_le.mpr h1)

theorem artin_galois_lt_lem_378 {b : Fin 4 → Γ} : Finset.univ.sup b = max (max (b 0) (b 1)) (max (b 2) (b 3)) := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by fin_cases i <;> simp
  · exact max_le (max_le (Finset.le_sup (Finset.mem_univ 0)) (Finset.le_sup (Finset.mem_univ 1)))
      (max_le (Finset.le_sup (Finset.mem_univ 2)) (Finset.le_sup (Finset.mem_univ 3)))

theorem artin_galois_eq_lem_9542 {F : Type} [Field F] (v : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) : v ζ = 1 := by
  have h : v ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 (by norm_num)))

theorem artin_galois_eq_lem_6190 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    norm_le_lem v (coreArithmeticDef_182 k c) = norm_le_lem v c := by
  fin_cases k <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170, norm_le_lem, artin_galois_lt_lem_378, max_comm, max_left_comm]

theorem artin_galois_eq_lem_6098 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hζ : v ζ = 1)
    (q : Fin 3 × Bool) : norm_le_lem v (complex_analytic_eq_lem_4 a ζ q) = norm_le_lem v a := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, norm_le_lem, artin_galois_lt_lem_378, hζ, max_comm, max_left_comm]

def artinGaloisDef_1026 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ)
    (δ : F → F) (c : Fin 4 → F) : F :=
  if v (c 0) = norm_le_lem v c then coreArithmeticDef_394 D δ c else if v (c 2) = norm_le_lem v c then coreArithmeticDef_1270 D δ c
  else coreArithmeticDef_1270 D δ ![c 0, c 2, c 1, c 3]

theorem artin_galois_eq_lem_4430 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) : derivDef_100 D v δ c = norm_le_lem v c * v (artinGaloisDef_1026 D v δ c) := by
  unfold derivDef_100 artinGaloisDef_1026; split_ifs <;> rfl

theorem artin_galois_exists_lem_974 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) : ∃ k, coreArithmeticDef_458 D v δ c = derivDef_100 D v δ (coreArithmeticDef_182 k c) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => derivDef_100 D v δ (coreArithmeticDef_182 k c))
  exact ⟨k, hk⟩


theorem artin_galois_le_lem_1154 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : matrixLinearDef_900 x = matrixLinearDef_900 y) (h : x ≤ y) :
    IsPolynomialRingsIffPred48 y ≤ IsPolynomialRingsIffPred48 x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · omega

theorem artin_galois_eq_lem_1206 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : matrixLinearDef_900 x = matrixLinearDef_900 y)
    (ho : IsPolynomialRingsIffPred48 x = IsPolynomialRingsIffPred48 y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : x' = y' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext hl (by omega)
  rw [h]

theorem artin_galois_le_lem_1220 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) (j : Fin 4) :
    v (a j) ≤ norm_le_lem v a :=
  Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ j)

theorem artin_galois_eq_lem_3486 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (e : S.Dir → Γ) (E : Γ) (g : F)
    (k : ℕ) (hk : 0 < k) (h_le_hyp_8370 : E < S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ k)
    (hle : ∀ d, e d ≤ S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ k)
    (sumDef_264 : ∀ d, S.w d g * norm_le_lem (S.w d) a ^ k ≤ max (e d) E)
    (i : Fin 4) (hi : S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a) (d : S.Dir) :
    S.w d (a i) = norm_le_lem (S.w d) a ∧ e d = S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ k := by
  have val_fld_4070 : S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ k ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h_le_hyp_8370)
  have hg : g ≠ 0 := by
    rintro rfl
    exact val_fld_4070 (by simp)
  have hgi : g * a i ^ k ≠ 0 := mul_ne_zero hg (pow_ne_zero _ (ha i))
  have hw0 : S.polynomial_rings_lt_lem_158 (g * a i ^ k) = S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ k := by rw [map_mul, map_pow, hi]
  have h_step_hyp_5232 : IsPolynomialRingsIffPred48 (S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ k) = 0 := by rw [← hw0]; exact S.prop_fld_810 _
  have hM : ∀ d, S.w d (g * a i ^ k) ≤ S.w d g * norm_le_lem (S.w d) a ^ k := by
    intro d
    rw [map_mul, map_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (artin_galois_le_lem_1220 _ a i) k) zero_le
  have hP : ∀ d, S.w d (g * a i ^ k) ≤ S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ k := fun d =>
    le_trans (hM d) (le_trans (sumDef_264 d) (max_le (hle d) h_le_hyp_8370.le))
  have hpos : ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (S.w d (g * a i ^ k)) := by
    intro d
    have h := artin_galois_le_lem_1154 ((Valuation.ne_zero_iff _).mpr hgi) val_fld_4070
      (by rw [S.size, hw0]) (hP d)
    rwa [h_step_hyp_5232] at h
  have witt_subspace_eq_zero_lem_174 : ∀ d, IsPolynomialRingsIffPred48 (S.w d (g * a i ^ k)) = 0 := by
    have hs := S.sum (g * a i ^ k)
    have hf := S.fin (g * a i ^ k)
    intro d
    by_contra coeff_ne_zero_of_val_lem
    rw [finsum_eq_sum _ hf] at hs
    have hmem : d ∈ hf.toFinset := by simpa using coeff_ne_zero_of_val_lem
    exact coeff_ne_zero_of_val_lem ((Finset.sum_eq_zero_iff_of_nonneg (fun d _ => hpos d)).mp hs d hmem)
  have hPN : S.w d (g * a i ^ k) = S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ k :=
    artin_galois_eq_lem_1206 ((Valuation.ne_zero_iff _).mpr hgi) val_fld_4070 (by rw [S.size, hw0])
      (by rw [witt_subspace_eq_zero_lem_174, h_step_hyp_5232])
  have hMN : S.w d g * norm_le_lem (S.w d) a ^ k = S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ k :=
    le_antisymm (le_trans (sumDef_264 d) (max_le (hle d) h_le_hyp_8370.le)) (hPN ▸ hM d)
  refine ⟨?_, ?_⟩
  · apply le_antisymm (artin_galois_le_lem_1220 _ a i)
    have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have h2 : S.w d g * S.w d (a i) ^ k = S.w d g * norm_le_lem (S.w d) a ^ k := by
      rw [← map_pow, ← map_mul, hPN, hMN]
    exact le_of_pow_le_pow_left₀ (Nat.pos_iff_ne_zero.mp hk) zero_le
      (mul_left_cancel₀ hgd h2).symm.le
  · apply le_antisymm (hle d)
    have h3 := sumDef_264 d
    rw [hMN] at h3
    rcases le_max_iff.mp h3 with h | h
    · exact h
    · exact absurd h (not_le.mpr h_le_hyp_8370)

theorem artin_galois_eq_lem_1654 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (e : S.Dir → Γ) (E : Γ) (g : F)
    (k : ℕ) (hk : 0 < k) (hE : IsPolynomialRingsIffPred48 E = 0) (h_le_hyp_8370 : E < S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ k)
    (hle : ∀ d, e d ≤ S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ k)
    (sumDef_264 : ∀ d, S.w d g * norm_le_lem (S.w d) a ^ k ≤ max (e d) E) :
    ¬ ConvexMeasureNs1152 S a ∧ ∀ d, e d = S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ k := by
  refine ⟨?_, fun d => ?_⟩
  · rintro ⟨i, j, hi, hj⟩
    obtain ⟨c, hc⟩ := S.regular (a j / a i) (fun d => by
      rw [map_div₀, (artin_galois_eq_lem_3486 S a ha e E g k hk h_le_hyp_8370 hle sumDef_264 i hi d).1]
      exact div_le_one_of_le₀ (artin_galois_le_lem_1220 _ a j) zero_le)
    exact hj c hc
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.polynomial_rings_lt_lem_158 (a i))
    exact (artin_galois_eq_lem_3486 S a ha e E g k hk h_le_hyp_8370 hle sumDef_264 i hi.symm d).2

theorem artin_galois_eq_lem_272 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (a : Fin 4 → F) (k : Fin 4) :
    polynomial_rings_eq_lem D δ' a k - polynomial_rings_eq_lem D δ a k = 4 * (
      (δ' (a (k.succAbove 0)) - δ (a (k.succAbove 0)) - φ * D (a (k.succAbove 0))) *
        mvpoly_poly_coeff_ne_zero_lem D a (k.succAbove 1) (k.succAbove 2) -
      (δ' (a (k.succAbove 1)) - δ (a (k.succAbove 1)) - φ * D (a (k.succAbove 1))) *
        mvpoly_poly_coeff_ne_zero_lem D a (k.succAbove 0) (k.succAbove 2) +
      (δ' (a (k.succAbove 2)) - δ (a (k.succAbove 2)) - φ * D (a (k.succAbove 2))) *
        mvpoly_poly_coeff_ne_zero_lem D a (k.succAbove 0) (k.succAbove 1)) := by
  simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  ring

theorem artin_galois_le_lem_2226 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    v (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ tensor_liouville_eq_lem D v a * norm_le_lem v a ^ 2 := by
  by_cases h0 : norm_le_lem v a = 0
  · have ha : ∀ l, a l = 0 := fun l => by
      have : v (a l) ≤ norm_le_lem v a := Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ l)
      rw [h0] at this
      exact (Valuation.zero_iff v).mp (le_antisymm this zero_le)
    simp [mvpoly_poly_coeff_ne_zero_lem, ha]
  · rw [tensor_liouville_eq_lem, div_mul_cancel₀ _ (pow_ne_zero _ h0)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (i, j))

theorem artin_galois_le_lem_2780 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (a : Fin 4 → F)
    (h : ∀ i, v (δ' (a i) - δ (a i) - φ * D (a i)) ≤ v 2 * v (a i)) (i j l : Fin 4) :
    v ((δ' (a i) - δ (a i) - φ * D (a i)) * mvpoly_poly_coeff_ne_zero_lem D a j l) ≤ v 2 * (tensor_liouville_eq_lem D v a * norm_le_lem v a ^ 3) := by
  rw [Valuation.map_mul]
  have hi : v (a i) ≤ norm_le_lem v a := Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ i)
  calc v (δ' (a i) - δ (a i) - φ * D (a i)) * v (mvpoly_poly_coeff_ne_zero_lem D a j l)
      ≤ (v 2 * norm_le_lem v a) * (tensor_liouville_eq_lem D v a * norm_le_lem v a ^ 2) :=
        mul_le_mul' (le_trans (h i) (mul_le_mul_right hi _)) (artin_galois_le_lem_2226 D v a j l)
    _ = v 2 * (tensor_liouville_eq_lem D v a * norm_le_lem v a ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem artin_galois_le_lem_422 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (a : Fin 4 → F)
    (h : ∀ i, v (δ' (a i) - δ (a i) - φ * D (a i)) ≤ v 2 * v (a i)) (k : Fin 4) :
    v (polynomial_rings_eq_lem D δ' a k - polynomial_rings_eq_lem D δ a k) ≤ v 8 * (tensor_liouville_eq_lem D v a * norm_le_lem v a ^ 3) := by
  rw [artin_galois_eq_lem_272 D δ δ' φ a k, Valuation.map_mul]
  have h_dvd_hyp_98 : v 8 = v 4 * v 2 := by rw [← Valuation.map_mul]; norm_num
  rw [h_dvd_hyp_98, mul_assoc (v 4)]
  refine mul_le_mul_right (α := Γ) ?_ _
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (artin_galois_le_lem_2780 D v δ δ' φ a h _ _ _))
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;>
    exact artin_galois_le_lem_2780 D v δ δ' φ a h _ _ _

theorem artin_galois_not_lem_50 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (v : Valuation F Γ) {a : Fin 4 → F} (hs : CoreArithmeticOneNs D a) (j : Fin 4)
    (h : ∀ i, i ≠ j → v (a i) < norm_le_lem v a) : False := by
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v (a i))
  have hN : norm_le_lem v a = v (a k) := hk
  have hkj : k = j := by
    by_contra coeff_ne_zero_of_val_lem
    exact lt_irrefl _ (hN ▸ h k coeff_ne_zero_of_val_lem)
  subst hkj
  have hp : ∀ i, i ≠ k → v (a i ^ 8) < v (a k ^ 8) := fun i hi => by
    rw [map_pow, map_pow, ← hN]
    exact pow_lt_pow_left₀ (h i hi) zero_le (by norm_num)
  have he := hs.eq
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination he
    have := v.map_sub_lt (v.map_add_lt (hp 1 (by decide)) (hp 2 (by decide))) (hp 3 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -he
    have := v.map_sub_lt (v.map_add_lt (hp 0 (by decide)) (hp 3 (by decide))) (hp 2 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -he
    have := v.map_sub_lt (v.map_add_lt (hp 0 (by decide)) (hp 3 (by decide))) (hp 1 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination he
    have := v.map_sub_lt (v.map_add_lt (hp 1 (by decide)) (hp 2 (by decide))) (hp 0 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this

theorem artin_galois_lt_lem_390 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : v ζ = 1) (hN : 0 < norm_le_lem v a) (q : Fin 3 × Bool) (hq : IsCoreArithmeticEqPred v (complex_analytic_eq_lem_4 a ζ q) < 1) :
    v (complex_analytic_eq_lem_4 a ζ q 0) < norm_le_lem v a ∧ v (complex_analytic_eq_lem_4 a ζ q 1) < norm_le_lem v a := by
  unfold IsCoreArithmeticEqPred at hq
  rw [artin_galois_eq_lem_6098 v a hζ q, div_lt_one₀ hN, max_lt_iff] at hq
  exact hq

theorem artin_galois_eq_lem_9204 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (q q' : Fin 3 × Bool) (hq : IsCoreArithmeticEqPred v (complex_analytic_eq_lem_4 a ζ q) < 1) (hq' : IsCoreArithmeticEqPred v (complex_analytic_eq_lem_4 a ζ q') < 1) : q = q' := by
  have hz := artin_galois_eq_lem_9542 v hζ
  have hN : 0 < norm_le_lem v a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (hs.ne 0)))
    (Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ 0))
  have h := artin_galois_lt_lem_390 v a hz hN q hq
  have h' := artin_galois_lt_lem_390 v a hz hN q' hq'
  have key := artin_galois_not_lem_50 v hs
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  fin_cases i <;> cases s <;> fin_cases i' <;> cases s' <;>
    simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, map_mul, hz] at h h' ⊢ <;>
    obtain ⟨h0, h1⟩ := h <;> obtain ⟨h2, h3⟩ := h' <;>
    first
    | (refine (key 0 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 1 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 2 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 3 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)

theorem artin_galois_prop_lem_2888 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem abs_le_lem_732 {F : Type} [Field F] (v : Valuation F Γ) (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact le_trans (Valuation.map_add _ _ _) (max_le ih (le_of_eq (map_one v)))

theorem artin_galois_eq_lem_8368 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 2 ^ 7 * a 1 * mvpoly_poly_coeff_ne_zero_lem D a 2 3 - a 0 ^ 7 * a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 1 = artinGaloisDef_44 a * mvpoly_poly_coeff_ne_zero_lem D a 1 3 := by
  have := artin_galois_prop_lem_2888 (K := K) (F := F)
  have hD := congrArg D h
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  have hD' : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    have h_dvd_hyp_98 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_dvd_hyp_98
    norm_num at hD
    linear_combination hD
  simp only [mvpoly_poly_coeff_ne_zero_lem, artinGaloisDef_44]
  linear_combination (-(a 1) * D (a 3)) * h + (a 1 * a 3) * hD'

theorem artin_galois_lt_lem_946 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) (x : F)
    (hx : v (x ^ 8 - 1) < 1) : v (x - 1) < 1 := by
  by_contra hy
  rw [not_lt] at hy
  have hpos : (0 : Γ) < v (x - 1) := lt_of_lt_of_le zero_lt_one hy
  have hk : ∀ (n k : ℕ), k ≤ 7 → v ((n : F) * (x - 1) ^ k) ≤ v (x - 1) ^ 7 := by
    intro n k hk
    rw [Valuation.map_mul, map_pow]
    calc v (n : F) * v (x - 1) ^ k ≤ 1 * v (x - 1) ^ k :=
          mul_le_mul_left (abs_le_lem_732 v n) _
      _ = v (x - 1) ^ k := one_mul _
      _ ≤ v (x - 1) ^ 7 := pow_le_pow_right₀ hy hk
  have hP : v ((4 : ℕ) * (x - 1) ^ 7 + (14 : ℕ) * (x - 1) ^ 6 + (28 : ℕ) * (x - 1) ^ 5 +
      (35 : ℕ) * (x - 1) ^ 4 + (28 : ℕ) * (x - 1) ^ 3 + (14 : ℕ) * (x - 1) ^ 2 +
      (4 : ℕ) * (x - 1) ^ 1) ≤ v (x - 1) ^ 7 := by
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    exact hk _ _ (by norm_num)
  have he : (x - 1) ^ 8 = (x ^ 8 - 1) - 2 * ((4 : ℕ) * (x - 1) ^ 7 + (14 : ℕ) * (x - 1) ^ 6 +
      (28 : ℕ) * (x - 1) ^ 5 + (35 : ℕ) * (x - 1) ^ 4 + (28 : ℕ) * (x - 1) ^ 3 +
      (14 : ℕ) * (x - 1) ^ 2 + (4 : ℕ) * (x - 1) ^ 1) := by
    push_cast; ring
  have h7 : v (x - 1) ^ 7 ≤ v (x - 1) ^ 8 := pow_le_pow_right₀ hy (by norm_num)
  have h1 : 1 ≤ v (x - 1) ^ 8 := one_le_pow₀ hy
  have hlt : v ((x - 1) ^ 8) < v (x - 1) ^ 8 := by
    rw [he]
    refine Valuation.map_sub_lt _ (lt_of_lt_of_le hx h1) ?_
    rw [Valuation.map_mul]
    calc v 2 * _ ≤ v 2 * v (x - 1) ^ 7 := mul_le_mul_right hP _
      _ < 1 * v (x - 1) ^ 7 := by
          apply mul_lt_mul_of_pos_right h2 (pow_pos hpos 7)
      _ = v (x - 1) ^ 7 := one_mul _
      _ ≤ v (x - 1) ^ 8 := h7
  rw [map_pow] at hlt
  exact lt_irrefl _ hlt

theorem artin_galois_eq_lem_6618 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    norm_le_lem v (core_arithmetic_prop_lem_170 c) = norm_le_lem v c := by
  simpa [coreArithmeticDef_182] using artin_galois_eq_lem_6190 v c 2

theorem artin_galois_eq_lem_1694 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) :
    polynomial_rings_eq_lem_2 D v (core_arithmetic_prop_lem_170 c) = polynomial_rings_eq_lem_2 D v c := by
  simp only [polynomial_rings_eq_lem_2, artin_galois_eq_lem_6618]
  rw [max_comm]
  rfl

theorem artin_galois_eq_lem_306 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) :
    tensor_liouville_eq_lem D v (core_arithmetic_prop_lem_170 c) = tensor_liouville_eq_lem D v c := by
  have h : ∀ i j, mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) i j = mvpoly_poly_coeff_ne_zero_lem D c (i + 2) (j + 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have h4 : ∀ i : Fin 4, i + 2 + 2 = i := by decide
  simp only [tensor_liouville_eq_lem, artin_galois_eq_lem_6618]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    rw [h]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · apply Finset.sup_le
    intro q _
    have e : mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2 = mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) (q.1 + 2) (q.2 + 2) := by rw [h, h4, h4]
    rw [e]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem artin_galois_eq_lem_946 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : matrixLinearDef_900 x = matrixLinearDef_900 y)
    (ho : IsPolynomialRingsIffPred48 x = IsPolynomialRingsIffPred48 y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : ofLex (Multiplicative.toAdd x') = ofLex (Multiplicative.toAdd y') :=
    Prod.ext hl (by omega)
  rw [ofLex_inj] at h
  rw [Multiplicative.toAdd.injective h]

theorem artin_galois_eq_lem_4072 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : S.w d 2 = S.polynomial_rings_lt_lem_158 2 := by
  have := artin_galois_prop_lem_2888 (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  apply artin_galois_eq_lem_946 ((Valuation.ne_zero_iff _).mpr h2)
    ((Valuation.ne_zero_iff _).mpr h2) (S.size d 2)
  rw [S.prop_fld_810, e, S.const]

theorem artin_galois_eq_lem_2156 {F : Type} [Field F] (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    norm_le_lem v (fourCycleEndpoints s c) = norm_le_lem v c := by
  cases s <;> simp [fourCycleEndpoints, artin_galois_eq_lem_6618]

theorem artin_galois_eq_lem_9680 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    polynomial_rings_eq_lem_2 D v (fourCycleEndpoints s c) = polynomial_rings_eq_lem_2 D v c := by
  cases s <;> simp [fourCycleEndpoints, artin_galois_eq_lem_1694]

theorem artin_galois_eq_lem_1068 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    tensor_liouville_eq_lem D v (fourCycleEndpoints s c) = tensor_liouville_eq_lem D v c := by
  cases s <;> simp [fourCycleEndpoints, artin_galois_eq_lem_306]

theorem artin_galois_exists_lem_866 (hC : Choice) (hT : IsWittSubspaceEqPred) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (q : Fin 3 × Bool)
    (hq : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) (d : S.Dir) :
    ∃ s, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s)) ∧
      matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z) =
        IsCoreArithmeticLePred184 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨s, hs'⟩ := ((hT K F D S a z X hz hs).2 d).2.2 q.1 ⟨q.2, hq⟩
  have h2 : S.w d 2 < 1 := by rw [artin_galois_eq_lem_4072]; exact S.small
  exact ⟨s, hs', ((hC K F D (S.w d) (S.δ d) a _ h2 (S.ap d) hζ hs (q.1, s)).2 hs').2.1⟩

theorem artin_galois_le_lem_3396 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) (j : Fin 4)
    (hj : v (c j) = norm_le_lem v c) (p : F) (hp : p = mvpoly_poly_coeff_ne_zero_lem D c 0 1 ∨ p = mvpoly_poly_coeff_ne_zero_lem D c 2 3) (i i' : Fin 4) :
    v (p * mvpoly_poly_coeff_ne_zero_lem D c i i' / c j ^ 6) * norm_le_lem v c ^ 2 ≤ polynomial_rings_eq_lem_2 D v c * tensor_liouville_eq_lem D v c := by
  by_cases h0 : norm_le_lem v c = 0
  · rw [h0]; simp
  have hp1 : v p ≤ max (v (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (v (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) := by
    rcases hp with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hp2 : v (mvpoly_poly_coeff_ne_zero_lem D c i i') ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) (Finset.mem_univ (i, i'))
  have e1 : v (p * mvpoly_poly_coeff_ne_zero_lem D c i i' / c j ^ 6) * norm_le_lem v c ^ 2 =
      v p * v (mvpoly_poly_coeff_ne_zero_lem D c i i') / (norm_le_lem v c ^ 2 * norm_le_lem v c ^ 2) := by
    rw [Valuation.map_div, Valuation.map_mul, map_pow, hj, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero _ h0) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0))]
    simp only [mul_assoc, ← pow_add, Nat.reduceAdd]
  rw [e1, polynomial_rings_eq_lem_2, tensor_liouville_eq_lem, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul' hp1 hp2) zero_le'

theorem artin_galois_eq_lem_3796 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (hc : CoreArithmeticOneNs D c) (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c < 1) :
    S.polynomial_rings_lt_lem_158 (c 3) = norm_le_lem S.polynomial_rings_lt_lem_158 c ∧ ∀ d, S.w d (c 3) = norm_le_lem (S.w d) c := by
  have hn : ∀ v : Valuation F Γ,
      norm_le_lem v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => artin_galois_lt_lem_378
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hpos : (0 : Γ) < norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    rw [hn]
    exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc3)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have matrix_linear_le_lem_662 : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) < norm_le_lem S.polynomial_rings_lt_lem_158 c := (div_lt_one₀ hpos).mp hem
  have hbe : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hc.eq
  have h_step_hyp_26252 : S.polynomial_rings_lt_lem_158 (c 2 ^ 8 - c 3 ^ 8) < norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 8 := by
    rw [hbe]
    refine Valuation.map_sub_lt _ ?_ ?_ <;> rw [map_pow] <;>
      refine pow_lt_pow_left₀ (lt_of_le_of_lt ?_ matrix_linear_le_lem_662) zero_le' (by norm_num)
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hm : max (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3)) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    have e := hn S.polynomial_rings_lt_lem_158
    rcases le_total (max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1))) (max (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3))) with h | h
    · rw [e, max_eq_right h]
    · rw [e, max_eq_left h] at matrix_linear_le_lem_662
      exact absurd matrix_linear_le_lem_662 (lt_irrefl _)
  have h23 : S.polynomial_rings_lt_lem_158 (c 2) = S.polynomial_rings_lt_lem_158 (c 3) := by
    by_contra coeff_ne_zero_of_val_lem
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
    · have e : S.polynomial_rings_lt_lem_158 (c 2 ^ 8 - c 3 ^ 8) = S.polynomial_rings_lt_lem_158 (c 3) ^ 8 := by
        rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow]
      have matrix_linear_eq_lem_9940 : S.polynomial_rings_lt_lem_158 (c 3) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by rw [← hm, max_eq_right (le_of_lt h)]
      rw [e, matrix_linear_eq_lem_9940] at h_step_hyp_26252
      exact lt_irrefl _ h_step_hyp_26252
    · have e : S.polynomial_rings_lt_lem_158 (c 2 ^ 8 - c 3 ^ 8) = S.polynomial_rings_lt_lem_158 (c 2) ^ 8 := by
        rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow]
      have e2 : S.polynomial_rings_lt_lem_158 (c 2) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by rw [← hm, max_eq_left (le_of_lt h)]
      rw [e, e2] at h_step_hyp_26252
      exact lt_irrefl _ h_step_hyp_26252
  have h3 : S.polynomial_rings_lt_lem_158 (c 3) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by rw [← hm, h23, max_self]
  have h_log_le_hyp_782 : (0 : Γ) < S.polynomial_rings_lt_lem_158 (c 3) := (Valuation.pos_iff _).mpr hc3
  have h_le_hyp_6580 : S.polynomial_rings_lt_lem_158 ((c 2 / c 3) ^ 8 - 1) < 1 := by
    have e : (c 2 / c 3) ^ 8 - 1 = (c 2 ^ 8 - c 3 ^ 8) / c 3 ^ 8 := by field_simp
    rw [e, Valuation.map_div, map_pow, div_lt_one₀ (pow_pos h_log_le_hyp_782 8), h3]
    exact h_step_hyp_26252
  have h_step_hyp_47996 := artin_galois_lt_lem_946 S.polynomial_rings_lt_lem_158 S.small (c 2 / c 3) h_le_hyp_6580
  have hlt : S.polynomial_rings_lt_lem_158 (c 2 - c 3) < S.polynomial_rings_lt_lem_158 (c 3) := by
    have e : c 2 - c 3 = c 3 * (c 2 / c 3 - 1) := by field_simp
    rw [e, Valuation.map_mul]
    calc S.polynomial_rings_lt_lem_158 (c 3) * S.polynomial_rings_lt_lem_158 (c 2 / c 3 - 1) < S.polynomial_rings_lt_lem_158 (c 3) * 1 :=
          mul_lt_mul_of_pos_left h_step_hyp_47996 h_log_le_hyp_782
      _ = S.polynomial_rings_lt_lem_158 (c 3) := mul_one _
  refine ⟨h3, fun d => ?_⟩
  have h_sum_mem_hyp_66 : S.w d (c 2) = S.w d (c 3) := Valuation.map_eq_of_sub_lt _ (combinatorics_graph_lt_lem_84 S hlt d)
  have h0d : S.w d (c 0) < S.w d (c 3) :=
    combinatorics_graph_lt_lem_84 S (lt_of_le_of_lt (le_max_left _ _) (matrix_linear_le_lem_662.trans_eq h3.symm)) d
  have h_step_hyp_30480 : S.w d (c 1) < S.w d (c 3) :=
    combinatorics_graph_lt_lem_84 S (lt_of_le_of_lt (le_max_right _ _) (matrix_linear_le_lem_662.trans_eq h3.symm)) d
  rw [hn, h_sum_mem_hyp_66, max_self, max_eq_right (max_le h0d.le h_step_hyp_30480.le)]

theorem artin_galois_prop_lem_576 (hC : Choice) (hT : IsWittSubspaceEqPred) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (q : Fin 3 × Bool)
    (hq : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (abs_exists_lem_488 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) =
      polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (g : F) (hg0 : S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ^ 2 =
      polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (hgd : ∀ d, S.w d g * norm_le_lem (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ^ 2 ≤
      polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (hnd : ∀ d s, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s)) →
      ¬ IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s)) *
          tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≤
        max (coreArithmeticDef_458 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s))) (S.polynomial_rings_lt_lem_158 2 * X)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ k = matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * norm_le_lem (S.w d) a ^ k ≤
        max (matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.polynomial_rings_lt_lem_158 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hA : ∀ v : Valuation F Γ, norm_le_lem v a = norm_le_lem v (complex_analytic_eq_lem_4 a (algebraMap K F z) q) :=
    fun v => (artin_galois_eq_lem_6098 v a (artin_galois_eq_lem_9542 v hζ) q).symm
  refine ⟨g, 2, by norm_num, by rw [abs_exists_lem_488, hA, hg0], fun d => ?_⟩
  rw [hA]
  obtain ⟨s, h_step_hyp_33862, IsTensorLiouvillePropPred10⟩ := artin_galois_exists_lem_866 hC hT K F D S a z X hz hs q hq d
  have hb := hgd d
  rw [IsTensorLiouvillePropPred10, IsCoreArithmeticLePred184]
  split_ifs with h_le_hyp_13234
  · have hnn : polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s)) *
        tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s)) =
        polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := by
      have e : complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s) = fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) q.1 a) := rfl
      have e' : complex_analytic_eq_lem_4 a (algebraMap K F z) q = fourCycleEndpoints q.2 (lin_indep_exists_lem (algebraMap K F z) q.1 a) := rfl
      rw [e, e', artin_galois_eq_lem_9680, artin_galois_eq_lem_1068, artin_galois_eq_lem_9680, artin_galois_eq_lem_1068]
    rw [hnn]
    exact le_trans hb (le_max_left _ _)
  · exact le_trans hb (hnd d s h_step_hyp_33862 h_le_hyp_13234)

theorem artin_galois_le_lem_3172 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (hc : CoreArithmeticOneNs D c) (j : Fin 4)
    (hj0 : S.polynomial_rings_lt_lem_158 (c j) = norm_le_lem S.polynomial_rings_lt_lem_158 c) (h_lt_hyp_170 : ∀ d, S.w d (c j) = norm_le_lem (S.w d) c) :
    ∃ g : F, S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 = polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ∧
      ∀ d, S.w d g * norm_le_lem (S.w d) c ^ 2 ≤ polynomial_rings_eq_lem_2 D (S.w d) c * tensor_liouville_eq_lem D (S.w d) c := by
  obtain ⟨p, hp, h_step_hyp_45388⟩ : ∃ p, (p = mvpoly_poly_coeff_ne_zero_lem D c 0 1 ∨ p = mvpoly_poly_coeff_ne_zero_lem D c 2 3) ∧
      S.polynomial_rings_lt_lem_158 p = max (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) := by
    rcases le_total (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) with h | h
    · exact ⟨_, Or.inr rfl, (max_eq_right h).symm⟩
    · exact ⟨_, Or.inl rfl, (max_eq_left h).symm⟩
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
  refine ⟨p * mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2 / c j ^ 6, ?_,
    fun d => artin_galois_le_lem_3396 D (S.w d) c j (h_lt_hyp_170 d) p hp r.1 r.2⟩
  have h0 : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := by
    rw [← hj0]; exact (Valuation.ne_zero_iff _).mpr (hc.ne j)
  rw [polynomial_rings_eq_lem_2, tensor_liouville_eq_lem, hr, ← h_step_hyp_45388, Valuation.map_div, Valuation.map_mul, map_pow, hj0,
    div_mul_div_comm, div_mul_eq_mul_div,
    div_eq_div_iff (pow_ne_zero _ h0) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0))]
  simp only [mul_assoc, ← pow_add, Nat.reduceAdd]

theorem artin_galois_lt_lem_632 {F : Type} [Field F] (v : Valuation F Γ) (x : F)
    (hx : v (x - 1) < 1) (n : ℕ) : v (x ^ n - 1) < 1 := by
  have h1 : v x = 1 := by
    have := Valuation.map_eq_of_sub_lt v (x := (1 : F)) (y := x) (by rwa [map_one])
    rwa [map_one] at this
  rw [← geom_sum_mul, Valuation.map_mul]
  have hs : v (∑ i ∈ Finset.range n, x ^ i) ≤ 1 :=
    Valuation.map_sum_le v fun i _ => by rw [map_pow, h1, one_pow]
  calc v (∑ i ∈ Finset.range n, x ^ i) * v (x - 1) ≤ 1 * v (x - 1) := mul_le_mul_left hs _
    _ < 1 := by rw [one_mul]; exact hx

theorem artin_galois_lt_lem_444 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (hy : y ≠ 0)
    (h : v (x / y - 1) < 1) : v (x - y) < v y := by
  have core_arithmetic_eq_lem_15176 : (0 : Γ) < v y := (Valuation.pos_iff _).mpr hy
  have e : x - y = y * (x / y - 1) := by field_simp
  rw [e, Valuation.map_mul]
  calc v y * v (x / y - 1) < v y * 1 := mul_lt_mul_of_pos_left h core_arithmetic_eq_lem_15176
    _ = v y := mul_one _

theorem artin_galois_lt_lem_888 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) (x y : F)
    (N : Γ) (hy0 : y ≠ 0) (hm : max (v x) (v y) = N) (hb : v (x ^ 8 - y ^ 8) < N ^ 8) :
    v x = N ∧ v y = N ∧ v (x / y - 1) < 1 := by
  have hxy : v x = v y := by
    by_contra coeff_ne_zero_of_val_lem
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
    · rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow,
        ← hm, max_eq_right h.le] at hb
      exact lt_irrefl _ hb
    · rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow,
        ← hm, max_eq_left h.le] at hb
      exact lt_irrefl _ hb
  have h_le_hyp_5110 : v y = N := by rw [← hm, hxy, max_self]
  refine ⟨hxy.trans h_le_hyp_5110, h_le_hyp_5110, artin_galois_lt_lem_946 v h2 _ ?_⟩
  have core_arithmetic_eq_lem_15176 : (0 : Γ) < v y := (Valuation.pos_iff _).mpr hy0
  have e : (x / y) ^ 8 - 1 = (x ^ 8 - y ^ 8) / y ^ 8 := by field_simp
  rw [e, Valuation.map_div, map_pow, div_lt_one₀ (pow_pos core_arithmetic_eq_lem_15176 8), h_le_hyp_5110]
  exact hb

theorem artin_galois_lt_lem_944 {F : Type} [Field F] (v : Valuation F Γ) (x y u P : F) (N m : Γ)
    (hx : v x = N) (hy : v y = N) (hy0 : y ≠ 0) (hP : v P ≤ m) (hm : 0 < m) (hN : 0 < N)
    (hq : v (u / y - 1) < 1) : v (x * P * (u ^ 7 - y ^ 7)) < m * N ^ 8 := by
  have e : u ^ 7 - y ^ 7 = y ^ 7 * ((u / y) ^ 7 - 1) := by field_simp
  have hr := artin_galois_lt_lem_632 v _ hq 7
  rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, hx, hy]
  calc N * v P * (N ^ 7 * v ((u / y) ^ 7 - 1)) ≤ N * m * (N ^ 7 * v ((u / y) ^ 7 - 1)) :=
        mul_le_mul_left (mul_le_mul_right hP N) _
    _ < N * m * (N ^ 7 * 1) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hr (pow_pos hN 7)) (mul_pos hN hm)
    _ = m * N ^ 8 := by rw [mul_one, mul_comm N m, mul_assoc, ← pow_succ']

theorem artin_galois_lt_lem_372 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hem : IsCoreArithmeticEqPred w c = 1)
    (hE : 0 < tensor_liouville_eq_lem D w c) (h2 : 0 < w 2)
    (hX : IsCoreArithmeticLtPred20 D w δ c ≤ X ^ 2) (h_eq_hyp_6070 : w 2 * X < polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c)
    (h_le_hyp_13234 : IsCoreArithmeticLtPred20 D w δ c ≤ (w 2 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2) ^ 2) :
    absDef w c * tensor_liouville_eq_lem D w c < polynomial_rings_eq_lem_2 D w c := by
  have hpos : coreArithmeticDef D w c ≤ IsCoreArithmeticLtPred20 D w δ c := by
    unfold IsCoreArithmeticLtPred20; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  rw [hem, one_mul] at h_le_hyp_13234
  simp only [coreArithmeticDef, hem, one_pow, one_mul, mul_one] at hpos
  rcases le_or_gt (absDef w c) (w 4) with hb | hb
  · have h_eq_hyp_5498 : 0 < w 4 := by rw [h4]; exact pow_pos h2 2
    rw [max_eq_right hb, div_le_iff₀ h_eq_hyp_5498] at hpos
    have h1 : tensor_liouville_eq_lem D w c ^ 4 * absDef w c ^ 2 < (polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2 := by
      calc tensor_liouville_eq_lem D w c ^ 4 * absDef w c ^ 2 ≤ IsCoreArithmeticLtPred20 D w δ c * w 4 := hpos
        _ ≤ X ^ 2 * w 4 := mul_le_mul_left hX _
        _ = (w 2 * X) ^ 2 := by   rw [h4, mul_pow, mul_comm]
        _ < (polynomial_rings_eq_lem_2 D w c * tensor_liouville_eq_lem D w c) ^ 2 := pow_lt_pow_left₀ h_eq_hyp_6070 zero_le' (by norm_num)
    have e1 : tensor_liouville_eq_lem D w c ^ 4 * absDef w c ^ 2 = (absDef w c * tensor_liouville_eq_lem D w c) ^ 2 * tensor_liouville_eq_lem D w c ^ 2 := by
      rw [mul_pow, mul_assoc,     ← pow_add, mul_comm]
    rw [e1, mul_pow (polynomial_rings_eq_lem_2 D w c)] at h1
    exact lt_of_pow_lt_pow_left₀  2 zero_le' (lt_of_mul_lt_mul_right h1 zero_le')
  · exfalso
    have polynomial_rings_eq_lem_496 : 0 < absDef w c := lt_of_le_of_lt zero_le' hb
    rw [max_eq_left hb.le, div_le_iff₀ polynomial_rings_eq_lem_496] at hpos
    have : tensor_liouville_eq_lem D w c ^ 4 * absDef w c ^ 2 < tensor_liouville_eq_lem D w c ^ 4 * absDef w c ^ 2 := by
      calc tensor_liouville_eq_lem D w c ^ 4 * absDef w c ^ 2 ≤ IsCoreArithmeticLtPred20 D w δ c * absDef w c := hpos
        _ ≤ (w 2 * tensor_liouville_eq_lem D w c ^ 2) ^ 2 * absDef w c := mul_le_mul_left h_le_hyp_13234 _
        _ = w 4 * tensor_liouville_eq_lem D w c ^ 4 * absDef w c := by rw [mul_pow, h4, ← pow_mul]
        _ < absDef w c * tensor_liouville_eq_lem D w c ^ 4 * absDef w c := by
            refine mul_lt_mul_of_pos_right ?_ polynomial_rings_eq_lem_496
            exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
        _ = tensor_liouville_eq_lem D w c ^ 4 * absDef w c ^ 2 := by rw [mul_comm (absDef w c), mul_assoc, ← pow_two]
    exact lt_irrefl _ this

theorem artin_galois_eq_lem_4144 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (hc : CoreArithmeticOneNs D c)
    (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c = 1) (h_step_hyp_8160 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 c) = 1) (hnb : absDef S.polynomial_rings_lt_lem_158 c < 1)
    (hlt : absDef S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c < polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c) :
    ∃ g : F, S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 = polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ∧
      ∀ d, S.w d g * norm_le_lem (S.w d) c ^ 2 ≤ polynomial_rings_eq_lem_2 D (S.w d) c * tensor_liouville_eq_lem D (S.w d) c := by
  obtain ⟨N, hN⟩ : ∃ N, norm_le_lem S.polynomial_rings_lt_lem_158 c = N := ⟨_, rfl⟩
  have hn : ∀ v : Valuation F Γ,
      norm_le_lem v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => artin_galois_lt_lem_378
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have val_fld_4070 : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have h_lt_hyp_628 : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm val_fld_4070)
  rw [IsCoreArithmeticEqPred, hN] at hem
  rw [IsCoreArithmeticEqPred, artin_galois_eq_lem_6618, hN] at h_step_hyp_8160
  have e0 : core_arithmetic_prop_lem_170 c 0 = c 2 := rfl
  have e1 : core_arithmetic_prop_lem_170 c 1 = c 3 := rfl
  rw [e0, e1] at h_step_hyp_8160
  rw [absDef, hN] at hnb
  have h_step_hyp_58120 : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) = N := (div_eq_one_iff_eq val_fld_4070).mp hem
  have h_le_hyp_10670 : max (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3)) = N := (div_eq_one_iff_eq val_fld_4070).mp h_step_hyp_8160
  have hbe : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) < N ^ 8 := (div_lt_one₀ (pow_pos h_lt_hyp_628 8)).mp hnb
  have h_step_hyp_46502 : c 2 ^ 8 - c 3 ^ 8 = artinGaloisDef_44 c := by
    simp only [artinGaloisDef_44]; linear_combination (-1 : F) * hc.eq
  obtain ⟨-, h_le_hyp_6678, h_step_hyp_35230⟩ := artin_galois_lt_lem_888 S.polynomial_rings_lt_lem_158 S.small (c 0) (c 1) N hc1 h_step_hyp_58120 hbe
  obtain ⟨-, h_step_hyp_5782, h_step_hyp_3488⟩ :=
    artin_galois_lt_lem_888 S.polynomial_rings_lt_lem_158 S.small (c 2) (c 3) N hc3 h_le_hyp_10670 (by rw [h_step_hyp_46502]; exact hbe)
  have h_step_hyp_18944 : 0 < S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) := (Valuation.pos_iff _).mpr (hc.core_arithmetic_exists_lem_1016 0 1 (by decide))
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
  have hsup : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2) := fun i j => by
    rw [← hr]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hP : 0 < S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2) := lt_of_lt_of_le h_step_hyp_18944 (hsup 0 1)
  obtain ⟨m, h_step_hyp_22828⟩ : ∃ m, max (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) = m := ⟨_, rfl⟩
  have h_step_hyp_24466 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) ≤ m := h_step_hyp_22828 ▸ le_max_left _ _
  have h_step_hyp_42376 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3) ≤ m := h_step_hyp_22828 ▸ le_max_right _ _
  have hm : 0 < m := lt_of_lt_of_le h_step_hyp_18944 h_step_hyp_24466
  have h_eq_hyp_322 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2) < m * N ^ 8 := by
    rw [absDef, tensor_liouville_eq_lem, polynomial_rings_eq_lem_2, hN, hr, h_step_hyp_22828, div_mul_div_comm, div_lt_div_iff₀ (mul_pos (pow_pos h_lt_hyp_628 8)
      (pow_pos h_lt_hyp_628 2)) (pow_pos h_lt_hyp_628 2), ← mul_assoc] at hlt
    exact lt_of_mul_lt_mul_right hlt zero_le'
  have t1 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c * mvpoly_poly_coeff_ne_zero_lem D c 1 3) < m * N ^ 8 := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul_right (hsup 1 3) _) h_eq_hyp_322
  have t2 := artin_galois_lt_lem_944 S.polynomial_rings_lt_lem_158 (c 1) (c 3) (c 2) (mvpoly_poly_coeff_ne_zero_lem D c 2 3) N m h_le_hyp_6678 h_step_hyp_5782 hc3 h_step_hyp_42376 hm h_lt_hyp_628 h_step_hyp_3488
  have matrix_linear_le_lem_2088 := artin_galois_lt_lem_944 S.polynomial_rings_lt_lem_158 (c 3) (c 1) (c 0) (mvpoly_poly_coeff_ne_zero_lem D c 0 1) N m h_step_hyp_5782 h_le_hyp_6678 hc1 h_step_hyp_24466 hm h_lt_hyp_628 h_step_hyp_35230
  have coreArithmeticDef_2274 : c 1 * c 3 * (c 3 ^ 6 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 - c 1 ^ 6 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) =
      artinGaloisDef_44 c * mvpoly_poly_coeff_ne_zero_lem D c 1 3 - c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 * (c 2 ^ 7 - c 3 ^ 7) +
        c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 * (c 0 ^ 7 - c 1 ^ 7) := by
    linear_combination artin_galois_eq_lem_8368 D c hc.eq
  have hdiff : S.polynomial_rings_lt_lem_158 (c 3 ^ 6 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 - c 1 ^ 6 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) < m * N ^ 6 := by
    have h := Valuation.map_add_lt S.polynomial_rings_lt_lem_158 (Valuation.map_sub_lt S.polynomial_rings_lt_lem_158 t1 t2) matrix_linear_le_lem_2088
    rw [← coreArithmeticDef_2274, Valuation.map_mul, Valuation.map_mul, h_le_hyp_6678, h_step_hyp_5782] at h
    have e : m * N ^ 8 = m * N ^ 6 * (N * N) := by rw [mul_assoc, ← pow_two, ← pow_add]
    rw [e, mul_comm (N * N)] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have core_arithmetic_eq_lem_15176 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) = m ∧ S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3) = m := by
    rcases lt_trichotomy (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) with h | h | h
    · exfalso
      have h_step_hyp_46850 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3) = m := by rw [← h_step_hyp_22828, max_eq_right h.le]
      have h_eq_hyp_4868 : S.polynomial_rings_lt_lem_158 (c 1 ^ 6 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) < S.polynomial_rings_lt_lem_158 (c 3 ^ 6 * mvpoly_poly_coeff_ne_zero_lem D c 2 3) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h_le_hyp_6678, h_step_hyp_5782]
        exact mul_lt_mul_of_pos_left h (pow_pos h_lt_hyp_628 6)
      rw [Valuation.map_sub_eq_of_lt_left _ h_eq_hyp_4868, Valuation.map_mul, map_pow, h_step_hyp_5782, h_step_hyp_46850,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
    · have h_step_hyp_62116 : max (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) = S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) := by
        rw [h, max_self]
      exact ⟨by rw [← h_step_hyp_22828, h_step_hyp_62116], by rw [← h, ← h_step_hyp_22828, h_step_hyp_62116]⟩
    · exfalso
      have h_step_hyp_57606 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) = m := by rw [← h_step_hyp_22828, max_eq_left h.le]
      have h_eq_hyp_4868 : S.polynomial_rings_lt_lem_158 (c 3 ^ 6 * mvpoly_poly_coeff_ne_zero_lem D c 2 3) < S.polynomial_rings_lt_lem_158 (c 1 ^ 6 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h_le_hyp_6678, h_step_hyp_5782]
        exact mul_lt_mul_of_pos_left h (pow_pos h_lt_hyp_628 6)
      rw [Valuation.map_sub_eq_of_lt_right _ h_eq_hyp_4868, Valuation.map_mul, map_pow, h_le_hyp_6678, h_step_hyp_57606,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
  have hg : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1 * mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2 / c 3 ^ 6) =
      m * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2) / N ^ 6 := by
    rw [Valuation.map_div, Valuation.map_mul, map_pow, h_step_hyp_5782, core_arithmetic_eq_lem_15176.1]
  have hgg : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1 * mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2 / c 3 ^ 6 - mvpoly_poly_coeff_ne_zero_lem D c 2 3 * mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2 / c 1 ^ 6)
      < S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1 * mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2 / c 3 ^ 6) := by
    have e : mvpoly_poly_coeff_ne_zero_lem D c 0 1 * mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2 / c 3 ^ 6 - mvpoly_poly_coeff_ne_zero_lem D c 2 3 * mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2 / c 1 ^ 6 =
        mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2 * (c 1 ^ 6 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 - c 3 ^ 6 * mvpoly_poly_coeff_ne_zero_lem D c 2 3) / (c 1 ^ 6 * c 3 ^ 6) := by
      field_simp
    rw [hg, e, Valuation.map_div, Valuation.map_mul, Valuation.map_sub_swap, Valuation.map_mul,
      map_pow, map_pow, h_le_hyp_6678, h_step_hyp_5782,
      div_lt_div_iff₀ (mul_pos (pow_pos h_lt_hyp_628 6) (pow_pos h_lt_hyp_628 6)) (pow_pos h_lt_hyp_628 6)]
    calc S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2) * S.polynomial_rings_lt_lem_158 (c 3 ^ 6 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 - c 1 ^ 6 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) * N ^ 6
        < S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2) * (m * N ^ 6) * N ^ 6 :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdiff hP) (pow_pos h_lt_hyp_628 6)
      _ = m * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2) * (N ^ 6 * N ^ 6) := by ac_rfl
  refine ⟨mvpoly_poly_coeff_ne_zero_lem D c 0 1 * mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2 / c 3 ^ 6, ?_, fun d => ?_⟩
  · rw [hg, polynomial_rings_eq_lem_2, tensor_liouville_eq_lem, hN, hr, h_step_hyp_22828, div_mul_div_comm, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero _ val_fld_4070) (mul_ne_zero (pow_ne_zero _ val_fld_4070) (pow_ne_zero _ val_fld_4070))]
    simp only [mul_assoc, ← pow_add, Nat.reduceAdd]
  · have h_ne_hyp_312 : S.w d (c 0) = S.w d (c 1) :=
      Valuation.map_eq_of_sub_lt _ (combinatorics_graph_lt_lem_84 S (artin_galois_lt_lem_444 S.polynomial_rings_lt_lem_158 _ _ hc1 h_step_hyp_35230) d)
    have h_dvd_hyp_76 : S.w d (c 2) = S.w d (c 3) :=
      Valuation.map_eq_of_sub_lt _ (combinatorics_graph_lt_lem_84 S (artin_galois_lt_lem_444 S.polynomial_rings_lt_lem_158 _ _ hc3 h_step_hyp_3488) d)
    have hnd : norm_le_lem (S.w d) c = max (S.w d (c 1)) (S.w d (c 3)) := by
      rw [hn, h_ne_hyp_312, h_dvd_hyp_76, max_self, max_self]
    rcases le_total (S.w d (c 1)) (S.w d (c 3)) with h | h
    · have hj : S.w d (c 3) = norm_le_lem (S.w d) c := by rw [hnd, max_eq_right h]
      exact artin_galois_le_lem_3396 D (S.w d) c 3 hj _ (Or.inl         rfl) r.1 r.2
    · have hj : S.w d (c 1) = norm_le_lem (S.w d) c := by rw [hnd, max_eq_left h]
      have hb := artin_galois_le_lem_3396 D (S.w d) c 1 hj              _ (Or.inr rfl) r.1 r.2
      have he : S.w d (mvpoly_poly_coeff_ne_zero_lem D c 2 3 * mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2 / c 1 ^ 6) =
          S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 1 * mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2 / c 3 ^ 6) :=
        Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap]; exact combinatorics_graph_lt_lem_84 S hgg d)
      rw [← he]
      exact hb

theorem artin_galois_prop_lem_1406 (hC : Choice) (hT : IsWittSubspaceEqPred) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (hB : ConvexMeasureNs48 S a (algebraMap K F z) X)
    (h_eq_hyp_6070 : S.polynomial_rings_lt_lem_158 2 * X < matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z)) (q : Fin 3 × Bool)
    (hq : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_le_hyp_13234 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≤
      (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) *
        tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (abs_exists_lem_488 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) =
      polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (hnd : ∀ d s, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s)) →
      ¬ IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s)) *
          tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≤
        max (coreArithmeticDef_458 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s))) (S.polynomial_rings_lt_lem_158 2 * X)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ k = matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * norm_le_lem (S.w d) a ^ k ≤
        max (matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.polynomial_rings_lt_lem_158 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_hyp_5396 := hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a _ S.small S.matrix_linear_eq_lem_1908 hζ hs q
  have mvpoly_poly_supp_mem_lem_114 : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := h_step_hyp_5396.1
  have sumDef_264 : ∃ g : F, S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ^ 2 =
      polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ∧
      ∀ d, S.w d g * norm_le_lem (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ^ 2 ≤
        polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := by
    by_cases hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1
    · obtain ⟨h3, h_poly_hyp_102⟩ := artin_galois_eq_lem_3796 S _ mvpoly_poly_supp_mem_lem_114 hem
      exact artin_galois_le_lem_3172 S _ mvpoly_poly_supp_mem_lem_114 3 h3 h_poly_hyp_102
    · have hq' := hq
      rw [CombinatoricsGraphNs72, if_neg hem] at hq'
      obtain ⟨h_step_hyp_34094, hnb, -, -⟩ := hq'
      have core_arithmetic_le_lem_1142 : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := by
        rw [norm_le_lem, artin_galois_lt_lem_378]
        exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr (mvpoly_poly_supp_mem_lem_114.ne 0))
          (le_trans (le_max_left _ _) (le_max_left _ _))
      have h_step_hyp_18046 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) = 1 := by
        refine le_antisymm ?_ (not_lt.mp hem)
        rw [IsCoreArithmeticEqPred, div_le_one₀ core_arithmetic_le_lem_1142, norm_le_lem, artin_galois_lt_lem_378]
        exact le_max_left _ _
      have hE : 0 < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := by
        rw [tensor_liouville_eq_lem]
        refine div_pos (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (mvpoly_poly_supp_mem_lem_114.core_arithmetic_exists_lem_1016 0 1 (by decide)))
          (Finset.le_sup (f := fun p : Fin 4 × Fin 4 =>
            S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a (algebraMap K F z) q) p.1 p.2)) (Finset.mem_univ (0, 1))))
          (pow_pos core_arithmetic_le_lem_1142 2)
      have h2 : (0 : Γ) < S.polynomial_rings_lt_lem_158 2 := by
        have := artin_galois_prop_lem_2888 (K := K) (F := F)
        exact (Valuation.pos_iff _).mpr two_ne_zero
      have hX : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≤ X ^ 2 := by
        rw [← (h_step_hyp_5396.2 hq).1]
        exact hB.2.2.1
      have hlt := artin_galois_lt_lem_372 D S.polynomial_rings_lt_lem_158 S.δ0 _ X h_step_hyp_18046 hE h2 hX (abs_exists_lem_488 ▸ h_eq_hyp_6070) h_le_hyp_13234
      exact artin_galois_eq_lem_4144 S _ mvpoly_poly_supp_mem_lem_114 h_step_hyp_18046 h_step_hyp_34094 hnb hlt
  obtain ⟨g, hg0, hgd⟩ := sumDef_264
  exact artin_galois_prop_lem_576 hC hT K F D S a z X hz hs q hq abs_exists_lem_488 g hg0 hgd hnd

namespace ArtinGaloisNs1526

theorem artin_galois_eq_lem_4392 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem artin_galois_eq_lem_3474 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem artin_galois_eq_lem_10048 {x : Γ} (hx : x ≠ 0) : matrixLinearDef_900 x⁻¹ = -matrixLinearDef_900 x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem artin_galois_eq_lem_6136 {x : Γ} (hx : x ≠ 0) : IsPolynomialRingsIffPred48 x⁻¹ = -IsPolynomialRingsIffPred48 x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem abs_ne_zero_lem_104 {x : Γ} (hx : x ≠ 0) (n : ℕ) : matrixLinearDef_900 (x ^ n) = n * matrixLinearDef_900 x := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [matrixLinearDef_900]
    rfl
  | succ n ih =>
    rw [pow_succ, artin_galois_eq_lem_4392 (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem artin_galois_ne_zero_lem_506 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : matrixLinearDef_900 x ≤ matrixLinearDef_900 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem artin_galois_eq_zero_lem_928 {x y : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (hy : IsPolynomialRingsIffPred48 y = 0) : IsPolynomialRingsIffPred48 (x * y) = 0 := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; simp [IsPolynomialRingsIffPred48]
  by_cases h1 : y = 0
  · rw [h1, mul_zero]; simp [IsPolynomialRingsIffPred48]
  rw [artin_galois_eq_lem_3474 h0 h1, hx, hy, add_zero]

theorem artin_galois_eq_zero_lem_854 {x y : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (hy : IsPolynomialRingsIffPred48 y = 0) : IsPolynomialRingsIffPred48 (x / y) = 0 := by
  rw [div_eq_mul_inv]
  refine artin_galois_eq_zero_lem_928 hx ?_
  by_cases h1 : y = 0
  · rw [h1, inv_zero]; simp [IsPolynomialRingsIffPred48]
  rw [artin_galois_eq_lem_6136 h1, hy, neg_zero]

theorem abs_eq_zero_lem_360 {x : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (n : ℕ) : IsPolynomialRingsIffPred48 (x ^ n) = 0 := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [IsPolynomialRingsIffPred48]
    rfl
  | succ n ih => rw [pow_succ]; exact artin_galois_eq_zero_lem_928 ih hx

theorem abs_eq_zero_lem_444 {x y : Γ} (hx : IsPolynomialRingsIffPred48 x = 0) (hy : IsPolynomialRingsIffPred48 y = 0) : IsPolynomialRingsIffPred48 (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem artin_galois_eq_zero_lem_172 {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Γ)
    (h : ∀ i, IsPolynomialRingsIffPred48 (f i) = 0) : IsPolynomialRingsIffPred48 (s.sup f) = 0 := by
  induction s using Finset.induction_on with
  | empty => show IsPolynomialRingsIffPred48 ⊥ = 0; rw [show (⊥ : Γ) = 0 from rfl]; simp [IsPolynomialRingsIffPred48]
  | insert b s hb ih => rw [Finset.sup_insert]; exact abs_eq_zero_lem_444 (h b) ih

theorem artin_galois_iff_lem_56 {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ matrixLinearDef_900 x = matrixLinearDef_900 x')
    (hy : (y = 0 ↔ y' = 0) ∧ matrixLinearDef_900 y = matrixLinearDef_900 y') :
    (x * y = 0 ↔ x' * y' = 0) ∧ matrixLinearDef_900 (x * y) = matrixLinearDef_900 (x' * y') := by
  refine ⟨by simp only [mul_eq_zero, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · rw [h0, hx.1.mp h0, zero_mul, zero_mul]
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, mul_zero, mul_zero]
  rw [artin_galois_eq_lem_4392 h0 h1,
    artin_galois_eq_lem_4392 (fun h => h0 (hx.1.mpr h)) (fun h => h1 (hy.1.mpr h)), hx.2, hy.2]

theorem artin_galois_iff_lem_68 {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ matrixLinearDef_900 x = matrixLinearDef_900 x')
    (hy : (y = 0 ↔ y' = 0) ∧ matrixLinearDef_900 y = matrixLinearDef_900 y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ matrixLinearDef_900 (x / y) = matrixLinearDef_900 (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  refine artin_galois_iff_lem_56 hx ⟨by simp only [inv_eq_zero, hy.1], ?_⟩
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, inv_zero]
  rw [artin_galois_eq_lem_10048 h1, artin_galois_eq_lem_10048 (fun h => h1 (hy.1.mpr h)), hy.2]

theorem artin_galois_iff_lem_454 {x x' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ matrixLinearDef_900 x = matrixLinearDef_900 x') (n : ℕ) :
    (x ^ n = 0 ↔ x' ^ n = 0) ∧ matrixLinearDef_900 (x ^ n) = matrixLinearDef_900 (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ⟨Iff.rfl, rfl⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact artin_galois_iff_lem_56 ih hx

theorem artin_galois_iff_lem_776 {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ matrixLinearDef_900 x = matrixLinearDef_900 x')
    (hy : (y = 0 ↔ y' = 0) ∧ matrixLinearDef_900 y = matrixLinearDef_900 y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ matrixLinearDef_900 (max x y) = matrixLinearDef_900 (max x' y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.mp h0, max_eq_right zero_le', max_eq_right zero_le']; exact hy
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, max_eq_left zero_le', max_eq_left zero_le']; exact hx
  have h_deriv_hyp_28 : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have h_eq_hyp_8490 : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  have hm : max x y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h0) (le_max_left _ _))
  have hm' : max x' y' ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h_deriv_hyp_28) (le_max_left _ _))
  refine ⟨⟨fun h => absurd h hm, fun h => absurd h hm'⟩, ?_⟩
  have key : ∀ {u v u' v' : Γ}, u ≠ 0 → v ≠ 0 → u' ≠ 0 → v' ≠ 0 → matrixLinearDef_900 u = matrixLinearDef_900 u' → matrixLinearDef_900 v = matrixLinearDef_900 v' →
      u ≤ v → matrixLinearDef_900 (max u v) = matrixLinearDef_900 (max u' v') := by
    intro u v u' v' hu core_arithmetic_eq_lem_15176 hu' hv' e1 e2 huv
    rw [max_eq_right huv]
    rcases le_total u' v' with h | h
    · rw [max_eq_right h, e2]
    · rw [max_eq_left h]
      have a1 := artin_galois_ne_zero_lem_506 hu huv
      have a2 := artin_galois_ne_zero_lem_506 hv' h
      linarith
  rcases le_total x y with h | h
  · exact key h0 h1 h_deriv_hyp_28 h_eq_hyp_8490 hx.2 hy.2 h
  · rw [max_comm x, max_comm x']
    exact key h1 h0 h_eq_hyp_8490 h_deriv_hyp_28 hy.2 hx.2 h

theorem artin_galois_iff_lem_294 {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, (f i = 0 ↔ g i = 0) ∧ matrixLinearDef_900 (f i) = matrixLinearDef_900 (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ matrixLinearDef_900 (s.sup f) = matrixLinearDef_900 (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert b s hb ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact artin_galois_iff_lem_776 (h b) ih

theorem artin_galois_iff_lem_668 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v v' : Valuation F Γ) (core_arithmetic_eq_lem_15176 : ∀ g, matrixLinearDef_900 (v g) = matrixLinearDef_900 (v' g))
    (c : Fin 4 → F) :
    (v 2 * (IsCoreArithmeticEqPred v c * tensor_liouville_eq_lem D v c) ^ 2 = 0 ↔ v' 2 * (IsCoreArithmeticEqPred v' c * tensor_liouville_eq_lem D v' c) ^ 2 = 0) ∧
      matrixLinearDef_900 (v 2 * (IsCoreArithmeticEqPred v c * tensor_liouville_eq_lem D v c) ^ 2) = matrixLinearDef_900 (v' 2 * (IsCoreArithmeticEqPred v' c * tensor_liouville_eq_lem D v' c) ^ 2) := by
  have hs : ∀ g, (v g = 0 ↔ v' g = 0) ∧ matrixLinearDef_900 (v g) = matrixLinearDef_900 (v' g) := fun g =>
    ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], core_arithmetic_eq_lem_15176 g⟩
  have hn : (norm_le_lem v c = 0 ↔ norm_le_lem v' c = 0) ∧ matrixLinearDef_900 (norm_le_lem v c) = matrixLinearDef_900 (norm_le_lem v' c) := by
    unfold norm_le_lem; exact artin_galois_iff_lem_294 _ _ _ fun i => hs (c i)
  have he : (IsCoreArithmeticEqPred v c = 0 ↔ IsCoreArithmeticEqPred v' c = 0) ∧ matrixLinearDef_900 (IsCoreArithmeticEqPred v c) = matrixLinearDef_900 (IsCoreArithmeticEqPred v' c) := by
    unfold IsCoreArithmeticEqPred; exact artin_galois_iff_lem_68 (artin_galois_iff_lem_776 (hs _) (hs _)) hn
  have hp : (tensor_liouville_eq_lem D v c = 0 ↔ tensor_liouville_eq_lem D v' c = 0) ∧ matrixLinearDef_900 (tensor_liouville_eq_lem D v c) = matrixLinearDef_900 (tensor_liouville_eq_lem D v' c) := by
    unfold tensor_liouville_eq_lem
    exact artin_galois_iff_lem_68 (artin_galois_iff_lem_294 _ _ _ fun q => hs _)
      (artin_galois_iff_lem_454 hn 2)
  exact artin_galois_iff_lem_56 (hs 2) (artin_galois_iff_lem_454 (artin_galois_iff_lem_56 he hp) 2)

theorem artin_galois_eq_zero_lem_334 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (core_arithmetic_eq_lem_15176 : ∀ g, IsPolynomialRingsIffPred48 (v g) = 0) (c : Fin 4 → F) :
    IsPolynomialRingsIffPred48 (v 2 * (IsCoreArithmeticEqPred v c * tensor_liouville_eq_lem D v c) ^ 2) = 0 := by
  have hn : IsPolynomialRingsIffPred48 (norm_le_lem v c) = 0 := by unfold norm_le_lem; exact artin_galois_eq_zero_lem_172 _ _ fun i => core_arithmetic_eq_lem_15176 (c i)
  have he : IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred v c) = 0 := by
    unfold IsCoreArithmeticEqPred; exact artin_galois_eq_zero_lem_854 (abs_eq_zero_lem_444 (core_arithmetic_eq_lem_15176 _) (core_arithmetic_eq_lem_15176 _)) hn
  have hp : IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D v c) = 0 := by
    unfold tensor_liouville_eq_lem
    exact artin_galois_eq_zero_lem_854 (artin_galois_eq_zero_lem_172 _ _ fun q => core_arithmetic_eq_lem_15176 _)
      (abs_eq_zero_lem_360 hn 2)
  exact artin_galois_eq_zero_lem_928 (core_arithmetic_eq_lem_15176 2) (abs_eq_zero_lem_360 (artin_galois_eq_zero_lem_928 he hp) 2)

theorem artin_galois_ne_lem_156 {F : Type} (c : Fin 4 → F) : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 c) = c := by
  funext i; fin_cases i <;> rfl

theorem artin_galois_eq_lem_5952 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) (hs : s ≠ q.2) : complex_analytic_eq_lem_4 a ζ (q.1, s) = core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a ζ q) := by
  obtain ⟨i, t⟩ := q
  cases t <;> cases s <;> simp at hs
  · rfl
  · show lin_indep_exists_lem ζ i a = core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 (lin_indep_exists_lem ζ i a))
    rw [artin_galois_ne_lem_156]

theorem artin_galois_eq_lem_644 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (mvpoly_poly_supp_mem_lem_114 : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a ζ q)) (hq : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a ζ q)) (d : S.Dir) (s : Bool)
    (h_step_hyp_33862 : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a ζ (q.1, s))) :
    IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ (q.1, s)) = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ q) := by
  by_cases hs : s = q.2
  · subst hs; rfl
  rw [artin_galois_eq_lem_5952 a ζ q s hs] at h_step_hyp_33862 ⊢
  set c := complex_analytic_eq_lem_4 a ζ q with h_step_hyp_53444
  have hn : ∀ v : Valuation F Γ,
      norm_le_lem v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => artin_galois_lt_lem_378
  by_cases hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c < 1
  · exfalso
    obtain ⟨h3, h_poly_hyp_102⟩ := artin_galois_eq_lem_3796 S c mvpoly_poly_supp_mem_lem_114 hem
    have h_log_le_hyp_782 : (0 : Γ) < S.polynomial_rings_lt_lem_158 (c 3) := (Valuation.pos_iff _).mpr (mvpoly_poly_supp_mem_lem_114.ne 3)
    have matrix_linear_le_lem_662 : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) < S.polynomial_rings_lt_lem_158 (c 3) := by
      rw [h3]; exact (div_lt_one₀ (h3 ▸ h_log_le_hyp_782)).mp hem
    have core_arithmetic_exists_lem_828 := combinatorics_graph_lt_lem_84 S (lt_of_le_of_lt (le_max_left _ _) matrix_linear_le_lem_662) d
    have core_arithmetic_eq_lem_3242 := combinatorics_graph_lt_lem_84 S (lt_of_le_of_lt (le_max_right _ _) matrix_linear_le_lem_662) d
    have hpd : (0 : Γ) < norm_le_lem (S.w d) c := by
      rw [← h_poly_hyp_102 d]; exact (Valuation.pos_iff _).mpr (mvpoly_poly_supp_mem_lem_114.ne 3)
    have h_step_hyp_31204 : IsCoreArithmeticEqPred (S.w d) (core_arithmetic_prop_lem_170 c) = 1 := by
      rw [IsCoreArithmeticEqPred, artin_galois_eq_lem_6618]
      show max (S.w d (c 2)) (S.w d (c 3)) / norm_le_lem (S.w d) c = 1
      rw [h_poly_hyp_102 d, max_eq_right (by rw [hn]; exact le_trans (le_max_left _ _) (le_max_right _ _)),
        div_self (ne_of_gt hpd)]
    rw [CombinatoricsGraphNs72, if_neg (by rw [h_step_hyp_31204]; exact lt_irrefl 1), artin_galois_ne_lem_156] at h_step_hyp_33862
    have hlt : IsCoreArithmeticEqPred (S.w d) c < 1 := by
      rw [IsCoreArithmeticEqPred, div_lt_one₀ hpd, ← h_poly_hyp_102 d]
      exact max_lt core_arithmetic_exists_lem_828 core_arithmetic_eq_lem_3242
    exact absurd h_step_hyp_33862.1 (ne_of_lt hlt)
  · have hq' := hq
    rw [CombinatoricsGraphNs72, if_neg hem] at hq'
    have core_arithmetic_le_lem_1142 : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 c := by
      rw [hn]
      exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr (mvpoly_poly_supp_mem_lem_114.ne 0))
        (le_trans (le_max_left _ _) (le_max_left _ _))
    have h_step_hyp_18046 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c = 1 := by
      refine le_antisymm ?_ (not_lt.mp hem)
      rw [IsCoreArithmeticEqPred, div_le_one₀ core_arithmetic_le_lem_1142, hn]
      exact le_max_left _ _
    rw [hq'.1, h_step_hyp_18046]

theorem artin_galois_prop_lem_2576 (hC : Choice) (hT : IsWittSubspaceEqPred) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (hB : ConvexMeasureNs48 S a (algebraMap K F z) X) (q : Fin 3 × Bool)
    (hq : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) (d : S.Dir) (s : Bool)
    (h_step_hyp_33862 : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s)))
    (hnd : ¬ IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s)) ≤
      (S.w d 2 * (IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s)) *
        tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2) :
    S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2
      ≤ X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_hyp_43548 : S.w d 2 < 1 := by rw [artin_galois_eq_lem_4072]; exact S.small
  have val_fld_5594 := hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a _ S.small S.matrix_linear_eq_lem_1908 hζ hs q
  have mvpoly_poly_supp_mem_lem_114 : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := val_fld_5594.1
  have hx0 := (val_fld_5594.2 hq).1
  have hxd := ((hC K F D (S.w d) (S.δ d) a _ h_step_hyp_43548 (S.ap d) hζ hs (q.1, s)).2 h_step_hyp_33862).1
  obtain ⟨h_step_hyp_11710, hT'⟩ := hT K F D S a z X hz hs
  obtain ⟨h_step_hyp_23082, hlg, -⟩ := hT' d
  obtain ⟨h_step_hyp_61424, h_step_hyp_41926, hB0, -⟩ := hB
  have hem := artin_galois_eq_lem_644 S a _ q mvpoly_poly_supp_mem_lem_114 hq d s h_step_hyp_33862
  have hep : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s)) =
      tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := by
    have e : complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s) = fourCycleEndpoints s (lin_indep_exists_lem (algebraMap K F z) q.1 a) := rfl
    have e' : complex_analytic_eq_lem_4 a (algebraMap K F z) q = fourCycleEndpoints q.2 (lin_indep_exists_lem (algebraMap K F z) q.1 a) := rfl
    rw [e, e', artin_galois_eq_lem_1068, artin_galois_eq_lem_1068]
  have h_step_hyp_52034 := artin_galois_iff_lem_668 D (S.w d) S.polynomial_rings_lt_lem_158 (S.size d)
    (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s))
  rw [hem, hep] at h_step_hyp_52034
  have matrix_linear_eq_lem_1488 := artin_galois_eq_zero_lem_334 D S.polynomial_rings_lt_lem_158 S.prop_fld_810 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)
  by_cases polynomial_rings_eq_lem_496 : S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) *
      tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2 = 0
  · rw [polynomial_rings_eq_lem_496]; exact zero_le'
  have supp_coeff_le_of_mvpoly_poly_lem_80 := fun h => polynomial_rings_eq_lem_496 (h_step_hyp_52034.1.mp h)
  have h1 := artin_galois_ne_zero_lem_506 (pow_ne_zero 2 supp_coeff_le_of_mvpoly_poly_lem_80) (le_of_lt (not_le.mp hnd))
  rw [← hxd, hlg, abs_ne_zero_lem_104 supp_coeff_le_of_mvpoly_poly_lem_80, h_step_hyp_52034.2] at h1
  have h3 := artin_galois_ne_zero_lem_506 h_step_hyp_11710 hB0
  rw [abs_ne_zero_lem_104 h_step_hyp_61424] at h3
  have hle : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) *
      tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2) ≤ matrixLinearDef_900 X := by
    push_cast at h1 h3; linarith
  rcases lt_or_eq_of_le hle with h | h
  · exact le_of_lt (abs_eq_zero_lem_464 h_step_hyp_61424 h polynomial_rings_eq_lem_496)
  · exact le_of_eq (artin_galois_eq_lem_946 polynomial_rings_eq_lem_496 h_step_hyp_61424 h (by rw [matrix_linear_eq_lem_1488, h_step_hyp_41926]))

theorem artin_galois_le_lem_1998 {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 v δ) (x y : F) :
    v (δ (x * y) - x * δ y - y * δ x) ≤ v 2 * (v x * v y) := by
  have h := hap.mul x y
  simp only [Nat.cast_ofNat] at h
  exact h

theorem artin_galois_le_lem_2314 {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 v δ) (x : F) (n : ℕ) :
    v (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x) ≤ v 2 * v x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := artin_galois_le_lem_1998 v δ hap (x ^ (n + 1)) x
    have he : δ (x ^ (n + 1 + 1)) - ((n + 1 + 1 : ℕ) : F) * x ^ (n + 1) * δ x =
        (δ (x ^ (n + 1) * x) - x ^ (n + 1) * δ x - x * δ (x ^ (n + 1))) +
        x * (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_)
      rw [map_pow, ← pow_succ]
    · rw [Valuation.map_mul]
      calc v x * v (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x)
          ≤ v x * (v 2 * v x ^ (n + 1)) := mul_le_mul_right ih _
        _ = v 2 * v x ^ (n + 1 + 1) := by rw [pow_succ _ (n + 1)]; ac_rfl

theorem artin_galois_eq_zero_lem_846 {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 v δ) : δ 0 = 0 := by
  have h := hap.add 0 0
  rw [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg] at h
  exact (Valuation.zero_iff v).mp (le_antisymm h zero_le)

theorem artin_galois_eq_lem_224 {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (A h g dA polynomialRingsDef_188 dg derivDef_58 coreArithmeticDef_2880 sh sg matrixLinearDef_1608 : F) (hA : A ≠ 0) (hh : h ≠ 0)
    (matrix_linear_eq_lem_5466 : dg = 8 * A ^ 7 * dA) (hdx : derivDef_58 = h ^ 8 * dg + g * (8 * h ^ 7 * polynomialRingsDef_188)) :
    4 * A ^ 8 * ((coreArithmeticDef_2880 * polynomialRingsDef_188 - sh * dA) / (A * h)) =
      (matrixLinearDef_1608 * polynomialRingsDef_188 - sh * derivDef_58) / (2 * h ^ 9) -
        (matrixLinearDef_1608 - 8 * h ^ 7 * g * sh - h ^ 8 * sg) / (2 * h ^ 8) * (polynomialRingsDef_188 / h) -
        (sg / 2 - 4 * A ^ 7 * coreArithmeticDef_2880) * (polynomialRingsDef_188 / h) := by
  subst hdx matrix_linear_eq_lem_5466
  field_simp
  ring

theorem artin_galois_eq_lem_8142 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 v δ)
    (h2 : (2 : F) ≠ 0) (g h : F) (hh : h ≠ 0) :
    g * symbol D δ (h ^ 8 * g) h / 2 =
      (δ (h ^ 8 * g) * D h - δ h * D (h ^ 8 * g)) / (2 * h ^ 9) := by
  by_cases hg : g = 0
  · subst hg
    simp [artin_galois_eq_zero_lem_846 v δ hap]
  · unfold symbol
    field_simp

theorem artin_galois_le_lem_3176 {F : Type} [Field F] (v : Valuation F Γ) (A : F)
    (hg : v (A ^ 8 - 1) ≤ v 2 * v 2) : v (A ^ 4 - 1) ≤ v 2 := by
  by_contra hu
  rw [not_le] at hu
  have hpos : (0 : Γ) < v (A ^ 4 - 1) := lt_of_le_of_lt zero_le hu
  have hsum : v ((A ^ 4 - 1) + 2) = v (A ^ 4 - 1) := Valuation.map_add_eq_of_lt_left _ hu
  have he : A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) := by ring
  rw [he, Valuation.map_mul, hsum] at hg
  have hlt : v 2 * v 2 < v (A ^ 4 - 1) * v (A ^ 4 - 1) :=
    calc v 2 * v 2 ≤ v 2 * v (A ^ 4 - 1) := mul_le_mul_right hu.le _
      _ < v (A ^ 4 - 1) * v (A ^ 4 - 1) := mul_lt_mul_of_pos_right hu hpos
  exact absurd hg (not_le.mpr hlt)

theorem artin_galois_le_lem_3170 (hR : MatrixLinearNs100) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : ConvexMeasureNs14 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (matrix_linear_le_lem_662 : v (c 0) = v (c 1))
    (hbe : v (artinGaloisDef_44 c) ≤ v 4 * v (c 1) ^ 8) (hl : lam D c ≠ 0) :
    v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      max (v (coreArithmeticDef_576 D δ c) * v (c 3) ^ 4 / (v (c 1) ^ 4 * v (lam D c))) (v 2 * v (lam D c)) := by
  have hcz := artin_galois_prop_lem_2888 (K := K) (F := F)
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := two_ne_zero
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have hv1 : v (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc1
  have h4 : v (4 : F) = v 2 * v 2 := by rw [← Valuation.map_mul]; norm_num
  have h_step_hyp_13280 : v 2 * v 2 ≤ v (2 : F) :=
    calc v 2 * v 2 ≤ 1 * v 2 := mul_le_mul_left h2.le _
      _ = v 2 := one_mul _
  have h42 : v (4 : F) ≤ v 2 := h4 ▸ h_step_hyp_13280
  have h_le_hyp_6364 : v (4 : F) < 1 := lt_of_le_of_lt h42 h2
  set A := c 0 / c 1 with hA
  set h := c 1 / c 3 with hh
  obtain ⟨g, hg⟩ : ∃ g : F, g = A ^ 8 - 1 := ⟨_, rfl⟩
  have h_ne_zero_hyp_1368 : A ≠ 0 := div_ne_zero hc0 hc1
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := div_ne_zero hc1 hc3
  have h_det_lt_hyp_2 : v A = 1 := by rw [hA, map_div₀, matrix_linear_le_lem_662, div_self hv1]
  have h_step_hyp_10764 : artinGaloisDef_44 c = c 1 ^ 8 * g := by
    rw [artinGaloisDef_44, hg, hA]
    field_simp
  have h_step_hyp_11082 : v g ≤ v 4 := by
    have hb : v g * v (c 1) ^ 8 ≤ v 4 * v (c 1) ^ 8 := by
      rw [h_step_hyp_10764, Valuation.map_mul, map_pow] at hbe
      rw [mul_comm (v g)]
      exact hbe
    exact le_of_mul_le_mul_right hb (pow_pos ((Valuation.pos_iff _).mpr hc1) 8)
  have h_step_hyp_47996 : v (A - 1) < 1 := artin_galois_lt_lem_946 v h2 A (hg ▸ lt_of_le_of_lt h_step_hyp_11082 h_le_hyp_6364)
  have hRA := (hR K F v δ h2 hap).2 A h_step_hyp_47996
  rw [← hg] at hRA
  have hu := artin_galois_le_lem_3176 v A (hg ▸ h4 ▸ h_step_hyp_11082)
  have hA2 : v (A ^ 2 - 1) ≤ 1 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_of_eq (map_one v)))
    rw [map_pow, h_det_lt_hyp_2, one_pow]
  have hRb : v (δ g / 2 - 4 * A ^ 7 * δ A) ≤ v 2 := by
    have he : δ g / 2 - 4 * A ^ 7 * δ A =
        (A ^ 4 - 1) + (δ g / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) := by ring
    have h_step_hyp_25644 : v (2 * (A ^ 2 - 1)) ≤ v 2 := by
      rw [Valuation.map_mul]
      calc v 2 * v (A ^ 2 - 1) ≤ v 2 * 1 := mul_le_mul_right hA2 _
        _ = v 2 := mul_one _
    rw [he]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le hu (le_trans hRA (max_le h_step_hyp_25644 (max_le h42 (h_step_hyp_11082.trans h42)))))
  have hx : artinGaloisDef_44 c / c 3 ^ 8 = h ^ 8 * g := by
    rw [h_step_hyp_10764, hh]
    field_simp
  have hla : lam D c = D h / h := by
    rw [lam, mvpoly_poly_coeff_ne_zero_lem, hh, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have h_step_hyp_22772 : coreArithmeticDef_576 D δ c * c 3 ^ 4 = g * symbol D δ (h ^ 8 * g) h / 2 * (c 1 ^ 4 * lam D c) := by
    rw [coreArithmeticDef_576, hx, ← hh, h_step_hyp_10764]
    field_simp
  have hlv : v (lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr hl
  have hM : v (coreArithmeticDef_576 D δ c) * v (c 3) ^ 4 / (v (c 1) ^ 4 * v (lam D c)) =
      v (g * symbol D δ (h ^ 8 * g) h / 2) := by
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 4 hv1) hlv), ← map_pow, ← Valuation.map_mul, h_step_hyp_22772,
      Valuation.map_mul, Valuation.map_mul, map_pow]
  have matrix_linear_eq_lem_5466 : D g = 8 * A ^ 7 * D A := by
    rw [hg, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have hdx : D (h ^ 8 * g) = h ^ 8 * D g + g * (8 * h ^ 7 * D h) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, show (8 - 1 : ℕ) = 7 from rfl]
    push_cast
    ring
  have coreArithmeticDef_2274 := artin_galois_eq_lem_224 h_ne_zero_hyp_556 A h g (D A) (D h) (D g) (D (h ^ 8 * g)) (δ A) (δ h) (δ g)
    (δ (h ^ 8 * g)) h_ne_zero_hyp_1368 infPlaceFinPlaceDiscrDef matrix_linear_eq_lem_5466 hdx
  rw [← hla, ← artin_galois_eq_lem_8142 D v δ hap h_ne_zero_hyp_556 g h infPlaceFinPlaceDiscrDef] at coreArithmeticDef_2274
  have hsym : symbol D δ A h = (δ A * D h - δ h * D A) / (A * h) := rfl
  have hp : v (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ v 2 * v h ^ 8 := by
    have := artin_galois_le_lem_2314 v δ hap h 7
    norm_num at this
    exact this
  have hE : v ((δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g) / (2 * h ^ 8)) ≤ v g := by
    have hpos : (0 : Γ) < v (2 * h ^ 8) :=
      (Valuation.pos_iff _).mpr (mul_ne_zero h_ne_zero_hyp_556 (pow_ne_zero 8 infPlaceFinPlaceDiscrDef))
    rw [map_div₀, div_le_iff₀ hpos, Valuation.map_mul, map_pow]
    have he : δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g =
        (δ (h ^ 8 * g) - h ^ 8 * δ g - g * δ (h ^ 8)) + g * (δ (h ^ 8) - 8 * h ^ 7 * δ h) := by
      ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans (artin_galois_le_lem_1998 v δ hap (h ^ 8) g) (le_of_eq ?_)
      rw [map_pow]
      ac_rfl
    · rw [Valuation.map_mul]
      exact mul_le_mul_right hp _
  have hP : v ((δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g) / (2 * h ^ 8) * lam D c) ≤
      v 2 * v (lam D c) := by
    rw [Valuation.map_mul]
    exact mul_le_mul_left (hE.trans (h_step_hyp_11082.trans h42)) _
  have hQ : v ((δ g / 2 - 4 * A ^ 7 * δ A) * lam D c) ≤ v 2 * v (lam D c) := by
    rw [Valuation.map_mul]
    exact mul_le_mul_left hRb _
  have h_dvd_hyp_98 : v (4 * symbol D δ A h) = v (4 * A ^ 8 * symbol D δ A h) := by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, h_det_lt_hyp_2, one_pow, mul_one]
  rw [h_dvd_hyp_98, hsym, coreArithmeticDef_2274, hM]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_trans hQ (le_max_right _ _)))
  refine le_trans (Valuation.map_sub _ _ _)
    (max_le (le_max_left _ _) (le_trans hP (le_max_right _ _)))

theorem artin_galois_eq_lem_9138 {F : Type} [Field F]
    (c0 c1 matrix_linear_eq_lem_12938 g h h_step_hyp_61036 h_step_hyp_51128 h_step_hyp_26550 Dg contDerivSumDef d0 d1 d3 dg polynomialRingsDef_188 : F)
    (h0 : c0 ≠ 0) (h1 : c1 ≠ 0) (h3 : matrix_linear_eq_lem_12938 ≠ 0) (hg : c0 = g * c1) (hh : c1 = h * matrix_linear_eq_lem_12938)
    (h_eq_hyp_986 : h_step_hyp_61036 = g * h_step_hyp_51128 + c1 * Dg) (h_eq_hyp_6942 : h_step_hyp_51128 = h * h_step_hyp_26550 + matrix_linear_eq_lem_12938 * contDerivSumDef) :
    4 * (c0 * (h_step_hyp_51128 * d3 - d1 * h_step_hyp_26550) - h_step_hyp_61036 * (c1 * d3 - d1 * matrix_linear_eq_lem_12938) + d0 * (c1 * h_step_hyp_26550 - h_step_hyp_51128 * matrix_linear_eq_lem_12938)) =
      -(c0 * c1 * matrix_linear_eq_lem_12938) * (4 * ((dg * contDerivSumDef - polynomialRingsDef_188 * Dg) / (g * h)))
        - 4 * c1 * matrix_linear_eq_lem_12938 * (d0 - g * d1 - c1 * dg) * ((matrix_linear_eq_lem_12938 * h_step_hyp_51128 - c1 * h_step_hyp_26550) / (c1 * matrix_linear_eq_lem_12938))
        - 4 * matrix_linear_eq_lem_12938 * (d1 - h * d3 - matrix_linear_eq_lem_12938 * polynomialRingsDef_188) * (c0 * h_step_hyp_51128 - c1 * h_step_hyp_61036) / c1 := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact h0 (by rw [hg, zero_mul])
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by
    rintro rfl
    exact h1 (by rw [hh, zero_mul])
  subst h_eq_hyp_986
  subst h_eq_hyp_6942
  subst hg
  subst hh
  field_simp
  ring

theorem artin_galois_le_lem_3642 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) :
    v (polynomial_rings_eq_lem D δ c 2) ≤ v (c 0) * v (c 1) * v (c 3) *
      max (v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (v 8 * max (v (lam D c)) (v (mvpoly_poly_coeff_ne_zero_lem D c 0 1) / (v (c 0) * v (c 1)))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have hg : c 0 = c 0 / c 1 * c 1 := (div_mul_cancel₀ _ h1).symm
  have hh : c 1 = c 1 / c 3 * c 3 := (div_mul_cancel₀ _ h3).symm
  have h_eq_hyp_986 : D (c 0) = c 0 / c 1 * D (c 1) + c 1 * D (c 0 / c 1) := by
    have := D.leibniz (c 0 / c 1) (c 1)
    rw [div_mul_cancel₀ _ h1, smul_eq_mul, smul_eq_mul] at this
    exact this
  have h_eq_hyp_6942 : D (c 1) = c 1 / c 3 * D (c 3) + c 3 * D (c 1 / c 3) := by
    have := D.leibniz (c 1 / c 3) (c 3)
    rw [div_mul_cancel₀ _ h3, smul_eq_mul, smul_eq_mul] at this
    exact this
  have coreArithmeticDef_2274 : polynomial_rings_eq_lem D δ c 2 = -(c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3))
      - 4 * c 1 * c 3 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * lam D c
      - 4 * c 3 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) * mvpoly_poly_coeff_ne_zero_lem D c 0 1 / c 1 := by
    have key := artin_galois_eq_lem_9138 (c 0) (c 1) (c 3) (c 0 / c 1) (c 1 / c 3) (D (c 0)) (D (c 1))
      (D (c 3)) (D (c 0 / c 1)) (D (c 1 / c 3)) (δ (c 0)) (δ (c 1)) (δ (c 3)) (δ (c 0 / c 1))
      (δ (c 1 / c 3)) h0 h1 h3 hg hh h_eq_hyp_986 h_eq_hyp_6942
    have e0 : (2 : Fin 4).succAbove 0 = 0 := by decide
    have e1 : (2 : Fin 4).succAbove 1 = 1 := by decide
    have e2 : (2 : Fin 4).succAbove 2 = 3 := by decide
    rw [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three]
    simp only [Matrix.of_apply, e0, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Function.comp, symbol, lam, mvpoly_poly_coeff_ne_zero_lem]
    linear_combination key
  have val_fld_2826 : v (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) ≤ v (2 * c 0) := by
    have := hap.mul (c 0 / c 1) (c 1)
    have hm : v (c 0 / c 1) * v (c 1) = v (c 0) := by rw [← map_mul, div_mul_cancel₀ _ h1]
    rw [div_mul_cancel₀ _ h1, hm] at this
    simpa [map_mul] using this
  have val_fld_1674 : v (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) ≤ v (2 * c 1) := by
    have := hap.mul (c 1 / c 3) (c 3)
    have hm : v (c 1 / c 3) * v (c 3) = v (c 1) := by rw [← map_mul, div_mul_cancel₀ _ h3]
    rw [div_mul_cancel₀ _ h3, hm] at this
    simpa [map_mul] using this
  have hmax : ∀ x y z : F, v (x - y - z) ≤ max (max (v x) (v y)) (v z) := fun x y z =>
    le_trans (v.map_sub _ _) (max_le_max (v.map_sub _ _) le_rfl)
  rw [coreArithmeticDef_2274]
  refine le_trans (hmax _ _ _) (max_le (max_le ?_ ?_) ?_)
  · calc v (-(c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
          = v (c 0 * c 1 * c 3) * v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by
            rw [map_mul, Valuation.map_neg]
        _ = v (c 0) * v (c 1) * v (c 3) * v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by
            rw [map_mul v (c 0 * c 1), map_mul v (c 0)]
        _ ≤ _ := mul_le_mul_right (le_max_left _ _) _
  · calc v (4 * c 1 * c 3 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * lam D c)
          = v (4 * c 1 * c 3 * lam D c *
            (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1))) := by
            congr 1; ring
        _ = v (4 * c 1 * c 3 * lam D c) *
            v (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) := map_mul _ _ _
        _ ≤ v (4 * c 1 * c 3 * lam D c) * v (2 * c 0) := mul_le_mul_right val_fld_2826 _
        _ = v (c 0 * c 1 * c 3 * (8 * lam D c)) := by
            rw [← map_mul]; congr 1; ring
        _ = v (c 0) * v (c 1) * v (c 3) * (v 8 * v (lam D c)) := by simp only [map_mul]
        _ ≤ _ := mul_le_mul_right (le_max_of_le_right (mul_le_mul_right (le_max_left _ _) _)) _
  · calc v (4 * c 3 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) * mvpoly_poly_coeff_ne_zero_lem D c 0 1 / c 1)
          = v (4 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 / c 1 *
            (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3))) := by
            congr 1; ring
        _ = v (4 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 / c 1) *
            v (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) := map_mul _ _ _
        _ ≤ v (4 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 / c 1) * v (2 * c 1) := mul_le_mul_right val_fld_1674 _
        _ = v (c 0 * c 1 * c 3 * (8 * (mvpoly_poly_coeff_ne_zero_lem D c 0 1 / (c 0 * c 1)))) := by
            rw [← map_mul]; congr 1; field_simp; ring
        _ = v (c 0) * v (c 1) * v (c 3) * (v 8 * (v (mvpoly_poly_coeff_ne_zero_lem D c 0 1) / (v (c 0) * v (c 1)))) := by
            simp only [map_mul, map_div₀]
        _ ≤ _ := mul_le_mul_right (le_max_of_le_right (mul_le_mul_right (le_max_right _ _) _)) _

theorem artin_galois_eq_lem_2754 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (h3 : c 3 ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2)) :
    c 2 ^ 7 * polynomial_rings_eq_lem D δ c 3 = c 3 ^ 7 * polynomial_rings_eq_lem D δ c 2 - mvpoly_poly_coeff_ne_zero_lem D c 0 1 *
      (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) := by
  simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def]
  linear_combination (4 * (δ (c 0) * D (c 1) - δ (c 1) * D (c 0))) * heq +
    (4 * (c 0 * δ (c 1) - c 1 * δ (c 0))) * hD

theorem artin_galois_prop_lem_2684 (hR : MatrixLinearNs100) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (h2 : v 2 < 1) (hap : ConvexMeasureNs14 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (N e : Γ)
    (h0 : v (c 0) = N) (h1 : v (c 1) = N) (h3 : v (c 3) = N) (hN : 0 < N)
    (hbe : v (artinGaloisDef_44 c) ≤ v 4 * N ^ 8) (hl : v (lam D c) = e) (he : 0 < e)
    (hp : v (mvpoly_poly_coeff_ne_zero_lem D c 0 1) ≤ e * N ^ 2) (abs_exists_lem_488 : v (coreArithmeticDef_576 D δ c) ≤ v 2 * e ^ 2) :
    v (polynomial_rings_eq_lem D δ c 2) ≤ v 2 * e * N ^ 3 := by
  have h_ne_zero_hyp_608 : lam D c ≠ 0 := by
    intro h
    rw [h, map_zero] at hl
    exact (ne_of_gt he) hl.symm
  have hB := artin_galois_le_lem_3170 hR K F D v δ h2 hap c hc (h0.trans h1.symm) (by rw [h1]; exact hbe) h_ne_zero_hyp_608
  have h_step_hyp_31332 := artin_galois_le_lem_3642 D v δ hap c hc
  rw [h1, h3, hl] at hB
  rw [h0, h1, h3, hl] at h_step_hyp_31332
  have val_fld_5996 : 0 < N ^ 4 := pow_pos hN 4
  have t1 : v (coreArithmeticDef_576 D δ c) * N ^ 4 / (N ^ 4 * e) ≤ v 2 * e := by
    rw [div_le_iff₀ (mul_pos val_fld_5996 he)]
    calc v (coreArithmeticDef_576 D δ c) * N ^ 4 ≤ v 2 * e ^ 2 * N ^ 4 := mul_le_mul' abs_exists_lem_488 le_rfl
      _ = v 2 * e * (N ^ 4 * e) := by rw [pow_two]; ac_rfl
  have hS : v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤ v 2 * e :=
    le_trans hB (max_le t1 le_rfl)
  have h_dvd_hyp_98 : v (8 : F) ≤ v 2 := by
    have witt_subspace_eq_lem_2668 : (8 : F) = 2 * 4 := by norm_num
    have h4 : v (4 : F) ≤ 1 := by simpa using abs_le_lem_732 v 4
    rw [witt_subspace_eq_lem_2668, Valuation.map_mul]
    calc v 2 * v 4 ≤ v 2 * 1 := mul_le_mul' le_rfl h4
      _ = v 2 := mul_one _
  have t2 : v (mvpoly_poly_coeff_ne_zero_lem D c 0 1) / (N * N) ≤ e := by
    rw [div_le_iff₀ (mul_pos hN hN), ← pow_two]
    exact hp
  have matrix_linear_le_lem_2088 : v 8 * max e (v (mvpoly_poly_coeff_ne_zero_lem D c 0 1) / (N * N)) ≤ v 2 * e :=
    mul_le_mul' h_dvd_hyp_98 (max_le le_rfl t2)
  calc v (polynomial_rings_eq_lem D δ c 2) ≤ N * N * N * max (v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (v 8 * max e (v (mvpoly_poly_coeff_ne_zero_lem D c 0 1) / (N * N))) := h_step_hyp_31332
    _ ≤ N * N * N * (v 2 * e) := mul_le_mul' le_rfl (max_le hS matrix_linear_le_lem_2088)
    _ = v 2 * e * N ^ 3 := by rw [pow_three]; ac_rfl

theorem artin_galois_eq_lem_3398 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (hN : 0 < N) (h0 : v (c 0) = N)
    (h1 : v (c 1) = N) (h2 : v (c 2) = N) (h3 : v (c 3) = N)
    (hlt : max (v (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (v (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) <
      Finset.univ.sup fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) :
    v (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = Finset.univ.sup fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2) := by
  obtain ⟨B, hB⟩ : ∃ B, max (v (mvpoly_poly_coeff_ne_zero_lem D c 1 3)) (max (v (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (v (mvpoly_poly_coeff_ne_zero_lem D c 2 3))) = B :=
    ⟨_, rfl⟩
  have h_step_hyp_57558 : v (mvpoly_poly_coeff_ne_zero_lem D c 1 3) ≤ B := hB ▸ le_max_left _ _
  have h_mem_hyp_3832 : v (mvpoly_poly_coeff_ne_zero_lem D c 0 1) ≤ B := hB ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have h_step_hyp_11814 : v (mvpoly_poly_coeff_ne_zero_lem D c 2 3) ≤ B := hB ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  have cancel : ∀ x y : Γ, N * x ≤ N * y → x ≤ y := fun x y h =>
    not_lt.mp fun hxy => not_le.mpr (mul_lt_mul_of_pos_left hxy hN) h
  have hanti : ∀ i j, v (mvpoly_poly_coeff_ne_zero_lem D c j i) = v (mvpoly_poly_coeff_ne_zero_lem D c i j) := by
    intro i j
    have e : mvpoly_poly_coeff_ne_zero_lem D c j i = -mvpoly_poly_coeff_ne_zero_lem D c i j := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
    rw [e, Valuation.map_neg]
  have hz : ∀ i, v (mvpoly_poly_coeff_ne_zero_lem D c i i) ≤ B := fun i => by
    have e : mvpoly_poly_coeff_ne_zero_lem D c i i = 0 := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
    rw [e, map_zero]
    exact zero_le'
  have h_step_hyp_32720 : c 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 3 = c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 + c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
  have matrix_linear_eq_lem_13658 : c 3 * mvpoly_poly_coeff_ne_zero_lem D c 1 2 = c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 - c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
  have h_step_hyp_28290 : c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 2 = c 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 3 - c 0 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
  have h_step_hyp_47420 : v (mvpoly_poly_coeff_ne_zero_lem D c 0 3) ≤ B := by
    apply cancel
    calc N * v (mvpoly_poly_coeff_ne_zero_lem D c 0 3) = v (c 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 3) := by rw [Valuation.map_mul, h1]
      _ = v (c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 + c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) := by rw [h_step_hyp_32720]
      _ ≤ max (v (c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 3)) (v (c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1)) := Valuation.map_add _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h0];           exact mul_le_mul' le_rfl h_step_hyp_57558)
          (by rw [Valuation.map_mul, h3]; exact mul_le_mul'         le_rfl h_mem_hyp_3832)
  have matrix_linear_eq_zero_lem_1566 : v (mvpoly_poly_coeff_ne_zero_lem D c 1 2) ≤ B := by
    apply cancel
    calc N * v (mvpoly_poly_coeff_ne_zero_lem D c 1 2) = v (c 3 * mvpoly_poly_coeff_ne_zero_lem D c 1 2) := by rw [Valuation.map_mul, h3]
      _ = v (c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 - c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3) := by rw [matrix_linear_eq_lem_13658]
      _ ≤ max (v (c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3)) (v (c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3)) := Valuation.map_sub _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h2];           exact mul_le_mul' le_rfl h_step_hyp_57558)
          (by rw [Valuation.map_mul, h1]; exact mul_le_mul'         le_rfl h_step_hyp_11814)
  have h_step_hyp_56754 : v (mvpoly_poly_coeff_ne_zero_lem D c 0 2) ≤ B := by
    apply cancel
    calc N * v (mvpoly_poly_coeff_ne_zero_lem D c 0 2) = v (c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 2) := by rw [Valuation.map_mul, h3]
      _ = v (c 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 3 - c 0 * mvpoly_poly_coeff_ne_zero_lem D c 2 3) := by rw [h_step_hyp_28290]
      _ ≤ max (v (c 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 3)) (v (c 0 * mvpoly_poly_coeff_ne_zero_lem D c 2 3)) := Valuation.map_sub _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h2];           exact mul_le_mul' le_rfl h_step_hyp_47420)
          (by rw [Valuation.map_mul, h0]; exact mul_le_mul'         le_rfl h_step_hyp_11814)
  have core_arithmetic_eq_lem_7230 : ∀ i j, v (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ B := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hz _
      | exact h_mem_hyp_3832 | exact h_step_hyp_11814 | exact h_step_hyp_57558 | exact h_step_hyp_47420 | exact matrix_linear_eq_zero_lem_1566 | exact h_step_hyp_56754
      | (rw [hanti]; first
          | exact h_mem_hyp_3832 | exact h_step_hyp_11814 | exact h_step_hyp_57558 | exact h_step_hyp_47420 | exact matrix_linear_eq_zero_lem_1566 | exact h_step_hyp_56754)
  have val_fld_5832 : (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) ≤ B :=
    Finset.sup_le fun q _ => core_arithmetic_eq_lem_7230 q.1 q.2
  refine le_antisymm (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
    (Finset.mem_univ (1, 3))) ?_
  by_contra h
  push_neg at h
  rw [← hB] at val_fld_5832
  exact lt_irrefl _ (lt_of_le_of_lt val_fld_5832 (max_lt h hlt))

theorem artin_galois_prop_lem_290 (hR : MatrixLinearNs100) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : ConvexMeasureNs14 2 v δ) (c : Fin 4 → F) (hc : CoreArithmeticOneNs D c) (hem : IsCoreArithmeticEqPred v c = 1)
    (h_step_hyp_8160 : IsCoreArithmeticEqPred v (core_arithmetic_prop_lem_170 c) = 1) (hnb : absDef v c < 1) (hnn : polynomial_rings_eq_lem_2 D v c < tensor_liouville_eq_lem D v c)
    (h_le_hyp_13234 : IsCoreArithmeticLtPred20 D v δ c ≤ (v 2 * tensor_liouville_eq_lem D v c ^ 2) ^ 2)
    (h_lt_hyp_994 : IsCoreArithmeticLtPred20 D v δ (core_arithmetic_prop_lem_170 c) ≤ (v 2 * tensor_liouville_eq_lem D v c ^ 2) ^ 2) :
    mvpolyPolySumDef_62 D v δ c 0 ≤ v 2 * tensor_liouville_eq_lem D v c ∧ mvpolyPolySumDef_62 D v δ c 2 ≤ v 2 * tensor_liouville_eq_lem D v c := by
  have hn : ∀ a : Fin 4 → F,
      norm_le_lem v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) := fun a => artin_galois_lt_lem_378
  obtain ⟨N, hN⟩ : ∃ N, norm_le_lem v c = N := ⟨_, rfl⟩
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have val_fld_4070 : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have h_lt_hyp_628 : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm val_fld_4070)
  have h_ne_zero_hyp_598 := hem
  rw [IsCoreArithmeticEqPred, hN] at h_ne_zero_hyp_598
  have h_step_hyp_18046 := h_step_hyp_8160
  rw [IsCoreArithmeticEqPred, artin_galois_eq_lem_6618, hN] at h_step_hyp_18046
  have e0 : core_arithmetic_prop_lem_170 c 0 = c 2 := rfl
  have e1 : core_arithmetic_prop_lem_170 c 1 = c 3 := rfl
  rw [e0, e1] at h_step_hyp_18046
  have h_ne_zero_hyp_1982 := hnb
  rw [absDef, hN] at h_ne_zero_hyp_1982
  have h_step_hyp_58120 : max (v (c 0)) (v (c 1)) = N := (div_eq_one_iff_eq val_fld_4070).mp h_ne_zero_hyp_598
  have h_le_hyp_10670 : max (v (c 2)) (v (c 3)) = N := (div_eq_one_iff_eq val_fld_4070).mp h_step_hyp_18046
  have h_step_hyp_18446 : v (artinGaloisDef_44 c) < N ^ 8 := (div_lt_one₀ (pow_pos h_lt_hyp_628 8)).mp h_ne_zero_hyp_1982
  have h_step_hyp_46502 : c 2 ^ 8 - c 3 ^ 8 = artinGaloisDef_44 c := by
    simp only [artinGaloisDef_44]; linear_combination (-1 : F) * hc.eq
  obtain ⟨h_le_hyp_7226, h_le_hyp_6678, -⟩ := artin_galois_lt_lem_888 v h2 (c 0) (c 1) N hc1 h_step_hyp_58120 h_step_hyp_18446
  obtain ⟨h_step_hyp_18246, h_step_hyp_5782, -⟩ := artin_galois_lt_lem_888 v h2 (c 2) (c 3) N hc3 h_le_hyp_10670 (by rw [h_step_hyp_46502]; exact h_step_hyp_18446)
  obtain ⟨M, hM⟩ : ∃ M, (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) = M :=
    ⟨_, rfl⟩
  have hep : tensor_liouville_eq_lem D v c = M / N ^ 2 := by rw [tensor_liouville_eq_lem, hN, hM]
  have hsup : ∀ i j, v (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ M := fun i j => hM ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) (Finset.mem_univ (i, j))
  have h_le_hyp_5474 : max (v (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (v (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) < M := by
    have h := hnn
    rw [polynomial_rings_eq_lem_2, hep, hN, div_lt_div_iff₀ (pow_pos h_lt_hyp_628 2) (pow_pos h_lt_hyp_628 2)] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have prop_fld_1538 : 0 < M := lt_of_le_of_lt zero_le' h_le_hyp_5474
  have hE : 0 < tensor_liouville_eq_lem D v c := by rw [hep]; exact div_pos prop_fld_1538 (pow_pos h_lt_hyp_628 2)
  have h_exp_hyp_50 : M = tensor_liouville_eq_lem D v c * N ^ 2 := (div_eq_iff (pow_ne_zero 2 val_fld_4070)).mp hep.symm
  have h_le_hyp_10920 : v (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = M := by
    rw [← hM]
    exact artin_galois_eq_lem_3398 D v c N h_lt_hyp_628 h_le_hyp_7226 h_le_hyp_6678 h_step_hyp_18246 h_step_hyp_5782 (hM ▸ h_le_hyp_5474)
  have h4 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  have hpos : coreArithmeticDef D v c ≤ IsCoreArithmeticLtPred20 D v δ c := by
    unfold IsCoreArithmeticLtPred20; exact le_trans (le_max_right _ _) (le_max_left _ _)
  simp only [coreArithmeticDef, hem, one_pow, one_mul, mul_one] at hpos
  have h_le_hyp_1818 : absDef v c ≤ v 4 := by
    by_contra hb
    push_neg at hb
    have polynomial_rings_eq_lem_496 : 0 < absDef v c := lt_of_le_of_lt zero_le' hb
    rw [max_eq_left hb.le, div_le_iff₀ polynomial_rings_eq_lem_496] at hpos
    have : tensor_liouville_eq_lem D v c ^ 4 * absDef v c ^ 2 < tensor_liouville_eq_lem D v c ^ 4 * absDef v c ^ 2 := by
      calc tensor_liouville_eq_lem D v c ^ 4 * absDef v c ^ 2 ≤ IsCoreArithmeticLtPred20 D v δ c * absDef v c := hpos
        _ ≤ (v 2 * tensor_liouville_eq_lem D v c ^ 2) ^ 2 * absDef v c := mul_le_mul' h_le_hyp_13234 le_rfl
        _ = v 4 * tensor_liouville_eq_lem D v c ^ 4 * absDef v c := by rw [mul_pow, h4, ← pow_mul]
        _ < absDef v c * tensor_liouville_eq_lem D v c ^ 4 * absDef v c := by
            refine mul_lt_mul_of_pos_right ?_ polynomial_rings_eq_lem_496
            exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
        _ = tensor_liouville_eq_lem D v c ^ 4 * absDef v c ^ 2 := by rw [mul_comm (absDef v c), mul_assoc, ← pow_two]
    exact lt_irrefl _ this
  have h_step_hyp_10574 : v (artinGaloisDef_44 c) ≤ v 4 * N ^ 8 := by
    have h := h_le_hyp_1818
    rw [absDef, hN, div_le_iff₀ (pow_pos h_lt_hyp_628 8)] at h
    exact h
  have sq_le : ∀ x y : Γ, x ^ 2 ≤ y ^ 2 → x ≤ y := fun x y h =>
    not_lt.mp fun hlt => not_le.mpr (pow_lt_pow_left₀ hlt zero_le' (by norm_num)) h
  have abs_exists_lem_488 : v (coreArithmeticDef_576 D δ c) ≤ v 2 * tensor_liouville_eq_lem D v c ^ 2 := by
    apply sq_le
    refine le_trans ?_ h_le_hyp_13234
    unfold IsCoreArithmeticLtPred20
    rw [if_pos (by rw [hem, one_pow]; exact hnb)]
    exact le_max_right _ _
  have h_step_hyp_30908 : artinGaloisDef_44 (core_arithmetic_prop_lem_170 c) = artinGaloisDef_44 c := by rw [← h_step_hyp_46502]; rfl
  have h_le_hyp_12412 : absDef v (core_arithmetic_prop_lem_170 c) = absDef v c := by rw [absDef, absDef, h_step_hyp_30908, artin_galois_eq_lem_6618]
  have h_step_hyp_33642 : v (coreArithmeticDef_576 D δ (core_arithmetic_prop_lem_170 c)) ≤ v 2 * tensor_liouville_eq_lem D v c ^ 2 := by
    apply sq_le
    refine le_trans ?_ h_lt_hyp_994
    unfold IsCoreArithmeticLtPred20
    rw [if_pos (by rw [h_step_hyp_8160, one_pow, h_le_hyp_12412]; exact hnb)]
    exact le_max_right _ _
  have val_fld_4140 : v (lam D c) = tensor_liouville_eq_lem D v c := by
    have e : mvpoly_poly_coeff_ne_zero_lem D c 3 1 = -mvpoly_poly_coeff_ne_zero_lem D c 1 3 := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
    rw [lam, Valuation.map_div, Valuation.map_mul, e, Valuation.map_neg, h_le_hyp_6678, h_step_hyp_5782, h_le_hyp_10920, hep,
      pow_two]
  have h_le_hyp_1944 : v (lam D (core_arithmetic_prop_lem_170 c)) = tensor_liouville_eq_lem D v c := by
    rw [lam, Valuation.map_div, Valuation.map_mul]
    show v (mvpoly_poly_coeff_ne_zero_lem D c 1 3) / (v (c 3) * v (c 1)) = _
    rw [h_step_hyp_5782, h_le_hyp_6678, h_le_hyp_10920, hep, pow_two]
  have h_step_hyp_61688 : ∀ i, core_arithmetic_prop_lem_170 c i ≠ 0 := by
    intro i
    fin_cases i
    exacts [hc.ne 2, hc.ne 3, hc.ne 0, hc.ne 1]
  have hmi : polynomial_rings_eq_lem D δ (core_arithmetic_prop_lem_170 c) 2 = polynomial_rings_eq_lem D δ c 0 := by
    have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
    have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
    have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
    have t0 : (0 : Fin 4).succAbove 0 = 1 := by decide
    have t1 : (0 : Fin 4).succAbove 1 = 2 := by decide
    have t2 : (0 : Fin 4).succAbove 2 = 3 := by decide
    simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Matrix.of_apply, s0, s1, s2, t0, t1, t2,
      Function.comp_apply]
    have a0 : core_arithmetic_prop_lem_170 c 0 = c 2 := rfl
    have a1 : core_arithmetic_prop_lem_170 c 1 = c 3 := rfl
    have a3 : core_arithmetic_prop_lem_170 c 3 = c 1 := rfl
    simp only [a0, a1, a3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    ring
  have log_sum_prod_exists_lem := artin_galois_prop_lem_2684 hR K F D v δ h2 hap c hc.ne N (tensor_liouville_eq_lem D v c) h_le_hyp_7226 h_le_hyp_6678 h_step_hyp_5782 h_lt_hyp_628 h_step_hyp_10574
    val_fld_4140 hE (le_trans (le_max_left _ _) (le_of_lt (h_exp_hyp_50 ▸ h_le_hyp_5474))) abs_exists_lem_488
  have m0 := artin_galois_prop_lem_2684 hR K F D v δ h2 hap (core_arithmetic_prop_lem_170 c) h_step_hyp_61688 N (tensor_liouville_eq_lem D v c) h_step_hyp_18246 h_step_hyp_5782 h_le_hyp_6678 h_lt_hyp_628
    (by rw [h_step_hyp_30908]; exact h_step_hyp_10574) h_le_hyp_1944 hE
    (le_trans (le_max_right _ _) (le_of_lt (h_exp_hyp_50 ▸ h_le_hyp_5474))) h_step_hyp_33642
  rw [hmi] at m0
  constructor
  · rw [mvpolyPolySumDef_62, hN, div_le_iff₀ (pow_pos h_lt_hyp_628 3)]
    exact m0
  · rw [mvpolyPolySumDef_62, hN, div_le_iff₀ (pow_pos h_lt_hyp_628 3)]
    exact log_sum_prod_exists_lem

theorem artin_galois_le_lem_1278 {x y z : Γ} (hz : 0 < z) (h : z * x ≤ z * y) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_left hxy hz))

theorem artin_galois_le_lem_2840 {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (pow_lt_pow_left₀ hxy zero_le' (by norm_num)))

theorem artin_galois_le_lem_3600 {F : Type} [Field F] (v : Valuation F Γ) (x u : F) (U : Γ)
    (hu : v u ≤ U) (h : v (x * (x + 2 * u)) ≤ (v 2 * U) ^ 2) : v x ≤ v 2 * U := by
  by_contra hx
  rw [not_le] at hx
  have h2u : v (2 * u) < v x := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hu) hx
  rw [Valuation.map_mul, Valuation.map_add_eq_of_lt_left _ h2u, ← pow_two] at h
  exact absurd h (not_le.mpr (pow_lt_pow_left₀ hx zero_le' (by norm_num)))

theorem artin_galois_le_lem_1040 {x y z : Γ} (hz : 0 < z) (h : x * z ≤ y * z) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right hxy hz))

theorem artin_galois_prop_lem_1636 (hR : MatrixLinearNs100) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (h2 : v 2 < 1) (hap : ConvexMeasureNs14 2 v δ) (c : Fin 4 → F) (hc : CoreArithmeticOneNs D c) (hem : IsCoreArithmeticEqPred v c < 1)
    (hpn : suppCoeffSumDef_2 D v c < IsCoreArithmeticEqPred v c * tensor_liouville_eq_lem D v c)
    (h_le_hyp_13234 : IsCoreArithmeticLtPred20 D v δ c ≤ (v 2 * (IsCoreArithmeticEqPred v c * tensor_liouville_eq_lem D v c) ^ 2) ^ 2)
    (h_eq_hyp_6070 : v 4 * (IsCoreArithmeticEqPred v c * tensor_liouville_eq_lem D v c) ^ 2 < polynomial_rings_eq_lem_2 D v c * tensor_liouville_eq_lem D v c)
    (h13 : v (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = tensor_liouville_eq_lem D v c * norm_le_lem v c ^ 2) :
    absDef v c ≤ v 4 * IsCoreArithmeticEqPred v c ^ 8 ∧ v (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < v (mvpoly_poly_coeff_ne_zero_lem D c 0 1) ∧
      mvpolyPolySumDef_62 D v δ c 2 ≤ v 2 * (IsCoreArithmeticEqPred v c * tensor_liouville_eq_lem D v c) ∧
      mvpolyPolySumDef_62 D v δ c 3 ≤ v 2 * (IsCoreArithmeticEqPred v c * tensor_liouville_eq_lem D v c) := by
  have := artin_galois_prop_lem_2888 (K := K) (F := F)
  have hn : norm_le_lem v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := artin_galois_lt_lem_378
  have h_lt_hyp_114 : coreArithmeticDef D v c ≤ IsCoreArithmeticLtPred20 D v δ c := by
    unfold IsCoreArithmeticLtPred20; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h_lt_hyp_1720 : absDef v c < IsCoreArithmeticEqPred v c ^ 8 → v (coreArithmeticDef_576 D δ c) ^ 2 ≤ IsCoreArithmeticLtPred20 D v δ c := by
    intro h; unfold IsCoreArithmeticLtPred20; rw [if_pos h]; exact le_max_right _ _
  obtain ⟨N, hN⟩ : ∃ N, norm_le_lem v c = N := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, max (v (c 0)) (v (c 1)) = m := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, IsCoreArithmeticEqPred v c = e := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, tensor_liouville_eq_lem D v c = E := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, v (mvpoly_poly_coeff_ne_zero_lem D c 0 1) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, v (mvpoly_poly_coeff_ne_zero_lem D c 2 3) = b := ⟨_, rfl⟩
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hmp : 0 < m := by
    rw [← hm]; exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1) (le_max_right _ _)
  have h_eq_hyp_6362 : m ≤ N := by rw [← hm, ← hN, hn]; exact le_max_left _ _
  have h_lt_hyp_628 : 0 < N := lt_of_lt_of_le hmp h_eq_hyp_6362
  have hmN : m < N := by
    rw [IsCoreArithmeticEqPred, hm, hN] at hem; exact (div_lt_one₀ h_lt_hyp_628).mp hem
  have h_step_hyp_53228 : m = e * N := by rw [← he, IsCoreArithmeticEqPred, hm, hN, div_mul_cancel₀ _ (ne_of_gt h_lt_hyp_628)]
  have hep : 0 < e := by rw [← he, IsCoreArithmeticEqPred, hm, hN]; exact div_pos hmp h_lt_hyp_628
  have matrix_linear_eq_lem_4296 : (0 : Γ) < v 2 := (Valuation.pos_iff _).mpr two_ne_zero
  have h4 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  have h_dvd_hyp_98 : v 8 = v 2 ^ 3 := by rw [← map_pow]; norm_num
  have h_lt_hyp_1026 : v 4 < 1 := by
    rw [h4, pow_two]
    calc v 2 * v 2 < 1 * v 2 := mul_lt_mul_of_pos_right h2 matrix_linear_eq_lem_4296
      _ = v 2 := one_mul _
      _ < 1 := h2
  have ha0 : 0 < a := by rw [← ha]; exact (Valuation.pos_iff _).mpr (hc.core_arithmetic_exists_lem_1016 0 1 (by decide))
  have polynomial_rings_eq_lem_496 : 0 < b := by rw [← hb]; exact (Valuation.pos_iff _).mpr (hc.core_arithmetic_exists_lem_1016 2 3 (by decide))
  have h_eq_hyp_2564 : v (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = E * N ^ 2 := by rw [h13, hE, hN]
  have h_eq_hyp_6414 : 0 < E := by
    have h := (Valuation.pos_iff v).mpr (hc.core_arithmetic_exists_lem_1016 1 3 (by decide))
    rw [h_eq_hyp_2564] at h
    exact lt_of_le_of_ne zero_le' (fun h0 => by rw [← h0, zero_mul] at h; exact lt_irrefl _ h)
  rw [he, hE] at hpn h_le_hyp_13234 h_eq_hyp_6070
  rw [he] at h_lt_hyp_1720
  rw [he, hE]
  have hB1 : absDef v c ≤ v 4 * e ^ 8 := by
    by_contra hlt
    rw [not_le] at hlt
    have h_ne_zero_hyp_44 : 0 < absDef v c := lt_of_le_of_lt zero_le' hlt
    have h := h_lt_hyp_114.trans h_le_hyp_13234
    rw [coreArithmeticDef, he, hE, max_eq_left hlt.le, div_le_iff₀ (mul_pos (pow_pos hep 4) h_ne_zero_hyp_44)] at h
    have e1 : (v 2 * (e * E) ^ 2) ^ 2 * (e ^ 4 * absDef v c) =
        E ^ 4 * absDef v c * (v 4 * e ^ 8) := by
      rw [h4, show e ^ 8 = e ^ 4 * e ^ 4 from pow_add e 4 4]
      simp only [mul_pow, ← pow_mul, Nat.reduceMul, mul_comm, mul_assoc, mul_left_comm]
    rw [e1] at h
    have h' : E ^ 4 * absDef v c * absDef v c ≤ E ^ 4 * absDef v c * (v 4 * e ^ 8) :=
      calc E ^ 4 * absDef v c * absDef v c = E ^ 4 * absDef v c ^ 2 := by rw [mul_assoc, ← pow_two]
        _ ≤ _ := h
    exact absurd h' (not_le.mpr (mul_lt_mul_of_pos_left hlt (mul_pos (pow_pos h_eq_hyp_6414 4) h_ne_zero_hyp_44)))

  have h_lt_hyp_1134 : absDef v c < e ^ 8 :=
    lt_of_le_of_lt hB1 (by
      calc v 4 * e ^ 8 < 1 * e ^ 8 := mul_lt_mul_of_pos_right h_lt_hyp_1026 (pow_pos hep 8)
        _ = e ^ 8 := one_mul _)
  have hbe : v (artinGaloisDef_44 c) ≤ v 4 * m ^ 8 := by
    have h := hB1
    rw [absDef, hN, div_le_iff₀ (pow_pos h_lt_hyp_628 8)] at h
    rw [h_step_hyp_53228, mul_pow, ← mul_assoc]; exact h
  have h_step_hyp_18446 : v (artinGaloisDef_44 c) < m ^ 8 :=
    lt_of_le_of_lt hbe (by
      calc v 4 * m ^ 8 < 1 * m ^ 8 := mul_lt_mul_of_pos_right h_lt_hyp_1026 (pow_pos hmp 8)
        _ = m ^ 8 := one_mul _)
  have h_step_hyp_46502 : c 2 ^ 8 - c 3 ^ 8 = artinGaloisDef_44 c := by
    simp only [artinGaloisDef_44]; linear_combination (-1 : F) * hc.eq
  obtain ⟨h_step_hyp_12838, h_eq_hyp_3992, -⟩ := artin_galois_lt_lem_888 v h2 (c 0) (c 1) m hc1 hm h_step_hyp_18446
  have h_step_hyp_57344 : max (v (c 2)) (v (c 3)) = N := by
    rcases le_total m (max (v (c 2)) (v (c 3))) with h | h
    · rw [← hN, hn, hm, max_eq_right h]
    · exfalso; rw [← hN, hn, hm, max_eq_left h] at hmN; exact lt_irrefl _ hmN
  obtain ⟨h_step_hyp_18246, h_step_hyp_5782, -⟩ := artin_galois_lt_lem_888 v h2 (c 2) (c 3) N hc3 h_step_hyp_57344 (by
    rw [h_step_hyp_46502]; exact h_step_hyp_18446.trans (pow_lt_pow_left₀ hmN zero_le' (by norm_num)))
  have h_step_hyp_33912 : v 4 * m ^ 2 * E < max a b := by
    rw [polynomial_rings_eq_lem_2, hN, ha, hb, div_mul_eq_mul_div, lt_div_iff₀ (pow_pos h_lt_hyp_628 2)] at h_eq_hyp_6070
    have e1 : v 4 * (e * E) ^ 2 * N ^ 2 = v 4 * m ^ 2 * E * E := by
      rw [h_step_hyp_53228]; simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
    rw [e1] at h_eq_hyp_6070
    exact lt_of_mul_lt_mul_right h_eq_hyp_6070 zero_le'
  have hsum : c 2 ^ 7 * c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 =
      c 0 ^ 7 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 + artinGaloisDef_44 c * mvpoly_poly_coeff_ne_zero_lem D c 1 3 := by
    linear_combination artin_galois_eq_lem_8368 D c hc.eq
  have zmodDef_48 : N ^ 7 * m * b ≤ max (m ^ 7 * N * a) (v (artinGaloisDef_44 c) * (E * N ^ 2)) := by
    have h := Valuation.map_add v (c 0 ^ 7 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) (artinGaloisDef_44 c * mvpoly_poly_coeff_ne_zero_lem D c 1 3)
    rw [← hsum] at h
    simpa only [Valuation.map_mul, map_pow, h_step_hyp_18246, h_eq_hyp_3992, h_step_hyp_12838, h_step_hyp_5782, h_eq_hyp_2564, ha, hb] using h
  have hab : b < a := by
    by_contra hba
    rw [not_lt] at hba
    rw [max_eq_right hba] at h_step_hyp_33912
    rcases le_max_iff.mp zmodDef_48 with h | h
    · have h1 : m ^ 7 * N * a ≤ m ^ 7 * N * b := mul_le_mul' le_rfl hba
      have h3 : m ^ 7 * N * b < N ^ 7 * m * b := by
        have e1 : m ^ 7 * N * b = m ^ 6 * (m * N * b) := by
          rw [show m ^ 7 = m ^ 6 * m from pow_succ m 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        have e2 : N ^ 7 * m * b = N ^ 6 * (m * N * b) := by
          rw [show N ^ 7 = N ^ 6 * N from pow_succ N 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        rw [e1, e2]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hmN zero_le' (by norm_num))
          (mul_pos (mul_pos hmp h_lt_hyp_628) polynomial_rings_eq_lem_496)
      exact lt_irrefl _ (lt_of_le_of_lt (h.trans h1) h3)
    · have h1 : v (artinGaloisDef_44 c) * (E * N ^ 2) ≤ v 4 * m ^ 8 * (E * N ^ 2) := mul_le_mul' hbe le_rfl
      have e1 : v 4 * m ^ 8 * (E * N ^ 2) = v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) := by
        rw [show m ^ 8 = m ^ 2 * m ^ 6 from pow_add m 2 6,
          show m ^ 6 = m ^ 5 * m from pow_succ m 5]; simp only [mul_comm, mul_assoc, mul_left_comm]
      have e2 : N ^ 7 * m * b = b * (N ^ 5 * (m * N ^ 2)) := by
        rw [show N ^ 7 = N ^ 5 * N ^ 2 from pow_add N 5 2]
        simp only [mul_comm, mul_assoc, mul_left_comm]
      have h3 : v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) < b * (N ^ 5 * (m * N ^ 2)) :=
        calc v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) < b * (m ^ 5 * (m * N ^ 2)) :=
              mul_lt_mul_of_pos_right h_step_hyp_33912
                (mul_pos (pow_pos hmp 5) (mul_pos hmp (pow_pos h_lt_hyp_628 2)))
          _ ≤ b * (N ^ 5 * (m * N ^ 2)) :=
              mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left₀ zero_le' hmN.le 5) le_rfl)
      rw [← e1, ← e2] at h3
      exact lt_irrefl _ (lt_of_le_of_lt (h.trans h1) h3)

  have h_le_hyp_4022 : lam D c ≠ 0 := by
    simp only [lam]; exact div_ne_zero (hc.core_arithmetic_exists_lem_1016 3 1 (by decide)) (mul_ne_zero hc1 hc3)
  have h31 : v (mvpoly_poly_coeff_ne_zero_lem D c 3 1) = E * N ^ 2 := by
    have e : mvpoly_poly_coeff_ne_zero_lem D c 3 1 = -mvpoly_poly_coeff_ne_zero_lem D c 1 3 := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
    rw [e, Valuation.map_neg, h_eq_hyp_2564]
  obtain ⟨L, hL⟩ : ∃ L, v (lam D c) = L := ⟨_, rfl⟩
  have hLp : 0 < L := by rw [← hL]; exact (Valuation.pos_iff _).mpr h_le_hyp_4022
  have h_log_supp_eq_hyp : m * L = E * N := by
    have h : L * (m * N) = E * N ^ 2 := by
      rw [← hL, lam, Valuation.map_div, Valuation.map_mul, h31, h_eq_hyp_3992, h_step_hyp_5782,
        div_mul_cancel₀ _ (mul_ne_zero (ne_of_gt hmp) (ne_of_gt h_lt_hyp_628))]
    apply mul_right_cancel₀ (ne_of_gt h_lt_hyp_628)
    calc m * L * N = L * (m * N) := by simp only [mul_comm, mul_assoc, mul_left_comm]
      _ = E * N ^ 2 := h
      _ = E * N * N := by rw [pow_two, mul_assoc]
  have h_step_hyp_22772 : v (coreArithmeticDef_576 D δ c) ≤ v 2 * (e * E) ^ 2 :=
    artin_galois_le_lem_2840 ((h_lt_hyp_1720 h_lt_hyp_1134).trans h_le_hyp_13234)
  have h_step_hyp_34126 : v (coreArithmeticDef_576 D δ c) * N ^ 2 ≤ v 2 * m ^ 2 * E ^ 2 :=
    calc v (coreArithmeticDef_576 D δ c) * N ^ 2 ≤ v 2 * (e * E) ^ 2 * N ^ 2 := mul_le_mul' h_step_hyp_22772 le_rfl
      _ = v 2 * m ^ 2 * E ^ 2 := by
        rw [h_step_hyp_53228]; simp only [mul_pow, mul_comm, mul_assoc, mul_left_comm]
  have hB := artin_galois_le_lem_3170 hR K F D v δ h2 hap c hc.ne (h_step_hyp_12838.trans h_eq_hyp_3992.symm)
    (by rw [h_eq_hyp_3992]; exact hbe) h_le_hyp_4022
  obtain ⟨PolynomialRingsNs136, val_fld_1558⟩ : ∃ PolynomialRingsNs136, v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) = PolynomialRingsNs136 := ⟨_, rfl⟩
  rw [h_step_hyp_5782, h_eq_hyp_3992, hL, val_fld_1558] at hB
  have h_le_hyp_5492 : m * PolynomialRingsNs136 ≤ v 2 * E * N := by
    rcases le_max_iff.mp hB with h | h
    · have h' : m * PolynomialRingsNs136 * (m ^ 4 * L) ≤ v 2 * E * N * (m ^ 4 * L) :=
        calc m * PolynomialRingsNs136 * (m ^ 4 * L)
            ≤ m * (v (coreArithmeticDef_576 D δ c) * N ^ 4 / (m ^ 4 * L)) * (m ^ 4 * L) :=
              mul_le_mul' (mul_le_mul' le_rfl h) le_rfl
          _ = m * (v (coreArithmeticDef_576 D δ c) * N ^ 4) := by
              rw [mul_assoc m, div_mul_cancel₀ _ (ne_of_gt (mul_pos (pow_pos hmp 4) hLp))]
          _ = (m * N ^ 2) * (v (coreArithmeticDef_576 D δ c) * N ^ 2) := by
              rw [show N ^ 4 = N ^ 2 * N ^ 2 from pow_add N 2 2]
              simp only [mul_comm, mul_assoc, mul_left_comm]
          _ ≤ (m * N ^ 2) * (v 2 * m ^ 2 * E ^ 2) := mul_le_mul' le_rfl h_step_hyp_34126
          _ = v 2 * E * N * (m ^ 3 * (E * N)) := by
              rw [show m ^ 3 = m ^ 2 * m from pow_succ m 2, pow_two E, pow_two N]
              simp only [mul_comm, mul_assoc, mul_left_comm]
          _ = v 2 * E * N * (m ^ 4 * L) := by
              rw [← h_log_supp_eq_hyp, show m ^ 4 = m ^ 3 * m from pow_succ m 3]
              simp only [mul_comm, mul_assoc, mul_left_comm]
      exact artin_galois_le_lem_1040 (mul_pos (pow_pos hmp 4) hLp) h'
    · calc m * PolynomialRingsNs136 ≤ m * (v 2 * L) := mul_le_mul' le_rfl h
        _ = v 2 * (m * L) := by simp only [mul_comm, mul_assoc, mul_left_comm]
        _ = v 2 * E * N := by rw [h_log_supp_eq_hyp, mul_assoc]
  have hpa : a < m * E * N := by
    rw [suppCoeffSumDef_2, hN, ha, div_lt_iff₀ (pow_pos h_lt_hyp_628 2)] at hpn
    calc a < e * E * N ^ 2 := hpn
      _ = m * E * N := by rw [h_step_hyp_53228, pow_two]; simp only [mul_comm, mul_assoc, mul_left_comm]
  have hC := artin_galois_le_lem_3642 D v δ hap c hc.ne
  rw [h_step_hyp_12838, h_eq_hyp_3992, h_step_hyp_5782, val_fld_1558, hL, ha] at hC
  have h_le_hyp_3964 : v 8 ≤ v 2 := by
    rw [h_dvd_hyp_98, pow_succ]
    calc v 2 ^ 2 * v 2 ≤ 1 * v 2 := mul_le_mul' (by rw [← h4]; exact h_lt_hyp_1026.le) le_rfl
      _ = v 2 := one_mul _
  have hmM : m * max PolynomialRingsNs136 (v 8 * max L (a / (m * m))) ≤ v 2 * E * N := by
    rcases max_choice PolynomialRingsNs136 (v 8 * max L (a / (m * m))) with h | h <;> rw [h]
    · exact h_le_hyp_5492
    · rcases max_choice L (a / (m * m)) with h' | h' <;> rw [h']
      · calc m * (v 8 * L) ≤ m * (v 2 * L) := mul_le_mul' le_rfl (mul_le_mul' h_le_hyp_3964 le_rfl)
          _ = v 2 * (m * L) := by simp only [mul_comm, mul_assoc, mul_left_comm]
          _ = v 2 * E * N := by rw [h_log_supp_eq_hyp, mul_assoc]
      · have h'' : m * (v 8 * (a / (m * m))) * m ≤ v 2 * E * N * m :=
          calc m * (v 8 * (a / (m * m))) * m ≤ m * (v 2 * (a / (m * m))) * m :=
                mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' h_le_hyp_3964 le_rfl)) le_rfl
            _ = v 2 * (a / (m * m) * (m * m)) := by simp only [mul_comm, mul_assoc, mul_left_comm]
            _ = v 2 * a := by rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos hmp hmp))]
            _ ≤ v 2 * (m * E * N) := mul_le_mul' le_rfl hpa.le
            _ = v 2 * E * N * m := by simp only [mul_comm, mul_assoc, mul_left_comm]
        exact artin_galois_le_lem_1040 hmp h''
  have val_fld_6406 : v (polynomial_rings_eq_lem D δ c 2) ≤ v 2 * m * E * N ^ 2 :=
    calc v (polynomial_rings_eq_lem D δ c 2) ≤ m * m * N * max PolynomialRingsNs136 (v 8 * max L (a / (m * m))) := hC
      _ = (m * N) * (m * max PolynomialRingsNs136 (v 8 * max L (a / (m * m)))) := by
        simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ (m * N) * (v 2 * E * N) := mul_le_mul' le_rfl hmM
      _ = v 2 * m * E * N ^ 2 := by rw [pow_two]; simp only [mul_comm, mul_assoc, mul_left_comm]
  have hconv : ∀ x : F, v x ≤ v 2 * m * E * N ^ 2 → v x / N ^ 3 ≤ v 2 * (e * E) := by
    intro x hx
    rw [div_le_iff₀ (pow_pos h_lt_hyp_628 3)]
    calc v x ≤ v 2 * m * E * N ^ 2 := hx
      _ = v 2 * (e * E) * N ^ 3 := by
        rw [h_step_hyp_53228, show N ^ 3 = N ^ 2 * N from pow_succ N 2]
        simp only [mul_comm, mul_assoc, mul_left_comm]

  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h_step_hyp_47186 := congrArg D hc.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h_step_hyp_47186
    have h_eq_hyp_8048 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_eq_hyp_8048
    norm_num at h_step_hyp_47186
    linear_combination h_step_hyp_47186
  have coreArithmeticDef_2274 := artin_galois_eq_lem_2754 D δ c hc3 hc.eq hD
  generalize hQ : 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
    c 2 ^ 7 * δ (c 2)) = Q at coreArithmeticDef_2274
  have hrel := (hR K F v δ h2 hap).1 c hc.eq
  rw [hQ, hN] at hrel
  have h_le_hyp_7894 : v (c 0 ^ 4 - c 1 ^ 4) ≤ v 2 * N ^ 4 := by
    apply artin_galois_le_lem_3600 v _ (c 1 ^ 4) (N ^ 4)
    · rw [map_pow, h_eq_hyp_3992]; exact pow_le_pow_left₀ zero_le' h_eq_hyp_6362 4
    · have e : (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 1 ^ 4 + 2 * c 1 ^ 4) = artinGaloisDef_44 c := by
        simp only [artinGaloisDef_44]; ring
      rw [e, mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm, ← h4]
      exact hbe.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le' h_eq_hyp_6362 8))
  have h_norm_le_hyp_32 : v (c 3 ^ 4 - c 2 ^ 4) ≤ v 2 * N ^ 4 := by
    apply artin_galois_le_lem_3600 v _ (c 2 ^ 4) (N ^ 4)
    · exact le_of_eq (by rw [map_pow, h_step_hyp_18246])
    · have e : (c 3 ^ 4 - c 2 ^ 4) * (c 3 ^ 4 - c 2 ^ 4 + 2 * c 2 ^ 4) = -artinGaloisDef_44 c := by
        simp only [artinGaloisDef_44]; linear_combination hc.eq
      rw [e, Valuation.map_neg, mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm,
        ← h4]
      exact hbe.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le' h_eq_hyp_6362 8))
  have h_lt_hyp_2108 : v (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ v 2 * N ^ 4 := by
    have e : c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4 =
        (c 0 ^ 4 - c 1 ^ 4) + (c 3 ^ 4 - c 2 ^ 4) := by ring
    rw [e]; exact (Valuation.map_add _ _ _).trans (max_le h_le_hyp_7894 h_norm_le_hyp_32)
  have hq : v ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) ≤ v 2 * N ^ 8 := by
    rw [Valuation.map_div, map_pow, div_le_iff₀ matrix_linear_eq_lem_4296]
    calc v (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 ≤ (v 2 * N ^ 4) ^ 2 :=
          pow_le_pow_left₀ zero_le' h_lt_hyp_2108 2
      _ = v 2 * N ^ 8 * v 2 := by
          rw [mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm, pow_two]
          simp only [mul_comm, mul_assoc, mul_left_comm]
  have h_eq_hyp_7032 : v Q ≤ v 2 * N ^ 8 := by
    have e : Q = (Q + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) -
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 := by ring
    rw [e]; exact (Valuation.map_sub _ _ _).trans (max_le hrel hq)
  have h7 : N ^ 7 * v (polynomial_rings_eq_lem D δ c 3) ≤ N ^ 7 * (v 2 * m * E * N ^ 2) := by
    have h := Valuation.map_sub v (c 3 ^ 7 * polynomial_rings_eq_lem D δ c 2) (mvpoly_poly_coeff_ne_zero_lem D c 0 1 * Q)
    rw [← coreArithmeticDef_2274, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, map_pow,
      h_step_hyp_18246, h_step_hyp_5782, ha] at h
    refine h.trans (max_le (mul_le_mul' le_rfl val_fld_6406) ?_)
    calc a * v Q ≤ (m * E * N) * (v 2 * N ^ 8) := mul_le_mul' hpa.le h_eq_hyp_7032
      _ = N ^ 7 * (v 2 * m * E * N ^ 2) := by
        rw [show N ^ 8 = N ^ 7 * N from pow_succ N 7, pow_two]
        simp only [mul_comm, mul_assoc, mul_left_comm]
  have h_eq_hyp_9622 : v (polynomial_rings_eq_lem D δ c 3) ≤ v 2 * m * E * N ^ 2 := artin_galois_le_lem_1278 (pow_pos h_lt_hyp_628 7) h7
  refine ⟨hB1, by rw [ha, hb]; exact hab, ?_, ?_⟩
  · rw [mvpolyPolySumDef_62, hN]; exact hconv _ val_fld_6406
  · rw [mvpolyPolySumDef_62, hN]; exact hconv _ h_eq_hyp_9622

theorem artin_galois_prop_lem_1840 (hR : MatrixLinearNs100) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : ConvexMeasureNs14 2 v δ) (c : Fin 4 → F) (hc : CoreArithmeticOneNs D c) (hem : IsCoreArithmeticEqPred v c < 1)
    (hpn : suppCoeffSumDef_2 D v c < IsCoreArithmeticEqPred v c * tensor_liouville_eq_lem D v c)
    (h_le_hyp_13234 : IsCoreArithmeticLtPred20 D v δ c ≤ (v 2 * (IsCoreArithmeticEqPred v c * tensor_liouville_eq_lem D v c) ^ 2) ^ 2)
    (h_eq_hyp_6070 : v 4 * (IsCoreArithmeticEqPred v c * tensor_liouville_eq_lem D v c) ^ 2 < polynomial_rings_eq_lem_2 D v c * tensor_liouville_eq_lem D v c)
    (h13 : v (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = tensor_liouville_eq_lem D v c * norm_le_lem v c ^ 2) :
    absDef v c ≤ v 4 * IsCoreArithmeticEqPred v c ^ 8 ∧ v (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < v (mvpoly_poly_coeff_ne_zero_lem D c 0 1) ∧
      mvpolyPolySumDef_62 D v δ c 2 ≤ v 2 * (IsCoreArithmeticEqPred v c * tensor_liouville_eq_lem D v c) ∧ mvpolyPolySumDef_62 D v δ c 3 ≤ v 2 * (IsCoreArithmeticEqPred v c * tensor_liouville_eq_lem D v c) :=
  artin_galois_prop_lem_1636 hR K F D v δ h2 hap c hc hem hpn h_le_hyp_13234 h_eq_hyp_6070 h13

theorem artin_galois_eq_lem_784 {F : Type} [Field F] (v : Valuation F Γ) {x y z A B C : F}
    (h : x * A = y * B + z * C) (hlt : v (z * C) < v (x * A)) (hxy : v x = v y) (hx : x ≠ 0) :
    v B = v A := by
  have e : v (y * B) = v (x * A) := by
    have e1 : y * B = x * A + -(z * C) := by linear_combination -h
    rw [e1, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg])]
  rw [Valuation.map_mul, Valuation.map_mul, ← hxy] at e
  exact mul_left_cancel₀ ((Valuation.ne_zero_iff _).mpr hx) e

theorem artin_galois_le_lem_3272 {F : Type} [Field F] (v : Valuation F Γ) {x y z A B C : F} {n : Γ}
    (h : x * A = y * B + z * C) (hx : v x = n) (hy : v y = n) (hz : v z = n) (hn : 0 < n) :
    v A ≤ max (v B) (v C) := by
  have e := congrArg v h
  rw [Valuation.map_mul, hx] at e
  rw [← mul_le_mul_iff_right₀ hn, e, ← max_mul_mul_left]
  calc v (y * B + z * C) ≤ max (v (y * B)) (v (z * C)) := Valuation.map_add _ _ _
    _ = max (n * v B) (n * v C) := by rw [Valuation.map_mul, Valuation.map_mul, hy, hz]

theorem artin_galois_eq_lem_7076 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) {T M A B : F} (h : T = A + M + B) (hA : S.polynomial_rings_lt_lem_158 A < S.polynomial_rings_lt_lem_158 M)
    (hB : S.polynomial_rings_lt_lem_158 B < S.polynomial_rings_lt_lem_158 M) (d : S.Dir) : S.w d T = S.w d M := by
  apply Valuation.map_eq_of_sub_lt
  apply combinatorics_graph_lt_lem_84 S _ d
  rw [show T - M = A + B by rw [h]; ring]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hA hB)

theorem artin_galois_eq_lem_8220 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) : polynomial_rings_eq_lem D δ (core_arithmetic_prop_lem_170 c) 2 = polynomial_rings_eq_lem D δ c 0 := by
  unfold polynomial_rings_eq_lem mvpolyPolyMvpolyDef
  congr 1
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [core_arithmetic_prop_lem_170, Fin.succAbove, Fin.lt_def]
  ring

theorem artin_galois_le_lem_3726 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (B : Γ) (matrix_linear_le_lem_662 : v (mvpoly_poly_coeff_ne_zero_lem D c 0 1) ≤ B)
    (h_ne_hyp_266 : v (mvpoly_poly_coeff_ne_zero_lem D c 0 2) ≤ B) (h_ne_zero_hyp_410 : v (mvpoly_poly_coeff_ne_zero_lem D c 0 3) ≤ B) (h12 : v (mvpoly_poly_coeff_ne_zero_lem D c 1 2) ≤ B)
    (h13 : v (mvpoly_poly_coeff_ne_zero_lem D c 1 3) ≤ B) (h23 : v (mvpoly_poly_coeff_ne_zero_lem D c 2 3) ≤ B) (i j : Fin 4) :
    v (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ B := by
  have hsym : ∀ i j, v (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ B → v (mvpoly_poly_coeff_ne_zero_lem D c j i) ≤ B := fun i j h => by
    rw [show mvpoly_poly_coeff_ne_zero_lem D c j i = -mvpoly_poly_coeff_ne_zero_lem D c i j by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring, Valuation.map_neg]; exact h
  have hdiag : ∀ i, v (mvpoly_poly_coeff_ne_zero_lem D c i i) ≤ B := fun i => by simp [mvpoly_poly_coeff_ne_zero_lem]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hdiag _
    | exact matrix_linear_le_lem_662 | exact h_ne_hyp_266 | exact h_ne_zero_hyp_410 | exact h12 | exact h13 | exact h23
    | exact hsym _ _ matrix_linear_le_lem_662 | exact hsym _ _ h_ne_hyp_266 | exact hsym _ _ h_ne_zero_hyp_410
    | exact hsym _ _ h12 | exact hsym _ _ h13 | exact hsym _ _ h23

theorem artin_galois_le_lem_220 {F : Type} [Field F] (v : Valuation F Γ) {x y P Q : F} (hx : x ≠ 0)
    (hyx : v y ≤ v x) (h : v (y ^ 6 * Q) = v (x ^ 6 * P)) : v P ≤ v Q := by
  by_contra hlt
  rw [not_le] at hlt
  have hx0 : 0 < v x := (Valuation.pos_iff _).mpr hx
  rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow] at h
  have : v y ^ 6 * v Q < v x ^ 6 * v P :=
    lt_of_le_of_lt (mul_le_mul_left (pow_le_pow_left₀ zero_le' hyx 6) _)
      (mul_lt_mul_of_pos_left hlt (pow_pos hx0 6))
  exact absurd h (ne_of_lt this)

theorem artin_galois_lt_lem_578 {μ t E n N : Γ} (hμ : μ ≤ t * E * N ^ 3)
    (h_eq_hyp_6070 : t ^ 2 * E ^ 2 < n * E) (hN : 0 < N) :
    N ^ 7 * μ ^ 2 < E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
  calc N ^ 7 * μ ^ 2 ≤ N ^ 7 * (t * E * N ^ 3) ^ 2 :=
        mul_le_mul_right (pow_le_pow_left₀ zero_le' hμ 2) _
    _ = t ^ 2 * E ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * E * N ^ 13 := mul_lt_mul_of_pos_right h_eq_hyp_6070 (pow_pos hN 13)
    _ = E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem artin_galois_lt_lem_852 {μ t E n N : Γ} (hμ : μ ≤ t * E * N ^ 3)
    (h_eq_hyp_6070 : t ^ 2 * E ^ 2 < n * E) (hN : 0 < N) :
    μ ^ 2 < N * N * (E * N ^ 2) * (n * N ^ 2) := by
  calc μ ^ 2 ≤ (t * E * N ^ 3) ^ 2 := pow_le_pow_left₀ zero_le' hμ 2
    _ = t ^ 2 * E ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * E * N ^ 6 := mul_lt_mul_of_pos_right h_eq_hyp_6070 (pow_pos hN 6)
    _ = N * N * (E * N ^ 2) * (n * N ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem artin_galois_lt_lem_216 {b E n N : Γ} (hlt : b * E < n) (hE : 0 < E) (hN : 0 < N) :
    E * N ^ 2 * (b * N ^ 8 * N * (E * N ^ 2)) < E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
  calc E * N ^ 2 * (b * N ^ 8 * N * (E * N ^ 2)) = b * E * (E * N ^ 13) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * (E * N ^ 13) := mul_lt_mul_of_pos_right hlt (mul_pos hE (pow_pos hN 13))
    _ = E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem artin_galois_prop_lem_1490 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (hc : CoreArithmeticOneNs D c)
    (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c = 1) (h_step_hyp_8160 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 c) = 1) (hnb : absDef S.polynomial_rings_lt_lem_158 c < 1)
    (hnn : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) (hlt : absDef S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c < polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c)
    (hmi : mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 0 ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ∧ mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2 ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c)
    (h_eq_hyp_6070 : S.polynomial_rings_lt_lem_158 4 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 2 < polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) (d : S.Dir) :
    polynomial_rings_eq_lem_2 D (S.w d) c * tensor_liouville_eq_lem D (S.w d) c ≤ coreArithmeticDef_458 D (S.w d) (S.δ d) c := by
  have hn : ∀ v : Valuation F Γ,
      norm_le_lem v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => artin_galois_lt_lem_378
  have hc0 : c 0 ≠ 0 := hc.ne 0
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have norm_le_lem_26 : c 2 ≠ 0 := hc.ne 2
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hneg : ∀ (v : Valuation F Γ) (i j : Fin 4), v (mvpoly_poly_coeff_ne_zero_lem D c j i) = v (mvpoly_poly_coeff_ne_zero_lem D c i j) := by
    intro v i j
    rw [show mvpoly_poly_coeff_ne_zero_lem D c j i = -mvpoly_poly_coeff_ne_zero_lem D c i j by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring, Valuation.map_neg]
  obtain ⟨N, hN⟩ : ∃ N, norm_le_lem S.polynomial_rings_lt_lem_158 c = N := ⟨_, rfl⟩
  have val_fld_4070 : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have h_lt_hyp_628 : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm val_fld_4070)
  have h_step_hyp_58120 : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) = N := by
    have h := hem
    rw [IsCoreArithmeticEqPred, hN] at h
    exact (div_eq_one_iff_eq val_fld_4070).mp h
  have h_le_hyp_10670 : max (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3)) = N := by
    have h := h_step_hyp_8160
    rw [IsCoreArithmeticEqPred, artin_galois_eq_lem_6618, hN] at h
    exact (div_eq_one_iff_eq val_fld_4070).mp h
  have hbe : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) < N ^ 8 := by
    have h := hnb
    rw [absDef, hN] at h
    exact (div_lt_one₀ (pow_pos h_lt_hyp_628 8)).mp h
  have h_step_hyp_46502 : c 2 ^ 8 - c 3 ^ 8 = artinGaloisDef_44 c := by
    simp only [artinGaloisDef_44]; linear_combination (-1 : F) * hc.eq
  obtain ⟨h_le_hyp_7226, h_le_hyp_6678, h_step_hyp_35230⟩ := artin_galois_lt_lem_888 S.polynomial_rings_lt_lem_158 S.small (c 0) (c 1) N hc1 h_step_hyp_58120 hbe
  obtain ⟨h_step_hyp_18246, h_step_hyp_5782, h_step_hyp_3488⟩ :=
    artin_galois_lt_lem_888 S.polynomial_rings_lt_lem_158 S.small (c 2) (c 3) N hc3 h_le_hyp_10670 (by rw [h_step_hyp_46502]; exact hbe)
  have h_step_hyp_18944 : 0 < S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) := (Valuation.pos_iff _).mpr (hc.core_arithmetic_exists_lem_1016 0 1 (by decide))
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
  have hsup : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2) := fun i j => by
    rw [← hr]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
      (Finset.mem_univ (i, j))
  obtain ⟨m, h_step_hyp_22828⟩ : ∃ m, max (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) = m := ⟨_, rfl⟩
  have h_step_hyp_24466 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) ≤ m := h_step_hyp_22828 ▸ le_max_left _ _
  have h_step_hyp_42376 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3) ≤ m := h_step_hyp_22828 ▸ le_max_right _ _
  have hm : 0 < m := lt_of_lt_of_le h_step_hyp_18944 h_step_hyp_24466
  have h_eq_hyp_322 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2) < m * N ^ 8 := by
    have h := hlt
    rw [absDef, tensor_liouville_eq_lem, polynomial_rings_eq_lem_2, hN, hr, h_step_hyp_22828, div_mul_div_comm, div_lt_div_iff₀ (mul_pos (pow_pos h_lt_hyp_628 8)
      (pow_pos h_lt_hyp_628 2)) (pow_pos h_lt_hyp_628 2), ← mul_assoc] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have t1 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c * mvpoly_poly_coeff_ne_zero_lem D c 1 3) < m * N ^ 8 := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul_right (hsup 1 3) _) h_eq_hyp_322
  have t2 := artin_galois_lt_lem_944 S.polynomial_rings_lt_lem_158 (c 1) (c 3) (c 2) (mvpoly_poly_coeff_ne_zero_lem D c 2 3) N m h_le_hyp_6678 h_step_hyp_5782 hc3 h_step_hyp_42376 hm h_lt_hyp_628 h_step_hyp_3488
  have matrix_linear_le_lem_2088 := artin_galois_lt_lem_944 S.polynomial_rings_lt_lem_158 (c 3) (c 1) (c 0) (mvpoly_poly_coeff_ne_zero_lem D c 0 1) N m h_step_hyp_5782 h_le_hyp_6678 hc1 h_step_hyp_24466 hm h_lt_hyp_628 h_step_hyp_35230
  have coreArithmeticDef_2274 : c 1 * c 3 * (c 3 ^ 6 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 - c 1 ^ 6 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) =
      artinGaloisDef_44 c * mvpoly_poly_coeff_ne_zero_lem D c 1 3 - c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 * (c 2 ^ 7 - c 3 ^ 7) +
        c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 * (c 0 ^ 7 - c 1 ^ 7) := by
    linear_combination artin_galois_eq_lem_8368 D c hc.eq
  have hdiff : S.polynomial_rings_lt_lem_158 (c 3 ^ 6 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 - c 1 ^ 6 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) < m * N ^ 6 := by
    have h := Valuation.map_add_lt S.polynomial_rings_lt_lem_158 (Valuation.map_sub_lt S.polynomial_rings_lt_lem_158 t1 t2) matrix_linear_le_lem_2088
    rw [← coreArithmeticDef_2274, Valuation.map_mul, Valuation.map_mul, h_le_hyp_6678, h_step_hyp_5782] at h
    have e : m * N ^ 8 = m * N ^ 6 * (N * N) := by rw [mul_assoc, ← pow_two, ← pow_add]
    rw [e, mul_comm (N * N)] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have core_arithmetic_eq_lem_15176 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) = m ∧ S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3) = m := by
    rcases lt_trichotomy (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) with h | h | h
    · exfalso
      have h_step_hyp_46850 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3) = m := by rw [← h_step_hyp_22828, max_eq_right h.le]
      have h_eq_hyp_4868 : S.polynomial_rings_lt_lem_158 (c 1 ^ 6 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) < S.polynomial_rings_lt_lem_158 (c 3 ^ 6 * mvpoly_poly_coeff_ne_zero_lem D c 2 3) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h_le_hyp_6678, h_step_hyp_5782]
        exact mul_lt_mul_of_pos_left h (pow_pos h_lt_hyp_628 6)
      rw [Valuation.map_sub_eq_of_lt_left _ h_eq_hyp_4868, Valuation.map_mul, map_pow, h_step_hyp_5782, h_step_hyp_46850,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
    · have h_step_hyp_62116 : max (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) = S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) := by
        rw [h, max_self]
      exact ⟨by rw [← h_step_hyp_22828, h_step_hyp_62116], by rw [← h, ← h_step_hyp_22828, h_step_hyp_62116]⟩
    · exfalso
      have h_step_hyp_57606 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) = m := by rw [← h_step_hyp_22828, max_eq_left h.le]
      have h_eq_hyp_4868 : S.polynomial_rings_lt_lem_158 (c 3 ^ 6 * mvpoly_poly_coeff_ne_zero_lem D c 2 3) < S.polynomial_rings_lt_lem_158 (c 1 ^ 6 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h_le_hyp_6678, h_step_hyp_5782]
        exact mul_lt_mul_of_pos_left h (pow_pos h_lt_hyp_628 6)
      rw [Valuation.map_sub_eq_of_lt_right _ h_eq_hyp_4868, Valuation.map_mul, map_pow, h_le_hyp_6678, h_step_hyp_57606,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
  have hep : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * N ^ 2 := by
    rw [tensor_liouville_eq_lem, hN, hr, div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070)]
  have h_le_hyp_12330 : m = polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * N ^ 2 := by
    rw [polynomial_rings_eq_lem_2, hN, h_step_hyp_22828, div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070)]
  have h_step_hyp_34370 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) = absDef S.polynomial_rings_lt_lem_158 c * N ^ 8 := by
    rw [absDef, hN, div_mul_cancel₀ _ (pow_ne_zero 8 val_fld_4070)]
  have h_eq_hyp_7688 : m < S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2) := by
    rw [h_le_hyp_12330, hep]; exact mul_lt_mul_of_pos_right hnn (pow_pos h_lt_hyp_628 2)
  have h_step_hyp_4904 : 0 < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c := lt_of_le_of_lt zero_le' hnn
  have ArtinGaloisNs1956 : c 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 3 = c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 + c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
  have ArtinGaloisNs2232 : c 3 * mvpoly_poly_coeff_ne_zero_lem D c 1 2 = c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 + c 1 * mvpoly_poly_coeff_ne_zero_lem D c 3 2 := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
  have ArtinGaloisNs1226 : c 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 2 = c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 2 + c 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
  have ArtinGaloisStruct204 : c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 = c 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 3 + c 3 * mvpoly_poly_coeff_ne_zero_lem D c 1 0 := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
  have ArtinGaloisStruct400 : c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 = c 3 * mvpoly_poly_coeff_ne_zero_lem D c 1 2 + c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
  have IsAbsNeZeroPred66 : c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 2 = c 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 2 + c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 0 := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
  have h_step_hyp_47420 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 3) ≤ max (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 3)) m := by
    refine le_trans (artin_galois_le_lem_3272 S.polynomial_rings_lt_lem_158 ArtinGaloisNs1956 h_le_hyp_6678 h_le_hyp_7226 h_step_hyp_5782 h_lt_hyp_628) ?_
    exact max_le_max le_rfl h_step_hyp_24466
  have matrix_linear_eq_zero_lem_1566 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 2) ≤ max (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 3)) m := by
    refine le_trans (artin_galois_le_lem_3272 S.polynomial_rings_lt_lem_158 ArtinGaloisNs2232 h_step_hyp_5782 h_step_hyp_18246 h_le_hyp_6678 h_lt_hyp_628) ?_
    rw [hneg S.polynomial_rings_lt_lem_158 2 3]
    exact max_le_max le_rfl h_step_hyp_42376
  have h_step_hyp_56754 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 2) ≤ max (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 3)) m := by
    refine le_trans (artin_galois_le_lem_3272 S.polynomial_rings_lt_lem_158 ArtinGaloisNs1226 h_le_hyp_6678 h_le_hyp_7226 h_step_hyp_18246 h_lt_hyp_628) ?_
    exact max_le matrix_linear_eq_zero_lem_1566 (le_trans h_step_hyp_24466 (le_max_right _ _))
  have core_arithmetic_eq_lem_7230 := artin_galois_le_lem_3726 D S.polynomial_rings_lt_lem_158 c (max (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 3)) m)
    (le_trans h_step_hyp_24466 (le_max_right _ _)) h_step_hyp_56754 h_step_hyp_47420 matrix_linear_eq_zero_lem_1566 (le_max_left _ _)
    (le_trans h_step_hyp_42376 (le_max_right _ _))
  have h_le_hyp_9974 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * N ^ 2 := by
    rw [← hep]
    refine le_antisymm (hsup 1 3) ?_
    rcases le_max_iff.mp (core_arithmetic_eq_lem_7230 r.1 r.2) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h h_eq_hyp_7688) (lt_irrefl _)
  rw [hep] at h_eq_hyp_7688
  have h_eq_hyp_4868 : S.polynomial_rings_lt_lem_158 (c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3) < S.polynomial_rings_lt_lem_158 (c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, h_le_hyp_6678, h_step_hyp_18246, core_arithmetic_eq_lem_15176.2, h_le_hyp_9974]
    exact mul_lt_mul_of_pos_left h_eq_hyp_7688 h_lt_hyp_628
  have h_le_hyp_9116 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 2) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * N ^ 2 :=
    (artin_galois_eq_lem_784 S.polynomial_rings_lt_lem_158 ArtinGaloisStruct400 h_eq_hyp_4868 (h_step_hyp_18246.trans h_step_hyp_5782.symm) norm_le_lem_26).trans h_le_hyp_9974
  have h_ne_hyp_312 : S.w d (c 0) = S.w d (c 1) :=
    Valuation.map_eq_of_sub_lt _ (combinatorics_graph_lt_lem_84 S (artin_galois_lt_lem_444 S.polynomial_rings_lt_lem_158 _ _ hc1 h_step_hyp_35230) d)
  have h_dvd_hyp_76 : S.w d (c 2) = S.w d (c 3) :=
    Valuation.map_eq_of_sub_lt _ (combinatorics_graph_lt_lem_84 S (artin_galois_lt_lem_444 S.polynomial_rings_lt_lem_158 _ _ hc3 h_step_hyp_3488) d)
  have h_lt_hyp_516 : S.polynomial_rings_lt_lem_158 (c 3 * mvpoly_poly_coeff_ne_zero_lem D c 1 0) < S.polynomial_rings_lt_lem_158 (c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, h_step_hyp_5782, h_le_hyp_7226, hneg S.polynomial_rings_lt_lem_158 0 1, core_arithmetic_eq_lem_15176.1, h_le_hyp_9974]
    exact mul_lt_mul_of_pos_left h_eq_hyp_7688 h_lt_hyp_628
  have h_eq_hyp_3280 : S.polynomial_rings_lt_lem_158 (c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 0) < S.polynomial_rings_lt_lem_158 (c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 2) := by
    rw [Valuation.map_mul, Valuation.map_mul, h_step_hyp_18246, h_le_hyp_7226, hneg S.polynomial_rings_lt_lem_158 0 1, core_arithmetic_eq_lem_15176.1, h_le_hyp_9116]
    exact mul_lt_mul_of_pos_left h_eq_hyp_7688 h_lt_hyp_628
  have h_step_hyp_39342 : S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 3) = S.w d (mvpoly_poly_coeff_ne_zero_lem D c 1 3) :=
    artin_galois_eq_lem_784 (S.w d) ArtinGaloisStruct204 (combinatorics_graph_lt_lem_84 S h_lt_hyp_516 d) h_ne_hyp_312 hc0
  have h_ne_hyp_158 : S.w d (mvpoly_poly_coeff_ne_zero_lem D c 1 2) = S.w d (mvpoly_poly_coeff_ne_zero_lem D c 1 3) :=
    artin_galois_eq_lem_784 (S.w d) ArtinGaloisStruct400 (combinatorics_graph_lt_lem_84 S h_eq_hyp_4868 d) h_dvd_hyp_76 norm_le_lem_26
  have h_ne_hyp_260 : S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 2) = S.w d (mvpoly_poly_coeff_ne_zero_lem D c 1 2) :=
    artin_galois_eq_lem_784 (S.w d) IsAbsNeZeroPred66 (combinatorics_graph_lt_lem_84 S h_eq_hyp_3280 d) h_ne_hyp_312 hc0
  have h_step_hyp_23120 : S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 1) < S.w d (mvpoly_poly_coeff_ne_zero_lem D c 1 3) :=
    combinatorics_graph_lt_lem_84 S (by rw [core_arithmetic_eq_lem_15176.1, h_le_hyp_9974]; exact h_eq_hyp_7688) d
  have h_step_hyp_45290 : S.w d (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < S.w d (mvpoly_poly_coeff_ne_zero_lem D c 1 3) :=
    combinatorics_graph_lt_lem_84 S (by rw [core_arithmetic_eq_lem_15176.2, h_le_hyp_9974]; exact h_eq_hyp_7688) d
  have h_step_hyp_48348 : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) =
      S.w d (mvpoly_poly_coeff_ne_zero_lem D c 1 3) := by
    refine le_antisymm (Finset.sup_le fun q _ => ?_)
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
        (Finset.mem_univ (1, 3)))
    exact artin_galois_le_lem_3726 D (S.w d) c _ h_step_hyp_23120.le (h_ne_hyp_260.trans h_ne_hyp_158).le h_step_hyp_39342.le h_ne_hyp_158.le le_rfl
      h_step_hyp_45290.le q.1 q.2
  have h_ne_zero_hyp_178 : 0 < norm_le_lem (S.w d) c := by
    rw [hn]
    exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_eq_hyp_9592 : tensor_liouville_eq_lem D (S.w d) c * norm_le_lem (S.w d) c ^ 2 = S.w d (mvpoly_poly_coeff_ne_zero_lem D c 1 3) := by
    rw [tensor_liouville_eq_lem, h_step_hyp_48348, div_mul_cancel₀ _ (pow_ne_zero 2 h_ne_zero_hyp_178.ne')]
  have h_eq_hyp_9094 : polynomial_rings_eq_lem_2 D (S.w d) c * norm_le_lem (S.w d) c ^ 2 =
      max (S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (S.w d (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) := by
    rw [polynomial_rings_eq_lem_2, div_mul_cancel₀ _ (pow_ne_zero 2 h_ne_zero_hyp_178.ne')]
  have h_tot_deg_le_hyp_34 : S.w d (c 3 ^ 6 * mvpoly_poly_coeff_ne_zero_lem D c 2 3) = S.w d (c 1 ^ 6 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) :=
    Valuation.map_eq_of_sub_lt _ (combinatorics_graph_lt_lem_84 S (by
      rw [Valuation.map_mul, map_pow, h_le_hyp_6678, core_arithmetic_eq_lem_15176.1, mul_comm (N ^ 6) m]; exact hdiff) d)
  obtain ⟨φ, hφ⟩ := S.compat d
  have h_step_hyp_55092 : S.polynomial_rings_lt_lem_158 4 ≤ 1 := by simpa using abs_le_lem_732 S.polynomial_rings_lt_lem_158 4
  have h_dvd_hyp_98 : S.polynomial_rings_lt_lem_158 8 ≤ S.polynomial_rings_lt_lem_158 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, Valuation.map_mul]
    calc S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 4 ≤ S.polynomial_rings_lt_lem_158 2 * 1 := mul_le_mul_right h_step_hyp_55092 _
      _ = S.polynomial_rings_lt_lem_158 2 := mul_one _
  have h_eq_hyp_9392 : ∀ k, mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c k ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c →
      S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D (S.δ d) c k) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * N ^ 3 := by
    intro k hk
    rw [mvpolyPolySumDef_62, hN, div_le_iff₀ (pow_pos h_lt_hyp_628 3)] at hk
    have hB := artin_galois_le_lem_422 D S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ c (fun i => hφ (c i)) k
    rw [hN] at hB
    have e : polynomial_rings_eq_lem D (S.δ d) c k = polynomial_rings_eq_lem D S.δ0 c k + (polynomial_rings_eq_lem D (S.δ d) c k - polynomial_rings_eq_lem D S.δ0 c k) := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le hk ?_)
    calc _ ≤ S.polynomial_rings_lt_lem_158 8 * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * N ^ 3) := hB
      _ ≤ S.polynomial_rings_lt_lem_158 2 * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * N ^ 3) := mul_le_mul_left h_dvd_hyp_98 _
      _ = S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * N ^ 3 := (mul_assoc _ _ _).symm
  have h_le_hyp_5730 := h_eq_hyp_9392 0 hmi.1
  have h_eq_hyp_8758 := h_eq_hyp_9392 2 hmi.2
  have h4 : S.polynomial_rings_lt_lem_158 4 = S.polynomial_rings_lt_lem_158 2 ^ 2 := by rw [← map_pow]; norm_num
  have h_step_hyp_33912 : S.polynomial_rings_lt_lem_158 2 ^ 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 2 < polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c := by
    rw [← h4]; exact h_eq_hyp_6070
  have hlast : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 3) * (S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) * N * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 3)) <
      S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 3) * (N ^ 8 * N * m) := by
    rw [h_le_hyp_9974, h_step_hyp_34370, h_le_hyp_12330]
    exact artin_galois_lt_lem_216 hlt h_step_hyp_4904 h_lt_hyp_628
  obtain ⟨CombinatoricsGraphNs1088, h_tot_deg_le_hyp_6⟩ : ∃ CombinatoricsGraphNs1088, norm_le_lem (S.w d) c = CombinatoricsGraphNs1088 := ⟨_, rfl⟩
  rw [h_tot_deg_le_hyp_6] at h_ne_zero_hyp_178 h_eq_hyp_9592 h_eq_hyp_9094
  have h_ideal_hyp_58 : ∀ k, derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 k c) ≤ coreArithmeticDef_458 D (S.w d) (S.δ d) c := fun k =>
    Finset.le_sup (f := fun k => derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 k c)) (Finset.mem_univ k)
  rcases lt_trichotomy (S.w d (c 1)) (S.w d (c 3)) with h | h | h
  ·
    have prop_fld_854 : S.w d (c 3) = CombinatoricsGraphNs1088 := by
      rw [← h_tot_deg_le_hyp_6, hn, h_ne_hyp_312, h_dvd_hyp_76, max_self, max_self, max_eq_right h.le]
    have coreArithmeticDef_2274 : coreArithmeticDef_1270 D (S.δ d) c * c 2 ^ 14 = c 0 ^ 7 * polynomial_rings_eq_lem D (S.δ d) c 2 ^ 2 +
        mvpoly_poly_coeff_ne_zero_lem D c 1 3 * (c 2 ^ 8 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) + mvpoly_poly_coeff_ne_zero_lem D c 1 3 * (artinGaloisDef_44 c * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 3) := by
      rw [coreArithmeticDef_1270, div_mul_cancel₀ _ (pow_ne_zero 14 norm_le_lem_26)]; ring
    have hA : S.polynomial_rings_lt_lem_158 (c 0 ^ 7 * polynomial_rings_eq_lem D (S.δ d) c 2 ^ 2) <
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 3 * (c 2 ^ 8 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [h_le_hyp_7226, h_step_hyp_18246, h_step_hyp_5782, h_le_hyp_9974, core_arithmetic_eq_lem_15176.1, h_le_hyp_12330]
      exact artin_galois_lt_lem_578 h_eq_hyp_8758 h_step_hyp_33912 h_lt_hyp_628
    have hB : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 3 * (artinGaloisDef_44 c * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 3)) <
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 3 * (c 2 ^ 8 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [h_le_hyp_7226, h_step_hyp_18246, h_step_hyp_5782, core_arithmetic_eq_lem_15176.1]
      exact hlast
    have hT := artin_galois_eq_lem_7076 S coreArithmeticDef_2274 hA hB d
    have h_step_hyp_18170 : S.w d (mvpoly_poly_coeff_ne_zero_lem D c 2 3) ≤ S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 1) :=
      artin_galois_le_lem_220 (S.w d) hc3 h.le h_tot_deg_le_hyp_34.symm
    have h_eq_hyp_2426 : derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 0 c) = CombinatoricsGraphNs1088 * S.w d (coreArithmeticDef_1270 D (S.δ d) c) := by
      have hk : coreArithmeticDef_182 0 c = c := rfl
      have h_deriv_hyp_28 : ¬ S.w d (c 0) = norm_le_lem (S.w d) c := by
        rw [h_tot_deg_le_hyp_6, ← prop_fld_854, h_ne_hyp_312]; exact ne_of_lt h
      have h2' : S.w d (c 2) = norm_le_lem (S.w d) c := by rw [h_tot_deg_le_hyp_6, ← prop_fld_854, h_dvd_hyp_76]
      rw [hk, derivDef_100, if_neg h_deriv_hyp_28, if_pos h2', h_tot_deg_le_hyp_6]
    refine le_trans ?_ (h_ideal_hyp_58 0)
    rw [h_eq_hyp_2426, ← mul_le_mul_iff_left₀ (pow_pos h_ne_zero_hyp_178 13)]
    calc polynomial_rings_eq_lem_2 D (S.w d) c * tensor_liouville_eq_lem D (S.w d) c * CombinatoricsGraphNs1088 ^ 13
        = (polynomial_rings_eq_lem_2 D (S.w d) c * CombinatoricsGraphNs1088 ^ 2) * (tensor_liouville_eq_lem D (S.w d) c * CombinatoricsGraphNs1088 ^ 2) * CombinatoricsGraphNs1088 ^ 9 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (S.w d (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) * S.w d (mvpoly_poly_coeff_ne_zero_lem D c 1 3) * CombinatoricsGraphNs1088 ^ 9 := by
          rw [h_eq_hyp_9094, h_eq_hyp_9592]
      _ ≤ S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 1) * S.w d (mvpoly_poly_coeff_ne_zero_lem D c 1 3) * CombinatoricsGraphNs1088 ^ 9 :=
          mul_le_mul_left (mul_le_mul_left (max_le le_rfl h_step_hyp_18170) _) _
      _ = S.w d (mvpoly_poly_coeff_ne_zero_lem D c 1 3 * (c 2 ^ 8 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1)) := by
          simp only [Valuation.map_mul, map_pow]
          rw [h_dvd_hyp_76, prop_fld_854]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (coreArithmeticDef_1270 D (S.δ d) c * c 2 ^ 14) := hT.symm
      _ = CombinatoricsGraphNs1088 * S.w d (coreArithmeticDef_1270 D (S.δ d) c) * CombinatoricsGraphNs1088 ^ 13 := by
          simp only [Valuation.map_mul, map_pow]
          rw [h_dvd_hyp_76, prop_fld_854]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  ·
    have hN1 : S.w d (c 1) = CombinatoricsGraphNs1088 := by
      rw [← h_tot_deg_le_hyp_6, hn, h_ne_hyp_312, h_dvd_hyp_76, max_self, max_self, h, max_self]
    have coreArithmeticDef_2274 : coreArithmeticDef_394 D (S.δ d) c * c 0 ^ 7 = polynomial_rings_eq_lem D (S.δ d) c 0 ^ 2 +
        c 1 * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 + 0 := by
      rw [coreArithmeticDef_394, div_mul_cancel₀ _ (pow_ne_zero 7 hc0)]; ring
    have hA : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D (S.δ d) c 0 ^ 2) < S.polynomial_rings_lt_lem_158 (c 1 * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 * mvpoly_poly_coeff_ne_zero_lem D c 2 3) := by
      simp only [Valuation.map_mul, map_pow]
      rw [h_le_hyp_6678, h_step_hyp_18246, h_le_hyp_9974, core_arithmetic_eq_lem_15176.2, h_le_hyp_12330]
      exact artin_galois_lt_lem_852 h_le_hyp_5730 h_step_hyp_33912 h_lt_hyp_628
    have hB : S.polynomial_rings_lt_lem_158 (0 : F) < S.polynomial_rings_lt_lem_158 (c 1 * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 * mvpoly_poly_coeff_ne_zero_lem D c 2 3) := by
      rw [Valuation.map_zero]; exact lt_of_le_of_lt zero_le' hA
    have hT := artin_galois_eq_lem_7076 S coreArithmeticDef_2274 hA hB d
    have h_step_hyp_18170 : S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 1) ≤ S.w d (mvpoly_poly_coeff_ne_zero_lem D c 2 3) :=
      artin_galois_le_lem_220 (S.w d) hc1 h.ge h_tot_deg_le_hyp_34
    have h_eq_hyp_2426 : derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 0 c) = CombinatoricsGraphNs1088 * S.w d (coreArithmeticDef_394 D (S.δ d) c) := by
      have hk : coreArithmeticDef_182 0 c = c := rfl
      have h_deriv_hyp_28 : S.w d (c 0) = norm_le_lem (S.w d) c := by rw [h_tot_deg_le_hyp_6, ← hN1, h_ne_hyp_312]
      rw [hk, derivDef_100, if_pos h_deriv_hyp_28, h_tot_deg_le_hyp_6]
    refine le_trans ?_ (h_ideal_hyp_58 0)
    rw [h_eq_hyp_2426, ← mul_le_mul_iff_left₀ (pow_pos h_ne_zero_hyp_178 6)]
    calc polynomial_rings_eq_lem_2 D (S.w d) c * tensor_liouville_eq_lem D (S.w d) c * CombinatoricsGraphNs1088 ^ 6
        = (polynomial_rings_eq_lem_2 D (S.w d) c * CombinatoricsGraphNs1088 ^ 2) * (tensor_liouville_eq_lem D (S.w d) c * CombinatoricsGraphNs1088 ^ 2) * CombinatoricsGraphNs1088 ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (S.w d (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) * S.w d (mvpoly_poly_coeff_ne_zero_lem D c 1 3) * CombinatoricsGraphNs1088 ^ 2 := by
          rw [h_eq_hyp_9094, h_eq_hyp_9592]
      _ ≤ S.w d (mvpoly_poly_coeff_ne_zero_lem D c 2 3) * S.w d (mvpoly_poly_coeff_ne_zero_lem D c 1 3) * CombinatoricsGraphNs1088 ^ 2 :=
          mul_le_mul_left (mul_le_mul_left (max_le h_step_hyp_18170 le_rfl) _) _
      _ = S.w d (c 1 * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 * mvpoly_poly_coeff_ne_zero_lem D c 2 3) := by
          simp only [Valuation.map_mul]
          rw [h_dvd_hyp_76, ← h, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (coreArithmeticDef_394 D (S.δ d) c * c 0 ^ 7) := hT.symm
      _ = CombinatoricsGraphNs1088 * S.w d (coreArithmeticDef_394 D (S.δ d) c) * CombinatoricsGraphNs1088 ^ 6 := by
          simp only [Valuation.map_mul, map_pow]
          rw [h_ne_hyp_312, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  ·
    have hN1 : S.w d (c 1) = CombinatoricsGraphNs1088 := by
      rw [← h_tot_deg_le_hyp_6, hn, h_ne_hyp_312, h_dvd_hyp_76, max_self, max_self, max_eq_left h.le]
    have coreArithmeticDef_2274 : coreArithmeticDef_1270 D (S.δ d) (core_arithmetic_prop_lem_170 c) * c 0 ^ 14 = c 2 ^ 7 * polynomial_rings_eq_lem D (S.δ d) c 0 ^ 2 +
        mvpoly_poly_coeff_ne_zero_lem D c 3 1 * (c 0 ^ 8 * c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3) + mvpoly_poly_coeff_ne_zero_lem D c 3 1 * (artinGaloisDef_44 c * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 3 1) := by
      have e : coreArithmeticDef_1270 D (S.δ d) (core_arithmetic_prop_lem_170 c) = (c 2 ^ 7 * polynomial_rings_eq_lem D (S.δ d) c 0 ^ 2 + mvpoly_poly_coeff_ne_zero_lem D c 3 1 *
          (c 0 ^ 8 * c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 + artinGaloisDef_44 c * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 3 1)) / c 0 ^ 14 := by
        rw [coreArithmeticDef_1270, artin_galois_eq_lem_8220, ← h_step_hyp_46502]; rfl
      rw [e, div_mul_cancel₀ _ (pow_ne_zero 14 hc0)]; ring
    have hA : S.polynomial_rings_lt_lem_158 (c 2 ^ 7 * polynomial_rings_eq_lem D (S.δ d) c 0 ^ 2) <
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 3 1 * (c 0 ^ 8 * c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hneg S.polynomial_rings_lt_lem_158 1 3, h_le_hyp_7226, h_le_hyp_6678, h_step_hyp_18246, h_le_hyp_9974, core_arithmetic_eq_lem_15176.2, h_le_hyp_12330]
      exact artin_galois_lt_lem_578 h_le_hyp_5730 h_step_hyp_33912 h_lt_hyp_628
    have hB : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 3 1 * (artinGaloisDef_44 c * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 3 1)) <
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 3 1 * (c 0 ^ 8 * c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hneg S.polynomial_rings_lt_lem_158 1 3, h_le_hyp_7226, h_le_hyp_6678, h_step_hyp_18246, core_arithmetic_eq_lem_15176.2]
      exact hlast
    have hT := artin_galois_eq_lem_7076 S coreArithmeticDef_2274 hA hB d
    have h_step_hyp_18170 : S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 1) ≤ S.w d (mvpoly_poly_coeff_ne_zero_lem D c 2 3) :=
      artin_galois_le_lem_220 (S.w d) hc1 h.le h_tot_deg_le_hyp_34
    have h_eq_hyp_2426 : derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 2 c) = CombinatoricsGraphNs1088 * S.w d (coreArithmeticDef_1270 D (S.δ d) (core_arithmetic_prop_lem_170 c)) := by
      have hk : coreArithmeticDef_182 2 c = core_arithmetic_prop_lem_170 c := rfl
      have h_deriv_hyp_28 : ¬ S.w d (core_arithmetic_prop_lem_170 c 0) = norm_le_lem (S.w d) (core_arithmetic_prop_lem_170 c) := by
        rw [artin_galois_eq_lem_6618, h_tot_deg_le_hyp_6, ← hN1]
        show ¬ S.w d (c 2) = S.w d (c 1)
        rw [h_dvd_hyp_76]; exact ne_of_lt h
      have h2' : S.w d (core_arithmetic_prop_lem_170 c 2) = norm_le_lem (S.w d) (core_arithmetic_prop_lem_170 c) := by
        rw [artin_galois_eq_lem_6618, h_tot_deg_le_hyp_6, ← hN1]
        exact h_ne_hyp_312
      rw [hk, derivDef_100, if_neg h_deriv_hyp_28, if_pos h2', artin_galois_eq_lem_6618, h_tot_deg_le_hyp_6]
    refine le_trans ?_ (h_ideal_hyp_58 2)
    rw [h_eq_hyp_2426, ← mul_le_mul_iff_left₀ (pow_pos h_ne_zero_hyp_178 13)]
    calc polynomial_rings_eq_lem_2 D (S.w d) c * tensor_liouville_eq_lem D (S.w d) c * CombinatoricsGraphNs1088 ^ 13
        = (polynomial_rings_eq_lem_2 D (S.w d) c * CombinatoricsGraphNs1088 ^ 2) * (tensor_liouville_eq_lem D (S.w d) c * CombinatoricsGraphNs1088 ^ 2) * CombinatoricsGraphNs1088 ^ 9 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (S.w d (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) * S.w d (mvpoly_poly_coeff_ne_zero_lem D c 1 3) * CombinatoricsGraphNs1088 ^ 9 := by
          rw [h_eq_hyp_9094, h_eq_hyp_9592]
      _ ≤ S.w d (mvpoly_poly_coeff_ne_zero_lem D c 2 3) * S.w d (mvpoly_poly_coeff_ne_zero_lem D c 1 3) * CombinatoricsGraphNs1088 ^ 9 :=
          mul_le_mul_left (mul_le_mul_left (max_le h_step_hyp_18170 le_rfl) _) _
      _ = S.w d (mvpoly_poly_coeff_ne_zero_lem D c 3 1 * (c 0 ^ 8 * c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3)) := by
          simp only [Valuation.map_mul, map_pow]
          rw [hneg (S.w d) 1 3, h_ne_hyp_312, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (coreArithmeticDef_1270 D (S.δ d) (core_arithmetic_prop_lem_170 c) * c 0 ^ 14) := hT.symm
      _ = CombinatoricsGraphNs1088 * S.w d (coreArithmeticDef_1270 D (S.δ d) (core_arithmetic_prop_lem_170 c)) * CombinatoricsGraphNs1088 ^ 13 := by
          simp only [Valuation.map_mul, map_pow]
          rw [h_ne_hyp_312, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem artin_galois_eq_lem_1532 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) :
    c 3 * (mvpoly_poly_coeff_ne_zero_lem D c 0 3 - mvpoly_poly_coeff_ne_zero_lem D c 0 2) = c 0 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 - (c 2 - c 3) * mvpoly_poly_coeff_ne_zero_lem D c 0 3 ∧
      c 3 * (mvpoly_poly_coeff_ne_zero_lem D c 1 2 - mvpoly_poly_coeff_ne_zero_lem D c 1 3) = (c 2 - c 3) * mvpoly_poly_coeff_ne_zero_lem D c 1 3 - c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 := by
  constructor <;> simp only [mvpoly_poly_coeff_ne_zero_lem] <;> ring

theorem artin_galois_lt_lem_344 {x y N M : Γ} (hx : x < N) (hy : y ≤ M) (hM : 0 < M) :
    x * y < N * M :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_mul_of_pos_right hx hM)

theorem artin_galois_eq_lem_5054 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (N M : Γ) (h3 : v (c 3) = N) (h0 : v (c 0) < N)
    (h1 : v (c 1) < N) (h23 : v (c 2 - c 3) < N) (hM : ∀ i j, v (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ M)
    (matrix_linear_le_lem_662 : v (mvpoly_poly_coeff_ne_zero_lem D c 0 1) < M) (h_step_hyp_15068 : v (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < M) (i j : Fin 4)
    (hij : v (mvpoly_poly_coeff_ne_zero_lem D c i j) = M) : v (mvpoly_poly_coeff_ne_zero_lem D c 0 2) = M ∨ v (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = M := by
  have hMp : 0 < M := lt_of_le_of_lt zero_le' matrix_linear_le_lem_662
  have hsym : ∀ i j, v (mvpoly_poly_coeff_ne_zero_lem D c j i) = v (mvpoly_poly_coeff_ne_zero_lem D c i j) := fun i j => by
    rw [show mvpoly_poly_coeff_ne_zero_lem D c j i = -mvpoly_poly_coeff_ne_zero_lem D c i j by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring, Valuation.map_neg]
  have hdiag : ∀ i, mvpoly_poly_coeff_ne_zero_lem D c i i = 0 := fun i => by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
  obtain ⟨r1, r2⟩ := artin_galois_eq_lem_1532 D c
  have hlt : ∀ x y : F, v (c 3 * (x - y)) < N * M → v (x - y) < M := fun x y h => by
    rw [Valuation.map_mul, h3] at h; exact lt_of_mul_lt_mul_left h zero_le'
  have h_step_hyp_61866 : v (mvpoly_poly_coeff_ne_zero_lem D c 0 3 - mvpoly_poly_coeff_ne_zero_lem D c 0 2) < M := hlt _ _ (by
    rw [r1]
    exact Valuation.map_sub_lt _
      (by rw [Valuation.map_mul]; exact artin_galois_lt_lem_344 h0 h_step_hyp_15068.le hMp)
      (by rw [Valuation.map_mul]; exact artin_galois_lt_lem_344 h23 (hM 0 3) hMp))
  have h_eq_hyp_8098 : v (mvpoly_poly_coeff_ne_zero_lem D c 1 2 - mvpoly_poly_coeff_ne_zero_lem D c 1 3) < M := hlt _ _ (by
    rw [r2]
    exact Valuation.map_sub_lt _
      (by rw [Valuation.map_mul]; exact artin_galois_lt_lem_344 h23 (hM 1 3) hMp)
      (by rw [Valuation.map_mul]; exact artin_galois_lt_lem_344 h1 h_step_hyp_15068.le hMp))
  have h_eq_hyp_1728 : v (mvpoly_poly_coeff_ne_zero_lem D c 0 3) = M → v (mvpoly_poly_coeff_ne_zero_lem D c 0 2) = M := fun h => by
    rw [← h]; exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, h]; exact h_step_hyp_61866)
  have h_le_hyp_14082 : v (mvpoly_poly_coeff_ne_zero_lem D c 1 2) = M → v (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = M := fun h => by
    rw [← h]; exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, h]; exact h_eq_hyp_8098)
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij
  all_goals first
    | exact Or.inl hij | exact Or.inr hij
    | exact Or.inl (by rw [← hsym]; exact hij) | exact Or.inr (by rw [← hsym]; exact hij)
    | exact Or.inl (h_eq_hyp_1728 hij) | exact Or.inr (h_le_hyp_14082 hij)
    | exact Or.inl (h_eq_hyp_1728 (by rw [← hsym]; exact hij))
    | exact Or.inr (h_le_hyp_14082 (by rw [← hsym]; exact hij))
    | (exfalso; rw [hdiag, map_zero] at hij; exact absurd hij (ne_of_lt hMp))
    | (exfalso; exact absurd hij (ne_of_lt matrix_linear_le_lem_662)) | (exfalso; exact absurd hij (ne_of_lt h_step_hyp_15068))
    | (exfalso; rw [hsym] at hij; exact absurd hij (ne_of_lt matrix_linear_le_lem_662))
    | (exfalso; rw [hsym] at hij; exact absurd hij (ne_of_lt h_step_hyp_15068))

theorem artin_galois_lt_lem_612 {t e E n : Γ} (ht : t ≤ 1) (he : e ≤ 1)
    (h_eq_hyp_6070 : t ^ 2 * (e * E) ^ 2 < n * E) : e ^ 7 * max (t * (e * E)) (t ^ 3 * E) ^ 2 < E * n := by
  rw [mul_comm E n]
  refine lt_of_le_of_lt ?_ h_eq_hyp_6070
  rcases le_total (t * (e * E)) (t ^ 3 * E) with h | h
  · rw [max_eq_right h]
    have e1 : e ^ 7 * (t ^ 3 * E) ^ 2 = (e ^ 5 * t ^ 4) * (t ^ 2 * (e * E) ^ 2) := by
      simp only [mul_pow, ← pow_mul]
      rw [show e ^ 7 = e ^ 5 * e ^ 2 by rw [← pow_add],
        show t ^ (3 * 2) = t ^ 4 * t ^ 2 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1]
    exact mul_le_of_le_one_left zero_le' (mul_le_one' (pow_le_one' he 5) (pow_le_one' ht 4))
  · rw [max_eq_left h, mul_pow, ← mul_assoc, mul_comm (e ^ 7)]
    rw [show t ^ 2 * e ^ 7 * (e * E) ^ 2 = e ^ 7 * (t ^ 2 * (e * E) ^ 2) by
      simp only [mul_comm, mul_left_comm, mul_assoc]]
    exact mul_le_of_le_one_left zero_le' (pow_le_one' he 7)

theorem artin_galois_lt_lem_354 {t e E n : Γ} (he : e ≤ 1) (h_eq_hyp_6070 : t ^ 2 * (e * E) ^ 2 < n * E) :
    t ^ 2 * e ^ 8 * E < n := by
  have h1 : t ^ 2 * e ^ 2 * E < n := by
    have e1 : t ^ 2 * (e * E) ^ 2 = t ^ 2 * e ^ 2 * E * E := by
      rw [mul_pow, sq E]; simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1] at h_eq_hyp_6070
    exact lt_of_mul_lt_mul_right h_eq_hyp_6070 zero_le'
  refine lt_of_le_of_lt ?_ h1
  refine mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl
  exact pow_le_pow_right_of_le_one' he (by norm_num)

theorem artin_galois_prop_lem_1094 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (δ : F → F) (c : Fin 4 → F) (d : S.Dir) (N e E n : Γ) (hN : 0 < N)
    (hE : 0 < E) (he : e ≤ 1) (h0 : S.polynomial_rings_lt_lem_158 (c 0) ≤ e * N) (h2 : S.polynomial_rings_lt_lem_158 (c 2) = N)
    (h3 : S.polynomial_rings_lt_lem_158 (c 3) = N)
    (hmi : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D δ c 2) ≤ max (S.polynomial_rings_lt_lem_158 2 * (e * E)) (S.polynomial_rings_lt_lem_158 2 ^ 3 * E) * N ^ 3)
    (hP : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 3) = E * N ^ 2) (hQ : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) = n * N ^ 2)
    (hB : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) ≤ S.polynomial_rings_lt_lem_158 2 ^ 2 * e ^ 8 * N ^ 8)
    (h_eq_hyp_6070 : S.polynomial_rings_lt_lem_158 2 ^ 2 * (e * E) ^ 2 < n * E) :
    S.w d (coreArithmeticDef_1270 D δ c) =
      S.w d (mvpoly_poly_coeff_ne_zero_lem D c 1 3 * (c 2 ^ 8 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1)) / S.w d (c 2) ^ 14 := by
  have ht : S.polynomial_rings_lt_lem_158 2 ≤ 1 := S.small.le
  have hnum : coreArithmeticDef_1270 D δ c = (c 0 ^ 7 * polynomial_rings_eq_lem D δ c 2 ^ 2 + (mvpoly_poly_coeff_ne_zero_lem D c 1 3 * (c 2 ^ 8 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) +
      mvpoly_poly_coeff_ne_zero_lem D c 1 3 * (artinGaloisDef_44 c * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 3))) / c 2 ^ 14 := by
    simp only [coreArithmeticDef_1270]; ring
  have hY : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 3 * (c 2 ^ 8 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1)) = E * N ^ 2 * (N ^ 11 * n) := by
    simp only [Valuation.map_mul, map_pow, hP, h2, h3, hQ]
    rw [show N ^ 11 = N ^ 8 * N * N ^ 2 by rw [← pow_succ, ← pow_add]]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have h_le_hyp_8370 : 0 < E * N ^ 2 := mul_pos hE (pow_pos hN 2)
  have hX : S.polynomial_rings_lt_lem_158 (c 0 ^ 7 * polynomial_rings_eq_lem D δ c 2 ^ 2) <
      S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 3 * (c 2 ^ 8 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1)) := by
    rw [hY, Valuation.map_mul, map_pow, map_pow]
    have e1 : (e * N) ^ 7 * (max (S.polynomial_rings_lt_lem_158 2 * (e * E)) (S.polynomial_rings_lt_lem_158 2 ^ 3 * E) * N ^ 3) ^ 2 =
        e ^ 7 * max (S.polynomial_rings_lt_lem_158 2 * (e * E)) (S.polynomial_rings_lt_lem_158 2 ^ 3 * E) ^ 2 * N ^ 13 := by
      rw [mul_pow, mul_pow, ← pow_mul, show N ^ 13 = N ^ 7 * N ^ (3 * 2) by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    have e2 : E * N ^ 2 * (N ^ 11 * n) = E * n * N ^ 13 := by
      rw [show N ^ 13 = N ^ 2 * N ^ 11 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    calc S.polynomial_rings_lt_lem_158 (c 0) ^ 7 * S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D δ c 2) ^ 2
        ≤ (e * N) ^ 7 * (max (S.polynomial_rings_lt_lem_158 2 * (e * E)) (S.polynomial_rings_lt_lem_158 2 ^ 3 * E) * N ^ 3) ^ 2 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le' h0 7) (pow_le_pow_left₀ zero_le' hmi 2)
      _ < E * N ^ 2 * (N ^ 11 * n) := by
          rw [e1, e2]
          exact mul_lt_mul_of_pos_right (artin_galois_lt_lem_612 ht he h_eq_hyp_6070) (pow_pos hN 13)
  have IsConvexMeasureExistsPred82 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 3 * (artinGaloisDef_44 c * c 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 3)) <
      S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 3 * (c 2 ^ 8 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1)) := by
    rw [hY, Valuation.map_mul, hP]
    refine mul_lt_mul_of_pos_left ?_ h_le_hyp_8370
    rw [Valuation.map_mul, Valuation.map_mul, hP]
    have hx0 : S.polynomial_rings_lt_lem_158 (c 0) ≤ N := le_trans h0 (mul_le_of_le_one_left zero_le' he)
    calc S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) * S.polynomial_rings_lt_lem_158 (c 0) * (E * N ^ 2) ≤ S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) * (N * (E * N ^ 2)) := by
          rw [mul_assoc]; exact mul_le_mul' le_rfl (mul_le_mul' hx0 le_rfl)
      _ ≤ S.polynomial_rings_lt_lem_158 2 ^ 2 * e ^ 8 * N ^ 8 * (N * (E * N ^ 2)) :=
          mul_le_mul' hB le_rfl
      _ = S.polynomial_rings_lt_lem_158 2 ^ 2 * e ^ 8 * E * N ^ 11 := by
          rw [show N ^ 11 = N ^ 8 * N * N ^ 2 by rw [← pow_succ, ← pow_add]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ < N ^ 11 * n := by
          rw [mul_comm (N ^ 11)]
          exact mul_lt_mul_of_pos_right (artin_galois_lt_lem_354 he h_eq_hyp_6070) (pow_pos hN 11)
  have h_mem_hyp_2866 := combinatorics_graph_lt_lem_84 S hX d
  have h_diff_on_diff_hyp_30 := combinatorics_graph_lt_lem_84 S IsConvexMeasureExistsPred82 d
  have h_step_hyp_5020 := Valuation.map_add_eq_of_lt_left (S.w d) h_diff_on_diff_hyp_30
  rw [hnum, Valuation.map_div, map_pow, Valuation.map_add_eq_of_lt_right _ (by rw [h_step_hyp_5020]; exact h_mem_hyp_2866),
    h_step_hyp_5020]

theorem artin_galois_eq_lem_2460 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : polynomial_rings_eq_lem D δ (coreArithmeticDef_182 1 c) 2 = -polynomial_rings_eq_lem D δ c 3 := by
  simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, coreArithmeticDef_182, Fin.succAbove]
  ring

theorem artin_galois_le_lem_1380 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (hc : CoreArithmeticOneNs D c) (k : Fin 4) (d : S.Dir) (x : Γ)
    (h : mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c k ≤ S.polynomial_rings_lt_lem_158 2 * x) :
    S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D (S.δ d) c k) ≤
      max (S.polynomial_rings_lt_lem_158 2 * x) (S.polynomial_rings_lt_lem_158 2 ^ 3 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hB := artin_galois_le_lem_422 D S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ c (fun i => hφ (c i)) k
  have hN : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 c := lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hc.ne 0))
    (Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (c i)) (Finset.mem_univ 0))
  have h_dvd_hyp_98 : S.polynomial_rings_lt_lem_158 8 = S.polynomial_rings_lt_lem_158 2 ^ 3 := by rw [← map_pow]; norm_num
  have h0 : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 c k) ≤ S.polynomial_rings_lt_lem_158 2 * x * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 := by
    rw [mvpolyPolySumDef_62, div_le_iff₀ (pow_pos hN 3)] at h; exact h
  rw [h_dvd_hyp_98, ← mul_assoc] at hB
  have e : polynomial_rings_eq_lem D (S.δ d) c k = polynomial_rings_eq_lem D S.δ0 c k + (polynomial_rings_eq_lem D (S.δ d) c k - polynomial_rings_eq_lem D S.δ0 c k) := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · exact le_trans h0 (mul_le_mul' (le_max_left _ _) le_rfl)
  · exact le_trans hB (mul_le_mul' (le_max_right _ _) le_rfl)

theorem artin_galois_eq_lem_5678 (N M p : Γ) (hN : N ≠ 0) :
    p / N ^ 2 * (M / N ^ 2) = N * (M * (N ^ 8 * N * p) / N ^ 14) := by
  rw [div_mul_div_comm, mul_div_assoc', div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hN)
    (pow_ne_zero _ hN)) (pow_ne_zero _ hN)]
  rw [show N ^ 14 = N * (N ^ 8 * N) * (N ^ 2 * N ^ 2) by
    rw [← pow_succ, ← pow_succ', ← pow_add, ← pow_add]]
  simp only [mul_comm, mul_left_comm, mul_assoc]

theorem artin_galois_prop_lem_2772 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (hc : CoreArithmeticOneNs D c)
    (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c < 1) (hpn : suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c < IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c)
    (hnb : absDef S.polynomial_rings_lt_lem_158 c ≤ S.polynomial_rings_lt_lem_158 4 * IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ^ 8) (h23 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1))
    (hmi : mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2 ≤ S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ∧
      mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 3 ≤ S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c))
    (h_eq_hyp_6070 : S.polynomial_rings_lt_lem_158 4 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2 < polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) (d : S.Dir) :
    polynomial_rings_eq_lem_2 D (S.w d) c * tensor_liouville_eq_lem D (S.w d) c ≤ coreArithmeticDef_458 D (S.w d) (S.δ d) c := by
  have h_eq_hyp_6776 := hc.ne 3
  obtain ⟨h3, h_poly_hyp_102⟩ := artin_galois_eq_lem_3796 S c hc hem
  obtain ⟨N, hN⟩ : ∃ N, norm_le_lem S.polynomial_rings_lt_lem_158 c = N := ⟨_, rfl⟩
  have val_fld_4070 : N ≠ 0 := by rw [← hN, ← h3]; exact (Valuation.ne_zero_iff _).mpr h_eq_hyp_6776
  have h_lt_hyp_628 : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm val_fld_4070)
  rw [hN] at h3
  obtain ⟨e, he⟩ : ∃ e, IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c = e := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c = E := ⟨_, rfl⟩
  have h_step_hyp_18620 : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) = e * N := by
    rw [← he, IsCoreArithmeticEqPred, hN, div_mul_cancel₀ _ val_fld_4070]
  rw [he, hE] at hpn hmi h_eq_hyp_6070
  rw [he] at hnb hem
  have h0 : S.polynomial_rings_lt_lem_158 (c 0) ≤ e * N := h_step_hyp_18620 ▸ le_max_left _ _
  have h1 : S.polynomial_rings_lt_lem_158 (c 1) ≤ e * N := h_step_hyp_18620 ▸ le_max_right _ _
  have heN : e * N < N := mul_lt_of_lt_one_left h_lt_hyp_628 hem
  have h_step_hyp_46502 : c 2 ^ 8 - c 3 ^ 8 = artinGaloisDef_44 c := by simp only [artinGaloisDef_44]; linear_combination (-1 : F) * hc.eq
  have h4 : S.polynomial_rings_lt_lem_158 4 = S.polynomial_rings_lt_lem_158 2 ^ 2 := by rw [← map_pow]; norm_num
  have hB : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) ≤ S.polynomial_rings_lt_lem_158 2 ^ 2 * e ^ 8 * N ^ 8 := by
    rw [absDef, hN, div_le_iff₀ (pow_pos h_lt_hyp_628 8), h4] at hnb; exact hnb
  have hB1 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) < N ^ 8 := lt_of_le_of_lt hB (mul_lt_of_lt_one_left (pow_pos h_lt_hyp_628 8)
      (lt_of_le_of_lt (mul_le_of_le_one_right zero_le' (pow_le_one' hem.le 8))
        (pow_lt_one₀ zero_le' S.small (by norm_num))))
  have h_sum_hyp_116 : S.polynomial_rings_lt_lem_158 (c 2) ≤ N := by
    rw [← hN]; exact Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (c i)) (Finset.mem_univ 2)
  obtain ⟨h2, -, h_step_hyp_3488⟩ := artin_galois_lt_lem_888 S.polynomial_rings_lt_lem_158 S.small (c 2) (c 3) N h_eq_hyp_6776
    (by rw [h3, max_eq_right h_sum_hyp_116]) (by rw [h_step_hyp_46502]; exact hB1)
  have hsub : S.polynomial_rings_lt_lem_158 (c 2 - c 3) < S.polynomial_rings_lt_lem_158 (c 3) := artin_galois_lt_lem_444 S.polynomial_rings_lt_lem_158 _ _ h_eq_hyp_6776 h_step_hyp_3488
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
  have prop_fld_1538 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2) = E * N ^ 2 := by
    rw [← hE, tensor_liouville_eq_lem, hr, hN, div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070)]
  have h_norm_le_hyp_82 : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ E * N ^ 2 := fun i j => by
    rw [← prop_fld_1538]
    exact (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
      (Finset.mem_univ (i, j))).trans_eq hr
  obtain ⟨n, hn⟩ : ∃ n, suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c = n := ⟨_, rfl⟩
  have hQ : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) = n * N ^ 2 := by
    rw [← hn, suppCoeffSumDef_2, hN, div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070)]
  have hnn : polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c = n := by rw [polynomial_rings_eq_lem_2, max_eq_left h23.le, ← hn, suppCoeffSumDef_2]
  rw [hnn, h4] at h_eq_hyp_6070
  rw [hn] at hpn
  have h_eq_hyp_6414 : 0 < E := by
    have hpos := lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hc.core_arithmetic_exists_lem_1016 0 1 (by decide))) (h_norm_le_hyp_82 0 1)
    refine lt_of_le_of_ne zero_le' fun h => ?_
    rw [← h, zero_mul] at hpos
    exact lt_irrefl _ hpos
  have h_step_hyp_18944 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) < S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c r.1 r.2) := by
    rw [hQ, prop_fld_1538]
    exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hpn (mul_le_of_le_one_left zero_le' hem.le))
      (pow_pos h_lt_hyp_628 2)
  have core_arithmetic_exists_lem_828 : S.w d (c 0) < norm_le_lem (S.w d) c := by
    rw [← h_poly_hyp_102 d]; exact combinatorics_graph_lt_lem_84 S (by rw [h3]; exact lt_of_le_of_lt h0 heN) d
  have core_arithmetic_eq_lem_3242 : S.w d (c 1) < norm_le_lem (S.w d) c := by
    rw [← h_poly_hyp_102 d]; exact combinatorics_graph_lt_lem_84 S (by rw [h3]; exact lt_of_le_of_lt h1 heN) d
  have has_deriv_eq_lem_62 : S.w d (c 2) = norm_le_lem (S.w d) c := by
    rw [← h_poly_hyp_102 d]; exact Valuation.map_eq_of_sub_lt _ (combinatorics_graph_lt_lem_84 S hsub d)
  have h_mem_hyp_2104 : S.w d (c 2 - c 3) < norm_le_lem (S.w d) c := by rw [← h_poly_hyp_102 d]; exact combinatorics_graph_lt_lem_84 S hsub d
  obtain ⟨matrix_linear_exists_lem_470, -, hrd⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
  have h_step_hyp_48348 : ∀ i j, S.w d (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ S.w d (mvpoly_poly_coeff_ne_zero_lem D c matrix_linear_exists_lem_470.1 matrix_linear_exists_lem_470.2) := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
      (Finset.mem_univ (i, j))).trans_eq hrd
  have h_ne_hyp_312 : S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 1) < S.w d (mvpoly_poly_coeff_ne_zero_lem D c matrix_linear_exists_lem_470.1 matrix_linear_exists_lem_470.2) :=
    lt_of_lt_of_le (combinatorics_graph_lt_lem_84 S h_step_hyp_18944 d) (h_step_hyp_48348 _ _)
  have h_step_hyp_45290 : S.w d (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 1) := combinatorics_graph_lt_lem_84 S h23 d
  have h_mem_hyp_1784 := artin_galois_eq_lem_5054 D (S.w d) c _ _ (h_poly_hyp_102 d) core_arithmetic_exists_lem_828 core_arithmetic_eq_lem_3242 h_mem_hyp_2104 h_step_hyp_48348 h_ne_hyp_312
    (h_step_hyp_45290.trans h_ne_hyp_312) matrix_linear_exists_lem_470.1 matrix_linear_exists_lem_470.2 rfl
  have h_step_hyp_31388 : ∀ i j, S.w d (mvpoly_poly_coeff_ne_zero_lem D c i j) = S.w d (mvpoly_poly_coeff_ne_zero_lem D c matrix_linear_exists_lem_470.1 matrix_linear_exists_lem_470.2) →
      S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c i j) = E * N ^ 2 := by
    intro i j h
    refine le_antisymm (h_norm_le_hyp_82 i j) (not_lt.mp fun hlt => ?_)
    rw [← prop_fld_1538] at hlt
    have := lt_of_lt_of_le (combinatorics_graph_lt_lem_84 S hlt d) (h_step_hyp_48348 _ _)
    rw [h] at this
    exact lt_irrefl _ this
  have h_ne_zero_hyp_178 : norm_le_lem (S.w d) c ≠ 0 := by
    rw [← h_poly_hyp_102 d]; exact (Valuation.ne_zero_iff _).mpr h_eq_hyp_6776
  have h_exists_hyp_182 : ∀ k, mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c k ≤ S.polynomial_rings_lt_lem_158 2 * (e * E) →
      S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D (S.δ d) c k) ≤ max (S.polynomial_rings_lt_lem_158 2 * (e * E)) (S.polynomial_rings_lt_lem_158 2 ^ 3 * E) * N ^ 3 := by
    intro k hk
    have := artin_galois_le_lem_1380 S c hc k d _ hk
    rwa [hE, hN] at this
  rw [polynomial_rings_eq_lem_2, max_eq_left h_step_hyp_45290.le, tensor_liouville_eq_lem, hrd]
  rcases h_mem_hyp_1784 with h_le_hyp_1070 | h_le_hyp_10920
  · have hk : derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 1 c) ≤ coreArithmeticDef_458 D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 k c)) (Finset.mem_univ 1)
    refine le_trans (le_of_eq ?_) hk
    rw [artin_galois_eq_lem_4430, artinGaloisDef_1026, artin_galois_eq_lem_6190]
    split_ifs with ha hb
    · exact absurd (show S.w d (c 1) = norm_le_lem (S.w d) c from ha) (ne_of_lt core_arithmetic_eq_lem_3242)
    · have hm : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D (S.δ d) (coreArithmeticDef_182 1 c) 2) ≤
          max (S.polynomial_rings_lt_lem_158 2 * (e * E)) (S.polynomial_rings_lt_lem_158 2 ^ 3 * E) * N ^ 3 := by
        rw [artin_galois_eq_lem_2460, Valuation.map_neg]; exact h_exists_hyp_182 3 hmi.2
      have hQ' : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 1 c) 0 1) = n * N ^ 2 := by
        show S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 0) = _
        rw [← hQ, show mvpoly_poly_coeff_ne_zero_lem D c 1 0 = -mvpoly_poly_coeff_ne_zero_lem D c 0 1 by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring, Valuation.map_neg]
      have hB' : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 (coreArithmeticDef_182 1 c)) ≤ S.polynomial_rings_lt_lem_158 2 ^ 2 * e ^ 8 * N ^ 8 := by
        show S.polynomial_rings_lt_lem_158 (c 1 ^ 8 - c 0 ^ 8) ≤ _
        rw [show c 1 ^ 8 - c 0 ^ 8 = -artinGaloisDef_44 c by simp only [artinGaloisDef_44]; ring, Valuation.map_neg]
        exact hB
      rw [artin_galois_prop_lem_1094 S (S.δ d) (coreArithmeticDef_182 1 c) d N e E n h_lt_hyp_628 h_eq_hyp_6414 hem.le h1 h3 h2 hm
        (h_step_hyp_31388 0 2 h_le_hyp_1070) hQ' hB' h_eq_hyp_6070]
      have coreArithmeticDef_660 : S.w d (mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 1 c) 1 3) = S.w d (mvpoly_poly_coeff_ne_zero_lem D c matrix_linear_exists_lem_470.1 matrix_linear_exists_lem_470.2) := h_le_hyp_1070
      have coreArithmeticDef_482 : S.w d (mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 1 c) 0 1) = S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 1) := by
        show S.w d (mvpoly_poly_coeff_ne_zero_lem D c 1 0) = _
        rw [show mvpoly_poly_coeff_ne_zero_lem D c 1 0 = -mvpoly_poly_coeff_ne_zero_lem D c 0 1 by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring, Valuation.map_neg]
      have e2 : S.w d (coreArithmeticDef_182 1 c 2) = norm_le_lem (S.w d) c := h_poly_hyp_102 d
      have matrix_linear_eq_lem_9940 : S.w d (coreArithmeticDef_182 1 c 3) = norm_le_lem (S.w d) c := has_deriv_eq_lem_62
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, coreArithmeticDef_660, coreArithmeticDef_482, e2, matrix_linear_eq_lem_9940]
      exact artin_galois_eq_lem_5678 _ _ _ h_ne_zero_hyp_178
    · exact absurd (show S.w d (c 3) = norm_le_lem (S.w d) c from h_poly_hyp_102 d) hb
  · have hk : derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 0 c) ≤ coreArithmeticDef_458 D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 k c)) (Finset.mem_univ 0)
    have core_arithmetic_exists_lem_758 : derivDef_100 D (S.w d) (S.δ d) c ≤ coreArithmeticDef_458 D (S.w d) (S.δ d) c := hk
    refine le_trans (le_of_eq ?_) core_arithmetic_exists_lem_758
    rw [artin_galois_eq_lem_4430, artinGaloisDef_1026]
    split_ifs with ha hb
    · exact absurd ha (ne_of_lt core_arithmetic_exists_lem_828)
    · rw [artin_galois_prop_lem_1094 S (S.δ d) c d N e E n h_lt_hyp_628 h_eq_hyp_6414 hem.le h0 h2 h3 (h_exists_hyp_182 2 hmi.1)
        (h_step_hyp_31388 1 3 h_le_hyp_10920) hQ hB h_eq_hyp_6070]
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, h_le_hyp_10920, has_deriv_eq_lem_62, h_poly_hyp_102 d]
      exact artin_galois_eq_lem_5678 _ _ _ h_ne_zero_hyp_178

theorem artin_galois_eq_zero_lem_662 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (i j k : Fin 4) :
    c i * mvpoly_poly_coeff_ne_zero_lem D c j k - c j * mvpoly_poly_coeff_ne_zero_lem D c i k + c k * mvpoly_poly_coeff_ne_zero_lem D c i j = 0 := by
  simp only [mvpoly_poly_coeff_ne_zero_lem]; ring

theorem artin_galois_eq_lem_6894 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Valuation F Γ) (c : Fin 4 → F) (i j : Fin 4) :
    u (mvpoly_poly_coeff_ne_zero_lem D c j i) = u (mvpoly_poly_coeff_ne_zero_lem D c i j) := by
  rw [show mvpoly_poly_coeff_ne_zero_lem D c j i = -mvpoly_poly_coeff_ne_zero_lem D c i j by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring, Valuation.map_neg]

theorem artin_galois_eq_zero_lem_360 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i : Fin 4) : mvpoly_poly_coeff_ne_zero_lem D c i i = 0 := by
  simp only [mvpoly_poly_coeff_ne_zero_lem]; ring

theorem artin_galois_le_lem_976 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Valuation F Γ) (c : Fin 4 → F) (X : Γ)
    (matrix_linear_le_lem_662 : u (mvpoly_poly_coeff_ne_zero_lem D c 0 1) ≤ X) (h12 : u (mvpoly_poly_coeff_ne_zero_lem D c 1 2) ≤ X) (h13 : u (mvpoly_poly_coeff_ne_zero_lem D c 1 3) ≤ X)
    (h23 : u (mvpoly_poly_coeff_ne_zero_lem D c 2 3) ≤ X) (h_ne_hyp_266 : u (mvpoly_poly_coeff_ne_zero_lem D c 0 2) ≤ X) (h_ne_zero_hyp_410 : u (mvpoly_poly_coeff_ne_zero_lem D c 0 3) ≤ X) :
    ∀ q : Fin 4 × Fin 4, u (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2) ≤ X := by
  have h_step_hyp_14074 : ∀ i j, u (mvpoly_poly_coeff_ne_zero_lem D c j i) = u (mvpoly_poly_coeff_ne_zero_lem D c i j) := artin_galois_eq_lem_6894 D u c
  have hd : ∀ i, u (mvpoly_poly_coeff_ne_zero_lem D c i i) ≤ X := fun i => by rw [artin_galois_eq_zero_lem_360]; simp
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hd _
    | exact matrix_linear_le_lem_662 | exact h_ne_hyp_266 | exact h_ne_zero_hyp_410 | exact h12 | exact h13 | exact h23
    | exact (h_step_hyp_14074 0 1).trans_le matrix_linear_le_lem_662 | exact (h_step_hyp_14074 0 2).trans_le h_ne_hyp_266
    | exact (h_step_hyp_14074 0 3).trans_le h_ne_zero_hyp_410 | exact (h_step_hyp_14074 1 2).trans_le h12
    | exact (h_step_hyp_14074 1 3).trans_le h13 | exact (h_step_hyp_14074 2 3).trans_le h23

theorem artin_galois_le_lem_946 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hm : 0 < IsCoreArithmeticEqPred w c) (hE : 0 < tensor_liouville_eq_lem D w c)
    (h_le_hyp_13234 : IsCoreArithmeticLtPred20 D w δ c ≤ (w 2 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2) ^ 2) :
    absDef w c ≤ w 4 * IsCoreArithmeticEqPred w c ^ 8 := by
  have hpos : coreArithmeticDef D w c ≤ IsCoreArithmeticLtPred20 D w δ c := by
    unfold IsCoreArithmeticLtPred20; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  by_contra hb
  rw [not_le] at hb
  have polynomial_rings_eq_lem_496 : 0 < absDef w c := lt_of_le_of_lt zero_le' hb
  simp only [coreArithmeticDef] at hpos
  rw [max_eq_left hb.le] at hpos
  have key : tensor_liouville_eq_lem D w c ^ 4 * absDef w c ^ 2 ≤
      (w 2 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2) ^ 2 * (IsCoreArithmeticEqPred w c ^ 4 * absDef w c) := by
    rw [← div_le_iff₀ (mul_pos (pow_pos hm 4) polynomial_rings_eq_lem_496)]
    exact le_trans hpos h_le_hyp_13234
  have : tensor_liouville_eq_lem D w c ^ 4 * absDef w c ^ 2 < tensor_liouville_eq_lem D w c ^ 4 * absDef w c ^ 2 := by
    calc tensor_liouville_eq_lem D w c ^ 4 * absDef w c ^ 2
        ≤ (w 2 * (IsCoreArithmeticEqPred w c * tensor_liouville_eq_lem D w c) ^ 2) ^ 2 * (IsCoreArithmeticEqPred w c ^ 4 * absDef w c) := key
      _ = (w 4 * IsCoreArithmeticEqPred w c ^ 8) * tensor_liouville_eq_lem D w c ^ 4 * absDef w c := by
          rw [h4]; simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
      _ < absDef w c * tensor_liouville_eq_lem D w c ^ 4 * absDef w c := by
          refine mul_lt_mul_of_pos_right ?_ polynomial_rings_eq_lem_496
          exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
      _ = tensor_liouville_eq_lem D w c ^ 4 * absDef w c ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  exact lt_irrefl _ this

theorem artin_galois_eq_lem_4446 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    coreArithmeticDef_1270 D δ (coreArithmeticDef_182 1 c) = (-(mvpoly_poly_coeff_ne_zero_lem D c 0 2 * (c 3 ^ 8 * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 1)) +
      (c 1 ^ 7 * polynomial_rings_eq_lem D δ c 3 ^ 2 - mvpoly_poly_coeff_ne_zero_lem D c 0 2 * (artinGaloisDef_44 c * c 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 2))) / c 3 ^ 14 := by
  have hmi : polynomial_rings_eq_lem D δ (coreArithmeticDef_182 1 c) 2 = -polynomial_rings_eq_lem D δ c 3 := by
    simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Matrix.of_apply, coreArithmeticDef_182, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    ring
  rw [coreArithmeticDef_1270, hmi]
  simp only [coreArithmeticDef_182, artinGaloisDef_44, mvpoly_poly_coeff_ne_zero_lem]
  simp
  ring

theorem artin_galois_eq_lem_1230 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    coreArithmeticDef_394 D δ (coreArithmeticDef_182 3 c) = (polynomial_rings_eq_lem D δ c 3 ^ 2 + c 2 * c 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) / c 3 ^ 7 := by
  have hmi : polynomial_rings_eq_lem D δ (coreArithmeticDef_182 3 c) 0 = -polynomial_rings_eq_lem D δ c 3 := by
    simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Matrix.of_apply, coreArithmeticDef_182, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    ring
  rw [coreArithmeticDef_394, hmi]
  simp only [coreArithmeticDef_182, mvpoly_poly_coeff_ne_zero_lem]
  simp
  ring

theorem artin_galois_prop_lem_2942 (hR : MatrixLinearNs100) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (hc : CoreArithmeticOneNs D c)
    (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c < 1) (hq : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 c)
    (h_le_hyp_13234 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 c ≤ (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2) ^ 2)
    (h_eq_hyp_6070 : S.polynomial_rings_lt_lem_158 4 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2 < polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c)
    (h13 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 3) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2) (d : S.Dir)
    (h_step_hyp_33862 : CombinatoricsGraphNs72 D (S.w d) (S.δ d) c)
    (hd : ¬ IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) c ≤ (S.w d 2 * (IsCoreArithmeticEqPred (S.w d) c * tensor_liouville_eq_lem D (S.w d) c) ^ 2) ^ 2) :
    polynomial_rings_eq_lem_2 D (S.w d) c * tensor_liouville_eq_lem D (S.w d) c ≤ coreArithmeticDef_458 D (S.w d) (S.δ d) c := by
  have := artin_galois_prop_lem_2888 (K := K) (F := F)
  have coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0 := hc.ne
  have hpos : ∀ (u : Valuation F Γ) {x : F}, x ≠ 0 → 0 < u x :=
    fun u x hx => (Valuation.pos_iff _).mpr hx
  obtain ⟨h3, h_step_hyp_42088⟩ := artin_galois_eq_lem_3796 S c hc hem
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := S.small
  obtain ⟨N, hN⟩ : ∃ N, norm_le_lem S.polynomial_rings_lt_lem_158 c = N := ⟨_, rfl⟩
  rw [hN] at h3
  have h_lt_hyp_628 : 0 < N := h3 ▸ hpos _ (coeff_ne_zero_of_val_lem 3)
  have val_fld_4070 : N ≠ 0 := h_lt_hyp_628.ne'
  have hle : ∀ i, S.polynomial_rings_lt_lem_158 (c i) ≤ N := fun i =>
    hN ▸ Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (c i)) (Finset.mem_univ i)
  obtain ⟨μ, hμ⟩ : ∃ μ, max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) = μ := ⟨_, rfl⟩
  have h_step_hyp_3646 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c = μ / N := by rw [IsCoreArithmeticEqPred, hN, hμ]
  have h_le_hyp_13864 : μ < N := by have h := hem; rwa [h_step_hyp_3646, div_lt_one₀ h_lt_hyp_628] at h
  have hμp : 0 < μ := hμ ▸ lt_of_lt_of_le (hpos _ (coeff_ne_zero_of_val_lem 0)) (le_max_left _ _)
  obtain ⟨E, hE⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) = E :=
    ⟨_, rfl⟩
  have h_step_hyp_52362 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c = E / N ^ 2 := by rw [tensor_liouville_eq_lem, hN, hE]
  have h_step_hyp_18002 : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ E := fun i j => hE ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) (Finset.mem_univ (i, j))
  have h_eq_hyp_6414 : 0 < E := lt_of_lt_of_le (hpos _ (hc.core_arithmetic_exists_lem_1016 0 2 (by decide))) (h_step_hyp_18002 0 2)
  have hN2 : 0 < N ^ 2 := pow_pos h_lt_hyp_628 2
  have hbe : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) ≤ S.polynomial_rings_lt_lem_158 4 * μ ^ 8 := by
    have h := artin_galois_le_lem_946 D S.polynomial_rings_lt_lem_158 S.δ0 c (by rw [h_step_hyp_3646]; exact div_pos hμp h_lt_hyp_628)
      (by rw [h_step_hyp_52362]; exact div_pos h_eq_hyp_6414 hN2) h_le_hyp_13234
    rw [absDef, hN, h_step_hyp_3646] at h
    field_simp at h

    exact h
  have h4 : S.polynomial_rings_lt_lem_158 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, Valuation.map_mul]
    calc S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 2 ≤ S.polynomial_rings_lt_lem_158 2 * 1 := mul_le_mul' le_rfl h2.le
      _ = S.polynomial_rings_lt_lem_158 2 := mul_one _
      _ < 1 := h2
  have h_step_hyp_21354 : 0 < S.polynomial_rings_lt_lem_158 4 := hpos _ (by norm_num)
  have h_step_hyp_10764 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) < μ ^ 8 := lt_of_le_of_lt hbe (by
    calc S.polynomial_rings_lt_lem_158 4 * μ ^ 8 < 1 * μ ^ 8 := mul_lt_mul_of_pos_right h4 (pow_pos hμp 8)
      _ = μ ^ 8 := one_mul _)
  obtain ⟨h_ne_hyp_144, h_le_hyp_8198, -⟩ := artin_galois_lt_lem_888 S.polynomial_rings_lt_lem_158 h2 (c 0) (c 1) μ (coeff_ne_zero_of_val_lem 1) hμ h_step_hyp_10764
  have h_step_hyp_1680 : c 2 ^ 8 - c 3 ^ 8 = artinGaloisDef_44 c := by
    simp only [artinGaloisDef_44]; linear_combination (-1 : F) * hc.eq
  have h_step_hyp_7454 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) < N ^ 8 := lt_trans h_step_hyp_10764 (pow_lt_pow_left₀ h_le_hyp_13864 zero_le (by norm_num))
  have h_le_hyp_10670 : max (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3)) = N := by rw [h3]; exact max_eq_right (hle 2)
  obtain ⟨h_step_hyp_18246, -, -⟩ :=
    artin_galois_lt_lem_888 S.polynomial_rings_lt_lem_158 h2 (c 2) (c 3) N (coeff_ne_zero_of_val_lem 3) h_le_hyp_10670 (by rw [h_step_hyp_1680]; exact h_step_hyp_7454)
  have h_step_hyp_31214 := hq
  rw [CombinatoricsGraphNs72, if_pos hem] at h_step_hyp_31214
  have h_step_hyp_34590 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) < E := by
    have h := lt_of_lt_of_le h_step_hyp_31214.1
      (le_of_le_of_eq (mul_le_mul' hem.le le_rfl) (one_mul (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c)))
    rw [suppCoeffSumDef_2, hN, h_step_hyp_52362] at h
    field_simp at h
    exact h
  have h_step_hyp_57286 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 3) < E := by
    rw [h_step_hyp_52362, hN, div_mul_cancel₀ _ hN2.ne'] at h13; exact h13
  have h_step_hyp_33912 : S.polynomial_rings_lt_lem_158 4 * μ ^ 2 * E <
      max (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3)) * N ^ 2 := by
    have h := h_eq_hyp_6070
    rw [h_step_hyp_3646, h_step_hyp_52362, polynomial_rings_eq_lem_2, hN] at h
    field_simp at h

    rwa [mul_comm (N ^ 2)] at h
  have h_step_hyp_18944 : 0 < S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) := hpos _ (hc.core_arithmetic_exists_lem_1016 0 1 (by decide))
  have hI2 := artin_galois_eq_lem_8368 D c hc.eq
  have h23 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) := by
    by_contra IsSumExistsPred28
    rw [not_lt] at IsSumExistsPred28
    rw [max_eq_right IsSumExistsPred28] at h_step_hyp_33912
    have h_step_hyp_15068 : 0 < S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3) := lt_of_lt_of_le h_step_hyp_18944 IsSumExistsPred28
    have hL : S.polynomial_rings_lt_lem_158 (c 2 ^ 7 * c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3) = N ^ 7 * μ * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, h_step_hyp_18246, h_le_hyp_8198]
    have hA : S.polynomial_rings_lt_lem_158 (c 0 ^ 7 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) < N ^ 7 * μ * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, h_ne_hyp_144, h3]
      calc μ ^ 7 * N * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) ≤ μ ^ 7 * N * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3) := mul_le_mul' le_rfl IsSumExistsPred28
        _ < N ^ 7 * μ * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3) := by
          apply mul_lt_mul_of_pos_right _ h_step_hyp_15068
          calc μ ^ 7 * N = μ ^ 6 * (μ * N) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
            _ < N ^ 6 * (μ * N) := mul_lt_mul_of_pos_right
                (pow_lt_pow_left₀ h_le_hyp_13864 zero_le (by norm_num)) (mul_pos hμp h_lt_hyp_628)
            _ = N ^ 7 * μ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hB : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c * mvpoly_poly_coeff_ne_zero_lem D c 1 3) ≤ S.polynomial_rings_lt_lem_158 4 * μ ^ 8 * E := by
      rw [Valuation.map_mul]; exact mul_le_mul' hbe (h_step_hyp_18002 1 3)
    have hsum : c 2 ^ 7 * c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 = c 0 ^ 7 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 + artinGaloisDef_44 c * mvpoly_poly_coeff_ne_zero_lem D c 1 3 := by
      linear_combination hI2
    have hL2 : N ^ 7 * μ * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3) ≤ S.polynomial_rings_lt_lem_158 4 * μ ^ 8 * E := by
      have h := Valuation.map_add S.polynomial_rings_lt_lem_158 (c 0 ^ 7 * c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) (artinGaloisDef_44 c * mvpoly_poly_coeff_ne_zero_lem D c 1 3)
      rw [← hsum, hL] at h
      rcases le_max_iff.mp h with h | h
      · exact absurd h (not_le.mpr hA)
      · exact le_trans h hB
    have hX : S.polynomial_rings_lt_lem_158 4 * μ ^ 2 * E * (N ^ 5 * μ) < S.polynomial_rings_lt_lem_158 4 * μ ^ 2 * E * μ ^ 6 := by
      calc S.polynomial_rings_lt_lem_158 4 * μ ^ 2 * E * (N ^ 5 * μ) < S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3) * N ^ 2 * (N ^ 5 * μ) :=
            mul_lt_mul_of_pos_right h_step_hyp_33912 (mul_pos (pow_pos h_lt_hyp_628 5) hμp)
        _ = N ^ 7 * μ * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ S.polynomial_rings_lt_lem_158 4 * μ ^ 8 * E := hL2
        _ = S.polynomial_rings_lt_lem_158 4 * μ ^ 2 * E * μ ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hY : μ ^ 6 < N ^ 5 * μ := by
      calc μ ^ 6 = μ ^ 5 * μ := pow_succ _ _
        _ < N ^ 5 * μ := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_le_hyp_13864 zero_le (by norm_num)) hμp
    exact absurd (lt_of_mul_lt_mul_left hX zero_le) (not_lt.mpr hY.le)
  rw [max_eq_left h23.le] at h_step_hyp_33912
  have h_step_hyp_51962 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < E := h23.trans h_step_hyp_34590
  have h_step_hyp_45926 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 2) < E := by
    have e : c 3 * mvpoly_poly_coeff_ne_zero_lem D c 1 2 = c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3 - c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 := by
      linear_combination artin_galois_eq_zero_lem_662 D c 1 2 3
    have h : S.polynomial_rings_lt_lem_158 (c 3 * mvpoly_poly_coeff_ne_zero_lem D c 1 2) < N * E := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [Valuation.map_mul, h_step_hyp_18246]; exact mul_lt_mul_of_pos_left h_step_hyp_57286 h_lt_hyp_628
      · rw [Valuation.map_mul, h_le_hyp_8198]
        calc μ * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3) ≤ N * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3) := mul_le_mul' h_le_hyp_13864.le le_rfl
          _ < N * E := mul_lt_mul_of_pos_left h_step_hyp_51962 h_lt_hyp_628
    rw [Valuation.map_mul, h3] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have h_step_hyp_58794 : S.polynomial_rings_lt_lem_158 (c 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 3 - c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 2) < N * E := by
    have e : c 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 3 - c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 2 = c 0 * mvpoly_poly_coeff_ne_zero_lem D c 2 3 := by
      linear_combination -(artin_galois_eq_zero_lem_662 D c 0 2 3)
    rw [e, Valuation.map_mul, h_ne_hyp_144]
    calc μ * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3) ≤ N * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3) := mul_le_mul' h_le_hyp_13864.le le_rfl
      _ < N * E := mul_lt_mul_of_pos_left h_step_hyp_51962 h_lt_hyp_628
  have h_step_hyp_38918 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 2) = E := by
    rcases (h_step_hyp_18002 0 3).lt_or_eq with h_step_hyp_62134 | h_step_hyp_57578
    · rcases (h_step_hyp_18002 0 2).lt_or_eq with h_step_hyp_38646 | h_step_hyp_47658
      · exfalso
        obtain ⟨X, hX⟩ : ∃ X, max (max (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 2)))
            (max (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 3)) (max (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 3))
              (max (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 2)) (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 3))))) = X := ⟨_, rfl⟩
        have hXE : X < E := hX ▸ max_lt (max_lt h_step_hyp_34590 h_step_hyp_45926)
          (max_lt h_step_hyp_57286 (max_lt h_step_hyp_51962 (max_lt h_step_hyp_38646 h_step_hyp_62134)))
        have hs : E ≤ X := hE ▸ Finset.sup_le fun q _ => artin_galois_le_lem_976 D S.polynomial_rings_lt_lem_158 c X
          (hX ▸ le_max_of_le_left (le_max_left _ _)) (hX ▸ le_max_of_le_left (le_max_right _ _))
          (hX ▸ le_max_of_le_right (le_max_left _ _))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))) q
        exact lt_irrefl _ (lt_of_le_of_lt hs hXE)
      · exact h_step_hyp_47658
    · have h1 : S.polynomial_rings_lt_lem_158 (c 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 3) = N * E := by rw [Valuation.map_mul, h_step_hyp_18246, h_step_hyp_57578]
      have h2' := Valuation.map_eq_of_sub_lt S.polynomial_rings_lt_lem_158 (x :=     c 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 3) (y := c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 2)
        (by rw [h1, ← Valuation.map_neg, neg_sub]; exact         h_step_hyp_58794)
      rw [Valuation.map_mul, h3, h1] at h2'
      exact mul_left_cancel₀ val_fld_4070 h2'

  have has_deriv_eq_lem_62 : S.w d 2 < 1 := by rw [artin_galois_eq_lem_4072]; exact S.small
  obtain ⟨CombinatoricsGraphNs1088, h_tot_deg_le_hyp_6⟩ : ∃ CombinatoricsGraphNs1088, norm_le_lem (S.w d) c = CombinatoricsGraphNs1088 := ⟨_, rfl⟩
  have h_step_hyp_3040 : S.w d (c 3) = CombinatoricsGraphNs1088 := (h_step_hyp_42088 d).trans h_tot_deg_le_hyp_6
  have h_lt_hyp_1334 : 0 < CombinatoricsGraphNs1088 := h_step_hyp_3040 ▸ hpos _ (coeff_ne_zero_of_val_lem 3)
  have h_step_hyp_12836 : ∀ i, S.w d (c i) ≤ CombinatoricsGraphNs1088 := fun i =>
    h_tot_deg_le_hyp_6 ▸ Finset.le_sup (f := fun i => S.w d (c i)) (Finset.mem_univ i)
  have h_eq_hyp_5678 : S.w d (c 2 ^ 8 - c 3 ^ 8) < CombinatoricsGraphNs1088 ^ 8 := by
    rw [← h_step_hyp_3040, ← map_pow]
    apply combinatorics_graph_lt_lem_84 S _ d
    rw [h_step_hyp_1680, map_pow, h3]; exact h_step_hyp_7454
  obtain ⟨h_step_hyp_43548, -, -⟩ := artin_galois_lt_lem_888 (S.w d) has_deriv_eq_lem_62 (c 2) (c 3) CombinatoricsGraphNs1088 (coeff_ne_zero_of_val_lem 3)
    (by rw [h_step_hyp_3040]; exact max_eq_right (h_step_hyp_12836 2)) h_eq_hyp_5678
  have h_step_hyp_30480 : S.w d (c 1) < CombinatoricsGraphNs1088 := by
    rw [← h_step_hyp_3040]; apply combinatorics_graph_lt_lem_84 S _ d; rw [h_le_hyp_8198, h3]; exact h_le_hyp_13864
  have h_ne_hyp_312 : S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 1) < S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 2) := combinatorics_graph_lt_lem_84 S (h_step_hyp_34590.trans_eq h_step_hyp_38918.symm) d
  have h_ne_hyp_158 : S.w d (mvpoly_poly_coeff_ne_zero_lem D c 1 2) < S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 2) := combinatorics_graph_lt_lem_84 S (h_step_hyp_45926.trans_eq h_step_hyp_38918.symm) d
  have h_step_hyp_22110 : S.w d (mvpoly_poly_coeff_ne_zero_lem D c 1 3) < S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 2) := combinatorics_graph_lt_lem_84 S (h_step_hyp_57286.trans_eq h_step_hyp_38918.symm) d
  have h_dvd_hyp_76 : S.w d (mvpoly_poly_coeff_ne_zero_lem D c 2 3) < S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 2) := combinatorics_graph_lt_lem_84 S (h_step_hyp_51962.trans_eq h_step_hyp_38918.symm) d
  have h_step_hyp_39342 : S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 3) = S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 2) := by
    have hlt : S.w d (c 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 3 - c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 2) < S.w d (c 3 * mvpoly_poly_coeff_ne_zero_lem D c 0 2) := by
      apply combinatorics_graph_lt_lem_84 S _ d
      rw [Valuation.map_mul, h3, h_step_hyp_38918]; exact h_step_hyp_58794
    have h := Valuation.map_eq_of_sub_lt (S.w d) hlt
    rw [Valuation.map_mul, Valuation.map_mul, h_step_hyp_43548, h_step_hyp_3040] at h
    exact mul_left_cancel₀ h_lt_hyp_1334.ne' h
  have h_eq_hyp_9592 : tensor_liouville_eq_lem D (S.w d) c ≤ S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 2) / CombinatoricsGraphNs1088 ^ 2 := by
    rw [tensor_liouville_eq_lem, h_tot_deg_le_hyp_6]
    exact div_le_div_of_nonneg_right (Finset.sup_le fun q _ => artin_galois_le_lem_976 D (S.w d) c _
      h_ne_hyp_312.le h_ne_hyp_158.le h_step_hyp_22110.le h_dvd_hyp_76.le le_rfl h_step_hyp_39342.le q) zero_le
  have h_eq_hyp_9094 : polynomial_rings_eq_lem_2 D (S.w d) c = S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 1) / CombinatoricsGraphNs1088 ^ 2 := by
    rw [polynomial_rings_eq_lem_2, h_tot_deg_le_hyp_6, max_eq_left (combinatorics_graph_lt_lem_84 S h23 d).le]
  have hLHS : polynomial_rings_eq_lem_2 D (S.w d) c * tensor_liouville_eq_lem D (S.w d) c ≤
      S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 1) / CombinatoricsGraphNs1088 ^ 2 * (S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 2) / CombinatoricsGraphNs1088 ^ 2) := by
    rw [h_eq_hyp_9094]; exact mul_le_mul' le_rfl h_eq_hyp_9592
  have h_le_hyp_9430 : ∀ k, derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 k c) ≤ coreArithmeticDef_458 D (S.w d) (S.δ d) c := fun k =>
    Finset.le_sup (f := fun k => derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 k c)) (Finset.mem_univ k)
  have schemes_curves_mem_lem_272 : derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 1 c) = CombinatoricsGraphNs1088 * S.w d (coreArithmeticDef_1270 D (S.δ d) (coreArithmeticDef_182 1 c)) := by
    rw [artin_galois_eq_lem_4430, artin_galois_eq_lem_6190, h_tot_deg_le_hyp_6, artinGaloisDef_1026, artin_galois_eq_lem_6190, h_tot_deg_le_hyp_6,
      if_neg (show ¬ S.w d (coreArithmeticDef_182 1 c 0) = CombinatoricsGraphNs1088 from h_step_hyp_30480.ne),
      if_pos (show S.w d (coreArithmeticDef_182 1 c 2) = CombinatoricsGraphNs1088 from h_step_hyp_3040)]
  have prop_fld_1940 : derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 3 c) = CombinatoricsGraphNs1088 * S.w d (coreArithmeticDef_394 D (S.δ d) (coreArithmeticDef_182 3 c)) := by
    rw [artin_galois_eq_lem_4430, artin_galois_eq_lem_6190, h_tot_deg_le_hyp_6, artinGaloisDef_1026, artin_galois_eq_lem_6190, h_tot_deg_le_hyp_6,
      if_pos (show S.w d (coreArithmeticDef_182 3 c 0) = CombinatoricsGraphNs1088 from h_step_hyp_3040)]

  obtain ⟨m, hm⟩ : ∃ m, polynomial_rings_eq_lem D (S.δ d) c 3 = m := ⟨_, rfl⟩
  have prop_fld_1538 : S.polynomial_rings_lt_lem_158 (-(mvpoly_poly_coeff_ne_zero_lem D c 0 2 * (c 3 ^ 8 * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 1))) =
      E * (N ^ 8 * N * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, h3,
      h_step_hyp_18246, h_step_hyp_38918]
  have h_log_hyp_324 : S.w d (-(mvpoly_poly_coeff_ne_zero_lem D c 0 2 * (c 3 ^ 8 * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 1))) =
      S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 2) * (CombinatoricsGraphNs1088 ^ 8 * CombinatoricsGraphNs1088 * S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, h_step_hyp_3040,
      h_step_hyp_43548]
  by_cases h_mem_hyp_3830 : S.polynomial_rings_lt_lem_158 (c 1 ^ 7 * m ^ 2) < S.polynomial_rings_lt_lem_158 (-(mvpoly_poly_coeff_ne_zero_lem D c 0 2 * (c 3 ^ 8 * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 1)))
  ·
    have val_fld_1674 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 2 * (artinGaloisDef_44 c * c 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 2)) <
        S.polynomial_rings_lt_lem_158 (-(mvpoly_poly_coeff_ne_zero_lem D c 0 2 * (c 3 ^ 8 * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 1))) := by
      rw [prop_fld_1538, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, h_step_hyp_38918, h_le_hyp_8198]
      apply mul_lt_mul_of_pos_left _ h_eq_hyp_6414
      calc S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 c) * μ * E ≤ S.polynomial_rings_lt_lem_158 4 * μ ^ 8 * μ * E :=
            mul_le_mul' (mul_le_mul' hbe le_rfl) le_rfl
        _ = S.polynomial_rings_lt_lem_158 4 * μ ^ 2 * E * μ ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ < S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) * N ^ 2 * μ ^ 7 := mul_lt_mul_of_pos_right h_step_hyp_33912 (pow_pos hμp 7)
        _ ≤ S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) * N ^ 2 * N ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h_le_hyp_13864.le 7)
        _ = N ^ 8 * N * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have h_step_hyp_14068 : S.polynomial_rings_lt_lem_158 (c 1 ^ 7 * m ^ 2 - mvpoly_poly_coeff_ne_zero_lem D c 0 2 * (artinGaloisDef_44 c * c 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 2)) <
        S.polynomial_rings_lt_lem_158 (-(mvpoly_poly_coeff_ne_zero_lem D c 0 2 * (c 3 ^ 8 * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 1))) :=
      lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h_mem_hyp_3830 val_fld_1674)
    have h_step_hyp_53118 := combinatorics_graph_lt_lem_84 S h_step_hyp_14068 d
    have hnum := Valuation.map_eq_of_sub_lt (S.w d)
      (x := -(mvpoly_poly_coeff_ne_zero_lem D c 0 2 * (c 3 ^ 8 * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 1)))
      (y := -(mvpoly_poly_coeff_ne_zero_lem D c 0 2 * (c 3 ^ 8 * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 1)) +
        (c 1 ^ 7 * m ^ 2 - mvpoly_poly_coeff_ne_zero_lem D c 0 2 * (artinGaloisDef_44 c * c 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 2)))
      (by rwa [add_sub_cancel_left])
    have hk := h_le_hyp_9430 1
    rw [schemes_curves_mem_lem_272, artin_galois_eq_lem_4446, hm, Valuation.map_div, hnum, h_log_hyp_324, map_pow, h_step_hyp_3040] at hk
    refine le_trans hLHS (le_of_eq_of_le ?_ hk)
    field_simp

  ·
    rw [not_lt, prop_fld_1538, Valuation.map_mul, map_pow, map_pow, h_le_hyp_8198] at h_mem_hyp_3830
    have hp0 : 0 < N ^ 2 * (E * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) := mul_pos hN2 (mul_pos h_eq_hyp_6414 h_step_hyp_18944)
    have hmi : N ^ 2 * (E * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) < S.polynomial_rings_lt_lem_158 m ^ 2 := by
      by_contra h
      rw [not_lt] at h
      have : E * (N ^ 8 * N * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) < E * (N ^ 8 * N * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) := by
        calc E * (N ^ 8 * N * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) ≤ μ ^ 7 * S.polynomial_rings_lt_lem_158 m ^ 2 := h_mem_hyp_3830
          _ ≤ μ ^ 7 * (N ^ 2 * (E * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1))) := mul_le_mul' le_rfl h
          _ < N ^ 7 * (N ^ 2 * (E * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1))) :=
              mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_le_hyp_13864 zero_le (by norm_num)) hp0
          _ = E * (N ^ 8 * N * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      exact lt_irrefl _ this
    have h1 : S.polynomial_rings_lt_lem_158 (c 3 ^ 2 * (mvpoly_poly_coeff_ne_zero_lem D c 0 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 1)) < S.polynomial_rings_lt_lem_158 (m ^ 2) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h3, h_step_hyp_38918]; exact hmi
    have h_step_hyp_60864 : S.polynomial_rings_lt_lem_158 (c 2 * c 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 1) < S.polynomial_rings_lt_lem_158 (m ^ 2) := by
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, h_step_hyp_18246, h_le_hyp_8198, h_step_hyp_38918]
      refine lt_trans ?_ hmi
      calc N * μ * E * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) = (μ * N) * (E * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) := by ac_rfl
        _ < (N * N) * (E * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h_le_hyp_13864 h_lt_hyp_628) (mul_pos h_eq_hyp_6414 h_step_hyp_18944)
        _ = N ^ 2 * (E * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) := by rw [pow_two]
    have hnum := Valuation.map_eq_of_sub_lt (S.w d) (x := m ^ 2)
      (y := m ^ 2 + c 2 * c 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 1)
      (by rw [add_sub_cancel_left]; exact combinatorics_graph_lt_lem_84 S h_step_hyp_60864 d)
    have hk := h_le_hyp_9430 3
    rw [prop_fld_1940, artin_galois_eq_lem_1230, hm, Valuation.map_div, hnum, map_pow (S.w d) (c 3), h_step_hyp_3040] at hk
    refine le_trans hLHS (le_trans ?_ hk)
    calc S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 1) / CombinatoricsGraphNs1088 ^ 2 * (S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 2) / CombinatoricsGraphNs1088 ^ 2) =
        CombinatoricsGraphNs1088 * (S.w d (c 3 ^ 2 * (mvpoly_poly_coeff_ne_zero_lem D c 0 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 1)) / CombinatoricsGraphNs1088 ^ 7) := by
          rw [Valuation.map_mul, Valuation.map_mul, map_pow, h_step_hyp_3040]
          field_simp
      _ ≤ CombinatoricsGraphNs1088 * (S.w d (m ^ 2) / CombinatoricsGraphNs1088 ^ 7) :=
          mul_le_mul' le_rfl (div_le_div_of_nonneg_right (combinatorics_graph_lt_lem_84 S h1 d).le zero_le)

theorem artin_galois_lt_lem_56 {F : Type} (x : Fin 4 → F) : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 x) = x := by
  funext i; fin_cases i <;> rfl

theorem artin_galois_eq_lem_6718 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    complex_analytic_eq_lem_4 a ζ (q.1, !q.2) = core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a ζ q) := by
  obtain ⟨i, b⟩ := q
  cases b <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, artin_galois_lt_lem_56]

theorem artin_galois_eq_lem_1078 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) : complex_analytic_eq_lem_4 a ζ (q.1, s) = complex_analytic_eq_lem_4 a ζ q ∨ complex_analytic_eq_lem_4 a ζ (q.1, s) = core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a ζ q) := by
  by_cases h : s = q.2
  · left; rw [h]
  · right
    have e : s = !q.2 := by cases s <;> cases hq : q.2 <;> simp_all
    rw [e, artin_galois_eq_lem_6718]

theorem artin_galois_eq_lem_362 (f : Fin 4 → Γ) :
    (Finset.univ.sup fun k => f (k + 2)) = Finset.univ.sup f := by
  rw [artin_galois_lt_lem_378, artin_galois_lt_lem_378]
  exact max_comm _ _

theorem artin_galois_eq_lem_6024 {F : Type} (x : Fin 4 → F) (k : Fin 4) :
    coreArithmeticDef_182 k (core_arithmetic_prop_lem_170 x) = coreArithmeticDef_182 (k + 2) x := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem artin_galois_eq_lem_550 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    coreArithmeticDef_458 D v δ (core_arithmetic_prop_lem_170 x) = coreArithmeticDef_458 D v δ x := by
  unfold coreArithmeticDef_458
  simp only [artin_galois_eq_lem_6024]
  exact artin_galois_eq_lem_362 (fun k => derivDef_100 D v δ (coreArithmeticDef_182 k x))

theorem artin_galois_eq_lem_4994 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x : Fin 4 → F) (k : Fin 4) :
    polynomial_rings_eq_lem D δ (core_arithmetic_prop_lem_170 x) k = polynomial_rings_eq_lem D δ x (k + 2) := by
  unfold polynomial_rings_eq_lem
  congr 1
  fin_cases k <;>
    simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, core_arithmetic_prop_lem_170, Fin.succAbove, Fin.lt_def] <;> ring

theorem artin_galois_eq_lem_9496 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    matrix_linear_ne_zero_lem_760 D w δ (core_arithmetic_prop_lem_170 x) = matrix_linear_ne_zero_lem_760 D w δ x := by
  have e : mvpolyPolySumDef_62 D w δ (core_arithmetic_prop_lem_170 x) = fun k => mvpolyPolySumDef_62 D w δ x (k + 2) := by
    funext k
    simp only [mvpolyPolySumDef_62, artin_galois_eq_lem_4994, artin_galois_eq_lem_6618]
  rw [matrix_linear_ne_zero_lem_760, matrix_linear_ne_zero_lem_760, e, artin_galois_eq_lem_362]

theorem artin_galois_eq_lem_9368 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) : absDef w (core_arithmetic_prop_lem_170 x) = absDef w x := by
  have e : artinGaloisDef_44 (core_arithmetic_prop_lem_170 x) = artinGaloisDef_44 x := by
    simp only [artinGaloisDef_44, core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-1 : F) * heq
  rw [absDef, absDef, e, artin_galois_eq_lem_6618]

theorem artin_galois_le_lem_2348 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    IsCoreArithmeticEqPred v c ≤ 1 := by
  rcases eq_or_ne (norm_le_lem v c) 0 with h | h
  · rw [IsCoreArithmeticEqPred, h, div_zero]; exact zero_le'
  · rw [IsCoreArithmeticEqPred, div_le_one₀ (lt_of_le_of_ne zero_le' (Ne.symm h)), norm_le_lem, artin_galois_lt_lem_378]
    exact le_max_left _ _

theorem artin_galois_prop_lem_2872 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : ¬ IsCoreArithmeticEqPred w c < 1) (hR : CombinatoricsGraphNs72 D w δ c) :
    CombinatoricsGraphNs72 D w δ (core_arithmetic_prop_lem_170 c) := by
  rw [CombinatoricsGraphNs72, if_neg hem] at hR
  obtain ⟨h_step_hyp_34094, hnb, hnn, hjm⟩ := hR
  have h_step_hyp_18046 : IsCoreArithmeticEqPred w c = 1 := le_antisymm (artin_galois_le_lem_2348 w c) (not_lt.mp hem)
  have hna : ¬ IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 c) < 1 := by rw [h_step_hyp_34094]; exact lt_irrefl 1
  rw [CombinatoricsGraphNs72, if_neg hna, artin_galois_lt_lem_56, artin_galois_eq_lem_9368 w c heq,
    artin_galois_eq_lem_1694, artin_galois_eq_lem_306, artin_galois_eq_lem_9496]
  exact ⟨h_step_hyp_18046, hnb, hnn, hjm⟩

theorem artin_galois_not_lem_40 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (hc : CoreArithmeticOneNs D c)
    (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c < 1) (d : S.Dir) : ¬ CombinatoricsGraphNs72 D (S.w d) (S.δ d) (core_arithmetic_prop_lem_170 c) := by
  obtain ⟨h3, h_poly_hyp_102⟩ := artin_galois_eq_lem_3796 S c hc hem
  have core_arithmetic_le_lem_1142 : (0 : Γ) < norm_le_lem S.polynomial_rings_lt_lem_158 c := by rw [← h3]; exact (Valuation.pos_iff _).mpr (hc.ne 3)
  have matrix_linear_le_lem_662 : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) < S.polynomial_rings_lt_lem_158 (c 3) := by
    rw [h3]; exact (div_lt_one₀ core_arithmetic_le_lem_1142).mp hem
  have core_arithmetic_exists_lem_828 := combinatorics_graph_lt_lem_84 S (lt_of_le_of_lt (le_max_left _ _) matrix_linear_le_lem_662) d
  have core_arithmetic_eq_lem_3242 := combinatorics_graph_lt_lem_84 S (lt_of_le_of_lt (le_max_right _ _) matrix_linear_le_lem_662) d
  have hnd : (0 : Γ) < norm_le_lem (S.w d) c := by
    rw [← h_poly_hyp_102 d]; exact (Valuation.pos_iff _).mpr (hc.ne 3)
  have h_step_hyp_8340 : IsCoreArithmeticEqPred (S.w d) c < 1 := by
    rw [IsCoreArithmeticEqPred, div_lt_one₀ hnd, ← h_poly_hyp_102 d]; exact max_lt core_arithmetic_exists_lem_828 core_arithmetic_eq_lem_3242
  have h_not_hyp_60 : ¬ IsCoreArithmeticEqPred (S.w d) (core_arithmetic_prop_lem_170 c) < 1 := by
    intro h
    rw [IsCoreArithmeticEqPred, artin_galois_eq_lem_6618, div_lt_one₀ hnd, ← h_poly_hyp_102 d] at h
    exact absurd h (not_lt.mpr (le_max_right (S.w d (c 2)) (S.w d (c 3))))
  intro hR
  rw [CombinatoricsGraphNs72, if_neg h_not_hyp_60, artin_galois_lt_lem_56] at hR
  rw [hR.1] at h_step_hyp_8340
  exact lt_irrefl _ h_step_hyp_8340

theorem artin_galois_prop_lem_2678 (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (hB : ConvexMeasureNs48 S a (algebraMap K F z) X)
    (h_eq_hyp_6070 : S.polynomial_rings_lt_lem_158 2 * X < matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z)) (q : Fin 3 × Bool)
    (hq : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_le_hyp_13234 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≤
      (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (abs_exists_lem_488 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) = polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) :
    ∀ d s, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s)) →
      ¬ IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s)) * tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≤
        max (coreArithmeticDef_458 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s))) (S.polynomial_rings_lt_lem_158 2 * X) := by
  intro d s h_step_hyp_33862 h_step_hyp_56088
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_hyp_5396 := hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a _ S.small S.matrix_linear_eq_lem_1908 hζ hs q
  have mvpoly_poly_supp_mem_lem_114 : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := h_step_hyp_5396.1
  have hA := artin_galois_prop_lem_2576 hC hT K F D S a z X hz hs hB q hq d s h_step_hyp_33862 h_step_hyp_56088
  have h_step_hyp_57970 := artin_galois_eq_lem_1078 a (algebraMap K F z) q s
  have h_le_hyp_9430 : coreArithmeticDef_458 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s)) =
      coreArithmeticDef_458 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := by
    rcases h_step_hyp_57970 with h | h
    · rw [h]
    · rw [h, artin_galois_eq_lem_550]
  rw [h_le_hyp_9430]
  refine le_trans ?_ (le_max_left _ _)
  set c := complex_analytic_eq_lem_4 a (algebraMap K F z) q with h_step_hyp_53444
  have h4 : S.polynomial_rings_lt_lem_158 4 = S.polynomial_rings_lt_lem_158 2 ^ 2 := by rw [← map_pow]; norm_num
  have h_step_hyp_6858 : S.polynomial_rings_lt_lem_158 4 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2 < polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c := by
    rw [← abs_exists_lem_488, h4, pow_two, mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_right hA _) h_eq_hyp_6070
  have core_arithmetic_le_lem_1142 : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := by
    rw [norm_le_lem, artin_galois_lt_lem_378]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (mvpoly_poly_supp_mem_lem_114.ne 0))
      (le_trans (le_max_left _ _) (le_max_left _ _)))
  by_cases hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c < 1
  · have hq' := hq
    rw [CombinatoricsGraphNs72, if_pos hem] at hq'
    obtain ⟨hpn, -⟩ := hq'
    have hsq : complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s) = c := by
      rcases h_step_hyp_57970 with h | h
      · exact h
      · exact absurd (h ▸ h_step_hyp_33862) (artin_galois_not_lem_40 S c mvpoly_poly_supp_mem_lem_114 hem d)
    rw [hsq] at h_step_hyp_33862 h_step_hyp_56088
    have h_le_hyp_10920 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 3) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 := by
      rw [tensor_liouville_eq_lem, div_mul_cancel₀ _ (pow_ne_zero 2 core_arithmetic_le_lem_1142)]
      exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c p.1 p.2))
        (Finset.mem_univ (1, 3))
    rcases eq_or_lt_of_le h_le_hyp_10920 with h13 | h13
    · obtain ⟨hnb, h23, h_le_hyp_3482, h_step_hyp_46162⟩ :=
        artin_galois_prop_lem_1840 hR K F D S.polynomial_rings_lt_lem_158 S.δ0 S.small S.matrix_linear_eq_lem_1908 c mvpoly_poly_supp_mem_lem_114 hem hpn h_le_hyp_13234 h_step_hyp_6858 h13
      exact artin_galois_prop_lem_2772 S c mvpoly_poly_supp_mem_lem_114 hem hpn hnb h23 ⟨h_le_hyp_3482, h_step_hyp_46162⟩ h_step_hyp_6858 d
    · exact artin_galois_prop_lem_2942 hR K F D S c mvpoly_poly_supp_mem_lem_114 hem hq h_le_hyp_13234 h_step_hyp_6858 h13 d h_step_hyp_33862 h_step_hyp_56088
  · have hq' := hq
    rw [CombinatoricsGraphNs72, if_neg hem] at hq'
    obtain ⟨h_step_hyp_34094, hnb, hnn, -⟩ := hq'
    have h_step_hyp_18046 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c = 1 := le_antisymm (artin_galois_le_lem_2348 _ _) (not_lt.mp hem)
    have h_eq_hyp_5188 : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 c) := artin_galois_prop_lem_2872 D S.polynomial_rings_lt_lem_158 S.δ0 c mvpoly_poly_supp_mem_lem_114.eq hem hq
    have norm_le_lem_540 : complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, !q.2) = core_arithmetic_prop_lem_170 c := artin_galois_eq_lem_6718 _ _ q
    have h_le_hyp_3974 : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, !q.2)) := by rw [norm_le_lem_540]; exact h_eq_hyp_5188
    have hz2 := ((hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a _ S.small S.matrix_linear_eq_lem_1908 hζ hs (q.1, !q.2)).2 h_le_hyp_3974).1
    have matrix_linear_eq_lem_13028 := (h_step_hyp_5396.2 hq).1
    have h_eq_hyp_7932 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 c) = IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 c := by
      rw [← norm_le_lem_540, ← hz2, matrix_linear_eq_lem_13028]
    have h_le_hyp_13400 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 c ≤ (S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 2) ^ 2 := by
      rw [h_step_hyp_18046, one_mul] at h_le_hyp_13234; exact h_le_hyp_13234
    have hmi := artin_galois_prop_lem_290 hR K F D S.polynomial_rings_lt_lem_158 S.δ0 S.small S.matrix_linear_eq_lem_1908 c mvpoly_poly_supp_mem_lem_114 h_step_hyp_18046 h_step_hyp_34094 hnb hnn h_le_hyp_13400
      (by rw [h_eq_hyp_7932]; exact h_le_hyp_13400)
    have hE : 0 < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c := by
      rw [tensor_liouville_eq_lem]
      refine div_pos (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (mvpoly_poly_supp_mem_lem_114.core_arithmetic_exists_lem_1016 0 1 (by decide)))
        (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c p.1 p.2))
          (Finset.mem_univ (0, 1)))) (pow_pos (zero_lt_iff.mpr core_arithmetic_le_lem_1142) 2)
    have h2 : (0 : Γ) < S.polynomial_rings_lt_lem_158 2 := by
      have := artin_galois_prop_lem_2888 (K := K) (F := F)
      exact (Valuation.pos_iff _).mpr two_ne_zero
    have hX : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 c ≤ X ^ 2 := by
      rw [← matrix_linear_eq_lem_13028]; exact hB.2.2.1
    have hlt := artin_galois_lt_lem_372 D S.polynomial_rings_lt_lem_158 S.δ0 c X h_step_hyp_18046 hE h2 hX (abs_exists_lem_488 ▸ h_eq_hyp_6070) h_le_hyp_13234
    rw [h_step_hyp_18046, one_mul] at h_step_hyp_6858
    exact artin_galois_prop_lem_1490 S c mvpoly_poly_supp_mem_lem_114 h_step_hyp_18046 h_step_hyp_34094 hnb hnn hlt hmi h_step_hyp_6858 d

end ArtinGaloisNs1526

theorem artin_galois_prop_lem_2896 (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (hB : ConvexMeasureNs48 S a (algebraMap K F z) X)
    (h_eq_hyp_6070 : S.polynomial_rings_lt_lem_158 2 * X < matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_le_hyp_13234 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≤
      (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (abs_exists_lem_488 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) = polynomial_rings_eq_lem_2 D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ k = matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * norm_le_lem (S.w d) a ^ k ≤ max (matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.polynomial_rings_lt_lem_158 2 * X) := by
  exact artin_galois_prop_lem_1406 hC hT K F D S a z X hz hs hB h_eq_hyp_6070 q hq h_le_hyp_13234 abs_exists_lem_488
    (ArtinGaloisNs1526.artin_galois_prop_lem_2678 hR hC hT K F D S a z X hz hs hB h_eq_hyp_6070 q hq h_le_hyp_13234 abs_exists_lem_488)

def artinGaloisDef_620 : (ℝ ×ₗ ℤ) →+ (ℝ ×ₗ ℤ) where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    apply (toLex : ℝ × ℤ ≃ _).symm.injective
    simp

def monoDef_24 : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative artinGaloisDef_620)

theorem mono_abs_le_lem_4 : Monotone monoDef_24 := by
  intro x y h
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe x =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe y =>
      simp only [monoDef_24, WithZero.map'_coe, WithZero.coe_le_coe] at h ⊢
      rw [← Multiplicative.toAdd_le] at h ⊢
      show toLex ((ofLex (Multiplicative.toAdd x)).1, (0:ℤ)) ≤
        toLex ((ofLex (Multiplicative.toAdd y)).1, 0)
      rcases Prod.Lex.le_iff.mp h with h | ⟨h, _⟩
      · exact Prod.Lex.le_iff.mpr (Or.inl h)
      · exact Prod.Lex.le_iff.mpr (Or.inr ⟨h, le_rfl⟩)

theorem artin_galois_eq_lem_8024 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    monoDef_24 (x : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1,
      (0:ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem abs_eq_lem_206 {x : Γ} (h : IsPolynomialRingsIffPred48 x = 0) : monoDef_24 x = x := by
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe x =>
    rw [artin_galois_eq_lem_8024]
    simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h
    have e : (ofLex (Multiplicative.toAdd x)) = ((ofLex (Multiplicative.toAdd x)).1, 0) :=
      Prod.ext rfl h
    exact congrArg (fun p => ((Multiplicative.ofAdd (toLex p) : Multiplicative (ℝ ×ₗ ℤ)) : Γ))
      e.symm

theorem artin_galois_eq_lem_9674 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : matrixLinearDef_900 x = matrixLinearDef_900 y) :
    monoDef_24 x = monoDef_24 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [artin_galois_eq_lem_8024, artin_galois_eq_lem_8024, h]

theorem artin_galois_eq_lem_9024 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (g : F) : monoDef_24 (S.w d g) = monoDef_24 (S.polynomial_rings_lt_lem_158 g) := by
  by_cases hg : g = 0
  · simp [hg]
  · exact artin_galois_eq_lem_9674 ((Valuation.ne_zero_iff _).mpr hg)
      ((Valuation.ne_zero_iff _).mpr hg) (S.size d g)

theorem artin_galois_eq_lem_5396 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) : S.polynomial_rings_lt_lem_158.map monoDef_24 mono_abs_le_lem_4 = S.polynomial_rings_lt_lem_158 :=
  Valuation.ext fun g => by rw [Valuation.map_apply]; exact abs_eq_lem_206 (S.prop_fld_810 g)

theorem artin_galois_eq_lem_6404 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : (S.w d).map monoDef_24 mono_abs_le_lem_4 = S.polynomial_rings_lt_lem_158 :=
  Valuation.ext fun g => by
    rw [Valuation.map_apply, artin_galois_eq_lem_9024]; exact abs_eq_lem_206 (S.prop_fld_810 g)

theorem artin_galois_eq_lem_944 {F : Type} [Field F] (v : Valuation F Γ) (g : F) :
    monoDef_24 (v g) = v.map monoDef_24 mono_abs_le_lem_4 g := rfl

theorem artin_galois_eq_lem_1512 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    monoDef_24 (norm_le_lem v x) = norm_le_lem (v.map monoDef_24 mono_abs_le_lem_4) x := by
  unfold norm_le_lem
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ mono_abs_le_lem_4 rfl]
  rfl

theorem artin_galois_eq_lem_3126 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    monoDef_24 (IsCoreArithmeticEqPred v x) = IsCoreArithmeticEqPred (v.map monoDef_24 mono_abs_le_lem_4) x := by
  unfold IsCoreArithmeticEqPred
  rw [map_div₀, mono_abs_le_lem_4.map_max, artin_galois_eq_lem_1512]
  rfl

theorem artin_galois_eq_lem_2134 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    monoDef_24 (absDef v x) = absDef (v.map monoDef_24 mono_abs_le_lem_4) x := by
  unfold absDef
  rw [map_div₀, map_pow, artin_galois_eq_lem_1512]
  rfl

theorem artin_galois_eq_lem_10334 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) :
    monoDef_24 (tensor_liouville_eq_lem D v x) = tensor_liouville_eq_lem D (v.map monoDef_24 mono_abs_le_lem_4) x := by
  unfold tensor_liouville_eq_lem
  rw [map_div₀, map_pow, artin_galois_eq_lem_1512,
    Finset.apply_sup_eq_sup_comp_of_linearOrder _ mono_abs_le_lem_4 rfl]
  rfl

theorem artin_galois_eq_lem_5850 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) :
    monoDef_24 (polynomial_rings_eq_lem_2 D v x) = polynomial_rings_eq_lem_2 D (v.map monoDef_24 mono_abs_le_lem_4) x := by
  unfold polynomial_rings_eq_lem_2
  rw [map_div₀, map_pow, mono_abs_le_lem_4.map_max, artin_galois_eq_lem_1512]
  rfl

theorem artin_galois_eq_lem_8886 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F)
    (core_arithmetic_eq_lem_15176 : v.map monoDef_24 mono_abs_le_lem_4 = v) :
    monoDef_24 (IsCoreArithmeticLtPred20 D v δ x) = IsCoreArithmeticLtPred20 D v δ x := by
  unfold IsCoreArithmeticLtPred20 coreArithmeticDef
  rw [mono_abs_le_lem_4.map_max, mono_abs_le_lem_4.map_max, apply_ite monoDef_24, map_zero]
  simp only [map_pow, map_mul, map_div₀, mono_abs_le_lem_4.map_max, artin_galois_eq_lem_5850,
    artin_galois_eq_lem_2134, artin_galois_eq_lem_10334, artin_galois_eq_lem_3126, artin_galois_eq_lem_944, core_arithmetic_eq_lem_15176]

theorem artin_galois_lt_lem_672 {F : Type} (x : Fin 4 → F) : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 x) = x := by
  funext i; fin_cases i <;> rfl

theorem artin_galois_le_lem_1600 {F : Type} (x : Fin 4 → F) : core_arithmetic_prop_lem_170 x = x ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl

theorem artin_galois_eq_lem_10172 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (y : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 y) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D y q.1 q.2) := by
  refine Finset.sup_le fun p _ => ?_
  rw [artin_galois_le_lem_1600]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D y q.1 q.2))
    (Finset.mem_univ (![2, 3, 0, 1] p.1, ![2, 3, 0, 1] p.2))

theorem artin_galois_eq_lem_5988 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) : tensor_liouville_eq_lem D v (core_arithmetic_prop_lem_170 x) = tensor_liouville_eq_lem D v x := by
  have hA : norm_le_lem v (core_arithmetic_prop_lem_170 x) = norm_le_lem v x := artin_galois_eq_lem_6190 v x 2
  unfold tensor_liouville_eq_lem
  rw [hA]
  congr 1
  apply le_antisymm (artin_galois_eq_lem_10172 D v x)
  have h := artin_galois_eq_lem_10172 D v (core_arithmetic_prop_lem_170 x)
  rwa [artin_galois_lt_lem_672] at h

theorem artin_galois_eq_lem_6936 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    coreArithmeticDef_458 D v δ (core_arithmetic_prop_lem_170 x) = coreArithmeticDef_458 D v δ x := by
  have h0 : coreArithmeticDef_182 0 (core_arithmetic_prop_lem_170 x) = coreArithmeticDef_182 2 x := rfl
  have h1 : coreArithmeticDef_182 1 (core_arithmetic_prop_lem_170 x) = coreArithmeticDef_182 3 x := by funext i; fin_cases i <;> rfl
  have h2 : coreArithmeticDef_182 2 (core_arithmetic_prop_lem_170 x) = coreArithmeticDef_182 0 x := artin_galois_lt_lem_672 x
  have h3 : coreArithmeticDef_182 3 (core_arithmetic_prop_lem_170 x) = coreArithmeticDef_182 1 x := by funext i; fin_cases i <;> rfl
  unfold coreArithmeticDef_458
  simp only [artin_galois_lt_lem_378, h0, h1, h2, h3]
  exact max_comm _ _

theorem artin_galois_lt_lem_810 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (coeff_ne_zero_of_val_lem : ∀ i, x i ≠ 0) : 0 < norm_le_lem v x :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (coeff_ne_zero_of_val_lem 0)))
    (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 0))

theorem artin_galois_le_lem_420 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (coeff_ne_zero_of_val_lem : ∀ i, x i ≠ 0) : IsCoreArithmeticEqPred v x ≤ 1 := by
  unfold IsCoreArithmeticEqPred
  rw [div_le_one₀ (artin_galois_lt_lem_810 v x coeff_ne_zero_of_val_lem)]
  exact max_le (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 1))

theorem artin_galois_not_lem_20 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (coeff_ne_zero_of_val_lem : ∀ i, x i ≠ 0) (h1 : IsCoreArithmeticEqPred v x < 1) (h2 : IsCoreArithmeticEqPred v (core_arithmetic_prop_lem_170 x) < 1) : False := by
  have hpos := artin_galois_lt_lem_810 v x coeff_ne_zero_of_val_lem
  have hA : norm_le_lem v (core_arithmetic_prop_lem_170 x) = norm_le_lem v x := artin_galois_eq_lem_6190 v x 2
  unfold IsCoreArithmeticEqPred at h1 h2
  rw [div_lt_one₀ hpos] at h1
  rw [hA, div_lt_one₀ hpos] at h2
  have h4 : norm_le_lem v x = max (max (v (x 0)) (v (x 1))) (max (v (x 2)) (v (x 3))) := artin_galois_lt_lem_378
  have h2' : max (v (x 2)) (v (x 3)) < norm_le_lem v x := h2
  have h5 := max_lt h1 h2'
  rw [← h4] at h5
  exact lt_irrefl _ h5

theorem artin_galois_eq_lem_4940 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) : complex_analytic_eq_lem_4 a ζ (q.1, s) = complex_analytic_eq_lem_4 a ζ q ∨ complex_analytic_eq_lem_4 a ζ (q.1, s) = core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a ζ q) := by
  obtain ⟨i, t⟩ := q
  cases s <;> cases t <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, artin_galois_lt_lem_672]

theorem artin_galois_prop_lem_2440 (hC : Choice) (hT : IsWittSubspaceEqPred) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (q : Fin 3 × Bool)
    (hq : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_le_hyp_13234 : ¬ IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≤
      (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) *
        tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2) ^ 2) (d : S.Dir) :
    matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z) =
      coreArithmeticDef_458 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_hyp_43548 : S.w d 2 < 1 := by
    by_contra h
    have h' := mono_abs_le_lem_4 (not_lt.mp h)
    rw [map_one, artin_galois_eq_lem_9024, abs_eq_lem_206 (S.prop_fld_810 2)] at h'
    exact absurd S.small (not_lt.mpr h')
  obtain ⟨mvpoly_poly_supp_mem_lem_114, val_fld_5594⟩ := hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a _ S.small S.matrix_linear_eq_lem_1908 hζ hs q
  obtain ⟨h_step_hyp_10492, -, -⟩ := val_fld_5594 hq
  obtain ⟨hx0, h_step_hyp_26526⟩ := hT K F D S a z 1 hz hs
  obtain ⟨hxd, hlg, sumDef_588⟩ := h_step_hyp_26526 d
  obtain ⟨s', hs'⟩ := sumDef_588 q.1 ⟨q.2, hq⟩
  obtain ⟨-, h_eq_hyp_7304⟩ := hC K F D (S.w d) (S.δ d) a _ h_step_hyp_43548 (S.ap d) hζ hs (q.1, s')
  obtain ⟨h_step_hyp_14790, h_step_hyp_44976, -⟩ := h_eq_hyp_7304 hs'
  have h_step_hyp_57970 := artin_galois_eq_lem_4940 a (algebraMap K F z) q s'
  set c := complex_analytic_eq_lem_4 a (algebraMap K F z) q with hc
  set c' := complex_analytic_eq_lem_4 a (algebraMap K F z) (q.1, s') with hc'
  have hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c' = IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c ∧ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c' = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c := by
    rcases h_step_hyp_57970 with h | h
    · rw [h]; exact ⟨rfl, rfl⟩
    · refine ⟨?_, by rw [h, artin_galois_eq_lem_5988]⟩
      have hA : ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c < 1 := by
        intro hlt
        have h_val_hyp_70 : IsCoreArithmeticEqPred (S.w d) c < 1 := by
          by_contra IsSumExistsPred28
          have h' := mono_abs_le_lem_4 (not_lt.mp IsSumExistsPred28)
          rw [map_one, artin_galois_eq_lem_3126, artin_galois_eq_lem_6404] at h'
          exact absurd hlt (not_lt.mpr h')
        have hna : ¬ IsCoreArithmeticEqPred (S.w d) (core_arithmetic_prop_lem_170 c) < 1 := artin_galois_not_lem_20 (S.w d) c mvpoly_poly_supp_mem_lem_114.ne h_val_hyp_70
        rw [h] at hs'
        unfold CombinatoricsGraphNs72 at hs'
        rw [if_neg hna, artin_galois_lt_lem_672] at hs'
        exact absurd hs'.1 (ne_of_lt h_val_hyp_70)
      have hq' := hq
      unfold CombinatoricsGraphNs72 at hq'
      rw [if_neg hA] at hq'
      rw [h, hq'.1]
      exact (le_antisymm (artin_galois_le_lem_420 S.polynomial_rings_lt_lem_158 c mvpoly_poly_supp_mem_lem_114.ne) (not_lt.mp hA)).symm
  have hnd : ¬ IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) c' ≤
      (S.w d 2 * (IsCoreArithmeticEqPred (S.w d) c' * tensor_liouville_eq_lem D (S.w d) c') ^ 2) ^ 2 := by
    intro hle
    have hm := mono_abs_le_lem_4 hle
    rw [← h_step_hyp_14790, artin_galois_eq_lem_9674 hxd hx0 hlg, h_step_hyp_10492,
      artin_galois_eq_lem_8886 D S.polynomial_rings_lt_lem_158 S.δ0 c (artin_galois_eq_lem_5396 S)] at hm
    simp only [map_pow, map_mul, artin_galois_eq_lem_3126, artin_galois_eq_lem_10334, artin_galois_eq_lem_944,
      artin_galois_eq_lem_6404, hem.1, hem.2] at hm
    exact h_le_hyp_13234 hm
  rw [h_step_hyp_44976, IsCoreArithmeticLePred184, if_neg hnd]
  rcases h_step_hyp_57970 with h | h
  · rw [h]
  · rw [h, artin_galois_eq_lem_6936]

theorem artin_galois_prop_lem_804 (hC : Choice) (hT : IsWittSubspaceEqPred) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (q : Fin 3 × Bool)
    (hq : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_le_hyp_13234 : ¬ IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≤
      (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) *
        tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (abs_exists_lem_488 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) = coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_step_hyp_47996 : ∀ linear_recurrence_eq_lem_476 : Fin 4, coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) =
      derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) → ∀ d,
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) -
        artinGaloisDef_1026 D (S.w d) (S.δ d) (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))) <
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)))) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ k = matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * norm_le_lem (S.w d) a ^ k ≤
        max (matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.polynomial_rings_lt_lem_158 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨linear_recurrence_eq_lem_476, core_arithmetic_exists_lem_758⟩ := artin_galois_exists_lem_974 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)
  refine ⟨artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)), 1, one_pos, ?_, ?_⟩
  · rw [pow_one, abs_exists_lem_488, core_arithmetic_exists_lem_758, artin_galois_eq_lem_4430, artin_galois_eq_lem_6190, artin_galois_eq_lem_6098 S.polynomial_rings_lt_lem_158 a (artin_galois_eq_lem_9542 S.polynomial_rings_lt_lem_158 hζ)]
    exact mul_comm _ _
  · refine core_arithmetic_le_lem_884 S a (fun d => max (matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z))
      (S.polynomial_rings_lt_lem_158 2 * X)) _ 1 fun d => ?_
    refine ⟨artinGaloisDef_1026 D (S.w d) (S.δ d) (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)), ?_, h_step_hyp_47996 linear_recurrence_eq_lem_476 core_arithmetic_exists_lem_758 d⟩
    have h1 := artin_galois_eq_lem_4430 D (S.w d) (S.δ d) (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    rw [artin_galois_eq_lem_6190, artin_galois_eq_lem_6098 (S.w d) a (artin_galois_eq_lem_9542 (S.w d) hζ)] at h1
    rw [pow_one, mul_comm (S.w d _), ← h1, artin_galois_prop_lem_2440 hC hT K F D S a z hz hs q hq h_le_hyp_13234 d]
    exact le_trans (Finset.le_sup (f := fun k => derivDef_100 D (S.w d) (S.δ d)
      (coreArithmeticDef_182 k (complex_analytic_eq_lem_4 a (algebraMap K F z) q))) (Finset.mem_univ linear_recurrence_eq_lem_476)) (le_max_left _ _)

theorem artin_galois_lt_lem_538 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (b : Fin 4 → F) (d : S.Dir)
    (h_step_hyp_47926 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 b - artinGaloisDef_1026 D (S.w d) S.δ0 b) < S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 b))
    (hdl : S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D (S.w d) S.δ0 b - artinGaloisDef_1026 D (S.w d) (S.δ d) b) <
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 b)) :
    S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 b - artinGaloisDef_1026 D (S.w d) (S.δ d) b) < S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 b) := by
  have h := Valuation.map_add S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 b - artinGaloisDef_1026 D (S.w d) S.δ0 b)
    (artinGaloisDef_1026 D (S.w d) S.δ0 b - artinGaloisDef_1026 D (S.w d) (S.δ d) b)
  rw [sub_add_sub_cancel] at h
  exact lt_of_le_of_lt h (max_lt h_step_hyp_47926 hdl)

def artinGaloisDef_896 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : F :=
  mvpoly_poly_coeff_ne_zero_lem D b 1 3 ^ 2 * (16 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) ^ 2 - artinGaloisDef_44 b * (b 0 ^ 8 - b 2 ^ 8)) / (b 0 ^ 7 * b 2 ^ 14) -
    8 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) * polynomial_rings_eq_lem D δ b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 / b 2 ^ 14

namespace ArtinGaloisNs2152

theorem artin_galois_eq_lem_6690 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    coreArithmeticDef_394 D δ b - coreArithmeticDef_1270 D δ b = artinGaloisDef_896 D δ b := by
  have h0 := hb 0
  have h2 := hb 2
  have h_ne_zero_hyp_944 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have mvpoly_poly_le_lem_104 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have h_eq_hyp_176 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have h_eq_zero_hyp_148 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h_eq_hyp_8628 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h_eq_hyp_3918 : (2 : Fin 4).succAbove 2 = 3 := rfl
  rw [← sub_eq_zero]
  have hk : coreArithmeticDef_394 D δ b - coreArithmeticDef_1270 D δ b - artinGaloisDef_896 D δ b =
      ((
        32 * b 0 ^ 8 * b 1 * D (b 1) * δ (b 3) ^ 2
        - 32 * b 0 ^ 8 * b 1 * D (b 3) * δ (b 1) * δ (b 3)
        + 16 * b 0 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        - 16 * b 0 ^ 7 * b 1 ^ 2 * D (b 0) * δ (b 3) ^ 2
        + 32 * b 0 ^ 7 * b 1 * b 3 * D (b 0) * δ (b 1) * δ (b 3)
        - 16 * b 0 ^ 7 * b 3 ^ 2 * D (b 0) * δ (b 1) ^ 2 - 16 * b 1 ^ 9 * D (b 1) * δ (b 3) ^ 2
        + 32 * b 1 ^ 9 * D (b 3) * δ (b 1) * δ (b 3)
        - 32 * b 1 ^ 8 * b 3 * D (b 1) * δ (b 1) * δ (b 3)
        - 16 * b 1 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        + 16 * b 1 ^ 7 * b 3 ^ 2 * D (b 1) * δ (b 1) ^ 2 + b 1 ^ 2 * b 2 ^ 8 * b 3 * D (b 3)
        - 16 * b 1 ^ 2 * b 2 ^ 7 * D (b 2) * δ (b 3) ^ 2
        + 32 * b 1 ^ 2 * b 2 ^ 7 * D (b 3) * δ (b 2) * δ (b 3)
        - 16 * b 1 ^ 2 * b 3 ^ 7 * D (b 3) * δ (b 3) ^ 2 - b 1 * b 2 ^ 8 * b 3 ^ 2 * D (b 1)
        - 32 * b 1 * b 2 ^ 7 * b 3 * D (b 1) * δ (b 2) * δ (b 3)
        + 32 * b 1 * b 2 ^ 7 * b 3 * D (b 2) * δ (b 1) * δ (b 3)
        - 32 * b 1 * b 2 ^ 7 * b 3 * D (b 3) * δ (b 1) * δ (b 2)
        + 32 * b 1 * b 3 ^ 8 * D (b 1) * δ (b 3) ^ 2
        - 32 * b 2 ^ 8 * b 3 * D (b 1) * δ (b 1) * δ (b 3)
        + 16 * b 2 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        + 32 * b 2 ^ 7 * b 3 ^ 2 * D (b 1) * δ (b 1) * δ (b 2)
        - 16 * b 2 ^ 7 * b 3 ^ 2 * D (b 2) * δ (b 1) ^ 2
        ) * ((b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3)) -
          (b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))) + (
        -16 * b 0 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        + 32 * b 0 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        - 16 * b 0 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        - 32 * b 0 ^ 7 * b 3 * D (b 0) * D (b 1) * δ (b 1) * δ (b 3)
        + 16 * b 0 ^ 7 * b 3 * D (b 0) * D (b 3) * δ (b 1) ^ 2
        + 16 * b 1 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        - 32 * b 1 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        + 16 * b 1 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        + 32 * b 1 ^ 7 * b 3 * D (b 1) ^ 2 * δ (b 1) * δ (b 3)
        - 16 * b 1 ^ 7 * b 3 * D (b 1) * D (b 3) * δ (b 1) ^ 2 - b 1 ^ 2 * b 2 ^ 8 * D (b 3) ^ 2
        + b 1 * b 2 ^ 8 * b 3 * D (b 1) * D (b 3)
        + 32 * b 1 * b 2 ^ 7 * D (b 1) * D (b 2) * δ (b 3) ^ 2
        - 32 * b 1 * b 2 ^ 7 * D (b 1) * D (b 3) * δ (b 2) * δ (b 3)
        - 32 * b 1 * b 2 ^ 7 * D (b 2) * D (b 3) * δ (b 1) * δ (b 3)
        + 32 * b 1 * b 2 ^ 7 * D (b 3) ^ 2 * δ (b 1) * δ (b 2)
        - 16 * b 2 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        + 32 * b 2 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        - 16 * b 2 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        + 32 * b 2 ^ 7 * b 3 * D (b 1) ^ 2 * δ (b 2) * δ (b 3)
        - 32 * b 2 ^ 7 * b 3 * D (b 1) * D (b 3) * δ (b 1) * δ (b 2)
        + 16 * b 2 ^ 7 * b 3 * D (b 2) * D (b 3) * δ (b 1) ^ 2
        - 16 * b 3 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        ) * ((b 0 ^ 8 + b 3 ^ 8) - (b 1 ^ 8 + b 2 ^ 8))) / (b 0 ^ 7 * b 2 ^ 14) := by
    simp only [coreArithmeticDef_394, coreArithmeticDef_1270, artinGaloisDef_896, polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, artinGaloisDef_44, Matrix.det_fin_three,
      Matrix.of_apply, Function.comp_apply, h_ne_zero_hyp_944, mvpoly_poly_le_lem_104, h_eq_hyp_176, h_eq_zero_hyp_148, h_eq_hyp_8628, h_eq_hyp_3918, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  rw [hk, sub_eq_zero.mpr hD, sub_eq_zero.mpr heq]
  simp

theorem artin_galois_eq_lem_2958 {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (polynomial_rings_lt_lem_158 abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 : F)
    (heq : polynomial_rings_lt_lem_158 ^ 2 + complexAnalyticDef_128 ^ 2 = abelianHeightsDef_260 ^ 2 + complexAnalyticDef_38 ^ 2) :
    (polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) ^ 2 / 2 = (polynomial_rings_lt_lem_158 - abelianHeightsDef_260) * (polynomial_rings_lt_lem_158 - complexAnalyticDef_38) + (polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) * complexAnalyticDef_128 ∧
      ((polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) ^ 2 / 2) ^ 2 - (polynomial_rings_lt_lem_158 ^ 2 - abelianHeightsDef_260 ^ 2) * (polynomial_rings_lt_lem_158 ^ 2 - complexAnalyticDef_38 ^ 2) =
        2 * ((polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) ^ 2 / 2 * complexAnalyticDef_128 ^ 2 + (polynomial_rings_lt_lem_158 - abelianHeightsDef_260) * (polynomial_rings_lt_lem_158 - complexAnalyticDef_38) *
          ((polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) * complexAnalyticDef_128 + polynomial_rings_lt_lem_158 * ((polynomial_rings_lt_lem_158 - abelianHeightsDef_260) + (polynomial_rings_lt_lem_158 - complexAnalyticDef_38)))) -
          4 * (polynomial_rings_lt_lem_158 ^ 2 * ((polynomial_rings_lt_lem_158 - abelianHeightsDef_260) * (polynomial_rings_lt_lem_158 - complexAnalyticDef_38))) := by
  have hsq : (polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) ^ 2 =
      2 * ((polynomial_rings_lt_lem_158 - abelianHeightsDef_260) * (polynomial_rings_lt_lem_158 - complexAnalyticDef_38) + (polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) * complexAnalyticDef_128) := by
    linear_combination (-1 : F) * heq
  have h1 : (polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) ^ 2 / 2 = (polynomial_rings_lt_lem_158 - abelianHeightsDef_260) * (polynomial_rings_lt_lem_158 - complexAnalyticDef_38) + (polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) * complexAnalyticDef_128 := by
    rw [hsq, mul_div_cancel_left₀ _ h2]
  refine ⟨h1, ?_⟩
  rw [h1]
  linear_combination (-(complexAnalyticDef_128 ^ 2)) * heq

theorem artin_galois_le_lem_3344 {F : Type} [Field F] (v : Valuation F Γ) (h2 : (2 : F) ≠ 0)
    (polynomial_rings_lt_lem_158 abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 : F) (Q : Γ) (h3 : v complexAnalyticDef_128 = Q)
    (heq : polynomial_rings_lt_lem_158 ^ 2 + complexAnalyticDef_128 ^ 2 = abelianHeightsDef_260 ^ 2 + complexAnalyticDef_38 ^ 2) :
    v ((polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) ^ 2 / 2) ≤ max (v ((polynomial_rings_lt_lem_158 - abelianHeightsDef_260) * (polynomial_rings_lt_lem_158 - complexAnalyticDef_38))) (v 2 * Q ^ 2) := by
  have coreArithmeticDef_2274 := (artin_galois_eq_lem_2958 h2 polynomial_rings_lt_lem_158 abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 heq).1
  have hy2 : v ((polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) ^ 2 / 2) * v 2 = v (polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) ^ 2 := by
    rw [← map_mul, ← map_pow, div_mul_cancel₀ _ h2]
  rcases le_or_gt (v ((polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) ^ 2 / 2)) (v ((polynomial_rings_lt_lem_158 - abelianHeightsDef_260) * (polynomial_rings_lt_lem_158 - complexAnalyticDef_38))) with hc | hc
  · exact le_max_of_le_left hc
  · apply le_max_of_le_right
    have hle : v ((polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) ^ 2 / 2) ≤ v (polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) * Q := by
      have h := v.map_add ((polynomial_rings_lt_lem_158 - abelianHeightsDef_260) * (polynomial_rings_lt_lem_158 - complexAnalyticDef_38)) ((polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) * complexAnalyticDef_128)
      rw [← coreArithmeticDef_2274, map_mul (v) (polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) complexAnalyticDef_128, h3] at h
      rcases le_max_iff.mp h with h | h
      · exact absurd h (not_le.mpr hc)
      · exact h
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : v (polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) ≤ v 2 * Q := by
      rcases eq_or_ne (v (polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38)) 0 with h_ne_zero_hyp_652 | h_ne_zero_hyp_652
      · rw [h_ne_zero_hyp_652]; exact zero_le
      · apply le_of_mul_le_mul_left _ (zero_lt_iff.mpr h_ne_zero_hyp_652)
        calc v (polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) * v (polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) = v (polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) ^ 2 :=
              (sq _).symm
          _ = v ((polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) ^ 2 / 2) * v 2 := hy2.symm
          _ ≤ v (polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) * Q * v 2 := mul_le_mul' hle le_rfl
          _ = v (polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) * (v 2 * Q) := by ac_rfl
    calc v ((polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) ^ 2 / 2) ≤ v (polynomial_rings_lt_lem_158 + complexAnalyticDef_128 - abelianHeightsDef_260 - complexAnalyticDef_38) * Q := hle
      _ ≤ v 2 * Q * Q := mul_le_mul' matrix_linear_eq_of_mvpoly_poly_lem_12 le_rfl
      _ = v 2 * Q ^ 2 := by rw [sq, mul_assoc]

theorem artin_galois_le_lem_3556 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (M : Γ)
    (h1 : v (x + y) ≤ M) (h2 : v y ≤ M) : v x ≤ M := by
  have h := v.map_sub_le h1 h2
  rwa [add_sub_cancel_right] at h

theorem artin_galois_le_lem_2632 {F : Type} [Field F] (v : Valuation F Γ) (g y e polynomial_rings_lt_lem_158 complexAnalyticDef_128 P R : F)
    (N M : Γ) (core_arithmetic_eq_lem_1284 : v 2 ≤ 1) (h_step_hyp_59278 : v (P * R) ≤ M) (h_le_hyp_4090 : v 2 * N ^ 8 ≤ M)
    (hg : v g ≤ v 2 * N ^ 8) (hy : v y ≤ M) (he : v e ≤ N ^ 4) (hw0 : v polynomial_rings_lt_lem_158 = N ^ 4)
    (h_le_hyp_7358 : v complexAnalyticDef_128 = N ^ 4) (hs : v (P + R) ≤ N ^ 4) :
    v (g ^ 2 - 2 * y * g + (2 * (y * complexAnalyticDef_128 ^ 2 + P * R * (e * complexAnalyticDef_128 + polynomial_rings_lt_lem_158 * (P + R))) -
      4 * (polynomial_rings_lt_lem_158 ^ 2 * (P * R)))) ≤ v 2 * (M * N ^ 8) := by
  have h_le_hyp_6158 : (N ^ 4) ^ 2 = N ^ 8 := by rw [← pow_mul]
  have core_arithmetic_prop_lem_2620 : v (e * complexAnalyticDef_128 + polynomial_rings_lt_lem_158 * (P + R)) ≤ N ^ 8 := by
    rw [← h_le_hyp_6158, sq]
    refine v.map_add_le ?_ ?_
    · rw [map_mul, h_le_hyp_7358]; exact mul_le_mul' he le_rfl
    · rw [map_mul, hw0]; exact mul_le_mul' le_rfl hs
  have hS : v (y * complexAnalyticDef_128 ^ 2 + P * R * (e * complexAnalyticDef_128 + polynomial_rings_lt_lem_158 * (P + R))) ≤ M * N ^ 8 := by
    refine v.map_add_le ?_ ?_
    · rw [map_mul, map_pow, h_le_hyp_7358, h_le_hyp_6158]; exact mul_le_mul' hy le_rfl
    · rw [map_mul (v) (P * R)]; exact mul_le_mul' h_step_hyp_59278 core_arithmetic_prop_lem_2620
  have h4 : v (4 : F) ≤ v 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    calc v 2 * v 2 ≤ v 2 * 1 := mul_le_mul' le_rfl core_arithmetic_eq_lem_1284
      _ = v 2 := mul_one _
  refine v.map_add_le (v.map_sub_le ?_ ?_) (v.map_sub_le ?_ ?_)
  · rw [map_pow, sq]
    calc v g * v g ≤ (v 2 * N ^ 8) * M := mul_le_mul' hg (hg.trans h_le_hyp_4090)
      _ = v 2 * (M * N ^ 8) := by ac_rfl
  · rw [map_mul, map_mul]
    calc v 2 * v y * v g ≤ v 2 * M * (v 2 * N ^ 8) := mul_le_mul' (mul_le_mul' le_rfl hy) hg
      _ ≤ 1 * M * (v 2 * N ^ 8) := mul_le_mul' (mul_le_mul' core_arithmetic_eq_lem_1284 le_rfl) le_rfl
      _ = v 2 * (M * N ^ 8) := by rw [one_mul]; ac_rfl
  · rw [map_mul]; exact mul_le_mul' le_rfl hS
  · rw [map_mul, map_mul (v) (polynomial_rings_lt_lem_158 ^ 2), map_pow, hw0, h_le_hyp_6158]
    calc v 4 * (N ^ 8 * v (P * R)) ≤ v 2 * (N ^ 8 * M) := mul_le_mul' h4 (mul_le_mul' le_rfl h_step_hyp_59278)
      _ = v 2 * (M * N ^ 8) := by ac_rfl

theorem artin_galois_le_lem_1516 {F : Type} [Field F] (v : Valuation F Γ) (p X H m c0 c2 MatrixLinearNs816 : F)
    (N E M : Γ) (hN : 0 < N) (hc0 : v c0 = N) (norm_le_lem_26 : v c2 = N) (hp : v p ≤ E * N ^ 2)
    (hm : v m ≤ E * N ^ 3) (hM : M ≤ max (v MatrixLinearNs816 / N ^ 8) (v 2) * N ^ 8)
    (hX : v X ≤ v 2 * (M * N ^ 8)) (hH : v (4 * H) ≤ M) :
    N * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14) - 8 * H * m * p / c2 ^ 14) ≤
      v 2 * E ^ 2 * max (v MatrixLinearNs816 / N ^ 8) (v 2) := by
  have hA : N ^ 9 * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14)) ≤ v 2 * E ^ 2 * M := by
    simp only [map_div₀, map_mul, map_pow, hc0, norm_le_lem_26]
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos (pow_pos hN 7) (pow_pos hN 14))]
    calc N ^ 9 * (v p ^ 2 * v X) = N ^ 9 * (v p * v p * v X) := by rw [sq]
      _ ≤ N ^ 9 * (E * N ^ 2 * (E * N ^ 2) * (v 2 * (M * N ^ 8))) :=
          mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' hp hp) hX)
      _ = v 2 * E ^ 2 * M * (N ^ 7 * N ^ 14) := by
          rw [sq E, show N ^ 7 * N ^ 14 = N ^ 9 * (N ^ 2 * (N ^ 2 * N ^ 8)) by
            simp only [← pow_add]]
          ac_rfl
  have h_dvd_hyp_98 : v (8 : F) * v H = v 2 * v (4 * H) := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul, map_mul (v) 4 H, mul_assoc]
  have hB : N ^ 9 * v (8 * H * m * p / c2 ^ 14) ≤ v 2 * E ^ 2 * M := by
    simp only [map_div₀, map_mul, map_pow, norm_le_lem_26]
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos hN 14), h_dvd_hyp_98]
    calc N ^ 9 * (v 2 * v (4 * H) * v m * v p) ≤ N ^ 9 * (v 2 * M * (E * N ^ 3) * (E * N ^ 2)) :=
          mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) hm) hp)
      _ = v 2 * E ^ 2 * M * N ^ 14 := by
          rw [show N ^ 14 = N ^ 9 * (N ^ 3 * N ^ 2) by rw [← pow_add, ← pow_add], sq E]
          ac_rfl
  have hR : v 2 * E ^ 2 * M ≤ v 2 * E ^ 2 * max (v MatrixLinearNs816 / N ^ 8) (v 2) * N ^ 8 := by
    rw [mul_assoc (v 2 * E ^ 2)]
    exact mul_le_mul' le_rfl hM
  have h_le_hyp_6158 : 0 < N ^ 8 := pow_pos hN 8
  have key : N ^ 9 * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14) - 8 * H * m * p / c2 ^ 14) ≤
      v 2 * E ^ 2 * M := by
    refine (mul_le_mul' le_rfl (Valuation.map_sub _ _ _)).trans ?_
    rcases le_total (v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14))) (v (8 * H * m * p / c2 ^ 14)) with h | h
    · rw [max_eq_right h]; exact hB
    · rw [max_eq_left h]; exact hA
  apply le_of_mul_le_mul_left _ h_le_hyp_6158
  rw [← mul_assoc, ← pow_succ, mul_comm (N ^ 8)]
  exact key.trans hR


theorem artin_galois_prop_lem_1202 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : (2 : F) ≠ 0) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (core_arithmetic_eq_lem_7230 : ∀ i, v (b i) = norm_le_lem v b)
    (hrel : v (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) + (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ v 2 * norm_le_lem v b ^ 8)
    (hjm : matrix_linear_ne_zero_lem_760 D v δ b ≤ tensor_liouville_eq_lem D v b) :
    norm_le_lem v b * v (artinGaloisDef_896 D δ b) ≤
      v 2 * tensor_liouville_eq_lem D v b ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / norm_le_lem v b ^ 8) (v 2) := by
  have val_fld_4070 : 0 < norm_le_lem v b := by
    rw [← core_arithmetic_eq_lem_7230 0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (hb 0))
  have core_arithmetic_eq_lem_1284 : v (2 : F) ≤ 1 := by
    have h := v.map_add (1 : F) 1
    rwa [one_add_one_eq_two, map_one, max_self] at h
  have hw : ∀ i, v (b i ^ 4) = norm_le_lem v b ^ 4 := fun i => by rw [map_pow, core_arithmetic_eq_lem_7230]
  have h_eq_hyp_7192 : (b 0 ^ 4) ^ 2 + (b 3 ^ 4) ^ 2 = (b 1 ^ 4) ^ 2 + (b 2 ^ 4) ^ 2 := by
    simp only [← pow_mul]; exact heq
  have h_le_hyp_6158 : (norm_le_lem v b ^ 4) ^ 2 = norm_le_lem v b ^ 8 := by rw [← pow_mul]
  have hy := artin_galois_le_lem_3344 v h2 _ _ _ _ _ (hw 3) h_eq_hyp_7192
  rw [h_le_hyp_6158] at hy
  have coreArithmeticDef_2274 := (artin_galois_eq_lem_2958 h2 _ _ _ _ h_eq_hyp_7192).2
  have h_eq_hyp_7886 : v (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ norm_le_lem v b ^ 4 :=
    v.map_sub_le (v.map_sub_le (v.map_add_le (hw 0).le (hw 3).le) (hw 1).le) (hw 2).le
  have hs : v ((b 0 ^ 4 - b 1 ^ 4) + (b 0 ^ 4 - b 2 ^ 4)) ≤ norm_le_lem v b ^ 4 :=
    v.map_add_le (v.map_sub_le (hw 0).le (hw 1).le) (v.map_sub_le (hw 0).le (hw 2).le)
  have matrix_linear_eq_lem_8968 : v (mvpoly_poly_coeff_ne_zero_lem D b 1 3) ≤ tensor_liouville_eq_lem D v b * norm_le_lem v b ^ 2 := by
    unfold tensor_liouville_eq_lem
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
      (Finset.mem_univ (1, 3))
  have hmi : v (polynomial_rings_eq_lem D δ b 2) ≤ tensor_liouville_eq_lem D v b * norm_le_lem v b ^ 3 := by
    have h := (Finset.le_sup (f := mvpolyPolySumDef_62 D v δ b) (Finset.mem_univ 2)).trans hjm
    unfold mvpolyPolySumDef_62 at h
    rwa [div_le_iff₀ (pow_pos val_fld_4070 3)] at h
  have hbe : artinGaloisDef_44 b * (b 0 ^ 8 - b 2 ^ 8) =
      ((b 0 ^ 4) ^ 2 - (b 1 ^ 4) ^ 2) * ((b 0 ^ 4) ^ 2 - (b 2 ^ 4) ^ 2) := by
    unfold artinGaloisDef_44; ring
  have hsplit : ∀ H y X : F,
      16 * H ^ 2 - X = (4 * H + y) ^ 2 - 2 * y * (4 * H + y) + (y ^ 2 - X) :=
    fun H y X => by ring
  have hH := artin_galois_le_lem_3556 v _ _ _ (hrel.trans (le_max_right _ _)) hy
  have hM : max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4))) (v 2 * norm_le_lem v b ^ 8) ≤
      max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / norm_le_lem v b ^ 8) (v 2) * norm_le_lem v b ^ 8 := by
    refine max_le ?_ (mul_le_mul' (le_max_right _ _) le_rfl)
    rw [← div_le_iff₀ (pow_pos val_fld_4070 8)]
    exact le_max_left _ _
  rw [artinGaloisDef_896, hbe, hsplit _ ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2), coreArithmeticDef_2274]
  exact artin_galois_le_lem_1516 v _ _ _ _ _ _ _ _ _ _ val_fld_4070 (core_arithmetic_eq_lem_7230 0) (core_arithmetic_eq_lem_7230 2) matrix_linear_eq_lem_8968 hmi hM
    (artin_galois_le_lem_2632 v _ _ _ _ _ _ _ _ _ core_arithmetic_eq_lem_1284 (le_max_left _ _) (le_max_right _ _) hrel hy h_eq_hyp_7886
      (hw 0) (hw 3) hs) hH

theorem artin_galois_le_lem_162 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (M E : Γ)
    (hM : M ≠ 0) (hy : v y = M) :
    (E * max (v (x - y) / M) (v 2)) ^ 2 ≤
      max (E ^ 2 * (v (x ^ 2 - y ^ 2) / M ^ 2) ^ 2 / max (v (x ^ 2 - y ^ 2) / M ^ 2) (v 4))
        ((v 2 * E) ^ 2) := by
  by_cases hp : v (x - y) / M ≤ v 2
  · rw [max_eq_right hp, mul_comm E]
    exact le_max_right _ _
  · rw [not_le] at hp
    have hp0 : v (x - y) / M ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hp)
    have hxy : v (x - y) = v (x - y) / M * M := by rw [div_mul_cancel₀ _ hM]
    have h_step_hyp_55360 : v (2 * y) < v (x - y) := by
      rw [map_mul, hy, hxy]
      exact mul_lt_mul_of_pos_right hp (zero_lt_iff.mpr hM)
    have hsum : v (x + y) = v (x - y) := by
      have e : x + y = (x - y) + 2 * y := by ring
      rw [e]
      exact Valuation.map_add_eq_of_lt_left v h_step_hyp_55360
    have hsq : v (x ^ 2 - y ^ 2) / M ^ 2 = (v (x - y) / M) ^ 2 := by
      have e : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
      rw [e, map_mul, hsum, ← pow_two, div_pow]
    have h_val_hyp_28 : v 4 ≤ (v (x - y) / M) ^ 2 := by
      rw [show (4 : F) = 2 ^ 2 by norm_num, map_pow]
      exact pow_le_pow_left' hp.le 2
    rw [hsq, max_eq_left h_val_hyp_28, max_eq_left hp.le, mul_div_assoc, sq ((v (x - y) / M) ^ 2),
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hp0), mul_pow]
    exact le_max_left _ _

theorem artin_galois_le_lem_2696 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (core_arithmetic_eq_lem_7230 : ∀ i, v (c i) = norm_le_lem v c) :
    (tensor_liouville_eq_lem D v c ^ 2 * max (v (c 0 ^ 4 - c 1 ^ 4) / norm_le_lem v c ^ 4) (v 2)) ^ 2 ≤
             max (coreArithmeticDef D v c) ((v 2 * tensor_liouville_eq_lem D v c ^ 2) ^ 2) ∧
      (tensor_liouville_eq_lem D v c ^ 2 * max (v (c 2 ^ 4 - c 3 ^ 4) / norm_le_lem v c ^ 4) (v 2)) ^ 2 ≤
        max (coreArithmeticDef D v c) ((v 2 * tensor_liouville_eq_lem D v c ^ 2) ^ 2) := by
  have hN : norm_le_lem v c ≠ 0 := by
    rw [← core_arithmetic_eq_lem_7230 0]
    exact (Valuation.ne_zero_iff v).mpr (hc 0)
  have hem : IsCoreArithmeticEqPred v c = 1 := by
    unfold IsCoreArithmeticEqPred
    rw [core_arithmetic_eq_lem_7230 0, core_arithmetic_eq_lem_7230 1, max_self, div_self hN]
  have hpos : coreArithmeticDef D v c = (tensor_liouville_eq_lem D v c ^ 2) ^ 2 * (v (artinGaloisDef_44 c) / (norm_le_lem v c ^ 4) ^ 2) ^ 2 /
      max (v (artinGaloisDef_44 c) / (norm_le_lem v c ^ 4) ^ 2) (v 4) := by
    unfold coreArithmeticDef absDef
    rw [hem, ← pow_mul, ← pow_mul]
    simp only [one_pow, one_mul, mul_one]
  have hx : ∀ i, v (c i ^ 4) = norm_le_lem v c ^ 4 := fun i => by rw [map_pow, core_arithmetic_eq_lem_7230]
  have e1 : (c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2 = artinGaloisDef_44 c := by
    unfold artinGaloisDef_44
    ring
  have e2 : (c 2 ^ 4) ^ 2 - (c 3 ^ 4) ^ 2 = artinGaloisDef_44 c := by
    unfold artinGaloisDef_44
    linear_combination -heq
  rw [hpos]
  constructor
  · have h := artin_galois_le_lem_162 v (c 0 ^ 4) (c 1 ^ 4) (norm_le_lem v c ^ 4) (tensor_liouville_eq_lem D v c ^ 2)
      (pow_ne_zero 4 hN) (hx 1)
    rwa [e1] at h
  · have h := artin_galois_le_lem_162 v (c 2 ^ 4) (c 3 ^ 4) (norm_le_lem v c ^ 4) (tensor_liouville_eq_lem D v c ^ 2)
      (pow_ne_zero 4 hN) (hx 3)
    rwa [e2] at h

theorem artin_galois_eq_lem_9180 {ι : Type} [Fintype ι] (f : ι → Γ) (σ : Equiv.Perm ι) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem artin_galois_eq_lem_2748 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (k : Fin 4) : v (mvpolyPolyMvpolyDef D (a ∘ σ) (c ∘ σ) k) = v (mvpolyPolyMvpolyDef D a c (σ k)) := by
  have coeff_ne_zero_of_val_lem : ∀ i : Fin 3, σ (k.succAbove i) ≠ σ k := fun i h =>
    Fin.succAbove_ne k i (σ.injective h)
  choose τ hτ using fun i => Fin.exists_succAbove_eq (coeff_ne_zero_of_val_lem i)
  have hinj : Function.Injective τ := by
    intro i j h
    have h' := congrArg (σ k).succAbove h
    rw [hτ, hτ] at h'
    exact Fin.succAbove_right_injective (σ.injective h')
  let h_step_hyp_51474 : Equiv.Perm (Fin 3) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj)
  have hm : (Matrix.of fun (i j : Fin 3) => ![(a ∘ σ) (k.succAbove i),
        D ((a ∘ σ) (k.succAbove i)), (c ∘ σ) (k.succAbove i)] j) =
      (Matrix.of fun (i j : Fin 3) => ![a ((σ k).succAbove i), D (a ((σ k).succAbove i)),
        c ((σ k).succAbove i)] j).submatrix h_step_hyp_51474 id := by
    ext i j
    simp [h_step_hyp_51474, hτ]
  unfold mvpolyPolyMvpolyDef
  rw [hm, Matrix.det_permute, map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign h_step_hyp_51474) with h | h <;> simp [h]

theorem artin_galois_eq_lem_6054 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    norm_le_lem v (b ∘ σ) = norm_le_lem v b ∧ tensor_liouville_eq_lem D v (b ∘ σ) = tensor_liouville_eq_lem D v b ∧ matrix_linear_ne_zero_lem_760 D v δ (b ∘ σ) = matrix_linear_ne_zero_lem_760 D v δ b := by
  have hA : norm_le_lem v (b ∘ σ) = norm_le_lem v b := artin_galois_eq_lem_9180 (fun i => v (b i)) σ
  refine ⟨hA, ?_, ?_⟩
  · unfold tensor_liouville_eq_lem
    rw [hA]
    congr 1
    exact artin_galois_eq_lem_9180 (fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) (σ.prodCongr σ)
  · have h : ∀ k, mvpolyPolySumDef_62 D v δ (b ∘ σ) k = mvpolyPolySumDef_62 D v δ b (σ k) := by
      intro k
      simp only [mvpolyPolySumDef_62, hA]
      congr 1
      show v (4 * mvpolyPolyMvpolyDef D (b ∘ σ) ((δ ∘ b) ∘ σ) k) = v (4 * mvpolyPolyMvpolyDef D b (δ ∘ b) (σ k))
      rw [map_mul, map_mul, artin_galois_eq_lem_2748]
    unfold matrix_linear_ne_zero_lem_760
    rw [show mvpolyPolySumDef_62 D v δ (b ∘ σ) = fun k => mvpolyPolySumDef_62 D v δ b (σ k) from funext h]
    exact artin_galois_eq_lem_9180 _ σ

theorem artin_galois_eq_lem_7432 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (v x) (v y) = N) (hs : v (x ^ 8 - y ^ 8) < N ^ 8) : v x = N ∧ v y = N := by
  have key : ∀ x y : F, max (v x) (v y) = N → v (x ^ 8 - y ^ 8) < N ^ 8 → v x = N := by
    intro x y hm hs
    by_contra coeff_ne_zero_of_val_lem
    have hlt : v x < N := lt_of_le_of_ne (hm ▸ le_max_left _ _) coeff_ne_zero_of_val_lem
    have h_le_hyp_5110 : v y = N := by
      rcases max_choice (v x) (v y) with h | h
      · rw [h] at hm; exact absurd hm (ne_of_lt hlt)
      · rw [h] at hm; exact hm
    have h_dvd_hyp_98 : v (x ^ 8) < v (y ^ 8) := by
      rw [map_pow, map_pow, h_le_hyp_5110]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right v h_dvd_hyp_98, map_pow, h_le_hyp_5110] at hs
    exact lt_irrefl _ hs
  refine ⟨key x y hm hs, key y x (by rw [max_comm]; exact hm) ?_⟩
  rw [Valuation.map_sub_swap]; exact hs

theorem artin_galois_eq_lem_6920 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h1 : IsCoreArithmeticEqPred v c = 1)
    (h2 : IsCoreArithmeticEqPred v (core_arithmetic_prop_lem_170 c) = 1) (hnb : absDef v c < 1) : ∀ i, v (c i) = norm_le_lem v c := by
  have hpos := artin_galois_lt_lem_810 v c hc
  have hA : norm_le_lem v (core_arithmetic_prop_lem_170 c) = norm_le_lem v c := artin_galois_eq_lem_6190 v c 2
  unfold IsCoreArithmeticEqPred at h1 h2
  unfold absDef artinGaloisDef_44 at hnb
  rw [div_eq_one_iff_eq hpos.ne'] at h1
  rw [hA, div_eq_one_iff_eq hpos.ne'] at h2
  change max (v (c 2)) (v (c 3)) = norm_le_lem v c at h2
  rw [div_lt_one₀ (pow_pos hpos 8)] at hnb
  have hb : c 0 ^ 8 - c 1 ^ 8 = c 2 ^ 8 - c 3 ^ 8 := by linear_combination heq
  obtain ⟨e0, e1⟩ := artin_galois_eq_lem_7432 v (c 0) (c 1) _ h1 hnb
  obtain ⟨e2, matrix_linear_eq_lem_9940⟩ := artin_galois_eq_lem_7432 v (c 2) (c 3) _ h2 (hb ▸ hnb)
  intro i; fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact matrix_linear_eq_lem_9940

theorem artin_galois_eq_lem_5702 {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Equiv.Perm (Fin 4), coreArithmeticDef_182 k c = c ∘ σ := by
  fin_cases k
  · exact ⟨1, rfl⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by funext i; fin_cases i <;> rfl⟩

theorem artin_galois_eq_lem_3374 {F : Type} [Field F] (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (k : Fin 4) :
    coreArithmeticDef_182 k c 0 ^ 8 + coreArithmeticDef_182 k c 3 ^ 8 = coreArithmeticDef_182 k c 1 ^ 8 + coreArithmeticDef_182 k c 2 ^ 8 := by
  fin_cases k
  · exact heq
  · change c 1 ^ 8 + c 2 ^ 8 = c 0 ^ 8 + c 3 ^ 8; exact heq.symm
  · change c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8; linear_combination -heq
  · change c 3 ^ 8 + c 0 ^ 8 = c 2 ^ 8 + c 1 ^ 8; linear_combination heq

theorem artin_galois_eq_lem_4768 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    v (coreArithmeticDef_182 k c 0 ^ 4 - coreArithmeticDef_182 k c 1 ^ 4) = v (c 0 ^ 4 - c 1 ^ 4) ∨
      v (coreArithmeticDef_182 k c 0 ^ 4 - coreArithmeticDef_182 k c 1 ^ 4) = v (c 2 ^ 4 - c 3 ^ 4) := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inl (Valuation.map_sub_swap v (c 1 ^ 4) (c 0 ^ 4))
  · exact Or.inr rfl
  · exact Or.inr (Valuation.map_sub_swap v (c 3 ^ 4) (c 2 ^ 4))

theorem artin_galois_ne_zero_lem_626 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hc : ∀ i, c i ≠ 0) (core_arithmetic_eq_lem_7230 : ∀ i, v (c i) = norm_le_lem v c) (hjm : matrix_linear_ne_zero_lem_760 D v δ c < tensor_liouville_eq_lem D v c) :
    (∀ i, (c ∘ σ) i ≠ 0) ∧ (∀ i, v ((c ∘ σ) i) = norm_le_lem v (c ∘ σ)) ∧
      matrix_linear_ne_zero_lem_760 D v δ (c ∘ σ) ≤ tensor_liouville_eq_lem D v (c ∘ σ) ∧ norm_le_lem v (c ∘ σ) = norm_le_lem v c ∧ tensor_liouville_eq_lem D v (c ∘ σ) = tensor_liouville_eq_lem D v c := by
  obtain ⟨h1, h2, h3⟩ := artin_galois_eq_lem_6054 D v δ c σ
  exact ⟨fun i => hc (σ i), fun i => by rw [h1]; exact core_arithmetic_eq_lem_7230 (σ i), by rw [h3, h2]; exact hjm.le,
    h1, h2⟩

theorem artin_galois_eq_lem_3000 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : coreArithmeticDef_394 D δ ![b 0, b 2, b 1, b 3] = coreArithmeticDef_394 D δ b := by
  simp [coreArithmeticDef_394, polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem artin_galois_prop_lem_742 {F : Type} [Field F] (v : Valuation F Γ) (b c : Fin 4 → F)
    (N E Y : Γ) (hN : 0 < N) (polynomial_rings_eq_lem_496 : v (b 0) = N) (hb2 : v (b 2) = N)
    (hP : v (b 0 ^ 4 - b 1 ^ 4) = v (c 0 ^ 4 - c 1 ^ 4) ∨
      v (b 0 ^ 4 - b 1 ^ 4) = v (c 2 ^ 4 - c 3 ^ 4))
    (val_fld_5610 : (E ^ 2 * max (v (c 0 ^ 4 - c 1 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2)
    (val_fld_1540 : (E ^ 2 * max (v (c 2 ^ 4 - c 3 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2) :
    E ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / N ^ 8) (v 2) ≤ Y := by
  have hR : v (b 0 ^ 4 - b 2 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub v _ _).trans (by rw [map_pow, map_pow, polynomial_rings_eq_lem_496, hb2, max_self])
  have h_eq_hyp_7502 : v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / N ^ 8 ≤
      v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4 := by
    rw [map_mul, show N ^ 8 = N ^ 4 * N ^ 4 by rw [← pow_add], mul_div_mul_comm]
    exact mul_le_of_le_one_right' ((div_le_one₀ (pow_pos hN 4)).mpr hR)
  have hsq : (E ^ 2 * max (v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2 := by
    rcases hP with h | h
    · rw [h]; exact val_fld_5610
    · rw [h]; exact val_fld_1540
  have hle : E ^ 2 * max (v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4) (v 2) ≤ Y := by
    by_contra hlt
    exact absurd hsq (not_le.mpr (pow_lt_pow_left₀ (not_le.mp hlt) zero_le (by norm_num)))
  exact le_trans (mul_le_mul_right (max_le (le_max_of_le_left h_eq_hyp_7502) (le_max_right _ _)) _) hle

theorem artin_galois_prop_lem_1664 (hR : MatrixLinearNs100) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (val_fld_1784 : v 2 < 1) (hap : ConvexMeasureNs14 2 v δ) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (core_arithmetic_eq_lem_7230 : ∀ i, v (b i) = norm_le_lem v b)
    (hjm : matrix_linear_ne_zero_lem_760 D v δ b ≤ tensor_liouville_eq_lem D v b) (Y : Γ)
    (hY : tensor_liouville_eq_lem D v b ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / norm_le_lem v b ^ 8) (v 2) ≤ Y)
    (h_eq_hyp_6070 : v 2 * Y < norm_le_lem v b * v (coreArithmeticDef_394 D δ b)) :
    v (coreArithmeticDef_394 D δ b - coreArithmeticDef_1270 D δ b) < v (coreArithmeticDef_394 D δ b) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    have h_dvd_hyp_98 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_dvd_hyp_98
    norm_num at h
    linear_combination h
  have hrel := (hR K F v δ val_fld_1784 hap).1 b heq
  have hA := artin_galois_eq_lem_6690 D δ b hb heq hD
  have hB := artin_galois_prop_lem_1202 D v δ b h2 hb heq core_arithmetic_eq_lem_7230 hrel hjm
  rw [hA]
  by_contra IsSumExistsPred28
  have h1 : norm_le_lem v b * v (coreArithmeticDef_394 D δ b) ≤ norm_le_lem v b * v (artinGaloisDef_896 D δ b) :=
    mul_le_mul_right (not_lt.mp IsSumExistsPred28) _
  have h3 : v 2 * tensor_liouville_eq_lem D v b ^ 2 *
      max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / norm_le_lem v b ^ 8) (v 2) ≤ v 2 * Y := by
    rw [mul_assoc]; exact mul_le_mul_right hY _
  exact lt_irrefl _ (lt_of_lt_of_le h_eq_hyp_6070 (h1.trans (hB.trans h3)))

theorem artin_galois_prop_lem_2252 (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (hB : ConvexMeasureNs48 S a (algebraMap K F z) X)
    (h_eq_hyp_6070 : S.polynomial_rings_lt_lem_158 2 * X < matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_le_hyp_13234 : ¬ IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≤
      (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (abs_exists_lem_488 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) = coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (linear_recurrence_eq_lem_476 : Fin 4) (core_arithmetic_exists_lem_758 : coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) =
      derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))) (d : S.Dir)
    (hem : ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) :
    S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) - artinGaloisDef_1026 D (S.w d) S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))) <
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨mvpoly_poly_supp_mem_lem_114, val_fld_5594⟩ := hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a _ S.small S.matrix_linear_eq_lem_1908 hζ hs q
  obtain ⟨hxi, -, -⟩ := val_fld_5594 hq
  set c := complex_analytic_eq_lem_4 a (algebraMap K F z) q with hc
  have h_step_hyp_18046 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c = 1 := le_antisymm (artin_galois_le_lem_420 S.polynomial_rings_lt_lem_158 c mvpoly_poly_supp_mem_lem_114.ne) (not_lt.mp hem)
  have hq' := hq
  unfold CombinatoricsGraphNs72 at hq'
  rw [if_neg hem] at hq'
  obtain ⟨h_step_hyp_34094, hnb, -, hjm⟩ := hq'
  have core_arithmetic_eq_lem_7230 := artin_galois_eq_lem_6920 S.polynomial_rings_lt_lem_158 c mvpoly_poly_supp_mem_lem_114.ne mvpoly_poly_supp_mem_lem_114.eq h_step_hyp_18046 h_step_hyp_34094 hnb
  have hN := artin_galois_lt_lem_810 S.polynomial_rings_lt_lem_158 c mvpoly_poly_supp_mem_lem_114.ne
  have h_le_hyp_11024 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 c ≤ X ^ 2 := by rw [← hxi]; exact hB.2.2.1
  have h_lt_hyp_114 : coreArithmeticDef D S.polynomial_rings_lt_lem_158 c ≤ X ^ 2 :=
    le_trans (by unfold IsCoreArithmeticLtPred20; exact le_max_of_le_left (le_max_right _ _)) h_le_hyp_11024
  have core_arithmetic_prop_of_abs_lem_6 : (S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 2) ^ 2 ≤ X ^ 2 := by
    have h := not_le.mp h_le_hyp_13234
    rw [h_step_hyp_18046, one_mul] at h
    exact h.le.trans h_le_hyp_11024
  obtain ⟨val_fld_5610, val_fld_1540⟩ := artin_galois_le_lem_2696 D S.polynomial_rings_lt_lem_158 c mvpoly_poly_supp_mem_lem_114.ne mvpoly_poly_supp_mem_lem_114.eq core_arithmetic_eq_lem_7230
  have h_le_hyp_14062 := val_fld_5610.trans (max_le h_lt_hyp_114 core_arithmetic_prop_of_abs_lem_6)
  have h_le_hyp_9992 := val_fld_1540.trans (max_le h_lt_hyp_114 core_arithmetic_prop_of_abs_lem_6)
  have h_step_hyp_46104 := artin_galois_eq_lem_3374 c mvpoly_poly_supp_mem_lem_114.eq linear_recurrence_eq_lem_476
  have hPb := artin_galois_eq_lem_4768 S.polynomial_rings_lt_lem_158 c linear_recurrence_eq_lem_476
  obtain ⟨σ, hσ⟩ := artin_galois_eq_lem_5702 c linear_recurrence_eq_lem_476
  generalize h_step_hyp_54758 : coreArithmeticDef_182 linear_recurrence_eq_lem_476 c = b at core_arithmetic_exists_lem_758 h_step_hyp_46104 hPb hσ ⊢
  subst hσ
  obtain ⟨hb, hball, h_step_hyp_32446, h_le_hyp_5800, h_step_hyp_34320⟩ := artin_galois_ne_zero_lem_626 D S.polynomial_rings_lt_lem_158 S.δ0 c σ mvpoly_poly_supp_mem_lem_114.ne core_arithmetic_eq_lem_7230 hjm
  have h_mem_hyp_2608 := artin_galois_prop_lem_742 S.polynomial_rings_lt_lem_158 (c ∘ σ) c (norm_le_lem S.polynomial_rings_lt_lem_158 c) (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) X hN
    ((hball 0).trans h_le_hyp_5800) ((hball 2).trans h_le_hyp_5800) hPb h_le_hyp_14062 h_le_hyp_9992
  have hY := h_mem_hyp_2608
  rw [← h_le_hyp_5800, ← h_step_hyp_34320] at hY
  have hF0 : artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 (c ∘ σ) = coreArithmeticDef_394 D S.δ0 (c ∘ σ) := by
    unfold artinGaloisDef_1026; rw [if_pos (hball 0)]
  have h_step_hyp_33912 : S.polynomial_rings_lt_lem_158 2 * X < norm_le_lem S.polynomial_rings_lt_lem_158 (c ∘ σ) * S.polynomial_rings_lt_lem_158 (coreArithmeticDef_394 D S.δ0 (c ∘ σ)) := by
    rw [← hF0, ← artin_galois_eq_lem_4430, ← core_arithmetic_exists_lem_758, ← abs_exists_lem_488]; exact h_eq_hyp_6070
  have h_eq_hyp_322 := artin_galois_prop_lem_1664 hR K F D S.polynomial_rings_lt_lem_158 S.δ0 S.small S.matrix_linear_eq_lem_1908 (c ∘ σ) hb h_step_hyp_46104 hball h_step_hyp_32446 X
    hY h_step_hyp_33912
  rw [hF0]
  unfold artinGaloisDef_1026
  split_ifs with h1 h2
  · rw [sub_self, map_zero]
    exact zero_lt_iff.mpr fun h0 => by rw [h0, mul_zero] at h_step_hyp_33912; exact not_lt_zero' h_step_hyp_33912
  · exact h_eq_hyp_322
  · have hb' : (![(c ∘ σ) 0, (c ∘ σ) 2, (c ∘ σ) 1, (c ∘ σ) 3] : Fin 4 → F) =
        c ∘ ⇑((Equiv.swap 1 2).trans σ) := by
      funext i; fin_cases i <;> rfl
    obtain ⟨hb2, h_step_hyp_686, h_step_hyp_696, h_step_hyp_2030, h_step_hyp_12630⟩ :=
      artin_galois_ne_zero_lem_626 D S.polynomial_rings_lt_lem_158 S.δ0 c ((Equiv.swap 1 2).trans σ) mvpoly_poly_supp_mem_lem_114.ne core_arithmetic_eq_lem_7230 hjm
    rw [← artin_galois_eq_lem_3000 D S.δ0 (c ∘ σ), hb']
    refine artin_galois_prop_lem_1664 hR K F D S.polynomial_rings_lt_lem_158 S.δ0 S.small S.matrix_linear_eq_lem_1908 _ hb2 ?_ h_step_hyp_686 h_step_hyp_696 X ?_ ?_
    · rw [← hb']
      change (c ∘ σ) 0 ^ 8 + (c ∘ σ) 3 ^ 8 = (c ∘ σ) 2 ^ 8 + (c ∘ σ) 1 ^ 8
      rw [h_step_hyp_46104, add_comm]
    · rw [h_step_hyp_12630, h_step_hyp_2030, ← hb']
      change tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 2 * max (S.polynomial_rings_lt_lem_158 (((c ∘ σ) 0 ^ 4 - (c ∘ σ) 2 ^ 4) *
        ((c ∘ σ) 0 ^ 4 - (c ∘ σ) 1 ^ 4)) / norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 8) (S.polynomial_rings_lt_lem_158 2) ≤ X
      rw [mul_comm ((c ∘ σ) 0 ^ 4 - (c ∘ σ) 2 ^ 4)]
      exact h_mem_hyp_2608
    · rw [h_step_hyp_2030, ← h_le_hyp_5800, ← hb', artin_galois_eq_lem_3000]
      exact h_step_hyp_33912

theorem artin_galois_eq_lem_1998 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h : max (v (c 0)) (v (c 1)) < max (v (c 2)) (v (c 3))) : v (c 2) = v (c 3) := by
  have hd : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
  have hs : v (c 0 ^ 8 - c 1 ^ 8) < max (v (c 2)) (v (c 3)) ^ 8 := by
    refine Valuation.map_sub_lt v ?_ ?_
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) h) zero_le (by norm_num)
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) h) zero_le (by norm_num)
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with hlt | he | hgt
  · have h_dvd_hyp_98 : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    have core_arithmetic_eq_lem_15176 := Valuation.map_sub_eq_of_lt_right v h_dvd_hyp_98
    rw [hd, map_pow] at core_arithmetic_eq_lem_15176
    rw [max_eq_right (le_of_lt hlt), ← core_arithmetic_eq_lem_15176] at hs
    exact absurd hs (lt_irrefl _)
  · exact he
  · have h_dvd_hyp_98 : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hgt zero_le (by norm_num)
    have core_arithmetic_eq_lem_15176 := Valuation.map_sub_eq_of_lt_left v h_dvd_hyp_98
    rw [hd, map_pow] at core_arithmetic_eq_lem_15176
    rw [max_eq_left (le_of_lt hgt), ← core_arithmetic_eq_lem_15176] at hs
    exact absurd hs (lt_irrefl _)

theorem artin_galois_lt_lem_698 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h : max (v (c 0)) (v (c 1)) < max (v (c 2)) (v (c 3))) :
    v (c 0) < norm_le_lem v c ∧ v (c 1) < norm_le_lem v c ∧ v (c 2) = norm_le_lem v c ∧ v (c 3) = norm_le_lem v c := by
  have h23 := artin_galois_eq_lem_1998 v c heq h
  have h4 : norm_le_lem v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := artin_galois_lt_lem_378
  rw [max_eq_right (le_of_lt h), ← h23, max_self] at h4
  rw [← h23, max_self] at h
  refine ⟨?_, ?_, h4.symm, by rw [← h23, h4]⟩
  · rw [h4]; exact lt_of_le_of_lt (le_max_left _ _) h
  · rw [h4]; exact lt_of_le_of_lt (le_max_right _ _) h

theorem artin_galois_eq_lem_2810 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v v' : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (core_arithmetic_eq_lem_15176 : v (c 0) < norm_le_lem v c ∧ v (c 1) < norm_le_lem v c ∧ v (c 2) = norm_le_lem v c ∧ v (c 3) = norm_le_lem v c)
    (hv' : v' (c 0) < norm_le_lem v' c ∧ v' (c 1) < norm_le_lem v' c ∧ v' (c 2) = norm_le_lem v' c ∧ v' (c 3) = norm_le_lem v' c)
    (k : Fin 4) : artinGaloisDef_1026 D v' δ (coreArithmeticDef_182 k c) = artinGaloisDef_1026 D v δ (coreArithmeticDef_182 k c) := by
  obtain ⟨h0, h1, h2, h3⟩ := core_arithmetic_eq_lem_15176
  obtain ⟨h_deriv_hyp_28, h_eq_hyp_8490, h2', h_eq_hyp_9622⟩ := hv'
  unfold artinGaloisDef_1026
  rw [artin_galois_eq_lem_6190, artin_galois_eq_lem_6190]
  fin_cases k <;>
    simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170, h2, h3, h2', h_eq_hyp_9622, ne_of_lt h0, ne_of_lt h1, ne_of_lt h_deriv_hyp_28, ne_of_lt h_eq_hyp_8490]

theorem artin_galois_prop_lem_1218 (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (hB : ConvexMeasureNs48 S a (algebraMap K F z) X)
    (h_eq_hyp_6070 : S.polynomial_rings_lt_lem_158 2 * X < matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_le_hyp_13234 : ¬ IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≤
      (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (abs_exists_lem_488 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) = coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (linear_recurrence_eq_lem_476 : Fin 4) (core_arithmetic_exists_lem_758 : coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) =
      derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))) (d : S.Dir)
    (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) :
    S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) - artinGaloisDef_1026 D (S.w d) S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))) <
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨mvpoly_poly_supp_mem_lem_114, -⟩ := hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a _ S.small S.matrix_linear_eq_lem_1908 hζ hs q
  set c := complex_analytic_eq_lem_4 a (algebraMap K F z) q with hc
  have hpos := artin_galois_lt_lem_810 S.polynomial_rings_lt_lem_158 c mvpoly_poly_supp_mem_lem_114.ne
  have hm : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) < norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    unfold IsCoreArithmeticEqPred at hem
    rwa [div_lt_one₀ hpos] at hem
  have h4 : norm_le_lem S.polynomial_rings_lt_lem_158 c = max (max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1))) (max (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3))) :=
    artin_galois_lt_lem_378
  have hm0 : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) < max (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3)) := by
    rw [h4] at hm
    rcases lt_max_iff.mp hm with h | h
    · exact absurd h (lt_irrefl _)
    · exact h
  have hs0 := artin_galois_lt_lem_698 S.polynomial_rings_lt_lem_158 c mvpoly_poly_supp_mem_lem_114.eq hm0
  have h0 := hs0.1
  have h1 := hs0.2.1
  have h2 := hs0.2.2.1
  have h_finrank_le_hyp_74 : max (S.w d (c 0)) (S.w d (c 1)) < max (S.w d (c 2)) (S.w d (c 3)) := by
    refine lt_of_lt_of_le (max_lt ?_ ?_) (le_max_left _ _)
    · exact combinatorics_graph_lt_lem_84 S (by rw [h2]; exact h0) d
    · exact combinatorics_graph_lt_lem_84 S (by rw [h2]; exact h1) d
  rw [artin_galois_eq_lem_2810 D S.polynomial_rings_lt_lem_158 (S.w d) S.δ0 c hs0 (artin_galois_lt_lem_698 (S.w d) c mvpoly_poly_supp_mem_lem_114.eq h_finrank_le_hyp_74) linear_recurrence_eq_lem_476,
    sub_self, map_zero]
  have hn := artin_galois_eq_lem_4430 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 c)
  rw [← core_arithmetic_exists_lem_758, ← abs_exists_lem_488] at hn
  have hp : 0 < matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) := lt_of_le_of_lt zero_le h_eq_hyp_6070
  rw [hn] at hp
  refine zero_lt_iff.mpr fun h_deriv_hyp_28 => ?_
  rw [h_deriv_hyp_28, mul_zero] at hp
  exact lt_irrefl _ hp

theorem artin_galois_eq_lem_5908 {F : Type} [Field F] (v : Valuation F Γ) (N : Γ) (g h : F)
    (hmax : max (v g) (v h) = N) (hd : v (g ^ 8 - h ^ 8) < N ^ 8) : v g = N := by
  have hg : v g ≤ N := hmax ▸ le_max_left _ _
  by_contra coeff_ne_zero_of_val_lem
  have hlt : v g < N := lt_of_le_of_ne hg coeff_ne_zero_of_val_lem
  have hhN : v h = N := by
    rcases le_total (v g) (v h) with h1 | h1
    · rwa [max_eq_right h1] at hmax
    · rw [max_eq_left h1] at hmax; exact absurd hmax (ne_of_lt hlt)
  have h_dvd_hyp_98 : v (g ^ 8) < N ^ 8 := by
    rw [map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
  have e : h ^ 8 = g ^ 8 - (g ^ 8 - h ^ 8) := by ring
  have hs := Valuation.map_sub v (g ^ 8) (g ^ 8 - h ^ 8)
  rw [← e, map_pow, hhN] at hs
  exact lt_irrefl _ (lt_of_le_of_lt hs (max_lt h_dvd_hyp_98 hd))

theorem artin_galois_eq_lem_7822 {F : Type} [Field F] (v : Valuation F Γ) (N : Γ) (g h : F)
    (hmax : max (v g) (v h) = N) (hd : v (g ^ 8 - h ^ 8) < N ^ 8) : v g = N ∧ v h = N :=
  ⟨artin_galois_eq_lem_5908 v N g h hmax hd,
    artin_galois_eq_lem_5908 v N h g (by rw [max_comm]; exact hmax)
      (by rw [Valuation.map_sub_swap]; exact hd)⟩

theorem artin_galois_eq_lem_3628 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) (hN : norm_le_lem v x ≠ 0) (h1 : IsCoreArithmeticEqPred v x = 1)
    (h2 : IsCoreArithmeticEqPred v (core_arithmetic_prop_lem_170 x) = 1) (hnb : absDef v x < 1) : ∀ i, v (x i) = norm_le_lem v x := by
  have hA : norm_le_lem v (core_arithmetic_prop_lem_170 x) = norm_le_lem v x := artin_galois_eq_lem_6190 v x 2
  unfold IsCoreArithmeticEqPred at h1 h2
  rw [hA] at h2
  rw [div_eq_one_iff_eq hN] at h1 h2
  have h2' : max (v (x 2)) (v (x 3)) = norm_le_lem v x := h2
  unfold absDef at hnb
  rw [div_lt_one₀ (pow_pos (zero_lt_iff.mpr hN) 8)] at hnb
  have has_deriv_eq_lem_62 : v (x 2 ^ 8 - x 3 ^ 8) < norm_le_lem v x ^ 8 := by
    have e : x 2 ^ 8 - x 3 ^ 8 = artinGaloisDef_44 x := by unfold artinGaloisDef_44; linear_combination (-1 : F) * heq
    rw [e]; exact hnb
  obtain ⟨a0, a1⟩ := artin_galois_eq_lem_7822 v _ _ _ h1 hnb
  obtain ⟨a2, a3⟩ := artin_galois_eq_lem_7822 v _ _ _ h2' has_deriv_eq_lem_62
  intro i
  fin_cases i
  · exact a0
  · exact a1
  · exact a2
  · exact a3

theorem artin_galois_eq_lem_1100 {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Equiv.Perm (Fin 4), coreArithmeticDef_182 k c = c ∘ σ := by
  fin_cases k
  · exact ⟨1, rfl⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by funext i; fin_cases i <;> rfl⟩

theorem artin_galois_le_lem_3446 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (x : Fin 4 → F)
    (hφ : ∀ i, v (δ' (x i) - δ (x i) - φ * D (x i)) ≤ v 2 * v (x i))
    (hN : norm_le_lem v x ≠ 0) (h2 : v 2 ≤ 1) (hjm : matrix_linear_ne_zero_lem_760 D v δ x ≤ tensor_liouville_eq_lem D v x) (k : Fin 4) :
    v (polynomial_rings_eq_lem D δ x k ^ 2 - polynomial_rings_eq_lem D δ' x k ^ 2) ≤ v 8 * tensor_liouville_eq_lem D v x ^ 2 * norm_le_lem v x ^ 6 := by
  have hB := artin_galois_le_lem_422 D v δ δ' φ x hφ k
  have h_dvd_hyp_98 : v 8 ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one' h2 3
  have hm : v (polynomial_rings_eq_lem D δ x k) ≤ tensor_liouville_eq_lem D v x * norm_le_lem v x ^ 3 := by
    have h1 : mvpolyPolySumDef_62 D v δ x k ≤ matrix_linear_ne_zero_lem_760 D v δ x := Finset.le_sup (f := mvpolyPolySumDef_62 D v δ x) (Finset.mem_univ k)
    have h3 : v (polynomial_rings_eq_lem D δ x k) = mvpolyPolySumDef_62 D v δ x k * norm_le_lem v x ^ 3 := by
      unfold mvpolyPolySumDef_62; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    rw [h3]; exact mul_le_mul_left (h1.trans hjm) _
  have hd : v (polynomial_rings_eq_lem D δ' x k - polynomial_rings_eq_lem D δ x k) ≤ tensor_liouville_eq_lem D v x * norm_le_lem v x ^ 3 :=
    hB.trans (mul_le_of_le_one_left' h_dvd_hyp_98)
  have hs : v (polynomial_rings_eq_lem D δ x k + polynomial_rings_eq_lem D δ' x k) ≤ tensor_liouville_eq_lem D v x * norm_le_lem v x ^ 3 := by
    have e : polynomial_rings_eq_lem D δ x k + polynomial_rings_eq_lem D δ' x k = 2 * polynomial_rings_eq_lem D δ x k + (polynomial_rings_eq_lem D δ' x k - polynomial_rings_eq_lem D δ x k) := by ring
    rw [e]
    refine (Valuation.map_add v _ _).trans (max_le ?_ hd)
    rw [map_mul]; exact (mul_le_of_le_one_left' h2).trans hm
  have e : polynomial_rings_eq_lem D δ x k ^ 2 - polynomial_rings_eq_lem D δ' x k ^ 2 =
      (polynomial_rings_eq_lem D δ x k - polynomial_rings_eq_lem D δ' x k) * (polynomial_rings_eq_lem D δ x k + polynomial_rings_eq_lem D δ' x k) := by ring
  rw [e, map_mul, Valuation.map_sub_swap]
  calc v (polynomial_rings_eq_lem D δ' x k - polynomial_rings_eq_lem D δ x k) * v (polynomial_rings_eq_lem D δ x k + polynomial_rings_eq_lem D δ' x k)
        ≤ (v 8 * (tensor_liouville_eq_lem D v x * norm_le_lem v x ^ 3)) * (tensor_liouville_eq_lem D v x * norm_le_lem v x ^ 3) := mul_le_mul' hB hs
    _ = v 8 * tensor_liouville_eq_lem D v x ^ 2 * norm_le_lem v x ^ 6 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem artin_galois_lt_lem_522 (N E e M R : Γ) (hR : R * N ^ 7 = 1) (hM : M ≤ e * N ^ 6)
    (he : e < N * E) : M * R < E := by
  by_contra h
  replace h := not_lt.mp h
  have h1 : N * E ≤ N * (M * R) := mul_le_mul_right h N
  have h2 : N * (M * R) ≤ N * (e * N ^ 6 * R) := mul_le_mul_right (mul_le_mul_left hM R) N
  have h3 : N * (e * N ^ 6 * R) = e := by
    calc N * (e * N ^ 6 * R) = e * (R * (N ^ 6 * N)) := by ac_rfl
      _ = e := by rw [← pow_succ, hR, mul_one]
  exact lt_irrefl _ (he.trans_le (h1.trans (h2.trans h3.le)))

theorem artin_galois_eq_lem_9984 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (x : Fin 4 → F) :
    v (coreArithmeticDef_394 D δ x - coreArithmeticDef_394 D δ' x) = v (polynomial_rings_eq_lem D δ x 0 ^ 2 - polynomial_rings_eq_lem D δ' x 0 ^ 2) * (v (x 0) ^ 7)⁻¹ := by
  have e : coreArithmeticDef_394 D δ x - coreArithmeticDef_394 D δ' x = (polynomial_rings_eq_lem D δ x 0 ^ 2 - polynomial_rings_eq_lem D δ' x 0 ^ 2) * (x 0 ^ 7)⁻¹ := by
    unfold coreArithmeticDef_394; ring
  rw [e, map_mul, map_inv₀, map_pow]

theorem artin_galois_eq_lem_2594 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (x : Fin 4 → F) :
    v (coreArithmeticDef_1270 D δ x - coreArithmeticDef_1270 D δ' x) =
      v (polynomial_rings_eq_lem D δ x 2 ^ 2 - polynomial_rings_eq_lem D δ' x 2 ^ 2) * (v (x 0) ^ 7 / v (x 2) ^ 14) := by
  have e : coreArithmeticDef_1270 D δ x - coreArithmeticDef_1270 D δ' x =
      (polynomial_rings_eq_lem D δ x 2 ^ 2 - polynomial_rings_eq_lem D δ' x 2 ^ 2) * (x 0 ^ 7 / x 2 ^ 14) := by
    unfold coreArithmeticDef_1270; ring
  rw [e, map_mul, map_div₀, map_pow, map_pow]

theorem artin_galois_prop_lem_120 (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (hB : ConvexMeasureNs48 S a (algebraMap K F z) X)
    (h_eq_hyp_6070 : S.polynomial_rings_lt_lem_158 2 * X < matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_le_hyp_13234 : ¬ IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≤
      (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (abs_exists_lem_488 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) = coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (linear_recurrence_eq_lem_476 : Fin 4) (core_arithmetic_exists_lem_758 : coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) =
      derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))) (d : S.Dir)
    (hem : ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) :
    S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D (S.w d) S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) - artinGaloisDef_1026 D (S.w d) (S.δ d) (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))) <
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨mvpoly_poly_supp_mem_lem_114, val_fld_5594⟩ := hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a _ S.small S.matrix_linear_eq_lem_1908 hζ hs q
  obtain ⟨hxi, -, -⟩ := val_fld_5594 hq
  obtain ⟨φ, hφ⟩ := S.compat d
  set c := complex_analytic_eq_lem_4 a (algebraMap K F z) q with hc
  set b := coreArithmeticDef_182 linear_recurrence_eq_lem_476 c with hb
  have h2 : S.polynomial_rings_lt_lem_158 2 ≤ 1 := by
    have h := S.small; simp only [Nat.cast_ofNat] at h; exact h.le
  have hφ' : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := by
    intro g; have h := hφ g; simp only [Nat.cast_ofNat] at h; exact h
  have hN : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := ne_of_gt (artin_galois_lt_lem_810 S.polynomial_rings_lt_lem_158 c mvpoly_poly_supp_mem_lem_114.ne)
  have hR := hq
  unfold CombinatoricsGraphNs72 at hR
  rw [if_neg hem] at hR
  obtain ⟨h_step_hyp_34094, hnb, -, hjm⟩ := hR
  have h_step_hyp_18046 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c = 1 := le_antisymm (artin_galois_le_lem_420 S.polynomial_rings_lt_lem_158 c mvpoly_poly_supp_mem_lem_114.ne) (not_lt.mp hem)
  have core_arithmetic_eq_lem_7230 := artin_galois_eq_lem_3628 S.polynomial_rings_lt_lem_158 c mvpoly_poly_supp_mem_lem_114.eq hN h_step_hyp_18046 h_step_hyp_34094 hnb
  have hE : S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 2 < norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 b) := by
    have h_step_hyp_29982 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) = norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 b) := by
      rw [abs_exists_lem_488, core_arithmetic_exists_lem_758, artin_galois_eq_lem_4430, artin_galois_eq_lem_6190]
    have hX : S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 2 < X := by
      apply lt_of_pow_lt_pow_left₀ 2 zero_le
      rw [h_step_hyp_18046, one_mul] at h_le_hyp_13234
      refine lt_of_lt_of_le (not_le.mp h_le_hyp_13234) ?_
      rw [← hxi]; exact hB.2.2.1
    have h_dvd_hyp_98 : S.polynomial_rings_lt_lem_158 8 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 2 = S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ^ 2)) := by
      rw [show (8 : F) = 2 * 2 * 2 by norm_num, map_mul, map_mul]; simp only [mul_assoc]
    rw [h_dvd_hyp_98, ← h_step_hyp_29982]
    refine lt_of_le_of_lt ?_ h_eq_hyp_6070
    exact mul_le_mul_right ((mul_le_of_le_one_left' h2).trans hX.le) _
  obtain ⟨σ, hσ⟩ := artin_galois_eq_lem_1100 c linear_recurrence_eq_lem_476
  rw [← hb] at hσ
  obtain ⟨h_le_hyp_5800, h_step_hyp_34320, h_step_hyp_32446⟩ := artin_galois_eq_lem_6054 D S.polynomial_rings_lt_lem_158 S.δ0 c σ
  rw [← hσ] at h_le_hyp_5800 h_step_hyp_34320 h_step_hyp_32446
  have hball : ∀ i, S.polynomial_rings_lt_lem_158 (b i) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    intro i; rw [hσ]; exact core_arithmetic_eq_lem_7230 (σ i)
  have h_step_hyp_27500 : norm_le_lem S.polynomial_rings_lt_lem_158 b ≠ 0 := by rw [h_le_hyp_5800]; exact hN
  have h_le_hyp_15414 : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 b ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b := by rw [h_step_hyp_32446, h_step_hyp_34320]; exact hjm.le
  have h_step_hyp_40636 : norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 7 / norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 14 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 7 = 1 := by
    rw [div_mul_eq_mul_div, ← pow_add]; exact div_self (pow_ne_zero _ hN)
  generalize S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 b) = G at hE ⊢
  unfold artinGaloisDef_1026
  split_ifs with hi1 norm_le_lem_352
  · rw [artin_galois_eq_lem_9984, hball 0]
    have hsq := artin_galois_le_lem_3446 D S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ b (fun i => hφ' (b i)) h_step_hyp_27500 h2 h_le_hyp_15414 0
    rw [h_step_hyp_34320, h_le_hyp_5800] at hsq
    exact artin_galois_lt_lem_522 _ _ _ _ _ (inv_mul_cancel₀ (pow_ne_zero 7 hN)) hsq hE
  · rw [artin_galois_eq_lem_2594, hball 0, hball 2]
    have hsq := artin_galois_le_lem_3446 D S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ b (fun i => hφ' (b i)) h_step_hyp_27500 h2 h_le_hyp_15414 2
    rw [h_step_hyp_34320, h_le_hyp_5800] at hsq
    exact artin_galois_lt_lem_522 _ _ _ _ _ h_step_hyp_40636 hsq hE
  · have hb' : ![b 0, b 2, b 1, b 3] = b ∘ Equiv.swap 1 2 := by
      funext i; fin_cases i <;> rfl
    obtain ⟨h_step_hyp_16150, h_step_hyp_47632, h_step_hyp_23258⟩ := artin_galois_eq_lem_6054 D S.polynomial_rings_lt_lem_158 S.δ0 b (Equiv.swap 1 2)
    rw [hb', artin_galois_eq_lem_2594]
    have hx0 : S.polynomial_rings_lt_lem_158 ((b ∘ Equiv.swap 1 2) 0) = norm_le_lem S.polynomial_rings_lt_lem_158 c := hball _
    have hx2 : S.polynomial_rings_lt_lem_158 ((b ∘ Equiv.swap 1 2) 2) = norm_le_lem S.polynomial_rings_lt_lem_158 c := hball _
    rw [hx0, hx2]
    have hsq := artin_galois_le_lem_3446 D S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ (b ∘ Equiv.swap 1 2)
      (fun i => hφ' _) (by rw [h_step_hyp_16150]; exact h_step_hyp_27500) h2 (by rw [h_step_hyp_23258, h_step_hyp_47632]; exact h_le_hyp_15414) 2
    rw [h_step_hyp_47632, h_step_hyp_16150, h_step_hyp_34320, h_le_hyp_5800] at hsq
    exact artin_galois_lt_lem_522 _ _ _ _ _ h_step_hyp_40636 hsq hE

theorem artin_galois_eq_lem_2860 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    polynomial_rings_eq_lem D δ' c 2 - polynomial_rings_eq_lem D δ c 2 = 4 * ((δ' (c 0) - δ (c 0) - φ * D (c 0)) * mvpoly_poly_coeff_ne_zero_lem D c 1 3 -
      (δ' (c 1) - δ (c 1) - φ * D (c 1)) * mvpoly_poly_coeff_ne_zero_lem D c 0 3 +
      (δ' (c 3) - δ (c 3) - φ * D (c 3)) * mvpoly_poly_coeff_ne_zero_lem D c 0 1) := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, h0, h1, h2]
  ring

theorem artin_galois_eq_lem_10612 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : polynomial_rings_eq_lem D δ (core_arithmetic_prop_lem_170 c) 0 = polynomial_rings_eq_lem D δ c 2 := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  unfold polynomial_rings_eq_lem
  congr 1
  simp [mvpolyPolyMvpolyDef, core_arithmetic_prop_lem_170, Matrix.det_fin_three, h0, h1, h2]
  ring

theorem artin_galois_eq_lem_7698 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (h : v (c 2 ^ 8 - c 3 ^ 8) < v (c 3 ^ 8)) : v (c 2) = v (c 3) := by
  have h_dvd_hyp_98 := Valuation.map_eq_of_sub_lt v h
  rw [map_pow, map_pow] at h_dvd_hyp_98
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h_dvd_hyp_98

theorem artin_galois_eq_lem_1436 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (h0 : v (c 0) < v (c 2)) (h1 : v (c 1) < v (c 2))
    (h23 : v (c 2 ^ 8 - c 3 ^ 8) < v (c 3 ^ 8)) :
    v (c 2) = v (c 3) ∧ norm_le_lem v c = v (c 2) := by
  have e := artin_galois_eq_lem_7698 v c h23
  refine ⟨e, ?_⟩
  have h4 : norm_le_lem v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := artin_galois_lt_lem_378
  rw [h4, ← e, max_self]
  exact max_eq_right (max_le h0.le h1.le)

theorem artin_galois_prop_lem_1648 (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (hB : ConvexMeasureNs48 S a (algebraMap K F z) X)
    (h_eq_hyp_6070 : S.polynomial_rings_lt_lem_158 2 * X < matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_le_hyp_13234 : ¬ IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≤
      (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (abs_exists_lem_488 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) = coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (linear_recurrence_eq_lem_476 : Fin 4) (core_arithmetic_exists_lem_758 : coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) =
      derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))) (d : S.Dir)
    (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hk : linear_recurrence_eq_lem_476 = 0 ∨ linear_recurrence_eq_lem_476 = 2) :
    S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D (S.w d) S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) - artinGaloisDef_1026 D (S.w d) (S.δ d) (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))) <
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨mvpoly_poly_supp_mem_lem_114, val_fld_5594⟩ := hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a _ S.small S.matrix_linear_eq_lem_1908 hζ hs q
  have hxi := (val_fld_5594 hq).1
  have hX2 := hB.2.2.1
  set c := complex_analytic_eq_lem_4 a (algebraMap K F z) q with hc
  have h_step_hyp_44336 : S.polynomial_rings_lt_lem_158 2 < 1 := by exact_mod_cast S.small
  have h_val_le_hyp_16 : S.polynomial_rings_lt_lem_158 2 ≤ 1 := h_step_hyp_44336.le
  have h_le_hyp_1950 : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 c := artin_galois_lt_lem_810 S.polynomial_rings_lt_lem_158 c mvpoly_poly_supp_mem_lem_114.ne
  have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := h_le_hyp_1950.ne'
  have hle : ∀ i, S.polynomial_rings_lt_lem_158 (c i) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 c := fun i =>
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (c i)) (Finset.mem_univ i)
  have h_step_hyp_49910 : max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) < norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    have h := hem
    unfold IsCoreArithmeticEqPred at h
    rwa [div_lt_one₀ h_le_hyp_1950] at h
  have h0 : S.polynomial_rings_lt_lem_158 (c 0) < norm_le_lem S.polynomial_rings_lt_lem_158 c := lt_of_le_of_lt (le_max_left _ _) h_step_hyp_49910
  have h1 : S.polynomial_rings_lt_lem_158 (c 1) < norm_le_lem S.polynomial_rings_lt_lem_158 c := lt_of_le_of_lt (le_max_right _ _) h_step_hyp_49910
  have h4 : norm_le_lem S.polynomial_rings_lt_lem_158 c = max (max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1))) (max (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3))) :=
    artin_galois_lt_lem_378
  have h_step_hyp_11814 : norm_le_lem S.polynomial_rings_lt_lem_158 c ≤ max (S.polynomial_rings_lt_lem_158 (c 2)) (S.polynomial_rings_lt_lem_158 (c 3)) := by
    by_contra hcon
    have h5 := max_lt h_step_hyp_49910 (not_le.mp hcon)
    rw [← h4] at h5
    exact lt_irrefl _ h5
  have h_le_hyp_12482 : S.polynomial_rings_lt_lem_158 (c 2 ^ 8 - c 3 ^ 8) < norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * mvpoly_poly_supp_mem_lem_114.eq
    rw [e]
    exact Valuation.map_sub_lt _ (by rw [map_pow]; exact pow_lt_pow_left₀ h0 zero_le (by norm_num))
      (by rw [map_pow]; exact pow_lt_pow_left₀ h1 zero_le (by norm_num))
  have h_step_hyp_9564 : S.polynomial_rings_lt_lem_158 (c 2 ^ 8 - c 3 ^ 8) < S.polynomial_rings_lt_lem_158 (c 3 ^ 8) := by
    rcases le_max_iff.mp h_step_hyp_11814 with h | h
    · have e2 : S.polynomial_rings_lt_lem_158 (c 2 ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 8 := by rw [map_pow, le_antisymm (hle 2) h]
      have matrix_linear_eq_lem_9940 : S.polynomial_rings_lt_lem_158 (c 3 ^ 8) = S.polynomial_rings_lt_lem_158 (c 2 ^ 8) := by
        have core_arithmetic_eq_lem_23628 := Valuation.map_sub_eq_of_lt_left S.polynomial_rings_lt_lem_158    (x := c 2 ^ 8) (y := c 2 ^ 8 - c 3 ^ 8)
          (by rw [e2]; exact h_le_hyp_12482)
        rwa [sub_sub_cancel] at core_arithmetic_eq_lem_23628
      rw [matrix_linear_eq_lem_9940, e2]
      exact h_le_hyp_12482
    · rw [map_pow, le_antisymm (hle 3) h]
      exact h_le_hyp_12482
  have h_sum_mem_hyp_66 := artin_galois_eq_lem_7698 S.polynomial_rings_lt_lem_158 c h_step_hyp_9564
  have norm_le_lem_26 : S.polynomial_rings_lt_lem_158 (c 2) = norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    rw [← h_sum_mem_hyp_66, max_self] at h_step_hyp_11814
    exact le_antisymm (hle 2) h_step_hyp_11814
  have h_deriv_hyp_28 : S.polynomial_rings_lt_lem_158 (c 0) < S.polynomial_rings_lt_lem_158 (c 2) := by rw [norm_le_lem_26]; exact h0
  have h_eq_hyp_8490 : S.polynomial_rings_lt_lem_158 (c 1) < S.polynomial_rings_lt_lem_158 (c 2) := by rw [norm_le_lem_26]; exact h1
  obtain ⟨-, has_deriv_eq_lem_62⟩ := artin_galois_eq_lem_1436 (S.w d) c (combinatorics_graph_lt_lem_84 S h_deriv_hyp_28 d) (combinatorics_graph_lt_lem_84 S h_eq_hyp_8490 d) (combinatorics_graph_lt_lem_84 S h_step_hyp_9564 d)
  have core_arithmetic_exists_lem_828 : S.w d (c 0) ≠ norm_le_lem (S.w d) c := by rw [has_deriv_eq_lem_62]; exact (combinatorics_graph_lt_lem_84 S h_deriv_hyp_28 d).ne
  have hR := hq
  unfold CombinatoricsGraphNs72 at hR
  rw [if_pos hem] at hR
  obtain ⟨hpn, hmn⟩ := hR
  have prop_fld_1538 : S.polynomial_rings_lt_lem_158 (c 0) ≤ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    unfold IsCoreArithmeticEqPred; rw [div_mul_cancel₀ _ val_fld_4070]; exact le_max_left _ _
  have hM1 : S.polynomial_rings_lt_lem_158 (c 1) ≤ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    unfold IsCoreArithmeticEqPred; rw [div_mul_cancel₀ _ val_fld_4070]; exact le_max_right _ _
  have matrix_linear_eq_lem_8968 : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 := fun i j => by
    unfold tensor_liouville_eq_lem
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have h_step_hyp_18944 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) ≤ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 := by
    unfold suppCoeffSumDef_2 at hpn
    rw [← div_mul_cancel₀ (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (pow_ne_zero 2 val_fld_4070)]
    exact mul_le_mul' hpn.le le_rfl
  have hm : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 c 2) ≤ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 := by
    unfold mvpolyPolySumDef_62 at hmn
    rw [← div_mul_cancel₀ (S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 c 2)) (pow_ne_zero 3 val_fld_4070)]
    exact mul_le_mul' hmn.le le_rfl
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := fun g => by
    exact_mod_cast hφ g
  have h3 : norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 = norm_le_lem S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 := pow_succ' _ 2
  have h_step_hyp_33304 : ∀ i j k, S.polynomial_rings_lt_lem_158 (c i) ≤ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c →
      S.polynomial_rings_lt_lem_158 ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * mvpoly_poly_coeff_ne_zero_lem D c j k) ≤
        S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3) := by
    intro i j k hi
    rw [map_mul]
    calc _ ≤ (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c)) * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2) :=
          mul_le_mul' (le_trans (hφ' _) (mul_le_mul' le_rfl hi)) (matrix_linear_eq_lem_8968 j k)
      _ = _ := by rw [h3]; ac_rfl
  have matrix_linear_le_lem_2088 : S.polynomial_rings_lt_lem_158 ((S.δ d (c 3) - S.δ0 (c 3) - φ * D (c 3)) * mvpoly_poly_coeff_ne_zero_lem D c 0 1) ≤
      S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3) := by
    rw [map_mul]
    calc _ ≤ (S.polynomial_rings_lt_lem_158 2 * norm_le_lem S.polynomial_rings_lt_lem_158 c) * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2) :=
          mul_le_mul' (le_trans (hφ' _) (mul_le_mul' le_rfl (hle 3))) h_step_hyp_18944
      _ = _ := by rw [h3]; ac_rfl
  have h_dvd_hyp_98 : S.polynomial_rings_lt_lem_158 8 = S.polynomial_rings_lt_lem_158 4 * S.polynomial_rings_lt_lem_158 2 := by rw [← map_mul]; norm_num
  have h_eq_hyp_1048 : S.polynomial_rings_lt_lem_158 4 = S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 2 := by rw [← map_mul]; norm_num
  have h_le_hyp_3964 : S.polynomial_rings_lt_lem_158 8 ≤ 1 := by
    rw [h_dvd_hyp_98, h_eq_hyp_1048]
    exact mul_le_one' (mul_le_one' h_val_le_hyp_16 h_val_le_hyp_16) h_val_le_hyp_16
  have hdm : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D (S.δ d) c 2 - polynomial_rings_eq_lem D S.δ0 c 2) ≤
      S.polynomial_rings_lt_lem_158 8 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3) := by
    rw [artin_galois_eq_lem_2860 D S.δ0 (S.δ d) φ c, map_mul, h_dvd_hyp_98, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (h_step_hyp_33304 0 1 3 prop_fld_1538) (h_step_hyp_33304 1 0 3 hM1)) matrix_linear_le_lem_2088
  have hm' : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D (S.δ d) c 2) ≤ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 := by
    have e : polynomial_rings_eq_lem D (S.δ d) c 2 = polynomial_rings_eq_lem D S.δ0 c 2 + (polynomial_rings_eq_lem D (S.δ d) c 2 - polynomial_rings_eq_lem D S.δ0 c 2) := by ring
    rw [e]
    exact Valuation.map_add_le _ hm (le_trans hdm (mul_le_of_le_one_left' h_le_hyp_3964))
  have hsq : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 c 2 ^ 2 - polynomial_rings_eq_lem D (S.δ d) c 2 ^ 2) ≤
      S.polynomial_rings_lt_lem_158 8 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3) *
        (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3) := by
    have e : polynomial_rings_eq_lem D S.δ0 c 2 ^ 2 - polynomial_rings_eq_lem D (S.δ d) c 2 ^ 2 =
        -(polynomial_rings_eq_lem D (S.δ d) c 2 - polynomial_rings_eq_lem D S.δ0 c 2) * (polynomial_rings_eq_lem D S.δ0 c 2 + polynomial_rings_eq_lem D (S.δ d) c 2) := by ring
    rw [e, map_mul, Valuation.map_neg]
    exact mul_le_mul' hdm (Valuation.map_add_le _ hm hm')
  have sumDef_264 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) =
      norm_le_lem S.polynomial_rings_lt_lem_158 c * S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 c)) := by
    rw [abs_exists_lem_488, core_arithmetic_exists_lem_758, artin_galois_eq_lem_4430, artin_galois_eq_lem_6190]
  have hXE : S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2 < X := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le (lt_of_lt_of_le (not_le.mp h_le_hyp_13234) ?_)
    rw [← hxi]
    exact hX2
  have h_step_hyp_58174 : S.polynomial_rings_lt_lem_158 8 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2 < matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) := by
    refine lt_of_le_of_lt ?_ h_eq_hyp_6070
    rw [h_dvd_hyp_98, h_eq_hyp_1048, mul_assoc, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    exact le_trans (mul_le_of_le_one_left' h_val_le_hyp_16) hXE.le
  have h_norm_lt_hyp_26 : S.polynomial_rings_lt_lem_158 ((polynomial_rings_eq_lem D S.δ0 c 2 ^ 2 - polynomial_rings_eq_lem D (S.δ d) c 2 ^ 2) / c 2 ^ 7) <
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 c)) := by
    rw [map_div₀, map_pow, norm_le_lem_26, div_lt_iff₀ (pow_pos h_le_hyp_1950 7)]
    have core_arithmetic_eq_lem_23628 : norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 6 = norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3 := pow_add _ 3 3
    have h7 : norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 7 = norm_le_lem S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 6 := pow_succ' _ 6
    calc _ ≤ _ := hsq
      _ = S.polynomial_rings_lt_lem_158 8 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 6 := by rw [core_arithmetic_eq_lem_23628, sq]; ac_rfl
      _ < matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 6 :=
          mul_lt_mul_of_pos_right h_step_hyp_58174 (pow_pos h_le_hyp_1950 6)
      _ = _ := by rw [sumDef_264, h7]; ac_rfl
  rcases hk with rfl | rfl
  ·
    have h_le_hyp_568 : coreArithmeticDef_182 0 c = c := rfl
    rw [h_le_hyp_568] at h_norm_lt_hyp_26 ⊢
    have h_deriv_le_hyp_2 : S.w d (c 2) = norm_le_lem (S.w d) c := has_deriv_eq_lem_62.symm
    have f1 : ∀ δ, artinGaloisDef_1026 D (S.w d) δ c = coreArithmeticDef_1270 D δ c := fun δ => by
      unfold artinGaloisDef_1026
      rw [if_neg core_arithmetic_exists_lem_828, if_pos h_deriv_le_hyp_2]
    rw [f1, f1]
    have e : coreArithmeticDef_1270 D S.δ0 c - coreArithmeticDef_1270 D (S.δ d) c =
        (c 0 / c 2) ^ 7 * ((polynomial_rings_eq_lem D S.δ0 c 2 ^ 2 - polynomial_rings_eq_lem D (S.δ d) c 2 ^ 2) / c 2 ^ 7) := by
      have h_le_hyp_11460 : c 2 ≠ 0 := mvpoly_poly_supp_mem_lem_114.ne 2
      unfold coreArithmeticDef_1270
      field_simp
      ring
    rw [e, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one₀ zero_le ?_)) h_norm_lt_hyp_26
    rw [map_div₀, div_le_one₀ (lt_of_le_of_lt zero_le h_deriv_hyp_28)]
    exact h_deriv_hyp_28.le
  ·
    have core_arithmetic_eq_lem_1694 : coreArithmeticDef_182 2 c = core_arithmetic_prop_lem_170 c := rfl
    rw [core_arithmetic_eq_lem_1694] at h_norm_lt_hyp_26 ⊢
    have h_sum_le_hyp_20 : S.w d (core_arithmetic_prop_lem_170 c 0) = norm_le_lem (S.w d) (core_arithmetic_prop_lem_170 c) := by
      have hA : norm_le_lem (S.w d) (core_arithmetic_prop_lem_170 c) = norm_le_lem (S.w d) c := artin_galois_eq_lem_6190 (S.w d) c 2
      rw [hA]
      exact has_deriv_eq_lem_62.symm
    have f1 : ∀ δ, artinGaloisDef_1026 D (S.w d) δ (core_arithmetic_prop_lem_170 c) = coreArithmeticDef_394 D δ (core_arithmetic_prop_lem_170 c) := fun δ => by
      unfold artinGaloisDef_1026
      rw [if_pos h_sum_le_hyp_20]
    rw [f1, f1]
    have e : coreArithmeticDef_394 D S.δ0 (core_arithmetic_prop_lem_170 c) - coreArithmeticDef_394 D (S.δ d) (core_arithmetic_prop_lem_170 c) =
        (polynomial_rings_eq_lem D S.δ0 c 2 ^ 2 - polynomial_rings_eq_lem D (S.δ d) c 2 ^ 2) / core_arithmetic_prop_lem_170 c 0 ^ 7 := by
      unfold coreArithmeticDef_394
      rw [artin_galois_eq_lem_10612, artin_galois_eq_lem_10612]
      ring
    rw [e]
    exact h_norm_lt_hyp_26

theorem artin_galois_le_lem_1082 {x y c : Γ} (h : x < y) (hc : c ≠ 0) : x * c < y * c := by
  by_contra h'
  have h3 : y * c ≤ x * c := not_lt.mp h'
  have h2 : y * c * c⁻¹ ≤ x * c * c⁻¹ := by gcongr
  rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hc, mul_one, mul_one] at h2
  exact absurd h (not_lt.mpr h2)

theorem artin_galois_lt_lem_940 {F : Type} [Field F] (v : Valuation F Γ) (A P B x y : F) (N M : Γ)
    (hB : B ≠ 0) (hY : M < v ((A * x ^ 2 + P) / B) * N)
    (h1 : v A * v (x - y) ^ 2 * N ≤ M * v B)
    (h2 : v A * v (x - y) ^ 2 * v P * N ^ 2 ≤ M ^ 2 * v B ^ 2) :
    v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B) < v ((A * x ^ 2 + P) / B) := by
  have h_step_hyp_54058 : v B ≠ 0 := (Valuation.ne_zero_iff v).mpr hB
  have hd : (A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B = A * ((x - y) * (x + y)) / B := by
    field_simp; ring
  have hY' : v ((A * x ^ 2 + P) / B) * v B = v (A * x ^ 2 + P) := by
    rw [map_div₀, div_mul_cancel₀ _ h_step_hyp_54058]
  have hD' : v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B) * v B =
      v A * (v (x - y) * v (x + y)) := by
    rw [hd, map_div₀, div_mul_cancel₀ _ h_step_hyp_54058, map_mul, map_mul]
  have hxy : v (x + y) ≤ max (v x) (v (x - y)) := by
    have e1 : x + y = x + (x - (x - y)) := by ring
    have e2 := Valuation.map_add v x (x - (x - y))
    have matrix_linear_eq_lem_9940 := Valuation.map_sub v x (x - y)
    rw [← e1] at e2
    exact le_trans e2 (max_le (le_max_left _ _) matrix_linear_eq_lem_9940)
  set Y := v ((A * x ^ 2 + P) / B)
  set Δ := v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B)
  set t := v (x - y)
  have key : ∀ Z : Γ, Z * v B * N ≤ M * v B → Z < Y := by
    intro Z IsConvexMeasureExistsPred82
    have h3 : M * v B < Y * N * v B := artin_galois_le_lem_1082 hY h_step_hyp_54058
    have h4 : Z * (v B * N) < Y * (v B * N) := by
      calc Z * (v B * N) = Z * v B * N := by rw [mul_assoc]
        _ ≤ M * v B := IsConvexMeasureExistsPred82
        _ < Y * N * v B := h3
        _ = Y * (v B * N) := by rw [mul_assoc, mul_comm N]
    exact lt_of_mul_lt_mul_right' h4
  rcases le_or_gt (v x) t with hx | hx
  · apply key
    have : v (x + y) ≤ t := le_trans hxy (max_le hx le_rfl)
    calc Δ * v B * N = v A * (t * v (x + y)) * N := by rw [hD']
      _ ≤ v A * (t * t) * N := by gcongr
      _ = v A * t ^ 2 * N := by simp only [sq]
      _ ≤ M * v B := h1
  · have hxy' : v (x + y) ≤ v x := le_trans hxy (max_le le_rfl hx.le)
    have hΔ : Δ * v B ≤ v A * t * v x := by
      rw [hD', ← mul_assoc]; gcongr
    rcases lt_or_ge (v P) (v (A * x ^ 2)) with hP | hP
    · have hsum : v (A * x ^ 2 + P) = v (A * x ^ 2) := Valuation.map_add_eq_of_lt_left v hP
      rw [map_mul, map_pow] at hsum hP
      have hA : v A * v x ≠ 0 := by
        intro h0
        rw [sq, ← mul_assoc, h0, zero_mul] at hP
        exact absurd hP (not_lt.mpr zero_le')
      have h5 : Δ * v B < Y * v B := by
        rw [hY', hsum]
        calc Δ * v B ≤ v A * t * v x := hΔ
          _ = t * (v A * v x) := by ac_rfl
          _ < v x * (v A * v x) := artin_galois_le_lem_1082 hx hA
          _ = v A * v x ^ 2 := by simp only [sq]; ac_rfl
      exact lt_of_mul_lt_mul_right' h5
    · rw [map_mul, map_pow] at hP
      apply key
      have core_arithmetic_eq_lem_23628 : (Δ * v B * N) ^ 2 ≤ (M * v B) ^ 2 := by
        calc (Δ * v B * N) ^ 2 = (Δ * v B) ^ 2 * N ^ 2 := by rw [mul_pow]
          _ ≤ (v A * t * v x) ^ 2 * N ^ 2 := by gcongr
          _ = v A * t ^ 2 * (v A * v x ^ 2) * N ^ 2 := by
            simp only [sq]; ac_rfl
          _ ≤ v A * t ^ 2 * v P * N ^ 2 := by gcongr
          _ ≤ M ^ 2 * v B ^ 2 := h2
          _ = (M * v B) ^ 2 := by rw [mul_pow]
      by_contra h7
      have h_dvd_hyp_98 := pow_lt_pow_left₀ (not_le.mp h7) zero_le' (n := 2) (by norm_num)
      exact absurd core_arithmetic_eq_lem_23628 (not_le.mpr h_dvd_hyp_98)

theorem artin_galois_lt_lem_532 {F : Type} [Field F] (v : Valuation F Γ) (P B x y : F) (N M : Γ)
    (hB : B ≠ 0) (hY : M < v ((x ^ 2 + P) / B) * N) (h1 : v (x - y) ^ 2 * N ≤ M * v B)
    (h2 : v (x - y) ^ 2 * v P * N ^ 2 ≤ M ^ 2 * v B ^ 2) :
    v ((x ^ 2 + P) / B - (y ^ 2 + P) / B) < v ((x ^ 2 + P) / B) := by
  have h := artin_galois_lt_lem_940 v 1 P B x y N M hB (by rwa [one_mul])
    (by rwa [map_one, one_mul]) (by rwa [map_one, one_mul])
  simp only [one_mul] at h
  exact h

theorem artin_galois_eq_lem_7772 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    polynomial_rings_eq_lem D δ (coreArithmeticDef_182 1 c) 2 =
        4 * (δ (c 1) * mvpoly_poly_coeff_ne_zero_lem D c 0 2 - δ (c 0) * mvpoly_poly_coeff_ne_zero_lem D c 1 2 + δ (c 2) * mvpoly_poly_coeff_ne_zero_lem D c 1 0) ∧
      polynomial_rings_eq_lem D δ (coreArithmeticDef_182 3 c) 0 =
        4 * (δ (c 1) * mvpoly_poly_coeff_ne_zero_lem D c 0 2 - δ (c 0) * mvpoly_poly_coeff_ne_zero_lem D c 1 2 + δ (c 2) * mvpoly_poly_coeff_ne_zero_lem D c 1 0) := by
  constructor <;>
  · unfold polynomial_rings_eq_lem mvpolyPolyMvpolyDef
    simp only [Matrix.det_fin_three, Matrix.of_apply]
    simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170, Fin.succAbove, mvpoly_poly_coeff_ne_zero_lem, Fin.lt_def]
    left; ring

theorem artin_galois_prop_lem_384 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (T : Γ)
    (hφ : ∀ g, v (δ' g - δ g - φ * D g) ≤ v 2 * v g)
    (h0 : v (c 0) * v (mvpoly_poly_coeff_ne_zero_lem D c 1 2) ≤ T) (h1 : v (c 1) * v (mvpoly_poly_coeff_ne_zero_lem D c 0 2) ≤ T)
    (h2 : v (c 2) * v (mvpoly_poly_coeff_ne_zero_lem D c 1 0) ≤ T) :
    v (4 * (δ (c 1) * mvpoly_poly_coeff_ne_zero_lem D c 0 2 - δ (c 0) * mvpoly_poly_coeff_ne_zero_lem D c 1 2 + δ (c 2) * mvpoly_poly_coeff_ne_zero_lem D c 1 0) -
      4 * (δ' (c 1) * mvpoly_poly_coeff_ne_zero_lem D c 0 2 - δ' (c 0) * mvpoly_poly_coeff_ne_zero_lem D c 1 2 + δ' (c 2) * mvpoly_poly_coeff_ne_zero_lem D c 1 0)) ≤
      v 2 ^ 3 * T := by
  have coreArithmeticDef_2274 : 4 * (δ (c 1) * mvpoly_poly_coeff_ne_zero_lem D c 0 2 - δ (c 0) * mvpoly_poly_coeff_ne_zero_lem D c 1 2 + δ (c 2) * mvpoly_poly_coeff_ne_zero_lem D c 1 0) -
      4 * (δ' (c 1) * mvpoly_poly_coeff_ne_zero_lem D c 0 2 - δ' (c 0) * mvpoly_poly_coeff_ne_zero_lem D c 1 2 + δ' (c 2) * mvpoly_poly_coeff_ne_zero_lem D c 1 0) =
      -(2 * 2) * ((δ' (c 1) - δ (c 1) - φ * D (c 1)) * mvpoly_poly_coeff_ne_zero_lem D c 0 2 -
        (δ' (c 0) - δ (c 0) - φ * D (c 0)) * mvpoly_poly_coeff_ne_zero_lem D c 1 2 +
        (δ' (c 2) - δ (c 2) - φ * D (c 2)) * mvpoly_poly_coeff_ne_zero_lem D c 1 0) := by
    simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
  have h_val_hyp_28 : v (-(2 * 2) : F) = v 2 ^ 2 := by rw [Valuation.map_neg, map_mul, sq]
  have hb : ∀ i j k, v (c i) * v (mvpoly_poly_coeff_ne_zero_lem D c j k) ≤ T →
      v ((δ' (c i) - δ (c i) - φ * D (c i)) * mvpoly_poly_coeff_ne_zero_lem D c j k) ≤ v 2 * T := by
    intro i j k h
    rw [map_mul]
    calc v (δ' (c i) - δ (c i) - φ * D (c i)) * v (mvpoly_poly_coeff_ne_zero_lem D c j k)
        ≤ v 2 * v (c i) * v (mvpoly_poly_coeff_ne_zero_lem D c j k) := by gcongr; exact hφ (c i)
      _ = v 2 * (v (c i) * v (mvpoly_poly_coeff_ne_zero_lem D c j k)) := mul_assoc _ _ _
      _ ≤ v 2 * T := by gcongr
  rw [coreArithmeticDef_2274, map_mul, h_val_hyp_28]
  have hs := le_trans (Valuation.map_add v _ _) (max_le (le_trans (Valuation.map_sub v _ _)
      (max_le (hb 1 0 2 h1) (hb 0 1 2 h0))) (hb 2 1 0 h2))
  calc v 2 ^ 2 * _ ≤ v 2 ^ 2 * (v 2 * T) := by gcongr
    _ = v 2 ^ 3 * T := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem artin_galois_eq_lem_1286 {F : Type} [Field F] (u : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : u (c 0) < norm_le_lem u c)
    (h1 : u (c 1) < norm_le_lem u c) : u (c 2) = norm_le_lem u c ∧ u (c 3) = norm_le_lem u c := by
  have hN : norm_le_lem u c = max (max (u (c 0)) (u (c 1))) (max (u (c 2)) (u (c 3))) := by
    unfold norm_le_lem; exact artin_galois_lt_lem_378
  have h23 : max (u (c 2)) (u (c 3)) = norm_le_lem u c := by
    rcases le_total (max (u (c 0)) (u (c 1))) (max (u (c 2)) (u (c 3))) with h | h
    · rw [hN, max_eq_right h]
    · exfalso
      have := hN ▸ (max_eq_left h)
      rw [this] at h0 h1
      exact absurd (max_lt h0 h1) (lt_irrefl _)
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : u (c 2 ^ 8 - c 3 ^ 8) < norm_le_lem u c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub u _ _) (max_lt ?_ ?_) <;> rw [map_pow] <;>
      exact pow_lt_pow_left₀ (by assumption) zero_le' (by norm_num)
  have h_step_hyp_49298 : u (c 2) = u (c 3) := by
    by_contra coeff_ne_zero_of_val_lem
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
    · have hm : max (u (c 2)) (u (c 3)) = u (c 3) := max_eq_right h.le
      have : u (c 2 ^ 8 - c 3 ^ 8) = u (c 3) ^ 8 := by
        rw [Valuation.map_sub_swap, ← map_pow, Valuation.map_sub_eq_of_lt_left]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
      rw [this, ← hm, h23] at polynomial_rings_eq_of_mvpoly_poly_lem_560; exact lt_irrefl _ polynomial_rings_eq_of_mvpoly_poly_lem_560
    · have hm : max (u (c 2)) (u (c 3)) = u (c 2) := max_eq_left h.le
      have : u (c 2 ^ 8 - c 3 ^ 8) = u (c 2) ^ 8 := by
        rw [← map_pow, Valuation.map_sub_eq_of_lt_left]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
      rw [this, ← hm, h23] at polynomial_rings_eq_of_mvpoly_poly_lem_560; exact lt_irrefl _ polynomial_rings_eq_of_mvpoly_poly_lem_560
  rw [← h_step_hyp_49298, max_self] at h23
  exact ⟨h23, h_step_hyp_49298 ▸ h23⟩

theorem artin_galois_le_lem_1914 (complexAnalyticDef_38 em tensor_liouville_eq_lem N c1 t P : Γ) (hw : complexAnalyticDef_38 ≤ 1) (hc1 : c1 ≤ em * N)
    (h_step_hyp_22198 : c1 ≤ N) (ht : t ≤ complexAnalyticDef_38 ^ 3 * (em * tensor_liouville_eq_lem * N ^ 3)) (hP : P ≤ tensor_liouville_eq_lem * (em * tensor_liouville_eq_lem) * N ^ 13) :
    c1 ^ 7 * t ^ 2 * N ≤ complexAnalyticDef_38 * (complexAnalyticDef_38 * (em * tensor_liouville_eq_lem) ^ 2) * N ^ 14 ∧
      c1 ^ 7 * t ^ 2 * P * N ^ 2 ≤ (complexAnalyticDef_38 * (complexAnalyticDef_38 * (em * tensor_liouville_eq_lem) ^ 2)) ^ 2 * (N ^ 14) ^ 2 := by
  have h_step_hyp_21354 : complexAnalyticDef_38 ^ 4 ≤ 1 := pow_le_one₀ zero_le' hw
  have core_arithmetic_exists_lem_718 : complexAnalyticDef_38 ^ 2 ≤ 1 := pow_le_one₀ zero_le' hw
  constructor
  · calc c1 ^ 7 * t ^ 2 * N ≤ N ^ 7 * (complexAnalyticDef_38 ^ 3 * (em * tensor_liouville_eq_lem * N ^ 3)) ^ 2 * N := by gcongr
      _ = complexAnalyticDef_38 * (complexAnalyticDef_38 * (em * tensor_liouville_eq_lem) ^ 2) * N ^ 14 * complexAnalyticDef_38 ^ 4 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ complexAnalyticDef_38 * (complexAnalyticDef_38 * (em * tensor_liouville_eq_lem) ^ 2) * N ^ 14 * 1 := by gcongr
      _ = _ := mul_one _
  · have h_le_hyp_11080 : c1 ^ 7 ≤ em * N * N ^ 6 := by
      rw [pow_succ']; gcongr
    calc c1 ^ 7 * t ^ 2 * P * N ^ 2 ≤ em * N * N ^ 6 * (complexAnalyticDef_38 ^ 3 * (em * tensor_liouville_eq_lem * N ^ 3)) ^ 2 *
          (tensor_liouville_eq_lem * (em * tensor_liouville_eq_lem) * N ^ 13) * N ^ 2 := by gcongr
      _ = (complexAnalyticDef_38 * (complexAnalyticDef_38 * (em * tensor_liouville_eq_lem) ^ 2)) ^ 2 * (N ^ 14) ^ 2 * complexAnalyticDef_38 ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ (complexAnalyticDef_38 * (complexAnalyticDef_38 * (em * tensor_liouville_eq_lem) ^ 2)) ^ 2 * (N ^ 14) ^ 2 * 1 := by gcongr
      _ = _ := mul_one _

theorem artin_galois_le_lem_1940 (complexAnalyticDef_38 em tensor_liouville_eq_lem N t P : Γ) (hw : complexAnalyticDef_38 ≤ 1)
    (ht : t ≤ complexAnalyticDef_38 ^ 3 * (em * tensor_liouville_eq_lem * N ^ 3)) (hP : P ≤ (em * tensor_liouville_eq_lem) ^ 2 * N ^ 6) :
    t ^ 2 * N ≤ complexAnalyticDef_38 * (complexAnalyticDef_38 * (em * tensor_liouville_eq_lem) ^ 2) * N ^ 7 ∧
      t ^ 2 * P * N ^ 2 ≤ (complexAnalyticDef_38 * (complexAnalyticDef_38 * (em * tensor_liouville_eq_lem) ^ 2)) ^ 2 * (N ^ 7) ^ 2 := by
  have h_step_hyp_21354 : complexAnalyticDef_38 ^ 4 ≤ 1 := pow_le_one₀ zero_le' hw
  have core_arithmetic_exists_lem_718 : complexAnalyticDef_38 ^ 2 ≤ 1 := pow_le_one₀ zero_le' hw
  constructor
  · calc t ^ 2 * N ≤ (complexAnalyticDef_38 ^ 3 * (em * tensor_liouville_eq_lem * N ^ 3)) ^ 2 * N := by gcongr
      _ = complexAnalyticDef_38 * (complexAnalyticDef_38 * (em * tensor_liouville_eq_lem) ^ 2) * N ^ 7 * complexAnalyticDef_38 ^ 4 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ complexAnalyticDef_38 * (complexAnalyticDef_38 * (em * tensor_liouville_eq_lem) ^ 2) * N ^ 7 * 1 := by gcongr
      _ = _ := mul_one _
  · calc t ^ 2 * P * N ^ 2
          ≤ (complexAnalyticDef_38 ^ 3 * (em * tensor_liouville_eq_lem * N ^ 3)) ^ 2 * ((em * tensor_liouville_eq_lem) ^ 2 * N ^ 6) * N ^ 2 := by gcongr
      _ = (complexAnalyticDef_38 * (complexAnalyticDef_38 * (em * tensor_liouville_eq_lem) ^ 2)) ^ 2 * (N ^ 7) ^ 2 * complexAnalyticDef_38 ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ (complexAnalyticDef_38 * (complexAnalyticDef_38 * (em * tensor_liouville_eq_lem) ^ 2)) ^ 2 * (N ^ 7) ^ 2 * 1 := by gcongr
      _ = _ := mul_one _

theorem artin_galois_prop_lem_1780 (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (hB : ConvexMeasureNs48 S a (algebraMap K F z) X)
    (h_eq_hyp_6070 : S.polynomial_rings_lt_lem_158 2 * X < matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_le_hyp_13234 : ¬ IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≤
      (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (abs_exists_lem_488 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) = coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (linear_recurrence_eq_lem_476 : Fin 4) (core_arithmetic_exists_lem_758 : coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) =
      derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))) (d : S.Dir)
    (hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hk : linear_recurrence_eq_lem_476 = 1 ∨ linear_recurrence_eq_lem_476 = 3) :
    S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D (S.w d) S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) - artinGaloisDef_1026 D (S.w d) (S.δ d) (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))) <
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨mvpoly_poly_supp_mem_lem_114, val_fld_5594⟩ := hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a _ S.small S.matrix_linear_eq_lem_1908 hζ hs q
  obtain ⟨h_step_hyp_10492, -, -⟩ := val_fld_5594 hq
  set c := complex_analytic_eq_lem_4 a (algebraMap K F z) q with hc
  have coeff_ne_zero_of_val_lem := mvpoly_poly_supp_mem_lem_114.ne
  have hN : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := (artin_galois_lt_lem_810 S.polynomial_rings_lt_lem_158 c coeff_ne_zero_of_val_lem).ne'
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 ≤ 1 := by
    have h := S.small.le
    rwa [Nat.cast_ofNat] at h
  have h_step_hyp_21310 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c = max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) := by
    unfold IsCoreArithmeticEqPred; exact div_mul_cancel₀ _ hN
  have hc0 : S.polynomial_rings_lt_lem_158 (c 0) ≤ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c := by rw [h_step_hyp_21310]; exact le_max_left _ _
  have hc1 : S.polynomial_rings_lt_lem_158 (c 1) ≤ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c := by rw [h_step_hyp_21310]; exact le_max_right _ _
  have h_lt_hyp_1958 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c < norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    simpa using artin_galois_le_lem_1082 hem hN
  have h_eq_hyp_2556 : S.polynomial_rings_lt_lem_158 (c 0) < norm_le_lem S.polynomial_rings_lt_lem_158 c := lt_of_le_of_lt hc0 h_lt_hyp_1958
  have h_lt_hyp_516 : S.polynomial_rings_lt_lem_158 (c 1) < norm_le_lem S.polynomial_rings_lt_lem_158 c := lt_of_le_of_lt hc1 h_lt_hyp_1958
  have h_le_hyp_2026 : ∀ i, S.polynomial_rings_lt_lem_158 (c i) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 c := fun i =>
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (c i)) (Finset.mem_univ i)
  have matrix_linear_eq_lem_8968 : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold tensor_liouville_eq_lem
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact h
  have h_step_hyp_31214 := hq
  unfold CombinatoricsGraphNs72 at h_step_hyp_31214
  rw [if_pos hem] at h_step_hyp_31214
  have h_step_hyp_50944 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 0) ≤ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 := by
    have h := h_step_hyp_31214.1.le
    unfold suppCoeffSumDef_2 at h
    have e : mvpoly_poly_coeff_ne_zero_lem D c 1 0 = -mvpoly_poly_coeff_ne_zero_lem D c 0 1 := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
    rw [e, Valuation.map_neg]
    calc S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) = S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) / norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 :=
          (div_mul_cancel₀ _ (pow_ne_zero 2 hN)).symm
      _ ≤ _ := by gcongr
  have h_step_hyp_592 := artin_galois_eq_lem_1286 S.polynomial_rings_lt_lem_158 c mvpoly_poly_supp_mem_lem_114.eq h_eq_hyp_2556 h_lt_hyp_516
  have h_step_hyp_24064 : ∀ i, S.polynomial_rings_lt_lem_158 (c i) < norm_le_lem S.polynomial_rings_lt_lem_158 c → S.w d (c i) < norm_le_lem (S.w d) c := by
    intro i h
    by_contra h'
    have h2 := mono_abs_le_lem_4 (not_lt.mp h')
    rw [artin_galois_eq_lem_1512, artin_galois_eq_lem_944, artin_galois_eq_lem_6404] at h2
    exact absurd h (not_lt.mpr h2)
  have h_step_hyp_1866 := artin_galois_eq_lem_1286 (S.w d) c mvpoly_poly_supp_mem_lem_114.eq (h_step_hyp_24064 0 h_eq_hyp_2556) (h_step_hyp_24064 1 h_lt_hyp_516)
  have h_step_hyp_47926 : ∀ (u : Valuation F Γ) (δ : F → F), u (c 1) < norm_le_lem u c → u (c 3) = norm_le_lem u c →
      artinGaloisDef_1026 D u δ (coreArithmeticDef_182 1 c) = coreArithmeticDef_1270 D δ (coreArithmeticDef_182 1 c) ∧
        artinGaloisDef_1026 D u δ (coreArithmeticDef_182 3 c) = coreArithmeticDef_394 D δ (coreArithmeticDef_182 3 c) := by
    intro u δ h1 h3
    constructor
    · unfold artinGaloisDef_1026
      rw [if_neg (by rw [artin_galois_eq_lem_6190, show coreArithmeticDef_182 1 c 0 = c 1 by simp [coreArithmeticDef_182]]; exact h1.ne),
        if_pos (by rw [artin_galois_eq_lem_6190, show coreArithmeticDef_182 1 c 2 = c 3 by simp [coreArithmeticDef_182]]; exact h3)]
    · unfold artinGaloisDef_1026
      rw [if_pos (by rw [artin_galois_eq_lem_6190, show coreArithmeticDef_182 3 c 0 = c 3 by simp [coreArithmeticDef_182]]; exact h3)]
  have h_lt_hyp_1542 := fun δ => h_step_hyp_47926 S.polynomial_rings_lt_lem_158 δ h_lt_hyp_516 h_step_hyp_592.2
  have h_eq_hyp_5690 := fun δ => h_step_hyp_47926 (S.w d) δ (h_step_hyp_24064 1 h_lt_hyp_516) h_step_hyp_1866.2
  have hY : S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2) <
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 c)) * norm_le_lem S.polynomial_rings_lt_lem_158 c := by
    have h1 := artin_galois_eq_lem_4430 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 c)
    rw [artin_galois_eq_lem_6190] at h1
    rw [mul_comm (S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 c))), ← h1, ← core_arithmetic_exists_lem_758, ← abs_exists_lem_488]
    refine lt_of_le_of_lt ?_ h_eq_hyp_6070
    gcongr
    by_contra hX
    apply h_le_hyp_13234
    rw [← h_step_hyp_10492]
    exact le_trans hB.2.2.1 (pow_le_pow_left₀ zero_le' (not_le.mp hX).le 2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := fun g => by
    have h := hφ g
    rwa [Nat.cast_ofNat] at h
  have matrix_linear_mem_of_ideal_lem_42 := artin_galois_prop_lem_384 D S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ c
    (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3) hφ'
    (by calc S.polynomial_rings_lt_lem_158 (c 0) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 2)
          ≤ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2) := by gcongr; exact matrix_linear_eq_lem_8968 1 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by calc S.polynomial_rings_lt_lem_158 (c 1) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 2)
          ≤ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2) := by gcongr; exact matrix_linear_eq_lem_8968 0 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by calc S.polynomial_rings_lt_lem_158 (c 2) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 0)
          ≤ norm_le_lem S.polynomial_rings_lt_lem_158 c * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2) := by gcongr; exact h_le_hyp_2026 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  rcases hk with rfl | rfl
  ·
    rw [(h_lt_hyp_1542 S.δ0).1] at hY ⊢
    rw [(h_eq_hyp_5690 S.δ0).1, (h_eq_hyp_5690 (S.δ d)).1]
    unfold coreArithmeticDef_1270 at hY ⊢
    have polynomial_rings_eq_lem_496 : coreArithmeticDef_182 1 c 0 = c 1 := by simp [coreArithmeticDef_182]
    have hb2 : coreArithmeticDef_182 1 c 2 = c 3 := by simp [coreArithmeticDef_182]
    have hB0 : coreArithmeticDef_182 1 c 2 ^ 14 ≠ 0 := pow_ne_zero _ (by rw [hb2]; exact coeff_ne_zero_of_val_lem 3)
    have hP : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 1 c) 1 3 * (coreArithmeticDef_182 1 c 2 ^ 8 * coreArithmeticDef_182 1 c 3 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 1 c) 0 1 +
        artinGaloisDef_44 (coreArithmeticDef_182 1 c) * coreArithmeticDef_182 1 c 0 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 1 c) 1 3)) ≤
        tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 13 := by
      have e : mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 1 c) 1 3 * (coreArithmeticDef_182 1 c 2 ^ 8 * coreArithmeticDef_182 1 c 3 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 1 c) 0 1 +
          artinGaloisDef_44 (coreArithmeticDef_182 1 c) * coreArithmeticDef_182 1 c 0 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 1 c) 1 3) =
          mvpoly_poly_coeff_ne_zero_lem D c 0 2 * (c 3 ^ 8 * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 2) := by
        simp [coreArithmeticDef_182, mvpoly_poly_coeff_ne_zero_lem, artinGaloisDef_44]
      rw [e, map_mul]
      have hbe : S.polynomial_rings_lt_lem_158 (c 1 ^ 8 - c 0 ^ 8) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 8 := by
        refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_pow] <;>
          exact pow_le_pow_left₀ zero_le' (h_le_hyp_2026 _) 8
      have hs : S.polynomial_rings_lt_lem_158 (c 3 ^ 8 * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 2) ≤
          IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 11 := by
        refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
        · rw [map_mul, map_mul, map_pow]
          calc S.polynomial_rings_lt_lem_158 (c 3) ^ 8 * S.polynomial_rings_lt_lem_158 (c 2) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 0)
              ≤ norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 8 * norm_le_lem S.polynomial_rings_lt_lem_158 c * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2) := by
                gcongr
                · exact h_le_hyp_2026 3
                · exact h_le_hyp_2026 2
            _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        · rw [map_mul, map_mul]
          calc S.polynomial_rings_lt_lem_158 (c 1 ^ 8 - c 0 ^ 8) * S.polynomial_rings_lt_lem_158 (c 1) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 2)
              ≤ norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 8 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c) * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2) := by
                gcongr
                exact matrix_linear_eq_lem_8968 0 2
            _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      calc S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 2) *
            S.polynomial_rings_lt_lem_158 (c 3 ^ 8 * c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * mvpoly_poly_coeff_ne_zero_lem D c 0 2)
          ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 11) := by
            gcongr
            exact matrix_linear_eq_lem_8968 0 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hm := (artin_galois_eq_lem_7772 D S.δ0 c).1
    have h_finrank_le_hyp_74 := (artin_galois_eq_lem_7772 D (S.δ d) c).1
    have ht : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 1 c) 2 - polynomial_rings_eq_lem D (S.δ d) (coreArithmeticDef_182 1 c) 2) ≤
        S.polynomial_rings_lt_lem_158 2 ^ 3 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3) := by
      rw [hm, h_finrank_le_hyp_74]; exact matrix_linear_mem_of_ideal_lem_42
    obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := artin_galois_le_lem_1914 (S.polynomial_rings_lt_lem_158 2) (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c) (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) (norm_le_lem S.polynomial_rings_lt_lem_158 c)
      (S.polynomial_rings_lt_lem_158 (c 1)) _ _ core_arithmetic_exists_lem_718 hc1 (h_le_hyp_2026 1) ht hP
    refine artin_galois_lt_lem_940 S.polynomial_rings_lt_lem_158 _ _ _ _ _ (norm_le_lem S.polynomial_rings_lt_lem_158 c) _ hB0 hY ?_ ?_
    · rw [map_pow, map_pow, polynomial_rings_eq_lem_496, hb2, h_step_hyp_592.2]; exact core_arithmetic_le_lem_4728
    · rw [map_pow, map_pow, polynomial_rings_eq_lem_496, hb2, h_step_hyp_592.2]; exact core_arithmetic_le_lem_2850
  ·
    rw [(h_lt_hyp_1542 S.δ0).2] at hY ⊢
    rw [(h_eq_hyp_5690 S.δ0).2, (h_eq_hyp_5690 (S.δ d)).2]
    unfold coreArithmeticDef_394 at hY ⊢
    have polynomial_rings_eq_lem_496 : coreArithmeticDef_182 3 c 0 = c 3 := by simp [coreArithmeticDef_182]
    have hB0 : coreArithmeticDef_182 3 c 0 ^ 7 ≠ 0 := pow_ne_zero _ (by rw [polynomial_rings_eq_lem_496]; exact coeff_ne_zero_of_val_lem 3)
    have hP : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 3 c 1 * coreArithmeticDef_182 3 c 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 3 c) 1 3 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 3 c) 2 3) ≤
        (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2 * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 6 := by
      have e : coreArithmeticDef_182 3 c 1 * coreArithmeticDef_182 3 c 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 3 c) 1 3 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 3 c) 2 3 =
          c 2 * c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 0 * mvpoly_poly_coeff_ne_zero_lem D c 1 0 := by
        simp [coreArithmeticDef_182, mvpoly_poly_coeff_ne_zero_lem]
      rw [e, map_mul, map_mul, map_mul]
      calc S.polynomial_rings_lt_lem_158 (c 2) * S.polynomial_rings_lt_lem_158 (c 1) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 2 0) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 0)
          ≤ norm_le_lem S.polynomial_rings_lt_lem_158 c * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c) * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2) *
            (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2) := by
            gcongr
            · exact h_le_hyp_2026 2
            · exact matrix_linear_eq_lem_8968 2 0
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hm := (artin_galois_eq_lem_7772 D S.δ0 c).2
    have h_finrank_le_hyp_74 := (artin_galois_eq_lem_7772 D (S.δ d) c).2
    have ht : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 3 c) 0 - polynomial_rings_eq_lem D (S.δ d) (coreArithmeticDef_182 3 c) 0) ≤
        S.polynomial_rings_lt_lem_158 2 ^ 3 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 3) := by
      rw [hm, h_finrank_le_hyp_74]; exact matrix_linear_mem_of_ideal_lem_42
    obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := artin_galois_le_lem_1940 (S.polynomial_rings_lt_lem_158 2) (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c) (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) (norm_le_lem S.polynomial_rings_lt_lem_158 c)
      _ _ core_arithmetic_exists_lem_718 ht hP
    refine artin_galois_lt_lem_532 S.polynomial_rings_lt_lem_158 _ _ _ _ (norm_le_lem S.polynomial_rings_lt_lem_158 c) _ hB0 hY ?_ ?_
    · rw [map_pow, polynomial_rings_eq_lem_496, h_step_hyp_592.2]; exact core_arithmetic_le_lem_4728
    · rw [map_pow, polynomial_rings_eq_lem_496, h_step_hyp_592.2]; exact core_arithmetic_le_lem_2850

end ArtinGaloisNs2152

theorem artin_galois_prop_lem_454 (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (hB : ConvexMeasureNs48 S a (algebraMap K F z) X)
    (h_eq_hyp_6070 : S.polynomial_rings_lt_lem_158 2 * X < matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_le_hyp_13234 : ¬ IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≤
      (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (abs_exists_lem_488 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) = coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ k = matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * norm_le_lem (S.w d) a ^ k ≤ max (matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.polynomial_rings_lt_lem_158 2 * X) := by
  exact artin_galois_prop_lem_804 hC hT K F D S a z X hz hs q hq h_le_hyp_13234 abs_exists_lem_488 fun linear_recurrence_eq_lem_476 core_arithmetic_exists_lem_758 d => by
    by_cases hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1
    · refine artin_galois_lt_lem_538 S _ d (ArtinGaloisNs2152.artin_galois_prop_lem_1218 hR hC hT K F D S a z X hz
        hs hB h_eq_hyp_6070 hmax q hq h_le_hyp_13234 abs_exists_lem_488 linear_recurrence_eq_lem_476 core_arithmetic_exists_lem_758 d hem) ?_
      by_cases hk : linear_recurrence_eq_lem_476 = 0 ∨ linear_recurrence_eq_lem_476 = 2
      · exact ArtinGaloisNs2152.artin_galois_prop_lem_1648 hR hC hT K F D S a z X hz hs hB h_eq_hyp_6070 hmax q hq h_le_hyp_13234 abs_exists_lem_488
          linear_recurrence_eq_lem_476 core_arithmetic_exists_lem_758 d hem hk
      · have key : ∀ k : Fin 4, ¬ (k = 0 ∨ k = 2) → k = 1 ∨ k = 3 := by decide
        exact ArtinGaloisNs2152.artin_galois_prop_lem_1780 hR hC hT K F D S a z X hz hs hB            h_eq_hyp_6070 hmax q hq h_le_hyp_13234 abs_exists_lem_488
          linear_recurrence_eq_lem_476 core_arithmetic_exists_lem_758 d hem (key linear_recurrence_eq_lem_476 hk)
    · exact artin_galois_lt_lem_538 S _ d (ArtinGaloisNs2152.artin_galois_prop_lem_2252 hR hC hT K F D S a z X hz
        hs hB h_eq_hyp_6070 hmax q hq h_le_hyp_13234 abs_exists_lem_488 linear_recurrence_eq_lem_476 core_arithmetic_exists_lem_758 d hem) (ArtinGaloisNs2152.artin_galois_prop_lem_120 hR hC hT K F D S
        a z X hz hs hB h_eq_hyp_6070 hmax q hq h_le_hyp_13234 abs_exists_lem_488 linear_recurrence_eq_lem_476 core_arithmetic_exists_lem_758 d hem)

def artinGaloisDef_714 (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.2 then ![![2, 3, 0, 1], ![1, 3, 0, 2], ![2, 1, 0, 3]] q.1
  else ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]] q.1

def artinGaloisDef_1384 {F : Type} [Field F] (ζ : F) (q : Fin 3 × Bool) (i : Fin 4) : F :=
  if q.1 = 2 ∧ (i = 1 ∨ i = 3) then ζ else 1

theorem artin_galois_eq_lem_356 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (i : Fin 4) : complex_analytic_eq_lem_4 a ζ q i = artinGaloisDef_1384 ζ q i * a (artinGaloisDef_714 q i) := by
  obtain ⟨j, s⟩ := q
  fin_cases j <;> cases s <;> fin_cases i <;>
    simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, artinGaloisDef_1384, artinGaloisDef_714]

theorem artin_galois_eq_lem_3418 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : v ζ = 1) (q : Fin 3 × Bool) (i : Fin 4) :
    v (complex_analytic_eq_lem_4 a ζ q i) = v (a (artinGaloisDef_714 q i)) := by
  rw [artin_galois_eq_lem_356, map_mul]; unfold artinGaloisDef_1384; split_ifs <;> simp [hζ]

theorem artin_galois_eq_lem_9936 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (q : Fin 3 × Bool) (i j : Fin 4) :
    mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a ζ q) i j = artinGaloisDef_1384 ζ q i * artinGaloisDef_1384 ζ q j *
        mvpoly_poly_coeff_ne_zero_lem D a (artinGaloisDef_714 q i) (artinGaloisDef_714 q j) := by
  have hu : ∀ k, D (artinGaloisDef_1384 ζ q k) = 0 := by
    intro k; unfold artinGaloisDef_1384; split_ifs
    · exact hD
    · simp
  simp only [mvpoly_poly_coeff_ne_zero_lem, artin_galois_eq_lem_356, Derivation.leibniz, hu, smul_eq_mul]; ring

theorem artin_galois_eq_lem_10128 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (core_arithmetic_eq_lem_15176 : v ζ = 1)
    (q : Fin 3 × Bool) (i j : Fin 4) : v (mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a ζ q) i j) =
      v (mvpoly_poly_coeff_ne_zero_lem D a (artinGaloisDef_714 q i) (artinGaloisDef_714 q j)) := by
  rw [artin_galois_eq_lem_9936 D a ζ hD, map_mul, map_mul]; unfold artinGaloisDef_1384; split_ifs <;> simp [core_arithmetic_eq_lem_15176]

theorem artin_galois_eq_lem_5452 (f : Fin 4 → Γ) (N : Γ) (q q' : Fin 3 × Bool)
    (h0 : f (artinGaloisDef_714 q 0) < N) (h1 : f (artinGaloisDef_714 q 1) < N)
    (e0 : f (artinGaloisDef_714 q' 0) = N) (e1 : f (artinGaloisDef_714 q' 1) = N)
    (h_sum_mem_hyp_66 : f (artinGaloisDef_714 q' 2) = N ∨ f (artinGaloisDef_714 q' 3) = N) : q' = q := by
  obtain ⟨i, s⟩ := q
  obtain ⟨j, t⟩ := q'
  fin_cases i <;> fin_cases j <;> cases s <;> cases t <;>
    simp [artinGaloisDef_714] at h0 h1 e0 e1 h_sum_mem_hyp_66 ⊢ <;> rcases h_sum_mem_hyp_66 with e | e <;> simp_all

theorem artin_galois_eq_lem_8694 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hm : max (v (c 0)) (v (c 1)) < norm_le_lem v c) :
    v (c 2) = norm_le_lem v c ∧ v (c 3) = norm_le_lem v c := by
  have hs : norm_le_lem v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := artin_galois_lt_lem_378
  have h23 : max (v (c 2)) (v (c 3)) = norm_le_lem v c := by
    rcases le_total (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) with h | h
    · rw [hs, max_eq_right h]
    · rw [hs, max_eq_left h] at hm; exact absurd hm (lt_irrefl _)
  have hd : v (c 3 ^ 8 - c 2 ^ 8) < norm_le_lem v c ^ 8 := by
    have : c 3 ^ 8 - c 2 ^ 8 = c 1 ^ 8 - c 0 ^ 8 := by linear_combination heq
    rw [this]
    apply Valuation.map_sub_lt
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hm) zero_le' (by norm_num)
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hm) zero_le' (by norm_num)
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with h | h | h
  · exfalso
    have h3 : v (c 3) = norm_le_lem v c := by rw [← h23, max_eq_right h.le]
    have h_dvd_hyp_98 : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left v h_dvd_hyp_98, map_pow, h3] at hd
    exact lt_irrefl _ hd
  · exact ⟨by rw [← h23, ← h, max_self], by rw [← h23, h, max_self]⟩
  · exfalso
    have h2 : v (c 2) = norm_le_lem v c := by rw [← h23, max_eq_left h.le]
    have h_dvd_hyp_98 : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right v h_dvd_hyp_98, map_pow, h2] at hd
    exact lt_irrefl _ hd

theorem artin_galois_lt_lem_858 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : c 0 ≠ 0) : 0 < norm_le_lem v c :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hc))
    (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 0))

theorem artin_galois_le_lem_3476 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    max (v (c 0)) (v (c 1)) ≤ norm_le_lem v c :=
  max_le (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 1))

theorem artin_galois_iff_lem_112 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : 0 < norm_le_lem v c) : IsCoreArithmeticEqPred v c < 1 ↔ max (v (c 0)) (v (c 1)) < norm_le_lem v c := by
  unfold IsCoreArithmeticEqPred; rw [div_lt_iff₀ hc, one_mul]

theorem artin_galois_eq_lem_8748 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hz : ζ ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (q q' : Fin 3 × Bool) (hq : IsCoreArithmeticEqPred v (complex_analytic_eq_lem_4 a ζ q) < 1) (hr : CombinatoricsGraphNs72 D v δ (complex_analytic_eq_lem_4 a ζ q')) :
    q' = q := by
  have core_arithmetic_eq_lem_15176 : v ζ = 1 := artin_galois_eq_lem_9542 v hz
  have hN : ∀ q, norm_le_lem v (complex_analytic_eq_lem_4 a ζ q) = norm_le_lem v a := artin_galois_eq_lem_6098 v a core_arithmetic_eq_lem_15176
  have hpos : 0 < norm_le_lem v a := artin_galois_lt_lem_858 v a (hs.ne 0)
  unfold CombinatoricsGraphNs72 at hr
  split_ifs at hr with h
  · exact artin_galois_eq_lem_9204 D v a _ hz hs q' q h hq
  · obtain ⟨he, hb, -, -⟩ := hr
    have norm_le_lem_540 := (artin_galois_iff_lem_112 v _ (by rw [hN]; exact hpos)).mp hq
    rw [hN] at norm_le_lem_540
    set c := complex_analytic_eq_lem_4 a ζ q' with hc
    have hm : max (v (c 0)) (v (c 1)) = norm_le_lem v a := by
      rw [artin_galois_iff_lem_112 v c (by rw [hN]; exact hpos), hN] at h
      exact le_antisymm (by rw [← hN q']; exact artin_galois_le_lem_3476 v c) (not_lt.mp h)
    have matrix_linear_le_lem_662 : v (c 0) = v (c 1) := by
      by_contra coeff_ne_zero_of_val_lem
      unfold absDef at hb
      rw [div_lt_iff₀ (pow_pos (by rw [hN]; exact hpos) 8), one_mul, hN] at hb
      rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hl | hl
      · have h_dvd_hyp_98 : v (c 0 ^ 8) < v (c 1 ^ 8) := by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)
        rw [artinGaloisDef_44, Valuation.map_sub_eq_of_lt_right v h_dvd_hyp_98, map_pow, ← hm, max_eq_right hl.le] at hb
        exact lt_irrefl _ hb
      · have h_dvd_hyp_98 : v (c 1 ^ 8) < v (c 0 ^ 8) := by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)
        rw [artinGaloisDef_44, Valuation.map_sub_eq_of_lt_left v h_dvd_hyp_98, map_pow, ← hm, max_eq_left hl.le] at hb
        exact lt_irrefl _ hb
    have h_step_hyp_62530 : norm_le_lem v (core_arithmetic_prop_lem_170 c) = norm_le_lem v c := by simpa [coreArithmeticDef_182] using artin_galois_eq_lem_6190 v c 2
    have matrix_linear_eq_zero_lem_1192 : max (v (c 2)) (v (c 3)) = norm_le_lem v a := by
      unfold IsCoreArithmeticEqPred at he
      rw [div_eq_one_iff_eq (ne_of_gt (by rw [h_step_hyp_62530, hN]; exact hpos)), h_step_hyp_62530, hN] at he
      simpa [core_arithmetic_prop_lem_170] using he
    have e0 : v (c 0) = norm_le_lem v a := by rw [← hm, ← matrix_linear_le_lem_662, max_self]
    have e1 : v (c 1) = norm_le_lem v a := by rw [← matrix_linear_le_lem_662]; exact e0
    refine artin_galois_eq_lem_5452 (fun i => v (a i)) (norm_le_lem v a) q q' ?_ ?_ ?_ ?_ ?_
    · show v (a _) < _
      rw [← artin_galois_eq_lem_3418 v a core_arithmetic_eq_lem_15176]; exact lt_of_le_of_lt (le_max_left _ _) norm_le_lem_540
    · show v (a _) < _
      rw [← artin_galois_eq_lem_3418 v a core_arithmetic_eq_lem_15176]; exact lt_of_le_of_lt (le_max_right _ _) norm_le_lem_540
    · show v (a _) = _
      rw [← artin_galois_eq_lem_3418 v a core_arithmetic_eq_lem_15176]; exact e0
    · show v (a _) = _
      rw [← artin_galois_eq_lem_3418 v a core_arithmetic_eq_lem_15176]; exact e1
    · show v (a _) = _ ∨ v (a _) = _
      rw [← artin_galois_eq_lem_3418 v a core_arithmetic_eq_lem_15176, ← artin_galois_eq_lem_3418 v a core_arithmetic_eq_lem_15176]
      rcases max_choice (v (c 2)) (v (c 3)) with h' | h'
      · left; rw [← h']; exact matrix_linear_eq_zero_lem_1192
      · right; rw [← h']; exact matrix_linear_eq_zero_lem_1192

theorem artin_galois_ne_zero_lem_494 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : matrixLinearDef_900 x ≤ matrixLinearDef_900 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem artin_galois_eq_lem_6540 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem artin_galois_eq_lem_2736 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b f : Fin 4 → F) : mvpolyPolyMvpolyDef D b f 0 = f 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 - f 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 + f 3 * mvpoly_poly_coeff_ne_zero_lem D b 1 2 := by
  simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, mvpoly_poly_coeff_ne_zero_lem]; ring

theorem artin_galois_eq_lem_7412 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b f : Fin 4 → F) : mvpolyPolyMvpolyDef D b f 2 = f 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 - f 1 * mvpoly_poly_coeff_ne_zero_lem D b 0 3 + f 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 := by
  simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, mvpoly_poly_coeff_ne_zero_lem, Fin.succAbove]; ring

theorem artin_galois_eq_lem_4106 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (b : Fin 4 → F) : polynomial_rings_eq_lem D δ' b 0 - polynomial_rings_eq_lem D δ b 0 =
      4 * ((δ' (b 1) - δ (b 1) - φ * D (b 1)) * mvpoly_poly_coeff_ne_zero_lem D b 2 3 -
        (δ' (b 2) - δ (b 2) - φ * D (b 2)) * mvpoly_poly_coeff_ne_zero_lem D b 1 3 +
          (δ' (b 3) - δ (b 3) - φ * D (b 3)) * mvpoly_poly_coeff_ne_zero_lem D b 1 2) := by
  simp only [polynomial_rings_eq_lem, artin_galois_eq_lem_2736, Function.comp]; unfold mvpoly_poly_coeff_ne_zero_lem; ring

theorem artin_galois_eq_lem_5772 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (b : Fin 4 → F) : polynomial_rings_eq_lem D δ' b 2 - polynomial_rings_eq_lem D δ b 2 =
      4 * ((δ' (b 0) - δ (b 0) - φ * D (b 0)) * mvpoly_poly_coeff_ne_zero_lem D b 1 3 -
        (δ' (b 1) - δ (b 1) - φ * D (b 1)) * mvpoly_poly_coeff_ne_zero_lem D b 0 3 +
          (δ' (b 3) - δ (b 3) - φ * D (b 3)) * mvpoly_poly_coeff_ne_zero_lem D b 0 1) := by
  simp only [polynomial_rings_eq_lem, artin_galois_eq_lem_7412, Function.comp]; unfold mvpoly_poly_coeff_ne_zero_lem; ring

theorem artin_galois_le_lem_952 {F : Type} [Field F] (v : Valuation F Γ) (x y z : F) (B : Γ)
    (hx : v x ≤ B) (hy : v y ≤ B) (hz : v z ≤ B) : v (4 * (x - y + z)) ≤ v 4 * B := by
  rw [map_mul]; exact mul_le_mul_right (Valuation.map_add_le v (Valuation.map_sub_le v hx hy) hz) _

theorem artin_galois_le_lem_786 {F : Type} [Field F] (v : Valuation F Γ) (e b p : F) (B : Γ)
    (he : v e ≤ v 2 * v b) (hb : v b * v p ≤ B) : v (e * p) ≤ v 2 * B := by
  rw [map_mul]
  calc v e * v p ≤ v 2 * v b * v p := mul_le_mul_left he _
    _ = v 2 * (v b * v p) := mul_assoc _ _ _
    _ ≤ v 2 * B := mul_le_mul_right hb _

theorem artin_galois_lt_lem_478 {F : Type} [Field F] (v : Valuation F Γ) (p m m' r : F) (t : Γ)
    (h2 : v 2 < 1) (ht : v (m' - m) ≤ t) (ha : v p * t ^ 2 < v (p * m ^ 2 + r))
    (hb : v 2 * v r < v (p * m ^ 2 + r)) :
    v ((p * m' ^ 2 + r) - (p * m ^ 2 + r)) < v (p * m ^ 2 + r) := by
  have hG : 0 < v (p * m ^ 2 + r) := lt_of_le_of_lt zero_le' hb
  have hk : (p * m' ^ 2 + r) - (p * m ^ 2 + r) = p * (m' - m) * ((m' - m) + 2 * m) := by ring
  rw [hk, map_mul, map_mul]
  rcases le_total (v (2 * m)) (v (m' - m)) with h | h
  · have h1 : v ((m' - m) + 2 * m) ≤ t := le_trans (Valuation.map_add_le v le_rfl h) ht
    calc v p * v (m' - m) * v ((m' - m) + 2 * m) ≤ v p * t * t :=
          mul_le_mul' (mul_le_mul_right ht _) h1
      _ = v p * t ^ 2 := by rw [mul_assoc, ← pow_two]
      _ < _ := ha
  · have h1 : v ((m' - m) + 2 * m) ≤ v (2 * m) := Valuation.map_add_le v h le_rfl
    have matrix_linear_eq_lem_7668 : v (p * m ^ 2) ≤ max (v (p * m ^ 2 + r)) (v r) := by
      have := Valuation.map_sub v (p * m ^ 2 + r) r
      rwa [add_sub_cancel_right] at this
    have h_step_hyp_13280 : v 2 * (v 2 * max (v (p * m ^ 2 + r)) (v r)) < v (p * m ^ 2 + r) := by
      rcases le_total (v (p * m ^ 2 + r)) (v r) with h' | h'
      · rw [max_eq_right h']
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) hb
      · rw [max_eq_left h']
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) (mul_lt_of_lt_one_left hG h2)
    calc v p * v (m' - m) * v ((m' - m) + 2 * m) ≤ v p * v (2 * m) * v (2 * m) :=
          mul_le_mul' (mul_le_mul_right h _) h1
      _ = v 2 * (v 2 * v (p * m ^ 2)) := by simp only [map_mul, map_pow, pow_two]; ac_rfl
      _ ≤ v 2 * (v 2 * max (v (p * m ^ 2 + r)) (v r)) :=
          mul_le_mul_right (mul_le_mul_right matrix_linear_eq_lem_7668 _) _
      _ < _ := h_step_hyp_13280

def artinGaloisDef_1454 (k : Fin 4) : Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] k

theorem artin_galois_eq_lem_7190 {F : Type} [Field F] (c : Fin 4 → F) (k i : Fin 4) :
    coreArithmeticDef_182 k c i = c (artinGaloisDef_1454 k i) := by
  fin_cases k <;> fin_cases i <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170, artinGaloisDef_1454]

theorem artin_galois_eq_lem_4998 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (k i j : Fin 4) :
    mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k c) i j = mvpoly_poly_coeff_ne_zero_lem D c (artinGaloisDef_1454 k i) (artinGaloisDef_1454 k j) := by
  simp only [mvpoly_poly_coeff_ne_zero_lem, artin_galois_eq_lem_7190]

theorem artin_galois_prop_lem_688 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (N s T X : Γ) (h2 : v 2 < 1)
    (hc : ∀ i, v (δ' (b i) - δ (b i) - φ * D (b i)) ≤ v 2 * v (b i))
    (h0 : v (b 0) ≤ s) (h1 : v (b 1) ≤ s) (hb2 : v (b 2) = N) (h_mem_hyp_4052 : v (b 3) = N)
    (hsN : s ≤ N) (hT : ∀ i j, v (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ T) (hP : N * v (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ s * T)
    (hX1 : (s * T) ^ 2 ≤ X * N ^ 6) (hX2 : v (mvpoly_poly_coeff_ne_zero_lem D b 0 1) * T ≤ X * N ^ 4)
    (hg : v 2 * X < v (coreArithmeticDef_1270 D δ b) * N) : v (coreArithmeticDef_1270 D δ' b - coreArithmeticDef_1270 D δ b) < v (coreArithmeticDef_1270 D δ b) := by
  have hN : 0 < N := by
    rcases (zero_le' : 0 ≤ N).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hg; exact absurd hg (not_lt.mpr zero_le')
  have h_val_hyp_28 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  set m := polynomial_rings_eq_lem D δ b 2
  set m' := polynomial_rings_eq_lem D δ' b 2
  set R := mvpoly_poly_coeff_ne_zero_lem D b 1 3 * (b 2 ^ 8 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 + artinGaloisDef_44 b * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 3)
  have e : coreArithmeticDef_1270 D δ b = (b 0 ^ 7 * m ^ 2 + R) / b 2 ^ 14 := rfl
  have e' : coreArithmeticDef_1270 D δ' b = (b 0 ^ 7 * m' ^ 2 + R) / b 2 ^ 14 := rfl
  have hd : coreArithmeticDef_1270 D δ' b - coreArithmeticDef_1270 D δ b =
      ((b 0 ^ 7 * m' ^ 2 + R) - (b 0 ^ 7 * m ^ 2 + R)) / b 2 ^ 14 := by rw [e, e', div_sub_div_same]
  have h_step_hyp_24764 : v (b 2 ^ 14) = N ^ 14 := by rw [map_pow, hb2]
  have hG : v (b 0 ^ 7 * m ^ 2 + R) = v (coreArithmeticDef_1270 D δ b) * N ^ 14 := by
    rw [e, map_div₀, h_step_hyp_24764, div_mul_cancel₀ _ (pow_pos hN 14).ne']
  have ht : v (m' - m) ≤ v 4 * (v 2 * (s * T)) := by
    rw [artin_galois_eq_lem_5772]
    apply artin_galois_le_lem_952
    · exact artin_galois_le_lem_786 v _ _ _ _ (hc 0) (mul_le_mul' h0 (hT 1 3))
    · exact artin_galois_le_lem_786 v _ _ _ _ (hc 1) (mul_le_mul' h1 (hT 0 3))
    · exact artin_galois_le_lem_786 v _ _ _ _ (hc 3) (by rw [h_mem_hyp_4052]; exact hP)
  have hlt : v 2 * X * N ^ 13 < v (b 0 ^ 7 * m ^ 2 + R) := by
    rw [hG]
    calc v 2 * X * N ^ 13 < v (coreArithmeticDef_1270 D δ b) * N * N ^ 13 :=
          mul_lt_mul_of_pos_right hg (pow_pos hN 13)
      _ = v (coreArithmeticDef_1270 D δ b) * N ^ 14 := by rw [mul_assoc, ← pow_succ']
  have ha : v (b 0 ^ 7) * (v 4 * (v 2 * (s * T))) ^ 2 < v (b 0 ^ 7 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    calc v (b 0 ^ 7) * (v 4 * (v 2 * (s * T))) ^ 2 = v (b 0) ^ 7 * v 2 ^ 6 * (s * T) ^ 2 := by
          rw [map_pow, h_val_hyp_28]; simp only [mul_pow, ← pow_mul, ← mul_assoc]
          rw [mul_assoc (v (b 0) ^ 7) (v 2 ^ 4), ← pow_add]
      _ ≤ N ^ 7 * v 2 * (X * N ^ 6) :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left₀ zero_le' (h0.trans hsN) 7)
            (pow_le_of_le_one zero_le' h2.le (by norm_num))) hX1
      _ = v 2 * X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : v R ≤ X * N ^ 13 := by
    have hR' : R = mvpoly_poly_coeff_ne_zero_lem D b 1 3 * (b 2 ^ 8 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1) +
        mvpoly_poly_coeff_ne_zero_lem D b 1 3 * (artinGaloisDef_44 b * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 3) := by rw [← mul_add]
    rw [hR']
    apply Valuation.map_add_le
    · rw [map_mul, map_mul, map_mul, map_pow, hb2, h_mem_hyp_4052]
      calc v (mvpoly_poly_coeff_ne_zero_lem D b 1 3) * (N ^ 8 * N * v (mvpoly_poly_coeff_ne_zero_lem D b 0 1))
          = N ^ 9 * (v (mvpoly_poly_coeff_ne_zero_lem D b 0 1) * v (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 9 * (X * N ^ 4) := mul_le_mul_right (le_trans
            (mul_le_mul_right (hT 1 3) _) hX2) _
        _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have hbe : v (artinGaloisDef_44 b) ≤ s ^ 8 := by
        unfold artinGaloisDef_44
        apply Valuation.map_sub_le <;> rw [map_pow]
        · exact pow_le_pow_left₀ zero_le' h0 8
        · exact pow_le_pow_left₀ zero_le' h1 8
      rw [map_mul, map_mul, map_mul]
      calc v (mvpoly_poly_coeff_ne_zero_lem D b 1 3) * (v (artinGaloisDef_44 b) * v (b 0) * v (mvpoly_poly_coeff_ne_zero_lem D b 1 3))
          ≤ T * (s ^ 8 * s * T) :=
            mul_le_mul' (hT 1 3) (mul_le_mul' (mul_le_mul' hbe h0) (hT 1 3))
        _ = s ^ 7 * (s * T) ^ 2 := by simp only [pow_succ, pow_zero, one_mul, mul_pow]; ac_rfl
        _ ≤ N ^ 7 * (X * N ^ 6) := mul_le_mul' (pow_le_pow_left₀ zero_le' hsN 7) hX1
        _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : v 2 * v R < v (b 0 ^ 7 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    rw [mul_assoc]; exact mul_le_mul_right hR _
  have hc' := artin_galois_lt_lem_478 v (b 0 ^ 7) m m' R _ h2 ht ha hb
  rw [hd, map_div₀, h_step_hyp_24764, e, map_div₀, h_step_hyp_24764]
  exact (div_lt_div_iff_of_pos_right (pow_pos hN 14)).mpr hc'

theorem artin_galois_prop_lem_732 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (N s T X : Γ) (h2 : v 2 < 1)
    (hc : ∀ i, v (δ' (b i) - δ (b i) - φ * D (b i)) ≤ v 2 * v (b i))
    (polynomial_rings_eq_lem_496 : v (b 0) = N) (hb1 : v (b 1) = N) (h2s : v (b 2) ≤ s) (h3 : v (b 3) ≤ s)
    (hsN : s ≤ N) (hT : ∀ i j, v (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ T) (hP : N * v (mvpoly_poly_coeff_ne_zero_lem D b 2 3) ≤ s * T)
    (hX1 : (s * T) ^ 2 ≤ X * N ^ 6) (hX2 : v (mvpoly_poly_coeff_ne_zero_lem D b 2 3) * T ≤ X * N ^ 4)
    (hg : v 2 * X < v (coreArithmeticDef_394 D δ b) * N) : v (coreArithmeticDef_394 D δ' b - coreArithmeticDef_394 D δ b) < v (coreArithmeticDef_394 D δ b) := by
  have hN : 0 < N := by
    rcases (zero_le' : 0 ≤ N).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hg; exact absurd hg (not_lt.mpr zero_le')
  have h_val_hyp_28 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  set m := polynomial_rings_eq_lem D δ b 0
  set m' := polynomial_rings_eq_lem D δ' b 0
  set R := b 1 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 * mvpoly_poly_coeff_ne_zero_lem D b 2 3
  have e : coreArithmeticDef_394 D δ b = (1 * m ^ 2 + R) / b 0 ^ 7 := by rw [one_mul]; rfl
  have e' : coreArithmeticDef_394 D δ' b = (1 * m' ^ 2 + R) / b 0 ^ 7 := by rw [one_mul]; rfl
  have hd : coreArithmeticDef_394 D δ' b - coreArithmeticDef_394 D δ b = ((1 * m' ^ 2 + R) - (1 * m ^ 2 + R)) / b 0 ^ 7 := by
    rw [e, e', div_sub_div_same]
  have val_fld_5110 : v (b 0 ^ 7) = N ^ 7 := by rw [map_pow, polynomial_rings_eq_lem_496]
  have hG : v (1 * m ^ 2 + R) = v (coreArithmeticDef_394 D δ b) * N ^ 7 := by
    rw [e, map_div₀, val_fld_5110, div_mul_cancel₀ _ (pow_pos hN 7).ne']
  have ht : v (m' - m) ≤ v 4 * (v 2 * (s * T)) := by
    rw [artin_galois_eq_lem_4106]
    apply artin_galois_le_lem_952
    · exact artin_galois_le_lem_786 v _ _ _ _ (hc 1) (by rw [hb1]; exact hP)
    · exact artin_galois_le_lem_786 v _ _ _ _ (hc 2) (mul_le_mul' h2s (hT 1 3))
    · exact artin_galois_le_lem_786 v _ _ _ _ (hc 3) (mul_le_mul' h3 (hT 1 2))
  have hlt : v 2 * X * N ^ 6 < v (1 * m ^ 2 + R) := by
    rw [hG]
    calc v 2 * X * N ^ 6 < v (coreArithmeticDef_394 D δ b) * N * N ^ 6 :=
          mul_lt_mul_of_pos_right hg (pow_pos hN 6)
      _ = v (coreArithmeticDef_394 D δ b) * N ^ 7 := by rw [mul_assoc, ← pow_succ']
  have ha : v 1 * (v 4 * (v 2 * (s * T))) ^ 2 < v (1 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    calc v 1 * (v 4 * (v 2 * (s * T))) ^ 2 = v 2 ^ 6 * (s * T) ^ 2 := by
          rw [map_one, one_mul, h_val_hyp_28]; simp only [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
      _ ≤ v 2 * (X * N ^ 6) :=
          mul_le_mul' (pow_le_of_le_one zero_le' h2.le (by norm_num)) hX1
      _ = v 2 * X * N ^ 6 := (mul_assoc _ _ _).symm
  have hR : v R ≤ X * N ^ 6 := by
    rw [map_mul, map_mul, map_mul, hb1]
    calc N * v (b 2) * v (mvpoly_poly_coeff_ne_zero_lem D b 1 3) * v (mvpoly_poly_coeff_ne_zero_lem D b 2 3)
          = N * v (b 2) * (v (mvpoly_poly_coeff_ne_zero_lem D b 2 3) * v (mvpoly_poly_coeff_ne_zero_lem D b 1 3)) := by ac_rfl
      _ ≤ N * N * (v (mvpoly_poly_coeff_ne_zero_lem D b 2 3) * T) :=
          mul_le_mul' (mul_le_mul_right (h2s.trans hsN) N) (mul_le_mul_right (hT 1 3) _)
      _ ≤ N * N * (X * N ^ 4) := mul_le_mul_right hX2 _
      _ = X * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : v 2 * v R < v (1 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    rw [mul_assoc]; exact mul_le_mul_right hR _
  have hc' := artin_galois_lt_lem_478 v 1 m m' R _ h2 ht ha hb
  rw [hd, map_div₀, val_fld_5110, e, map_div₀, val_fld_5110]
  exact (div_lt_div_iff_of_pos_right (pow_pos hN 7)).mpr hc'

theorem artin_galois_eq_lem_9928 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h0 : v (b 0) < norm_le_lem v b)
    (h2 : v (b 2) = norm_le_lem v b) : artinGaloisDef_1026 D v δ b = coreArithmeticDef_1270 D δ b := by
  unfold artinGaloisDef_1026; rw [if_neg h0.ne, if_pos h2]

theorem artin_galois_eq_lem_1226 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h0 : v (b 0) = norm_le_lem v b) :
    artinGaloisDef_1026 D v δ b = coreArithmeticDef_394 D δ b := by
  unfold artinGaloisDef_1026; rw [if_pos h0]

theorem artin_galois_lt_lem_274 (x y n : Γ) : x / n * (y / n ^ 2) = x * y / n ^ 3 := by
  rw [div_mul_div_comm, ← pow_succ']

theorem artin_galois_prop_lem_2948 (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (hB : ConvexMeasureNs48 S a (algebraMap K F z) X)
    (h_eq_hyp_6070 : S.polynomial_rings_lt_lem_158 2 * X < matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z))
    (hno : ¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (q : Fin 3 × Bool) (hq : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (abs_exists_lem_488 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) = coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ k = matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * norm_le_lem (S.w d) a ^ k ≤ max (matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.polynomial_rings_lt_lem_158 2 * X) := by
  have hT' := hT K F D S a z X hz hs
  have h_step_hyp_20354 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  generalize algebraMap K F z = ζ at hT' h_step_hyp_20354 hD hB h_eq_hyp_6070 hmax hno hq abs_exists_lem_488 ⊢
  have core_arithmetic_eq_lem_15176 : ∀ v : Valuation F Γ, v ζ = 1 := fun v => artin_galois_eq_lem_9542 v h_step_hyp_20354
  have mvpoly_poly_supp_mem_lem_114 : CoreArithmeticOneNs D (complex_analytic_eq_lem_4 a ζ q) := (hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a ζ S.small S.matrix_linear_eq_lem_1908 h_step_hyp_20354 hs q).1
  have hN : ∀ v : Valuation F Γ, norm_le_lem v (complex_analytic_eq_lem_4 a ζ q) = norm_le_lem v a := fun v => artin_galois_eq_lem_6098 v a (core_arithmetic_eq_lem_15176 v) q
  have h_le_hyp_9864 : ∀ (v : Valuation F Γ) k, norm_le_lem v (coreArithmeticDef_182 k (complex_analytic_eq_lem_4 a ζ q)) = norm_le_lem v a :=
    fun v k => by rw [artin_galois_eq_lem_6190, hN]
  have hpos : ∀ v : Valuation F Γ, 0 < norm_le_lem v a := fun v => artin_galois_lt_lem_858 v a (hs.ne 0)
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ v : Valuation F Γ, IsCoreArithmeticEqPred v (complex_analytic_eq_lem_4 a ζ q) < 1 →
      max (v (complex_analytic_eq_lem_4 a ζ q 0)) (v (complex_analytic_eq_lem_4 a ζ q 1)) < norm_le_lem v a ∧ v (complex_analytic_eq_lem_4 a ζ q 2) = norm_le_lem v a ∧
        v (complex_analytic_eq_lem_4 a ζ q 3) = norm_le_lem v a := by
    intro v h
    have h1 := (artin_galois_iff_lem_112 v _ (by rw [hN]; exact hpos v)).mp h
    rw [hN] at h1
    obtain ⟨e2, matrix_linear_eq_lem_9940⟩ := artin_galois_eq_lem_8694 v _ mvpoly_poly_supp_mem_lem_114.eq (by rw [hN]; exact h1)
    rw [hN] at e2 matrix_linear_eq_lem_9940
    exact ⟨h1, e2, matrix_linear_eq_lem_9940⟩
  obtain ⟨hm0, h_step_hyp_23798, h_step_hyp_55394⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_560 S.polynomial_rings_lt_lem_158 hq
  have h_step_hyp_9328 : ∀ d, IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a ζ q) < 1 := by
    intro d
    rw [artin_galois_iff_lem_112 _ _ (by rw [hN]; exact hpos _), hN]
    have u : S.w d (complex_analytic_eq_lem_4 a ζ q 2) ≤ norm_le_lem (S.w d) a := by
      rw [← hN (S.w d)]
      exact Finset.le_sup (f := fun i => S.w d (complex_analytic_eq_lem_4 a ζ q i)) (Finset.mem_univ 2)
    have convexMeasureDef_642 : S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ q 0) < S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ q 2) := by
      rw [h_step_hyp_23798]; exact lt_of_le_of_lt (le_max_left _ _) hm0
    have l1 : S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ q 1) < S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ q 2) := by
      rw [h_step_hyp_23798]; exact lt_of_le_of_lt (le_max_right _ _) hm0
    exact max_lt ((combinatorics_graph_lt_lem_84 S convexMeasureDef_642 d).trans_le u) ((combinatorics_graph_lt_lem_84 S l1 d).trans_le u)
  set c := complex_analytic_eq_lem_4 a ζ q with h_step_hyp_53444
  set N := norm_le_lem S.polynomial_rings_lt_lem_158 a with h_step_hyp_57466
  set s := max (S.polynomial_rings_lt_lem_158 (c 0)) (S.polynomial_rings_lt_lem_158 (c 1)) with h_step_hyp_2560
  set T := Finset.univ.sup fun p : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c p.1 p.2) with h_step_hyp_60652
  set MatrixLinearNs862 := Finset.univ.sup fun p : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a p.1 p.2) with h_step_hyp_45400
  have h_lt_hyp_628 : 0 < N := hpos S.polynomial_rings_lt_lem_158
  have hsN : s ≤ N := hm0.le
  have h_mem_hyp_1064 : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ T := fun i j =>
    Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c p.1 p.2)) (Finset.mem_univ (i, j))
  have h_le_hyp_10696 : T ≤ MatrixLinearNs862 := Finset.sup_le fun p _ => by
    show S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c p.1 p.2) ≤ MatrixLinearNs862
    rw [h_step_hyp_53444, artin_galois_eq_lem_10128 D S.polynomial_rings_lt_lem_158 a ζ hD (core_arithmetic_eq_lem_15176 _)]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a p.1 p.2))
      (Finset.mem_univ (artinGaloisDef_714 q p.1, artinGaloisDef_714 q p.2))
  have hP : N * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) ≤ s * T := by
    have coreArithmeticDef_2274 : c 2 * mvpoly_poly_coeff_ne_zero_lem D c 0 1 = c 0 * mvpoly_poly_coeff_ne_zero_lem D c 2 1 - c 1 * mvpoly_poly_coeff_ne_zero_lem D c 2 0 := by unfold mvpoly_poly_coeff_ne_zero_lem; ring
    have h := congrArg S.polynomial_rings_lt_lem_158 coreArithmeticDef_2274
    rw [map_mul, h_step_hyp_23798] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul]
    · exact mul_le_mul' (le_max_left _ _) (h_mem_hyp_1064 2 1)
    · exact mul_le_mul' (le_max_right _ _) (h_mem_hyp_1064 2 0)
  have h_ne_zero_hyp_532 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 0) = S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) := by
    rw [show mvpoly_poly_coeff_ne_zero_lem D c 1 0 = -mvpoly_poly_coeff_ne_zero_lem D c 0 1 by unfold mvpoly_poly_coeff_ne_zero_lem; ring, Valuation.map_neg]
  have hex : ∃ q', IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ q') < 1 := ⟨q, hq⟩
  have hx0 : IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a ζ =
      max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2 ^ 2) ^ 2 := by
    rw [IsCoreArithmeticExistsPred278, dif_neg hno, dif_pos hex, artin_galois_eq_lem_9204 D S.polynomial_rings_lt_lem_158 a ζ h_step_hyp_20354 hs _ q hex.choose_spec hq]
  have h_step_hyp_62116 : max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2 ^ 2) ≤ X := by
    have h := hB.2.2.1; rw [hx0] at h
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le' (h.trans_eq (by rfl))
  have matrix_eq_of_mvpoly_poly_lem_14 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ≤ suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c ∨
      IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ≤ mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2 := by
    by_contra h
    simp only [not_or, not_le] at h
    exact hno ⟨q, by unfold CombinatoricsGraphNs72; rw [if_pos hq]; exact h⟩
  have hem : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c = s / N := by unfold IsCoreArithmeticEqPred; rw [hN]
  have h_step_hyp_51800 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c = T / N ^ 2 := by unfold tensor_liouville_eq_lem; rw [hN]
  have h_step_hyp_11402 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a = MatrixLinearNs862 / N ^ 2 := rfl
  have hpn : suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c = S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) / N ^ 2 := by unfold suppCoeffSumDef_2; rw [hN]
  have hmn : mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2 = S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 c 2) / N ^ 3 := by unfold mvpolyPolySumDef_62; rw [hN]
  have hu : (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2 ≤
      max (suppCoeffSumDef_2 D S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 c 2 ^ 2) := by
    have h_le_hyp_13966 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
      rw [h_step_hyp_51800, h_step_hyp_11402]; exact (div_le_div_iff_of_pos_right (pow_pos h_lt_hyp_628 2)).mpr h_le_hyp_10696
    have h_step_hyp_18046 : IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a :=
      le_trans (mul_le_of_le_one_left' hq.le) h_le_hyp_13966
    rcases matrix_eq_of_mvpoly_poly_lem_14 with h | h
    · exact le_trans (by rw [pow_two]; exact mul_le_mul' h h_step_hyp_18046) (le_max_left _ _)
    · exact le_trans (pow_le_pow_left₀ zero_le' h 2) (le_max_right _ _)
  have hX2 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) * T ≤ X * N ^ 4 := by
    have h := (le_max_left _ _).trans h_step_hyp_62116
    rw [hpn, h_step_hyp_11402, div_mul_div_comm, ← pow_add, div_le_iff₀ (pow_pos h_lt_hyp_628 _)] at h
    exact (mul_le_mul_right h_le_hyp_10696 _).trans h
  have hX1 : (s * T) ^ 2 ≤ X * N ^ 6 := by
    rw [hem, h_step_hyp_51800, hpn, hmn, artin_galois_lt_lem_274] at matrix_eq_of_mvpoly_poly_lem_14
    rcases matrix_eq_of_mvpoly_poly_lem_14 with h | h
    · have h' : s * T ≤ S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) * N := by
        rw [← mul_div_mul_right (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1)) (N ^ 2) h_lt_hyp_628.ne', ← pow_succ] at h
        exact (div_le_div_iff_of_pos_right (pow_pos h_lt_hyp_628 3)).mp h
      calc (s * T) ^ 2 = (s * T) * (s * T) := pow_two _
        _ ≤ (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) * N) * (N * T) := mul_le_mul' h' (mul_le_mul_left hsN T)
        _ = N ^ 2 * (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) * T) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 2 * (X * N ^ 4) := mul_le_mul_right hX2 _
        _ = X * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have h' : s * T ≤ S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 c 2) :=
        (div_le_div_iff_of_pos_right (pow_pos h_lt_hyp_628 3)).mp h
      have matrix_linear_eq_zero_lem_508 := (le_max_right _ _).trans h_step_hyp_62116
      rw [hmn, div_pow, ← pow_mul, div_le_iff₀ (pow_pos h_lt_hyp_628 _)] at matrix_linear_eq_zero_lem_508
      exact (pow_le_pow_left₀ zero_le' h' 2).trans matrix_linear_eq_zero_lem_508
  have h_step_hyp_4370 : IsPolynomialRingsIffPred48 1 = 0 := by have h := S.prop_fld_810 1; rwa [map_one] at h
  have val_fld_1682 : matrixLinearDef_900 1 = 0 := by
    have h := artin_galois_eq_lem_6540 (x := 1) (y := 1) one_ne_zero one_ne_zero
    rw [mul_one] at h; linarith
  have h_ne_zero_hyp_1640 : (4 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 4]; exact (map_ne_zero _).mpr (by norm_num)
  have h_step_hyp_21354 : S.polynomial_rings_lt_lem_158 4 = S.polynomial_rings_lt_lem_158 2 ^ 2 := by rw [← map_pow]; norm_num
  have h_lt_hyp_74 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 4) < 0 := by
    have h4 : S.polynomial_rings_lt_lem_158 4 < 1 := by rw [h_step_hyp_21354]; exact pow_lt_one₀ zero_le' S.small two_ne_zero
    have h_ne_zero_hyp_1594 : S.polynomial_rings_lt_lem_158 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr h_ne_zero_hyp_1640
    have h := combinatorics_graph_lt_lem_342 h_ne_zero_hyp_1594 one_ne_zero (by rw [S.prop_fld_810, h_step_hyp_4370]) h4
    rw [val_fld_1682] at h; exact h
  have IsTensorLiouvillePropPred10 : ∀ d, coreArithmeticDef_458 D (S.w d) (S.δ d) c ≤ matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a ζ := by
    intro d
    obtain ⟨h_finrank_le_hyp_74, h_step_hyp_20280, h_step_hyp_15728⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_560 (S.w d) (h_step_hyp_9328 d)
    unfold matrix_linear_eq_lem_166
    split_ifs with h1 h2
    · have polynomial_rings_eq_lem_774 : h1.choose = q :=
        artin_galois_eq_lem_8748 D (S.w d) (S.δ d) a ζ h_step_hyp_20354 hs q _ (h_step_hyp_9328 d) h1.choose_spec
      rw [polynomial_rings_eq_lem_774]
      unfold IsCoreArithmeticLePred184
      split_ifs with h_le_hyp_13234
      · exfalso
        obtain ⟨-, h_step_hyp_26526⟩ := hT'
        obtain ⟨h_step_hyp_3996, hlg, -⟩ := h_step_hyp_26526 d
        have hxd : IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a ζ = IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) c := by
          rw [IsCoreArithmeticExistsPred278, dif_pos h1, polynomial_rings_eq_lem_774]
        obtain ⟨i, h_step_hyp_43282, hi⟩ : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧
            max (S.w d (c 0)) (S.w d (c 1)) = S.w d (c i) := by
          rcases max_choice (S.w d (c 0)) (S.w d (c 1)) with h | h
          · exact ⟨0, Or.inl rfl, h⟩
          · exact ⟨1, Or.inr rfl, h⟩
        obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun p : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D c p.1 p.2))
        have h_step_hyp_25252 : mvpoly_poly_coeff_ne_zero_lem D c p.1 p.2 ≠ 0 := by
          intro h0
          have matrix_linear_le_lem_662 : S.w d (mvpoly_poly_coeff_ne_zero_lem D c 0 1) ≤ S.w d (mvpoly_poly_coeff_ne_zero_lem D c p.1 p.2) := by
            rw [← hp]
            exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D c p.1 p.2))
              (Finset.mem_univ (0, 1))
          rw [h0, map_zero] at matrix_linear_le_lem_662
          exact mvpoly_poly_supp_mem_lem_114.core_arithmetic_exists_lem_1016 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm matrix_linear_le_lem_662 zero_le'))
        obtain ⟨y, hy⟩ : ∃ y, y = c i * mvpoly_poly_coeff_ne_zero_lem D c p.1 p.2 / c 2 ^ 3 := ⟨_, rfl⟩
        have hy0 : y ≠ 0 := by
          rw [hy]; exact div_ne_zero (mul_ne_zero (mvpoly_poly_supp_mem_lem_114.ne i) h_step_hyp_25252) (pow_ne_zero _ (mvpoly_poly_supp_mem_lem_114.ne 2))
        have h_step_hyp_37684 : S.w d y = IsCoreArithmeticEqPred (S.w d) c * tensor_liouville_eq_lem D (S.w d) c := by
          unfold IsCoreArithmeticEqPred tensor_liouville_eq_lem
          rw [hN, ← h_step_hyp_20280, hi, hp, artin_galois_lt_lem_274, hy, map_div₀, map_mul, map_pow]
        have matrix_linear_eq_zero_lem_1390 : S.polynomial_rings_lt_lem_158 (c i) ≤ s := by
          rcases h_step_hyp_43282 with rfl | rfl
          · exact le_max_left _ _
          · exact le_max_right _ _
        have h_le_hyp_8484 : S.polynomial_rings_lt_lem_158 y ≤ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c := by
          rw [hem, h_step_hyp_51800, artin_galois_lt_lem_274, hy, map_div₀, map_mul, map_pow, h_step_hyp_23798]
          exact (div_le_div_iff_of_pos_right (pow_pos h_lt_hyp_628 3)).mpr (mul_le_mul' matrix_linear_eq_zero_lem_1390 (h_mem_hyp_1064 _ _))
        have hA : IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a ζ ≤ S.w d (4 * y ^ 4) := by
          rw [hxd, map_mul, map_pow, h_step_hyp_37684, show (4 : F) = 2 ^ 2 by norm_num, map_pow]
          refine h_le_hyp_13234.trans (le_of_eq ?_)
          rw [mul_pow, ← pow_mul]
        have hB0 : S.polynomial_rings_lt_lem_158 (y ^ 4) ≤ IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a ζ := by
          rw [hx0, map_pow]
          calc S.polynomial_rings_lt_lem_158 y ^ 4 ≤ (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 4 := pow_le_pow_left₀ zero_le' h_le_hyp_8484 4
            _ = ((IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 c * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) ^ 2) ^ 2 := by rw [← pow_mul]
            _ ≤ _ := pow_le_pow_left₀ zero_le' hu 2
        have h_norm_le_hyp_32 : S.polynomial_rings_lt_lem_158 (y ^ 4) ≠ 0 := (Valuation.ne_zero_iff _).mpr (pow_ne_zero _ hy0)
        have e1 := artin_galois_ne_zero_lem_494 h_step_hyp_3996 hA
        rw [S.size, map_mul, artin_galois_eq_lem_6540 ((Valuation.ne_zero_iff _).mpr h_ne_zero_hyp_1640) h_norm_le_hyp_32] at e1
        have e2 := artin_galois_ne_zero_lem_494 h_norm_le_hyp_32 hB0
        linarith
      · exact le_rfl
    · rw [artin_galois_eq_lem_9204 D (S.w d) a ζ h_step_hyp_20354 hs _ q h2.choose_spec (h_step_hyp_9328 d)]
    · exact absurd ⟨q, h_step_hyp_9328 d⟩ h2
  obtain ⟨linear_recurrence_eq_lem_476, core_arithmetic_exists_lem_758⟩ := artin_galois_exists_lem_974 D S.polynomial_rings_lt_lem_158 S.δ0 c
  have hE : S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 c)) * N = matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a ζ := by
    rw [abs_exists_lem_488, core_arithmetic_exists_lem_758, artin_galois_eq_lem_4430, h_le_hyp_9864, mul_comm]
  refine ⟨artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 c), 1, one_pos, by rw [pow_one]; exact hE, ?_⟩
  refine core_arithmetic_le_lem_884 S a (fun d => max (matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a ζ) (S.polynomial_rings_lt_lem_158 2 * X)) _ 1 fun d => ?_
  refine ⟨artinGaloisDef_1026 D (S.w d) (S.δ d) (coreArithmeticDef_182 linear_recurrence_eq_lem_476 c), ?_, ?_⟩
  · calc S.w d (artinGaloisDef_1026 D (S.w d) (S.δ d) (coreArithmeticDef_182 linear_recurrence_eq_lem_476 c)) * norm_le_lem (S.w d) a ^ 1
        = derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 linear_recurrence_eq_lem_476 c) := by rw [artin_galois_eq_lem_4430, h_le_hyp_9864, pow_one, mul_comm]
      _ ≤ coreArithmeticDef_458 D (S.w d) (S.δ d) c :=
          Finset.le_sup (f := fun k => derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 k c)) (Finset.mem_univ linear_recurrence_eq_lem_476)
      _ ≤ matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a ζ := IsTensorLiouvillePropPred10 d
      _ ≤ _ := le_max_left _ _
  obtain ⟨φ, hφ⟩ := S.compat d
  obtain ⟨h_finrank_le_hyp_74, h_step_hyp_20280, h_step_hyp_15728⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_560 (S.w d) (h_step_hyp_9328 d)
  have hg : S.polynomial_rings_lt_lem_158 2 * X < S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 c)) * N := hE ▸ h_eq_hyp_6070
  have h_le_hyp_12414 : ∀ k i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k c) i j) ≤ T := fun k i j => by
    rw [artin_galois_eq_lem_4998]; exact h_mem_hyp_1064 _ _
  have hc0 : ∀ v : Valuation F Γ, max (v (c 0)) (v (c 1)) < norm_le_lem v a → v (c 0) < norm_le_lem v a :=
    fun v h => lt_of_le_of_lt (le_max_left _ _) h
  have hc1 : ∀ v : Valuation F Γ, max (v (c 0)) (v (c 1)) < norm_le_lem v a → v (c 1) < norm_le_lem v a :=
    fun v h => lt_of_le_of_lt (le_max_right _ _) h
  rw [Valuation.map_sub_swap]
  have hk : linear_recurrence_eq_lem_476 = 0 ∨ linear_recurrence_eq_lem_476 = 1 ∨ linear_recurrence_eq_lem_476 = 2 ∨ linear_recurrence_eq_lem_476 = 3 := by fin_cases linear_recurrence_eq_lem_476 <;> simp
  rcases hk with rfl | rfl | rfl | rfl
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 0) < norm_le_lem v a → v (c 2) = norm_le_lem v a →
        artinGaloisDef_1026 D v δ (coreArithmeticDef_182 0 c) = coreArithmeticDef_1270 D δ (coreArithmeticDef_182 0 c) := fun v δ h0 h2 =>
      artin_galois_eq_lem_9928 D v δ _ (by rw [h_le_hyp_9864]; exact h0) (by rw [h_le_hyp_9864]; exact h2)
    rw [e0 S.polynomial_rings_lt_lem_158 S.δ0 (hc0 _ hm0) h_step_hyp_23798] at hg ⊢
    rw [e0 (S.w d) (S.δ d) (hc0 _ h_finrank_le_hyp_74) h_step_hyp_20280]
    exact artin_galois_prop_lem_688 D S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ (coreArithmeticDef_182 0 c) N s T X S.small (fun i => hφ _)
      (by show S.polynomial_rings_lt_lem_158 (c 0) ≤ s; exact le_max_left _ _)
      (by show S.polynomial_rings_lt_lem_158 (c 1) ≤ s; exact le_max_right _ _)
      (by show S.polynomial_rings_lt_lem_158 (c 2) = N; exact h_step_hyp_23798) (by show S.polynomial_rings_lt_lem_158 (c 3) = N; exact h_step_hyp_55394) hsN (h_le_hyp_12414 0)
      (by show N * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) ≤ s * T; exact hP) hX1
      (by show S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) * T ≤ X * N ^ 4; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 1) < norm_le_lem v a → v (c 3) = norm_le_lem v a →
        artinGaloisDef_1026 D v δ (coreArithmeticDef_182 1 c) = coreArithmeticDef_1270 D δ (coreArithmeticDef_182 1 c) := fun v δ h0 h2 =>
      artin_galois_eq_lem_9928 D v δ _ (by rw [h_le_hyp_9864]; exact h0) (by rw [h_le_hyp_9864]; exact h2)
    rw [e0 S.polynomial_rings_lt_lem_158 S.δ0 (hc1 _ hm0) h_step_hyp_55394] at hg ⊢
    rw [e0 (S.w d) (S.δ d) (hc1 _ h_finrank_le_hyp_74) h_step_hyp_15728]
    exact artin_galois_prop_lem_688 D S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ (coreArithmeticDef_182 1 c) N s T X S.small (fun i => hφ _)
      (by show S.polynomial_rings_lt_lem_158 (c 1) ≤ s; exact le_max_right _ _)
      (by show S.polynomial_rings_lt_lem_158 (c 0) ≤ s; exact le_max_left _ _)
      (by show S.polynomial_rings_lt_lem_158 (c 3) = N; exact h_step_hyp_55394) (by show S.polynomial_rings_lt_lem_158 (c 2) = N; exact h_step_hyp_23798) hsN (h_le_hyp_12414 1)
      (by show N * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 0) ≤ s * T; rw [h_ne_zero_hyp_532]; exact hP) hX1
      (by show S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 0) * T ≤ X * N ^ 4; rw [h_ne_zero_hyp_532]; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 2) = norm_le_lem v a →
        artinGaloisDef_1026 D v δ (coreArithmeticDef_182 2 c) = coreArithmeticDef_394 D δ (coreArithmeticDef_182 2 c) := fun v δ h0 =>
      artin_galois_eq_lem_1226 D v δ _ (by rw [h_le_hyp_9864]; exact h0)
    rw [e0 S.polynomial_rings_lt_lem_158 S.δ0 h_step_hyp_23798] at hg ⊢
    rw [e0 (S.w d) (S.δ d) h_step_hyp_20280]
    exact artin_galois_prop_lem_732 D S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ (coreArithmeticDef_182 2 c) N s T X S.small (fun i => hφ _)
      (by show S.polynomial_rings_lt_lem_158 (c 2) = N; exact h_step_hyp_23798) (by show S.polynomial_rings_lt_lem_158 (c 3) = N; exact h_step_hyp_55394)
      (by show S.polynomial_rings_lt_lem_158 (c 0) ≤ s; exact le_max_left _ _)
      (by show S.polynomial_rings_lt_lem_158 (c 1) ≤ s; exact le_max_right _ _) hsN (h_le_hyp_12414 2)
      (by show N * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) ≤ s * T; exact hP) hX1
      (by show S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 0 1) * T ≤ X * N ^ 4; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 3) = norm_le_lem v a →
        artinGaloisDef_1026 D v δ (coreArithmeticDef_182 3 c) = coreArithmeticDef_394 D δ (coreArithmeticDef_182 3 c) := fun v δ h0 =>
      artin_galois_eq_lem_1226 D v δ _ (by rw [h_le_hyp_9864]; exact h0)
    rw [e0 S.polynomial_rings_lt_lem_158 S.δ0 h_step_hyp_55394] at hg ⊢
    rw [e0 (S.w d) (S.δ d) h_step_hyp_15728]
    exact artin_galois_prop_lem_732 D S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ (coreArithmeticDef_182 3 c) N s T X S.small (fun i => hφ _)
      (by show S.polynomial_rings_lt_lem_158 (c 3) = N; exact h_step_hyp_55394) (by show S.polynomial_rings_lt_lem_158 (c 2) = N; exact h_step_hyp_23798)
      (by show S.polynomial_rings_lt_lem_158 (c 1) ≤ s; exact le_max_right _ _)
      (by show S.polynomial_rings_lt_lem_158 (c 0) ≤ s; exact le_max_left _ _) hsN (h_le_hyp_12414 3)
      (by show N * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 0) ≤ s * T; rw [h_ne_zero_hyp_532]; exact hP) hX1
      (by show S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 0) * T ≤ X * N ^ 4; rw [h_ne_zero_hyp_532]; exact hX2) hg

theorem artin_galois_eq_zero_lem_804 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    8 * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2)) = 0 := by
  have h := congrArg D hE
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  push_cast at h
  linear_combination h

def artinGaloisDef_1278 {F : Type} [Field F] (δ : F → F) (b : Fin 4 → F) : F :=
  4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2))

def artinGaloisDef_1094 {F : Type} [Field F] (b : Fin 4 → F) : F := b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4

def artinGaloisDef_1160 {F : Type} [Field F] (b : Fin 4 → F) : F :=
  (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) + artinGaloisDef_1094 b * b 3 ^ 4

def artinGaloisDef_1330 {F : Type} [Field F] (b : Fin 4 → F) : F :=
  (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * artinGaloisDef_1094 b * b 3 ^ 4 + artinGaloisDef_1160 b * b 3 ^ 8 -
    (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * ((b 0 ^ 4 - b 1 ^ 4) * b 2 ^ 4 +
      (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4) -
    2 * (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4

theorem artin_galois_eq_lem_6222 {F : Type} [Field F] (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    artinGaloisDef_1094 b ^ 2 = 2 * artinGaloisDef_1160 b := by
  unfold artinGaloisDef_1160 artinGaloisDef_1094
  linear_combination (-1 : F) * hE

theorem artin_galois_eq_lem_8410 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h0 : b 0 ≠ 0)
    (h2 : b 2 ≠ 0) (h_dvd_hyp_98 : (8 : F) ≠ 0) :
    coreArithmeticDef_394 D δ b - coreArithmeticDef_1270 D δ b = (mvpoly_poly_coeff_ne_zero_lem D b 1 3 ^ 2 * (artinGaloisDef_1278 δ b ^ 2 - artinGaloisDef_44 b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * artinGaloisDef_1278 δ b * polynomial_rings_eq_lem D δ b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3) / (b 0 ^ 7 * b 2 ^ 14) := by
  have hD := artin_galois_eq_zero_lem_804 D b hE
  have val_fld_1674 : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    rcases mul_eq_zero.mp hD with h | h
    · exact absurd h h_dvd_hyp_98
    · exact h
  have hI2 : b 0 ^ 7 * polynomial_rings_eq_lem D δ b 2 + b 2 ^ 7 * polynomial_rings_eq_lem D δ b 0 = artinGaloisDef_1278 δ b * mvpoly_poly_coeff_ne_zero_lem D b 1 3 := by
    simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, mvpoly_poly_coeff_ne_zero_lem,
      artinGaloisDef_1278]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (4 * (D (b 1) * δ (b 3) - D (b 3) * δ (b 1))) * hE -
      (4 * (b 1 * δ (b 3) - b 3 * δ (b 1))) * val_fld_1674
  have hP : b 1 * b 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 - b 0 ^ 7 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 = artinGaloisDef_44 b * mvpoly_poly_coeff_ne_zero_lem D b 1 3 := by
    simp only [mvpoly_poly_coeff_ne_zero_lem, artinGaloisDef_44]
    linear_combination (-(b 1 * D (b 3))) * hE + (b 1 * b 3) * val_fld_1674
  have hA : coreArithmeticDef_394 D δ b * b 0 ^ 7 = polynomial_rings_eq_lem D δ b 0 ^ 2 + b 1 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 :=
    div_mul_cancel₀ _ (pow_ne_zero _ h0)
  have hB : coreArithmeticDef_1270 D δ b * b 2 ^ 14 = b 0 ^ 7 * polynomial_rings_eq_lem D δ b 2 ^ 2 +
      mvpoly_poly_coeff_ne_zero_lem D b 1 3 * (b 2 ^ 8 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 + artinGaloisDef_44 b * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 3) :=
    div_mul_cancel₀ _ (pow_ne_zero _ h2)
  rw [eq_div_iff (by positivity)]
  linear_combination b 2 ^ 14 * hA - b 0 ^ 7 * hB + ((b 2 ^ 7 * polynomial_rings_eq_lem D δ b 0 +
    artinGaloisDef_1278 δ b * mvpoly_poly_coeff_ne_zero_lem D b 1 3 - b 0 ^ 7 * polynomial_rings_eq_lem D δ b 2) * hI2 + mvpoly_poly_coeff_ne_zero_lem D b 1 3 * b 2 ^ 8 * hP)

theorem artin_galois_eq_lem_2732 {F : Type} [Field F] (δ : F → F) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    artinGaloisDef_1278 δ b ^ 2 - artinGaloisDef_44 b * (b 0 ^ 8 - b 2 ^ 8) =
      (artinGaloisDef_1278 δ b + artinGaloisDef_1160 b) ^ 2 -
        2 * (artinGaloisDef_1278 δ b + artinGaloisDef_1160 b) * artinGaloisDef_1160 b +
        2 * artinGaloisDef_1330 b := by
  have h := artin_galois_eq_lem_6222 b hE
  unfold artinGaloisDef_1330 artinGaloisDef_44
  unfold artinGaloisDef_1160 at h ⊢
  linear_combination (b 3 ^ 8) * h

theorem artin_galois_le_lem_3542 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) :
    w (b i) ≤ norm_le_lem w b :=
  Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)

theorem artin_galois_le_lem_1820 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n : Γ} {i j : ℕ}
    (hx : w x ≤ n ^ i) (hy : w y ≤ n ^ j) : w (x * y) ≤ n ^ (i + j) := by
  rw [map_mul, pow_add]; exact mul_le_mul' hx hy

theorem artin_galois_le_lem_2182 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4)
    (k : ℕ) : w (b i ^ k) ≤ norm_le_lem w b ^ k := by
  rw [map_pow]; exact pow_le_pow_left' (artin_galois_le_lem_3542 w b i) k

theorem artin_galois_le_lem_1540 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : norm_le_lem w b ≠ 0) (i j : Fin 4) :
    w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 2 := by
  unfold tensor_liouville_eq_lem
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) (Finset.mem_univ (i, j))

theorem artin_galois_le_lem_816 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hn : norm_le_lem w b ≠ 0) (k : Fin 4) :
    w (polynomial_rings_eq_lem D δ b k) ≤ matrix_linear_ne_zero_lem_760 D w δ b * norm_le_lem w b ^ 3 := by
  have h : mvpolyPolySumDef_62 D w δ b k ≤ matrix_linear_ne_zero_lem_760 D w δ b := Finset.le_sup (f := mvpolyPolySumDef_62 D w δ b) (Finset.mem_univ k)
  unfold mvpolyPolySumDef_62 at h
  calc w (polynomial_rings_eq_lem D δ b k) = w (polynomial_rings_eq_lem D δ b k) / norm_le_lem w b ^ 3 * norm_le_lem w b ^ 3 :=
        (div_mul_cancel₀ _ (pow_ne_zero _ hn)).symm
    _ ≤ matrix_linear_ne_zero_lem_760 D w δ b * norm_le_lem w b ^ 3 := mul_le_mul' h le_rfl

theorem artin_galois_le_lem_3444 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (b i ^ 4 - b j ^ 4) ≤ norm_le_lem w b ^ 4 :=
  Valuation.map_sub_le _ (artin_galois_le_lem_2182 w b i 4) (artin_galois_le_lem_2182 w b j 4)

theorem artin_galois_le_lem_716 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (artinGaloisDef_1094 b) ≤ norm_le_lem w b ^ 4 :=
  Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ (artin_galois_le_lem_2182 w b 0 4)
    (artin_galois_le_lem_2182 w b 3 4)) (artin_galois_le_lem_2182 w b 1 4)) (artin_galois_le_lem_2182 w b 2 4)

theorem artin_galois_le_lem_618 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (artinGaloisDef_1160 b) ≤ norm_le_lem w b ^ 8 :=
  Valuation.map_add_le _ (artin_galois_le_lem_1820 w (artin_galois_le_lem_3444 w b 0 1) (artin_galois_le_lem_3444 w b 0 2))
    (artin_galois_le_lem_1820 w (artin_galois_le_lem_716 w b) (artin_galois_le_lem_2182 w b 3 4))

theorem artin_galois_le_lem_2442 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (h2 : w 2 ≤ 1) :
    w (artinGaloisDef_1330 b) ≤ norm_le_lem w b ^ 16 := by
  have hPR := artin_galois_le_lem_1820 w (artin_galois_le_lem_3444 w b 0 1) (artin_galois_le_lem_3444 w b 0 2)
  unfold artinGaloisDef_1330
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · exact artin_galois_le_lem_1820 w (artin_galois_le_lem_1820 w hPR (artin_galois_le_lem_716 w b)) (artin_galois_le_lem_2182 w b 3 4)
  · exact artin_galois_le_lem_1820 w (artin_galois_le_lem_618 w b) (artin_galois_le_lem_2182 w b 3 8)
  · exact artin_galois_le_lem_1820 w hPR (Valuation.map_add_le _
      (artin_galois_le_lem_1820 w (artin_galois_le_lem_3444 w b 0 1) (artin_galois_le_lem_2182 w b 2 4))
      (artin_galois_le_lem_1820 w (artin_galois_le_lem_3444 w b 0 2) (artin_galois_le_lem_2182 w b 1 4)))
  · have h := artin_galois_le_lem_1820 w (artin_galois_le_lem_1820 w hPR (artin_galois_le_lem_2182 w b 1 4))
      (artin_galois_le_lem_2182 w b 2 4)
    have e : 2 * (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4 =
        2 * ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4) := by ring
    rw [e, map_mul]
    calc _ ≤ 1 * norm_le_lem w b ^ (4 + 4 + 4 + 4) := mul_le_mul' h2 h
      _ = norm_le_lem w b ^ 16 := by rw [one_mul]

theorem artin_galois_ne_zero_lem_856 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] (m : ℕ)
    (hm : m ≠ 0) : (m : F) ≠ 0 := by
  have h : algebraMap K F (m : K) ≠ 0 := (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hm)
  simpa using h

theorem artin_galois_le_lem_2654 (hR : MatrixLinearNs100) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (artinGaloisDef_1278 δ b + artinGaloisDef_1160 b) ≤ w 2 * norm_le_lem w b ^ 8 := by
  have h := (hR K F w δ hw hap).1 b hE
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast artin_galois_ne_zero_lem_856 (K := K) (F := F) 2 (by norm_num)
  have hY : artinGaloisDef_1160 b = artinGaloisDef_1094 b ^ 2 / 2 := by
    rw [artin_galois_eq_lem_6222 b hE]; field_simp
  rw [hY]
  exact h

theorem artin_galois_le_lem_264 (hR : MatrixLinearNs100) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (artinGaloisDef_1278 δ b) ≤ norm_le_lem w b ^ 8 := by
  have h := artin_galois_le_lem_2654 hR K w δ hw hap b hE
  have e : artinGaloisDef_1278 δ b = (artinGaloisDef_1278 δ b + artinGaloisDef_1160 b) - artinGaloisDef_1160 b := by ring
  rw [e]
  exact Valuation.map_sub_le _ (le_trans h (mul_le_of_le_one_left' hw.le)) (artin_galois_le_lem_618 w b)

theorem artin_galois_le_lem_488 (hR : MatrixLinearNs100) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (artinGaloisDef_1278 δ b ^ 2 - artinGaloisDef_44 b * (b 0 ^ 8 - b 2 ^ 8)) ≤ w 2 * norm_le_lem w b ^ 16 := by
  have he := artin_galois_le_lem_2654 hR K w δ hw hap b hE
  have hY := artin_galois_le_lem_618 w b
  have IsConvexMeasureExistsPred82 := artin_galois_le_lem_2442 w b hw.le
  have h1 : w 2 ≤ 1 := hw.le
  rw [artin_galois_eq_lem_2732 δ b hE]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · rw [map_pow]
    calc w (artinGaloisDef_1278 δ b + artinGaloisDef_1160 b) ^ 2 ≤ (w 2 * norm_le_lem w b ^ 8) ^ 2 := pow_le_pow_left' he 2
      _ = w 2 * (w 2 * norm_le_lem w b ^ 16) := by rw [mul_pow, ← pow_mul, sq, mul_assoc]
      _ ≤ w 2 * norm_le_lem w b ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h1)
  · rw [map_mul, map_mul]
    calc w 2 * w (artinGaloisDef_1278 δ b + artinGaloisDef_1160 b) * w (artinGaloisDef_1160 b)
        ≤ w 2 * (w 2 * norm_le_lem w b ^ 8) * norm_le_lem w b ^ 8 := mul_le_mul' (mul_le_mul' le_rfl he) hY
      _ = w 2 * (w 2 * norm_le_lem w b ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
      _ ≤ w 2 * norm_le_lem w b ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h1)
  · rw [map_mul]; exact mul_le_mul' le_rfl IsConvexMeasureExistsPred82

theorem artin_galois_le_lem_2112 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : norm_le_lem w b ≠ 0) (h0 : w (b 0) = norm_le_lem w b)
    (h2 : w (b 2) = norm_le_lem w b) :
    w (coreArithmeticDef_394 D δ b - coreArithmeticDef_1270 D δ b) * norm_le_lem w b ≤ w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2 := by
  set n := norm_le_lem w b with h_step_hyp_60768
  set T := max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b)
  have polynomial_rings_eq_lem_496 : b 0 ≠ 0 := fun h => hn (by rw [← h0, h, map_zero])
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  have h_dvd_hyp_98 : (8 : F) ≠ 0 := by exact_mod_cast artin_galois_ne_zero_lem_856 (K := K) (F := F) 8 (by norm_num)
  have hp := artin_galois_le_lem_1540 D w b hn 1 3
  have hm := artin_galois_le_lem_816 D w δ b hn 2
  have hH := artin_galois_le_lem_264 hR K w δ hw hap b hE
  have het := artin_galois_le_lem_488 hR K w δ hw hap b hE
  have hep : tensor_liouville_eq_lem D w b ≤ T := le_max_left _ _
  have hjm : matrix_linear_ne_zero_lem_760 D w δ b ≤ T := le_max_right _ _
  have hnum : w (mvpoly_poly_coeff_ne_zero_lem D b 1 3 ^ 2 * (artinGaloisDef_1278 δ b ^ 2 - artinGaloisDef_44 b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * artinGaloisDef_1278 δ b * polynomial_rings_eq_lem D δ b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3) ≤ w 2 * T ^ 2 * n ^ 20 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, map_pow]
      calc w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) ^ 2 * w (artinGaloisDef_1278 δ b ^ 2 - artinGaloisDef_44 b * (b 0 ^ 8 - b 2 ^ 8))
          ≤ (T * n ^ 2) ^ 2 * (w 2 * n ^ 16) :=
            mul_le_mul' (pow_le_pow_left' (le_trans hp (mul_le_mul' hep le_rfl)) 2) het
        _ = w 2 * T ^ 2 * n ^ 20 := by
          rw [mul_pow, ← pow_mul, show n ^ 20 = n ^ (2 * 2) * n ^ 16 by rw [← pow_add]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul, map_mul, map_mul, map_mul, map_pow, h0]
      calc w 2 * n ^ 7 * w (artinGaloisDef_1278 δ b) * w (polynomial_rings_eq_lem D δ b 2) * w (mvpoly_poly_coeff_ne_zero_lem D b 1 3)
          ≤ w 2 * n ^ 7 * n ^ 8 * (T * n ^ 3) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) (le_trans hm (mul_le_mul' hjm le_rfl)))
              (le_trans hp (mul_le_mul' hep le_rfl))
        _ = w 2 * T ^ 2 * n ^ 20 := by
          rw [show n ^ 20 = n ^ 7 * n ^ 8 * n ^ 3 * n ^ 2 by simp only [← pow_add]]
          simp only [sq, mul_comm, mul_left_comm, mul_assoc]
  rw [artin_galois_eq_lem_8410 D δ b hE polynomial_rings_eq_lem_496 hb2 h_dvd_hyp_98, map_div₀, map_mul, map_pow, map_pow, h0, h2] at *
  have h_ne_zero_hyp_1030 : n ^ 20 ≠ 0 := pow_ne_zero _ hn
  have key : w (mvpoly_poly_coeff_ne_zero_lem D b 1 3 ^ 2 * (artinGaloisDef_1278 δ b ^ 2 - artinGaloisDef_44 b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * artinGaloisDef_1278 δ b * polynomial_rings_eq_lem D δ b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3) / (n ^ 7 * n ^ 14) * n =
      w (mvpoly_poly_coeff_ne_zero_lem D b 1 3 ^ 2 * (artinGaloisDef_1278 δ b ^ 2 - artinGaloisDef_44 b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * artinGaloisDef_1278 δ b * polynomial_rings_eq_lem D δ b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3) / n ^ 20 := by
    rw [show n ^ 7 * n ^ 14 = n ^ 20 * n by rw [← pow_add, ← pow_succ], div_mul_eq_mul_div,
      mul_div_mul_right _ _ hn]
  rw [key, div_le_iff₀ (zero_lt_iff.mpr h_ne_zero_hyp_1030)]
  exact hnum

theorem artin_galois_le_lem_2594 {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 ≤ 1) : w 8 ≤ w 2 := by
  have e : (8 : F) = 2 * 2 * 2 := by norm_num
  rw [e, map_mul, map_mul]
  exact mul_le_of_le_one_left' (mul_le_one' hw hw)

theorem artin_galois_le_lem_3800 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : norm_le_lem w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (k : Fin 4) :
    w (polynomial_rings_eq_lem D δ' b k ^ 2 - polynomial_rings_eq_lem D δ b k ^ 2) ≤
      w 8 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2 * norm_le_lem w b ^ 6 := by
  set n := norm_le_lem w b
  set T := max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b)
  have h_dvd_hyp_98 : w 8 ≤ 1 := le_trans (artin_galois_le_lem_2594 w hw) hw
  have hd := artin_galois_le_lem_422 D w δ δ' φ b h k
  have hd' : w (polynomial_rings_eq_lem D δ' b k - polynomial_rings_eq_lem D δ b k) ≤ w 8 * (T * n ^ 3) :=
    le_trans hd (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have hm : w (polynomial_rings_eq_lem D δ b k) ≤ T * n ^ 3 :=
    le_trans (artin_galois_le_lem_816 D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have hs : w (polynomial_rings_eq_lem D δ' b k + polynomial_rings_eq_lem D δ b k) ≤ T * n ^ 3 := by
    have e : polynomial_rings_eq_lem D δ' b k + polynomial_rings_eq_lem D δ b k = (polynomial_rings_eq_lem D δ' b k - polynomial_rings_eq_lem D δ b k) + 2 * polynomial_rings_eq_lem D δ b k := by ring
    rw [e]
    refine Valuation.map_add_le _ (le_trans hd' (mul_le_of_le_one_left' h_dvd_hyp_98)) ?_
    rw [map_mul]; exact le_trans (mul_le_of_le_one_left' hw) hm
  have e : polynomial_rings_eq_lem D δ' b k ^ 2 - polynomial_rings_eq_lem D δ b k ^ 2 =
      (polynomial_rings_eq_lem D δ' b k - polynomial_rings_eq_lem D δ b k) * (polynomial_rings_eq_lem D δ' b k + polynomial_rings_eq_lem D δ b k) := by ring
  rw [e, map_mul]
  calc _ ≤ w 8 * (T * n ^ 3) * (T * n ^ 3) := mul_le_mul' hd' hs
    _ = w 8 * T ^ 2 * n ^ 6 := by
      rw [show n ^ 6 = n ^ 3 * n ^ 3 by rw [← pow_add]]
      simp only [sq, mul_comm, mul_left_comm, mul_assoc]

theorem artin_galois_le_lem_152 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : norm_le_lem w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (h0 : w (b 0) = norm_le_lem w b) :
    w (coreArithmeticDef_394 D δ' b - coreArithmeticDef_394 D δ b) * norm_le_lem w b ≤ w 8 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2 := by
  have hs := artin_galois_le_lem_3800 D w δ δ' φ b hw hn h 0
  have e : coreArithmeticDef_394 D δ' b - coreArithmeticDef_394 D δ b = (polynomial_rings_eq_lem D δ' b 0 ^ 2 - polynomial_rings_eq_lem D δ b 0 ^ 2) / b 0 ^ 7 := by
    unfold coreArithmeticDef_394; rw [div_sub_div_same]; congr 1; ring
  rw [e, map_div₀, map_pow, h0, div_mul_eq_mul_div,
    show norm_le_lem w b ^ 7 = norm_le_lem w b ^ 6 * norm_le_lem w b by rw [← pow_succ], mul_div_mul_right _ _ hn,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hs

theorem artin_galois_le_lem_570 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : norm_le_lem w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (h2 : w (b 2) = norm_le_lem w b) :
    w (coreArithmeticDef_1270 D δ' b - coreArithmeticDef_1270 D δ b) * norm_le_lem w b ≤ w 8 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2 := by
  have hs := artin_galois_le_lem_3800 D w δ δ' φ b hw hn h 2
  have e : coreArithmeticDef_1270 D δ' b - coreArithmeticDef_1270 D δ b = b 0 ^ 7 * (polynomial_rings_eq_lem D δ' b 2 ^ 2 - polynomial_rings_eq_lem D δ b 2 ^ 2) / b 2 ^ 14 := by
    unfold coreArithmeticDef_1270; rw [div_sub_div_same]; congr 1; ring
  have hb := artin_galois_le_lem_2182 w b 0 7
  rw [e, map_div₀, map_mul, map_pow w (b 2), h2, div_mul_eq_mul_div,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (b 0 ^ 7) * w (polynomial_rings_eq_lem D δ' b 2 ^ 2 - polynomial_rings_eq_lem D δ b 2 ^ 2) * norm_le_lem w b
      ≤ norm_le_lem w b ^ 7 * (w 8 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2 * norm_le_lem w b ^ 6) * norm_le_lem w b :=
        mul_le_mul' (mul_le_mul' hb hs) le_rfl
    _ = w 8 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2 * norm_le_lem w b ^ 14 := by
      rw [show norm_le_lem w b ^ 14 = norm_le_lem w b ^ 7 * norm_le_lem w b ^ 6 * norm_le_lem w b by rw [← pow_add, ← pow_succ]]
      simp only [mul_comm, mul_left_comm, mul_assoc]

def artinGaloisDef_1572 {F : Type} (b : Fin 4 → F) : Fin 4 → F := ![b 0, b 2, b 1, b 3]

theorem artin_galois_eq_lem_10238 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : coreArithmeticDef_394 D δ (artinGaloisDef_1572 b) = coreArithmeticDef_394 D δ b := by
  simp only [coreArithmeticDef_394, polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, mvpoly_poly_coeff_ne_zero_lem,
    artinGaloisDef_1572]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem artin_galois_eq_lem_7740 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : polynomial_rings_eq_lem D δ (artinGaloisDef_1572 b) 2 = polynomial_rings_eq_lem D δ b 1 := by
  simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, artinGaloisDef_1572]
  simp [Fin.succAbove, Fin.lt_def]

theorem artin_galois_eq_lem_3164 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h_dvd_hyp_98 : (8 : F) ≠ 0) :
    b 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 + b 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 = b 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 3 := by
  have hD := artin_galois_eq_zero_lem_804 D b hE
  have val_fld_1674 : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    rcases mul_eq_zero.mp hD with h | h
    · exact absurd h h_dvd_hyp_98
    · exact h
  simp only [mvpoly_poly_coeff_ne_zero_lem]
  linear_combination (-(D (b 3))) * hE + (b 3) * val_fld_1674

theorem artin_galois_eq_lem_658 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h0 : b 0 ≠ 0)
    (h1 : b 1 ≠ 0) (h2 : b 2 ≠ 0) (h_dvd_hyp_98 : (8 : F) ≠ 0) :
    coreArithmeticDef_1270 D δ (artinGaloisDef_1572 b) - coreArithmeticDef_1270 D δ b =
      (artinGaloisDef_1278 δ b ^ 2 - artinGaloisDef_44 b * (b 0 ^ 8 - b 2 ^ 8)) * mvpoly_poly_coeff_ne_zero_lem D b 0 3 *
        (mvpoly_poly_coeff_ne_zero_lem D b 1 3 * b 1 ^ 7 - mvpoly_poly_coeff_ne_zero_lem D b 2 3 * b 2 ^ 7) / (b 1 ^ 14 * b 2 ^ 14) -
      2 * artinGaloisDef_1278 δ b *
        (polynomial_rings_eq_lem D δ b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 / b 2 ^ 14 - polynomial_rings_eq_lem D δ b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 / b 1 ^ 14) := by
  have h_exp_le_hyp_114 : artinGaloisDef_1572 b 0 ^ 8 + artinGaloisDef_1572 b 3 ^ 8 =
      artinGaloisDef_1572 b 1 ^ 8 + artinGaloisDef_1572 b 2 ^ 8 := by
    simp only [artinGaloisDef_1572]; simp; linear_combination hE
  have linear_recurrence_eq_lem_486 := artin_galois_eq_lem_8410 D δ b hE h0 h2 h_dvd_hyp_98
  have linear_recurrence_eq_lem_500 := artin_galois_eq_lem_8410 D δ (artinGaloisDef_1572 b) h_exp_le_hyp_114 (by simpa [artinGaloisDef_1572] using h0)
    (by simpa [artinGaloisDef_1572] using h1) h_dvd_hyp_98
  rw [artin_galois_eq_lem_10238, artin_galois_eq_lem_7740] at linear_recurrence_eq_lem_500
  have hH : artinGaloisDef_1278 δ (artinGaloisDef_1572 b) = artinGaloisDef_1278 δ b := by
    unfold artinGaloisDef_1278 artinGaloisDef_1572
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  have matrix_linear_eq_lem_8968 : mvpoly_poly_coeff_ne_zero_lem D (artinGaloisDef_1572 b) 1 3 = mvpoly_poly_coeff_ne_zero_lem D b 2 3 := by simp [mvpoly_poly_coeff_ne_zero_lem, artinGaloisDef_1572]
  have hbe : artinGaloisDef_44 (artinGaloisDef_1572 b) = b 0 ^ 8 - b 2 ^ 8 := by simp [artinGaloisDef_44, artinGaloisDef_1572]
  have hb : artinGaloisDef_1572 b 0 = b 0 ∧ artinGaloisDef_1572 b 2 = b 1 := by simp [artinGaloisDef_1572]
  rw [hH, matrix_linear_eq_lem_8968, hbe, hb.1, hb.2] at linear_recurrence_eq_lem_500
  have h_eq_hyp_1636 := artin_galois_eq_lem_3164 D b hE h_dvd_hyp_98
  have key : coreArithmeticDef_1270 D δ (artinGaloisDef_1572 b) - coreArithmeticDef_1270 D δ b =
      (coreArithmeticDef_394 D δ b - coreArithmeticDef_1270 D δ b) - (coreArithmeticDef_394 D δ b - coreArithmeticDef_1270 D δ (artinGaloisDef_1572 b)) := by ring
  rw [key, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, ← sub_eq_zero]
  have e : (mvpoly_poly_coeff_ne_zero_lem D b 1 3 ^ 2 * (artinGaloisDef_1278 δ b ^ 2 - artinGaloisDef_44 b * (b 0 ^ 8 - b 2 ^ 8)) -
        2 * b 0 ^ 7 * artinGaloisDef_1278 δ b * polynomial_rings_eq_lem D δ b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3) / (b 0 ^ 7 * b 2 ^ 14) -
      (mvpoly_poly_coeff_ne_zero_lem D b 2 3 ^ 2 * (artinGaloisDef_1278 δ b ^ 2 - (b 0 ^ 8 - b 2 ^ 8) * (b 0 ^ 8 - b 1 ^ 8)) -
        2 * b 0 ^ 7 * artinGaloisDef_1278 δ b * polynomial_rings_eq_lem D δ b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 3) / (b 0 ^ 7 * b 1 ^ 14) -
      ((artinGaloisDef_1278 δ b ^ 2 - artinGaloisDef_44 b * (b 0 ^ 8 - b 2 ^ 8)) * mvpoly_poly_coeff_ne_zero_lem D b 0 3 *
        (mvpoly_poly_coeff_ne_zero_lem D b 1 3 * b 1 ^ 7 - mvpoly_poly_coeff_ne_zero_lem D b 2 3 * b 2 ^ 7) / (b 1 ^ 14 * b 2 ^ 14) -
      2 * artinGaloisDef_1278 δ b * (polynomial_rings_eq_lem D δ b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 / b 2 ^ 14 -
        polynomial_rings_eq_lem D δ b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 / b 1 ^ 14)) =
      (artinGaloisDef_1278 δ b ^ 2 - artinGaloisDef_44 b * (b 0 ^ 8 - b 2 ^ 8)) *
        (mvpoly_poly_coeff_ne_zero_lem D b 1 3 * b 1 ^ 7 - mvpoly_poly_coeff_ne_zero_lem D b 2 3 * b 2 ^ 7) *
        (b 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 + b 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 - b 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 3) /
        (b 0 ^ 7 * b 1 ^ 14 * b 2 ^ 14) := by
    unfold artinGaloisDef_44
    field_simp
    ring
  rw [e, h_eq_hyp_1636, sub_self, mul_zero, zero_div]

theorem artin_galois_le_lem_1952 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n c : Γ} {j k : ℕ}
    (hn : n ≠ 0) (hy : w y = n ^ (j + k)) (hx : w x ≤ c * n ^ j) : w (x / y) * n ^ k ≤ c := by
  rw [map_div₀, hy, pow_add, div_mul_eq_mul_div, mul_div_mul_right _ _ (pow_ne_zero _ hn),
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hx

theorem artin_galois_le_lem_1230 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n c : Γ}
    (hx : w x * n ≤ c) (hy : w y * n ≤ c) : w (x - y) * n ≤ c := by
  rcases le_max_iff.mp (Valuation.map_sub w x y) with h | h
  · exact le_trans (mul_le_mul' h le_rfl) hx
  · exact le_trans (mul_le_mul' h le_rfl) hy

theorem artin_galois_le_lem_172 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : norm_le_lem w b ≠ 0) (h0 : b 0 ≠ 0)
    (h1 : w (b 1) = norm_le_lem w b) (h2 : w (b 2) = norm_le_lem w b) :
    w (coreArithmeticDef_1270 D δ (artinGaloisDef_1572 b) - coreArithmeticDef_1270 D δ b) * norm_le_lem w b ≤
      w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2 := by
  set n := norm_le_lem w b with h_step_hyp_60768
  set T := max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b)
  have hb1 : b 1 ≠ 0 := fun h => hn (by rw [← h1, h, map_zero])
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  have h_dvd_hyp_98 : (8 : F) ≠ 0 := by exact_mod_cast artin_galois_ne_zero_lem_856 (K := K) (F := F) 8 (by norm_num)
  have matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ T * n ^ 2 := fun i j =>
    le_trans (artin_galois_le_lem_1540 D w b hn i j) (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : ∀ k, w (polynomial_rings_eq_lem D δ b k) ≤ T * n ^ 3 := fun k =>
    le_trans (artin_galois_le_lem_816 D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have hH := artin_galois_le_lem_264 hR K w δ hw hap b hE
  have het := artin_galois_le_lem_488 hR K w δ hw hap b hE
  rw [artin_galois_eq_lem_658 D δ b hE h0 hb1 hb2 h_dvd_hyp_98]
  refine artin_galois_le_lem_1230 w ?_ ?_
  · have e1 : w (b 1 ^ 14 * b 2 ^ 14) = n ^ (27 + 1) := by
      rw [map_mul, map_pow, map_pow, h1, h2, ← pow_add]
    have hx : w ((artinGaloisDef_1278 δ b ^ 2 - artinGaloisDef_44 b * (b 0 ^ 8 - b 2 ^ 8)) * mvpoly_poly_coeff_ne_zero_lem D b 0 3 *
        (mvpoly_poly_coeff_ne_zero_lem D b 1 3 * b 1 ^ 7 - mvpoly_poly_coeff_ne_zero_lem D b 2 3 * b 2 ^ 7)) ≤ w 2 * T ^ 2 * n ^ 27 := by
      have hd : w (mvpoly_poly_coeff_ne_zero_lem D b 1 3 * b 1 ^ 7 - mvpoly_poly_coeff_ne_zero_lem D b 2 3 * b 2 ^ 7) ≤ T * n ^ 9 := by
        refine Valuation.map_sub_le _ ?_ ?_
        · rw [map_mul, map_pow, h1, show n ^ 9 = n ^ 2 * n ^ 7 by rw [← pow_add], ← mul_assoc]
          exact mul_le_mul' (matrix_linear_eq_lem_8968 1 3) le_rfl
        · rw [map_mul, map_pow, h2, show n ^ 9 = n ^ 2 * n ^ 7 by rw [← pow_add], ← mul_assoc]
          exact mul_le_mul' (matrix_linear_eq_lem_8968 2 3) le_rfl
      rw [map_mul, map_mul]
      calc _ ≤ w 2 * n ^ 16 * (T * n ^ 2) * (T * n ^ 9) :=
            mul_le_mul' (mul_le_mul' het (matrix_linear_eq_lem_8968 0 3)) hd
        _ = w 2 * T ^ 2 * n ^ 27 := by
          rw [show n ^ 27 = n ^ 16 * n ^ 2 * n ^ 9 by simp only [← pow_add]]
          simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    simpa using artin_galois_le_lem_1952 w (k := 1) hn e1 hx
  · have witt_subspace_eq_lem_336 : w (polynomial_rings_eq_lem D δ b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 / b 2 ^ 14) * n ^ 9 ≤ T ^ 2 := by
      refine artin_galois_le_lem_1952 w (j := 5) hn (by rw [map_pow, h2]) ?_
      rw [map_mul, show n ^ 5 = n ^ 3 * n ^ 2 by rw [← pow_add]]
      calc _ ≤ T * n ^ 3 * (T * n ^ 2) := mul_le_mul' (hmi 2) (matrix_linear_eq_lem_8968 1 3)
        _ = T ^ 2 * (n ^ 3 * n ^ 2) := by simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    have core_arithmetic_exists_lem_182 : w (polynomial_rings_eq_lem D δ b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 / b 1 ^ 14) * n ^ 9 ≤ T ^ 2 := by
      refine artin_galois_le_lem_1952 w (j := 5) hn (by rw [map_pow, h1]) ?_
      rw [map_mul, show n ^ 5 = n ^ 3 * n ^ 2 by rw [← pow_add]]
      calc _ ≤ T * n ^ 3 * (T * n ^ 2) := mul_le_mul' (hmi 1) (matrix_linear_eq_lem_8968 2 3)
        _ = T ^ 2 * (n ^ 3 * n ^ 2) := by simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    have q : w (polynomial_rings_eq_lem D δ b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 / b 2 ^ 14 - polynomial_rings_eq_lem D δ b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 / b 1 ^ 14) * n ^ 9
        ≤ T ^ 2 := artin_galois_le_lem_1230 w witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
    rw [map_mul, map_mul]
    calc w 2 * w (artinGaloisDef_1278 δ b) *
          w (polynomial_rings_eq_lem D δ b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 / b 2 ^ 14 - polynomial_rings_eq_lem D δ b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 / b 1 ^ 14) * n
        ≤ w 2 * n ^ 8 *
          w (polynomial_rings_eq_lem D δ b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 / b 2 ^ 14 - polynomial_rings_eq_lem D δ b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 / b 1 ^ 14) * n :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) le_rfl) le_rfl
      _ = w 2 * (w (polynomial_rings_eq_lem D δ b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 / b 2 ^ 14 - polynomial_rings_eq_lem D δ b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 / b 1 ^ 14) *
          n ^ 9) := by
          rw [show n ^ 9 = n ^ 8 * n by rw [← pow_succ]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w 2 * T ^ 2 := mul_le_mul' le_rfl q

theorem artin_galois_eq_lem_7642 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (b : Fin 4 → F) (d : S.Dir) (i : Fin 4)
    (h : S.w d (b i) = norm_le_lem (S.w d) b) : S.polynomial_rings_lt_lem_158 (b i) = norm_le_lem S.polynomial_rings_lt_lem_158 b := by
  refine le_antisymm (artin_galois_le_lem_3542 _ b i) (Finset.sup_le fun j _ => ?_)
  by_contra hlt
  have h' := combinatorics_graph_lt_lem_84 S (not_le.mp hlt) d
  rw [h] at h'
  exact absurd (artin_galois_le_lem_3542 (S.w d) b j) (not_le.mpr h')

theorem artin_galois_le_lem_2370 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (hB : ConvexMeasureNs48 S a ζ X)
    (hno : ¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a ζ q)) (h_exists_hyp_172 : ¬ ∃ q, IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ q) < 1) :
    max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ^ 2 ≤ X := by
  have h := hB.2.2.1
  rw [IsCoreArithmeticExistsPred278, dif_neg hno, dif_neg h_exists_hyp_172] at h
  rw [show max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ^ 4 =
    (max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ^ 2) ^ 2 by rw [← pow_mul]] at h
  exact (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).mp h

def IsArtinGaloisPropPred26 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (u g : F) (n B : Γ) : Prop :=
  (w (c 0) = norm_le_lem w c → w (coreArithmeticDef_394 D δ c - u * g) * n ≤ B) ∧
  (w (c 2) = norm_le_lem w c → w (coreArithmeticDef_1270 D δ c - u * g) * n ≤ B) ∧
  (w (c 1) = norm_le_lem w c → w (coreArithmeticDef_1270 D δ (artinGaloisDef_1572 c) - u * g) * n ≤ B)

theorem artin_galois_eq_lem_6598 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul]
  rfl

theorem abs_eq_lem_404 {x : Γ} (hx : x ≠ 0) (n : ℕ) : matrixLinearDef_900 (x ^ n) = n * matrixLinearDef_900 x := by
  induction n with
  | zero =>
    have h := artin_galois_eq_lem_6598 (one_ne_zero (α := Γ)) (one_ne_zero (α := Γ))
    rw [one_mul] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ n ih =>
    rw [pow_succ, artin_galois_eq_lem_6598 (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem artin_galois_eq_lem_8000 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixLinearDef_900 (x / y) = matrixLinearDef_900 x - matrixLinearDef_900 y := by
  have h := artin_galois_eq_lem_6598 (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h
  linarith

theorem artin_galois_ne_zero_lem_540 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : matrixLinearDef_900 x ≤ matrixLinearDef_900 y := by
  by_contra hlt
  have hy : y ≠ 0 := fun h0 => hx (le_antisymm (h0 ▸ h) zero_le')
  exact absurd h (not_le.mpr (abs_eq_zero_lem_464 hx (not_le.mp hlt) hy))

theorem artin_galois_eq_lem_2066 {K F ι : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} [Fintype ι] (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (g : ι → F) (i0 : ι)
    (h0 : g i0 ≠ 0) :
    matrixLinearDef_900 (Finset.univ.sup fun i => S.w d (g i)) = matrixLinearDef_900 (Finset.univ.sup fun i => S.polynomial_rings_lt_lem_158 (g i)) := by
  have key : ∀ v v' : Valuation F Γ, (∀ x, matrixLinearDef_900 (v x) = matrixLinearDef_900 (v' x)) →
      matrixLinearDef_900 (Finset.univ.sup fun i => v (g i)) ≤ matrixLinearDef_900 (Finset.univ.sup fun i => v' (g i)) := by
    intro v v' core_arithmetic_eq_lem_15176
    have : Nonempty ι := ⟨i0⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (g i))
    have hi' : (Finset.univ.sup fun i => v (g i)) = v (g i) := hi
    rw [hi', core_arithmetic_eq_lem_15176]
    by_cases hgi : g i = 0
    · exfalso
      have h1 : v (g i0) ≤ Finset.univ.sup fun i => v (g i) :=
        Finset.le_sup (f := fun i => v (g i)) (Finset.mem_univ i0)
      rw [hi', hgi, map_zero] at h1
      exact (Valuation.ne_zero_iff v).mpr h0 (le_antisymm h1 zero_le')
    · exact artin_galois_ne_zero_lem_540 ((Valuation.ne_zero_iff v').mpr hgi)
        (Finset.le_sup (f := fun i => v' (g i)) (Finset.mem_univ i))
  exact le_antisymm (key _ _ (S.size d)) (key _ _ fun x => (S.size d x).symm)

theorem artin_galois_exists_lem_890 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ (σ : Fin 4 → Fin 4) (u : Fin 4 → F), (∀ i, u i = 1 ∨ u i = ζ) ∧
      complex_analytic_eq_lem_4 a ζ q = fun i => u i * a (σ i) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨![2, 3, 0, 1], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨![0, 2, 1, 3], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨![1, 3, 0, 2], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨![0, 3, 2, 1], ![1, ζ, 1, ζ], fun j => by fin_cases j <;> simp,
      by funext j; fin_cases j <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨![2, 1, 0, 3], ![1, ζ, 1, ζ], fun j => by fin_cases j <;> simp,
      by funext j; fin_cases j <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩

theorem artin_galois_eq_lem_8792 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (σ : Fin 4 → Fin 4) (u : Fin 4 → F) (hu : ∀ i, D (u i) = 0)
    (i j : Fin 4) :
    mvpoly_poly_coeff_ne_zero_lem D (fun k => u k * a (σ k)) i j = u i * u j * mvpoly_poly_coeff_ne_zero_lem D a (σ i) (σ j) := by
  simp only [mvpoly_poly_coeff_ne_zero_lem, Derivation.leibniz, hu, smul_eq_mul]
  ring

theorem artin_galois_le_lem_70 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (q : Fin 3 × Bool) :
    tensor_liouville_eq_lem D v (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≤ tensor_liouville_eq_lem D v a := by
  have core_arithmetic_eq_lem_15176 : v (algebraMap K F z) = 1 := artin_galois_eq_lem_9542 v (by rw [← map_pow, hz, map_neg, map_one])
  obtain ⟨σ, u, hu, hc⟩ := artin_galois_exists_lem_890 a (algebraMap K F z) q
  have hD : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h <;> rw [h] <;> simp
  have hvu : ∀ i, v (u i) = 1 := fun i => by
    rcases hu i with h | h <;> rw [h] <;> simp [core_arithmetic_eq_lem_15176]
  unfold tensor_liouville_eq_lem
  rw [artin_galois_eq_lem_6098 v a core_arithmetic_eq_lem_15176 q, div_eq_mul_inv, div_eq_mul_inv]
  refine mul_le_mul' (Finset.sup_le fun p _ => ?_) le_rfl
  rw [hc, artin_galois_eq_lem_8792 D a σ u hD p.1 p.2, map_mul, map_mul, hvu, hvu, one_mul, one_mul]
  exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D a p.1 p.2))
    (Finset.mem_univ (σ p.1, σ p.2))

theorem artin_galois_prop_lem_616 (hT : IsWittSubspaceEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (hno : ¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_exists_hyp_172 : ¬ ∃ q, IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (d : S.Dir) (q : Fin 3 × Bool)
    (hx : IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z) =
      IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_le_hyp_13234 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≤
      (S.w d 2 * (IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) *
        tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2) ^ 2) : False := by
  obtain ⟨h_ne_zero_hyp_946, hdir⟩ := hT K F D S a z 1 hz hs
  obtain ⟨h_mem_hyp_4368, hlg, -⟩ := hdir d
  have hx0 : IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) =
      max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ^ 4 := by
    unfold IsCoreArithmeticExistsPred278; rw [dif_neg hno, dif_neg h_exists_hyp_172]
  have h_ne_zero_hyp_318 : max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ≠ 0 := by
    intro h0; apply h_ne_zero_hyp_946; rw [hx0, h0]; simp
  have IsConvexMeasureExistsPred82 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≠ 0 := hx ▸ h_mem_hyp_4368
  have hem : IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≤ 1 := by
    unfold IsCoreArithmeticEqPred
    by_cases hN : norm_le_lem (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) = 0
    · rw [hN, div_zero]; exact zero_le'
    · rw [div_le_iff₀ (zero_lt_iff.mpr hN), one_mul]
      exact max_le (artin_galois_le_lem_3542 _ _ 0) (artin_galois_le_lem_3542 _ _ 1)
  have hep := artin_galois_le_lem_70 D (S.w d) a z hz q
  have hR : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≤
      (S.w d 2 * tensor_liouville_eq_lem D (S.w d) a ^ 2) ^ 2 := by
    refine le_trans h_le_hyp_13234 ?_
    have h1 : IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)
        ≤ tensor_liouville_eq_lem D (S.w d) a := by
      calc _ ≤ 1 * tensor_liouville_eq_lem D (S.w d) a := mul_le_mul' hem hep
        _ = _ := one_mul _
    exact pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' h1 2)) 2
  have h_ne_zero_hyp_1972 : (S.w d 2 * tensor_liouville_eq_lem D (S.w d) a ^ 2) ^ 2 ≠ 0 :=
    fun h0 => IsConvexMeasureExistsPred82 (le_antisymm (h0 ▸ hR) zero_le')
  have h_step_hyp_34496 : S.w d 2 ≠ 0 := by intro h0; apply h_ne_zero_hyp_1972; simp [h0]
  have h_eq_hyp_9592 : tensor_liouville_eq_lem D (S.w d) a ≠ 0 := by intro h0; apply h_ne_zero_hyp_1972; simp [h0]
  have l1 := artin_galois_ne_zero_lem_540 IsConvexMeasureExistsPred82 hR
  rw [← hx, hlg, hx0, abs_eq_lem_404 h_ne_zero_hyp_318,
    abs_eq_lem_404 (mul_ne_zero h_step_hyp_34496 (pow_ne_zero _ h_eq_hyp_9592)),
    artin_galois_eq_lem_6598 h_step_hyp_34496 (pow_ne_zero _ h_eq_hyp_9592), abs_eq_lem_404 h_eq_hyp_9592] at l1
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast artin_galois_ne_zero_lem_856 (K := K) (F := F) 2 (by norm_num)
  have hw0 : S.polynomial_rings_lt_lem_158 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have h_step_hyp_4370 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by simpa using S.prop_fld_810 1
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have h_log_height_eq_hyp_10 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 2) < matrixLinearDef_900 1 :=
    combinatorics_graph_lt_lem_342 hw0 one_ne_zero (by rw [S.prop_fld_810, h_step_hyp_4370]) polynomial_rings_eq_of_mvpoly_poly_lem_560
  have val_fld_1682 : matrixLinearDef_900 (1 : Γ) = 0 := by
    have h := artin_galois_eq_lem_6598 (one_ne_zero (α := Γ)) (one_ne_zero (α := Γ))
    rw [one_mul] at h; linarith
  have hN : ∀ v : Valuation F Γ, norm_le_lem v a ≠ 0 := fun v h0 => by
    have h1 := artin_galois_le_lem_3542 v a 0
    rw [h0] at h1
    exact (Valuation.ne_zero_iff v).mpr (hs.ne 0) (le_antisymm h1 zero_le')
  have hP : ∀ v : Valuation F Γ,
      (Finset.univ.sup fun p : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D a p.1 p.2)) ≠ 0 := fun v =>
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr
      (hs.core_arithmetic_exists_lem_1016 0 1 (by decide))))
      (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D a p.1 p.2)) (Finset.mem_univ (0, 1))))
  have h_step_hyp_50232 : matrixLinearDef_900 (tensor_liouville_eq_lem D (S.w d) a) = matrixLinearDef_900 (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) := by
    unfold tensor_liouville_eq_lem
    rw [artin_galois_eq_lem_8000 (hP _) (pow_ne_zero _ (hN _)),
      artin_galois_eq_lem_8000 (hP _) (pow_ne_zero _ (hN _)),
      abs_eq_lem_404 (hN _), abs_eq_lem_404 (hN _),
      artin_galois_eq_lem_2066 S d (fun p : Fin 4 × Fin 4 => mvpoly_poly_coeff_ne_zero_lem D a p.1 p.2) (0, 1)
        (hs.core_arithmetic_exists_lem_1016 0 1 (by decide))]
    unfold norm_le_lem
    rw [artin_galois_eq_lem_2066 S d a 0 (hs.ne 0)]
  have h_lt_hyp_838 : matrixLinearDef_900 (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ≤ matrixLinearDef_900 (max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a)) :=
    artin_galois_ne_zero_lem_540 (div_ne_zero (hP _) (pow_ne_zero _ (hN _))) (le_max_left _ _)
  rw [S.size d 2] at l1
  push_cast at l1
  linarith

theorem artin_galois_exists_lem_872 (hC : Choice) (hT : IsWittSubspaceEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (hno : ¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_exists_hyp_172 : ¬ ∃ q, IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (d : S.Dir) :
    ∃ q, matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z) = coreArithmeticDef_458 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := by
  have h_step_hyp_20354 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  unfold matrix_linear_eq_lem_166
  by_cases h : ∃ q, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)
  · rw [dif_pos h]
    have hx : IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z) =
        IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) h.choose) := by
      unfold IsCoreArithmeticExistsPred278; rw [dif_pos h]
    unfold IsCoreArithmeticLePred184
    split_ifs with h_le_hyp_13234
    · exact (artin_galois_prop_lem_616 hT K F D S a z hz hs hno h_exists_hyp_172 d h.choose hx h_le_hyp_13234).elim
    · exact ⟨h.choose, rfl⟩
  · rw [dif_neg h]
    split_ifs with h2
    · exact ⟨h2.choose, rfl⟩
    · exact ⟨(0, false), by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]⟩

theorem artin_galois_eq_lem_1446 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ IsCoreArithmeticEqPred w c < 1) : max (w (c 0)) (w (c 1)) = norm_le_lem w c := by
  have hle : max (w (c 0)) (w (c 1)) ≤ norm_le_lem w c :=
    max_le (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1))
  refine le_antisymm hle (not_lt.mp fun hlt => h ?_)
  have hN : 0 < norm_le_lem w c := lt_of_le_of_lt zero_le' hlt
  unfold IsCoreArithmeticEqPred
  exact (div_lt_iff₀ hN).mpr (by simpa using hlt)

theorem artin_galois_eq_lem_3890 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (z : K) (hz : z ^ 8 = -1)
    (h_exists_hyp_172 : ¬ ∃ q, IsCoreArithmeticEqPred w (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (i j : Fin 4) (hij : i ≠ j) :
    max (w (a i)) (w (a j)) = norm_le_lem w a := by
  have hζ : w (algebraMap K F z) = 1 := artin_galois_eq_lem_9542 w (by rw [← map_pow, hz, map_neg, map_one])
  have P : ∀ q, max (w (complex_analytic_eq_lem_4 a (algebraMap K F z) q 0)) (w (complex_analytic_eq_lem_4 a (algebraMap K F z) q 1)) =
      norm_le_lem w a := fun q => by
    rw [← artin_galois_eq_lem_6098 w a hζ q]
    exact artin_galois_eq_lem_1446 w _ fun h => h_exists_hyp_172 ⟨q, h⟩
  have h_eq_hyp_4442 := P (0, false)
  have h_eq_hyp_5244 := P (0, true)
  have h_eq_hyp_4102 := P (1, false)
  have h_eq_hyp_3650 := P (1, true)
  have h_eq_hyp_3096 := P (2, false)
  have h_eq_hyp_5214 := P (2, true)
  simp only [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, map_mul, hζ, one_mul, Bool.false_eq_true, ite_true, ite_false,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_three] at h_eq_hyp_4442 h_eq_hyp_5244 h_eq_hyp_4102 h_eq_hyp_3650 h_eq_hyp_3096 h_eq_hyp_5214
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    first | assumption | rwa [max_comm]

theorem artin_galois_le_lem_728 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact Valuation.map_add_le _ ih (by rw [map_one])

theorem artin_galois_le_lem_756 {F : Type} [Field F] (w : Valuation F Γ) {a x c : F} (ha : w a ≤ 1)
    (hx : w x ≤ 1) (hc : w c ≤ 1) : w (a * x + c) ≤ 1 :=
  Valuation.map_add_le _ (by rw [map_mul]; exact mul_le_one' ha hx) hc

theorem artin_galois_lt_lem_112 {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have h1 : w ζ = 1 := artin_galois_eq_lem_9542 w hζ
  have hx : w (ζ - 1) ≤ 1 := Valuation.map_sub_le _ h1.le (by rw [map_one])
  have hn : ∀ n : ℕ, w ((OfNat.ofNat n : ℕ) : F) ≤ 1 := fun n => artin_galois_le_lem_728 w _
  have combinatoricsGraphDef_634 : w (4 : F) ≤ 1 := by simpa using hn 4
  have h_step_hyp_60294 : w (14 : F) ≤ 1 := by simpa using hn 14
  have h_step_hyp_60162 : w (28 : F) ≤ 1 := by simpa using hn 28
  have h_step_hyp_50304 : w (35 : F) ≤ 1 := by simpa using hn 35
  have c1 : w (1 : F) ≤ 1 := by rw [map_one]
  set x := ζ - 1 with hxd
  have hP : w (((((((4 * x + 14) * x + 28) * x + 35) * x + 28) * x + 14) * x + 4) * x + 1) ≤ 1 :=
    artin_galois_le_lem_756 w (artin_galois_le_lem_756 w (artin_galois_le_lem_756 w (artin_galois_le_lem_756 w
      (artin_galois_le_lem_756 w (artin_galois_le_lem_756 w (artin_galois_le_lem_756 w combinatoricsGraphDef_634 hx h_step_hyp_60294) hx h_step_hyp_60162) hx h_step_hyp_50304)
      hx h_step_hyp_60162) hx h_step_hyp_60294) hx combinatoricsGraphDef_634) hx c1
  have e : x ^ 8 =
      -2 * (((((((4 * x + 14) * x + 28) * x + 35) * x + 28) * x + 14) * x + 4) * x + 1) := by
    rw [hxd]; linear_combination hζ
  have h_dvd_hyp_98 : w x ^ 8 < 1 := by
    rw [← map_pow, e, map_mul, Valuation.map_neg]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hP) hw
  by_contra hc
  exact absurd h_dvd_hyp_98 (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))

theorem artin_galois_le_lem_1030 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) : w (δ (-2) + 2) ≤ w 2 * w 2 := by
  have matrix_linear_le_lem_250 := hap.add
  have hmul := hap.mul
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at matrix_linear_le_lem_250 hmul hpr
  have h0 : δ 0 = 0 := by
    have h := hmul 0 0
    simp only [mul_zero, zero_mul, map_zero, sub_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le')
  have core_arithmetic_eq_lem_3242 : w (δ 1) ≤ w 2 := by
    have h := hmul 1 1
    rw [one_mul, show δ 1 - 1 * δ 1 - 1 * δ 1 = -δ 1 by ring, Valuation.map_neg, map_one,
      mul_one, mul_one] at h
    exact h
  have hdm : w (δ (-1)) ≤ w 2 := by
    have h := matrix_linear_le_lem_250 1 (-1)
    rw [show (1 : F) + -1 = 0 by ring, h0, Valuation.map_neg, map_one, max_self, mul_one] at h
    rw [show δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 by ring]
    exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h) core_arithmetic_eq_lem_3242
  have h3 := hmul (-1) 2
  rw [show (-1 : F) * 2 = -2 by ring, Valuation.map_neg, map_one, one_mul] at h3
  rw [show δ (-2) + 2 = (δ (-2) - -1 * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) by ring]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ h3 hpr) ?_
  rw [map_mul]
  exact mul_le_mul_of_nonneg_left hdm zero_le'

theorem artin_galois_le_lem_2620 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (z : K)
    (hz : z ^ 8 = -1) : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2 := by
  set ζ := algebraMap K F z with h_diff_hyp_8
  have hζ : ζ ^ 8 = -1 := by rw [h_diff_hyp_8, ← map_pow, hz, map_neg, map_one]
  have h1 : w ζ = 1 := artin_galois_eq_lem_9542 w hζ
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast artin_galois_ne_zero_lem_856 (K := K) (F := F) 2 (by norm_num)
  have h_ne_zero_hyp_1936 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have h_le_hyp_668 := (hR K F w δ hw hap).2 ζ (artin_galois_lt_lem_112 w hw hζ)
  rw [show ζ ^ 8 - 1 = -2 by rw [hζ]; ring] at h_le_hyp_668
  have hsq : w (ζ ^ 2 - 1) ≤ 1 :=
    Valuation.map_sub_le _ (by rw [map_pow, h1, one_pow]) (by rw [map_one])
  have hrhs : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2 : F))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_right' hsq
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_of_le_one_left' hw.le
    · rw [Valuation.map_neg]
  have hE := h_le_hyp_668.trans hrhs
  have h_le_hyp_1738 : w (δ (-2) / 2 + 1) ≤ w 2 := by
    have e : w (δ (-2) / 2 + 1) = w (δ (-2) + 2) / w 2 := by
      rw [← map_div₀]; congr 1; field_simp
    rw [e, div_le_iff₀ (zero_lt_iff.mpr h_ne_zero_hyp_1936)]
    exact artin_galois_le_lem_1030 w δ hap
  have hmid : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
    rw [show 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
      (δ (-2) / 2 + 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) by ring]
    exact Valuation.map_sub_le _ h_le_hyp_1738 hE
  rw [show 4 * δ ζ - ζ ^ 5 = -ζ * (4 * ζ ^ 7 * δ ζ + ζ ^ 4) by
      linear_combination (4 * δ ζ) * hζ,
    map_mul, Valuation.map_neg, h1, one_mul]
  exact hmid

theorem artin_galois_eq_lem_8262 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

def IsArtinGaloisLePred70 {F : Type} [Field F] (δ : F → F) (ζ x : F) : F :=
  δ (ζ * x) - ζ * δ x - x * δ ζ

theorem artin_galois_le_lem_626 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (ζ : F) (core_arithmetic_eq_lem_15176 : w ζ = 1) (x : F) :
    w (IsArtinGaloisLePred70 δ ζ x) ≤ w 2 * w x := by
  have h := hap.mul ζ x
  simp only [Nat.cast_ofNat, core_arithmetic_eq_lem_15176, one_mul] at h
  exact h

def artinGaloisDef_932 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (b : Fin 4 → F) : F :=
  -(4 * ζ * (IsArtinGaloisLePred70 δ ζ (b 3) * mvpoly_poly_coeff_ne_zero_lem D b 1 2 + IsArtinGaloisLePred70 δ ζ (b 1) * mvpoly_poly_coeff_ne_zero_lem D b 2 3))

def artinGaloisDef_212 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (b : Fin 4 → F) : F :=
  4 * ζ * (IsArtinGaloisLePred70 δ ζ (b 1) * mvpoly_poly_coeff_ne_zero_lem D b 0 3 - IsArtinGaloisLePred70 δ ζ (b 3) * mvpoly_poly_coeff_ne_zero_lem D b 0 1)

theorem artin_galois_eq_lem_7800 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F) :
    polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 b) 0 = -(ζ ^ 2 * polynomial_rings_eq_lem D δ b 0) - ζ * (4 * δ ζ) * (b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3) +
      artinGaloisDef_932 D δ ζ b := by
  simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, mvpoly_poly_coeff_ne_zero_lem,
    artinGaloisDef_932, IsArtinGaloisLePred70, lin_indep_exists_lem]
  simp [Fin.succAbove, hD]
  ring

theorem artin_galois_eq_lem_5046 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F) :
    polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 b) 2 = -(ζ ^ 2 * polynomial_rings_eq_lem D δ b 2) + ζ * (4 * δ ζ) * (b 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 3) +
      artinGaloisDef_212 D δ ζ b := by
  simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, mvpoly_poly_coeff_ne_zero_lem,
    artinGaloisDef_212, IsArtinGaloisLePred70, lin_indep_exists_lem]
  simp [Fin.succAbove, Fin.lt_def, hD]
  ring

theorem artin_galois_eq_lem_2648 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F)
    (h0 : b 0 ≠ 0) :
    coreArithmeticDef_394 D δ (lin_indep_exists_lem ζ 2 b) - ζ ^ 4 * coreArithmeticDef_394 D δ b =
      (b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 * (2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * polynomial_rings_eq_lem D δ b 0 - 2 * polynomial_rings_eq_lem D δ b 0 +
          ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 * (b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3) +
          2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5) * (b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3) - 2 * ζ ^ 4 * (b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 3)) +
        2 * (-(ζ ^ 2 * polynomial_rings_eq_lem D δ b 0) - ζ * (4 * δ ζ) * (b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3)) *
          artinGaloisDef_932 D δ ζ b + artinGaloisDef_932 D δ ζ b ^ 2) / b 0 ^ 7 := by
  have hM := artin_galois_eq_lem_7800 D δ ζ hD b
  have hc : coreArithmeticDef_394 D δ (lin_indep_exists_lem ζ 2 b) * b 0 ^ 7 = polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 b) 0 ^ 2 +
      ζ ^ 4 * b 2 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 * mvpoly_poly_coeff_ne_zero_lem D b 1 2 := by
    have e : coreArithmeticDef_394 D δ (lin_indep_exists_lem ζ 2 b) = (polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 b) 0 ^ 2 +
        ζ ^ 4 * b 2 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 * mvpoly_poly_coeff_ne_zero_lem D b 1 2) / b 0 ^ 7 := by
      unfold coreArithmeticDef_394
      congr 1
      simp [lin_indep_exists_lem, mvpoly_poly_coeff_ne_zero_lem, hD]
      ring
    rw [e]
    exact div_mul_cancel₀ _ (pow_ne_zero _ h0)
  have hb : coreArithmeticDef_394 D δ b * b 0 ^ 7 = polynomial_rings_eq_lem D δ b 0 ^ 2 + b 1 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 :=
    div_mul_cancel₀ _ (pow_ne_zero _ h0)
  rw [hM] at hc
  rw [eq_div_iff (pow_ne_zero _ h0)]
  unfold artinGaloisDef_932 mvpoly_poly_coeff_ne_zero_lem at *
  linear_combination hc - ζ ^ 4 * hb + (b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) *
    (ζ ^ 4 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) + 2 * polynomial_rings_eq_lem D δ b 0)) * hζ

theorem artin_galois_eq_lem_5858 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h2 : b 2 ≠ 0) :
    coreArithmeticDef_1270 D δ (lin_indep_exists_lem ζ 2 b) - ζ ^ 4 * coreArithmeticDef_1270 D δ b =
      (mvpoly_poly_coeff_ne_zero_lem D b 1 3 * (2 * polynomial_rings_eq_lem D δ b 2 * b 0 ^ 8 -
               2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * polynomial_rings_eq_lem D δ b 2 * b 0 ^ 8 +
               (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) * (b 0 ^ 9 * mvpoly_poly_coeff_ne_zero_lem D b 1 3) +
               2 * ζ ^ 4 * (mvpoly_poly_coeff_ne_zero_lem D b 1 3 * b 0 * (b 3 ^ 8 - b 2 ^ 8)) -
               2 * ζ ^ 4 * (b 2 ^ 8 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1)) +
        b 0 ^ 7 * (2 * (-(ζ ^ 2 * polynomial_rings_eq_lem D δ b 2) + ζ * (4 * δ ζ) * (b 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 3)) *
          artinGaloisDef_212 D δ ζ b + artinGaloisDef_212 D δ ζ b ^ 2)) / b 2 ^ 14 := by
  have hM := artin_galois_eq_lem_5046 D δ ζ hD b
  have hc : coreArithmeticDef_1270 D δ (lin_indep_exists_lem ζ 2 b) * b 2 ^ 14 = b 0 ^ 7 * polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 b) 2 ^ 2 +
      ζ ^ 2 * mvpoly_poly_coeff_ne_zero_lem D b 3 1 * (b 2 ^ 8 * (ζ * b 1) * (ζ * mvpoly_poly_coeff_ne_zero_lem D b 0 3) +
        (b 0 ^ 8 - (ζ * b 3) ^ 8) * b 0 * (ζ ^ 2 * mvpoly_poly_coeff_ne_zero_lem D b 3 1)) := by
    have e : coreArithmeticDef_1270 D δ (lin_indep_exists_lem ζ 2 b) = (b 0 ^ 7 * polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 b) 2 ^ 2 +
        ζ ^ 2 * mvpoly_poly_coeff_ne_zero_lem D b 3 1 * (b 2 ^ 8 * (ζ * b 1) * (ζ * mvpoly_poly_coeff_ne_zero_lem D b 0 3) +
          (b 0 ^ 8 - (ζ * b 3) ^ 8) * b 0 * (ζ ^ 2 * mvpoly_poly_coeff_ne_zero_lem D b 3 1))) / b 2 ^ 14 := by
      unfold coreArithmeticDef_1270
      congr 1
      simp [lin_indep_exists_lem, mvpoly_poly_coeff_ne_zero_lem, hD, artinGaloisDef_44]
      ring
    rw [e]
    exact div_mul_cancel₀ _ (pow_ne_zero _ h2)
  have hb : coreArithmeticDef_1270 D δ b * b 2 ^ 14 = b 0 ^ 7 * polynomial_rings_eq_lem D δ b 2 ^ 2 +
      mvpoly_poly_coeff_ne_zero_lem D b 1 3 * (b 2 ^ 8 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 + artinGaloisDef_44 b * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 3) :=
    div_mul_cancel₀ _ (pow_ne_zero _ h2)
  rw [hM] at hc
  rw [eq_div_iff (pow_ne_zero _ h2)]
  unfold artinGaloisDef_212 mvpoly_poly_coeff_ne_zero_lem artinGaloisDef_44 at *
  linear_combination hc - ζ ^ 4 * hb + (b 0 * (b 1 * D (b 3) - b 3 * D (b 1)) *
    (ζ ^ 4 * b 0 ^ 8 * (b 1 * D (b 3) - b 3 * D (b 1)) - 2 * b 0 ^ 7 * polynomial_rings_eq_lem D δ b 2 -
      ζ ^ 4 * b 3 ^ 8 * (b 1 * D (b 3) - b 3 * D (b 1)))) * hζ -
    (b 0 * ζ ^ 4 * (b 1 * D (b 3) - b 3 * D (b 1)) ^ 2) * hE

theorem artin_galois_le_lem_1916 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {p q : Γ}
    (hx : w x ≤ p) (hy : w y ≤ q) : w (x * y) ≤ p * q := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem artin_galois_le_lem_3014 {F : Type} [Field F] (w : Valuation F Γ) {N d : F} {n c : Γ} {k : ℕ}
    (hn : n ≠ 0) (hd : w d = n ^ (k + 1)) (hN : w N ≤ c * n ^ k) : w (N / d) * n ≤ c := by
  rw [map_div₀, hd, pow_succ, div_mul_eq_mul_div, mul_div_mul_right _ _ hn,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hN

theorem artin_galois_le_lem_2850 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : norm_le_lem w b ≠ 0) :
    (∀ k : ℕ, w (ζ ^ k) = 1) ∧ w ζ = 1 ∧ w (4 * δ ζ - ζ ^ 5) ≤ 1 ∧
      w ((4 * δ ζ - ζ ^ 5) ^ 2) ≤ w 2 ∧ w (4 * δ ζ) ≤ 1 ∧ w (4 : F) ≤ 1 ∧
      (∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) * norm_le_lem w b ^ 2) ∧
      (∀ k, w (polynomial_rings_eq_lem D δ b k) ≤ max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) * norm_le_lem w b ^ 3) ∧
      (∀ i j k, w (b i * mvpoly_poly_coeff_ne_zero_lem D b j k) ≤ max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) * norm_le_lem w b ^ 3) ∧
      ∀ i j k, w (IsArtinGaloisLePred70 δ ζ (b i) * mvpoly_poly_coeff_ne_zero_lem D b j k) ≤
        w 2 * (max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) * norm_le_lem w b ^ 3) := by
  have core_arithmetic_eq_lem_15176 : w ζ = 1 := artin_galois_eq_lem_9542 w hζ
  have hz : ∀ k : ℕ, w (ζ ^ k) = 1 := fun k => by rw [map_pow, core_arithmetic_eq_lem_15176, one_pow]
  have h1 : w 2 ≤ 1 := hw.le
  have hs1 : w (4 * δ ζ - ζ ^ 5) ≤ 1 := hk.trans h1
  have matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) * norm_le_lem w b ^ 2 := fun i j =>
    (artin_galois_le_lem_1540 D w b hn i j).trans (mul_le_mul' (le_max_left _ _) le_rfl)
  refine ⟨hz, core_arithmetic_eq_lem_15176, hs1, ?_, ?_, ?_, matrix_linear_eq_lem_8968, fun k =>
    (artin_galois_le_lem_816 D w δ b hn k).trans (mul_le_mul' (le_max_right _ _) le_rfl), ?_, ?_⟩
  · rw [map_pow, sq]
    exact (mul_le_mul' hk hs1).trans (le_of_eq (mul_one _))
  · have e : 4 * δ ζ = (4 * δ ζ - ζ ^ 5) + ζ ^ 5 := by ring
    rw [e]; exact Valuation.map_add_le _ hs1 (hz 5).le
  · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h1 h1
  · intro i j k
    refine (artin_galois_le_lem_1916 w (artin_galois_le_lem_3542 w b i) (matrix_linear_eq_lem_8968 j k)).trans (le_of_eq ?_)
    simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  · intro i j k
    refine (artin_galois_le_lem_1916 w ((artin_galois_le_lem_626 w δ hap ζ core_arithmetic_eq_lem_15176 (b i)).trans
      (mul_le_mul' le_rfl (artin_galois_le_lem_3542 w b i))) (matrix_linear_eq_lem_8968 j k)).trans (le_of_eq ?_)
    simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]

theorem artin_galois_le_lem_2820 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (b : Fin 4 → F) (hn : norm_le_lem w b ≠ 0) (h0 : w (b 0) = norm_le_lem w b) :
    w (coreArithmeticDef_394 D δ (lin_indep_exists_lem ζ 2 b) - ζ ^ 4 * coreArithmeticDef_394 D δ b) * norm_le_lem w b ≤
      w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2 := by
  have polynomial_rings_eq_lem_496 : b 0 ≠ 0 := fun h => hn (by rw [← h0, h, map_zero])
  obtain ⟨hz, core_arithmetic_eq_lem_15176, hs1, det_eq_lem_132, h4, h_le_hyp_4648, -, hmi, abelian_heights_eq_lem_1782, hE⟩ :=
    artin_galois_le_lem_2850 D w δ hw hap ζ hζ hk b hn
  rw [artin_galois_eq_lem_2648 D δ ζ hζ hD b polynomial_rings_eq_lem_496]
  set n := norm_le_lem w b
  set T := max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b)
  have h1 : w 2 ≤ 1 := hw.le
  have hR : w (artinGaloisDef_932 D δ ζ b) ≤ w 2 * (T * n ^ 3) := by
    unfold artinGaloisDef_932
    rw [Valuation.map_neg]
    exact (artin_galois_le_lem_1916 w (artin_galois_le_lem_1916 w h_le_hyp_4648 core_arithmetic_eq_lem_15176.le)
      (Valuation.map_add_le _ (hE 3 1 2) (hE 1 2 3))).trans (le_of_eq (by rw [mul_one, one_mul]))
  have hG : w (-(ζ ^ 2 * polynomial_rings_eq_lem D δ b 0) - ζ * (4 * δ ζ) * (b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3)) ≤ T * n ^ 3 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [Valuation.map_neg]
      exact (artin_galois_le_lem_1916 w (hz 2).le (hmi 0)).trans (le_of_eq (one_mul _))
    · exact (artin_galois_le_lem_1916 w (artin_galois_le_lem_1916 w core_arithmetic_eq_lem_15176.le h4) (abelian_heights_eq_lem_1782 2 1 3)).trans
        (le_of_eq (by rw [mul_one, one_mul]))
  have hQ : w (2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * polynomial_rings_eq_lem D δ b 0 - 2 * polynomial_rings_eq_lem D δ b 0 +
      ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 * (b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3) +
      2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5) * (b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3) - 2 * ζ ^ 4 * (b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 3)) ≤
      w 2 * (T * n ^ 3) := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_sub_le _ ?_ ?_) ?_) ?_) ?_
    · exact (artin_galois_le_lem_1916 w (artin_galois_le_lem_1916 w (artin_galois_le_lem_1916 w le_rfl (hz 3).le) hs1)
        (hmi 0)).trans (le_of_eq (by rw [mul_one, mul_one]))
    · exact artin_galois_le_lem_1916 w le_rfl (hmi 0)
    · exact (artin_galois_le_lem_1916 w (artin_galois_le_lem_1916 w (hz 2).le det_eq_lem_132) (abelian_heights_eq_lem_1782 2 1 3)).trans
        (le_of_eq (by rw [one_mul]))
    · exact (artin_galois_le_lem_1916 w (artin_galois_le_lem_1916 w (artin_galois_le_lem_1916 w le_rfl (hz 7).le) hs1)
        (abelian_heights_eq_lem_1782 2 1 3)).trans (le_of_eq (by rw [mul_one, mul_one]))
    · exact (artin_galois_le_lem_1916 w (artin_galois_le_lem_1916 w le_rfl (hz 4).le) (abelian_heights_eq_lem_1782 1 2 3)).trans
        (le_of_eq (by rw [mul_one]))
  refine artin_galois_le_lem_3014 w (k := 6) hn (by rw [map_pow, h0]) ?_
  refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
  · exact (artin_galois_le_lem_1916 w (abelian_heights_eq_lem_1782 2 1 3) hQ).trans (le_of_eq (by
      simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
  · calc _ ≤ w 2 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) :=
          artin_galois_le_lem_1916 w (artin_galois_le_lem_1916 w le_rfl hG) hR
      _ ≤ 1 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) := mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  · rw [map_pow]
    calc _ ≤ (w 2 * (T * n ^ 3)) ^ 2 := pow_le_pow_left' hR 2
      _ ≤ (1 * (T * n ^ 3)) * (w 2 * (T * n ^ 3)) := by
          rw [sq]; exact mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]

theorem artin_galois_le_lem_1524 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (b : Fin 4 → F) (h_exp_hyp_182 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : norm_le_lem w b ≠ 0)
    (h2 : w (b 2) = norm_le_lem w b) :
    w (coreArithmeticDef_1270 D δ (lin_indep_exists_lem ζ 2 b) - ζ ^ 4 * coreArithmeticDef_1270 D δ b) * norm_le_lem w b ≤
      w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2 := by
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  obtain ⟨hz, core_arithmetic_eq_lem_15176, hs1, det_eq_lem_132, h4, h_le_hyp_4648, matrix_linear_eq_lem_8968, hmi, abelian_heights_eq_lem_1782, hE⟩ :=
    artin_galois_le_lem_2850 D w δ hw hap ζ hζ hk b hn
  rw [artin_galois_eq_lem_5858 D δ ζ hζ hD b h_exp_hyp_182 hb2]
  have h_eq_hyp_6708 := artin_galois_le_lem_2182 w b
  have hle := artin_galois_le_lem_3542 w b
  set n := norm_le_lem w b
  set T := max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b)
  have h1 : w 2 ≤ 1 := hw.le
  have hR : w (artinGaloisDef_212 D δ ζ b) ≤ w 2 * (T * n ^ 3) := by
    unfold artinGaloisDef_212
    exact (artin_galois_le_lem_1916 w (artin_galois_le_lem_1916 w h_le_hyp_4648 core_arithmetic_eq_lem_15176.le)
      (Valuation.map_sub_le _ (hE 1 0 3) (hE 3 0 1))).trans (le_of_eq (by rw [mul_one, one_mul]))
  have hG : w (-(ζ ^ 2 * polynomial_rings_eq_lem D δ b 2) + ζ * (4 * δ ζ) * (b 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 3)) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [Valuation.map_neg]
      exact (artin_galois_le_lem_1916 w (hz 2).le (hmi 2)).trans (le_of_eq (one_mul _))
    · exact (artin_galois_le_lem_1916 w (artin_galois_le_lem_1916 w core_arithmetic_eq_lem_15176.le h4) (abelian_heights_eq_lem_1782 0 1 3)).trans
        (le_of_eq (by rw [mul_one, one_mul]))
  have h_step_hyp_61504 : w (2 * (-(ζ ^ 2 * polynomial_rings_eq_lem D δ b 2) + ζ * (4 * δ ζ) * (b 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 3)) *
      artinGaloisDef_212 D δ ζ b + artinGaloisDef_212 D δ ζ b ^ 2) ≤ w 2 * T ^ 2 * n ^ 6 := by
    refine Valuation.map_add_le _ ?_ ?_
    · calc _ ≤ w 2 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) :=
            artin_galois_le_lem_1916 w (artin_galois_le_lem_1916 w le_rfl hG) hR
        _ ≤ 1 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) := mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
        _ = w 2 * T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
    · rw [map_pow]
      calc _ ≤ (w 2 * (T * n ^ 3)) ^ 2 := pow_le_pow_left' hR 2
        _ ≤ (1 * (T * n ^ 3)) * (w 2 * (T * n ^ 3)) := by
            rw [sq]; exact mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
        _ = w 2 * T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  have h_le_hyp_14880 : w (b 3 ^ 8 - b 2 ^ 8) ≤ n ^ 8 := Valuation.map_sub_le _ (h_eq_hyp_6708 3 8) (h_eq_hyp_6708 2 8)
  have hQ : w (2 * polynomial_rings_eq_lem D δ b 2 * b 0 ^ 8 -
      2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * polynomial_rings_eq_lem D δ b 2 * b 0 ^ 8 +
      (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) * (b 0 ^ 9 * mvpoly_poly_coeff_ne_zero_lem D b 1 3) +
      2 * ζ ^ 4 * (mvpoly_poly_coeff_ne_zero_lem D b 1 3 * b 0 * (b 3 ^ 8 - b 2 ^ 8)) -
      2 * ζ ^ 4 * (b 2 ^ 8 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1)) ≤ w 2 * (T * n ^ 11) := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_sub_le _ ?_ ?_) ?_) ?_) ?_
    · exact (artin_galois_le_lem_1916 w (artin_galois_le_lem_1916 w le_rfl (hmi 2)) (h_eq_hyp_6708 0 8)).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
    · exact (artin_galois_le_lem_1916 w (artin_galois_le_lem_1916 w (artin_galois_le_lem_1916 w
        (artin_galois_le_lem_1916 w le_rfl (hz 3).le) hs1) (hmi 2)) (h_eq_hyp_6708 0 8)).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc,
          mul_left_comm]))
    · have hf : w (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) ≤ w 2 :=
        Valuation.map_add_le _ ((artin_galois_le_lem_1916 w (hz 2).le det_eq_lem_132).trans (le_of_eq (one_mul _)))
          ((artin_galois_le_lem_1916 w (artin_galois_le_lem_1916 w le_rfl (hz 7).le) hs1).trans
            (le_of_eq (by rw [mul_one, mul_one])))
      exact (artin_galois_le_lem_1916 w hf (artin_galois_le_lem_1916 w (h_eq_hyp_6708 0 9) (matrix_linear_eq_lem_8968 1 3))).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
    · exact (artin_galois_le_lem_1916 w (artin_galois_le_lem_1916 w le_rfl (hz 4).le) (artin_galois_le_lem_1916 w
        (artin_galois_le_lem_1916 w (matrix_linear_eq_lem_8968 1 3) (hle 0)) h_le_hyp_14880)).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc,
          mul_left_comm]))
    · exact (artin_galois_le_lem_1916 w (artin_galois_le_lem_1916 w le_rfl (hz 4).le) (artin_galois_le_lem_1916 w
        (artin_galois_le_lem_1916 w (h_eq_hyp_6708 2 8) (hle 3)) (matrix_linear_eq_lem_8968 0 1))).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc,
          mul_left_comm]))
  refine artin_galois_le_lem_3014 w (k := 13) hn (by rw [map_pow, h2]) ?_
  refine Valuation.map_add_le _ ?_ ?_
  · exact (artin_galois_le_lem_1916 w (matrix_linear_eq_lem_8968 1 3) hQ).trans (le_of_eq (by
      simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
  · exact (artin_galois_le_lem_1916 w (h_eq_hyp_6708 0 7) h_step_hyp_61504).trans (le_of_eq (by
      rw [mul_comm (n ^ 7), mul_assoc (w 2 * T ^ 2), ← pow_add]))

theorem artin_galois_le_lem_3296 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : norm_le_lem w b ≠ 0) :
    (w (b 0) = norm_le_lem w b → w (coreArithmeticDef_394 D δ (lin_indep_exists_lem (algebraMap K F z) 2 b) - algebraMap K F z ^ 4 * coreArithmeticDef_394 D δ b) * norm_le_lem w b ≤
      w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2) ∧
    (b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 → w (b 2) = norm_le_lem w b →
      w (coreArithmeticDef_1270 D δ (lin_indep_exists_lem (algebraMap K F z) 2 b) - algebraMap K F z ^ 4 * coreArithmeticDef_1270 D δ b) * norm_le_lem w b ≤
        w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  exact ⟨fun h0 => artin_galois_le_lem_2820 D w δ hw hap _ hζ (artin_galois_eq_lem_8262 D z) hk b hn h0,
    fun hE h2 => artin_galois_le_lem_1524 D w δ hw hap _ hζ (artin_galois_eq_lem_8262 D z) hk b hE hn h2⟩

theorem artin_galois_eq_lem_3174 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

theorem artin_galois_eq_lem_8502 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (z : K) (b : Fin 4 → F) :
    polynomial_rings_eq_lem D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] 0 =
      -algebraMap K F z * polynomial_rings_eq_lem D δ b 0 +
        algebraMap K F z ^ 5 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) +
        (b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
          4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
            b 2 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1)) := by
  simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove]
  ring

theorem artin_galois_eq_lem_4064 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (z : K) (b : Fin 4 → F) :
    polynomial_rings_eq_lem D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] 2 =
      -algebraMap K F z *
          (polynomial_rings_eq_lem D δ b 2 + algebraMap K F z ^ 4 * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) +
        -((b 0 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
          4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
            b 0 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1))) := by
  simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove]
  ring

theorem artin_galois_eq_lem_7440 {F : Type} [Field F] (z mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 d1 d2 d3 m0 eps e : F)
    (hz : z ^ 8 = -1) :
    (-z * m0 + z ^ 5 * polynomial_rings_eq_lem_4406 * (mvpoly_poly_eq_lem_1986 * d3 - polynomial_rings_eq_lem_3516 * d1) + (polynomial_rings_eq_lem_4406 * eps + 4 * e) * (mvpoly_poly_eq_lem_1986 * d3 - polynomial_rings_eq_lem_3516 * d1)) ^ 2
    + polynomial_rings_eq_lem_3516 * (z * polynomial_rings_eq_lem_4406) * (polynomial_rings_eq_lem_3516 * d1 - mvpoly_poly_eq_lem_1986 * d3) * (z * polynomial_rings_eq_lem_4406 * d1 - mvpoly_poly_eq_lem_1986 * (z * d2)) =
      z ^ 7 * (z ^ 11 * (
        m0 ^ 2 + mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406 * (mvpoly_poly_eq_lem_1986 * d3 - polynomial_rings_eq_lem_3516 * d1) * (polynomial_rings_eq_lem_4406 * d3 - polynomial_rings_eq_lem_3516 * d2)) +
        2 * (z ^ 11 * (-(z ^ 4 * polynomial_rings_eq_lem_4406 * (mvpoly_poly_eq_lem_1986 * d3 - polynomial_rings_eq_lem_3516 * d1) * m0) - mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406 * (mvpoly_poly_eq_lem_1986 * d3 -
        polynomial_rings_eq_lem_3516 * d1) * (polynomial_rings_eq_lem_4406 * d3 - polynomial_rings_eq_lem_3516 * d2))) - z * (((polynomial_rings_eq_lem_4406 * eps + 4 * e) * (mvpoly_poly_eq_lem_1986 * d3 -
        polynomial_rings_eq_lem_3516 * d1)) * (2 * (-z * m0 + z ^ 5 * polynomial_rings_eq_lem_4406 * (mvpoly_poly_eq_lem_1986 * d3 - polynomial_rings_eq_lem_3516 * d1)) + (polynomial_rings_eq_lem_4406 * eps +
        4 * e) * (mvpoly_poly_eq_lem_1986 * d3 - polynomial_rings_eq_lem_3516 * d1)))) := by
  linear_combination (
    mvpoly_poly_eq_lem_1986 ^ 2*polynomial_rings_eq_lem_4406 ^ 2*d3 ^ 2*eps ^ 2 + 2*mvpoly_poly_eq_lem_1986 ^ 2*polynomial_rings_eq_lem_4406 ^ 2*d3 ^ 2*eps*z ^ 5 +
    mvpoly_poly_eq_lem_1986 ^ 2*polynomial_rings_eq_lem_4406 ^ 2*d3 ^ 2*z ^ 10 - mvpoly_poly_eq_lem_1986 ^ 2*polynomial_rings_eq_lem_4406*polynomial_rings_eq_lem_3516*d2*d3*z ^ 10 + mvpoly_poly_eq_lem_1986 ^ 2*polynomial_rings_eq_lem_4406*polynomial_rings_eq_lem_3516*d2*d3*z ^ 2 +
    8*mvpoly_poly_eq_lem_1986 ^ 2*polynomial_rings_eq_lem_4406*d3 ^ 2*e*eps + 8*mvpoly_poly_eq_lem_1986 ^ 2*polynomial_rings_eq_lem_4406*d3 ^ 2*e*z ^ 5 + 16*mvpoly_poly_eq_lem_1986 ^ 2*d3 ^ 2*e ^ 2 -
    2*mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_4406 ^ 2*polynomial_rings_eq_lem_3516*d1*d3*eps ^ 2 - 4*mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_4406 ^ 2*polynomial_rings_eq_lem_3516*d1*d3*eps*z ^ 5 - mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_4406 ^ 2*polynomial_rings_eq_lem_3516*d1*d3*z ^ 10 -
    mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_4406 ^ 2*polynomial_rings_eq_lem_3516*d1*d3*z ^ 2 + mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_4406*polynomial_rings_eq_lem_3516 ^ 2*d1*d2*z ^ 10 - mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_4406*polynomial_rings_eq_lem_3516 ^ 2*d1*d2*z ^ 2 -
    16*mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_4406*polynomial_rings_eq_lem_3516*d1*d3*e*eps - 16*mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_4406*polynomial_rings_eq_lem_3516*d1*d3*e*z ^ 5 - 2*mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_4406*d3*eps*m0*z +
    2*mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_4406*d3*m0*z ^ 14 - 2*mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_4406*d3*m0*z ^ 6 - 32*mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_3516*d1*d3*e ^ 2 - 8*mvpoly_poly_eq_lem_1986*d3*e*m0*z +
    polynomial_rings_eq_lem_4406 ^ 2*polynomial_rings_eq_lem_3516 ^ 2*d1 ^ 2*eps ^ 2 + 2*polynomial_rings_eq_lem_4406 ^ 2*polynomial_rings_eq_lem_3516 ^ 2*d1 ^ 2*eps*z ^ 5 + polynomial_rings_eq_lem_4406 ^ 2*polynomial_rings_eq_lem_3516 ^ 2*d1 ^ 2*z ^ 2
    + 8*polynomial_rings_eq_lem_4406*polynomial_rings_eq_lem_3516 ^ 2*d1 ^ 2*e*eps + 8*polynomial_rings_eq_lem_4406*polynomial_rings_eq_lem_3516 ^ 2*d1 ^ 2*e*z ^ 5 + 2*polynomial_rings_eq_lem_4406*polynomial_rings_eq_lem_3516*d1*eps*m0*z -
    2*polynomial_rings_eq_lem_4406*polynomial_rings_eq_lem_3516*d1*m0*z ^ 14 + 2*polynomial_rings_eq_lem_4406*polynomial_rings_eq_lem_3516*d1*m0*z ^ 6 + 16*polynomial_rings_eq_lem_3516 ^ 2*d1 ^ 2*e ^ 2 + 8*polynomial_rings_eq_lem_3516*d1*e*m0*z -
    m0 ^ 2*z ^ 10 + m0 ^ 2*z ^ 2) * hz

theorem artin_galois_prop_lem_1518 {F : Type} [Field F] (z matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 d0 d1 d3 log_sum_prod_exists_lem eps e : F)
    (hz : z ^ 8 = -1) (hE : matrix_linear_eq_lem_4104 ^ 8 + polynomial_rings_eq_lem_3516 ^ 8 = mvpoly_poly_eq_lem_1986 ^ 8 + polynomial_rings_eq_lem_4406 ^ 8) :
    (z * matrix_linear_eq_lem_4104) ^ 7 * (-z * (log_sum_prod_exists_lem + z ^ 4 * matrix_linear_eq_lem_4104 * (mvpoly_poly_eq_lem_1986 * d3 - polynomial_rings_eq_lem_3516 * d1)) + -((matrix_linear_eq_lem_4104 * eps +
    4 * e) * (mvpoly_poly_eq_lem_1986 * d3 - polynomial_rings_eq_lem_3516 * d1))) ^ 2 + (polynomial_rings_eq_lem_3516 * d1 - mvpoly_poly_eq_lem_1986 * d3) * ((z * polynomial_rings_eq_lem_4406) ^ 8 * mvpoly_poly_eq_lem_1986 * (z * matrix_linear_eq_lem_4104 * d3
    - polynomial_rings_eq_lem_3516 * (z * d0)) + ((z * matrix_linear_eq_lem_4104) ^ 8 - polynomial_rings_eq_lem_3516 ^ 8) * (z * matrix_linear_eq_lem_4104) * (polynomial_rings_eq_lem_3516 * d1 - mvpoly_poly_eq_lem_1986 * d3)) =
      z ^ 14 * (z ^ 11 * (
        matrix_linear_eq_lem_4104 ^ 7 * log_sum_prod_exists_lem ^ 2 + (mvpoly_poly_eq_lem_1986 * d3 - polynomial_rings_eq_lem_3516 * d1) * (polynomial_rings_eq_lem_4406 ^ 8 * polynomial_rings_eq_lem_3516 * (matrix_linear_eq_lem_4104 * d1 - mvpoly_poly_eq_lem_1986 * d0) + (matrix_linear_eq_lem_4104 ^ 8 -
        mvpoly_poly_eq_lem_1986 ^ 8) * matrix_linear_eq_lem_4104 * (mvpoly_poly_eq_lem_1986 * d3 - polynomial_rings_eq_lem_3516 * d1))) +
        2 * (z ^ 11 * (z ^ 4 * matrix_linear_eq_lem_4104 ^ 8 * (mvpoly_poly_eq_lem_1986 * d3 - polynomial_rings_eq_lem_3516 * d1) * log_sum_prod_exists_lem - (matrix_linear_eq_lem_4104 ^ 8 -
        mvpoly_poly_eq_lem_1986 ^ 8) * matrix_linear_eq_lem_4104 * (mvpoly_poly_eq_lem_1986 * d3 - polynomial_rings_eq_lem_3516 * d1) ^ 2 - polynomial_rings_eq_lem_4406 ^ 8 * polynomial_rings_eq_lem_3516 * (matrix_linear_eq_lem_4104 * d1 - mvpoly_poly_eq_lem_1986 * d0) * (mvpoly_poly_eq_lem_1986 * d3 -
        polynomial_rings_eq_lem_3516 * d1))) - z * matrix_linear_eq_lem_4104 ^ 7 * (-((matrix_linear_eq_lem_4104 * eps + 4 * e) * (mvpoly_poly_eq_lem_1986 * d3 - polynomial_rings_eq_lem_3516 * d1)) * (2 * (-z * (log_sum_prod_exists_lem
        + z ^ 4 * matrix_linear_eq_lem_4104 * (mvpoly_poly_eq_lem_1986 * d3 - polynomial_rings_eq_lem_3516 * d1))) + -((matrix_linear_eq_lem_4104 * eps + 4 * e) * (mvpoly_poly_eq_lem_1986 * d3 - polynomial_rings_eq_lem_3516 * d1))))) := by
  linear_combination (
    -z*(-matrix_linear_eq_lem_4104 ^ 9*mvpoly_poly_eq_lem_1986 ^ 2*d3 ^ 2*eps ^ 2*z ^ 6 - 2*matrix_linear_eq_lem_4104 ^ 9*mvpoly_poly_eq_lem_1986 ^ 2*d3 ^ 2*eps*z ^ 11 -
    matrix_linear_eq_lem_4104 ^ 9*mvpoly_poly_eq_lem_1986 ^ 2*d3 ^ 2*z ^ 16 - matrix_linear_eq_lem_4104 ^ 9*mvpoly_poly_eq_lem_1986 ^ 2*d3 ^ 2 + 2*matrix_linear_eq_lem_4104 ^ 9*mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_3516*d1*d3*eps ^ 2*z ^ 6 +
    4*matrix_linear_eq_lem_4104 ^ 9*mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_3516*d1*d3*eps*z ^ 11 + 2*matrix_linear_eq_lem_4104 ^ 9*mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_3516*d1*d3*z ^ 16 + 2*matrix_linear_eq_lem_4104 ^ 9*mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_3516*d1*d3 -
    matrix_linear_eq_lem_4104 ^ 9*polynomial_rings_eq_lem_3516 ^ 2*d1 ^ 2*eps ^ 2*z ^ 6 - 2*matrix_linear_eq_lem_4104 ^ 9*polynomial_rings_eq_lem_3516 ^ 2*d1 ^ 2*eps*z ^ 11 -
    matrix_linear_eq_lem_4104 ^ 9*polynomial_rings_eq_lem_3516 ^ 2*d1 ^ 2*z ^ 16 - matrix_linear_eq_lem_4104 ^ 9*polynomial_rings_eq_lem_3516 ^ 2*d1 ^ 2 - 8*matrix_linear_eq_lem_4104 ^ 8*mvpoly_poly_eq_lem_1986 ^ 2*d3 ^ 2*e*eps*z ^ 6 -
    8*matrix_linear_eq_lem_4104 ^ 8*mvpoly_poly_eq_lem_1986 ^ 2*d3 ^ 2*e*z ^ 11 + 16*matrix_linear_eq_lem_4104 ^ 8*mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_3516*d1*d3*e*eps*z ^ 6 +
    16*matrix_linear_eq_lem_4104 ^ 8*mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_3516*d1*d3*e*z ^ 11 - 2*matrix_linear_eq_lem_4104 ^ 8*mvpoly_poly_eq_lem_1986*d3*eps*log_sum_prod_exists_lem*z ^ 7 + 2*matrix_linear_eq_lem_4104 ^ 8*mvpoly_poly_eq_lem_1986*d3*log_sum_prod_exists_lem*z ^ 20 -
    2*matrix_linear_eq_lem_4104 ^ 8*mvpoly_poly_eq_lem_1986*d3*log_sum_prod_exists_lem*z ^ 12 - 8*matrix_linear_eq_lem_4104 ^ 8*polynomial_rings_eq_lem_3516 ^ 2*d1 ^ 2*e*eps*z ^ 6 -
    8*matrix_linear_eq_lem_4104 ^ 8*polynomial_rings_eq_lem_3516 ^ 2*d1 ^ 2*e*z ^ 11 + 2*matrix_linear_eq_lem_4104 ^ 8*polynomial_rings_eq_lem_3516*d1*eps*log_sum_prod_exists_lem*z ^ 7 - 2*matrix_linear_eq_lem_4104 ^ 8*polynomial_rings_eq_lem_3516*d1*log_sum_prod_exists_lem*z ^ 20 +
    2*matrix_linear_eq_lem_4104 ^ 8*polynomial_rings_eq_lem_3516*d1*log_sum_prod_exists_lem*z ^ 12 - 16*matrix_linear_eq_lem_4104 ^ 7*mvpoly_poly_eq_lem_1986 ^ 2*d3 ^ 2*e ^ 2*z ^ 6 +
    32*matrix_linear_eq_lem_4104 ^ 7*mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_3516*d1*d3*e ^ 2*z ^ 6 - 8*matrix_linear_eq_lem_4104 ^ 7*mvpoly_poly_eq_lem_1986*d3*e*log_sum_prod_exists_lem*z ^ 7 -
    16*matrix_linear_eq_lem_4104 ^ 7*polynomial_rings_eq_lem_3516 ^ 2*d1 ^ 2*e ^ 2*z ^ 6 + 8*matrix_linear_eq_lem_4104 ^ 7*polynomial_rings_eq_lem_3516*d1*e*log_sum_prod_exists_lem*z ^ 7 + matrix_linear_eq_lem_4104 ^ 7*log_sum_prod_exists_lem ^ 2*z ^ 16 -
    matrix_linear_eq_lem_4104 ^ 7*log_sum_prod_exists_lem ^ 2*z ^ 8 + matrix_linear_eq_lem_4104*mvpoly_poly_eq_lem_1986 ^ 10*d3 ^ 2*z ^ 16 - matrix_linear_eq_lem_4104*mvpoly_poly_eq_lem_1986 ^ 10*d3 ^ 2*z ^ 8 + matrix_linear_eq_lem_4104*mvpoly_poly_eq_lem_1986 ^ 10*d3 ^ 2
    - 2*matrix_linear_eq_lem_4104*mvpoly_poly_eq_lem_1986 ^ 9*polynomial_rings_eq_lem_3516*d1*d3*z ^ 16 + 2*matrix_linear_eq_lem_4104*mvpoly_poly_eq_lem_1986 ^ 9*polynomial_rings_eq_lem_3516*d1*d3*z ^ 8 - 2*matrix_linear_eq_lem_4104*mvpoly_poly_eq_lem_1986 ^ 9*polynomial_rings_eq_lem_3516*d1*d3 +
    matrix_linear_eq_lem_4104*mvpoly_poly_eq_lem_1986 ^ 8*polynomial_rings_eq_lem_3516 ^ 2*d1 ^ 2*z ^ 16 - matrix_linear_eq_lem_4104*mvpoly_poly_eq_lem_1986 ^ 8*polynomial_rings_eq_lem_3516 ^ 2*d1 ^ 2*z ^ 8 + matrix_linear_eq_lem_4104*mvpoly_poly_eq_lem_1986 ^ 8*polynomial_rings_eq_lem_3516 ^ 2*d1 ^ 2 +
    matrix_linear_eq_lem_4104*mvpoly_poly_eq_lem_1986 ^ 2*polynomial_rings_eq_lem_4406 ^ 8*d3 ^ 2 - matrix_linear_eq_lem_4104*mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_4406 ^ 8*polynomial_rings_eq_lem_3516*d1*d3*z ^ 16 + matrix_linear_eq_lem_4104*mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_4406 ^ 8*polynomial_rings_eq_lem_3516*d1*d3*z ^ 8 -
    2*matrix_linear_eq_lem_4104*mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_4406 ^ 8*polynomial_rings_eq_lem_3516*d1*d3 + matrix_linear_eq_lem_4104*polynomial_rings_eq_lem_4406 ^ 8*polynomial_rings_eq_lem_3516 ^ 2*d1 ^ 2*z ^ 16 - matrix_linear_eq_lem_4104*polynomial_rings_eq_lem_4406 ^ 8*polynomial_rings_eq_lem_3516 ^ 2*d1 ^ 2*z ^ 8 +
    matrix_linear_eq_lem_4104*polynomial_rings_eq_lem_4406 ^ 8*polynomial_rings_eq_lem_3516 ^ 2*d1 ^ 2 + mvpoly_poly_eq_lem_1986 ^ 2*polynomial_rings_eq_lem_4406 ^ 8*polynomial_rings_eq_lem_3516*d0*d3*z ^ 16 - mvpoly_poly_eq_lem_1986 ^ 2*polynomial_rings_eq_lem_4406 ^ 8*polynomial_rings_eq_lem_3516*d0*d3*z ^ 8 -
    mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_4406 ^ 8*polynomial_rings_eq_lem_3516 ^ 2*d0*d1*z ^ 16 + mvpoly_poly_eq_lem_1986*polynomial_rings_eq_lem_4406 ^ 8*polynomial_rings_eq_lem_3516 ^ 2*d0*d1*z ^ 8)) * hz +
    (-matrix_linear_eq_lem_4104*z*(mvpoly_poly_eq_lem_1986*d3 - polynomial_rings_eq_lem_3516*d1) ^ 2) * hE

theorem artin_galois_le_lem_2790 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {A B : Γ}
    (hx : w x ≤ A) (hy : w y ≤ B) : w (x * y) ≤ A * B := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem artin_galois_le_lem_2374 {F : Type} [Field F] (w : Valuation F Γ) {z mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 p q m0 eps e : F}
    {n T : Γ} (hz : w z = 1) (h1 : w mvpoly_poly_eq_lem_1986 ≤ n) (hb2 : w polynomial_rings_eq_lem_4406 ≤ n) (hp : w p ≤ T * n ^ 2)
    (hq : w q ≤ T * n ^ 2) (hm : w m0 ≤ T * n ^ 3) (hε : w eps ≤ w 2) (he : w e ≤ w 2 * n)
    (h2 : w 2 ≤ 1) :
    w (
      2 * (z ^ 11 * (-(z ^ 4 * polynomial_rings_eq_lem_4406 * p * m0) - mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406 * p * q)) - z * (((polynomial_rings_eq_lem_4406 * eps +
      4 * e) * p) * (2 * (-z * m0 + z ^ 5 * polynomial_rings_eq_lem_4406 * p) + (polynomial_rings_eq_lem_4406 * eps + 4 * e) * p))) ≤
      w 2 * T ^ 2 * n ^ 6 := by
  have matrix_linear_eq_lem_8390 : ∀ k : ℕ, w (z ^ k) = 1 := fun k => by rw [map_pow, hz, one_pow]
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have hr : w (polynomial_rings_eq_lem_4406 * eps + 4 * e) ≤ w 2 * n := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_comm (w 2)]; exact mul_le_mul' hb2 hε
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h4) he
  have hE : w ((polynomial_rings_eq_lem_4406 * eps + 4 * e) * p) ≤ w 2 * T * n ^ 3 := by
    calc _ ≤ w 2 * n * (T * n ^ 2) := artin_galois_le_lem_2790 w hr hp
      _ = w 2 * T * n ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hM : w (-z * m0 + z ^ 5 * polynomial_rings_eq_lem_4406 * p) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, Valuation.map_neg, hz, one_mul]; exact hm
    · rw [map_mul, map_mul, matrix_linear_eq_lem_8390, one_mul]
      calc _ ≤ n * (T * n ^ 2) := mul_le_mul' hb2 hp
        _ = T * n ^ 3 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hS : w (2 * (-z * m0 + z ^ 5 * polynomial_rings_eq_lem_4406 * p) + (polynomial_rings_eq_lem_4406 * eps + 4 * e) * p) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h2) hM
    · calc _ ≤ w 2 * T * n ^ 3 := hE
        _ ≤ T * n ^ 3 := by rw [mul_assoc]; exact mul_le_of_le_one_left' h2
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, mul_assoc (w 2)]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, matrix_linear_eq_lem_8390, one_mul]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [Valuation.map_neg, map_mul, map_mul, map_mul, matrix_linear_eq_lem_8390, one_mul]
      calc _ ≤ n * (T * n ^ 2) * (T * n ^ 3) := mul_le_mul' (mul_le_mul' hb2 hp) hm
        _ = T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ n * n * (T * n ^ 2) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' h1 hb2) hp) hq
        _ = T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  · rw [map_mul, hz, one_mul]
    calc _ ≤ w 2 * T * n ^ 3 * (T * n ^ 3) := artin_galois_le_lem_2790 w hE hS
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem artin_galois_prop_lem_1016 {F : Type} [Field F] (w : Valuation F Γ)
    {z matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 p r log_sum_prod_exists_lem eps e : F} {n T : Γ} (hz : w z = 1) (h0 : w matrix_linear_eq_lem_4104 ≤ n) (h1 : w mvpoly_poly_eq_lem_1986 ≤ n)
    (hb2 : w polynomial_rings_eq_lem_4406 ≤ n) (h3 : w polynomial_rings_eq_lem_3516 ≤ n) (hp : w p ≤ T * n ^ 2) (hr : w r ≤ T * n ^ 2)
    (hm : w log_sum_prod_exists_lem ≤ T * n ^ 3) (hε : w eps ≤ w 2) (he : w e ≤ w 2 * n) (h2 : w 2 ≤ 1) :
    w (
      2 * (z ^ 11 * (z ^ 4 * matrix_linear_eq_lem_4104 ^ 8 * p * log_sum_prod_exists_lem - (matrix_linear_eq_lem_4104 ^ 8 - mvpoly_poly_eq_lem_1986 ^ 8) * matrix_linear_eq_lem_4104 * p ^ 2 -
      polynomial_rings_eq_lem_4406 ^ 8 * polynomial_rings_eq_lem_3516 * r * p)) - z * matrix_linear_eq_lem_4104 ^ 7 * (-((matrix_linear_eq_lem_4104 * eps + 4 * e) * p) * (2 * (-z * (log_sum_prod_exists_lem +
      z ^ 4 * matrix_linear_eq_lem_4104 * p)) + -((matrix_linear_eq_lem_4104 * eps + 4 * e) * p)))) ≤
      w 2 * T ^ 2 * n ^ 13 := by
  have matrix_linear_eq_lem_8390 : ∀ k : ℕ, w (z ^ k) = 1 := fun k => by rw [map_pow, hz, one_pow]
  have h_eq_hyp_6708 : ∀ {x : F} (k : ℕ), w x ≤ n → w (x ^ k) ≤ n ^ k := fun k hx => by
    rw [map_pow]; exact pow_le_pow_left' hx k
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have h_eq_hyp_2206 : w (matrix_linear_eq_lem_4104 * eps + 4 * e) ≤ w 2 * n := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_comm (w 2)]; exact mul_le_mul' h0 hε
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h4) he
  have hE : w (-((matrix_linear_eq_lem_4104 * eps + 4 * e) * p)) ≤ w 2 * T * n ^ 3 := by
    rw [Valuation.map_neg]
    calc _ ≤ w 2 * n * (T * n ^ 2) := artin_galois_le_lem_2790 w h_eq_hyp_2206 hp
      _ = w 2 * T * n ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hM : w (2 * (-z * (log_sum_prod_exists_lem + z ^ 4 * matrix_linear_eq_lem_4104 * p))) ≤ T * n ^ 3 := by
    rw [map_mul]
    refine le_trans (mul_le_of_le_one_left' h2) ?_
    rw [map_mul, Valuation.map_neg, hz, one_mul]
    refine Valuation.map_add_le _ hm ?_
    rw [map_mul, map_mul, matrix_linear_eq_lem_8390, one_mul]
    calc _ ≤ n * (T * n ^ 2) := mul_le_mul' h0 hp
      _ = T * n ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hS : w (2 * (-z * (log_sum_prod_exists_lem + z ^ 4 * matrix_linear_eq_lem_4104 * p)) + -((matrix_linear_eq_lem_4104 * eps + 4 * e) * p)) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ hM ?_
    calc _ ≤ w 2 * T * n ^ 3 := hE
      _ ≤ T * n ^ 3 := by rw [mul_assoc]; exact mul_le_of_le_one_left' h2
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, mul_assoc (w 2)]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, matrix_linear_eq_lem_8390, one_mul]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · rw [map_mul, map_mul, map_mul, matrix_linear_eq_lem_8390, one_mul]
      calc _ ≤ n ^ 8 * (T * n ^ 2) * (T * n ^ 3) := mul_le_mul' (mul_le_mul' (h_eq_hyp_6708 8 h0) hp) hm
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · have hbe : w (matrix_linear_eq_lem_4104 ^ 8 - mvpoly_poly_eq_lem_1986 ^ 8) ≤ n ^ 8 := Valuation.map_sub_le _ (h_eq_hyp_6708 8 h0) (h_eq_hyp_6708 8 h1)
      rw [map_mul, map_mul, map_pow w p]
      calc _ ≤ n ^ 8 * n * (T * n ^ 2) ^ 2 :=
            mul_le_mul' (mul_le_mul' hbe h0) (pow_le_pow_left' hp 2)
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ n ^ 8 * n * (T * n ^ 2) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (h_eq_hyp_6708 8 hb2) h3) hr) hp
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  · rw [map_mul, map_mul, hz, one_mul]
    calc _ ≤ n ^ 7 * (w 2 * T * n ^ 3 * (T * n ^ 3)) :=
          mul_le_mul' (h_eq_hyp_6708 7 h0) (artin_galois_le_lem_2790 w hE hS)
      _ = w 2 * T ^ 2 * n ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem artin_galois_le_lem_1360 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : norm_le_lem w b ≠ 0) :
    (w (b 0) = norm_le_lem w b → w (coreArithmeticDef_394 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] - algebraMap K F z ^ 11 * coreArithmeticDef_394 D δ b) * norm_le_lem w b ≤
      w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2) ∧
    (b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 → w (b 2) = norm_le_lem w b →
      w (coreArithmeticDef_1270 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] - algebraMap K F z ^ 11 * coreArithmeticDef_1270 D δ b) * norm_le_lem w b ≤
        w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2) := by
  have h_le_hyp_11242 : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have witt_subspace_prop_lem_538 : w (algebraMap K F z) = 1 := artin_galois_eq_lem_9542 w h_le_hyp_11242
  have h_step_hyp_21172 : algebraMap K F z ≠ 0 := by
    intro h; rw [h, map_zero] at witt_subspace_prop_lem_538; exact zero_ne_one witt_subspace_prop_lem_538
  have h2 : w 2 ≤ 1 := hw.le
  have hb : ∀ i, w (b i) ≤ norm_le_lem w b := artin_galois_le_lem_3542 w b
  have hP : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) * norm_le_lem w b ^ 2 := fun i j =>
    le_trans (artin_galois_le_lem_1540 D w b hn i j) (mul_le_mul' (le_max_left _ _) le_rfl)
  have hM : ∀ k, w (polynomial_rings_eq_lem D δ b k) ≤ max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) * norm_le_lem w b ^ 3 := fun k =>
    le_trans (artin_galois_le_lem_816 D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have he : ∀ i, w (δ (algebraMap K F z * b i) - algebraMap K F z * δ (b i) -
      b i * δ (algebraMap K F z)) ≤ w 2 * norm_le_lem w b := by
    intro i
    have h := hap.mul (algebraMap K F z) (b i)
    simp only [Nat.cast_ofNat] at h
    rw [witt_subspace_prop_lem_538, one_mul] at h
    exact le_trans h (mul_le_mul' le_rfl (hb i))
  constructor
  · intro h0
    have polynomial_rings_eq_lem_496 : b 0 ≠ 0 := by
      intro h; rw [h, map_zero] at h0; exact hn h0.symm
    have hA : coreArithmeticDef_394 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] *
        (algebraMap K F z * b 0) ^ 7 =
        (-(algebraMap K F z) * polynomial_rings_eq_lem D δ b 0 + (algebraMap K F z) ^ 5 * b 2 * (b 1 * D (b 3) -
        b 3 * D (b 1)) + (b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1))) ^ 2 +
        b 3 * ((algebraMap K F z) * b 2) * (b 3 * D (b 1) -
        b 1 * D (b 3)) * ((algebraMap K F z) * b 2 * D (b 1) -
        b 1 * ((algebraMap K F z) * D (b 2))) := by
      simp only [coreArithmeticDef_394, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [div_mul_cancel₀ _ (pow_ne_zero 7 (mul_ne_zero h_step_hyp_21172 polynomial_rings_eq_lem_496)), artin_galois_eq_lem_8502]
      simp only [mvpoly_poly_coeff_ne_zero_lem, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, artin_galois_eq_lem_3174]
    have hB : coreArithmeticDef_394 D δ b * b 0 ^ 7 =
        polynomial_rings_eq_lem D δ b 0 ^ 2 + b 1 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) *
          (b 2 * D (b 3) - b 3 * D (b 2)) := by
      unfold coreArithmeticDef_394 mvpoly_poly_coeff_ne_zero_lem; exact div_mul_cancel₀ _ (pow_ne_zero 7 polynomial_rings_eq_lem_496)
    have coreArithmeticDef_2274 := artin_galois_eq_lem_7440 (algebraMap K F z) (b 1) (b 2) (b 3) (D (b 1)) (D (b 2))
      (D (b 3)) (polynomial_rings_eq_lem D δ b 0) (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) - b 2 * δ (algebraMap K F z)) h_le_hyp_11242
    have hY : coreArithmeticDef_394 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] -
        algebraMap K F z ^ 11 * coreArithmeticDef_394 D δ b = (
        2 * ((algebraMap K F z) ^ 11 * (-((algebraMap K F z) ^ 4 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 * polynomial_rings_eq_lem D δ b 0)
        - b 1 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 * mvpoly_poly_coeff_ne_zero_lem D b 2 3)) -
        (algebraMap K F z) * (((b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * mvpoly_poly_coeff_ne_zero_lem D b 1 3) * (2 * (-(algebraMap K F z) * polynomial_rings_eq_lem D δ b 0 +
        (algebraMap K F z) ^ 5 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3) + (b 2 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * mvpoly_poly_coeff_ne_zero_lem D b 1 3))) / b 0 ^ 7 := by
      rw [eq_div_iff (pow_ne_zero 7 polynomial_rings_eq_lem_496)]
      refine mul_left_cancel₀ (pow_ne_zero 7 h_step_hyp_21172) ?_
      simp only [mvpoly_poly_coeff_ne_zero_lem]
      linear_combination hA + coreArithmeticDef_2274 - algebraMap K F z ^ 18 * hB
    rw [hY]
    have supp_coeff_le_of_mvpoly_poly_lem_80 := artin_galois_le_lem_2374 w witt_subspace_prop_lem_538 (hb 1) (hb 2) (hP 1 3) (hP 2 3) (hM 0) hk (he 2) h2
    have e1 : w (b 0 ^ 7) = norm_le_lem w b ^ (6 + 1) := by rw [map_pow, h0]
    simpa using artin_galois_le_lem_1952 w (k := 1) hn e1 supp_coeff_le_of_mvpoly_poly_lem_80
  · intro hE h2b
    have hb2 : b 2 ≠ 0 := by
      intro h; rw [h, map_zero] at h2b; exact hn h2b.symm
    have hA : coreArithmeticDef_1270 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] *
        (algebraMap K F z * b 2) ^ 14 =
        ((algebraMap K F z) * b 0) ^ 7 * (-(algebraMap K F z) * (polynomial_rings_eq_lem D δ b 2 +
        (algebraMap K F z) ^ 4 * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) +
        -((b 0 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1)))) ^ 2 + (b 3 * D (b 1) -
        b 1 * D (b 3)) * (((algebraMap K F z) * b 2) ^ 8 * b 1 * ((algebraMap K F z) * b 0 * D (b 3)
        - b 3 * ((algebraMap K F z) * D (b 0))) + (((algebraMap K F z) * b 0) ^ 8 -
        b 3 ^ 8) * ((algebraMap K F z) * b 0) * (b 3 * D (b 1) - b 1 * D (b 3))) := by
      simp only [coreArithmeticDef_1270, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [div_mul_cancel₀ _ (pow_ne_zero 14 (mul_ne_zero h_step_hyp_21172 hb2)), artin_galois_eq_lem_4064]
      simp only [mvpoly_poly_coeff_ne_zero_lem, artinGaloisDef_44, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, artin_galois_eq_lem_3174]
    have hB : coreArithmeticDef_1270 D δ b * b 2 ^ 14 =
        b 0 ^ 7 * polynomial_rings_eq_lem D δ b 2 ^ 2 + (b 1 * D (b 3) - b 3 * D (b 1)) *
          (b 2 ^ 8 * b 3 * (b 0 * D (b 1) - b 1 * D (b 0)) +
            (b 0 ^ 8 - b 1 ^ 8) * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) := by
      unfold coreArithmeticDef_1270 mvpoly_poly_coeff_ne_zero_lem artinGaloisDef_44; exact div_mul_cancel₀ _ (pow_ne_zero 14 hb2)
    have coreArithmeticDef_2274 := artin_galois_prop_lem_1518 (algebraMap K F z) (b 0) (b 1) (b 2) (b 3) (D (b 0)) (D (b 1))
      (D (b 3)) (polynomial_rings_eq_lem D δ b 2) (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) - b 0 * δ (algebraMap K F z)) h_le_hyp_11242 hE
    have hY : coreArithmeticDef_1270 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] -
        algebraMap K F z ^ 11 * coreArithmeticDef_1270 D δ b = (
        2 * ((algebraMap K F z) ^ 11 * ((algebraMap K F z) ^ 4 * b 0 ^ 8 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 * polynomial_rings_eq_lem D δ b 2
        - (b 0 ^ 8 - b 1 ^ 8) * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 ^ 2 - b 2 ^ 8 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 * mvpoly_poly_coeff_ne_zero_lem D b 1 3))
        - (algebraMap K F z) * b 0 ^ 7 * (-((b 0 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * mvpoly_poly_coeff_ne_zero_lem D b 1 3) * (2 * (-(algebraMap K F z) * (polynomial_rings_eq_lem D δ b 2 +
        (algebraMap K F z) ^ 4 * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 3)) + -((b 0 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * mvpoly_poly_coeff_ne_zero_lem D b 1 3)))) / b 2 ^ 14 := by
      rw [eq_div_iff (pow_ne_zero 14 hb2)]
      refine mul_left_cancel₀ (pow_ne_zero 14 h_step_hyp_21172) ?_
      simp only [mvpoly_poly_coeff_ne_zero_lem]
      linear_combination hA + coreArithmeticDef_2274 - algebraMap K F z ^ 25 * hB
    rw [hY]
    have supp_coeff_le_of_mvpoly_poly_lem_80 := artin_galois_prop_lem_1016 w witt_subspace_prop_lem_538 (hb 0) (hb 1) (hb 2) (hb 3) (hP 1 3) (hP 0 1) (hM 2) hk
      (he 0) h2
    have e1 : w (b 2 ^ 14) = norm_le_lem w b ^ (13 + 1) := by rw [map_pow, h2b]
    simpa using artin_galois_le_lem_1952 w (k := 1) hn e1 supp_coeff_le_of_mvpoly_poly_lem_80

theorem artin_galois_eq_lem_5674 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y : Fin 4 → F) (k : Fin 4) :
    mvpolyPolyMvpolyDef D a y k = y (k.succAbove 0) * mvpoly_poly_coeff_ne_zero_lem D a (k.succAbove 1) (k.succAbove 2)
      - y (k.succAbove 1) * mvpoly_poly_coeff_ne_zero_lem D a (k.succAbove 0) (k.succAbove 2)
      + y (k.succAbove 2) * mvpoly_poly_coeff_ne_zero_lem D a (k.succAbove 0) (k.succAbove 1) := by
  simp only [mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Matrix.of_apply]
  simp
  ring

theorem artin_galois_eq_lem_4062 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (h : x ^ 8 = -1) :
    w x = 1 := by
  have : w x ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  exact ((pow_eq_one_iff).mp this).resolve_right (by norm_num)

theorem artin_galois_eq_lem_370 {ι : Type} [Fintype ι] (f g : ι → Γ) (σ : Equiv.Perm ι)
    (h : ∀ i, f i = g (σ i)) : Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by rw [h i]; exact Finset.le_sup (f := g) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    have := h (σ.symm i)
    rw [Equiv.apply_symm_apply] at this
    rw [← this]
    exact Finset.le_sup (f := f) (Finset.mem_univ _)

theorem artin_galois_le_lem_692 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (ζ : F) (hζ : w ζ = 1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have e := hap.mul ζ x
  rw [show 4 * (δ (ζ * x) - ζ * δ x) = 4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) by
    ring]
  have h_step_hyp_21354 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' hw.le hw.le
  apply Valuation.map_add_le
  · rw [map_mul, hζ, one_mul] at *
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * w x) :=
          mul_le_mul' h_step_hyp_21354 (e.trans (mul_le_mul_left hw.le _))
      _ = w x := by rw [one_mul, one_mul]
  · rw [map_mul]
    exact (mul_le_mul_right h4 _).trans (by rw [mul_one])

theorem artin_galois_eq_lem_10216 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b c u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hu : ∀ i, w (u i) = 1) (hD : ∀ i x, D (u i * x) = u i * D x)
    (hc : ∀ i, c i = u i * b (σ i)) :
    norm_le_lem w c = norm_le_lem w b ∧ tensor_liouville_eq_lem D w c = tensor_liouville_eq_lem D w b ∧ ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) = w (mvpoly_poly_coeff_ne_zero_lem D b (σ i) (σ j)) := by
  have matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) = w (mvpoly_poly_coeff_ne_zero_lem D b (σ i) (σ j)) := by
    intro i j
    have : mvpoly_poly_coeff_ne_zero_lem D c i j = u i * u j * mvpoly_poly_coeff_ne_zero_lem D b (σ i) (σ j) := by simp only [mvpoly_poly_coeff_ne_zero_lem, hc, hD]; ring
    rw [this, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hnA : norm_le_lem w c = norm_le_lem w b := by
    unfold norm_le_lem
    exact artin_galois_eq_lem_370 _ _ σ fun i => by rw [hc, map_mul, hu, one_mul]
  refine ⟨hnA, ?_, matrix_linear_eq_lem_8968⟩
  unfold tensor_liouville_eq_lem
  rw [hnA]
  congr 1
  exact artin_galois_eq_lem_370 _ _ (Equiv.prodCongr σ σ) fun q => matrix_linear_eq_lem_8968 q.1 q.2

theorem artin_galois_prop_lem_2842 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b c u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) (hn : norm_le_lem w b ≠ 0) (hu : ∀ i, w (u i) = 1)
    (hD : ∀ i x, D (u i * x) = u i * D x) (hc : ∀ i, c i = u i * b (σ i))
    (ht : ∀ i, w (4 * (δ (c i) - u i * δ (b (σ i)))) ≤ w (b (σ i)))
    (h_eq_hyp_322 : ∀ k, ∃ (k' : Fin 4) (v : F), w v = 1 ∧
      mvpolyPolyMvpolyDef D c (fun i => u i * δ (b (σ i))) k = v * mvpolyPolyMvpolyDef D b (δ ∘ b) k') :
    matrix_linear_ne_zero_lem_760 D w δ c ≤ max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) := by
  obtain ⟨hnA, -, matrix_linear_eq_lem_8968⟩ := artin_galois_eq_lem_10216 D w b c u σ hu hD hc
  have hN2 : norm_le_lem w b ^ 2 ≠ 0 := pow_ne_zero _ hn
  have prop_fld_854 : norm_le_lem w b ^ 3 ≠ 0 := pow_ne_zero _ hn
  have h_step_hyp_11882 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 2 := by
    intro i j
    rw [matrix_linear_eq_lem_8968, tensor_liouville_eq_lem, div_mul_cancel₀ _ hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
      (Finset.mem_univ (σ i, σ j))
  have matrix_linear_eq_lem_7622 : ∀ i, w (b i) ≤ norm_le_lem w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h_step_hyp_45030 : ∀ k', w (polynomial_rings_eq_lem D δ b k') ≤ matrix_linear_ne_zero_lem_760 D w δ b * norm_le_lem w b ^ 3 := by
    intro k'
    have : mvpolyPolySumDef_62 D w δ b k' ≤ matrix_linear_ne_zero_lem_760 D w δ b := Finset.le_sup (f := mvpolyPolySumDef_62 D w δ b) (Finset.mem_univ k')
    calc w (polynomial_rings_eq_lem D δ b k') = mvpolyPolySumDef_62 D w δ b k' * norm_le_lem w b ^ 3 := by rw [mvpolyPolySumDef_62, div_mul_cancel₀ _ prop_fld_854]
      _ ≤ _ := mul_le_mul_left this _
  unfold matrix_linear_ne_zero_lem_760
  refine Finset.sup_le fun k _ => ?_
  rw [mvpolyPolySumDef_62, hnA]
  refine div_le_of_le_mul₀ zero_le zero_le ?_
  have hsplit : polynomial_rings_eq_lem D δ c k = 4 * mvpolyPolyMvpolyDef D c (fun i => u i * δ (b (σ i))) k +
      (4 * (δ (c (k.succAbove 0)) - u (k.succAbove 0) * δ (b (σ (k.succAbove 0))))
          * mvpoly_poly_coeff_ne_zero_lem D c (k.succAbove 1) (k.succAbove 2)
        - 4 * (δ (c (k.succAbove 1)) - u (k.succAbove 1) * δ (b (σ (k.succAbove 1))))
          * mvpoly_poly_coeff_ne_zero_lem D c (k.succAbove 0) (k.succAbove 2)
        + 4 * (δ (c (k.succAbove 2)) - u (k.succAbove 2) * δ (b (σ (k.succAbove 2))))
          * mvpoly_poly_coeff_ne_zero_lem D c (k.succAbove 0) (k.succAbove 1)) := by
    simp only [polynomial_rings_eq_lem, artin_galois_eq_lem_5674, Function.comp_apply]
    ring
  obtain ⟨k', v, core_arithmetic_eq_lem_15176, hk'⟩ := h_eq_hyp_322 k
  rw [hsplit]
  apply Valuation.map_add_le
  · rw [hk', show (4 : F) * (v * mvpolyPolyMvpolyDef D b (δ ∘ b) k') = v * polynomial_rings_eq_lem D δ b k' by rw [polynomial_rings_eq_lem]; ring,
      map_mul, core_arithmetic_eq_lem_15176, one_mul]
    exact (h_step_hyp_45030 k').trans (mul_le_mul_left (le_max_right _ _) _)
  · have h_abs_hyp_36 : ∀ i j l, w (4 * (δ (c i) - u i * δ (b (σ i))) * mvpoly_poly_coeff_ne_zero_lem D c j l) ≤
        max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) * norm_le_lem w b ^ 3 := by
      intro i j l
      rw [map_mul]
      calc w (4 * (δ (c i) - u i * δ (b (σ i)))) * w (mvpoly_poly_coeff_ne_zero_lem D c j l)
            ≤ norm_le_lem w b * (tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 2) := mul_le_mul' ((ht i).trans (matrix_linear_eq_lem_7622 _)) (h_step_hyp_11882 j l)
        _ = tensor_liouville_eq_lem D w b * norm_le_lem w b ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (h_abs_hyp_36 _ _ _) (h_abs_hyp_36 _ _ _)) (h_abs_hyp_36 _ _ _)

theorem artin_galois_le_lem_880 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : norm_le_lem w b ≠ 0) :
    tensor_liouville_eq_lem D w (lin_indep_exists_lem (algebraMap K F z) 2 b) = tensor_liouville_eq_lem D w b ∧ matrix_linear_ne_zero_lem_760 D w δ (lin_indep_exists_lem (algebraMap K F z) 2 b) ≤ max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ∧
    tensor_liouville_eq_lem D w ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] = tensor_liouville_eq_lem D w b ∧ matrix_linear_ne_zero_lem_760 D w δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] ≤ max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) := by
  have h_step_hyp_20354 : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ1 : w (algebraMap K F z) = 1 := artin_galois_eq_lem_4062 w _ h_step_hyp_20354
  have h_step_hyp_21540 : ∀ x, D (algebraMap K F z * x) = algebraMap K F z * D x := by
    intro x
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have h4 : w (4 * δ (algebraMap K F z)) ≤ 1 := by
    rw [show 4 * δ (algebraMap K F z) = (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      + algebraMap K F z ^ 5 by ring]
    apply Valuation.map_add_le
    · exact hk.trans hw.le
    · rw [map_pow, hζ1, one_pow]
  have h_diff_on_diff_hyp_6 := artin_galois_le_lem_692 w δ hw hap _ hζ1 h4
  have hu1 : ∀ i, w (![1, algebraMap K F z, 1, algebraMap K F z] i) = 1 := by
    intro i; fin_cases i <;> simp [hζ1]
  have hu2 : ∀ i, w (![algebraMap K F z, 1, algebraMap K F z, 1] i) = 1 := by
    intro i; fin_cases i <;> simp [hζ1]
  have hD1 : ∀ i x, D (![1, algebraMap K F z, 1, algebraMap K F z] i * x) =
      ![1, algebraMap K F z, 1, algebraMap K F z] i * D x := by
    intro i x; fin_cases i <;> simp [h_step_hyp_21540]
  have val_fld_5152 : ∀ i x, D (![algebraMap K F z, 1, algebraMap K F z, 1] i * x) =
      ![algebraMap K F z, 1, algebraMap K F z, 1] i * D x := by
    intro i x; fin_cases i <;> simp [h_step_hyp_21540]
  have hc1 : ∀ i, lin_indep_exists_lem (algebraMap K F z) 2 b i =
      ![1, algebraMap K F z, 1, algebraMap K F z] i * b (Equiv.swap 1 3 i) := by
    intro i; fin_cases i <;> simp [lin_indep_exists_lem, Equiv.swap_apply_of_ne_of_ne]
  have norm_le_lem_26 : ∀ i, ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] i =
      ![algebraMap K F z, 1, algebraMap K F z, 1] i * b (Equiv.swap 1 3 i) := by
    intro i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
  have hsa : Fin.succAbove (1 : Fin 4) 0 = 0 ∧ Fin.succAbove (1 : Fin 4) 1 = 2 ∧
      Fin.succAbove (1 : Fin 4) 2 = 3 ∧ Fin.succAbove (2 : Fin 4) 0 = 0 ∧
      Fin.succAbove (2 : Fin 4) 1 = 1 ∧ Fin.succAbove (2 : Fin 4) 2 = 3 ∧
      Fin.succAbove (3 : Fin 4) 0 = 0 ∧ Fin.succAbove (3 : Fin 4) 1 = 1 ∧
      Fin.succAbove (3 : Fin 4) 2 = 2 := by decide
  obtain ⟨-, h_step_hyp_61830, -⟩ := artin_galois_eq_lem_10216 D w b _ _ _ hu1 hD1 hc1
  obtain ⟨-, h_lt_hyp_2282, -⟩ := artin_galois_eq_lem_10216 D w b _ _ _ hu2 val_fld_5152 norm_le_lem_26
  refine ⟨h_step_hyp_61830, ?_, h_lt_hyp_2282, ?_⟩
  · refine artin_galois_prop_lem_2842 D w δ b _ _ _ hn hu1 hD1 hc1 ?_ ?_
    · intro i; rw [hc1]; fin_cases i <;> simp <;> simpa using h_diff_on_diff_hyp_6 _
    · intro k
      refine ⟨Equiv.swap 1 3 k, ?_⟩
      fin_cases k
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [artin_galois_eq_lem_5674, mvpoly_poly_coeff_ne_zero_lem, lin_indep_exists_lem, h_step_hyp_21540, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [artin_galois_eq_lem_5674, mvpoly_poly_coeff_ne_zero_lem, lin_indep_exists_lem, h_step_hyp_21540, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [artin_galois_eq_lem_5674, mvpoly_poly_coeff_ne_zero_lem, lin_indep_exists_lem, h_step_hyp_21540, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [artin_galois_eq_lem_5674, mvpoly_poly_coeff_ne_zero_lem, lin_indep_exists_lem, h_step_hyp_21540, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
  · refine artin_galois_prop_lem_2842 D w δ b _ _ _ hn hu2 val_fld_5152 norm_le_lem_26 ?_ ?_
    · intro i; rw [norm_le_lem_26]; fin_cases i <;> simp <;> simpa using h_diff_on_diff_hyp_6 _
    · intro k
      refine ⟨Equiv.swap 1 3 k, ?_⟩
      fin_cases k
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [artin_galois_eq_lem_5674, mvpoly_poly_coeff_ne_zero_lem,  h_step_hyp_21540, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [artin_galois_eq_lem_5674, mvpoly_poly_coeff_ne_zero_lem,  h_step_hyp_21540, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [artin_galois_eq_lem_5674, mvpoly_poly_coeff_ne_zero_lem,  h_step_hyp_21540, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [artin_galois_eq_lem_5674, mvpoly_poly_coeff_ne_zero_lem,  h_step_hyp_21540, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring

theorem artin_galois_eq_lem_1306 {α : Type} [Fintype α] (e : α ≃ α) (f : α → Γ) :
    Finset.univ.sup (fun x => f (e x)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun x _ => Finset.le_sup (f := f) (Finset.mem_univ (e x))
  · refine Finset.sup_le fun x _ => ?_
    have h := Finset.le_sup (f := fun x => f (e x)) (Finset.mem_univ (e.symm x))
    simpa using h

theorem artin_galois_eq_lem_2750 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hb : ∀ i, b i = c (σ i)) (hm : ∀ k, w (polynomial_rings_eq_lem D δ b k) = w (polynomial_rings_eq_lem D δ c (σ k))) :
    norm_le_lem w b = norm_le_lem w c ∧ tensor_liouville_eq_lem D w b = tensor_liouville_eq_lem D w c ∧ matrix_linear_ne_zero_lem_760 D w δ b = matrix_linear_ne_zero_lem_760 D w δ c := by
  have hn : norm_le_lem w b = norm_le_lem w c := by
    unfold norm_le_lem
    simp only [hb]
    exact artin_galois_eq_lem_1306 σ (fun i => w (c i))
  refine ⟨hn, ?_, ?_⟩
  · unfold tensor_liouville_eq_lem
    rw [hn]
    congr 1
    simp only [mvpoly_poly_coeff_ne_zero_lem, hb]
    exact artin_galois_eq_lem_1306 (σ.prodCongr σ) (fun q => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
  · unfold matrix_linear_ne_zero_lem_760 mvpolyPolySumDef_62
    simp only [hm, hn]
    exact artin_galois_eq_lem_1306 σ (fun k => w (polynomial_rings_eq_lem D δ c k) / norm_le_lem w c ^ 3)

theorem artin_galois_eq_lem_2356 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (k l : Fin 4)
    (h : mvpolyPolyMvpolyDef D b (δ ∘ b) k = mvpolyPolyMvpolyDef D c (δ ∘ c) l ∨ mvpolyPolyMvpolyDef D b (δ ∘ b) k = -mvpolyPolyMvpolyDef D c (δ ∘ c) l) :
    w (polynomial_rings_eq_lem D δ b k) = w (polynomial_rings_eq_lem D δ c l) := by
  rcases h with h | h <;> simp [polynomial_rings_eq_lem, h]

theorem artin_galois_eq_lem_9516 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hb : ∀ i, b i = c (σ i))
    (hm : ∀ k, mvpolyPolyMvpolyDef D b (δ ∘ b) k = mvpolyPolyMvpolyDef D c (δ ∘ c) (σ k) ∨
      mvpolyPolyMvpolyDef D b (δ ∘ b) k = -mvpolyPolyMvpolyDef D c (δ ∘ c) (σ k)) :
    norm_le_lem w b = norm_le_lem w c ∧ tensor_liouville_eq_lem D w b = tensor_liouville_eq_lem D w c ∧ matrix_linear_ne_zero_lem_760 D w δ b = matrix_linear_ne_zero_lem_760 D w δ c :=
  artin_galois_eq_lem_2750 D w δ b c σ hb fun k => artin_galois_eq_lem_2356 D w δ b c k (σ k) (hm k)

theorem artin_galois_eq_lem_1942 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, norm_le_lem w (coreArithmeticDef_182 k c) = norm_le_lem w c ∧ tensor_liouville_eq_lem D w (coreArithmeticDef_182 k c) = tensor_liouville_eq_lem D w c ∧
      matrix_linear_ne_zero_lem_760 D w δ (coreArithmeticDef_182 k c) = matrix_linear_ne_zero_lem_760 D w δ c) ∧
    norm_le_lem w (artinGaloisDef_1572 c) = norm_le_lem w c ∧ tensor_liouville_eq_lem D w (artinGaloisDef_1572 c) = tensor_liouville_eq_lem D w c ∧
      matrix_linear_ne_zero_lem_760 D w δ (artinGaloisDef_1572 c) = matrix_linear_ne_zero_lem_760 D w δ c := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · simp [coreArithmeticDef_182]
    · refine artin_galois_eq_lem_9516 D w δ _ c ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first
        | (left; simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, coreArithmeticDef_182, core_arithmetic_prop_lem_170, Fin.succAbove] <;> ring1)
        | (right; simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, coreArithmeticDef_182, core_arithmetic_prop_lem_170, Fin.succAbove] <;> ring1)
    · refine artin_galois_eq_lem_9516 D w δ _ c ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first
        | (left; simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, coreArithmeticDef_182, core_arithmetic_prop_lem_170, Fin.succAbove] <;> ring1)
        | (right; simp [minor, Matrix.det_fin_three, coreArithmeticDef_182, core_arithmetic_prop_lem_170, Fin.succAbove] <;> ring1)
    · refine artin_galois_eq_lem_9516 D w δ _ c ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first
        | (left; simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, coreArithmeticDef_182, core_arithmetic_prop_lem_170, Fin.succAbove] <;> ring1)
        | (right; simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, coreArithmeticDef_182, core_arithmetic_prop_lem_170, Fin.succAbove] <;> ring1)
  · refine artin_galois_eq_lem_9516 D w δ _ c ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
      (fun i => by fin_cases i <;> rfl) fun k => ?_
    fin_cases k <;>
      first
      | (left; simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, artinGaloisDef_1572, Fin.succAbove] <;> ring1)
      | (right; simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, artinGaloisDef_1572, Fin.succAbove] <;> ring1)

theorem artin_galois_lt_lem_428 {F : Type} (b : Fin 4 → F) : artinGaloisDef_1572 (artinGaloisDef_1572 b) = b := by
  funext i; fin_cases i <;> rfl

theorem artin_galois_eq_lem_5854 {F : Type} [Field F] (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    artinGaloisDef_1572 b 0 ^ 8 + artinGaloisDef_1572 b 3 ^ 8 =
      artinGaloisDef_1572 b 1 ^ 8 + artinGaloisDef_1572 b 2 ^ 8 := by
  simp only [artinGaloisDef_1572]; simp; linear_combination hE


theorem artin_galois_prop_lem_1068 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hb : ∀ i, b i ≠ 0) (h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = norm_le_lem w b) :
    IsArtinGaloisPropPred26 D w δ b 1 (artinGaloisDef_1026 D w δ b) (norm_le_lem w b) (w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2) ∧
    IsArtinGaloisPropPred26 D w δ (artinGaloisDef_1572 b) 1 (artinGaloisDef_1026 D w δ b) (norm_le_lem w b) (w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2) := by
  obtain ⟨hnA, hep, hjm⟩ := (artin_galois_eq_lem_1942 D w δ b).2
  have hn : norm_le_lem w b ≠ 0 := by
    intro h
    have k := artin_galois_le_lem_3542 w b 0
    rw [h] at k
    exact hb 0 ((Valuation.zero_iff w).mp (le_antisymm k zero_le'))
  have h_exp_le_hyp_114 := artin_galois_eq_lem_5854 b hE
  have h_step_hyp_18552 : w (b 0) = norm_le_lem w b → w (b 2) = norm_le_lem w b →
      w (coreArithmeticDef_1270 D δ b - coreArithmeticDef_394 D δ b) * norm_le_lem w b ≤ w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2 := by
    intro h0 h2
    rw [Valuation.map_sub_swap]
    exact artin_galois_le_lem_2112 hR D w δ hw hap b hE hn h0 h2
  have h_step_hyp_59392 : w (b 0) = norm_le_lem w b → w (b 1) = norm_le_lem w b →
      w (coreArithmeticDef_1270 D δ (artinGaloisDef_1572 b) - coreArithmeticDef_394 D δ b) * norm_le_lem w b ≤
        w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2 := by
    intro h0 h1
    have k := artin_galois_le_lem_2112 hR D w δ hw hap (artinGaloisDef_1572 b) h_exp_le_hyp_114 (by rwa [hnA])
      (by rw [hnA]; exact h0) (by rw [hnA]; exact h1)
    rw [hnA, hep, hjm, artin_galois_eq_lem_10238, Valuation.map_sub_swap] at k
    exact k
  have h_step_hyp_38138 : w (b 1) = norm_le_lem w b → w (b 2) = norm_le_lem w b →
      w (coreArithmeticDef_1270 D δ (artinGaloisDef_1572 b) - coreArithmeticDef_1270 D δ b) * norm_le_lem w b ≤
        w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2 :=
    fun h1 h2 => artin_galois_le_lem_172 hR D w δ hw hap b hE hn (hb 0) h1 h2
  have hF : ∀ x : F, w (x - x) * norm_le_lem w b ≤ w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2 := by
    intro x; rw [sub_self, map_zero, zero_mul]; exact zero_le'
  unfold IsArtinGaloisPropPred26 artinGaloisDef_1026
  rw [show (![b 0, b 2, b 1, b 3] : Fin 4 → F) = artinGaloisDef_1572 b from rfl, hnA,
    artin_galois_eq_lem_10238, artin_galois_lt_lem_428]
  simp only [one_mul]
  by_cases h0 : w (b 0) = norm_le_lem w b
  · rw [if_pos h0]
    exact ⟨⟨fun _ => hF _, fun h2 => h_step_hyp_18552 h0 h2, fun h1 => h_step_hyp_59392 h0 h1⟩,
      ⟨fun _ => hF _, fun h1 => h_step_hyp_59392 h0 h1, fun h2 => h_step_hyp_18552 h0 h2⟩⟩
  · rw [if_neg h0]
    by_cases h2 : w (b 2) = norm_le_lem w b
    · rw [if_pos h2]
      exact ⟨⟨fun h => absurd h h0, fun _ => hF _, fun h1 => h_step_hyp_38138 h1 h2⟩,
        ⟨fun h => absurd h h0, fun h1 => h_step_hyp_38138 h1 h2, fun _ => hF _⟩⟩
    · rw [if_neg h2]
      exact ⟨⟨fun h => absurd h h0, fun h => absurd h h2, fun _ => hF _⟩,
        ⟨fun h => absurd h h0, fun _ => hF _, fun h => absurd h h2⟩⟩

theorem artin_galois_le_lem_3424 {F : Type} [Field F] (w : Valuation F Γ) {x y z u : F} {n c : Γ}
    (hu : w u = 1) (h1 : w (x - u * y) * n ≤ c) (h2 : w (y - z) * n ≤ c) :
    w (x - u * z) * n ≤ c := by
  have e : x - u * z = (x - u * y) - u * (z - y) := by ring
  rw [e]
  refine artin_galois_le_lem_1230 w h1 ?_
  rw [map_mul, hu, one_mul, Valuation.map_sub_swap]
  exact h2

theorem artin_galois_le_lem_2116 {F : Type} [Field F] (w : Valuation F Γ) {x y z u : F} {n c : Γ}
    (h1 : w (x - y) * n ≤ c) (h2 : w (y - u * z) * n ≤ c) : w (x - u * z) * n ≤ c := by
  have e : x - u * z = (x - y) - (u * z - y) := by ring
  rw [e]
  refine artin_galois_le_lem_1230 w h1 ?_
  rw [Valuation.map_sub_swap]
  exact h2

theorem artin_galois_prop_lem_520 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (b c : Fin 4 → F) (u : F) (hu : w u = 1)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hb : ∀ i, b i ≠ 0)
    (h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = norm_le_lem w b)
    (h_closed_hyp_24 : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hc0 : c 0 ≠ 0) (hnc : norm_le_lem w c = norm_le_lem w b)
    (e0 : w (c 0) = w (b 0)) (e1 : w (c 1) = w (b 3)) (e2 : w (c 2) = w (b 2))
    (hT : max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) ≤ max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b))
    (hA : w (b 0) = norm_le_lem w b →
      w (coreArithmeticDef_394 D δ c - u * coreArithmeticDef_394 D δ b) * norm_le_lem w b ≤ w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2)
    (hB : w (b 2) = norm_le_lem w b →
      w (coreArithmeticDef_1270 D δ c - u * coreArithmeticDef_1270 D δ b) * norm_le_lem w b ≤ w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2) :
    IsArtinGaloisPropPred26 D w δ c u (artinGaloisDef_1026 D w δ b) (norm_le_lem w b) (w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2) := by
  have hn : norm_le_lem w b ≠ 0 := fun h =>
    hb 0 ((Valuation.zero_iff w).mp (le_antisymm (h ▸ artin_galois_le_lem_3542 w b 0) zero_le'))
  have h_mem_hyp_1064 : w 2 * max (tensor_liouville_eq_lem D w c) (matrix_linear_ne_zero_lem_760 D w δ c) ^ 2 ≤ w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2 :=
    mul_le_mul' le_rfl (pow_le_pow_left' hT 2)
  obtain ⟨-, hsn, artin_galois_eq_lem_7136, hsj⟩ := artin_galois_eq_lem_1942 D w δ c
  have s0 : artinGaloisDef_1572 c 0 = c 0 := by simp [artinGaloisDef_1572]
  have s2 : artinGaloisDef_1572 c 2 = c 1 := by simp [artinGaloisDef_1572]
  have h_step_hyp_53932 : artinGaloisDef_1572 c 0 ^ 8 + artinGaloisDef_1572 c 3 ^ 8 =
      artinGaloisDef_1572 c 1 ^ 8 + artinGaloisDef_1572 c 2 ^ 8 := by
    simp only [artinGaloisDef_1572, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination h_closed_hyp_24
  refine ⟨fun h0 => ?_, fun h2 => ?_, fun h1 => ?_⟩
  · rw [hnc, e0] at h0
    have hF : artinGaloisDef_1026 D w δ b = coreArithmeticDef_394 D δ b := by unfold artinGaloisDef_1026; rw [if_pos h0]
    rw [hF]
    exact hA h0
  · rw [hnc, e2] at h2
    by_cases h0 : w (b 0) = norm_le_lem w b
    · have hF : artinGaloisDef_1026 D w δ b = coreArithmeticDef_394 D δ b := by unfold artinGaloisDef_1026; rw [if_pos h0]
      rw [hF]
      refine artin_galois_le_lem_3424 w hu (hB h2) ?_
      rw [Valuation.map_sub_swap]
      exact artin_galois_le_lem_2112 hR D w δ hw hap b                  hE hn h0 h2
    · have hF : artinGaloisDef_1026 D w δ b = coreArithmeticDef_1270 D δ b := by unfold artinGaloisDef_1026; rw [if_neg h0, if_pos h2]
      rw [hF]
      exact hB h2
  · rw [hnc, e1] at h1
    by_cases h0 : w (b 0) = norm_le_lem w b
    · have hF : artinGaloisDef_1026 D w δ b = coreArithmeticDef_394 D δ b := by unfold artinGaloisDef_1026; rw [if_pos h0]
      rw [hF]
      have k := artin_galois_le_lem_2112 hR D w δ hw hap                (artinGaloisDef_1572 c) h_step_hyp_53932
        (by rw [hsn, hnc]; exact hn) (by rw [s0,       hsn, hnc, e0]; exact h0)
        (by rw [s2, hsn, hnc, e1]; exact h1)
      rw [artin_galois_eq_lem_10238, hsn, artin_galois_eq_lem_7136, hsj, hnc]             at k
      refine artin_galois_le_lem_2116 w ?_ (hA h0)
      rw [Valuation.map_sub_swap]
      exact le_trans k h_mem_hyp_1064
    · have hx : ∀ i : Fin 4, i ≠ 0 → w (b i) = norm_le_lem w b := fun i hi => by
        have h := h3 0 i (Ne.symm hi)
        rcases max_choice (w (b 0)) (w (b i)) with hm | hm
        · rw [hm] at h; exact absurd h h0
        · rw [hm] at h; exact h
      have h2 := hx 2 (by decide)
      have hF : artinGaloisDef_1026 D w δ b = coreArithmeticDef_1270 D δ b := by unfold artinGaloisDef_1026; rw [if_neg h0, if_pos h2]
      rw [hF]
      have k := artin_galois_le_lem_172 hR D w δ hw hap c h_closed_hyp_24 (by rw [hnc]; exact hn) hc0
        (by rw [e1, hnc]; exact h1) (by rw [e2, hnc]; exact h2)
      rw [hnc] at k
      exact artin_galois_le_lem_2116 w (le_trans k h_mem_hyp_1064) (hB h2)

theorem artin_galois_prop_lem_934 (hR : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (z : K) (hz : z ^ 8 = -1) (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hb : ∀ i, b i ≠ 0)
    (h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = norm_le_lem w b) :
    IsArtinGaloisPropPred26 D w δ (lin_indep_exists_lem (algebraMap K F z) 2 b) (algebraMap K F z ^ 4) (artinGaloisDef_1026 D w δ b) (norm_le_lem w b)
      (w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2) ∧
    IsArtinGaloisPropPred26 D w δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] (algebraMap K F z ^ 11) (artinGaloisDef_1026 D w δ b) (norm_le_lem w b)
      (w 2 * max (tensor_liouville_eq_lem D w b) (matrix_linear_ne_zero_lem_760 D w δ b) ^ 2) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw1 := artin_galois_eq_lem_9542 w hζ
  have prop_fld_972 : algebraMap K F z ≠ 0 := fun h => by rw [h, map_zero] at hw1; exact zero_ne_one hw1
  have hn : norm_le_lem w b ≠ 0 := fun h =>
    hb 0 ((Valuation.zero_iff w).mp (le_antisymm (h ▸ artin_galois_le_lem_3542 w b 0) zero_le'))
  have h_lt_hyp_562 : w (algebraMap K F z ^ 4) = 1 := by rw [map_pow, hw1, one_pow]
  have h_step_hyp_4026 : w (algebraMap K F z ^ 11) = 1 := by rw [map_pow, hw1, one_pow]
  obtain ⟨hD1, val_fld_5152⟩ := artin_galois_le_lem_3296 D w δ hw hap z hz hk b hn
  obtain ⟨val_fld_2826, val_fld_1674⟩ := artin_galois_le_lem_1360 D w δ hw hap z hz hk b hn
  obtain ⟨val_fld_1424, val_fld_2760, val_fld_6084, val_fld_4034⟩ := artin_galois_le_lem_880 D w δ hw hap z hz hk b hn
  refine ⟨artin_galois_prop_lem_520 hR D w δ hw hap b _ _ h_lt_hyp_562 hE hb h3 ?_ ?_ ?_ ?_ ?_ ?_
      (by rw [val_fld_1424]; exact max_le (le_max_left _ _) val_fld_2760) hD1 (val_fld_5152 hE),
    artin_galois_prop_lem_520 hR D w δ hw hap b _ _ h_step_hyp_4026 hE hb h3 ?_ ?_ ?_ ?_ ?_ ?_
      (by rw [val_fld_6084]; exact max_le (le_max_left _ _) val_fld_4034) val_fld_2826 (val_fld_1674 hE)⟩
  · simp only [lin_indep_exists_lem, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination hE + (b 1 ^ 8 - b 3 ^ 8) * hζ
  · simpa [lin_indep_exists_lem] using hb 0
  · simp [norm_le_lem, artin_galois_lt_lem_378, lin_indep_exists_lem, hw1, max_comm, max_left_comm]
  · simp [lin_indep_exists_lem]
  · simp [lin_indep_exists_lem, hw1]
  · simp [lin_indep_exists_lem]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -hE + (b 0 ^ 8 - b 2 ^ 8) * hζ
  · simpa using mul_ne_zero prop_fld_972 (hb 0)
  · simp [norm_le_lem, artin_galois_lt_lem_378, hw1, max_comm, max_left_comm]
  · simp [hw1]
  · simp
  · simp [hw1]

theorem artin_galois_eq_lem_7468 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hE : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : w (c 0) ≠ norm_le_lem w c)
    (h2 : w (c 2) ≠ norm_le_lem w c) : w (c 1) = norm_le_lem w c := by
  by_contra h1
  have convexMeasureDef_642 := lt_of_le_of_ne (artin_galois_le_lem_3542 w c 0) h0
  have l1 := lt_of_le_of_ne (artin_galois_le_lem_3542 w c 1) h1
  have sqrtNormIntegralDef := lt_of_le_of_ne (artin_galois_le_lem_3542 w c 2) h2
  have core_arithmetic_le_lem_1308 : ¬ w (c 3) < norm_le_lem w c := fun core_arithmetic_le_lem_1308 => by
    have e : norm_le_lem w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) :=
      artin_galois_lt_lem_378 (b := fun i => w (c i))
    have h : norm_le_lem w c < norm_le_lem w c := by
      calc norm_le_lem w c = _ := e
        _ < norm_le_lem w c := max_lt (max_lt convexMeasureDef_642 l1) (max_lt sqrtNormIntegralDef core_arithmetic_le_lem_1308)
    exact lt_irrefl _ h
  have h3 := le_antisymm (artin_galois_le_lem_3542 w c 3) (not_lt.mp core_arithmetic_le_lem_1308)
  have hlt : w (c 3 ^ 8) < norm_le_lem w c ^ 8 := by
    have matrix_linear_eq_lem_9940 : c 3 ^ 8 = (c 1 ^ 8 + c 2 ^ 8) - c 0 ^ 8 := by rw [← hE]; ring
    rw [matrix_linear_eq_lem_9940]
    refine Valuation.map_sub_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · rw [map_pow]; exact pow_lt_pow_left₀ l1 zero_le' (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ sqrtNormIntegralDef zero_le' (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ convexMeasureDef_642 zero_le' (by norm_num)
  rw [map_pow, h3] at hlt
  exact lt_irrefl _ hlt

theorem artin_galois_le_lem_3066 {F : Type} [Field F] (w : Valuation F Γ) {u g X Y : F} {n B : Γ}
    (hu : w u = 1) (hY : w (Y - u * g) * n ≤ B) (hX : w (X - Y) * n ≤ B) :
    w (g - u⁻¹ * X) * n ≤ B := by
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu; exact zero_ne_one hu
  have e : g - u⁻¹ * X = u⁻¹ * ((u * g - Y) - (X - Y)) := by
    rw [show u * g - Y - (X - Y) = u * g - X by ring, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hu0, one_mul]
  rw [e, map_mul, map_inv₀, hu, inv_one, one_mul]
  exact artin_galois_le_lem_1230 w (by rwa [Valuation.map_sub_swap]) hX

theorem artin_galois_le_lem_2756 {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 ≤ 1) {s t : Γ}
    (h : s ≤ t) : w 8 * s ^ 2 ≤ w 2 * t ^ 2 :=
  mul_le_mul' (artin_galois_le_lem_2594 w hw) (pow_le_pow_left' h 2)

theorem artin_galois_prop_lem_2830 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (a b c : Fin 4 → F) (u : F) (hu0 : S.polynomial_rings_lt_lem_158 u = 1) (hud : ∀ d, S.w d u = 1)
    (hE : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hc : ∀ i, c i ≠ 0)
    (core_arithmetic_le_lem_1142 : norm_le_lem S.polynomial_rings_lt_lem_158 c = norm_le_lem S.polynomial_rings_lt_lem_158 a) (hnd : ∀ d, norm_le_lem (S.w d) c = norm_le_lem (S.w d) a)
    (hT : max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 c) ≤ max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a))
    (hW : IsArtinGaloisPropPred26 D S.polynomial_rings_lt_lem_158 S.δ0 c u (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 b) (norm_le_lem S.polynomial_rings_lt_lem_158 a)
      (S.polynomial_rings_lt_lem_158 2 * max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ^ 2)) (d : S.Dir) :
    ∃ H : F, S.w d H * norm_le_lem (S.w d) a = derivDef_100 D (S.w d) (S.δ d) c ∧
      S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 b - H) * norm_le_lem S.polynomial_rings_lt_lem_158 a ≤ S.polynomial_rings_lt_lem_158 2 * max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ^ 2 := by
  have hw : S.polynomial_rings_lt_lem_158 2 ≤ 1 := le_of_lt (by simpa using S.small)
  have hnc : norm_le_lem S.polynomial_rings_lt_lem_158 c ≠ 0 := by
    intro h
    have h' := artin_galois_le_lem_3542 S.polynomial_rings_lt_lem_158 c 0
    rw [h] at h'
    exact hc 0 ((Valuation.zero_iff _).mp (le_antisymm h' zero_le'))
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ x : Fin 4 → F, ∀ i,
      S.polynomial_rings_lt_lem_158 (S.δ d (x i) - S.δ0 (x i) - φ * D (x i)) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (x i) := fun x i => by
    have h := hφ (x i)
    rwa [Nat.cast_ofNat] at h
  have h_step_hyp_26376 := artin_galois_le_lem_2756 S.polynomial_rings_lt_lem_158 hw hT
  refine ⟨u⁻¹ * artinGaloisDef_1026 D (S.w d) (S.δ d) c, ?_, ?_⟩
  · rw [artin_galois_eq_lem_4430, hnd d, map_mul, map_inv₀, hud d, inv_one, one_mul, mul_comm]
  obtain ⟨hA, hB, hC⟩ := hW
  by_cases h0 : S.w d (c 0) = norm_le_lem (S.w d) c
  · have e : artinGaloisDef_1026 D (S.w d) (S.δ d) c = coreArithmeticDef_394 D (S.δ d) c := by unfold artinGaloisDef_1026; rw [if_pos h0]
    have m0 := artin_galois_eq_lem_7642 S c d 0 h0
    rw [e]
    refine artin_galois_le_lem_3066 S.polynomial_rings_lt_lem_158 hu0 (hA m0) ?_
    have h := artin_galois_le_lem_152 D S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ c hw hnc (hφ'        c) m0
    rw [core_arithmetic_le_lem_1142] at h
    exact le_trans h h_step_hyp_26376
  by_cases h2 : S.w d (c 2) = norm_le_lem (S.w d) c
  · have e : artinGaloisDef_1026 D (S.w d) (S.δ d) c = coreArithmeticDef_1270 D (S.δ d) c := by
      unfold artinGaloisDef_1026; rw [if_neg h0, if_pos h2]
    have log_sum_prod_exists_lem := artin_galois_eq_lem_7642 S c d 2 h2
    rw [e]
    refine artin_galois_le_lem_3066 S.polynomial_rings_lt_lem_158 hu0 (hB log_sum_prod_exists_lem) ?_
    have h := artin_galois_le_lem_570 D S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ c hw hnc (hφ' c) log_sum_prod_exists_lem
    rw [core_arithmetic_le_lem_1142] at h
    exact le_trans h h_step_hyp_26376
  have h1 := artin_galois_eq_lem_7468 (S.w d) c hE h0 h2
  have e : artinGaloisDef_1026 D (S.w d) (S.δ d) c = coreArithmeticDef_1270 D (S.δ d) (artinGaloisDef_1572 c) := by
    unfold artinGaloisDef_1026; rw [if_neg h0, if_neg h2]; rfl
  have m1 := artin_galois_eq_lem_7642 S c d 1 h1
  rw [e]
  refine artin_galois_le_lem_3066 S.polynomial_rings_lt_lem_158 hu0 (hC m1) ?_
  obtain ⟨-, h_step_hyp_30582, h_step_hyp_16674, h_step_hyp_7338⟩ := artin_galois_eq_lem_1942 D S.polynomial_rings_lt_lem_158 S.δ0 c
  have h_step_hyp_49876 : norm_le_lem S.polynomial_rings_lt_lem_158 (artinGaloisDef_1572 c) ≠ 0 := by rw [h_step_hyp_30582]; exact hnc
  have h_step_hyp_12540 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_1572 c 2) = norm_le_lem S.polynomial_rings_lt_lem_158 (artinGaloisDef_1572 c) := by rw [h_step_hyp_30582]; exact m1
  have h := artin_galois_le_lem_570 D S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) φ (artinGaloisDef_1572 c) hw h_step_hyp_49876
    (hφ' (artinGaloisDef_1572 c)) h_step_hyp_12540
  rw [h_step_hyp_30582, h_step_hyp_16674, h_step_hyp_7338, core_arithmetic_le_lem_1142] at h
  exact le_trans h h_step_hyp_26376

theorem artin_galois_exists_lem_298 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (s : Bool) (linear_recurrence_eq_lem_476 : Fin 4) :
    (∃ k, coreArithmeticDef_182 k (complex_analytic_eq_lem_4 a ζ (0, s)) = coreArithmeticDef_182 linear_recurrence_eq_lem_476 a) ∧
    (∃ k, coreArithmeticDef_182 k (complex_analytic_eq_lem_4 a ζ (1, s)) = artinGaloisDef_1572 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 a)) ∧
    ∃ k, coreArithmeticDef_182 k (complex_analytic_eq_lem_4 a ζ (2, s)) = lin_indep_exists_lem ζ 2 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 a) ∨
      coreArithmeticDef_182 k (complex_analytic_eq_lem_4 a ζ (2, s)) = ![ζ * coreArithmeticDef_182 linear_recurrence_eq_lem_476 a 0, coreArithmeticDef_182 linear_recurrence_eq_lem_476 a 3, ζ * coreArithmeticDef_182 linear_recurrence_eq_lem_476 a 2, coreArithmeticDef_182 linear_recurrence_eq_lem_476 a 1] := by
  cases s <;> fin_cases linear_recurrence_eq_lem_476
  · refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, 0, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [coreArithmeticDef_182, complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, artinGaloisDef_1572]
  · refine ⟨⟨1, ?_⟩, ⟨2, ?_⟩, 3, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [coreArithmeticDef_182, complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, artinGaloisDef_1572]
  · refine ⟨⟨2, ?_⟩, ⟨1, ?_⟩, 2, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [coreArithmeticDef_182, complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, artinGaloisDef_1572]
  · refine ⟨⟨3, ?_⟩, ⟨3, ?_⟩, 1, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [coreArithmeticDef_182, complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, artinGaloisDef_1572]
  · refine ⟨⟨2, ?_⟩, ⟨2, ?_⟩, 2, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [coreArithmeticDef_182, complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, artinGaloisDef_1572]
  · refine ⟨⟨3, ?_⟩, ⟨0, ?_⟩, 1, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [coreArithmeticDef_182, complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, artinGaloisDef_1572]
  · refine ⟨⟨0, ?_⟩, ⟨3, ?_⟩, 0, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [coreArithmeticDef_182, complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, artinGaloisDef_1572]
  · refine ⟨⟨1, ?_⟩, ⟨1, ?_⟩, 3, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [coreArithmeticDef_182, complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, artinGaloisDef_1572]

theorem inj_eq_lem_570 {F : Type} (a : Fin 4 → F) (linear_recurrence_eq_lem_476 : Fin 4) :
    ∃ π : Fin 4 → Fin 4, Function.Injective π ∧ ∀ i, coreArithmeticDef_182 linear_recurrence_eq_lem_476 a i = a (π i) := by
  fin_cases linear_recurrence_eq_lem_476
  · exact ⟨![0, 1, 2, 3], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![1, 0, 3, 2], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![2, 3, 0, 1], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![3, 2, 1, 0], by decide, fun i => by fin_cases i <;> rfl⟩

theorem artin_galois_exists_lem_530 (hR : MatrixLinearNs100) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (h3 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (q : Fin 3 × Bool) (linear_recurrence_eq_lem_476 : Fin 4) :
    ∃ (c : Fin 4 → F) (m : ℕ), (∃ k, c = coreArithmeticDef_182 k (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ∧
      c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8 ∧ (∀ i, c i ≠ 0) ∧
      (∀ v : Valuation F Γ, norm_le_lem v c = norm_le_lem v a) ∧
      max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 c) ≤ max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ∧
      IsArtinGaloisPropPred26 D S.polynomial_rings_lt_lem_158 S.δ0 c (algebraMap K F z ^ m) (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 a)) (norm_le_lem S.polynomial_rings_lt_lem_158 a)
        (S.polynomial_rings_lt_lem_158 2 * max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ^ 2) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have prop_fld_972 : algebraMap K F z ≠ 0 := by
    intro h0; rw [h0] at hζ; norm_num at hζ
  have hw : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have hap : ConvexMeasureNs14 2 S.polynomial_rings_lt_lem_158 S.δ0 := S.matrix_linear_eq_lem_1908
  obtain ⟨π, hπi, hπ⟩ := inj_eq_lem_570 a linear_recurrence_eq_lem_476
  set b := coreArithmeticDef_182 linear_recurrence_eq_lem_476 a with h_step_hyp_54758
  have h_eq_hyp_6258 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 := by
    have := hs.eq
    fin_cases linear_recurrence_eq_lem_476 <;> simp [h_step_hyp_54758, coreArithmeticDef_182, core_arithmetic_prop_lem_170] <;>
      first | linear_combination this | linear_combination -this
  have polynomial_rings_eq_lem_496 : ∀ i, b i ≠ 0 := fun i => by rw [hπ i]; exact hs.ne _
  have hG := artin_galois_eq_lem_1942 D S.polynomial_rings_lt_lem_158 S.δ0 a
  obtain ⟨hnb, h_step_hyp_48370, h_step_hyp_15650⟩ := hG.1 linear_recurrence_eq_lem_476
  have h_step_hyp_50678 : ∀ v : Valuation F Γ, norm_le_lem v b = norm_le_lem v a := fun v => artin_galois_eq_lem_6190 v a linear_recurrence_eq_lem_476
  have h_mem_hyp_4052 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (b i)) (S.polynomial_rings_lt_lem_158 (b j)) = norm_le_lem S.polynomial_rings_lt_lem_158 b := by
    intro i j hij
    rw [hπ i, hπ j, hnb]
    exact h3 _ _ (hπi.ne hij)
  have hn : norm_le_lem S.polynomial_rings_lt_lem_158 b ≠ 0 := by
    intro h0
    have h1 : S.polynomial_rings_lt_lem_158 (b 0) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 b :=
      Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (b i)) (Finset.mem_univ 0)
    rw [h0, le_zero_iff, Valuation.zero_iff] at h1
    exact polynomial_rings_eq_lem_496 0 h1
  have h_le_hyp_12414 : max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 b) = max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) := by
    rw [h_step_hyp_48370, h_step_hyp_15650]
  obtain ⟨i, s⟩ := q
  obtain ⟨⟨linear_recurrence_eq_lem_486, schemes_curves_mem_lem_272⟩, ⟨linear_recurrence_eq_lem_500, core_arithmetic_eq_lem_1694⟩, ⟨linear_recurrence_eq_lem_320, prop_fld_1940⟩⟩ := artin_galois_exists_lem_298 (algebraMap K F z) a s linear_recurrence_eq_lem_476
  fin_cases i
  ·
    have hH := (artin_galois_prop_lem_1068 hR D S.polynomial_rings_lt_lem_158 S.δ0 hw hap b h_eq_hyp_6258 polynomial_rings_eq_lem_496 h_mem_hyp_4052).1
    refine ⟨b, 0, ⟨linear_recurrence_eq_lem_486, schemes_curves_mem_lem_272.symm⟩, h_eq_hyp_6258, polynomial_rings_eq_lem_496, h_step_hyp_50678, le_of_eq h_le_hyp_12414, ?_⟩
    rw [pow_zero, ← hnb, ← h_le_hyp_12414]
    exact hH
  ·
    have hH := (artin_galois_prop_lem_1068 hR D S.polynomial_rings_lt_lem_158 S.δ0 hw hap b h_eq_hyp_6258 polynomial_rings_eq_lem_496 h_mem_hyp_4052).2
    have hG' := artin_galois_eq_lem_1942 D S.polynomial_rings_lt_lem_158 S.δ0 b
    refine ⟨artinGaloisDef_1572 b, 0, ⟨linear_recurrence_eq_lem_500, core_arithmetic_eq_lem_1694.symm⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [artinGaloisDef_1572, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
      linear_combination h_eq_hyp_6258
    · intro i; fin_cases i <;> simp [artinGaloisDef_1572, polynomial_rings_eq_lem_496]
    · intro v; rw [(artin_galois_eq_lem_1942 D v S.δ0 b).2.1, h_step_hyp_50678]
    · rw [hG'.2.2.1, hG'.2.2.2, h_le_hyp_12414]
    · rw [pow_zero, ← hnb, ← h_le_hyp_12414]
      exact hH
  ·
    have hk := artin_galois_le_lem_2620 hR S.polynomial_rings_lt_lem_158 S.δ0 hw hap z hz
    have hI := artin_galois_prop_lem_934 hR D S.polynomial_rings_lt_lem_158 S.δ0 hw hap z hz hk b h_eq_hyp_6258 polynomial_rings_eq_lem_496 h_mem_hyp_4052
    have hF := artin_galois_le_lem_880 D S.polynomial_rings_lt_lem_158 S.δ0 hw hap z hz hk b hn
    rcases prop_fld_1940 with prop_fld_1940 | prop_fld_1940
    · refine ⟨lin_indep_exists_lem (algebraMap K F z) 2 b, 4, ⟨linear_recurrence_eq_lem_320, prop_fld_1940.symm⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [lin_indep_exists_lem, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
        linear_combination (b 1 ^ 8 - b 3 ^ 8) * hζ + h_eq_hyp_6258
      · intro i; fin_cases i <;> simp [lin_indep_exists_lem, polynomial_rings_eq_lem_496, prop_fld_972]
      · intro v
        rw [← h_step_hyp_50678 v]
        simp [lin_indep_exists_lem, norm_le_lem, artin_galois_lt_lem_378, artin_galois_eq_lem_9542 v hζ, max_comm, max_left_comm]
      · rw [hF.1, ← h_le_hyp_12414]; exact max_le (le_max_left _ _) hF.2.1
      · rw [← hnb, ← h_le_hyp_12414]; exact hI.1
    · refine ⟨![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1], 11, ⟨linear_recurrence_eq_lem_320, prop_fld_1940.symm⟩,
        ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
        linear_combination (b 0 ^ 8 - b 2 ^ 8) * hζ - h_eq_hyp_6258
      · intro i; fin_cases i <;> simp [polynomial_rings_eq_lem_496, prop_fld_972]
      · intro v
        rw [← h_step_hyp_50678 v]
        simp [norm_le_lem, artin_galois_lt_lem_378, artin_galois_eq_lem_9542 v hζ, max_comm, max_left_comm]
      · rw [hF.2.2.1, ← h_le_hyp_12414]; exact max_le (le_max_left _ _) hF.2.2.2
      · rw [← hnb, ← h_le_hyp_12414]; exact hI.2

theorem artin_galois_prop_lem_540 (hR : MatrixLinearNs100) (hC : Choice) (hT : IsWittSubspaceEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (hB : ConvexMeasureNs48 S a (algebraMap K F z) X)
    (h_eq_hyp_6070 : S.polynomial_rings_lt_lem_158 2 * X < matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z))
    (hno : ¬ ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (h_exists_hyp_172 : ¬ ∃ q, IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (abs_exists_lem_488 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) = coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 a) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ k = matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * norm_le_lem (S.w d) a ^ k ≤ max (matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.polynomial_rings_lt_lem_158 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h3 := artin_galois_eq_lem_3890 S.polynomial_rings_lt_lem_158 a hs.ne z hz h_exists_hyp_172
  obtain ⟨linear_recurrence_eq_lem_476, core_arithmetic_exists_lem_758⟩ := artin_galois_exists_lem_974 D S.polynomial_rings_lt_lem_158 S.δ0 a
  have hg0 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 a)) * norm_le_lem S.polynomial_rings_lt_lem_158 a = matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) := by
    rw [abs_exists_lem_488, core_arithmetic_exists_lem_758, artin_galois_eq_lem_4430, artin_galois_eq_lem_6190, mul_comm]
  refine ⟨artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 a), 1, one_pos, by rw [pow_one]; exact hg0, ?_⟩
  have h_le_hyp_286 := artin_galois_le_lem_2370 S a _ X hB hno h_exists_hyp_172
  refine core_arithmetic_le_lem_884 S a (fun d => max (matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.polynomial_rings_lt_lem_158 2 * X)) _ 1 ?_
  intro d
  obtain ⟨q, hq⟩ := artin_galois_exists_lem_872 hC hT K F D S a z hz hs hno h_exists_hyp_172 d
  obtain ⟨c, m, ⟨k, rfl⟩, hE, hc, h_eq_hyp_8556, hT', hW⟩ := artin_galois_exists_lem_530 hR K F D S a z hz hs h3 q linear_recurrence_eq_lem_476
  have hu : ∀ v : Valuation F Γ, v (algebraMap K F z ^ m) = 1 := fun v => by
    rw [map_pow, artin_galois_eq_lem_9542 v hζ, one_pow]
  obtain ⟨H, h_le_hyp_1782, h_step_hyp_49376⟩ := artin_galois_prop_lem_2830 S a (coreArithmeticDef_182 linear_recurrence_eq_lem_476 a) _ _ (hu _) (fun _ => hu _) hE hc (h_eq_hyp_8556 _)
    (fun _ => h_eq_hyp_8556 _) hT' hW d
  refine ⟨H, ?_, ?_⟩
  · rw [pow_one, h_le_hyp_1782, hq]
    refine le_trans ?_ (le_max_left _ _)
    unfold coreArithmeticDef_458
    exact Finset.le_sup (f := fun k => derivDef_100 D (S.w d) (S.δ d) (coreArithmeticDef_182 k (complex_analytic_eq_lem_4 a (algebraMap K F z) q)))
      (Finset.mem_univ k)
  · have h1 : S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 a) - H) * norm_le_lem S.polynomial_rings_lt_lem_158 a <
        S.polynomial_rings_lt_lem_158 (artinGaloisDef_1026 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 linear_recurrence_eq_lem_476 a)) * norm_le_lem S.polynomial_rings_lt_lem_158 a :=
      calc _ ≤ _ := h_step_hyp_49376
        _ ≤ S.polynomial_rings_lt_lem_158 2 * X := mul_le_mul' le_rfl h_le_hyp_286
        _ < _ := by rw [hg0]; exact h_eq_hyp_6070
    exact lt_of_mul_lt_mul_right' h1

theorem sum_eq_lem_32 : MatrixLinearNs100 → Choice → IsWittSubspaceEqPred → ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ),
    z ^ 8 = -1 → CoreArithmeticOneNs D a → ConvexMeasureNs48 S a (algebraMap K F z) X →
    S.polynomial_rings_lt_lem_158 2 * X < matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) →
    (∀ d, matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z)) →
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.polynomial_rings_lt_lem_158 g * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ k = matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * norm_le_lem (S.w d) a ^ k ≤ max (matrix_linear_eq_lem_166 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.polynomial_rings_lt_lem_158 2 * X) := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB h_eq_hyp_6070 hmax
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  by_cases h_step_hyp_14068 : ∃ q, CombinatoricsGraphNs72 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)
  · obtain ⟨q, hq⟩ := h_step_hyp_14068
    have abs_exists_lem_488 := ((hC K F D S.polynomial_rings_lt_lem_158 S.δ0 a _ S.small S.matrix_linear_eq_lem_1908 hζ hs q).2 hq).2.1
    by_cases h_le_hyp_13234 : IsCoreArithmeticLtPred20 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≤
      (S.polynomial_rings_lt_lem_158 2 * (IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2) ^ 2
    · rw [IsCoreArithmeticLePred184, if_pos h_le_hyp_13234] at abs_exists_lem_488
      exact artin_galois_prop_lem_2896 hR hC hT K F D S a z X hz hs hB h_eq_hyp_6070 hmax q hq h_le_hyp_13234 abs_exists_lem_488
    · rw [IsCoreArithmeticLePred184, if_neg h_le_hyp_13234] at abs_exists_lem_488
      exact artin_galois_prop_lem_454 hR hC hT K F D S a z X hz hs hB h_eq_hyp_6070 hmax q hq h_le_hyp_13234 abs_exists_lem_488
  · by_cases h2 : ∃ q, IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1
    · have abs_exists_lem_488 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) = coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) h2.choose) := by
        rw [matrix_linear_eq_lem_166, dif_neg h_step_hyp_14068, dif_pos h2]
      exact artin_galois_prop_lem_2948 hR hC hT K F D S a z X hz hs hB h_eq_hyp_6070 hmax h_step_hyp_14068 h2.choose h2.choose_spec abs_exists_lem_488
    · have abs_exists_lem_488 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) = coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 a := by
        rw [matrix_linear_eq_lem_166, dif_neg h_step_hyp_14068, dif_neg h2]
      exact artin_galois_prop_lem_540 hR hC hT K F D S a z X hz hs hB h_eq_hyp_6070 hmax h_step_hyp_14068 h2 abs_exists_lem_488

end ArtinGaloisNs608

theorem ArtinGaloisNs608 : CoreArithmeticNs228 IsArtinGaloisLePred146 := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB h_eq_hyp_6070 hmax
  obtain ⟨g, k, hk, hg, hd⟩ := ArtinGaloisNs608.sum_eq_lem_32 hR hC hT K F D S a z X hz hs hB h_eq_hyp_6070 hmax
  have matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 (S.polynomial_rings_lt_lem_158 2 * X) = 0 := by
    have h2 : IsPolynomialRingsIffPred48 (S.polynomial_rings_lt_lem_158 2) = 0 := S.prop_fld_810 2
    have hX : IsPolynomialRingsIffPred48 X = 0 := hB.2.1
    by_cases h : S.polynomial_rings_lt_lem_158 2 = 0
    · simp [h, IsPolynomialRingsIffPred48]
    · have hm : S.polynomial_rings_lt_lem_158 2 * X ≠ 0 := mul_ne_zero h hB.1
      unfold IsPolynomialRingsIffPred48 at h2 hX ⊢
      rw [dif_neg h] at h2
      rw [dif_neg hB.1] at hX
      rw [dif_neg hm]
      have : WithZero.unzero hm = WithZero.unzero h * WithZero.unzero hB.1 := by
        apply WithZero.coe_injective; simp
      rw [this, toAdd_mul]
      simp only [ofLex_add, Prod.snd_add, neg_add] at *
      omega
  rw [← hg] at h_eq_hyp_6070 hmax ⊢
  exact ArtinGaloisNs608.artin_galois_eq_lem_1654 S a hs.ne _ _ g k hk matrix_linear_eq_lem_1488 h_eq_hyp_6070 hmax hd

end Arithmetic2.ArtinGaloisNs1284
