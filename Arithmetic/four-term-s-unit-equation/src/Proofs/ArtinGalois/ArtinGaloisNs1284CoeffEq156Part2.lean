import Proofs.ArtinGalois.ArtinGaloisNs1284AbsSumNe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1284

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 IntermediateField

namespace ArtinGaloisNs1102

theorem coeff_eq_lem_156 {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (matrixLinearDef_900 γ, -IsPolynomialRingsIffPred48 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [matrixLinearDef_900, IsPolynomialRingsIffPred48]

theorem val_iff_lem {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ = matrixLinearDef_900 γ') :
    γ ≤ γ' ↔ IsPolynomialRingsIffPred48 γ' ≤ IsPolynomialRingsIffPred48 γ := by
  have e : γ ≤ γ' ↔ toLex (matrixLinearDef_900 γ, -IsPolynomialRingsIffPred48 γ) ≤ toLex (matrixLinearDef_900 γ', -IsPolynomialRingsIffPred48 γ') := by
    conv_lhs => rw [coeff_eq_lem_156 h, coeff_eq_lem_156 h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨-, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩

theorem prime_spectrum_fin_place_log_height_ne_zero_lem {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ = matrixLinearDef_900 γ') (ho : IsPolynomialRingsIffPred48 γ = IsPolynomialRingsIffPred48 γ') :
    γ = γ' := by
  rw [coeff_eq_lem_156 h, coeff_eq_lem_156 h', hl, ho]

theorem artin_galois_eq_zero_lem_916 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (g : F) (h : ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (S.w d g)) (d : S.Dir) :
    IsPolynomialRingsIffPred48 (S.w d g) = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  have hp := finsum_pos h ⟨d, lt_of_le_of_ne (h d) (Ne.symm coeff_ne_zero_of_val_lem)⟩ (S.fin g)
  rw [S.sum g] at hp
  exact lt_irrefl _ hp

theorem artin_galois_eq_lem_9292 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (Y : Γ) (hY : Y ≠ 0) (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 Y = 0)
    (f : S.Dir → Γ) (core_arithmetic_eq_zero_lem_46 : ∀ d, f d ≠ 0) (hf : ∀ d, f d ≤ Y) (hlg : ∀ d, matrixLinearDef_900 (f d) = matrixLinearDef_900 Y)
    (g : F) (hg0 : g ≠ 0) (hgl : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g) = matrixLinearDef_900 Y) (hg : ∀ d, S.w d g ≤ f d) (d : S.Dir) :
    f d = Y := by
  have hw0 : ∀ d, S.w d g ≠ 0 := fun d => by simpa using hg0
  have hwl : ∀ d, matrixLinearDef_900 (S.w d g) = matrixLinearDef_900 (f d) := fun d => by rw [S.size, hgl, hlg]
  have h1 : ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (f d) := fun d => by
    have := (val_iff_lem (core_arithmetic_eq_zero_lem_46 d) hY (hlg d)).mp (hf d); omega
  have h2 : ∀ d, IsPolynomialRingsIffPred48 (f d) ≤ IsPolynomialRingsIffPred48 (S.w d g) := fun d => (val_iff_lem (hw0 d) (core_arithmetic_eq_zero_lem_46 d) (hwl d)).mp (hg d)
  have h3 := artin_galois_eq_zero_lem_916 S g (fun d => le_trans (h1 d) (h2 d)) d
  exact prime_spectrum_fin_place_log_height_ne_zero_lem (core_arithmetic_eq_zero_lem_46 d) hY (hlg d) (by have := h1 d; have := h2 d; omega)

theorem schemes_curves_mem_lem_314 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (ht : Top S a ζ X)
    (hR : ∀ d, ¬ ∃ q, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a ζ q))
    (hx : ∀ d, X ^ 2 ≤ IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a ζ) (d : S.Dir) :
    CoreArithmeticNs96 D (S.w d) (S.δ d) a ζ X :=
  ⟨hR d, le_antisymm (ht.1.2.2.2 d) (hx d), ht.2.2.2 d⟩


theorem artin_galois_eq_lem_2480 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_le_lem w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold norm_le_lem
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · have h := fun i => Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem artin_galois_eq_lem_3624 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one' h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow' h1 (by norm_num)))

theorem artin_galois_eq_lem_2094 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap]
  simp

theorem artin_galois_exists_lem_782 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ (σ τ : Fin 4 → Fin 4) (c : Fin 4 → F), (∀ i, σ (τ i) = i) ∧ (∀ i, c i = 1 ∨ c i = ζ) ∧
      ∀ i, complex_analytic_eq_lem_4 a ζ q i = c i * a (σ i) := by
  rcases q with ⟨i, s⟩
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], ![0, 1, 2, 3], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]⟩
  · exact ⟨![2, 3, 0, 1], ![2, 3, 0, 1], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨![0, 2, 1, 3], ![0, 2, 1, 3], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]⟩
  · exact ⟨![1, 3, 0, 2], ![2, 0, 3, 1], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]⟩
  · exact ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩

theorem artin_galois_eq_lem_10556 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (q : Fin 3 × Bool) : norm_le_lem w (complex_analytic_eq_lem_4 a ζ q) = norm_le_lem w a := by
  obtain ⟨σ, τ, c, hστ, hc, hb⟩ := artin_galois_exists_lem_782 a ζ q
  have hw : ∀ i, w (complex_analytic_eq_lem_4 a ζ q i) = w (a (σ i)) := fun i => by
    rw [hb, map_mul]
    rcases hc i with h | h <;> simp [h, hζ]
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      (hw i).trans_le (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _))
  · refine Finset.sup_le fun i _ => ?_
    rw [← hστ i, ← hw]
    exact Finset.le_sup (f := fun i => w (complex_analytic_eq_lem_4 a ζ q i)) (Finset.mem_univ _)

theorem artin_galois_eq_lem_6896 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hζ : w (algebraMap K F z) = 1)
    (q : Fin 3 × Bool) : tensor_liouville_eq_lem D w (complex_analytic_eq_lem_4 a (algebraMap K F z) q) = tensor_liouville_eq_lem D w a := by
  obtain ⟨σ, τ, c, hστ, hc, hb⟩ := artin_galois_exists_lem_782 a (algebraMap K F z) q
  have hD : ∀ i, D (complex_analytic_eq_lem_4 a (algebraMap K F z) q i) = c i * D (a (σ i)) := fun i => by
    rw [hb]
    rcases hc i with h | h
    · simp [h]
    · rw [h, artin_galois_eq_lem_2094]
  have hw : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a (algebraMap K F z) q) i j) = w (mvpoly_poly_coeff_ne_zero_lem D a (σ i) (σ j)) :=
    fun i j => by
    have e : mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a (algebraMap K F z) q) i j = c i * c j * mvpoly_poly_coeff_ne_zero_lem D a (σ i) (σ j) := by
      unfold mvpoly_poly_coeff_ne_zero_lem
      rw [hD i, hD j, hb i, hb j]
      ring
    rw [e, map_mul, map_mul]
    rcases hc i with h | h <;> rcases hc j with h' | h' <;> simp [h, h', hζ]
  unfold tensor_liouville_eq_lem
  rw [artin_galois_eq_lem_10556 w a _ hζ q]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun p _ => (hw p.1 p.2).trans_le
      (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a p.1 p.2))
        (Finset.mem_univ (σ p.1, σ p.2)))
  · refine Finset.sup_le fun p _ => ?_
    have := Finset.le_sup
      (f := fun p : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a (algebraMap K F z) q) p.1 p.2))
      (Finset.mem_univ (τ p.1, τ p.2))
    calc w (mvpoly_poly_coeff_ne_zero_lem D a p.1 p.2) = w (mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a (algebraMap K F z) q) (τ p.1) (τ p.2)) := by
          rw [hw, hστ, hστ]
      _ ≤ _ := this

theorem artin_galois_eq_lem_4028 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j : Fin 4) : mvpoly_poly_coeff_ne_zero_lem D b j i = - mvpoly_poly_coeff_ne_zero_lem D b i j := by
  unfold mvpoly_poly_coeff_ne_zero_lem; ring


theorem artin_galois_le_lem_290 {F : Type} [Field F] (w : Valuation F Γ) (g A B : F) (G : Γ)
    (hg : w g ≤ G) (e : g = A + B) : w A ≤ max G (w B) := by
  have h : A = g - B := by rw [e]; ring
  rw [h]
  exact (Valuation.map_sub w g B).trans (max_le_max hg le_rfl)

theorem artin_galois_le_lem_38 {F : Type} [Field F] (w : Valuation F Γ) (g A B C : F) (G : Γ)
    (hg : w g ≤ G) (e : g = A + B + C) : w B ≤ max G (max (w A) (w C)) := by
  have h : B = g - A - C := by rw [e]; ring
  rw [h]
  calc w (g - A - C) ≤ max (w (g - A)) (w C) := Valuation.map_sub w _ _
    _ ≤ max (max (w g) (w A)) (w C) := max_le_max (Valuation.map_sub w _ _) le_rfl
    _ ≤ max G (max (w A) (w C)) :=
      max_le (max_le (le_max_of_le_left hg) (le_max_of_le_right (le_max_left _ _)))
        (le_max_of_le_right (le_max_right _ _))

theorem artin_galois_lt_lem_504 {F : Type} [Field F] (w : Valuation F Γ) (x y z : F) (g : Γ)
    (hx : w x < g) (hy : w y < g) (hz : w z < g) : w (x + y - z) < g := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt w (Valuation.map_add_lt w hx hy) (by rwa [Valuation.map_neg])

theorem artin_galois_le_lem_3346 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (h_dvd_hyp_98 : (8 : F) ≠ 0) (μ n m : Γ) (h0 : w (b 0) ≤ μ) (h1 : w (b 1) ≤ μ) (hμ : μ < n)
    (h2 : w (b 2) = n) (h3 : w (b 3) = n) (matrix_linear_eq_zero_lem_508 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 2) ≤ m) (prop_fld_212 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) ≤ m)
    (i j : Fin 4) : w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ m := by
  have hn : 0 < n := lt_of_le_of_lt zero_le hμ
  have h_le_hyp_9664 : 0 < n ^ 7 := pow_pos hn 7
  have h_le_hyp_8362 : μ ^ 7 ≤ n ^ 7 := pow_le_pow_left' hμ.le 7
  have hS : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    have hd := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.reduceSub] at hd
    have h_step_hyp_1134 : (8 : F) * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
        b 2 ^ 7 * D (b 2)) = 0 := by
      push_cast at hd
      linear_combination hd
    exact (mul_eq_zero.mp h_step_hyp_1134).resolve_left h_dvd_hyp_98
  have abelianHeightsDef_526 : b 3 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 3 = b 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 + b 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 0 2 := by
    unfold mvpoly_poly_coeff_ne_zero_lem; linear_combination b 0 * hS - D (b 0) * heq
  have r1 : b 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 1 2 = b 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 1 0 + b 3 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 := by
    unfold mvpoly_poly_coeff_ne_zero_lem; linear_combination -(b 1) * hS + D (b 1) * heq
  have r2 : b 3 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 2 3 = b 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 2 1 - b 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 2 0 := by
    unfold mvpoly_poly_coeff_ne_zero_lem; linear_combination b 2 * hS - D (b 2) * heq
  have core_arithmetic_ne_zero_lem_632 : b 2 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 = b 0 * mvpoly_poly_coeff_ne_zero_lem D b 2 1 - b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 0 := by
    unfold mvpoly_poly_coeff_ne_zero_lem; ring
  have hp : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b j i) = w (mvpoly_poly_coeff_ne_zero_lem D b i j) := fun i j => by
    rw [artin_galois_eq_lem_4028, Valuation.map_neg]
  have hs : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ m → w (mvpoly_poly_coeff_ne_zero_lem D b j i) ≤ m := fun i j h => by rw [hp]; exact h
  have e1 : n ^ 7 * w (mvpoly_poly_coeff_ne_zero_lem D b 1 2) ≤ max (μ ^ 7 * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) (n ^ 7 * m) := by
    have h := congrArg w r1
    rw [map_mul, map_pow, h2] at h
    rw [h]
    refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul, map_pow, hp 0 1]; exact mul_le_mul_left (pow_le_pow_left' h0 7) _
    · rw [map_mul, map_pow, h3]; exact mul_le_mul_right prop_fld_212 _
  have e2 : n * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ μ * max (w (mvpoly_poly_coeff_ne_zero_lem D b 1 2)) m := by
    have h := congrArg w core_arithmetic_ne_zero_lem_632
    rw [map_mul, h2] at h
    rw [h]
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_mul, map_mul, hp 1 2, hp 0 2, mul_max]
    exact max_le_max (mul_le_mul' h0 le_rfl) (mul_le_mul' h1 matrix_linear_eq_zero_lem_508)
  have matrix_linear_le_lem_662 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ m := by
    by_contra hc
    push Not at hc
    have h12 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 2) ≤ w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) := by
      have h : n ^ 7 * w (mvpoly_poly_coeff_ne_zero_lem D b 1 2) ≤ n ^ 7 * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) :=
        e1.trans (max_le (mul_le_mul_left h_le_hyp_8362 _) (mul_le_mul_right hc.le _))
      exact le_of_mul_le_mul_left h h_le_hyp_9664
    have hp0 : 0 < w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) := lt_of_le_of_lt zero_le hc
    have h : n * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ μ * w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) :=
      e2.trans (mul_le_mul_right (max_le h12 hc.le) _)
    exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right hμ hp0))
  have h12 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 2) ≤ m := by
    have h : n ^ 7 * w (mvpoly_poly_coeff_ne_zero_lem D b 1 2) ≤ n ^ 7 * m :=
      e1.trans (max_le (mul_le_mul' h_le_hyp_8362 matrix_linear_le_lem_662) le_rfl)
    exact le_of_mul_le_mul_left h h_le_hyp_9664
  have h_ne_zero_hyp_410 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 3) ≤ m := by
    have h := congrArg w abelianHeightsDef_526
    rw [map_mul, map_pow, h3] at h
    have h' : n ^ 7 * w (mvpoly_poly_coeff_ne_zero_lem D b 0 3) ≤ n ^ 7 * m := by
      rw [h]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow]; exact mul_le_mul' ((pow_le_pow_left' h1 7).trans h_le_hyp_8362) matrix_linear_le_lem_662
      · rw [map_mul, map_pow, h2]; exact mul_le_mul_right matrix_linear_eq_zero_lem_508 _
    exact le_of_mul_le_mul_left h' h_le_hyp_9664
  have h23 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) ≤ m := by
    have h := congrArg w r2
    rw [map_mul, map_pow, h3] at h
    have h' : n ^ 7 * w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) ≤ n ^ 7 * m := by
      rw [h]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow, hp 1 2]; exact mul_le_mul' ((pow_le_pow_left' h1 7).trans h_le_hyp_8362) h12
      · rw [map_mul, map_pow, hp 0 2]; exact mul_le_mul' ((pow_le_pow_left' h0 7).trans h_le_hyp_8362) matrix_linear_eq_zero_lem_508
    exact le_of_mul_le_mul_left h' h_le_hyp_9664
  have hd : ∀ i, w (mvpoly_poly_coeff_ne_zero_lem D b i i) ≤ m := fun i => by simp [mvpoly_poly_coeff_ne_zero_lem]
  fin_cases i <;> fin_cases j <;>
    first
    | exact hd _ | exact matrix_linear_le_lem_662 | exact h12 | exact h_ne_zero_hyp_410 | exact h23 | exact matrix_linear_eq_zero_lem_508 | exact prop_fld_212
    | exact hs _ _ matrix_linear_le_lem_662 | exact hs _ _ h12 | exact hs _ _ h_ne_zero_hyp_410 | exact hs _ _ h23
    | exact hs _ _ matrix_linear_eq_zero_lem_508 | exact hs _ _ prop_fld_212

theorem artin_galois_not_lem_4 (t X M T p log_sum_prod_exists_lem abelian_heights_eq_lem_2914 A B : Γ) (ht : t < 1) (hM : M < 1) (hX : X ≠ 0)
    (hx : max (p * T) (log_sum_prod_exists_lem ^ 2) = X) (hR : ¬ (p < M * T ∧ log_sum_prod_exists_lem < M * T))
    (h1 : log_sum_prod_exists_lem ^ 2 ≤ max (t * X) (M * T * p)) (h2 : abelian_heights_eq_lem_2914 ^ 2 ≤ max (t * X) (M * T * p))
    (hA : A * p ≤ max (t * X) (max (M ^ 7 * abelian_heights_eq_lem_2914 ^ 2) (M ^ 9 * T ^ 2)))
    (hB : B * p ≤ max (t * X) (max (M ^ 7 * log_sum_prod_exists_lem ^ 2) (M ^ 9 * T ^ 2)))
    (hT : T ≤ max A B) : False := by
  have h_step_hyp_61424 : 0 < X := zero_lt_iff.mpr hX
  have htX : t * X < X := mul_lt_of_lt_one_left h_step_hyp_61424 ht
  have hlt : ∀ (k : ℕ) (y : Γ), k ≠ 0 → y ≤ X → M ^ k * y < X := fun k y hk hy =>
    lt_of_le_of_lt (mul_le_mul_right hy _) (mul_lt_of_lt_one_left h_step_hyp_61424 (pow_lt_one' hM hk))
  have hpT : p * T ≤ X := hx ▸ le_max_left _ _
  have h_lt_hyp_1740 : M * T * p < X := by
    have h := hlt 1 (p * T) one_ne_zero hpT
    rwa [pow_one, mul_comm p T, ← mul_assoc] at h
  have matrix_linear_eq_zero_lem_508 : log_sum_prod_exists_lem ^ 2 < X := lt_of_le_of_lt h1 (max_lt htX h_lt_hyp_1740)
  have prop_fld_212 : abelian_heights_eq_lem_2914 ^ 2 < X := lt_of_le_of_lt h2 (max_lt htX h_lt_hyp_1740)
  have hXe : p * T = X := by
    rcases max_choice (p * T) (log_sum_prod_exists_lem ^ 2) with h | h
    · rw [h] at hx; exact hx
    · rw [h] at hx; exact absurd hx (ne_of_lt matrix_linear_eq_zero_lem_508)
  have hc : M ^ 9 * T ^ 2 < X := by
    rcases not_and_or.mp hR with h | h <;> push Not at h
    · have e : M ^ 9 * T ^ 2 = M ^ 8 * (M * T * T) := by
        rw [mul_assoc M, ← sq, ← mul_assoc, ← pow_succ]
      rw [e]
      exact hlt 8 _ (by norm_num) (le_trans (mul_le_mul_left h T) hpT)
    · have e : M ^ 9 * T ^ 2 = M ^ 7 * (M * T) ^ 2 := by
        rw [mul_pow, ← mul_assoc, ← pow_add]
      rw [e]
      exact lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left' h 2) _)
        (hlt 7 _ (by norm_num) matrix_linear_eq_zero_lem_508.le)
  have h_step_hyp_53576 : p * A < X := by
    rw [mul_comm]
    exact lt_of_le_of_lt hA (max_lt htX (max_lt (hlt 7 _ (by norm_num) prop_fld_212.le) hc))
  have h_step_hyp_24618 : p * B < X := by
    rw [mul_comm]
    exact lt_of_le_of_lt hB (max_lt htX (max_lt (hlt 7 _ (by norm_num) matrix_linear_eq_zero_lem_508.le) hc))
  have h : p * T < X := by
    refine lt_of_le_of_lt (mul_le_mul_right hT p) ?_
    rw [mul_max]
    exact max_lt h_step_hyp_53576 h_step_hyp_24618
  exact absurd hXe (ne_of_lt h)

theorem artin_galois_eq_lem_758 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : polynomial_rings_eq_lem D δ ![b 2, b 3, b 0, b 1] 0 = polynomial_rings_eq_lem D δ b 2 := by
  simp only [polynomial_rings_eq_lem]
  congr 1
  simp only [mvpolyPolyMvpolyDef, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem artin_galois_eq_lem_228 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : polynomial_rings_eq_lem D δ ![b 3, b 2, b 1, b 0] 0 = - polynomial_rings_eq_lem D δ b 3 := by
  simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem artin_galois_eq_lem_4338 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : polynomial_rings_eq_lem D δ ![b 1, b 0, b 3, b 2] 2 = - polynomial_rings_eq_lem D δ b 3 := by
  simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem artin_galois_not_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ)
    (hs : CoreArithmeticOneNs D b) (h_dvd_hyp_98 : (8 : F) ≠ 0) (ht : w 2 < 1) (hX : X ≠ 0) (hM : IsCoreArithmeticEqPred w b < 1)
    (hR : ¬ CombinatoricsGraphNs72 D w δ b) (hx : max (suppCoeffSumDef_2 D w b * tensor_liouville_eq_lem D w b) (mvpolyPolySumDef_62 D w δ b 2 ^ 2) = X)
    (hn : coreArithmeticDef_458 D w δ b ≤ w 2 * X) : False := by
  obtain ⟨heq, coeff_ne_zero_of_val_lem, -, -⟩ := hs
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem i)
  obtain ⟨n, hnA⟩ : ∃ n, norm_le_lem w b = n := ⟨_, rfl⟩
  obtain ⟨μ, h_finrank_hyp_26⟩ : ∃ μ, max (w (b 0)) (w (b 1)) = μ := ⟨_, rfl⟩
  have h0 : w (b 0) ≤ μ := h_finrank_hyp_26 ▸ le_max_left _ _
  have h1 : w (b 1) ≤ μ := h_finrank_hyp_26 ▸ le_max_right _ _
  have h_le_hyp_8176 := artin_galois_eq_lem_2480 w b
  rw [hnA, h_finrank_hyp_26] at h_le_hyp_8176
  have polynomial_rings_eq_lem_496 : w (b 0) ≤ n := h_le_hyp_8176 ▸ le_max_of_le_left h0
  have core_arithmetic_le_lem_1142 : 0 < n := lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) polynomial_rings_eq_lem_496
  have hem : IsCoreArithmeticEqPred w b = μ / n := by unfold IsCoreArithmeticEqPred; rw [hnA, h_finrank_hyp_26]
  have hμ : μ < n := by
    have h := hM
    rw [hem, div_lt_iff₀ core_arithmetic_le_lem_1142, one_mul] at h
    exact h
  have h23 : max (w (b 2)) (w (b 3)) = n := by
    rcases max_choice μ (max (w (b 2)) (w (b 3))) with h | h
    · rw [h] at h_le_hyp_8176; exact absurd h_le_hyp_8176 (ne_of_gt hμ)
    · rw [h] at h_le_hyp_8176; exact h_le_hyp_8176.symm
  have h_step_hyp_9564 : ∀ i, w (b i) < n → w (b i ^ 8) < n ^ 8 := fun i h => by
    rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have h2n : w (b 2) = n := by
    by_contra hc
    have hl : w (b 2) < n := lt_of_le_of_ne (h23 ▸ le_max_left _ _) hc
    have h3 : w (b 3) = n := by
      rcases max_choice (w (b 2)) (w (b 3)) with h | h
      · rw [h] at h23; exact absurd h23 hc
      · rw [h] at h23; exact h23
    have e : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by linear_combination heq
    have h := congrArg w e
    rw [map_pow, h3] at h
    exact absurd h (ne_of_gt (artin_galois_lt_lem_504 w _ _ _ _ (h_step_hyp_9564 1 (lt_of_le_of_lt h1 hμ))
      (h_step_hyp_9564 2 hl) (h_step_hyp_9564 0 (lt_of_le_of_lt h0 hμ))))
  have h_step_hyp_31410 : w (b 3) = n := by
    by_contra hc
    have hl : w (b 3) < n := lt_of_le_of_ne (h23 ▸ le_max_right _ _) hc
    have e : b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 := by linear_combination -heq
    have h := congrArg w e
    rw [map_pow, h2n] at h
    exact absurd h (ne_of_gt (artin_galois_lt_lem_504 w _ _ _ _ (h_step_hyp_9564 0 (lt_of_le_of_lt h0 hμ))
      (h_step_hyp_9564 3 hl) (h_step_hyp_9564 1 (lt_of_le_of_lt h1 hμ))))
  have matrix_linear_eq_lem_4296 : ∀ (x : F) (k : ℕ), w (x / b 2 ^ k) = w x / n ^ k := fun x k => by
    rw [Valuation.map_div, map_pow, h2n]
  have h_log_le_hyp_782 : ∀ (x : F) (k : ℕ), w (x / b 3 ^ k) = w x / n ^ k := fun x k => by
    rw [Valuation.map_div, map_pow, h_step_hyp_31410]
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ (x : Γ) (k : ℕ), x ≤ μ ^ k → x / n ^ k ≤ (μ / n) ^ k := fun x k h => by
    rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have det_eq_lem_132 : ∀ i, w (b i) ≤ μ → w (b i / b 2) ≤ μ / n := fun i h => by
    rw [Valuation.map_div, h2n, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have h_le_hyp_13608 : ∀ i, w (b i) ≤ μ → w (b i / b 3) ≤ μ / n := fun i h => by
    rw [Valuation.map_div, h_step_hyp_31410, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have h_step_hyp_5888 : w (b 3 / b 2) = 1 := by rw [Valuation.map_div, h2n, h_step_hyp_31410, div_self core_arithmetic_le_lem_1142.ne']
  have h_step_hyp_52270 : w (b 2 / b 3) = 1 := by rw [Valuation.map_div, h2n, h_step_hyp_31410, div_self core_arithmetic_le_lem_1142.ne']
  have hT : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) / n ^ 2 ≤ tensor_liouville_eq_lem D w b := fun i j => by
    unfold tensor_liouville_eq_lem
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
      (Finset.mem_univ (i, j))) _
  have hp : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) / n ^ 2 = suppCoeffSumDef_2 D w b := by unfold suppCoeffSumDef_2; rw [hnA]
  have hp' : w (mvpoly_poly_coeff_ne_zero_lem D b 1 0) / n ^ 2 = suppCoeffSumDef_2 D w b := by
    rw [artin_galois_eq_lem_4028, Valuation.map_neg, hp]
  have matrix_linear_eq_zero_lem_508 : w (polynomial_rings_eq_lem D δ b 2) / n ^ 3 = mvpolyPolySumDef_62 D w δ b 2 := by unfold mvpolyPolySumDef_62; rw [hnA]
  have prop_fld_212 : w (polynomial_rings_eq_lem D δ b 3) / n ^ 3 = mvpolyPolySumDef_62 D w δ b 3 := by unfold mvpolyPolySumDef_62; rw [hnA]
  have hbe : ∀ x y : F, w x ≤ μ → w y ≤ μ → w (x ^ 8 - y ^ 8) / n ^ 8 ≤ (μ / n) ^ 8 :=
    fun x y hx hy => polynomial_rings_eq_of_mvpoly_poly_lem_560 _ 8 ((Valuation.map_sub w _ _).trans
      (by rw [map_pow, map_pow]; exact max_le (pow_le_pow_left' hx 8) (pow_le_pow_left' hy 8)))
  unfold coreArithmeticDef_458 at hn
  have hk : ∀ k, derivDef_100 D w δ (coreArithmeticDef_182 k b) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => derivDef_100 D w δ (coreArithmeticDef_182 k b)) (Finset.mem_univ k)) hn
  have h_ne_zero_hyp_44 : ¬ w (b 0) = n := ne_of_lt (lt_of_le_of_lt h0 hμ)
  have h_le_hyp_7696 : ¬ w (b 1) = n := ne_of_lt (lt_of_le_of_lt h1 hμ)
  have h_step_hyp_28162 : μ ≤ n := hμ.le
  have linear_recurrence_eq_lem_96 : w (b 2 * coreArithmeticDef_1270 D δ b) ≤ w 2 * X := by
    have h := hk 0
    rw [show coreArithmeticDef_182 0 b = b from rfl] at h
    unfold derivDef_100 at h
    rw [hnA, ite_cond_eq_false _ _ (eq_false h_ne_zero_hyp_44), ite_cond_eq_true _ _ (eq_true h2n)]
      at h
    rwa [map_mul, h2n]
  have f1 : w (b 3 * coreArithmeticDef_1270 D δ ![b 1, b 0, b 3, b 2]) ≤ w 2 * X := by
    have h := hk 1
    rw [show coreArithmeticDef_182 1 b = ![b 1, b 0, b 3, b 2] from rfl] at h
    have hA : norm_le_lem w ![b 1, b 0, b 3, b 2] = n := by
      rw [artin_galois_eq_lem_2480]
      show max (max (w (b 1)) (w (b 0))) (max (w (b 3)) (w (b 2))) = n
      rw [h2n, h_step_hyp_31410, max_self, max_eq_right (max_le (h1.trans h_step_hyp_28162) (h0.trans h_step_hyp_28162))]
    unfold derivDef_100 at h
    rw [hA,
      ite_cond_eq_false _ _ (eq_false (show ¬ w (![b 1, b 0, b 3, b 2] 0) = n from h_le_hyp_7696)),
      ite_cond_eq_true _ _ (eq_true (show w (![b 1, b 0, b 3, b 2] 2) = n from h_step_hyp_31410))] at h
    rwa [map_mul, h_step_hyp_31410]
  have f2 : w (b 2 * coreArithmeticDef_394 D δ ![b 2, b 3, b 0, b 1]) ≤ w 2 * X := by
    have h := hk 2
    rw [show coreArithmeticDef_182 2 b = ![b 2, b 3, b 0, b 1] from rfl] at h
    have hA : norm_le_lem w ![b 2, b 3, b 0, b 1] = n := by
      rw [artin_galois_eq_lem_2480]
      show max (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) = n
      rw [h2n, h_step_hyp_31410, max_self, max_eq_left (max_le (h0.trans h_step_hyp_28162) (h1.trans h_step_hyp_28162))]
    unfold derivDef_100 at h
    rw [hA, ite_cond_eq_true _ _ (eq_true (show w (![b 2, b 3, b 0, b 1] 0) = n from h2n))]
      at h
    rwa [map_mul, h2n]
  have linear_recurrence_eq_lem_228 : w (b 3 * coreArithmeticDef_394 D δ ![b 3, b 2, b 1, b 0]) ≤ w 2 * X := by
    have h := hk 3
    rw [show coreArithmeticDef_182 3 b = ![b 3, b 2, b 1, b 0] from rfl] at h
    have hA : norm_le_lem w ![b 3, b 2, b 1, b 0] = n := by
      rw [artin_galois_eq_lem_2480]
      show max (max (w (b 3)) (w (b 2))) (max (w (b 1)) (w (b 0))) = n
      rw [h2n, h_step_hyp_31410, max_self, max_eq_left (max_le (h1.trans h_step_hyp_28162) (h0.trans h_step_hyp_28162))]
    unfold derivDef_100 at h
    rw [hA, ite_cond_eq_true _ _ (eq_true (show w (![b 3, b 2, b 1, b 0] 0) = n from h_step_hyp_31410))]
      at h
    rwa [map_mul, h_step_hyp_31410]
  have hb2 := coeff_ne_zero_of_val_lem 2
  have h_mem_hyp_4052 := coeff_ne_zero_of_val_lem 3
  have matrixLinearDef_1086 : b 2 * coreArithmeticDef_1270 D δ b = (b 0 / b 2) ^ 7 * (polynomial_rings_eq_lem D δ b 2 / b 2 ^ 3) ^ 2 +
      mvpoly_poly_coeff_ne_zero_lem D b 1 3 / b 2 ^ 2 * (b 3 / b 2) * (mvpoly_poly_coeff_ne_zero_lem D b 0 1 / b 2 ^ 2) +
      artinGaloisDef_44 b / b 2 ^ 8 * (b 0 / b 2) * (mvpoly_poly_coeff_ne_zero_lem D b 1 3 / b 2 ^ 2) ^ 2 := by
    unfold coreArithmeticDef_1270; field_simp; ring
  have IsCoreArithmeticLePred400 : b 3 * coreArithmeticDef_1270 D δ ![b 1, b 0, b 3, b 2] =
      (b 1 / b 3) ^ 7 * (polynomial_rings_eq_lem D δ ![b 1, b 0, b 3, b 2] 2 / b 3 ^ 3) ^ 2 +
      mvpoly_poly_coeff_ne_zero_lem D b 0 2 / b 3 ^ 2 * (b 2 / b 3) * (mvpoly_poly_coeff_ne_zero_lem D b 1 0 / b 3 ^ 2) +
      artinGaloisDef_44 ![b 1, b 0, b 3, b 2] / b 3 ^ 8 * (b 1 / b 3) * (mvpoly_poly_coeff_ne_zero_lem D b 0 2 / b 3 ^ 2) ^ 2 := by
    rw [show coreArithmeticDef_1270 D δ ![b 1, b 0, b 3, b 2] = (b 1 ^ 7 * polynomial_rings_eq_lem D δ ![b 1, b 0, b 3, b 2] 2 ^ 2 +
      mvpoly_poly_coeff_ne_zero_lem D b 0 2 * (b 3 ^ 8 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 0 + artinGaloisDef_44 ![b 1, b 0, b 3, b 2] * b 1 * mvpoly_poly_coeff_ne_zero_lem D b 0 2)) /
        b 3 ^ 14 from rfl]
    field_simp; ring
  have polynomialRingsDef_1182 : b 2 * coreArithmeticDef_394 D δ ![b 2, b 3, b 0, b 1] = (polynomial_rings_eq_lem D δ ![b 2, b 3, b 0, b 1] 0 / b 2 ^ 3) ^ 2 +
      b 3 / b 2 * (b 0 / b 2) * (mvpoly_poly_coeff_ne_zero_lem D b 3 1 / b 2 ^ 2) * (mvpoly_poly_coeff_ne_zero_lem D b 0 1 / b 2 ^ 2) := by
    rw [show coreArithmeticDef_394 D δ ![b 2, b 3, b 0, b 1] = (polynomial_rings_eq_lem D δ ![b 2, b 3, b 0, b 1] 0 ^ 2 +
      b 3 * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 3 1 * mvpoly_poly_coeff_ne_zero_lem D b 0 1) / b 2 ^ 7 from rfl]
    field_simp
  have coreArithmeticDef_2008 : b 3 * coreArithmeticDef_394 D δ ![b 3, b 2, b 1, b 0] = (polynomial_rings_eq_lem D δ ![b 3, b 2, b 1, b 0] 0 / b 3 ^ 3) ^ 2 +
      b 2 / b 3 * (b 1 / b 3) * (mvpoly_poly_coeff_ne_zero_lem D b 2 0 / b 3 ^ 2) * (mvpoly_poly_coeff_ne_zero_lem D b 1 0 / b 3 ^ 2) := by
    rw [show coreArithmeticDef_394 D δ ![b 3, b 2, b 1, b 0] = (polynomial_rings_eq_lem D δ ![b 3, b 2, b 1, b 0] 0 ^ 2 +
      b 2 * b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 0) / b 3 ^ 7 from rfl]
    field_simp
  have e2 : mvpolyPolySumDef_62 D w δ b 2 ^ 2 ≤ max (w 2 * X) (μ / n * tensor_liouville_eq_lem D w b * suppCoeffSumDef_2 D w b) := by
    have g := artin_galois_le_lem_290 w _ _ _ _ f2 polynomialRingsDef_1182
    rw [map_pow, matrix_linear_eq_lem_4296, artin_galois_eq_lem_758, matrix_linear_eq_zero_lem_508] at g
    refine g.trans (max_le_max le_rfl ?_)
    rw [map_mul, map_mul, map_mul, h_step_hyp_5888, one_mul, matrix_linear_eq_lem_4296, matrix_linear_eq_lem_4296, hp]
    exact mul_le_mul_left (mul_le_mul' (det_eq_lem_132 0 h0) (hT 3 1)) _
  have matrix_linear_eq_lem_9940 : mvpolyPolySumDef_62 D w δ b 3 ^ 2 ≤ max (w 2 * X) (μ / n * tensor_liouville_eq_lem D w b * suppCoeffSumDef_2 D w b) := by
    have g := artin_galois_le_lem_290 w _ _ _ _ linear_recurrence_eq_lem_228 coreArithmeticDef_2008
    rw [map_pow, h_log_le_hyp_782, artin_galois_eq_lem_228, Valuation.map_neg, prop_fld_212] at g
    refine g.trans (max_le_max le_rfl ?_)
    rw [map_mul, map_mul, map_mul, h_step_hyp_52270, one_mul, h_log_le_hyp_782, h_log_le_hyp_782, hp']
    exact mul_le_mul_left (mul_le_mul' (h_le_hyp_13608 1 h1) (hT 2 0)) _
  have h_finrank_le_hyp_130 : ∀ x y z : Γ, x ≤ (μ / n) ^ 8 → y ≤ μ / n → z ≤ tensor_liouville_eq_lem D w b →
      x * y * z ^ 2 ≤ (μ / n) ^ 9 * tensor_liouville_eq_lem D w b ^ 2 := fun x y z hx hy hz => by
    rw [pow_succ (μ / n) 8]
    exact mul_le_mul' (mul_le_mul' hx hy) (pow_le_pow_left' hz 2)
  have eB : w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) / n ^ 2 * suppCoeffSumDef_2 D w b ≤ max (w 2 * X)
      (max ((μ / n) ^ 7 * mvpolyPolySumDef_62 D w δ b 2 ^ 2) ((μ / n) ^ 9 * tensor_liouville_eq_lem D w b ^ 2)) := by
    have g := artin_galois_le_lem_38 w _ _ _ _ _ linear_recurrence_eq_lem_96 matrixLinearDef_1086
    rw [map_mul, map_mul, h_step_hyp_5888, mul_one, matrix_linear_eq_lem_4296, matrix_linear_eq_lem_4296, hp] at g
    refine g.trans (max_le_max le_rfl (max_le_max ?_ ?_))
    · rw [map_mul, map_pow, map_pow, matrix_linear_eq_lem_4296, matrix_linear_eq_zero_lem_508]
      exact mul_le_mul_left (pow_le_pow_left' (det_eq_lem_132 0 h0) 7) _
    · rw [map_mul, map_mul, map_pow, matrix_linear_eq_lem_4296]
      exact h_finrank_le_hyp_130 _ _ _ (hbe _ _ h0 h1) (det_eq_lem_132 0 h0) (by rw [matrix_linear_eq_lem_4296]; exact hT 1 3)
  have eA : w (mvpoly_poly_coeff_ne_zero_lem D b 0 2) / n ^ 2 * suppCoeffSumDef_2 D w b ≤ max (w 2 * X)
      (max ((μ / n) ^ 7 * mvpolyPolySumDef_62 D w δ b 3 ^ 2) ((μ / n) ^ 9 * tensor_liouville_eq_lem D w b ^ 2)) := by
    have g := artin_galois_le_lem_38 w _ _ _ _ _ f1 IsCoreArithmeticLePred400
    rw [map_mul, map_mul, h_step_hyp_52270, mul_one, h_log_le_hyp_782, h_log_le_hyp_782, hp'] at g
    refine g.trans (max_le_max le_rfl (max_le_max ?_ ?_))
    · rw [map_mul, map_pow, map_pow, h_log_le_hyp_782, artin_galois_eq_lem_4338, Valuation.map_neg, prop_fld_212]
      exact mul_le_mul_left (pow_le_pow_left' (h_le_hyp_13608 1 h1) 7) _
    · rw [map_mul, map_mul, map_pow, h_log_le_hyp_782]
      exact h_finrank_le_hyp_130 _ _ _ (hbe _ _ h1 h0) (h_le_hyp_13608 1 h1) (by rw [h_log_le_hyp_782]; exact hT 0 2)
  have hTm : tensor_liouville_eq_lem D w b ≤ max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 2) / n ^ 2) (w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) / n ^ 2) := by
    unfold tensor_liouville_eq_lem
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, max_mul_mul_right]
    refine mul_le_mul_left (Finset.sup_le fun q _ => ?_) _
    exact artin_galois_le_lem_3346 D w b heq h_dvd_hyp_98 μ n _ h0 h1 hμ h2n h_step_hyp_31410 (le_max_left _ _)
      (le_max_right _ _) q.1 q.2
  unfold CombinatoricsGraphNs72 at hR
  rw [ite_cond_eq_true _ _ (eq_true hM), hem] at hR
  rw [hem] at hM
  exact artin_galois_not_lem_4 _ X (μ / n) (tensor_liouville_eq_lem D w b) (suppCoeffSumDef_2 D w b) (mvpolyPolySumDef_62 D w δ b 2) (mvpolyPolySumDef_62 D w δ b 3) _ _ ht
    hM hX hx hR e2 matrix_linear_eq_lem_9940 eA eB hTm

theorem artin_galois_lt_lem_536 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X) :
    ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1 := by
  intro q hq
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.polynomial_rings_lt_lem_158 (algebraMap K F z) = 1 := artin_galois_eq_lem_3624 _ _ hz'
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have h_dvd_hyp_98 : (8 : F) ≠ 0 := by
    have h : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at h
  have hex : ∃ q, IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1 := ⟨q, hq⟩
  obtain ⟨hnR, hxi, abs_exists_lem_488⟩ := ho
  unfold IsCoreArithmeticExistsPred278 at hxi
  unfold matrix_linear_eq_lem_166 at abs_exists_lem_488
  rw [dif_neg hnR, dif_pos hex] at hxi abs_exists_lem_488
  rw [← artin_galois_eq_lem_6896 D S.polynomial_rings_lt_lem_158 a z hζ hex.choose] at hxi
  have h_exists_hyp_20 := (h_card_hyp_78 K F D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) h2 S.matrix_linear_eq_lem_1908 hz' hs hex.choose).1
  exact artin_galois_not_lem_2 D S.polynomial_rings_lt_lem_158 S.δ0 _ X h_exists_hyp_20 h_dvd_hyp_98 h2 ht.1.1 hex.choose_spec
    (fun h => hnR ⟨_, h⟩) (pow_left_injective (n := 2) (by norm_num) hxi) abs_exists_lem_488

theorem artin_galois_exists_lem_886 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b E : Fin 4 → F) (h_mem_hyp_2988 : E 0 * a 0 + E 1 * a 1 + E 2 * a 2 + E 3 * a 3 = 0)
    (h_tot_deg_le_hyp_34 : E 0 * D (a 0) + E 1 * D (a 1) + E 2 * D (a 2) + E 3 * D (a 3) = 0) (i j : Fin 4) :
    ∃ (s t : F) (k l : Fin 4), (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
      E i * mvpolyPolyMvpolyDef D a b j = s * (E j * mvpolyPolyMvpolyDef D a b i) +
        t * ((E 0 * b 0 + E 1 * b 1 + E 2 * b 2 + E 3 * b 3) * mvpoly_poly_coeff_ne_zero_lem D a k l) := by
  fin_cases i <;> fin_cases j
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [mvpoly_poly_coeff_ne_zero_lem]⟩
  · refine ⟨-1, 1, 2, 3, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 2*D (a 3) + b 3*D (a 2)) * h_mem_hyp_2988 + (-a 2*b 3 + a 3*b 2) * h_tot_deg_le_hyp_34
  · refine ⟨1, 1, 1, 3, Or.inl rfl, Or.inl rfl, ?_⟩
    simp [mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 3) + b 3*D (a 1)) * h_mem_hyp_2988 + (-a 1*b 3 + a 3*b 1) * h_tot_deg_le_hyp_34
  · refine ⟨-1, 1, 1, 2, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 2) + b 2*D (a 1)) * h_mem_hyp_2988 + (-a 1*b 2 + a 2*b 1) * h_tot_deg_le_hyp_34
  · refine ⟨-1, 1, 2, 3, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 2*D (a 3) + b 3*D (a 2)) * h_mem_hyp_2988 + (-a 2*b 3 + a 3*b 2) * h_tot_deg_le_hyp_34
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [mvpoly_poly_coeff_ne_zero_lem]⟩
  · refine ⟨-1, -1, 0, 3, Or.inr rfl, Or.inr rfl, ?_⟩
    simp [mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 3) - b 3*D (a 0)) * h_mem_hyp_2988 + (a 0*b 3 - a 3*b 0) * h_tot_deg_le_hyp_34
  · refine ⟨1, -1, 0, 2, Or.inl rfl, Or.inr rfl, ?_⟩
    simp [mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 2) - b 2*D (a 0)) * h_mem_hyp_2988 + (a 0*b 2 - a 2*b 0) * h_tot_deg_le_hyp_34
  · refine ⟨1, -1, 1, 3, Or.inl rfl, Or.inr rfl, ?_⟩
    simp [mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 1*D (a 3) - b 3*D (a 1)) * h_mem_hyp_2988 + (a 1*b 3 - a 3*b 1) * h_tot_deg_le_hyp_34
  · refine ⟨-1, -1, 0, 3, Or.inr rfl, Or.inr rfl, ?_⟩
    simp [mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 3) - b 3*D (a 0)) * h_mem_hyp_2988 + (a 0*b 3 - a 3*b 0) * h_tot_deg_le_hyp_34
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [mvpoly_poly_coeff_ne_zero_lem]⟩
  · refine ⟨-1, 1, 0, 1, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 1) + b 1*D (a 0)) * h_mem_hyp_2988 + (-a 0*b 1 + a 1*b 0) * h_tot_deg_le_hyp_34
  · refine ⟨-1, 1, 1, 2, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 2) + b 2*D (a 1)) * h_mem_hyp_2988 + (-a 1*b 2 + a 2*b 1) * h_tot_deg_le_hyp_34
  · refine ⟨1, 1, 0, 2, Or.inl rfl, Or.inl rfl, ?_⟩
    simp [mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 2) + b 2*D (a 0)) * h_mem_hyp_2988 + (-a 0*b 2 + a 2*b 0) * h_tot_deg_le_hyp_34
  · refine ⟨-1, 1, 0, 1, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 1) + b 1*D (a 0)) * h_mem_hyp_2988 + (-a 0*b 1 + a 1*b 0) * h_tot_deg_le_hyp_34
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [mvpoly_poly_coeff_ne_zero_lem]⟩

theorem artin_galois_eq_lem_3906 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Fin 4 → Fin 4, σ 0 = k ∧ (∀ i, σ (σ i) = i) ∧ coreArithmeticDef_182 k a = a ∘ σ ∧
      (polynomial_rings_eq_lem D δ (coreArithmeticDef_182 k a) 0 = polynomial_rings_eq_lem D δ a k ∨ polynomial_rings_eq_lem D δ (coreArithmeticDef_182 k a) 0 = -polynomial_rings_eq_lem D δ a k) := by
  fin_cases k
  · exact ⟨![0, 1, 2, 3], rfl, by decide, by funext i; fin_cases i <;> rfl,
      Or.inl (by simp [coreArithmeticDef_182])⟩
  · refine ⟨![1, 0, 3, 2], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inr ?_⟩
    simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, coreArithmeticDef_182, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  · refine ⟨![2, 3, 0, 1], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inl ?_⟩
    simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, coreArithmeticDef_182, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove, core_arithmetic_prop_lem_170]
    left
    ring
  · refine ⟨![3, 2, 1, 0], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inr ?_⟩
    simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, coreArithmeticDef_182, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring

theorem artin_galois_eq_lem_9992 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : ∀ i, σ (σ i) = i) : norm_le_lem w (a ∘ σ) = norm_le_lem w a := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((a ∘ σ) i)) (Finset.mem_univ (σ i))
    simpa [hσ] using h

theorem artin_galois_le_lem_520 (N x : Γ) : N ^ 8 * (x * N ^ 2) = N ^ 7 * (x * N ^ 3) := by
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem artin_galois_le_lem_2876 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (a : Fin 4 → F) (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (hs : CoreArithmeticOneNs D a)
    (hlt : tensor_liouville_eq_lem D w a < matrix_linear_ne_zero_lem_760 D w δ a) : matrix_linear_ne_zero_lem_760 D w δ a ^ 2 ≤ coreArithmeticDef_458 D w δ a := by
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hle : ∀ i, w (a i) ≤ norm_le_lem w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have val_fld_4070 : norm_le_lem w a ≠ 0 := by
    intro h0
    have h := hle 0
    rw [h0] at h
    exact hs.ne 0 ((map_eq_zero w).mp (le_antisymm h zero_le'))
  have h_lt_hyp_628 : ∀ n : ℕ, 0 < norm_le_lem w a ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero n val_fld_4070)
  obtain ⟨i0, -, matrix_linear_eq_zero_lem_1390⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (a i))
  have h_step_hyp_4400 : w (a i0) = norm_le_lem w a := matrix_linear_eq_zero_lem_1390.symm
  obtain ⟨ideal_zmod_eventually_lem, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (mvpolyPolySumDef_62 D w δ a)
  have h_eq_hyp_8402 : w (polynomial_rings_eq_lem D δ a ideal_zmod_eventually_lem) = matrix_linear_ne_zero_lem_760 D w δ a * norm_le_lem w a ^ 3 := by
    have h : matrix_linear_ne_zero_lem_760 D w δ a = mvpolyPolySumDef_62 D w δ a ideal_zmod_eventually_lem := hj0
    rw [h, mvpolyPolySumDef_62, div_mul_cancel₀ _ (pow_ne_zero 3 val_fld_4070)]
  have matrix_linear_eq_lem_8968 : ∀ k l, w (mvpoly_poly_coeff_ne_zero_lem D a k l) ≤ tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2 := by
    intro k l
    rw [tensor_liouville_eq_lem, div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) (Finset.mem_univ (k, l))
  obtain ⟨E, hE⟩ : ∃ E : Fin 4 → F, E = ![a 0 ^ 7, -a 1 ^ 7, -a 2 ^ 7, a 3 ^ 7] := ⟨_, rfl⟩
  have e0 : E 0 = a 0 ^ 7 := by rw [hE]; rfl
  have e1 : E 1 = -a 1 ^ 7 := by rw [hE]; rfl
  have e2 : E 2 = -a 2 ^ 7 := by rw [hE]; rfl
  have matrix_linear_eq_lem_9940 : E 3 = a 3 ^ 7 := by rw [hE]; rfl
  have h_val_hyp_36 : ∀ i, w (E i) = w (a i) ^ 7 := by
    intro i; fin_cases i <;> simp [e0, e1, e2, matrix_linear_eq_lem_9940]
  have h_mem_hyp_2988 : E 0 * a 0 + E 1 * a 1 + E 2 * a 2 + E 3 * a 3 = 0 := by
    rw [e0, e1, e2, matrix_linear_eq_lem_9940]; linear_combination hs.eq
  have h_tot_deg_le_hyp_34 : E 0 * D (a 0) + E 1 * D (a 1) + E 2 * D (a 2) + E 3 * D (a 3) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, Nat.reduceSub, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_ofNat] at h
    rw [e0, e1, e2, matrix_linear_eq_lem_9940]
    have h_dvd_hyp_98 : (8 : F) * (a 0 ^ 7 * D (a 0) + -a 1 ^ 7 * D (a 1) + -a 2 ^ 7 * D (a 2) +
        a 3 ^ 7 * D (a 3)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h_dvd_hyp_98 with h | h
    · norm_num at h
    · exact h
  obtain ⟨Y, hY⟩ : ∃ Y : F, Y = 4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) -
      a 2 ^ 7 * δ (a 2)) := ⟨_, rfl⟩
  have h_step_hyp_21354 : ∀ i, w (a i ^ 4) ≤ norm_le_lem w a ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 4
  have hQ : w ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ norm_le_lem w a ^ 8 := by
    have coreArithmeticDef_2274 : (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 = (a 0 ^ 4 - a 1 ^ 4) *
        (a 0 ^ 4 - a 2 ^ 4) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) * a 3 ^ 4 := by
      rw [div_eq_iff two_ne_zero]; linear_combination (-1 : F) * hs.eq
    rw [coreArithmeticDef_2274]
    have hP := w.map_sub_le (h_step_hyp_21354 0) (h_step_hyp_21354 1)
    have hR := w.map_sub_le (h_step_hyp_21354 0) (h_step_hyp_21354 2)
    have h_le_hyp_14684 := w.map_sub_le (w.map_sub_le (w.map_add_le (h_step_hyp_21354 0) (h_step_hyp_21354 3)) (h_step_hyp_21354 1)) (h_step_hyp_21354 2)
    have h_le_hyp_5664 : norm_le_lem w a ^ 4 * norm_le_lem w a ^ 4 = norm_le_lem w a ^ 8 := by rw [← pow_add]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, ← h_le_hyp_5664]; exact mul_le_mul' hP hR
    · rw [map_mul, ← h_le_hyp_5664]; exact mul_le_mul' h_le_hyp_14684 (h_step_hyp_21354 3)
  have h_step_hyp_41574 : w Y ≤ norm_le_lem w a ^ 8 := by
    have h_eq_hyp_5188 := (core_arithmetic_eq_lem_21646 K F w δ h2 hap).1 a hs.eq
    have hsplit : Y = (Y + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) -
        (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 := by ring
    rw [hsplit]
    refine w.map_sub_le ?_ hQ
    rw [hY]
    exact le_trans h_eq_hyp_5188 (mul_le_of_le_one_left' h2.le)
  obtain ⟨s, t, k, l, hs1, core_arithmetic_eq_lem_1284, coreArithmeticDef_2274⟩ := artin_galois_exists_lem_886 D a (δ ∘ a) E h_mem_hyp_2988 h_tot_deg_le_hyp_34 i0 ideal_zmod_eventually_lem
  have h_step_hyp_50920 : E i0 * polynomial_rings_eq_lem D δ a ideal_zmod_eventually_lem = s * (E ideal_zmod_eventually_lem * polynomial_rings_eq_lem D δ a i0) + t * (Y * mvpoly_poly_coeff_ne_zero_lem D a k l) := by
    simp only [polynomial_rings_eq_lem]
    rw [e0, e1, e2, matrix_linear_eq_lem_9940] at coreArithmeticDef_2274
    simp only [Function.comp_apply] at coreArithmeticDef_2274
    rw [hY]
    linear_combination 4 * coreArithmeticDef_2274
  have artin_galois_eq_lem_4258 : w s = 1 := by rcases hs1 with rfl | rfl <;> simp
  have htv : w t = 1 := by rcases core_arithmetic_eq_lem_1284 with rfl | rfl <;> simp
  have hlhs : w (E i0 * polynomial_rings_eq_lem D δ a ideal_zmod_eventually_lem) = norm_le_lem w a ^ 7 * (matrix_linear_ne_zero_lem_760 D w δ a * norm_le_lem w a ^ 3) := by
    rw [map_mul, h_val_hyp_36, h_step_hyp_4400, h_eq_hyp_8402]
  have h_step_hyp_43074 : w (t * (Y * mvpoly_poly_coeff_ne_zero_lem D a k l)) ≤ norm_le_lem w a ^ 8 * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2) := by
    rw [map_mul, htv, one_mul, map_mul]; exact mul_le_mul' h_step_hyp_41574 (matrix_linear_eq_lem_8968 k l)
  have hstrict : norm_le_lem w a ^ 8 * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2) <
      norm_le_lem w a ^ 7 * (matrix_linear_ne_zero_lem_760 D w δ a * norm_le_lem w a ^ 3) := by
    rw [artin_galois_le_lem_520]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlt (h_lt_hyp_628 3)) (h_lt_hyp_628 7)
  have h_eq_hyp_322 : matrix_linear_ne_zero_lem_760 D w δ a * norm_le_lem w a ^ 3 ≤ w (polynomial_rings_eq_lem D δ a i0) := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : w (s * (E ideal_zmod_eventually_lem * polynomial_rings_eq_lem D δ a i0)) < norm_le_lem w a ^ 7 * (matrix_linear_ne_zero_lem_760 D w δ a * norm_le_lem w a ^ 3) := by
      rw [map_mul, artin_galois_eq_lem_4258, one_mul, map_mul, h_val_hyp_36]
      calc w (a ideal_zmod_eventually_lem) ^ 7 * w (polynomial_rings_eq_lem D δ a i0) ≤ norm_le_lem w a ^ 7 * w (polynomial_rings_eq_lem D δ a i0) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left' (hle ideal_zmod_eventually_lem) 7) zero_le'
        _ < norm_le_lem w a ^ 7 * (matrix_linear_ne_zero_lem_760 D w δ a * norm_le_lem w a ^ 3) := mul_lt_mul_of_pos_left hcon (h_lt_hyp_628 7)
    have h2' := w.map_add (s * (E ideal_zmod_eventually_lem * polynomial_rings_eq_lem D δ a i0)) (t * (Y * mvpoly_poly_coeff_ne_zero_lem D a k l))
    rw [← h_step_hyp_50920, hlhs] at h2'
    exact absurd h2' (not_le.mpr (max_lt h1 (lt_of_le_of_lt h_step_hyp_43074 hstrict)))
  obtain ⟨σ, h_le_hyp_11494, h_step_hyp_29738, artin_galois_exists_lem_838, hmi⟩ := artin_galois_eq_lem_3906 D δ a i0
  have hb : norm_le_lem w (coreArithmeticDef_182 i0 a) = norm_le_lem w a := by rw [artin_galois_exists_lem_838]; exact artin_galois_eq_lem_9992 w a σ h_step_hyp_29738
  have polynomial_rings_eq_lem_496 : w (coreArithmeticDef_182 i0 a 0) = norm_le_lem w (coreArithmeticDef_182 i0 a) := by
    rw [hb, artin_galois_exists_lem_838, Function.comp_apply, h_le_hyp_11494, h_step_hyp_4400]
  have h_le_hyp_7188 : matrix_linear_ne_zero_lem_760 D w δ a * norm_le_lem w a ^ 3 ≤ w (polynomial_rings_eq_lem D δ (coreArithmeticDef_182 i0 a) 0) := by
    rcases hmi with h | h <;> rw [h]
    · exact h_eq_hyp_322
    · rw [Valuation.map_neg]; exact h_eq_hyp_322
  have hbx : ∀ i, w (coreArithmeticDef_182 i0 a i) ≤ norm_le_lem w a := fun i => by rw [artin_galois_exists_lem_838]; exact hle (σ i)
  have h_step_hyp_9534 : ∀ x y, w (mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 i0 a) x y) ≤ tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2 := fun x y => by
    rw [artin_galois_exists_lem_838]; exact matrix_linear_eq_lem_8968 (σ x) (σ y)
  have h_step_hyp_47216 : w (coreArithmeticDef_182 i0 a 1 * coreArithmeticDef_182 i0 a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 i0 a) 1 3 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 i0 a) 2 3) <
      w (polynomial_rings_eq_lem D δ (coreArithmeticDef_182 i0 a) 0 ^ 2) := by
    rw [map_pow]
    calc w (coreArithmeticDef_182 i0 a 1 * coreArithmeticDef_182 i0 a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 i0 a) 1 3 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 i0 a) 2 3)
        ≤ norm_le_lem w a * norm_le_lem w a * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2) * (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2) := by
          simp only [map_mul]
          exact mul_le_mul' (mul_le_mul' (mul_le_mul' (hbx 1) (hbx 2)) (h_step_hyp_9534 1 3)) (h_step_hyp_9534 2 3)
      _ = (tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 3) ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < (matrix_linear_ne_zero_lem_760 D w δ a * norm_le_lem w a ^ 3) ^ 2 :=
          pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hlt (h_lt_hyp_628 3)) zero_le' two_ne_zero
      _ ≤ w (polynomial_rings_eq_lem D δ (coreArithmeticDef_182 i0 a) 0) ^ 2 := pow_le_pow_left' h_le_hyp_7188 2
  have h_eq_hyp_2426 : matrix_linear_ne_zero_lem_760 D w δ a ^ 2 ≤ derivDef_100 D w δ (coreArithmeticDef_182 i0 a) := by
    rw [derivDef_100, if_pos polynomial_rings_eq_lem_496, hb, coreArithmeticDef_394, map_div₀, w.map_add_eq_of_lt_left h_step_hyp_47216,
      map_pow (w) (coreArithmeticDef_182 i0 a 0),
      polynomial_rings_eq_lem_496, hb, ← mul_div_assoc, le_div_iff₀ (h_lt_hyp_628 7)]
    calc matrix_linear_ne_zero_lem_760 D w δ a ^ 2 * norm_le_lem w a ^ 7 = norm_le_lem w a * (matrix_linear_ne_zero_lem_760 D w δ a * norm_le_lem w a ^ 3) ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ norm_le_lem w a * w (polynomial_rings_eq_lem D δ (coreArithmeticDef_182 i0 a) 0 ^ 2) := by
          rw [map_pow]; exact mul_le_mul' le_rfl (pow_le_pow_left' h_le_hyp_7188 2)
  exact le_trans h_eq_hyp_2426 (Finset.le_sup (f := fun k => derivDef_100 D w δ (coreArithmeticDef_182 k a)) (Finset.mem_univ i0))

theorem artin_galois_eq_lem_4780 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) :
    X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4 := by
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have hR := ho.1
  have hE : ¬ ∃ q, IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1 := fun ⟨q, hq⟩ => hA q hq
  have hxi : IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) =
      max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ^ 4 := by
    unfold IsCoreArithmeticExistsPred278; rw [dif_neg hR, dif_neg hE]
  have abs_exists_lem_488 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) = coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 a := by
    unfold matrix_linear_eq_lem_166; rw [dif_neg hR, dif_neg hE]
  have hX := ho.2.1
  rw [hxi] at hX
  rcases le_or_gt (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) with hle | hlt
  · rw [max_eq_left hle] at hX; exact hX.symm
  · exfalso
    rw [max_eq_right hlt.le] at hX
    have hn := artin_galois_le_lem_2876 core_arithmetic_eq_lem_21646 D S.polynomial_rings_lt_lem_158 S.δ0 a h2 S.matrix_linear_eq_lem_1908 hs hlt
    have hN := ho.2.2
    rw [abs_exists_lem_488] at hN
    have hj0 : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hlt)
    have h_step_hyp_61424 : X ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hX
      exact hj0 ((pow_eq_zero_iff (by norm_num : (4 : ℕ) ≠ 0)).mp hX)
    have h_eq_hyp_4868 : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ^ 2 < X :=
      lt_of_le_of_lt (hn.trans hN) (mul_lt_of_lt_one_left (zero_lt_iff.mpr h_step_hyp_61424) h2)
    have h4 := pow_lt_pow_left₀ h_eq_hyp_4868 zero_le' two_ne_zero
    rw [← hX, ← pow_mul] at h4
    exact lt_irrefl _ h4

theorem artin_galois_lt_lem_430 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ < matrixLinearDef_900 γ') :
    γ < γ' := by
  rw [coeff_eq_lem_156 h, coeff_eq_lem_156 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem artin_galois_lt_lem_28 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : IsPolynomialRingsIffPred48 γ = IsPolynomialRingsIffPred48 γ')
    (hlt : γ < γ') : matrixLinearDef_900 γ < matrixLinearDef_900 γ' := by
  rcases lt_trichotomy (matrixLinearDef_900 γ) (matrixLinearDef_900 γ') with hl | hl | hl
  · exact hl
  · exact absurd (prime_spectrum_fin_place_log_height_ne_zero_lem h h' hl ho) (ne_of_lt hlt)
  · exact absurd (artin_galois_lt_lem_430 h' h hl) (lt_asymm hlt)

theorem artin_galois_eq_lem_9576 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (z : K) (hz : z ^ 8 = -1) : w (algebraMap K F z) = 1 := by
  have h1 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_dvd_hyp_98 : w (algebraMap K F z) ^ 8 = 1 := by
    rw [← Valuation.map_pow, h1, Valuation.map_neg, Valuation.map_one]
  rcases lt_trichotomy (w (algebraMap K F z)) 1 with h | h | h
  · exact absurd h_dvd_hyp_98 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h_dvd_hyp_98 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem artin_galois_ne_zero_lem_668 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (a : Fin 4 → F) (hs : ∀ i, a i ≠ 0)
    (hO : ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a) (d : S.Dir) :
    ∃ N : Γ, N ≠ 0 ∧ ∀ i, S.w d (a i) = N := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.polynomial_rings_lt_lem_158 (a i))
  have hj' : norm_le_lem S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 (a j) := hj
  refine ⟨S.w d (a j), (Valuation.ne_zero_iff _).mpr (hs j), fun i => ?_⟩
  by_cases hij : a i - a j = 0
  · rw [sub_eq_zero.mp hij]
  have h0 : S.polynomial_rings_lt_lem_158 (a i - a j) ≠ 0 := (Valuation.ne_zero_iff _).mpr hij
  have h_deriv_hyp_28 : S.polynomial_rings_lt_lem_158 (a j) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs j)
  have h1 : S.polynomial_rings_lt_lem_158 (a i - a j) < S.polynomial_rings_lt_lem_158 (a j) := hj' ▸ hO i j
  have h2 : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a i - a j)) < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 (a j)) :=
    artin_galois_lt_lem_28 h0 h_deriv_hyp_28 (by rw [S.prop_fld_810, S.prop_fld_810]) h1
  have h3 : S.w d (a i - a j) < S.w d (a j) :=
    artin_galois_lt_lem_430 ((Valuation.ne_zero_iff _).mpr hij)
      ((Valuation.ne_zero_iff _).mpr (hs j)) (by rw [S.size, S.size]; exact h2)
  calc S.w d (a i) = S.w d ((a i - a j) + a j) := by rw [sub_add_cancel]
    _ = S.w d (a j) := Valuation.map_add_eq_of_lt_right _ h3

theorem artin_galois_eq_lem_7080 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (hN : N ≠ 0) (hb : ∀ k, w (b k) = N) : IsCoreArithmeticEqPred w b = 1 := by
  have hA : norm_le_lem w b = N := by
    unfold norm_le_lem
    simp only [hb]
    exact Finset.sup_const Finset.univ_nonempty N
  unfold IsCoreArithmeticEqPred
  rw [hA, hb 0, hb 1, max_self]
  exact div_self hN

theorem artin_galois_eq_lem_4416 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (N : Γ) (ha : ∀ k, w (a k) = N) (q : Fin 3 × Bool) (k : Fin 4) :
    w (complex_analytic_eq_lem_4 a ζ q k) = N := by
  obtain ⟨i, s⟩ := q
  have hf : ∀ k, w (lin_indep_exists_lem ζ i a k) = N := by
    intro k
    fin_cases i <;> fin_cases k <;> simp [lin_indep_exists_lem, ha, hζ]
  cases s <;> fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, core_arithmetic_prop_lem_170, hf]

theorem artin_galois_prop_lem_2444 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a) :
    ∀ d q, ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1 := by
  intro d q
  obtain ⟨N, hN, hw⟩ := artin_galois_ne_zero_lem_668 S a hs.ne hO d
  rw [artin_galois_eq_lem_7080 (S.w d) _ N hN
    (artin_galois_eq_lem_4416 (S.w d) a _ (artin_galois_eq_lem_9576 (S.w d) z hz) N hw q)]
  exact lt_irrefl 1

theorem artin_galois_ne_zero_lem_478 {γ γ' : Γ} (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ < matrixLinearDef_900 γ') : γ < γ' := by
  by_cases h : γ = 0
  · rw [h]; exact zero_lt_iff.mpr h'
  rw [coeff_eq_lem_156 h, coeff_eq_lem_156 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem artin_galois_lt_lem_610 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : IsPolynomialRingsIffPred48 γ = IsPolynomialRingsIffPred48 γ')
    (hlt : γ < γ') : matrixLinearDef_900 γ < matrixLinearDef_900 γ' := by
  rcases lt_trichotomy (matrixLinearDef_900 γ) (matrixLinearDef_900 γ') with hl | hl | hl
  · exact hl
  · exact absurd (prime_spectrum_fin_place_log_height_ne_zero_lem h h' hl ho) (ne_of_lt hlt)
  · exact absurd (artin_galois_ne_zero_lem_478 h hl) (not_lt_of_gt hlt)

theorem artin_galois_eq_lem_8840 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (hO : ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a) (d : S.Dir)
    (i : Fin 4) : S.w d (a i) = norm_le_lem (S.w d) a := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.polynomial_rings_lt_lem_158 (a i))
  have hk' : norm_le_lem S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 (a k) := hk
  have hak : a k ≠ 0 := by
    intro h0
    have := hO k k
    rw [hk', h0] at this
    simp at this
  have hj : ∀ j, S.w d (a j) = S.w d (a k) := by
    intro j
    apply Valuation.map_eq_of_sub_lt
    by_cases hz : a j - a k = 0
    · rw [hz, map_zero]; exact zero_lt_iff.mpr (by simpa using hak)
    apply artin_galois_ne_zero_lem_478 (by simpa using hak)
    rw [S.size, S.size]
    apply artin_galois_lt_lem_610 (by simpa using hz) (by simpa using hak)
      (by rw [S.prop_fld_810, S.prop_fld_810])
    rw [← hk']; exact hO j k
  have hs : norm_le_lem (S.w d) a = S.w d (a k) := by
    unfold norm_le_lem
    simp only [hj]
    exact Finset.sup_const Finset.univ_nonempty _
  rw [hj i, hs]

theorem artin_galois_le_lem_3132 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (ht : Top S a ζ X)
    (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4) (hO : ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hC : ∀ d q, ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a ζ q) < 1)
    (hR : ∀ d q, ¬ CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a ζ q)) (d : S.Dir) :
    X ^ 2 ≤ tensor_liouville_eq_lem D (S.w d) a ^ 4 := by
  have h_mem_hyp_552 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.polynomial_rings_lt_lem_158 (a i))
    have hk' : norm_le_lem S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hle : ∀ d, tensor_liouville_eq_lem D (S.w d) a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
    intro d
    have h1 := ht.1.2.2.2 d
    unfold IsCoreArithmeticExistsPred278 at h1
    rw [dif_neg (fun ⟨q, hq⟩ => hR d q hq), dif_neg (fun ⟨q, hq⟩ => hC d q hq), hB] at h1
    have h2 := le_trans (pow_le_pow_left' (le_max_left _ (matrix_linear_ne_zero_lem_760 D (S.w d) (S.δ d) a)) 4) h1
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h2
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
  set g := mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2 / (a q.1 * a q.2) with hg
  have zmodDef_48 : ∀ v : Valuation F Γ, (∀ i, v (a i) = norm_le_lem v a) → v g ≤ tensor_liouville_eq_lem D v a := by
    intro v core_arithmetic_eq_lem_15176
    rw [hg, map_div₀, map_mul, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, ← pow_two, tensor_liouville_eq_lem, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ q)) _
  have hg0 : S.polynomial_rings_lt_lem_158 g = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
    rw [hg, map_div₀, map_mul, h_mem_hyp_552, h_mem_hyp_552, ← pow_two, tensor_liouville_eq_lem]
    exact congrArg (· / norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2) hq.symm
  have hY : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hgne : g ≠ 0 := by
    intro h0; apply hY; rw [← hg0, h0, map_zero]
  have h_eq_hyp_7906 : ∀ d, S.w d g ≠ 0 := fun d => by simpa using hgne
  have matrix_linear_eq_lem_1488 : ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (S.w d g) := by
    intro d
    have h1 : S.w d g ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a :=
      le_trans (zmodDef_48 (S.w d) (artin_galois_eq_lem_8840 S a hO d)) (hle d)
    have h2 := (val_iff_lem (h_eq_hyp_7906 d) hY (by rw [S.size, hg0])).mp h1
    rw [← hg0, S.prop_fld_810] at h2
    exact h2
  have heq : S.w d g = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a :=
    prime_spectrum_fin_place_log_height_ne_zero_lem (h_eq_hyp_7906 d) hY (by rw [S.size, hg0]) (by rw [artin_galois_eq_zero_lem_916 S g matrix_linear_eq_lem_1488 d, ← hg0, S.prop_fld_810])
  rw [hB]
  apply pow_le_pow_left'
  rw [← heq]
  exact zmodDef_48 (S.w d) (artin_galois_eq_lem_8840 S a hO d)

theorem artin_galois_eq_lem_330 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (t : Γ)
    (h : ∀ i, v (c i) = t) : norm_le_lem v c = t := by
  unfold norm_le_lem
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty _

theorem artin_galois_le_lem_1384 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ) (hz : v (algebraMap K F z) = 1)
    (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool) :
    v (![mvpoly_poly_coeff_ne_zero_lem D a 2 3, mvpoly_poly_coeff_ne_zero_lem D a 1 3, mvpoly_poly_coeff_ne_zero_lem D a 1 2] q.1) / t ^ 2 ≤ polynomial_rings_eq_lem_2 D v (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := by
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hc : ∀ i, v (complex_analytic_eq_lem_4 a (algebraMap K F z) q i) = t := by
    obtain ⟨i, s⟩ := q
    intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, map_mul, hz, ht]
  unfold polynomial_rings_eq_lem_2
  rw [artin_galois_eq_lem_330 v _ t hc, div_eq_mul_inv, div_eq_mul_inv]
  apply mul_le_mul_left
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;>
    simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, mvpoly_poly_coeff_ne_zero_lem, hD, Derivation.leibniz]
  all_goals
    have e : a 2 * (algebraMap K F z * D (a 1)) - algebraMap K F z * a 1 * D (a 2) =
        -algebraMap K F z * (a 1 * D (a 2) - a 2 * D (a 1)) := by ring
    rw [e, map_mul, Valuation.map_neg, hz, one_mul]
    simp

theorem artin_galois_prop_lem_2530 (h_card_hyp_78 : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K)
    (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X)
    (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4) (d : S.Dir) (q : Fin 3 × Bool)
    (hem : ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (g : F)
    (hg : S.w d g = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (hgn : S.w d g ≤ polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) :
    ¬ CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := by
  intro hR
  have hR' := hR
  unfold CombinatoricsGraphNs72 at hR'
  rw [if_neg hem] at hR'
  obtain ⟨-, -, hnn, -⟩ := hR'
  have h2 : S.w d 2 < 1 := by
    by_cases h_le_hyp_11598 : S.w d (2 : F) = 0
    · rw [h_le_hyp_11598]; exact zero_lt_one
    have h0 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by simpa using S.small
    have h_ne_zero_hyp_740 : (2 : F) ≠ 0 := fun h => h_le_hyp_11598 (by rw [h, map_zero])
    apply artin_galois_ne_zero_lem_478 one_ne_zero
    rw [S.size]
    have := artin_galois_lt_lem_610 (γ := S.polynomial_rings_lt_lem_158 (2 : F)) (γ' := S.polynomial_rings_lt_lem_158 1) (by simpa using h_ne_zero_hyp_740)
      (by simp) (by rw [S.prop_fld_810, S.prop_fld_810]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_hyp_27408 := (h_card_hyp_78 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs q).2 hR
  have hb := ht.1.2.2.2 d
  rw [h_step_hyp_27408.1, hB] at hb
  have hz2 : (polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) *
      tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ^ 2 ≤ IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := by
    unfold IsCoreArithmeticLtPred20
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h_mem_hyp_2608 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hY : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≤ polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := hg ▸ hgn
  have hpos : 0 < polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) :=
    lt_of_lt_of_le (zero_lt_iff.mpr h_mem_hyp_2608) hY
  have hm : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a <
      polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) * tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) :=
    lt_of_le_of_lt (mul_le_mul_left hY _)
      (mul_lt_mul_of_pos_left (lt_of_le_of_lt hY hnn) hpos)
  have matrix_linear_eq_zero_lem_508 := pow_lt_pow_left₀ hm zero_le two_ne_zero
  have e : (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4 := by
    rw [← sq, ← pow_mul]
  rw [e] at matrix_linear_eq_zero_lem_508
  exact absurd (lt_of_lt_of_le matrix_linear_eq_zero_lem_508 (le_trans hz2 hb)) (lt_irrefl _)

theorem artin_galois_eq_lem_4828 {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (z : K) (hz : z ^ 8 = -1) : v (algebraMap K F z) = 1 := by
  have h_dvd_hyp_98 : v (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v (algebraMap K F z)) 1 with h | h | h
  · exact absurd h_dvd_hyp_98 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h_dvd_hyp_98 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem artin_galois_prop_lem_1684 (h_card_hyp_78 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (ht : Top S a (algebraMap K F z) X) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hC : ∀ d q, ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (hL : ∀ d (f : Fin 3), S.w d (![mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3), mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3),
      mvpoly_poly_coeff_ne_zero_lem D a 1 2 / (a 1 * a 2)] f) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) :
    ∀ d q, ¬ CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := by
  intro d q
  have ht' := artin_galois_eq_lem_8840 S a hO d
  have IsSumExistsPred28 := artin_galois_le_lem_1384 D (S.w d) a z (norm_le_lem (S.w d) a) (artin_galois_eq_lem_4828 _ z hz) ht' q
  refine artin_galois_prop_lem_2530 h_card_hyp_78 D S a z X hz hs ht hB d q (hC d q) _ (hL d q.1) ?_
  refine le_trans (le_of_eq ?_) IsSumExistsPred28
  obtain ⟨i, s⟩ := q
  fin_cases i <;> simp [map_div₀, map_mul, ht', sq]

theorem artin_galois_eq_lem_1378 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (g : F) (κ : K) (Y : Γ)
    (hκ : S.polynomial_rings_lt_lem_158 (algebraMap K F κ) = Y) (hg : S.polynomial_rings_lt_lem_158 (g - algebraMap K F κ) < Y) (d : S.Dir) :
    S.w d g = Y := by
  have hY : Y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hg)
  have hc0 : algebraMap K F κ ≠ 0 := fun h => hY (by rw [← hκ, h, map_zero])
  have h_le_hyp_1804 : S.w d (algebraMap K F κ) ≠ 0 := by simpa using hc0
  have hcd : S.w d (algebraMap K F κ) = Y := by
    rw [← hκ]
    exact prime_spectrum_fin_place_log_height_ne_zero_lem h_le_hyp_1804 (by simpa using hc0) (S.size _ _) (by rw [S.const, S.prop_fld_810])
  rw [← hcd]
  apply Valuation.map_eq_of_sub_lt
  by_cases hz : g - algebraMap K F κ = 0
  · rw [hz, map_zero]; exact zero_lt_iff.mpr h_le_hyp_1804
  apply artin_galois_ne_zero_lem_478 h_le_hyp_1804
  rw [S.size, S.size]
  exact artin_galois_lt_lem_610 (by simpa using hz) (by simpa using hc0) (by rw [S.prop_fld_810, S.prop_fld_810])
    (hκ ▸ hg)

namespace ArtinGaloisNs1782

theorem artin_galois_eq_lem_8064 {ι : Type} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    (Finset.univ.sup fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (e i)) (Finset.mem_univ (e.symm i))
    simpa using h

theorem artin_galois_eq_lem_4220 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a c u : Fin 4 → F) (e : Fin 4 ≃ Fin 4)
    (hu : ∀ i, D (u i) = 0) (hw : ∀ i, w (u i) = 1) (hc : ∀ i, c i = u i * a (e i)) :
    norm_le_lem w c = norm_le_lem w a ∧ tensor_liouville_eq_lem D w c = tensor_liouville_eq_lem D w a := by
  have core_arithmetic_eq_lem_15176 : ∀ i, w (c i) = w (a (e i)) := fun i => by rw [hc, map_mul, hw, one_mul]
  have hp : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D c i j) = w (mvpoly_poly_coeff_ne_zero_lem D a (e i) (e j)) := by
    intro i j
    have h : mvpoly_poly_coeff_ne_zero_lem D c i j = u i * u j * mvpoly_poly_coeff_ne_zero_lem D a (e i) (e j) := by
      simp only [mvpoly_poly_coeff_ne_zero_lem, hc, Derivation.leibniz, hu, smul_zero, add_zero, smul_eq_mul]
      ring
    rw [h, map_mul, map_mul, hw, hw, one_mul, one_mul]
  have hn : norm_le_lem w c = norm_le_lem w a := by
    unfold norm_le_lem
    simp only [core_arithmetic_eq_lem_15176]
    exact artin_galois_eq_lem_8064 e (fun i => w (a i))
  refine ⟨hn, ?_⟩
  unfold tensor_liouville_eq_lem
  rw [hn]
  congr 1
  simp only [hp]
  exact artin_galois_eq_lem_8064 (e.prodCongr e) (fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))

theorem artin_galois_eq_lem_9020 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : w (algebraMap K F z) = 1) (q : Fin 3 × Bool) :
    norm_le_lem w (complex_analytic_eq_lem_4 a (algebraMap K F z) q) = norm_le_lem w a ∧ tensor_liouville_eq_lem D w (complex_analytic_eq_lem_4 a (algebraMap K F z) q) = tensor_liouville_eq_lem D w a := by
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hu1 : ∀ i, D ((1 : Fin 4 → F) i) = 0 := fun i => by simp
  have hw1 : ∀ i, w ((1 : Fin 4 → F) i) = 1 := fun i => by simp
  have h_eq_hyp_7570 : ∀ i, D (![1, algebraMap K F z, 1, algebraMap K F z] i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  have hwz : ∀ i, w (![1, algebraMap K F z, 1, algebraMap K F z] i) = 1 := by
    intro i; fin_cases i <;> simp [hz]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact artin_galois_eq_lem_4220 D w a _ 1 ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170])
  · exact artin_galois_eq_lem_4220 D w a _ 1 ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170])
  · exact artin_galois_eq_lem_4220 D w a _ 1 ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170])
  · exact artin_galois_eq_lem_4220 D w a _ 1 ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170])
  · exact artin_galois_eq_lem_4220 D w a _ _ ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩
      h_eq_hyp_7570 hwz (by intro k; fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170])
  · exact artin_galois_eq_lem_4220 D w a _ _ ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩
      h_eq_hyp_7570 hwz (by intro k; fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170])

theorem artin_galois_prop_lem_330 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a) (hC : ∀ d q, ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) :
    S.polynomial_rings_lt_lem_158 ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) * (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 := by
  have coeff_ne_zero_of_val_lem := hs.ne
  have h_mem_hyp_552 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.polynomial_rings_lt_lem_158 (a i))
    have hk' : norm_le_lem S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := by rw [← h_mem_hyp_552 0]; simpa using coeff_ne_zero_of_val_lem 0
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have h_log_le_hyp_1170 : X ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 := by
    have h : X ^ 2 ≤ (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) ^ 2 := by rw [hB, ← pow_mul]
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have hY : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have h_mem_hyp_2592 : 0 < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hY)
  have abs_exists_lem_488 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) = coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 a := by
    unfold matrix_linear_eq_lem_166
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq)]
  have h_eq_hyp_2426 : derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 a := by
    unfold coreArithmeticDef_458
    exact Finset.le_sup (f := fun k => derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a)) (Finset.mem_univ 0)
  have h_step_hyp_10428 : derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 a = norm_le_lem S.polynomial_rings_lt_lem_158 a * S.polynomial_rings_lt_lem_158 (coreArithmeticDef_394 D S.δ0 a) := by
    unfold derivDef_100; rw [if_pos (h_mem_hyp_552 0)]
  have val_fld_5822 : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_394 D S.δ0 a * a 0) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 := by
    rw [map_mul, h_mem_hyp_552 0, mul_comm, ← h_step_hyp_10428]
    calc derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) := abs_exists_lem_488 ▸ h_eq_hyp_2426
      _ ≤ S.polynomial_rings_lt_lem_158 2 * X := ht.2.2.1
      _ ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 := mul_le_mul' le_rfl h_log_le_hyp_1170
      _ < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 := mul_lt_of_lt_one_left h_mem_hyp_2592 h2
  have matrix_linear_eq_lem_8968 : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
    intro i j
    rw [map_div₀, map_mul, h_mem_hyp_552, h_mem_hyp_552, ← pow_two, tensor_liouville_eq_lem, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (i, j))) le_rfl
  have hu : ∀ i, S.polynomial_rings_lt_lem_158 (a i / a 0 - 1) < 1 := by
    intro i
    have e : a i / a 0 - 1 = (a i - a 0) / a 0 := by field_simp [coeff_ne_zero_of_val_lem 0]
    rw [e, map_div₀, h_mem_hyp_552 0]
    exact (div_lt_one₀ (zero_lt_iff.mpr hnA)).mpr (hO i 0)
  have hm : ∀ x y : F, S.polynomial_rings_lt_lem_158 (x - 1) < 1 → S.polynomial_rings_lt_lem_158 (y - 1) < 1 → S.polynomial_rings_lt_lem_158 (x * y - 1) < 1 := by
    intro x y hx hy
    have hy1 : S.polynomial_rings_lt_lem_158 y = 1 := by
      have := Valuation.map_eq_of_sub_lt S.polynomial_rings_lt_lem_158 (by rwa [map_one] : S.polynomial_rings_lt_lem_158 (y - 1) < S.polynomial_rings_lt_lem_158 1)
      rwa [map_one] at this
    have e : x * y - 1 = (x - 1) * y + (y - 1) := by ring
    rw [e]
    apply Valuation.map_add_lt _ _ hy
    rw [map_mul, hy1, mul_one]; exact hx
  have hr1 : S.polynomial_rings_lt_lem_158 (a 1 * a 2 * a 3 / a 0 ^ 3 - 1) < 1 := by
    have e : a 1 * a 2 * a 3 / a 0 ^ 3 = a 1 / a 0 * (a 2 / a 0) * (a 3 / a 0) := by
      field_simp [coeff_ne_zero_of_val_lem 0]
    rw [e]; exact hm _ _ (hm _ _ (hu 1) (hu 2)) (hu 3)
  have norm_le_lem_480 : S.polynomial_rings_lt_lem_158 (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) < 1 := by
    rw [Valuation.map_sub_swap, sq]; exact hm _ _ hr1 hr1
  have val_fld_6406 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) * (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)) *
      (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 := by
    rw [map_mul, map_mul]
    calc _ ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * S.polynomial_rings_lt_lem_158 (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) :=
          mul_le_mul' (mul_le_mul' (matrix_linear_eq_lem_8968 1 3) (matrix_linear_eq_lem_8968 2 3)) le_rfl
      _ < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := mul_lt_of_lt_one_right (by rw [← sq]; exact h_mem_hyp_2592) norm_le_lem_480
      _ = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 := (sq _).symm
  have e : (polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) ^ 2 + mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) * (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)) =
      coreArithmeticDef_394 D S.δ0 a * a 0 + mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) * (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)) *
        (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) := by
    simp only [coreArithmeticDef_394]
    field_simp [coeff_ne_zero_of_val_lem 0, coeff_ne_zero_of_val_lem 1, coeff_ne_zero_of_val_lem 2, coeff_ne_zero_of_val_lem 3]
    ring
  rw [e]
  exact Valuation.map_add_lt _ val_fld_5822 val_fld_6406

theorem artin_galois_eq_lem_10522 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    polynomial_rings_eq_lem D δ b 0 = 4 * (b 1 * D (b 2) * δ (b 3) - b 1 * δ (b 2) * D (b 3) - D (b 1) * b 2 * δ (b 3)
      + D (b 1) * δ (b 2) * b 3 + δ (b 1) * b 2 * D (b 3) - δ (b 1) * D (b 2) * b 3) ∧
    polynomial_rings_eq_lem D δ b 1 = 4 * (b 0 * D (b 2) * δ (b 3) - b 0 * δ (b 2) * D (b 3) - D (b 0) * b 2 * δ (b 3)
      + D (b 0) * δ (b 2) * b 3 + δ (b 0) * b 2 * D (b 3) - δ (b 0) * D (b 2) * b 3) ∧
    polynomial_rings_eq_lem D δ b 2 = 4 * (b 0 * D (b 1) * δ (b 3) - b 0 * δ (b 1) * D (b 3) - D (b 0) * b 1 * δ (b 3)
      + D (b 0) * δ (b 1) * b 3 + δ (b 0) * b 1 * D (b 3) - δ (b 0) * D (b 1) * b 3) ∧
    polynomial_rings_eq_lem D δ b 3 = 4 * (b 0 * D (b 1) * δ (b 2) - b 0 * δ (b 1) * D (b 2) - D (b 0) * b 1 * δ (b 2)
      + D (b 0) * δ (b 1) * b 2 + δ (b 0) * b 1 * D (b 2) - δ (b 0) * D (b 1) * b 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply] <;>
    simp [Fin.succAbove] <;> ring_nf

theorem artin_galois_exists_lem_808 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) (hq : q.1 ≠ 2)
    (k : Fin 4) : ∃ j, polynomial_rings_eq_lem D δ (complex_analytic_eq_lem_4 a ζ q) k = polynomial_rings_eq_lem D δ a j ∨ polynomial_rings_eq_lem D δ (complex_analytic_eq_lem_4 a ζ q) k = -polynomial_rings_eq_lem D δ a j := by
  obtain ⟨i, s⟩ := q
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp_all
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  obtain ⟨h0, h1, h2, h3⟩ := artin_galois_eq_lem_10522 D δ (complex_analytic_eq_lem_4 a ζ (i, s))
  obtain ⟨matrixLinearDef_936, g1, g2, coreArithmeticDef_2204⟩ := artin_galois_eq_lem_10522 D δ a
  rcases hi with rfl | rfl <;> cases s <;> rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [h0, h1, h2, h3] <;>
    simp only [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Bool.false_eq_true, ite_false, ite_true] <;>
    first
    | (refine ⟨0, Or.inl ?_⟩; rw [matrixLinearDef_936] <;> ring1)
    | (refine ⟨0, Or.inr ?_⟩; rw [matrixLinearDef_936] <;> ring1)
    | (refine ⟨1, Or.inl ?_⟩; rw [g1] <;> ring1)
    | (refine ⟨1, Or.inr ?_⟩; rw [g1] <;> ring1)
    | (refine ⟨2, Or.inl ?_⟩; rw [g2] <;> ring1)
    | (refine ⟨2, Or.inr ?_⟩; rw [g2] <;> ring1)
    | (refine ⟨3, Or.inl ?_⟩; rw [coreArithmeticDef_2204] <;> ring1)
    | (refine ⟨3, Or.inr ?_⟩; rw [coreArithmeticDef_2204] <;> ring1)

theorem artin_galois_lt_lem_594 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (t : Γ)
    (hx : v x ≤ t) (hy : v y ≤ t) (hxy : v (x - y) < t) (n : ℕ) (hn : n ≠ 0) :
    v (x ^ n - y ^ n) < t ^ n := by
  rw [← geom_sum₂_mul, map_mul]
  have hs : v (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) ≤ t ^ (n - 1) := by
    apply Valuation.map_sum_le
    intro i hi
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.mp hi; omega
    rw [map_mul, map_pow, map_pow]
    calc v x ^ i * v y ^ (n - 1 - i) ≤ t ^ i * t ^ (n - 1 - i) :=
          mul_le_mul' (pow_le_pow_left' hx i) (pow_le_pow_left' hy _)
      _ = t ^ (n - 1) := by rw [← pow_add]; congr 1; omega
  have ht : t ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hxy)
  calc _ ≤ t ^ (n - 1) * v (x - y) := mul_le_mul' hs le_rfl
    _ < t ^ (n - 1) * t := mul_lt_mul_of_pos_left hxy (zero_lt_iff.mpr (pow_ne_zero _ ht))
    _ = t ^ n := by rw [← pow_succ]; congr 1; omega

theorem artin_galois_eq_lem_5920 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F)
    (hx : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2)) :
    a 0 ^ 7 * polynomial_rings_eq_lem D δ a 1 - a 1 ^ 7 * polynomial_rings_eq_lem D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        mvpoly_poly_coeff_ne_zero_lem D a 2 3 ∧
    a 0 ^ 7 * polynomial_rings_eq_lem D δ a 2 + a 2 ^ 7 * polynomial_rings_eq_lem D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        mvpoly_poly_coeff_ne_zero_lem D a 1 3 ∧
    a 0 ^ 7 * polynomial_rings_eq_lem D δ a 3 + a 3 ^ 7 * polynomial_rings_eq_lem D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        mvpoly_poly_coeff_ne_zero_lem D a 1 2 := by
  obtain ⟨matrixLinearDef_936, g1, g2, coreArithmeticDef_2204⟩ := artin_galois_eq_lem_10522 D δ a
  refine ⟨?_, ?_, ?_⟩
  · rw [matrixLinearDef_936, g1, mvpoly_poly_coeff_ne_zero_lem]
    linear_combination (4 * (D (a 2) * δ (a 3) - δ (a 2) * D (a 3))) * hx -
      (4 * (a 2 * δ (a 3) - δ (a 2) * a 3)) * hd
  · rw [matrixLinearDef_936, g2, mvpoly_poly_coeff_ne_zero_lem]
    linear_combination (4 * (D (a 1) * δ (a 3) - δ (a 1) * D (a 3))) * hx -
      (4 * (a 1 * δ (a 3) - δ (a 1) * a 3)) * hd
  · rw [matrixLinearDef_936, coreArithmeticDef_2204, mvpoly_poly_coeff_ne_zero_lem]
    linear_combination (4 * (D (a 1) * δ (a 2) - δ (a 1) * D (a 2))) * hx -
      (4 * (a 1 * δ (a 2) - δ (a 1) * a 2)) * hd

theorem artin_galois_lt_lem_468 {F : Type} [Field F] (v : Valuation F Γ) (x y M M0 η P s : F)
    (N tensor_liouville_eq_lem : Γ) (hs : s = 1 ∨ s = -1) (hx : v x = N) (hy : v y = N) (hxy : v (y - x) < N)
    (hN : N ≠ 0) (hep : tensor_liouville_eq_lem ≠ 0) (h2 : v 2 < 1) (prop_fld_1538 : v M0 ≤ tensor_liouville_eq_lem * N ^ 3) (hη : v η < N ^ 8)
    (hP : v P ≤ tensor_liouville_eq_lem * N ^ 2) (coreArithmeticDef_2274 : x ^ 7 * M + s * y ^ 7 * M0 = η * P) :
    v (M - M0) < tensor_liouville_eq_lem * N ^ 3 := by
  have hE : 0 < tensor_liouville_eq_lem * N ^ 3 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have val_fld_1674 : 0 < tensor_liouville_eq_lem * N ^ 2 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have val_fld_5110 : 0 < N ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hvs : v s = 1 := by rcases hs with rfl | rfl <;> simp
  have e1 : N ^ 8 * (tensor_liouville_eq_lem * N ^ 2) = N ^ 7 * (tensor_liouville_eq_lem * N ^ 3) := by
    have a1 : N ^ 8 = N ^ 7 * N := pow_succ N 7
    have a2 : N ^ 3 = N ^ 2 * N := pow_succ N 2
    rw [a1, a2]; ac_rfl
  have hA : v (η * P) < N ^ 7 * (tensor_liouville_eq_lem * N ^ 3) := by
    rw [map_mul, ← e1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hP zero_le) (mul_lt_mul_of_pos_right hη val_fld_1674)
  have hB : v (s * (y ^ 7 - x ^ 7) * M0) < N ^ 7 * (tensor_liouville_eq_lem * N ^ 3) := by
    rw [map_mul, map_mul, hvs, one_mul]
    have hd := artin_galois_lt_lem_594 v y x N hy.le hx.le hxy 7 (by norm_num)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left prop_fld_1538 zero_le) (mul_lt_mul_of_pos_right hd hE)
  have hC : v (M + s * M0) < tensor_liouville_eq_lem * N ^ 3 := by
    have e2 : x ^ 7 * (M + s * M0) = η * P - s * (y ^ 7 - x ^ 7) * M0 := by
      rw [← coreArithmeticDef_2274]; ring
    have h3 : v (x ^ 7 * (M + s * M0)) < N ^ 7 * (tensor_liouville_eq_lem * N ^ 3) := by
      rw [e2]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hA hB)
    rw [map_mul, map_pow, hx] at h3
    exact (mul_lt_mul_iff_right₀ val_fld_5110).mp h3
  rcases hs with rfl | rfl
  · have matrix_linear_eq_lem_9940 : M - M0 = (M + 1 * M0) - 2 * M0 := by ring
    rw [matrix_linear_eq_lem_9940]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _)      (max_lt hC ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left      prop_fld_1538 zero_le) (mul_lt_of_lt_one_left hE h2)
  · have matrix_linear_eq_lem_9940 : M - M0 = M + -1 * M0 := by ring
    rw [matrix_linear_eq_lem_9940]; exact hC

theorem artin_galois_prop_lem_734 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a) (hC : ∀ d q, ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) :
    ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) k - polynomial_rings_eq_lem D S.δ0 a 0) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3 := by
  intro q hq k
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have core_arithmetic_eq_lem_15176 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.polynomial_rings_lt_lem_158 (a i))
    have hm' : norm_le_lem S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 (a m) := hm
    intro i
    rw [hm']
    apply Valuation.map_eq_of_sub_lt
    rw [← hm']; exact hO i m
  have hN : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := by rw [← core_arithmetic_eq_lem_15176 0]; simpa using hs.ne 0
  have hep : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    intro h0; apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hE : 0 < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3 :=
    zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have h2 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by simpa using S.small
  have h2p : 0 < S.polynomial_rings_lt_lem_158 (2 : F) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr two_ne_zero)
  have hjm : ∀ j, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 a j) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3 := by
    have hxi := ho.2.1
    unfold IsCoreArithmeticExistsPred278 at hxi
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq), hB] at hxi
    have hmax : max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a :=
      (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp hxi.le
    intro j
    have hmn : mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 a j ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a :=
      le_trans (Finset.le_sup (f := mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 a) (Finset.mem_univ j))
        (le_trans (le_max_right _ _) hmax)
    unfold mvpolyPolySumDef_62 at hmn
    exact (div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp hmn
  obtain ⟨e, he⟩ : ∃ e : F, e = a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4 := ⟨_, rfl⟩
  have h_step_hyp_21354 : ∀ i j, S.polynomial_rings_lt_lem_158 (a i ^ 4 - a j ^ 4) < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 := fun i j =>
    artin_galois_lt_lem_594 S.polynomial_rings_lt_lem_158 _ _ _ (core_arithmetic_eq_lem_15176 i).le (core_arithmetic_eq_lem_15176 j).le (hO i j) 4 (by norm_num)
  have h_le_hyp_6776 : ∀ i, S.polynomial_rings_lt_lem_158 (a i ^ 4) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 := fun i => by rw [map_pow, core_arithmetic_eq_lem_15176]
  have hc : S.polynomial_rings_lt_lem_158 (a 1 ^ 4 + a 2 ^ 4 - a 0 ^ 4) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (h_le_hyp_6776 1) (h_le_hyp_6776 2)) (h_le_hyp_6776 0)
  have coreArithmeticDef_2274 : e ^ 2 = 2 * -(e * (a 1 ^ 4 + a 2 ^ 4 - a 0 ^ 4) +
      (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [he]; linear_combination hs.eq
  have matrix_linear_eq_lem_6442 : S.polynomial_rings_lt_lem_158 e ^ 2 < S.polynomial_rings_lt_lem_158 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := by
    have hb : S.polynomial_rings_lt_lem_158 e ^ 2 ≤ S.polynomial_rings_lt_lem_158 2 * max (S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
        (S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) * S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [← map_pow, coreArithmeticDef_2274, map_mul, Valuation.map_neg]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ (le_of_eq (map_mul _ _ _)))
      rw [map_mul]
      exact mul_le_mul_of_nonneg_left hc zero_le
    have mvpoly_poly_tot_deg_le_lem_206 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) * S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := by
      have := mul_lt_mul'' (h_step_hyp_21354 0 1) (h_step_hyp_21354 0 2) zero_le zero_le
      rwa [← pow_add] at this
    have h_le_hyp_6158 : 0 < S.polynomial_rings_lt_lem_158 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 :=
      mul_pos h2p (zero_lt_iff.mpr (pow_ne_zero _ hN))
    rcases le_total (S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
        (S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) * S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4)) with hm | hm
    · rw [max_eq_right hm] at hb
      exact lt_of_le_of_lt hb (mul_lt_mul_of_pos_left mvpoly_poly_tot_deg_le_lem_206 h2p)
    · rw [max_eq_left hm] at hb
      by_cases he0 : S.polynomial_rings_lt_lem_158 e = 0
      · rw [he0, zero_pow two_ne_zero]; exact h_le_hyp_6158
      have h1 : S.polynomial_rings_lt_lem_158 e ≤ S.polynomial_rings_lt_lem_158 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 := by
        have h3 : S.polynomial_rings_lt_lem_158 e * S.polynomial_rings_lt_lem_158 e ≤ S.polynomial_rings_lt_lem_158 e * (S.polynomial_rings_lt_lem_158 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4) := by
          rw [← sq, mul_left_comm]; exact hb
        by_contra hlt
        exact absurd h3
          (not_le.mpr (mul_lt_mul_of_pos_left (not_le.mp hlt) (zero_lt_iff.mpr he0)))
      have matrix_linear_eq_lem_662 : (S.polynomial_rings_lt_lem_158 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4) ^ 2 = S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8) := by
        rw [mul_pow, ← pow_mul, sq, mul_assoc]
      calc S.polynomial_rings_lt_lem_158 e ^ 2 ≤ (S.polynomial_rings_lt_lem_158 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4) ^ 2 := pow_le_pow_left' h1 2
        _ = S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8) := matrix_linear_eq_lem_662
        _ < S.polynomial_rings_lt_lem_158 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := mul_lt_of_lt_one_left h_le_hyp_6158 h2
  obtain ⟨η, hη⟩ : ∃ η : F, η = 4 * (a 0 ^ 7 * S.δ0 (a 0) + a 3 ^ 7 * S.δ0 (a 3) -
      a 1 ^ 7 * S.δ0 (a 1) - a 2 ^ 7 * S.δ0 (a 2)) := ⟨_, rfl⟩
  have hR1 := (core_arithmetic_eq_lem_21646 K F S.polynomial_rings_lt_lem_158 S.δ0 h2 S.matrix_linear_eq_lem_1908).1 a hs.eq
  rw [← hη, ← he] at hR1
  have h_val_hyp_40 : S.polynomial_rings_lt_lem_158 η < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := by
    have hsplit : η = (η + e ^ 2 / 2) - e ^ 2 / 2 := by ring
    rw [hsplit]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt hR1
        (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hN)) h2)
    · rw [map_div₀, map_pow, div_lt_iff₀ h2p, mul_comm]; exact matrix_linear_eq_lem_6442
  have hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h_dvd_hyp_98 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_dvd_hyp_98
    norm_num at h
    linear_combination h
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670⟩ := artin_galois_eq_lem_5920 D S.δ0 a hs.eq hd
  rw [← hη] at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670
  have matrix_linear_eq_lem_8968 : ∀ r s, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a r s) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 := by
    intro r s
    unfold tensor_liouville_eq_lem
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (r, s))
  have h_step_hyp_18170 : ∀ j, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 a j - polynomial_rings_eq_lem D S.δ0 a 0) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3 := by
    intro j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl | rfl
    · rw [sub_self, map_zero]; exact hE
    · exact artin_galois_lt_lem_468 S.polynomial_rings_lt_lem_158 (a 0) (a 1) _ _ _ _ (-1) _ _ (Or.inr rfl) (core_arithmetic_eq_lem_15176 0) (core_arithmetic_eq_lem_15176 1)
        (hO 1 0) hN hep h2 (hjm 0) h_val_hyp_40 (matrix_linear_eq_lem_8968 2 3) (by rw [← core_arithmetic_le_lem_4728]; ring)
    · exact artin_galois_lt_lem_468 S.polynomial_rings_lt_lem_158 (a 0) (a 2) _ _ _ _ 1 _ _ (Or.inl rfl) (core_arithmetic_eq_lem_15176 0) (core_arithmetic_eq_lem_15176 2)
        (hO 2 0) hN hep h2 (hjm 0) h_val_hyp_40 (matrix_linear_eq_lem_8968 1 3) (by rw [← core_arithmetic_le_lem_2850]; ring)
    · exact artin_galois_lt_lem_468 S.polynomial_rings_lt_lem_158 (a 0) (a 3) _ _ _ _ 1 _ _ (Or.inl rfl) (core_arithmetic_eq_lem_15176 0) (core_arithmetic_eq_lem_15176 3)
        (hO 3 0) hN hep h2 (hjm 0) h_val_hyp_40 (matrix_linear_eq_lem_8968 1 2) (by rw [← core_arithmetic_le_lem_3670]; ring)
  have core_arithmetic_eq_lem_7230 : ∀ j, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 a j - polynomial_rings_eq_lem D S.δ0 a 0) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3 ∧
      S.polynomial_rings_lt_lem_158 (-polynomial_rings_eq_lem D S.δ0 a j - polynomial_rings_eq_lem D S.δ0 a 0) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3 := by
    intro j
    refine ⟨h_step_hyp_18170 j, ?_⟩
    have e1 : -polynomial_rings_eq_lem D S.δ0 a j - polynomial_rings_eq_lem D S.δ0 a 0 =
        -(polynomial_rings_eq_lem D S.δ0 a j - polynomial_rings_eq_lem D S.δ0 a 0) - 2 * polynomial_rings_eq_lem D S.δ0 a 0 := by ring
    rw [e1]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_neg]; exact h_step_hyp_18170 j
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hjm 0) zero_le)
        (mul_lt_of_lt_one_left hE h2)
  obtain ⟨j, hj | hj⟩ := artin_galois_exists_lem_808 D S.δ0 a (algebraMap K F z) q hq k <;> rw [hj]
  exacts [(core_arithmetic_eq_lem_7230 j).1, (core_arithmetic_eq_lem_7230 j).2]

theorem artin_galois_lt_lem_690 {x y A B : Γ} (hx : x ≤ A) (hy : y < B) (hA : 0 < A) :
    x * y < A * B :=
  lt_of_le_of_lt (mul_le_mul' hx le_rfl) (mul_lt_mul_of_pos_left hy hA)

theorem artin_galois_lt_lem_22 {x y A B : Γ} (hx : x < A) (hy : y ≤ B) (hB : 0 < B) :
    x * y < A * B :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_mul_of_pos_right hx hB)

theorem artin_galois_le_lem_408 {γ : Γ} (h : γ ^ 2 < 1) : γ < 1 := by
  by_contra hc
  exact absurd h (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))

theorem artin_galois_le_lem_1454 {F : Type} [Field F] (w : Valuation F Γ) {c : F}
    (hc : w (c - 1) < 1) : w c ≤ 1 := by
  have h := w.map_add (c - 1) 1
  rw [sub_add_cancel, map_one] at h
  exact le_trans h (max_le hc.le le_rfl)

theorem artin_galois_lt_lem_168 {F : Type} [Field F] (w : Valuation F Γ) {c d : F}
    (hc : w (c - 1) < 1) (hd : w (d - 1) < 1) : w (c * d - 1) < 1 := by
  have e : c * d - 1 = c * (d - 1) + (c - 1) := by ring
  rw [e]
  refine w.map_add_lt ?_ hc
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_mul' (artin_galois_le_lem_1454 w hc) le_rfl) (by rwa [one_mul])

theorem artin_galois_lt_lem_178 {F : Type} [Field F] (w : Valuation F Γ) {c : F}
    (hc : w (c - 1) < 1) (n : ℕ) : w (c ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact artin_galois_lt_lem_168 w ih hc

theorem artin_galois_lt_lem_238 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {c : F} (hc : w (c - 1) < 1) : w (-c - 1) < 1 := by
  have e : -c - 1 = -(c - 1) - 2 := by ring
  rw [e]
  exact w.map_sub_lt (by rwa [Valuation.map_neg]) h2

theorem artin_galois_lt_lem_710 {F : Type} [Field F] (w : Valuation F Γ) {c x : F} {E : Γ}
    (hc : w (c - 1) < 1) (hx : w x ≤ E) (hE : E ≠ 0) : w (c * x - x) < E := by
  have e : c * x - x = (c - 1) * x := by ring
  rw [e, map_mul]
  by_cases h0 : w x = 0
  · rw [h0, mul_zero]; exact zero_lt_iff.mpr hE
  · exact lt_of_lt_of_le (by simpa using mul_lt_mul_of_pos_right hc (zero_lt_iff.mpr h0)) hx

theorem artin_galois_lt_lem_398 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : w (x - y) < w y) : w (x / y - 1) < 1 := by
  have e : x / y - 1 = (x - y) / y := by field_simp
  rw [e, map_div₀, div_lt_iff₀ (zero_lt_iff.mpr (by simpa using hy)), one_mul]
  exact h

theorem artin_galois_lt_lem_130 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hz : ζ ^ 8 = -1) (h1 : w ζ = 1) : w (ζ - 1) < 1 := by
  have h3 : w (ζ ^ 4 + 1) < 1 := by
    apply artin_galois_le_lem_408
    have e : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hz
    rw [← map_pow, e, map_mul, map_pow, h1, one_pow, mul_one]
    exact h2
  have h4 : w (ζ ^ 2 + 1) < 1 := by
    apply artin_galois_le_lem_408
    have e : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [← map_pow, e]
    refine w.map_add_lt h3 ?_
    rw [map_mul, map_pow, h1, one_pow, mul_one]
    exact h2
  apply artin_galois_le_lem_408
  have e : (ζ - 1) ^ 2 = (ζ ^ 2 + 1) - 2 * ζ := by ring
  rw [← map_pow, e]
  refine w.map_sub_lt h4 ?_
  rw [map_mul, h1, mul_one]
  exact h2

theorem artin_galois_lt_lem_880 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : ConvexMeasureNs14 2 w δ) (h2 : w 2 < 1) (h_le_hyp_11598 : (2 : F) ≠ 0) : w (δ (-2) / 2 + 1) < 1 := by
  have core_arithmetic_exists_lem_718 : w (2 : F) ≠ 0 := by simpa using h_le_hyp_11598
  have e0 : δ 0 = 0 := by simpa using hap.mul 0 0
  have e1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [Nat.cast_ofNat, mul_one, one_mul, map_one] at h
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at h
  have h_eventually_hyp_114 : w (δ (-1)) ≤ w 2 := by
    have h := hap.add 1 (-1)
    rw [add_neg_cancel, e0] at h
    simp only [Nat.cast_ofNat, map_one, Valuation.map_neg, max_self, mul_one] at h
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rwa [Valuation.map_neg]) e1
  have matrix_linear_eq_lem_10350 : w (δ 2 - 2) ≤ w 2 * w 2 := by simpa using hap.prime
  have h_step_hyp_33756 : w (δ (-2) - (-1) * δ 2 - 2 * δ (-1)) ≤ w 2 * w 2 := by
    have h := hap.mul (-1) 2
    simp only [Nat.cast_ofNat, Valuation.map_neg, map_one, one_mul] at h
    rwa [show (-1 : F) * 2 = -2 by ring] at h
  have hsum : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have e : δ (-2) + 2 = (δ (-2) - (-1) * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) := by
      ring
    rw [e]
    refine w.map_add_le (w.map_sub_le h_step_hyp_33756 matrix_linear_eq_lem_10350) ?_
    rw [map_mul]
    exact mul_le_mul' le_rfl h_eventually_hyp_114
  have e : δ (-2) / 2 + 1 = (δ (-2) + 2) / 2 := by field_simp
  rw [e, map_div₀]
  exact lt_of_le_of_lt ((div_le_iff₀ (zero_lt_iff.mpr core_arithmetic_exists_lem_718)).mpr hsum) h2

theorem artin_galois_lt_lem_902 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (h_le_hyp_11598 : (2 : F) ≠ 0) (ζ : F) (hz : ζ ^ 8 = -1) (h1 : w ζ = 1)
    (hU : w (ζ - 1) < 1) : w (4 * δ ζ - 1) < 1 := by
  have hR := (core_arithmetic_eq_lem_21646 K F w δ h2 hap).2 ζ hU
  rw [hz, show (-1 : F) - 1 = -2 by norm_num] at hR
  have polynomial_rings_le_lem_644 : w (ζ ^ 2 - 1) ≤ 1 := (artin_galois_lt_lem_178 w hU 2).le
  have h_step_hyp_38058 : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_mul' le_rfl polynomial_rings_le_lem_644).trans_eq (mul_one _)
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact (mul_le_mul' le_rfl h2.le).trans_eq (mul_one _)
    · rw [Valuation.map_neg]
  have hA := artin_galois_lt_lem_880 w δ hap h2 h_le_hyp_11598
  have h3 : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) < 1 := by
    have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
        (δ (-2) / 2 + 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
    rw [e]
    exact w.map_sub_lt hA (lt_of_le_of_lt (le_trans hR h_step_hyp_38058) h2)
  have e : 4 * δ ζ - 1 = -ζ * (4 * ζ ^ 7 * δ ζ + ζ ^ 4) + (ζ ^ 5 - 1) := by
    linear_combination (4 * δ ζ) * hz
  rw [e]
  refine w.map_add_lt ?_ (artin_galois_lt_lem_178 w hU 5)
  rw [map_mul, Valuation.map_neg, h1, one_mul]
  exact h3

theorem artin_galois_lt_lem_374 {F : Type} [Field F] (w : Valuation F Γ) {E : Γ} (hE : E ≠ 0)
    (M m m0 c1 c2 MatrixLinearNs1910 T R : F) (he : M = c1 * m + c2 * MatrixLinearNs1910 + R) (hc1 : w (c1 - 1) < 1)
    (norm_le_lem_26 : w (c2 - 1) < 1) (hm : w m ≤ E) (hmm : w (m - m0) < E) (hD : w MatrixLinearNs1910 ≤ E)
    (h_step_hyp_27566 : w (MatrixLinearNs1910 - T) < E) (hR : w R < E) : w (M - (m0 + T)) < E := by
  have e : M - (m0 + T) = (c1 * m - m) + (m - m0) + (c2 * MatrixLinearNs1910 - MatrixLinearNs1910) + (MatrixLinearNs1910 - T) + R := by
    rw [he]; ring
  rw [e]
  refine w.map_add_lt (w.map_add_lt (w.map_add_lt (w.map_add_lt ?_ hmm) ?_) h_step_hyp_27566) hR
  · exact artin_galois_lt_lem_710 w hc1 hm hE
  · exact artin_galois_lt_lem_710 w norm_le_lem_26 hD hE

theorem artin_galois_eq_lem_1006 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    polynomial_rings_eq_lem D δ (core_arithmetic_prop_lem_170 b) k = polynomial_rings_eq_lem D δ b (k + 2) := by
  simp only [polynomial_rings_eq_lem]
  congr 1
  fin_cases k <;> simp [mvpolyPolyMvpolyDef, core_arithmetic_prop_lem_170, Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem artin_galois_eq_lem_5212 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 0 = -ζ ^ 2 * polynomial_rings_eq_lem D δ a 0 + (-4 * ζ * δ ζ) * (a 2 * mvpoly_poly_coeff_ne_zero_lem D a 1 3) +
      4 * ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * mvpoly_poly_coeff_ne_zero_lem D a 3 2 +
        (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * mvpoly_poly_coeff_ne_zero_lem D a 2 1) := by
  simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, lin_indep_exists_lem, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem artin_galois_eq_lem_8276 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 1 = -ζ * polynomial_rings_eq_lem D δ a 3 + (4 * δ ζ) * (a 1 * mvpoly_poly_coeff_ne_zero_lem D a 0 2) +
      4 * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * mvpoly_poly_coeff_ne_zero_lem D a 0 2) := by
  simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, lin_indep_exists_lem, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem artin_galois_eq_lem_3132 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 2 = -ζ ^ 2 * polynomial_rings_eq_lem D δ a 2 + (4 * ζ * δ ζ) * (a 0 * mvpoly_poly_coeff_ne_zero_lem D a 1 3) +
      4 * ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * mvpoly_poly_coeff_ne_zero_lem D a 0 3 +
        (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * mvpoly_poly_coeff_ne_zero_lem D a 1 0) := by
  simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, lin_indep_exists_lem, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem artin_galois_eq_lem_678 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    polynomial_rings_eq_lem D δ (lin_indep_exists_lem ζ 2 a) 3 = -ζ * polynomial_rings_eq_lem D δ a 1 + (-4 * δ ζ) * (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2) +
      4 * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * mvpoly_poly_coeff_ne_zero_lem D a 2 0) := by
  simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, lin_indep_exists_lem, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem artin_galois_prop_lem_692 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a) (hC : ∀ d q, ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) k - polynomial_rings_eq_lem D S.δ0 a 0) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3) :
    ∀ s k, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) k - (polynomial_rings_eq_lem D S.δ0 a 0 + a 0 ^ 3 * (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)))) <
      tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3 := by
  have hζ1 : S.polynomial_rings_lt_lem_158 (algebraMap K F z) = 1 := artin_galois_eq_lem_4828 _ z hz
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hDz : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have h2 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by simpa using S.small
  have h_le_hyp_11598 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr (by norm_num)
  have h80 : (8 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 8]
    exact (map_ne_zero _).mpr (by norm_num)
  have ha0 := hs.ne 0
  have polynomial_rings_lt_lem_106 := hs.ne 1
  have matrix_linear_eq_lem_2406 := hs.ne 2
  have polynomial_rings_eq_lem_5864 := hs.ne 3
  have h_mem_hyp_552 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.polynomial_rings_lt_lem_158 (a i))
    have hk' : norm_le_lem S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hN : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := by rw [← h_mem_hyp_552 0]; simpa using ha0
  have h_lt_hyp_628 : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 a := zero_lt_iff.mpr hN
  have matrix_linear_eq_lem_8968 : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 := by
    intro i j
    rw [tensor_liouville_eq_lem, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    intro h0
    have h := matrix_linear_eq_lem_8968 0 1
    rw [h0, zero_mul] at h
    exact hs.core_arithmetic_exists_lem_1016 0 1 (by decide) (by simpa using le_antisymm h zero_le)
  set E := tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3 with h_step_hyp_46612
  have hE : E ≠ 0 := mul_ne_zero hep (pow_ne_zero 3 hN)
  have h_eq_hyp_6414 : 0 < E := zero_lt_iff.mpr hE
  have hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
    have h := ht.2.1
    unfold IsCoreArithmeticExistsPred278 at h
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq), hB] at h
    have h' := le_trans (pow_le_pow_left' (le_max_right (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a)) 4) h.le
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h'
  have hmi : ∀ k, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 a k) ≤ E := by
    intro k
    have h1 : mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 a k ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a :=
      le_trans (Finset.le_sup (f := mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 a) (Finset.mem_univ k)) hjm
    rw [mvpolyPolySumDef_62, div_le_iff₀ (pow_pos h_lt_hyp_628 3)] at h1
    exact h1
  have prop_fld_1538 : ∀ k, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 a k - polynomial_rings_eq_lem D S.δ0 a 0) < E := by
    intro k
    simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem] using hM (0, false) (by decide) k
  have h_step_hyp_86 : S.polynomial_rings_lt_lem_158 (algebraMap K F z - 1) < 1 := artin_galois_lt_lem_130 S.polynomial_rings_lt_lem_158 h2 hz' hζ1
  have h_step_hyp_56488 : S.polynomial_rings_lt_lem_158 (4 * S.δ0 (algebraMap K F z) - 1) < 1 :=
    artin_galois_lt_lem_902 core_arithmetic_eq_lem_21646 (K := K) S.polynomial_rings_lt_lem_158 S.δ0 h2 S.matrix_linear_eq_lem_1908 h_le_hyp_11598 _ hz' hζ1 h_step_hyp_86
  have hr : ∀ i, S.polynomial_rings_lt_lem_158 (a i / a 0 - 1) < 1 := fun i =>
    artin_galois_lt_lem_398 S.polynomial_rings_lt_lem_158 ha0 (by rw [h_mem_hyp_552 0]; exact hO i 0)
  have hNN : ∀ x : Γ, x ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 → norm_le_lem S.polynomial_rings_lt_lem_158 a * x ≤ E := by
    intro x hx
    calc norm_le_lem S.polynomial_rings_lt_lem_158 a * x ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2) := mul_le_mul' le_rfl hx
      _ = E := by rw [h_step_hyp_46612, mul_left_comm, ← pow_succ']
  have h_prod_le_hyp_10 : ∀ i j l, S.polynomial_rings_lt_lem_158 (a i * mvpoly_poly_coeff_ne_zero_lem D a j l) ≤ E := by
    intro i j l
    rw [map_mul, h_mem_hyp_552]
    exact hNN _ (matrix_linear_eq_lem_8968 j l)
  set T := a 0 ^ 3 * (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) with hT
  have h_le_hyp_6890 : S.polynomial_rings_lt_lem_158 T ≤ E := by
    rw [hT, map_mul, map_pow, map_div₀, map_mul]
    simp only [h_mem_hyp_552]
    have h1 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 1 3) / (norm_le_lem S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero hN hN)), ← sq]
      exact matrix_linear_eq_lem_8968 1 3
    rw [h_step_hyp_46612, mul_comm (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)]
    exact mul_le_mul' le_rfl h1
  have h_step_hyp_28740 : ∀ i, S.polynomial_rings_lt_lem_158 (a i * mvpoly_poly_coeff_ne_zero_lem D a 1 3 - T) < E := by
    intro i
    have e : a i * mvpoly_poly_coeff_ne_zero_lem D a 1 3 = (a i / a 0 * (a 1 / a 0 * (a 3 / a 0))) * T := by
      rw [hT]; field_simp
    rw [e]
    exact artin_galois_lt_lem_710 S.polynomial_rings_lt_lem_158
      (artin_galois_lt_lem_168 S.polynomial_rings_lt_lem_158 (hr i) (artin_galois_lt_lem_168 S.polynomial_rings_lt_lem_158 (hr 1) (hr 3)))
      h_le_hyp_6890 hE
  have hSd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h' : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
        a 2 ^ 7 * D (a 2)) = 0 := by
      norm_num at h
      linear_combination h
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd h'' h80
    · exact h''
  have hW : a 0 ^ 7 * a 1 * a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2 - a 0 ^ 8 * a 2 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 =
      (a 1 ^ 8 - a 0 ^ 8) * (a 2 * mvpoly_poly_coeff_ne_zero_lem D a 1 3) - (a 0 ^ 8 - a 2 ^ 8) * (a 1 * mvpoly_poly_coeff_ne_zero_lem D a 2 3) := by
    simp only [mvpoly_poly_coeff_ne_zero_lem]
    linear_combination (-(a 1 * a 2 * a 3)) * hSd + (a 1 * a 2 * D (a 3)) * hs.eq
  have h_dvd_hyp_98 : ∀ i, S.polynomial_rings_lt_lem_158 (a i ^ 8 - a 0 ^ 8) < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := by
    intro i
    have e : a i ^ 8 = (a i / a 0) ^ 8 * a 0 ^ 8 := by field_simp
    rw [e]
    exact artin_galois_lt_lem_710 S.polynomial_rings_lt_lem_158 (artin_galois_lt_lem_178 S.polynomial_rings_lt_lem_158 (hr i) 8)
      (le_of_eq (by rw [map_pow, h_mem_hyp_552])) (pow_ne_zero 8 hN)
  have h_step_hyp_44912 : S.polynomial_rings_lt_lem_158 (a 0 ^ 7 * a 1 * a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2 - a 0 ^ 8 * a 2 * mvpoly_poly_coeff_ne_zero_lem D a 1 3) <
      norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 * E := by
    rw [hW]
    refine S.polynomial_rings_lt_lem_158.map_sub_lt ?_ ?_
    · rw [map_mul]; exact artin_galois_lt_lem_22 (h_dvd_hyp_98 1) (h_prod_le_hyp_10 2 1 3) h_eq_hyp_6414
    · rw [map_mul, Valuation.map_sub_swap]
      exact artin_galois_lt_lem_22 (h_dvd_hyp_98 2) (h_prod_le_hyp_10 1 2 3) h_eq_hyp_6414
  have h_step_hyp_36552 : ∀ i, S.polynomial_rings_lt_lem_158 (a i * mvpoly_poly_coeff_ne_zero_lem D a 0 2 - T) < E := by
    intro i
    have e : a i * mvpoly_poly_coeff_ne_zero_lem D a 0 2 - T =
        a i * (a 0 ^ 7 * a 1 * a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2 - a 0 ^ 8 * a 2 * mvpoly_poly_coeff_ne_zero_lem D a 1 3) /
          (a 0 ^ 7 * a 1 * a 3) + ((a i / a 0 * (a 2 / a 0)) * T - T) := by
      rw [hT]; field_simp; ring
    rw [e]
    refine S.polynomial_rings_lt_lem_158.map_add_lt ?_ (artin_galois_lt_lem_710 S.polynomial_rings_lt_lem_158
      (artin_galois_lt_lem_168 S.polynomial_rings_lt_lem_158 (hr i) (hr 2)) h_le_hyp_6890 hE)
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow]
    simp only [h_mem_hyp_552]
    rw [div_lt_iff₀ (zero_lt_iff.mpr (by simp [hN]))]
    calc norm_le_lem S.polynomial_rings_lt_lem_158 a * S.polynomial_rings_lt_lem_158 (a 0 ^ 7 * a 1 * a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2 - a 0 ^ 8 * a 2 * mvpoly_poly_coeff_ne_zero_lem D a 1 3)
        < norm_le_lem S.polynomial_rings_lt_lem_158 a * (norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 * E) := mul_lt_mul_of_pos_left h_step_hyp_44912 h_lt_hyp_628
      _ = E * (norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 7 * norm_le_lem S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have core_arithmetic_eq_lem_22782 : ∀ i j l, S.polynomial_rings_lt_lem_158 ((S.δ0 (algebraMap K F z * a i) - algebraMap K F z * S.δ0 (a i) -
      a i * S.δ0 (algebraMap K F z)) * mvpoly_poly_coeff_ne_zero_lem D a j l) ≤ S.polynomial_rings_lt_lem_158 2 * E := by
    intro i j l
    have h := S.matrix_linear_eq_lem_1908.mul (algebraMap K F z) (a i)
    simp only [Nat.cast_ofNat] at h
    rw [hζ1, one_mul, h_mem_hyp_552] at h
    rw [map_mul, h_step_hyp_46612]
    calc _ ≤ S.polynomial_rings_lt_lem_158 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2) := mul_le_mul' h (matrix_linear_eq_lem_8968 j l)
      _ = S.polynomial_rings_lt_lem_158 2 * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_step_hyp_55092 : S.polynomial_rings_lt_lem_158 (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' h2.le h2.le
  have h_step_hyp_53540 : ∀ x : F, S.polynomial_rings_lt_lem_158 x ≤ S.polynomial_rings_lt_lem_158 2 * E →
      S.polynomial_rings_lt_lem_158 (4 * x) < E ∧ S.polynomial_rings_lt_lem_158 (4 * algebraMap K F z * x) < E := by
    intro x hx
    have hx' : S.polynomial_rings_lt_lem_158 x < E :=
      lt_of_le_of_lt hx (by simpa using mul_lt_mul_of_pos_right h2 h_eq_hyp_6414)
    constructor
    · rw [map_mul]; exact lt_of_le_of_lt ((mul_le_mul' h_step_hyp_55092 le_rfl).trans_eq (one_mul _)) hx'
    · rw [map_mul, map_mul, hζ1, mul_one]
      exact lt_of_le_of_lt ((mul_le_mul' h_step_hyp_55092 le_rfl).trans_eq (one_mul _)) hx'
  have hc1 : S.polynomial_rings_lt_lem_158 (-algebraMap K F z - 1) < 1 := artin_galois_lt_lem_238 S.polynomial_rings_lt_lem_158 h2 h_step_hyp_86
  have norm_le_lem_26 : S.polynomial_rings_lt_lem_158 (-algebraMap K F z ^ 2 - 1) < 1 :=
    artin_galois_lt_lem_238 S.polynomial_rings_lt_lem_158 h2 (artin_galois_lt_lem_178 S.polynomial_rings_lt_lem_158 h_step_hyp_86 2)
  have h_eq_hyp_322 : ∀ k, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (lin_indep_exists_lem (algebraMap K F z) 2 a) k -
      (polynomial_rings_eq_lem D S.δ0 a 0 + T)) < E := by
    intro k
    fin_cases k
    · refine artin_galois_lt_lem_374 S.polynomial_rings_lt_lem_158 hE _ _ _ _ _ _ _ _
        (artin_galois_eq_lem_5212 D S.δ0 a _ hDz) norm_le_lem_26 ?_ (hmi 0) (prop_fld_1538 0) (h_prod_le_hyp_10 2 1 3)
        (h_step_hyp_28740 2) (h_step_hyp_53540 _ (S.polynomial_rings_lt_lem_158.map_add_le (core_arithmetic_eq_lem_22782 1 3 2) (core_arithmetic_eq_lem_22782 3 2 1))).2
      rw [show -4 * algebraMap K F z * S.δ0 (algebraMap K F z) =
        -(algebraMap K F z * (4 * S.δ0 (algebraMap K F z))) by ring]
      exact artin_galois_lt_lem_238 S.polynomial_rings_lt_lem_158 h2 (artin_galois_lt_lem_168 S.polynomial_rings_lt_lem_158 h_step_hyp_86 h_step_hyp_56488)
    · exact artin_galois_lt_lem_374 S.polynomial_rings_lt_lem_158 hE _ _ _ _ _ _ _ _
        (artin_galois_eq_lem_8276 D S.δ0 a _ hDz) hc1 h_step_hyp_56488 (hmi 3) (prop_fld_1538 3) (h_prod_le_hyp_10 1 0 2)
        (h_step_hyp_36552 1) (h_step_hyp_53540 _ (core_arithmetic_eq_lem_22782 1 0 2)).1
    · refine artin_galois_lt_lem_374 S.polynomial_rings_lt_lem_158 hE _ _ _ _ _ _ _ _
        (artin_galois_eq_lem_3132 D S.δ0 a _ hDz) norm_le_lem_26 ?_ (hmi 2) (prop_fld_1538 2) (h_prod_le_hyp_10 0 1 3)
        (h_step_hyp_28740 0) (h_step_hyp_53540 _ (S.polynomial_rings_lt_lem_158.map_add_le (core_arithmetic_eq_lem_22782 1 0 3) (core_arithmetic_eq_lem_22782 3 1 0))).2
      rw [show 4 * algebraMap K F z * S.δ0 (algebraMap K F z) =
        algebraMap K F z * (4 * S.δ0 (algebraMap K F z)) by ring]
      exact artin_galois_lt_lem_168 S.polynomial_rings_lt_lem_158 h_step_hyp_86 h_step_hyp_56488
    · refine artin_galois_lt_lem_374 S.polynomial_rings_lt_lem_158 hE _ _ _ _ _ _ _ _
        (artin_galois_eq_lem_678 D S.δ0 a _ hDz) hc1 ?_ (hmi 1) (prop_fld_1538 1) (h_prod_le_hyp_10 3 0 2)
        (h_step_hyp_36552 3) (h_step_hyp_53540 _ (core_arithmetic_eq_lem_22782 3 2 0)).1
      rw [show -4 * S.δ0 (algebraMap K F z) = -(4 * S.δ0 (algebraMap K F z)) by ring]
      exact artin_galois_lt_lem_238 S.polynomial_rings_lt_lem_158 h2 h_step_hyp_56488
  intro s k
  cases s
  · have hc : complex_analytic_eq_lem_4 a (algebraMap K F z) (2, false) = lin_indep_exists_lem (algebraMap K F z) 2 a := by
      simp [complex_analytic_eq_lem_4, fourCycleEndpoints]
    rw [hc]
    exact h_eq_hyp_322 k
  · have hc : complex_analytic_eq_lem_4 a (algebraMap K F z) (2, true) = core_arithmetic_prop_lem_170 (lin_indep_exists_lem (algebraMap K F z) 2 a) := by
      simp [complex_analytic_eq_lem_4, fourCycleEndpoints]
    rw [hc, artin_galois_eq_lem_1006]
    exact h_eq_hyp_322 (k + 2)

theorem artin_galois_lt_lem_638 {x Y e : Γ} (hx : x ≤ Y) (he : e < 1) (hY : Y ≠ 0) :
    x * e < Y := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; exact zero_lt_iff.mpr hY
  calc x * e < x * 1 := mul_lt_mul_of_pos_left he (zero_lt_iff.mpr h0)
    _ = x := mul_one x
    _ ≤ Y := hx

theorem artin_galois_lt_lem_872 {F : Type} [Field F] (w : Valuation F Γ) (B : F)
    (hB1 : w B = 1) (h : w (B - 1) < 1) (n : ℕ) : w (B ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show B ^ (n + 1) - 1 = B * (B ^ n - 1) + (B - 1) by ring]
    apply Valuation.map_add_lt _ _ h
    rw [map_mul, hB1, one_mul]
    exact ih

theorem artin_galois_lt_lem_614 {x y : Γ} (hx : x < 1) (hy : y ≤ 1) : x * y < 1 :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (by rwa [mul_one])

theorem artin_galois_eq_lem_7350 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    polynomial_rings_eq_lem D δ b 0 = 4 * (b 1 * (D (b 2) * δ (b 3) - δ (b 2) * D (b 3)) -
      D (b 1) * (b 2 * δ (b 3) - δ (b 2) * b 3) + δ (b 1) * (b 2 * D (b 3) - D (b 2) * b 3)) := by
  simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove]
  left
  ring


theorem artin_galois_prop_lem_1594 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (coeff_ne_zero_of_val_lem : ∀ i, b i ≠ 0) (hbe : b 0 ^ 8 ≠ b 1 ^ 8) (core_arithmetic_eq_lem_15176 : ∀ i, w (b i) = norm_le_lem w b)
    (hB : w (b 2 / b 3 - 1) < 1) (hep : tensor_liouville_eq_lem D w b ≠ 0) :
    w (coreArithmeticDef_576 D δ b + mvpoly_poly_coeff_ne_zero_lem D b 1 3 / (b 1 * b 3) * (polynomial_rings_eq_lem D δ b 0 / (b 1 * b 2 * b 3)) *
      (b 2 ^ 8 / (b 1 ^ 4 * b 3 ^ 4))) < tensor_liouville_eq_lem D w b ^ 2 := by
  have h1 := coeff_ne_zero_of_val_lem 1
  have h2' := coeff_ne_zero_of_val_lem 2
  have h3 := coeff_ne_zero_of_val_lem 3
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := fun h =>
    two_ne_zero (α := K) ((algebraMap K F).injective (by rw [map_ofNat, map_zero]; exact h))
  have h_step_hyp_49240 : artinGaloisDef_44 b = b 2 ^ 8 - b 3 ^ 8 := by unfold artinGaloisDef_44; linear_combination heq
  have hg : artinGaloisDef_44 b / b 3 ^ 8 = (b 2 / b 3) ^ 8 - 1 := by
    rw [div_pow, div_sub_one (pow_ne_zero _ h3), h_step_hyp_49240]
  have hgne : b 2 ^ 8 - b 3 ^ 8 ≠ 0 := by
    rw [← h_step_hyp_49240]; unfold artinGaloisDef_44; exact sub_ne_zero.mpr hbe
  have h_ne_zero_hyp_1766 : (b 2 / b 3) ^ 8 - 1 ≠ 0 := by
    rw [← hg, h_step_hyp_49240]; exact div_ne_zero hgne (pow_ne_zero _ h3)
  have key : coreArithmeticDef_576 D δ b + mvpoly_poly_coeff_ne_zero_lem D b 1 3 / (b 1 * b 3) * (polynomial_rings_eq_lem D δ b 0 / (b 1 * b 2 * b 3)) *
      (b 2 ^ 8 / (b 1 ^ 4 * b 3 ^ 4)) =
      (mvpoly_poly_coeff_ne_zero_lem D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 *
               (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
                 ((b 2 / b 3) ^ 4 - 1)) +
        (mvpoly_poly_coeff_ne_zero_lem D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 * ((b 2 / b 3) ^ 4 - 1) +
        (mvpoly_poly_coeff_ne_zero_lem D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 *
          (-(4 * (b 2 / b 3) ^ 8 *
            ((δ (b 2) - b 2 / b 3 * δ (b 3) - b 3 * δ (b 2 / b 3)) / b 2))) +
        mvpoly_poly_coeff_ne_zero_lem D b 1 3 / (b 1 * b 3) * (mvpoly_poly_coeff_ne_zero_lem D b 2 3 / (b 2 * b 3)) * (b 2 / b 3) ^ 8 /
            (b 1 / b 3) ^ 4 *
          (4 * ((δ (b 1) - b 1 / b 3 * δ (b 3) - b 3 * δ (b 1 / b 3)) / b 1)) := by
    rw [artin_galois_eq_lem_7350]
    unfold coreArithmeticDef_576 symbol lam
    rw [hg, h_step_hyp_49240]
    simp only [mvpoly_poly_coeff_ne_zero_lem, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow,
      Derivation.leibniz_div, smul_eq_mul, nsmul_eq_mul, sub_zero,
      show (8 : ℕ) - 1 = 7 from rfl, Nat.cast_ofNat]
    generalize δ ((b 2 / b 3) ^ 8 - 1) = dg
    generalize δ (b 2 / b 3) = h_le_hyp_2858
    generalize δ (b 1 / b 3) = polynomialRingsDef_188
    field_simp
    ring
  rw [key]
  have matrix_linear_exists_lem_1318 : norm_le_lem w b ≠ 0 := by rw [← core_arithmetic_eq_lem_15176 0]; simpa using coeff_ne_zero_of_val_lem 0
  have hh : w (b 1 / b 3) = 1 := by rw [map_div₀, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, div_self matrix_linear_exists_lem_1318]
  have h_step_hyp_31994 : w (b 2 / b 3) = 1 := by rw [map_div₀, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, div_self matrix_linear_exists_lem_1318]
  have matrix_linear_eq_lem_8968 : ∀ i j : Fin 4, w (mvpoly_poly_coeff_ne_zero_lem D b i j / (b i * b j)) ≤ tensor_liouville_eq_lem D w b := by
    intro i j
    rw [map_div₀, map_mul, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, ← pow_two, tensor_liouville_eq_lem, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
      (Finset.mem_univ (i, j))) le_rfl
  have hA := matrix_linear_eq_lem_8968 1 3
  have hC := matrix_linear_eq_lem_8968 2 3
  have complexAnalyticDef_38 : w (2 : F) < 1 := h2
  have complexAnalyticDef_66 : w (4 : F) < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact artin_galois_lt_lem_614 complexAnalyticDef_38 (le_of_lt complexAnalyticDef_38)
  have hmul : ∀ g h : F, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h
    have := hap.mul g h
    simpa using this
  have he : ∀ i : Fin 4, w ((δ (b i) - b i / b 3 * δ (b 3) - b 3 * δ (b i / b 3)) / b i) ≤ w 2 := by
    intro i
    have hm := hmul (b i / b 3) (b 3)
    rw [div_mul_cancel₀ _ h3, map_div₀, core_arithmetic_eq_lem_15176 i, core_arithmetic_eq_lem_15176 3, div_self matrix_linear_exists_lem_1318, one_mul] at hm
    rw [map_div₀, core_arithmetic_eq_lem_15176 i, div_eq_mul_inv]
    calc w (δ (b i) - b i / b 3 * δ (b 3) - b 3 * δ (b i / b 3)) * (norm_le_lem w b)⁻¹
        ≤ w 2 * norm_le_lem w b * (norm_le_lem w b)⁻¹ := mul_le_mul' hm le_rfl
      _ = w 2 := mul_inv_cancel_right₀ matrix_linear_exists_lem_1318 _
  have h_lt_hyp_2282 : tensor_liouville_eq_lem D w b ^ 2 ≠ 0 := pow_ne_zero 2 hep
  have hP1 : w ((mvpoly_poly_coeff_ne_zero_lem D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4) ≤ tensor_liouville_eq_lem D w b ^ 2 := by
    rw [map_div₀, map_pow, map_pow, hh, one_pow, div_one]
    exact pow_le_pow_left' hA 2
  have hP2 : w (mvpoly_poly_coeff_ne_zero_lem D b 1 3 / (b 1 * b 3) * (mvpoly_poly_coeff_ne_zero_lem D b 2 3 / (b 2 * b 3)) * (b 2 / b 3) ^ 8 /
      (b 1 / b 3) ^ 4) ≤ tensor_liouville_eq_lem D w b ^ 2 := by
    rw [map_div₀, map_mul, map_mul, map_pow, map_pow, hh, h_step_hyp_31994, one_pow, one_pow, div_one,
      mul_one, pow_two]
    exact mul_le_mul' hA hC
  have hR := (core_arithmetic_eq_lem_21646 K F w δ h2 hap).2 (b 2 / b 3) hB
  have hR1 : w (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
      ((b 2 / b 3) ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt complexAnalyticDef_66 ?_))
    · rw [map_mul]
      refine artin_galois_lt_lem_614 complexAnalyticDef_38 (le_trans (Valuation.map_sub _ _ _) ?_)
      rw [map_pow, h_step_hyp_31994, one_pow, map_one, max_self]
    · exact artin_galois_lt_lem_872 w _ h_step_hyp_31994 hB 8
  have h_le_hyp_13352 : w (-(4 * (b 2 / b 3) ^ 8 *
      ((δ (b 2) - b 2 / b 3 * δ (b 3) - b 3 * δ (b 2 / b 3)) / b 2))) < 1 := by
    rw [Valuation.map_neg, map_mul, map_mul, map_pow, h_step_hyp_31994, one_pow, mul_one]
    exact artin_galois_lt_lem_614 complexAnalyticDef_66 (le_trans (he 2) (le_of_lt complexAnalyticDef_38))
  have h_le_hyp_14684 : w (4 * ((δ (b 1) - b 1 / b 3 * δ (b 3) - b 3 * δ (b 1 / b 3)) / b 1)) < 1 := by
    rw [map_mul]
    exact artin_galois_lt_lem_614 complexAnalyticDef_66 (le_trans (he 1) (le_of_lt complexAnalyticDef_38))
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_
  · rw [map_mul]; exact artin_galois_lt_lem_638 hP1 hR1 h_lt_hyp_2282
  · rw [map_mul]
    exact artin_galois_lt_lem_638 hP1 (artin_galois_lt_lem_872 w _ h_step_hyp_31994 hB 4) h_lt_hyp_2282
  · rw [map_mul]; exact artin_galois_lt_lem_638 hP1 h_le_hyp_13352 h_lt_hyp_2282
  · rw [map_mul]; exact artin_galois_lt_lem_638 hP2 h_le_hyp_14684 h_lt_hyp_2282

theorem artin_galois_le_lem_580 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (hn : norm_le_lem v b ≠ 0)
    (i j : Fin 4) : v (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ tensor_liouville_eq_lem D v b * norm_le_lem v b ^ 2 := by
  rw [tensor_liouville_eq_lem, div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) (Finset.mem_univ (i, j))

theorem artin_galois_eq_lem_6074 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (k : Fin 4) :
    mvpolyPolyMvpolyDef D b (δ ∘ b) k - mvpolyPolyMvpolyDef D b (δ' ∘ b) k =
      (δ (b (k.succAbove 0)) - δ' (b (k.succAbove 0)) - φ * D (b (k.succAbove 0))) *
          mvpoly_poly_coeff_ne_zero_lem D b (k.succAbove 1) (k.succAbove 2) -
        (δ (b (k.succAbove 1)) - δ' (b (k.succAbove 1)) - φ * D (b (k.succAbove 1))) *
          mvpoly_poly_coeff_ne_zero_lem D b (k.succAbove 0) (k.succAbove 2) +
        (δ (b (k.succAbove 2)) - δ' (b (k.succAbove 2)) - φ * D (b (k.succAbove 2))) *
          mvpoly_poly_coeff_ne_zero_lem D b (k.succAbove 0) (k.succAbove 1) := by
  simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, mvpoly_poly_coeff_ne_zero_lem]
  ring

theorem artin_galois_eq_lem_9632 {F : Type} [Field F] (B l mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_3516 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_1694 y2 φ derivSumDef_2 h_diff_on_diff_hyp_44 : F)
    (hB : B ≠ 0) (h1 : mvpoly_poly_eq_lem_1986 ≠ 0) (h3 : polynomial_rings_eq_lem_3516 ≠ 0) (h2 : (2 : F) ≠ 0) :
    B * l * ((x1 * h_diff_on_diff_hyp_44 - core_arithmetic_le_lem_1694 * derivSumDef_2) / (B / polynomial_rings_eq_lem_3516 ^ 8 * (mvpoly_poly_eq_lem_1986 / polynomial_rings_eq_lem_3516))) / (2 * mvpoly_poly_eq_lem_1986 ^ 4 * polynomial_rings_eq_lem_3516 ^ 4) -
      B * l * ((core_arithmetic_le_lem_5742 * h_diff_on_diff_hyp_44 - y2 * derivSumDef_2) / (B / polynomial_rings_eq_lem_3516 ^ 8 * (mvpoly_poly_eq_lem_1986 / polynomial_rings_eq_lem_3516))) / (2 * mvpoly_poly_eq_lem_1986 ^ 4 * polynomial_rings_eq_lem_3516 ^ 4) =
      l * ((x1 - core_arithmetic_le_lem_5742 - φ * derivSumDef_2) * h_diff_on_diff_hyp_44 - (core_arithmetic_le_lem_1694 - y2 - φ * h_diff_on_diff_hyp_44) * derivSumDef_2) * polynomial_rings_eq_lem_3516 ^ 5 / (2 * mvpoly_poly_eq_lem_1986 ^ 5) := by
  field_simp
  ring

theorem artin_galois_eq_lem_4886 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    D (b 1 / b 3) = mvpoly_poly_coeff_ne_zero_lem D b 3 1 / b 3 ^ 2 := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul, mvpoly_poly_coeff_ne_zero_lem]
  field_simp

theorem artin_galois_eq_lem_168 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    D (artinGaloisDef_44 b / b 3 ^ 8) = 8 * (b 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 3 0 - b 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 3 1) / b 3 ^ 9 := by
  rw [Derivation.leibniz_div]
  simp [artinGaloisDef_44, Derivation.leibniz_pow, mvpoly_poly_coeff_ne_zero_lem]
  field_simp
  ring

theorem artin_galois_lt_lem_816 {F : Type} [Field F] (v : Valuation F Γ) (h_le_hyp_10430 coreArithmeticDef_776 derivSumDef_2 h_diff_on_diff_hyp_44 : F)
    (t e matrix_linear_eq_lem_11610 mvpolyPolyDef_250 : Γ) (ht : 0 < t) (he : 0 < e) (hG : v h_le_hyp_10430 ≤ t * mvpolyPolyDef_250) (hH : v coreArithmeticDef_776 ≤ t)
    (h_le_hyp_11054 : v h_diff_on_diff_hyp_44 ≤ e) (h_le_hyp_6002 : v derivSumDef_2 ≤ matrix_linear_eq_lem_11610 * e) (h_le_hyp_13138 : mvpolyPolyDef_250 < 1) (h_le_hyp_5636 : matrix_linear_eq_lem_11610 < 1) :
    v (h_le_hyp_10430 * h_diff_on_diff_hyp_44 - coreArithmeticDef_776 * derivSumDef_2) < t * e := by
  have hte : 0 < t * e := mul_pos ht he
  apply lt_of_le_of_lt (Valuation.map_sub _ _ _)
  rw [map_mul, map_mul]
  apply max_lt
  · calc v h_le_hyp_10430 * v h_diff_on_diff_hyp_44 ≤ t * mvpolyPolyDef_250 * e := mul_le_mul' hG h_le_hyp_11054
      _ = mvpolyPolyDef_250 * (t * e) := by rw [mul_comm t mvpolyPolyDef_250, mul_assoc]
      _ < t * e := mul_lt_of_lt_one_left hte h_le_hyp_13138
  · calc v coreArithmeticDef_776 * v derivSumDef_2 ≤ t * (matrix_linear_eq_lem_11610 * e) := mul_le_mul' hH h_le_hyp_6002
      _ = matrix_linear_eq_lem_11610 * (t * e) := by rw [mul_left_comm]
      _ < t * e := mul_lt_of_lt_one_left hte h_le_hyp_5636

theorem artin_galois_lt_lem_668 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (b : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, b i ≠ 0)
    (core_arithmetic_eq_lem_15176 : ∀ i, S.polynomial_rings_lt_lem_158 (b i) = norm_le_lem S.polynomial_rings_lt_lem_158 b) (hep : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b ≠ 0) (hnb : absDef S.polynomial_rings_lt_lem_158 b < 1) :
    (∀ k, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D (S.δ d) b k - polynomial_rings_eq_lem D S.δ0 b k) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b * norm_le_lem S.polynomial_rings_lt_lem_158 b ^ 3) ∧
    S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D (S.δ d) b - coreArithmeticDef_576 D S.δ0 b) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b ^ 2 := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hE : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := fun g => by
    have := hφ g
    rwa [Nat.cast_ofNat] at this
  have h2 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by simpa using S.small
  have hn : norm_le_lem S.polynomial_rings_lt_lem_158 b ≠ 0 := by rw [← core_arithmetic_eq_lem_15176 0]; simpa using coeff_ne_zero_of_val_lem 0
  have hnpos : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 b := zero_lt_iff.mpr hn
  have h_lt_hyp_1262 : 0 < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b := zero_lt_iff.mpr hep
  have matrix_linear_eq_lem_8968 := artin_galois_le_lem_580 D S.polynomial_rings_lt_lem_158 b hn
  constructor
  · intro k
    have e : polynomial_rings_eq_lem D (S.δ d) b k - polynomial_rings_eq_lem D S.δ0 b k =
        4 * (mvpolyPolyMvpolyDef D b (S.δ d ∘ b) k - mvpolyPolyMvpolyDef D b (S.δ0 ∘ b) k) := by
      simp only [polynomial_rings_eq_lem]; ring
    rw [e, artin_galois_eq_lem_6074 D (S.δ d) S.δ0 φ b k, map_mul]
    have hM : ∀ i j l : Fin 4, S.polynomial_rings_lt_lem_158 ((S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) * mvpoly_poly_coeff_ne_zero_lem D b j l) ≤
        S.polynomial_rings_lt_lem_158 2 * norm_le_lem S.polynomial_rings_lt_lem_158 b * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b * norm_le_lem S.polynomial_rings_lt_lem_158 b ^ 2) := by
      intro i j l
      rw [map_mul]
      exact mul_le_mul' (by rw [← core_arithmetic_eq_lem_15176 i]; exact hE _) (matrix_linear_eq_lem_8968 j l)
    have h4 : S.polynomial_rings_lt_lem_158 (4 : F) = S.polynomial_rings_lt_lem_158 2 ^ 2 := by rw [← map_pow]; norm_num
    rw [h4]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (hM _ _ _) (hM _ _ _)) (hM _ _ _))) ?_
    have e2 : S.polynomial_rings_lt_lem_158 2 ^ 2 * (S.polynomial_rings_lt_lem_158 2 * norm_le_lem S.polynomial_rings_lt_lem_158 b * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b * norm_le_lem S.polynomial_rings_lt_lem_158 b ^ 2)) =
        S.polynomial_rings_lt_lem_158 2 ^ 3 * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b * norm_le_lem S.polynomial_rings_lt_lem_158 b ^ 3) := by
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [e2]
    exact mul_lt_of_lt_one_left (mul_pos h_lt_hyp_1262 (pow_pos hnpos 3))
      (pow_lt_one₀ zero_le h2 (by norm_num))
  · by_cases h_le_hyp_11598 : (2 : F) = 0
    · have z : coreArithmeticDef_576 D (S.δ d) b = 0 ∧ coreArithmeticDef_576 D S.δ0 b = 0 := by simp [coreArithmeticDef_576, h_le_hyp_11598]
      rw [z.1, z.2, sub_zero, map_zero]
      exact pow_pos h_lt_hyp_1262 2
    by_cases polynomial_rings_eq_lem_496 : artinGaloisDef_44 b = 0
    · have z : coreArithmeticDef_576 D (S.δ d) b = 0 ∧ coreArithmeticDef_576 D S.δ0 b = 0 := by simp [coreArithmeticDef_576, polynomial_rings_eq_lem_496]
      rw [z.1, z.2, sub_zero, map_zero]
      exact pow_pos h_lt_hyp_1262 2
    have h1 := coeff_ne_zero_of_val_lem 1
    have h3 := coeff_ne_zero_of_val_lem 3
    have key : coreArithmeticDef_576 D (S.δ d) b - coreArithmeticDef_576 D S.δ0 b = _ :=
      artin_galois_eq_lem_9632 (artinGaloisDef_44 b) (lam D b) (b 1) (b 3) (S.δ d (artinGaloisDef_44 b / b 3 ^ 8))
        (S.δ0 (artinGaloisDef_44 b / b 3 ^ 8)) (S.δ d (b 1 / b 3)) (S.δ0 (b 1 / b 3)) φ
        (D (artinGaloisDef_44 b / b 3 ^ 8)) (D (b 1 / b 3)) polynomial_rings_eq_lem_496 h1 h3 h_le_hyp_11598
    rw [key, map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, core_arithmetic_eq_lem_15176 1, core_arithmetic_eq_lem_15176 3,
      mul_div_mul_right _ _ (pow_ne_zero 5 hn)]
    have h_lt_hyp_884 : 0 < S.polynomial_rings_lt_lem_158 (2 : F) := zero_lt_iff.mpr (by simpa using h_le_hyp_11598)
    rw [div_lt_iff₀ h_lt_hyp_884]
    have val_fld_4140 : S.polynomial_rings_lt_lem_158 (lam D b) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b := by
      rw [lam, map_div₀, map_mul, core_arithmetic_eq_lem_15176 1, core_arithmetic_eq_lem_15176 3, div_le_iff₀ (mul_pos hnpos hnpos), ← sq]
      exact matrix_linear_eq_lem_8968 3 1
    have hH : S.polynomial_rings_lt_lem_158 (b 1 / b 3) = 1 := by
      rw [map_div₀, core_arithmetic_eq_lem_15176 1, core_arithmetic_eq_lem_15176 3, div_self hn]
    have hG : S.polynomial_rings_lt_lem_158 (artinGaloisDef_44 b / b 3 ^ 8) = absDef S.polynomial_rings_lt_lem_158 b := by
      rw [map_div₀, map_pow, core_arithmetic_eq_lem_15176 3, absDef]
    have h_le_hyp_11054 : S.polynomial_rings_lt_lem_158 (D (b 1 / b 3)) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b := by
      rw [artin_galois_eq_lem_4886 D b h3, map_div₀, map_pow, core_arithmetic_eq_lem_15176 3,
        div_le_iff₀ (pow_pos hnpos 2)]
      exact matrix_linear_eq_lem_8968 3 1
    have h_dvd_hyp_98 : S.polynomial_rings_lt_lem_158 (8 : F) = S.polynomial_rings_lt_lem_158 2 ^ 3 := by rw [← map_pow]; norm_num
    have h_le_hyp_6002 : S.polynomial_rings_lt_lem_158 (D (artinGaloisDef_44 b / b 3 ^ 8)) ≤ S.polynomial_rings_lt_lem_158 2 ^ 3 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b := by
      rw [artin_galois_eq_lem_168 D b h3, map_div₀, map_mul, h_dvd_hyp_98, map_pow, core_arithmetic_eq_lem_15176 3, mul_div_assoc]
      refine mul_le_mul' le_rfl ?_
      rw [div_le_iff₀ (pow_pos hnpos 9)]
      have hq : ∀ i j, S.polynomial_rings_lt_lem_158 (b i ^ 7 * mvpoly_poly_coeff_ne_zero_lem D b 3 j) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b * norm_le_lem S.polynomial_rings_lt_lem_158 b ^ 9 := by
        intro i j
        rw [map_mul, map_pow, core_arithmetic_eq_lem_15176 i]
        calc norm_le_lem S.polynomial_rings_lt_lem_158 b ^ 7 * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 3 j) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 b ^ 7 * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b * norm_le_lem S.polynomial_rings_lt_lem_158 b ^ 2) :=
              mul_le_mul' le_rfl (matrix_linear_eq_lem_8968 3 j)
          _ = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b * norm_le_lem S.polynomial_rings_lt_lem_158 b ^ 9 := by
              rw [mul_left_comm, ← pow_add]
      exact Valuation.map_sub_le _ (hq 0 0) (hq 1 1)
    have hY := artin_galois_lt_lem_816 S.polynomial_rings_lt_lem_158
      (S.δ d (artinGaloisDef_44 b / b 3 ^ 8) - S.δ0 (artinGaloisDef_44 b / b 3 ^ 8) - φ * D (artinGaloisDef_44 b / b 3 ^ 8))
      (S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3))
      (D (artinGaloisDef_44 b / b 3 ^ 8)) (D (b 1 / b 3)) (S.polynomial_rings_lt_lem_158 2) (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) (S.polynomial_rings_lt_lem_158 2 ^ 3)
      (absDef S.polynomial_rings_lt_lem_158 b) h_lt_hyp_884 h_lt_hyp_1262 (by rw [← hG]; exact hE _)
      (by have := hE (b 1 / b 3); rwa [hH, mul_one] at this)
      h_le_hyp_11054 h_le_hyp_6002 hnb (pow_lt_one₀ zero_le h2 (by norm_num))
    calc S.polynomial_rings_lt_lem_158 (lam D b) * S.polynomial_rings_lt_lem_158 _ ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b * S.polynomial_rings_lt_lem_158 _ := mul_le_mul' val_fld_4140 le_rfl
      _ < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b * (S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b) := mul_lt_mul_of_pos_left hY h_lt_hyp_1262
      _ = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 b ^ 2 * S.polynomial_rings_lt_lem_158 2 := by rw [sq]; ac_rfl

theorem artin_galois_lt_lem_482 {x y c : Γ} (hc : c ≠ 0) (h : x < y * c) : x / c < y :=
  (div_lt_iff₀ (zero_lt_iff.mpr hc)).mpr h

theorem artin_galois_ne_zero_lem_602 {x y c : Γ} (h : c * x < c * y) : x < y := by
  refine lt_of_not_ge fun h' => absurd h (not_lt.mpr ?_)
  exact mul_le_mul' le_rfl h'

theorem artin_galois_prop_lem_2720 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (n e : Γ)
    (hn : n ≠ 0) (core_arithmetic_eq_lem_15176 : ∀ i, w (b i) = n) (hbe : w (artinGaloisDef_44 b) < n ^ 8)
    (matrix_linear_le_lem_662 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) < e * n ^ 2) (h23 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) < e * n ^ 2)
    (hm : ∀ k, w (polynomial_rings_eq_lem D δ b k) < e * n ^ 3) (hep : tensor_liouville_eq_lem D w b = e) : CombinatoricsGraphNs72 D w δ b := by
  have hA : norm_le_lem w b = n := artin_galois_eq_lem_330 w b n core_arithmetic_eq_lem_15176
  have hA' : norm_le_lem w (core_arithmetic_prop_lem_170 b) = n :=
    artin_galois_eq_lem_330 w _ n (fun i => by fin_cases i <;> simp [core_arithmetic_prop_lem_170, core_arithmetic_eq_lem_15176])
  have hem : IsCoreArithmeticEqPred w b = 1 := by
    unfold IsCoreArithmeticEqPred; rw [core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, hA, max_self, div_self hn]
  have h_step_hyp_8160 : IsCoreArithmeticEqPred w (core_arithmetic_prop_lem_170 b) = 1 := by
    unfold IsCoreArithmeticEqPred; rw [hA']; simp [core_arithmetic_prop_lem_170, core_arithmetic_eq_lem_15176, div_self hn]
  unfold CombinatoricsGraphNs72
  rw [if_neg (by rw [hem]; exact lt_irrefl _)]
  refine ⟨h_step_hyp_8160, ?_, ?_, ?_⟩
  · unfold absDef; rw [hA]
    exact artin_galois_lt_lem_482 (pow_ne_zero _ hn) (by rwa [one_mul])
  · unfold polynomial_rings_eq_lem_2; rw [hA, hep]
    exact artin_galois_lt_lem_482 (pow_ne_zero _ hn) (max_lt matrix_linear_le_lem_662 h23)
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (mvpolyPolySumDef_62 D w δ b)
    rw [hep]; unfold matrix_linear_ne_zero_lem_760; rw [hk]; unfold mvpolyPolySumDef_62; rw [hA]
    exact artin_galois_lt_lem_482 (pow_ne_zero _ hn) (hm k)


theorem artin_galois_prop_lem_2870 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a) (hC : ∀ d q, ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (hN : S.polynomial_rings_lt_lem_158 ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) * (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) k - polynomial_rings_eq_lem D S.δ0 a 0) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3)
    (hM2 : ∀ s k, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) k - (polynomial_rings_eq_lem D S.δ0 a 0 + a 0 ^ 3 * (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)))) <
      tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3) :
    S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ S.polynomial_rings_lt_lem_158 ((mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) - (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
  have coeff_ne_zero_of_val_lem := hs.ne
  have core_arithmetic_eq_lem_15176 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.polynomial_rings_lt_lem_158 (a i))
    have hk' : norm_le_lem S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  set n := norm_le_lem S.polynomial_rings_lt_lem_158 a with h_step_hyp_57984
  set e := tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a with h_step_hyp_55846
  set ζ := algebraMap K F z with h_step_hyp_23196
  have hn : n ≠ 0 := by rw [← core_arithmetic_eq_lem_15176 0]; exact (Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem 0)
  have hnp : ∀ k : ℕ, 0 < n ^ k := fun k => zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hzu : S.polynomial_rings_lt_lem_158 ζ = 1 := artin_galois_eq_lem_4828 _ z hz
  have h_step_hyp_21540 : D ζ = 0 := D.map_algebraMap z
  have h_le_hyp_11242 : ζ ^ 8 = -1 := by rw [h_step_hyp_23196, ← map_pow, hz, map_neg, map_one]
  have h2 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by simpa using S.small
  have h_dvd_hyp_98 : (8 : F) ≠ 0 := by
    have : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at this
  set l : Fin 4 → F := fun i => D (a i) / a i with h_step_hyp_6946
  have matrix_linear_eq_lem_8968 : ∀ i j, mvpoly_poly_coeff_ne_zero_lem D a i j = (l j - l i) * (a i * a j) := by
    intro i j; simp only [h_step_hyp_6946, mvpoly_poly_coeff_ne_zero_lem]; field_simp [coeff_ne_zero_of_val_lem i, coeff_ne_zero_of_val_lem j]
  have hX : ∀ i j, mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) = l j - l i := by
    intro i j; rw [matrix_linear_eq_lem_8968, mul_div_cancel_right₀ _ (mul_ne_zero (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j))]
  have h_step_hyp_9690 : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j) = S.polynomial_rings_lt_lem_158 (l j - l i) * n ^ 2 := by
    intro i j; rw [matrix_linear_eq_lem_8968, map_mul, map_mul, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, ← pow_two]
  have hle : ∀ i j, S.polynomial_rings_lt_lem_158 (l j - l i) ≤ e := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (i, j))
    have h' : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j) / n ^ 2 ≤ e := by
      rw [h_step_hyp_55846, tensor_liouville_eq_lem]; exact (div_le_div_iff_of_pos_right (hnp 2)).mpr h
    rw [h_step_hyp_9690, mul_div_cancel_right₀ _ (pow_ne_zero _ hn)] at h'
    exact h'
  have hu : ∀ i, S.polynomial_rings_lt_lem_158 (a i ^ 8) = n ^ 8 := fun i => by rw [map_pow, core_arithmetic_eq_lem_15176]
  have hdiff : ∀ i j, S.polynomial_rings_lt_lem_158 (a i ^ 8 - a j ^ 8) < n ^ 8 := by
    intro i j
    rw [← geom_sum₂_mul, map_mul]
    have hg : S.polynomial_rings_lt_lem_158 (∑ k ∈ Finset.range 8, a i ^ k * a j ^ (8 - 1 - k)) ≤ n ^ 7 := by
      apply Valuation.map_sum_le
      intro k hk
      rw [Finset.mem_range] at hk
      rw [map_mul, map_pow, map_pow, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, ← pow_add, show k + (8 - 1 - k) = 7 by omega]
    calc _ ≤ n ^ 7 * S.polynomial_rings_lt_lem_158 (a i - a j) := mul_le_mul' hg le_rfl
      _ < n ^ 7 * n := mul_lt_mul_of_pos_left (hO i j) (hnp 7)
      _ = n ^ 8 := by rw [← pow_succ]
  have hsum : ∀ i j, S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) < n ^ 8 := by
    intro i j
    rw [show a i ^ 8 + a j ^ 8 = 2 * a i ^ 8 - (a i ^ 8 - a j ^ 8) by ring]
    refine Valuation.map_sub_lt _ ?_ (hdiff i j)
    rw [map_mul, hu]
    calc S.polynomial_rings_lt_lem_158 2 * n ^ 8 < 1 * n ^ 8 := mul_lt_mul_of_pos_right h2 (hnp 8)
      _ = n ^ 8 := one_mul _
  have hd : a 0 ^ 8 * l 0 + a 3 ^ 8 * l 3 = a 1 ^ 8 * l 1 + a 2 ^ 8 * l 2 := by
    have h := congrArg D hs.eq
    simp [Derivation.leibniz_pow] at h
    have hl' : ∀ i, a i ^ 8 * l i = a i ^ 7 * D (a i) := by
      intro i; simp only [h_step_hyp_6946]; field_simp [coeff_ne_zero_of_val_lem i]
    rw [hl', hl', hl', hl']
    apply mul_left_cancel₀ h_dvd_hyp_98
    linear_combination h
  have ArtinGaloisNs1956 : a 0 ^ 8 * (l 1 - l 0) =
      a 2 ^ 8 * (l 3 - l 2) - (a 0 ^ 8 - a 1 ^ 8) * (l 3 - l 1) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have ArtinGaloisNs2232 : a 0 ^ 8 * (l 2 - l 0) =
      a 1 ^ 8 * (l 3 - l 1) - (a 0 ^ 8 - a 2 ^ 8) * (l 3 - l 2) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have ArtinGaloisNs1226 : a 0 ^ 8 * (l 3 - l 0) =
      a 2 ^ 8 * (l 1 - l 2) + (a 1 ^ 8 + a 2 ^ 8) * (l 3 - l 1) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have hcan : ∀ x : F, S.polynomial_rings_lt_lem_158 (a 0 ^ 8 * x) < n ^ 8 * e → S.polynomial_rings_lt_lem_158 x < e := by
    intro x h; rw [map_mul, hu] at h; exact artin_galois_ne_zero_lem_602 h
  rw [hX, hX] at hN ⊢
  rw [show l 3 - l 1 - (l 3 - l 2) = l 2 - l 1 by ring]
  simp only [hX] at hM2
  have hmi : ∀ x : F, S.polynomial_rings_lt_lem_158 (x / a 0 ^ 3) < e → S.polynomial_rings_lt_lem_158 x < e * n ^ 3 := by
    intro x h
    rw [show x = x / a 0 ^ 3 * a 0 ^ 3 by field_simp [coeff_ne_zero_of_val_lem 0], map_mul, map_pow, core_arithmetic_eq_lem_15176]
    exact mul_lt_mul_of_pos_right h (hnp 3)
  have h_step_hyp_31652 : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) < e →
      ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (complex_analytic_eq_lem_4 a ζ q) k) < e * n ^ 3 := by
    intro h_eq_hyp_2344 q hq k
    rw [show polynomial_rings_eq_lem D S.δ0 (complex_analytic_eq_lem_4 a ζ q) k =
      (polynomial_rings_eq_lem D S.δ0 (complex_analytic_eq_lem_4 a ζ q) k - polynomial_rings_eq_lem D S.δ0 a 0) + polynomial_rings_eq_lem D S.δ0 a 0 by ring]
    exact Valuation.map_add_lt _ (hM q hq k) (hmi _ h_eq_hyp_2344)
  have h_step_hyp_1592 : S.polynomial_rings_lt_lem_158 ((l 3 - l 1) * (l 3 - l 2)) < e ^ 2 →
      S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) < e := by
    intro hAC
    have h1 : S.polynomial_rings_lt_lem_158 ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) ^ 2) < e ^ 2 := by
      rw [show (polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) ^ 2 = ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) ^ 2 +
        (l 3 - l 1) * (l 3 - l 2)) - (l 3 - l 1) * (l 3 - l 2) by ring]
      exact Valuation.map_sub_lt _ hN hAC
    rw [map_pow] at h1
    exact lt_of_not_ge fun h => absurd h1 (not_lt.mpr (pow_le_pow_left' h 2))
  have hc0 : complex_analytic_eq_lem_4 a ζ (0, false) = a := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
  have hc1 : complex_analytic_eq_lem_4 a ζ (1, false) = ![a 0, a 2, a 1, a 3] := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
  have norm_le_lem_26 : complex_analytic_eq_lem_4 a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
  refine ⟨le_antisymm (hle 1 3) (not_lt.mp fun hA => ?_),
    le_antisymm (hle 2 3) (not_lt.mp fun hC => ?_),
    le_antisymm (hle 1 2) (not_lt.mp fun hAC => ?_)⟩
  ·
    have h_eq_hyp_1584 : 0 < e := lt_of_le_of_lt zero_le hA
    have hm := h_step_hyp_31652 (h_step_hyp_1592 (by
      rw [map_mul, pow_two]
      calc _ ≤ S.polynomial_rings_lt_lem_158 (l 3 - l 1) * e := mul_le_mul' le_rfl (hle 2 3)
        _ < e * e := mul_lt_mul_of_pos_right hA h_eq_hyp_1584))
    have h_step_hyp_39520 : S.polynomial_rings_lt_lem_158 (l 2 - l 0) < e := by
      apply hcan; rw [ArtinGaloisNs2232]
      refine Valuation.map_sub_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left hA (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.polynomial_rings_lt_lem_158 (a 0 ^ 8 - a 2 ^ 8) * e := mul_le_mul' le_rfl (hle 2 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hdiff 0 2) h_eq_hyp_1584
    refine ho.1 ⟨(1, false), artin_galois_prop_lem_2720 D S.polynomial_rings_lt_lem_158 S.δ0 _ n e hn ?_ ?_ ?_ ?_
      (hm (1, false) (by decide)) (artin_galois_eq_lem_9020 D S.polynomial_rings_lt_lem_158 a z hzu (1, false)).2⟩
    · rw [hc1]; intro i; fin_cases i <;> simp [core_arithmetic_eq_lem_15176]
    · rw [hc1]; simpa [artinGaloisDef_44] using hdiff 0 2
    · rw [hc1, show mvpoly_poly_coeff_ne_zero_lem D ![a 0, a 2, a 1, a 3] 0 1 = mvpoly_poly_coeff_ne_zero_lem D a 0 2 by simp [mvpoly_poly_coeff_ne_zero_lem], h_step_hyp_9690]
      exact mul_lt_mul_of_pos_right h_step_hyp_39520 (hnp 2)
    · rw [hc1, show mvpoly_poly_coeff_ne_zero_lem D ![a 0, a 2, a 1, a 3] 2 3 = mvpoly_poly_coeff_ne_zero_lem D a 1 3 by simp [mvpoly_poly_coeff_ne_zero_lem], h_step_hyp_9690]
      exact mul_lt_mul_of_pos_right hA (hnp 2)
  ·
    have h_eq_hyp_1584 : 0 < e := lt_of_le_of_lt zero_le hC
    have hm := h_step_hyp_31652 (h_step_hyp_1592 (by
      rw [map_mul, pow_two]
      calc _ ≤ e * S.polynomial_rings_lt_lem_158 (l 3 - l 2) := mul_le_mul' (hle 1 3) le_rfl
        _ < e * e := mul_lt_mul_of_pos_left hC h_eq_hyp_1584))
    have h_step_hyp_31846 : S.polynomial_rings_lt_lem_158 (l 1 - l 0) < e := by
      apply hcan; rw [ArtinGaloisNs1956]
      refine Valuation.map_sub_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left hC (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.polynomial_rings_lt_lem_158 (a 0 ^ 8 - a 1 ^ 8) * e := mul_le_mul' le_rfl (hle 1 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hdiff 0 1) h_eq_hyp_1584
    refine ho.1 ⟨(0, false), artin_galois_prop_lem_2720 D S.polynomial_rings_lt_lem_158 S.δ0 _ n e hn ?_ ?_ ?_ ?_
      (hm (0, false) (by decide)) (artin_galois_eq_lem_9020 D S.polynomial_rings_lt_lem_158 a z hzu (0, false)).2⟩
    · rw [hc0]; exact core_arithmetic_eq_lem_15176
    · rw [hc0]; simpa [artinGaloisDef_44] using hdiff 0 1
    · rw [hc0, h_step_hyp_9690]; exact mul_lt_mul_of_pos_right h_step_hyp_31846 (hnp 2)
    · rw [hc0, h_step_hyp_9690]; exact mul_lt_mul_of_pos_right hC (hnp 2)
  ·
    have h_eq_hyp_1584 : 0 < e := lt_of_le_of_lt zero_le hAC
    have h21 : S.polynomial_rings_lt_lem_158 (l 1 - l 2) < e := by rw [Valuation.map_sub_swap]; exact hAC
    have h_step_hyp_47466 : S.polynomial_rings_lt_lem_158 (l 3 - l 0) < e := by
      apply hcan; rw [ArtinGaloisNs1226]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left h21 (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.polynomial_rings_lt_lem_158 (a 1 ^ 8 + a 2 ^ 8) * e := mul_le_mul' le_rfl (hle 1 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hsum 1 2) h_eq_hyp_1584
    set N := polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3 with h_step_hyp_12946
    set A := l 3 - l 1 with h_step_hyp_56000
    set C := l 3 - l 2 with h_step_hyp_20810
    have mvpoly_poly_tot_deg_le_lem_206 : S.polynomial_rings_lt_lem_158 ((N + A) * (N - A)) < e ^ 2 := by
      rw [show (N + A) * (N - A) = (N ^ 2 + A * C) - (A * (l 2 - l 1) + 2 * (A * C)) by
        rw [h_step_hyp_56000, h_step_hyp_20810]; ring]
      refine Valuation.map_sub_lt _ hN (Valuation.map_add_lt _ ?_ ?_)
      · rw [map_mul, pow_two]
        calc _ ≤ e * S.polynomial_rings_lt_lem_158 (l 2 - l 1) := mul_le_mul' (hle 1 3) le_rfl
          _ < e * e := mul_lt_mul_of_pos_left hAC h_eq_hyp_1584
      · rw [map_mul, map_mul, pow_two]
        calc _ ≤ S.polynomial_rings_lt_lem_158 2 * (e * e) := mul_le_mul' le_rfl (mul_le_mul' (hle 1 3) (hle 2 3))
          _ < 1 * (e * e) := mul_lt_mul_of_pos_right h2 (mul_pos h_eq_hyp_1584 h_eq_hyp_1584)
          _ = e * e := one_mul _
    have h_mem_hyp_2742 : S.polynomial_rings_lt_lem_158 (N + A) < e := by
      refine lt_of_not_ge fun IsSumExistsPred28 => ?_
      have h_step_hyp_25644 : S.polynomial_rings_lt_lem_158 (N - A - (N + A)) < S.polynomial_rings_lt_lem_158 (N + A) := by
        rw [show N - A - (N + A) = -(2 * A) by ring, Valuation.map_neg, map_mul]
        calc _ ≤ S.polynomial_rings_lt_lem_158 2 * e := mul_le_mul' le_rfl (hle 1 3)
          _ < 1 * e := mul_lt_mul_of_pos_right h2 h_eq_hyp_1584
          _ = e := one_mul _
          _ ≤ _ := IsSumExistsPred28
      rw [map_mul, Valuation.map_eq_of_sub_lt _ h_step_hyp_25644, ← pow_two] at mvpoly_poly_tot_deg_le_lem_206
      exact absurd mvpoly_poly_tot_deg_le_lem_206 (not_lt.mpr (pow_le_pow_left' IsSumExistsPred28 2))
    have hm0 : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 a 0 + a 0 ^ 3 * A) < e * n ^ 3 := by
      apply hmi
      rw [show (polynomial_rings_eq_lem D S.δ0 a 0 + a 0 ^ 3 * A) / a 0 ^ 3 = N + A by
        rw [h_step_hyp_12946]; field_simp [coeff_ne_zero_of_val_lem 0]]
      exact h_mem_hyp_2742
    refine ho.1 ⟨(2, false), artin_galois_prop_lem_2720 D S.polynomial_rings_lt_lem_158 S.δ0 _ n e hn ?_ ?_ ?_ ?_
      ?_ (artin_galois_eq_lem_9020 D S.polynomial_rings_lt_lem_158 a z hzu (2, false)).2⟩
    · rw [norm_le_lem_26]; intro i; fin_cases i <;> simp [core_arithmetic_eq_lem_15176, hzu]
    · rw [norm_le_lem_26]; simpa [artinGaloisDef_44, mul_pow, h_le_hyp_11242] using hsum 0 3
    · rw [norm_le_lem_26, show mvpoly_poly_coeff_ne_zero_lem D ![a 0, ζ * a 3, a 2, ζ * a 1] 0 1 = ζ * mvpoly_poly_coeff_ne_zero_lem D a 0 3 by
        simp [mvpoly_poly_coeff_ne_zero_lem, h_step_hyp_21540]; ring, map_mul, hzu, one_mul, h_step_hyp_9690]
      exact mul_lt_mul_of_pos_right h_step_hyp_47466 (hnp 2)
    · rw [norm_le_lem_26, show mvpoly_poly_coeff_ne_zero_lem D ![a 0, ζ * a 3, a 2, ζ * a 1] 2 3 = ζ * mvpoly_poly_coeff_ne_zero_lem D a 2 1 by
        simp [mvpoly_poly_coeff_ne_zero_lem, h_step_hyp_21540]; ring, map_mul, hzu, one_mul, h_step_hyp_9690]
      exact mul_lt_mul_of_pos_right h21 (hnp 2)
    · intro k
      rw [show polynomial_rings_eq_lem D S.δ0 (complex_analytic_eq_lem_4 a ζ (2, false)) k = (polynomial_rings_eq_lem D S.δ0 (complex_analytic_eq_lem_4 a ζ (2, false)) k -
        (polynomial_rings_eq_lem D S.δ0 a 0 + a 0 ^ 3 * A)) + (polynomial_rings_eq_lem D S.δ0 a 0 + a 0 ^ 3 * A) by ring]
      exact Valuation.map_add_lt _ (hM2 false k) hm0

theorem artin_galois_eq_lem_7240 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (hs : CoreArithmeticOneNs D a) :
    a 0 ^ 8 * (mvpoly_poly_coeff_ne_zero_lem D a 0 3 / (a 0 * a 3)) =
      a 1 ^ 8 * (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) + a 2 ^ 8 * (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)) := by
  have h_dvd_hyp_98 : (8 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (show (8 : K) ≠ 0 by norm_num)
    rwa [map_ofNat, map_zero] at this
  have e := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
  norm_num at e
  have e' : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ h_dvd_hyp_98
    linear_combination e
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  unfold mvpoly_poly_coeff_ne_zero_lem
  field_simp
  linear_combination D (a 3) * hs.eq - a 3 * e'

theorem artin_galois_prop_lem_2926 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a) (hC : ∀ d q, ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (hF : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ S.polynomial_rings_lt_lem_158 ((mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) - (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) :
    ∀ d, tensor_liouville_eq_lem D (S.w d) a = max (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3))) (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) := by
  intro d
  have hN : ∀ i, S.w d (a i) = norm_le_lem (S.w d) a := artin_galois_eq_lem_8840 S a hO d
  have val_fld_4070 : norm_le_lem (S.w d) a ≠ 0 := by rw [← hN 0]; simpa using hs.ne 0
  have h_le_hyp_6158 : 0 < norm_le_lem (S.w d) a ^ 8 := zero_lt_iff.mpr (pow_ne_zero 8 val_fld_4070)
  have hL : ∀ i, S.w d (mvpoly_poly_coeff_ne_zero_lem D a i 3 / (a i * a 3)) ≤
      max (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3))) (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) := by
    intro i
    fin_cases i
    · show S.w d (mvpoly_poly_coeff_ne_zero_lem D a 0 3 / (a 0 * a 3)) ≤ _
      have hr := congrArg (S.w d) (artin_galois_eq_lem_7240 D a hs)
      rw [map_mul, map_pow, hN] at hr
      apply le_of_mul_le_mul_left _ h_le_hyp_6158
      rw [hr, ← max_mul_mul_left]
      refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ ?_) <;>
        rw [map_mul, map_pow, hN]
    · exact le_max_left _ _
    · exact le_max_right _ _
    · have : mvpoly_poly_coeff_ne_zero_lem D a 3 3 = 0 := by unfold mvpoly_poly_coeff_ne_zero_lem; ring
      simp [this]
  have matrix_linear_eq_lem_8968 : ∀ i j, S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j) =
      S.w d (mvpoly_poly_coeff_ne_zero_lem D a i 3 / (a i * a 3) - mvpoly_poly_coeff_ne_zero_lem D a j 3 / (a j * a 3)) * norm_le_lem (S.w d) a ^ 2 := by
    intro i j
    have h3 := hs.ne 3
    have hi := hs.ne i
    have hj := hs.ne j
    have : mvpoly_poly_coeff_ne_zero_lem D a i j = (mvpoly_poly_coeff_ne_zero_lem D a i 3 / (a i * a 3) - mvpoly_poly_coeff_ne_zero_lem D a j 3 / (a j * a 3)) * (a i * a j) := by
      unfold mvpoly_poly_coeff_ne_zero_lem
      field_simp
      ring
    rw [this, map_mul, map_mul, hN, hN, sq]
  have h_step_hyp_36580 : mvpoly_poly_coeff_ne_zero_lem D a 3 3 / (a 3 * a 3) = 0 := by unfold mvpoly_poly_coeff_ne_zero_lem; simp
  unfold tensor_liouville_eq_lem
  have hsup : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) =
      max (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3))) (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) *
        norm_le_lem (S.w d) a ^ 2 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro q _
      rw [matrix_linear_eq_lem_8968]
      exact mul_le_mul_left (le_trans (Valuation.map_sub _ _ _) (max_le (hL _) (hL _))) _
    · rw [← max_mul_mul_right]
      apply max_le
      · have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
          (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
        rwa [matrix_linear_eq_lem_8968, h_step_hyp_36580, sub_zero] at this
      · have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
          (Finset.mem_univ ((2, 3) : Fin 4 × Fin 4))
        rwa [matrix_linear_eq_lem_8968, h_step_hyp_36580, sub_zero] at this
  rw [hsup, mul_div_cancel_right₀ _ (pow_ne_zero 2 val_fld_4070)]

theorem artin_galois_lt_lem_680 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)
    (core_arithmetic_eq_lem_15176 : ∀ i, v (a i) = norm_le_lem v a) (matrix_linear_le_lem_662 : v (a 0 - a 1) < norm_le_lem v a) : absDef v a < 1 := by
  have hpos : 0 < norm_le_lem v a := lt_of_le_of_lt zero_le matrix_linear_le_lem_662
  have e : artinGaloisDef_44 a = (a 0 - a 1) * ((a 0 + a 1) * (a 0 ^ 2 + a 1 ^ 2) * (a 0 ^ 4 + a 1 ^ 4)) := by
    unfold artinGaloisDef_44; ring
  have h1 : v (a 0 + a 1) ≤ norm_le_lem v a := v.map_add_le (le_of_eq (core_arithmetic_eq_lem_15176 0)) (le_of_eq (core_arithmetic_eq_lem_15176 1))
  have h2 : v (a 0 ^ 2 + a 1 ^ 2) ≤ norm_le_lem v a ^ 2 :=
    v.map_add_le (by rw [map_pow, core_arithmetic_eq_lem_15176]) (by rw [map_pow, core_arithmetic_eq_lem_15176])
  have h4 : v (a 0 ^ 4 + a 1 ^ 4) ≤ norm_le_lem v a ^ 4 :=
    v.map_add_le (by rw [map_pow, core_arithmetic_eq_lem_15176]) (by rw [map_pow, core_arithmetic_eq_lem_15176])
  have hr : v ((a 0 + a 1) * (a 0 ^ 2 + a 1 ^ 2) * (a 0 ^ 4 + a 1 ^ 4)) ≤ norm_le_lem v a ^ 7 := by
    rw [map_mul, map_mul]
    calc _ ≤ norm_le_lem v a * norm_le_lem v a ^ 2 * norm_le_lem v a ^ 4 := mul_le_mul' (mul_le_mul' h1 h2) h4
      _ = norm_le_lem v a ^ 7 := by rw [← pow_succ', ← pow_add]
  have hb : v (artinGaloisDef_44 a) < norm_le_lem v a ^ 8 := by
    rw [e, map_mul]
    calc _ ≤ v (a 0 - a 1) * norm_le_lem v a ^ 7 := mul_le_mul' le_rfl hr
      _ < norm_le_lem v a * norm_le_lem v a ^ 7 := mul_lt_mul_of_pos_right matrix_linear_le_lem_662 (pow_pos hpos 7)
      _ = norm_le_lem v a ^ 8 := (pow_succ' _ 7).symm
  unfold absDef
  exact (div_lt_one₀ (pow_pos hpos 8)).mpr hb

theorem artin_galois_le_lem_676 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (core_arithmetic_eq_lem_15176 : ∀ i, v (a i) = norm_le_lem v a)
    (i j : Fin 4) : v (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) ≤ tensor_liouville_eq_lem D v a := by
  rw [map_div₀, map_mul, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, ← pow_two, tensor_liouville_eq_lem, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
    (Finset.mem_univ (i, j))) _


theorem artin_galois_prop_lem_2826 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a) (hC : ∀ d q, ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) :
    ∀ d, (∀ q, ¬ CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) → S.w d ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) * ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) - (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)))) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 ∧ S.w d ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) * ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) - (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)))) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 := by
  intro d hR
  have h_mem_hyp_552 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.polynomial_rings_lt_lem_158 (a i))
    have hk' : norm_le_lem S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have htop := artin_galois_eq_lem_8840 S a hO d
  have hle : tensor_liouville_eq_lem D (S.w d) a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ matrix_linear_ne_zero_lem_760 D (S.w d) (S.δ d) a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
    have h1 := ht.1.2.2.2 d
    unfold IsCoreArithmeticExistsPred278 at h1
    rw [dif_neg (fun ⟨q, hq⟩ => hR q hq), dif_neg (fun ⟨q, hq⟩ => hC d q hq), hB] at h1
    have h2 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h1
    exact ⟨le_trans (le_max_left _ _) h2, le_trans (le_max_right _ _) h2⟩
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
  have hg0 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2 / (a q.1 * a q.2)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
    rw [map_div₀, map_mul, h_mem_hyp_552, h_mem_hyp_552, ← pow_two, tensor_liouville_eq_lem]
    exact congrArg (· / norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2) hq.symm
  have hY : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hnA : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 a := lt_of_le_of_lt zero_le (hO 0 0)
  have hnb := artin_galois_lt_lem_680 S.polynomial_rings_lt_lem_158 a h_mem_hyp_552 (hO 0 1)
  have hF := (artin_galois_lt_lem_668 S d a hs.ne h_mem_hyp_552 hY hnb).1 0
  have h_step_hyp_4904 : S.polynomial_rings_lt_lem_158 ((polynomial_rings_eq_lem D (S.δ d) a 0 - polynomial_rings_eq_lem D S.δ0 a 0) / a 0 ^ 3) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
    rw [map_div₀, map_pow, h_mem_hyp_552]
    exact (div_lt_iff₀ (pow_pos hnA 3)).mpr hF
  have hE : S.w d ((polynomial_rings_eq_lem D (S.δ d) a 0 - polynomial_rings_eq_lem D S.δ0 a 0) / a 0 ^ 3) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
    by_cases hz : (polynomial_rings_eq_lem D (S.δ d) a 0 - polynomial_rings_eq_lem D S.δ0 a 0) / a 0 ^ 3 = 0
    · rw [hz, map_zero]; exact zero_le
    apply le_of_lt
    apply artin_galois_ne_zero_lem_478 hY
    rw [S.size]
    apply artin_galois_lt_lem_610 (by simpa using hz) hY
      (by rw [← hg0, S.prop_fld_810, S.prop_fld_810]) h_step_hyp_4904
  have hm1 : S.w d (polynomial_rings_eq_lem D (S.δ d) a 0 / a 0 ^ 3) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
    refine le_trans ?_ hle.2
    rw [map_div₀, map_pow, htop]
    exact Finset.le_sup (f := mvpolyPolySumDef_62 D (S.w d) (S.δ d) a) (Finset.mem_univ 0)
  have hn : S.w d (polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
    have e : polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3 = polynomial_rings_eq_lem D (S.δ d) a 0 / a 0 ^ 3 -
        (polynomial_rings_eq_lem D (S.δ d) a 0 - polynomial_rings_eq_lem D S.δ0 a 0) / a 0 ^ 3 := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le hm1 hE)
  have hfin : ∀ y : F, S.w d y ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a →
      S.w d ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) * ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) - y)) ≤
        tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 := by
    intro y hy
    rw [map_mul, pow_two]
    exact mul_le_mul' hn (le_trans (Valuation.map_sub _ _ _) (max_le hn hy))
  exact ⟨hfin _ (le_trans (artin_galois_le_lem_676 D (S.w d) a htop 1 3) hle.1),
    hfin _ (le_trans (artin_galois_le_lem_676 D (S.w d) a htop 2 3) hle.1)⟩

theorem artin_galois_lt_lem_208 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (g h : F) (Y : Γ) (hY : S.polynomial_rings_lt_lem_158 h = Y)
    (hgh : S.polynomial_rings_lt_lem_158 g < Y) (d : S.Dir) : S.w d g < Y := by
  subst hY
  have hh : S.polynomial_rings_lt_lem_158 h ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hgh)
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr hh
  apply artin_galois_ne_zero_lem_478 hh
  rw [S.size]
  exact artin_galois_lt_lem_610 (by simpa using hg) hh (by rw [S.prop_fld_810, S.prop_fld_810]) hgh

theorem artin_galois_le_lem_1378 {F : Type} [Field F] (w : Valuation F Γ) (N P Q : F) (Y : Γ)
    (hPQ : w P < w Q) (h1 : w P * w Q ≤ Y) (h2 : w (Q * N) ≤ Y) (h3 : w (N ^ 2) ≤ Y) :
    w (N * (N - P)) ≤ Y ∧ w (N * (N - Q)) ≤ Y := by
  rw [map_mul] at h2
  rw [map_pow, sq] at h3
  constructor
  · rw [map_mul]
    refine le_trans (mul_le_mul_right (Valuation.map_sub w N P) _) ?_
    rw [mul_max]
    refine max_le h3 ?_
    rcases le_or_gt (w N) (w Q) with h | h
    · calc w N * w P ≤ w Q * w P := mul_le_mul_left h _
        _ = w P * w Q := mul_comm _ _
        _ ≤ Y := h1
    · exact le_trans (mul_le_mul_right (le_of_lt (lt_trans hPQ h)) _) h3
  · rw [map_mul]
    refine le_trans (mul_le_mul_right (Valuation.map_sub w N Q) _) ?_
    rw [mul_max]
    exact max_le h3 (by rw [mul_comm]; exact h2)

theorem artin_galois_eq_lem_8868 {K F : Type} [Field K] [Field F] [Algebra K F]
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ) (hz : v (algebraMap K F z) = 1)
    (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool) (k : Fin 4) :
    v (complex_analytic_eq_lem_4 a (algebraMap K F z) q k) = t := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, map_mul, hz, ht]

theorem artin_galois_exists_lem_486 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F)
    (q : Fin 3 × Bool) (hq : q.1 ≠ 2) (k : Fin 4) : ∃ j, complex_analytic_eq_lem_4 a ζ q k = a j := by
  obtain ⟨i, s⟩ := q
  fin_cases i
  · cases s <;> fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
  · cases s <;> fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
  · exact absurd rfl hq

theorem artin_galois_le_lem_3782 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ)
    (hz : v (algebraMap K F z) = 1) (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool)
    (hq : q.1 ≠ 2) :
    (v (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)) ≤ polynomial_rings_eq_lem_2 D v (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ∧
      (mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a (algebraMap K F z) q) 1 3 /
               (complex_analytic_eq_lem_4 a (algebraMap K F z) q 1 * complex_analytic_eq_lem_4 a (algebraMap K F z) q 3) =
               mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) ∨
        mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a (algebraMap K F z) q) 1 3 /
          (complex_analytic_eq_lem_4 a (algebraMap K F z) q 1 * complex_analytic_eq_lem_4 a (algebraMap K F z) q 3) =
          -(mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)))) ∨
    (v (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) ≤ polynomial_rings_eq_lem_2 D v (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ∧
      (mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a (algebraMap K F z) q) 1 3 /
               (complex_analytic_eq_lem_4 a (algebraMap K F z) q 1 * complex_analytic_eq_lem_4 a (algebraMap K F z) q 3) =
               mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3) ∨
        mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a (algebraMap K F z) q) 1 3 /
          (complex_analytic_eq_lem_4 a (algebraMap K F z) q 1 * complex_analytic_eq_lem_4 a (algebraMap K F z) q 3) =
          -(mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)))) := by
  have IsSumExistsPred28 := artin_galois_le_lem_1384 D v a z t hz ht q
  have e : ∀ i j, v (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) = v (mvpoly_poly_coeff_ne_zero_lem D a i j) / t ^ 2 := by
    intro i j; rw [map_div₀, map_mul, ht, ht, sq]
  obtain ⟨i, s⟩ := q
  fin_cases i
  · left
    refine ⟨by rw [e]; simpa using IsSumExistsPred28, ?_⟩
    cases s
    · left; simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, mvpoly_poly_coeff_ne_zero_lem]
    · right; simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, mvpoly_poly_coeff_ne_zero_lem]; ring
  · right
    refine ⟨by rw [e]; simpa using IsSumExistsPred28, ?_⟩
    cases s
    · left; simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, mvpoly_poly_coeff_ne_zero_lem]
    · right; simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, mvpoly_poly_coeff_ne_zero_lem]; ring
  · exact absurd rfl hq

theorem artin_galois_eq_lem_2022 {F : Type} [Field F] (la m m0 a0 c1 c2 matrix_linear_eq_lem_12938 : F) (ha0 : a0 ≠ 0)
    (h1 : c1 ≠ 0) (h2 : c2 ≠ 0) (h3 : matrix_linear_eq_lem_12938 ≠ 0) :
    la * (m / (c1 * c2 * matrix_linear_eq_lem_12938)) * (c2 ^ 8 / (c1 ^ 4 * matrix_linear_eq_lem_12938 ^ 4)) =
      la * ((c2 / c1) ^ 4 * (c2 / matrix_linear_eq_lem_12938) ^ 4 * (a0 / c1) * (a0 / c2) * (a0 / matrix_linear_eq_lem_12938)) * (m0 / a0 ^ 3) +
        la * ((c2 / c1) ^ 4 * (c2 / matrix_linear_eq_lem_12938) ^ 4 * (a0 / c1) * (a0 / c2) * (a0 / matrix_linear_eq_lem_12938)) *
          ((m - m0) / a0 ^ 3) := by
  field_simp
  ring

theorem artin_galois_prop_lem_2930 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a) (hC : ∀ d q, ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (hN : S.polynomial_rings_lt_lem_158 ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) * (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) k - polynomial_rings_eq_lem D S.δ0 a 0) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3)
    (hF : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ S.polynomial_rings_lt_lem_158 ((mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) - (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (hE : ∀ d, tensor_liouville_eq_lem D (S.w d) a = max (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3))) (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)))) :
    ∀ d (q : Fin 3 × Bool), q.1 ≠ 2 → CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) → S.w d ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) * ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) - (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)))) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 ∧ S.w d ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) * ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) - (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)))) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 := by
  intro d q hq hR
  have h_mem_hyp_552 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.polynomial_rings_lt_lem_158 (a i))
    have hk' : norm_le_lem S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have htd := artin_galois_eq_lem_8840 S a hO d
  have hu0 := artin_galois_eq_lem_4828 S.polynomial_rings_lt_lem_158 z hz
  have hud := artin_galois_eq_lem_4828 (S.w d) z hz
  have h2 : S.w d 2 < 1 := by
    by_cases h_le_hyp_11598 : S.w d (2 : F) = 0
    · rw [h_le_hyp_11598]; exact zero_lt_one
    have h0 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by simpa using S.small
    have h_ne_zero_hyp_740 : (2 : F) ≠ 0 := fun h => h_le_hyp_11598 (by rw [h, map_zero])
    apply artin_galois_ne_zero_lem_478 one_ne_zero
    rw [S.size]
    have := artin_galois_lt_lem_610 (γ := S.polynomial_rings_lt_lem_158 (2 : F)) (γ' := S.polynomial_rings_lt_lem_158 1) (by simpa using h_ne_zero_hyp_740)
      (by simp) (by rw [S.prop_fld_810, S.prop_fld_810]) (by simpa using h0)
    simpa using this
  have h_le_hyp_11598 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by simpa using S.small
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_hyp_27408 := h_card_hyp_78 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs q
  have sumDef_588 := artin_galois_le_lem_3782 D (S.w d) a z (norm_le_lem (S.w d) a) hud htd q hq
  have h_step_hyp_1538 := artin_galois_exists_lem_486 a (algebraMap K F z) q hq
  have hc0 := artin_galois_eq_lem_8868 S.polynomial_rings_lt_lem_158 a z (norm_le_lem S.polynomial_rings_lt_lem_158 a) hu0 h_mem_hyp_552 q
  have hcd := artin_galois_eq_lem_8868 (S.w d) a z (norm_le_lem (S.w d) a) hud htd q
  have h_eq_hyp_9592 := (artin_galois_eq_lem_9020 D (S.w d) a z hud q).2
  have h_lt_hyp_838 := (artin_galois_eq_lem_9020 D S.polynomial_rings_lt_lem_158 a z hu0 q).2
  have prop_fld_1538 := hM q hq 0
  have hxb := ht.1.2.2.2 d
  set ζ := algebraMap K F z with hζ
  set c := complex_analytic_eq_lem_4 a ζ q with h_le_hyp_2628
  set t0 := norm_le_lem S.polynomial_rings_lt_lem_158 a with matrix_linear_exists_lem_1318
  set t := norm_le_lem (S.w d) a with h_ne_hyp_304
  set e0 := tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a with he0
  set A := mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) with hA
  set C := mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3) with h_step_hyp_33144
  set N := polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3 with h_step_hyp_57466
  have mvpoly_poly_supp_mem_lem_114 : CoreArithmeticOneNs D c := h_step_hyp_27408.1
  have h_step_hyp_60284 : norm_le_lem S.polynomial_rings_lt_lem_158 c = t0 := artin_galois_eq_lem_330 _ _ _ hc0
  have h_step_hyp_22332 : norm_le_lem (S.w d) c = t := artin_galois_eq_lem_330 _ _ _ hcd
  have h_ne_zero_hyp_792 : t0 ≠ 0 := by rw [← h_mem_hyp_552 0]; simpa using hs.ne 0
  have h_ne_zero_hyp_414 : t ≠ 0 := by rw [← htd 0]; simpa using hs.ne 0
  have h_ne_zero_hyp_702 : e0 ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hzb : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) c ≤ (e0 ^ 2) ^ 2 := by
    rw [← pow_mul, ← hB, ← (h_step_hyp_27408.2 hR).1]; exact hxb
  have hR' := hR
  unfold CombinatoricsGraphNs72 at hR'
  rw [if_neg (hC d q)] at hR'
  obtain ⟨-, hnb, hnn, -⟩ := hR'
  have hem : IsCoreArithmeticEqPred (S.w d) c = 1 := by
    unfold IsCoreArithmeticEqPred; rw [hcd, hcd, max_self, h_step_hyp_22332]; exact div_self h_ne_zero_hyp_414
  have h_le_hyp_10714 : (polynomial_rings_eq_lem_2 D (S.w d) c * tensor_liouville_eq_lem D (S.w d) c) ^ 2 ≤ IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) c := by
    unfold IsCoreArithmeticLtPred20; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h_step_hyp_7652 : S.w d (coreArithmeticDef_576 D (S.δ d) c) ^ 2 ≤ IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) c := by
    unfold IsCoreArithmeticLtPred20
    rw [if_pos (by rw [hem, one_pow]; exact hnb)]
    exact le_max_right _ _
  have sq_le : ∀ x y : Γ, x ^ 2 ≤ y ^ 2 → x ≤ y := fun x y h =>
    (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have h_le_hyp_3698 : polynomial_rings_eq_lem_2 D (S.w d) c * tensor_liouville_eq_lem D (S.w d) c ≤ e0 ^ 2 := sq_le _ _ (le_trans h_le_hyp_10714 hzb)
  have h_step_hyp_13406 : S.w d (coreArithmeticDef_576 D (S.δ d) c) ≤ e0 ^ 2 := sq_le _ _ (le_trans h_step_hyp_7652 hzb)
  have h_step_hyp_51800 : tensor_liouville_eq_lem D (S.w d) c = max (S.w d A) (S.w d C) := by rw [h_eq_hyp_9592]; exact hE d
  have hY : S.polynomial_rings_lt_lem_158 (A * A) = e0 ^ 2 := by rw [map_mul, hF.1, sq]
  set la := mvpoly_poly_coeff_ne_zero_lem D c 1 3 / (c 1 * c 3) with hla
  obtain ⟨P, Q, hPQ, h_mem_hyp_3346, h_step_hyp_18854⟩ : ∃ P Q : F, ((P = C ∧ Q = A) ∨ (P = A ∧ Q = C)) ∧
      S.w d P ≤ polynomial_rings_eq_lem_2 D (S.w d) c ∧ (la = Q ∨ la = -Q) := by
    rcases sumDef_588 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨C, A, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
    · exact ⟨A, C, Or.inr ⟨rfl, rfl⟩, h1, h2⟩
  have h_ne_zero_hyp_604 : S.polynomial_rings_lt_lem_158 Q = e0 := by
    rcases hPQ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hF.1
    · exact hF.2.1
  have h_ne_zero_hyp_586 : S.polynomial_rings_lt_lem_158 la = e0 := by
    rcases h_step_hyp_18854 with h | h <;> rw [h]
    · exact h_ne_zero_hyp_604
    · rw [Valuation.map_neg]; exact h_ne_zero_hyp_604
  have h_step_hyp_35682 : S.w d la = S.w d Q := by
    rcases h_step_hyp_18854 with h | h <;> rw [h]
    rw [Valuation.map_neg]
  have hmax : max (S.w d A) (S.w d C) = max (S.w d P) (S.w d Q) := by
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact max_comm _ _
    · rfl
  have hlt : S.w d P < S.w d Q := by
    have h := lt_of_le_of_lt h_mem_hyp_3346 hnn
    rw [h_step_hyp_51800, hmax] at h
    rcases max_choice (S.w d P) (S.w d Q) with hm | hm
    · rw [hm] at h; exact absurd h (lt_irrefl _)
    · rw [hm] at h; exact h
  have h_le_hyp_12712 : S.w d P * S.w d Q ≤ e0 ^ 2 := by
    refine le_trans (mul_le_mul' h_mem_hyp_3346 ?_) h_le_hyp_3698
    rw [h_step_hyp_51800, hmax]; exact le_max_right _ _
  have hN2 : S.w d (N ^ 2) ≤ e0 ^ 2 := by
    have h_tot_deg_le_hyp_6 := artin_galois_lt_lem_208 S _ (A * A) _ hY hN d
    have hAC : S.w d (A * C) = S.w d P * S.w d Q := by
      rw [map_mul]
      rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mul_comm _ _
      · rfl
    have e : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt h_tot_deg_le_hyp_6) ?_)
    rw [hAC]; exact h_le_hyp_12712
  have hdiff : ∀ j k, S.polynomial_rings_lt_lem_158 (c j - c k) < t0 := by
    intro j k
    obtain ⟨j', hj⟩ := h_step_hyp_1538 j
    obtain ⟨k', hk⟩ := h_step_hyp_1538 k
    rw [hj, hk]; exact hO j' k'
  have abs_sum_le_lem_246 : ∀ i, S.polynomial_rings_lt_lem_158 (c i) = norm_le_lem S.polynomial_rings_lt_lem_158 c := fun i => by rw [h_step_hyp_60284, hc0]
  have h_ne_zero_hyp_1810 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c ≠ 0 := by rw [h_lt_hyp_838]; exact h_ne_zero_hyp_702
  have h_step_hyp_11814 : S.polynomial_rings_lt_lem_158 (c 2 / c 3 - 1) < 1 := by
    have e : c 2 / c 3 - 1 = (c 2 - c 3) / c 3 := by rw [sub_div, div_self (mvpoly_poly_supp_mem_lem_114.ne 3)]
    rw [e, map_div₀, hc0 3, div_lt_one₀ (zero_lt_iff.mpr h_ne_zero_hyp_792)]
    exact hdiff 2 3
  have h_ne_zero_hyp_1982 : absDef S.polynomial_rings_lt_lem_158 c < 1 := by
    unfold absDef artinGaloisDef_44
    rw [h_step_hyp_60284, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ h_ne_zero_hyp_792)), ← geom_sum₂_mul, map_mul]
    calc _ ≤ t0 ^ 7 * S.polynomial_rings_lt_lem_158 (c 0 - c 1) := by
          apply mul_le_mul_left ?_ _
          apply Valuation.map_sum_le
          intro i hi
          rw [map_mul, map_pow, map_pow, hc0, hc0, ← pow_add]
          rw [Finset.mem_range] at hi
          exact le_of_eq (congrArg _ (by omega))
      _ < t0 ^ 7 * t0 := mul_lt_mul_of_pos_left (hdiff 0 1) (zero_lt_iff.mpr (pow_ne_zero _ h_ne_zero_hyp_792))
      _ = t0 ^ 8 := (pow_succ t0 7).symm
  have hDE := artin_galois_prop_lem_1594 core_arithmetic_eq_lem_21646 D S.polynomial_rings_lt_lem_158 S.δ0 h_le_hyp_11598 S.matrix_linear_eq_lem_1908 c mvpoly_poly_supp_mem_lem_114.eq mvpoly_poly_supp_mem_lem_114.ne mvpoly_poly_supp_mem_lem_114.off.1 abs_sum_le_lem_246 h_step_hyp_11814
    h_ne_zero_hyp_1810
  have hDF := (artin_galois_lt_lem_668 S d c mvpoly_poly_supp_mem_lem_114.ne abs_sum_le_lem_246 h_ne_zero_hyp_1810 h_ne_zero_hyp_1982).2
  rw [h_lt_hyp_838] at hDE hDF
  set MatrixLinearNs2180 := la * (polynomial_rings_eq_lem D S.δ0 c 0 / (c 1 * c 2 * c 3)) * (c 2 ^ 8 / (c 1 ^ 4 * c 3 ^ 4)) with val_fld_2864
  have hg2 : S.polynomial_rings_lt_lem_158 (coreArithmeticDef_576 D (S.δ d) c + MatrixLinearNs2180) < e0 ^ 2 := by
    have e : coreArithmeticDef_576 D (S.δ d) c + MatrixLinearNs2180 =
        (coreArithmeticDef_576 D (S.δ d) c - coreArithmeticDef_576 D S.δ0 c) + (coreArithmeticDef_576 D S.δ0 c + MatrixLinearNs2180) := by ring
    rw [e]; exact Valuation.map_add_lt _ hDF hDE
  have h_le_hyp_12166 : S.w d MatrixLinearNs2180 ≤ e0 ^ 2 := by
    have h_eq_hyp_512 := artin_galois_lt_lem_208 S _ (A * A) _ hY hg2 d
    have e : MatrixLinearNs2180 = (coreArithmeticDef_576 D (S.δ d) c + MatrixLinearNs2180) - coreArithmeticDef_576 D (S.δ d) c := by ring
    rw [e]; exact le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt h_eq_hyp_512) h_step_hyp_13406)
  set U := (c 2 / c 1) ^ 4 * (c 2 / c 3) ^ 4 * (a 0 / c 1) * (a 0 / c 2) * (a 0 / c 3) with hU
  set E := la * U * ((polynomial_rings_eq_lem D S.δ0 c 0 - polynomial_rings_eq_lem D S.δ0 a 0) / a 0 ^ 3) with h_step_hyp_46612
  have h_le_hyp_3910 : ∀ (v : Valuation F Γ) (s : Γ), s ≠ 0 → (∀ k, v (c k) = s) → v (a 0) = s →
      v U = 1 := by
    intro v s hs0 hcs convex_measure_prop_lem_1812
    simp only [hU, map_mul, map_pow, map_div₀, hcs, convex_measure_prop_lem_1812, div_self hs0, one_pow, mul_one]
  have key : MatrixLinearNs2180 = la * U * N + E :=
    artin_galois_eq_lem_2022 la _ _ (a 0) (c 1) (c 2) (c 3) (hs.ne 0) (mvpoly_poly_supp_mem_lem_114.ne 1) (mvpoly_poly_supp_mem_lem_114.ne 2) (mvpoly_poly_supp_mem_lem_114.ne 3)
  have h_step_hyp_4904 : S.polynomial_rings_lt_lem_158 E < e0 ^ 2 := by
    rw [h_step_hyp_46612, map_mul, map_mul, h_le_hyp_3910 S.polynomial_rings_lt_lem_158 t0 h_ne_zero_hyp_792 hc0 (h_mem_hyp_552 0), mul_one, h_ne_zero_hyp_586, sq]
    apply mul_lt_mul_of_pos_left _ (zero_lt_iff.mpr h_ne_zero_hyp_702)
    rw [map_div₀, map_pow, h_mem_hyp_552 0, div_lt_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ h_ne_zero_hyp_792))]
    exact prop_fld_1538
  have h_le_hyp_4876 : S.w d (Q * N) ≤ e0 ^ 2 := by
    have h_tot_deg_le_hyp_34 := artin_galois_lt_lem_208 S E (A * A) _ hY h_step_hyp_4904 d
    have h : S.w d (la * U * N) ≤ e0 ^ 2 := by
      have e : la * U * N = MatrixLinearNs2180 - E := by rw [key]; ring
      rw [e]; exact le_trans (Valuation.map_sub _ _ _) (max_le h_le_hyp_12166 (le_of_lt h_tot_deg_le_hyp_34))
    rwa [map_mul, map_mul, h_le_hyp_3910 (S.w d) t h_ne_zero_hyp_414 hcd (htd 0), mul_one, h_step_hyp_35682, ← map_mul] at h
  have hfin := artin_galois_le_lem_1378 (S.w d) N P Q (e0 ^ 2) hlt h_le_hyp_12712 h_le_hyp_4876 hN2
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hfin.2, hfin.1⟩
  · exact hfin

namespace ArtinGaloisNs3188

theorem artin_galois_le_lem_1210 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g / h) / (g / h) - (δ g / g - δ h / h)) ≤ w 2 := by
  have hm := hap.mul (g / h) h
  rw [div_mul_cancel₀ g hh, map_div₀, div_mul_cancel₀ _ ((map_ne_zero w).mpr hh)] at hm
  have h_step_hyp_15664 : w g ≠ 0 := (map_ne_zero w).mpr hg
  have key : δ (g / h) / (g / h) - (δ g / g - δ h / h) =
      -((δ g - g / h * δ h - h * δ (g / h)) / g) := by
    field_simp
    ring
  rw [key, Valuation.map_neg, map_div₀, div_le_iff₀ (zero_lt_iff.mpr h_step_hyp_15664)]
  simpa using hm

theorem artin_galois_eq_lem_6474 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0) :
    4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - polynomial_rings_eq_lem D δ c 0 =
      4 * (c 1 * c 2 * c 3) *
        ((δ (c 2 / c 3) / (c 2 / c 3) - (δ (c 2) / c 2 - δ (c 3) / c 3)) *
            (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / (c 1 * c 3)) -
          (δ (c 1 / c 3) / (c 1 / c 3) - (δ (c 1) / c 1 - δ (c 3) / c 3)) *
            (mvpoly_poly_coeff_ne_zero_lem D c 3 2 / (c 2 * c 3))) := by
  have h1 := coeff_ne_zero_of_val_lem 1
  have h2 := coeff_ne_zero_of_val_lem 2
  have h3 := coeff_ne_zero_of_val_lem 3
  have artin_galois_ne_zero_lem_828 : (Fin.succAbove (0 : Fin 4) 0) = 1 := rfl
  have h_eq_hyp_3380 : (Fin.succAbove (0 : Fin 4) 1) = 2 := rfl
  have h_eq_hyp_8098 : (Fin.succAbove (0 : Fin 4) 2) = 3 := rfl
  simp only [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, symbol, mvpoly_poly_coeff_ne_zero_lem, Derivation.leibniz_div, smul_eq_mul, Matrix.det_fin_three,
    Matrix.of_apply, Function.comp_apply, artin_galois_ne_zero_lem_828, h_eq_hyp_3380, h_eq_hyp_8098, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem artin_galois_le_lem_3410 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ i, w (c i) = norm_le_lem w c) (i j : Fin 4) :
    w (mvpoly_poly_coeff_ne_zero_lem D c i j / (c j * c i)) ≤ tensor_liouville_eq_lem D w c := by
  have hle : w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) (Finset.mem_univ (i, j))
  rw [tensor_liouville_eq_lem, Valuation.map_div, Valuation.map_mul, hc, hc, ← sq, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' hle le_rfl

theorem artin_galois_le_lem_2166 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : ConvexMeasureNs14 2 w δ) (c : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0)
    (hc : ∀ i, w (c i) = norm_le_lem w c) :
    w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - polynomial_rings_eq_lem D δ c 0) ≤
      w 8 * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 3 := by
  have hA := artin_galois_le_lem_1210 w δ hap (c 2) (c 3) (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)
  have hB := artin_galois_le_lem_1210 w δ hap (c 1) (c 3) (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have hX1 := artin_galois_le_lem_3410 D w c hc 3 1
  have hX2 := artin_galois_le_lem_3410 D w c hc 3 2
  have hP : w (c 1 * c 2 * c 3) = norm_le_lem w c ^ 3 := by
    rw [Valuation.map_mul, Valuation.map_mul, hc, hc, hc, pow_three, mul_assoc]
  have h_dvd_hyp_98 : w 8 = w 4 * w 2 := by
    rw [← Valuation.map_mul]; norm_num
  rw [artin_galois_eq_lem_6474 D δ c coeff_ne_zero_of_val_lem, Valuation.map_mul, Valuation.map_mul, hP]
  have hS : w ((δ (c 2 / c 3) / (c 2 / c 3) - (δ (c 2) / c 2 - δ (c 3) / c 3)) *
            (mvpoly_poly_coeff_ne_zero_lem D c 3 1 / (c 1 * c 3)) -
          (δ (c 1 / c 3) / (c 1 / c 3) - (δ (c 1) / c 1 - δ (c 3) / c 3)) *
            (mvpoly_poly_coeff_ne_zero_lem D c 3 2 / (c 2 * c 3))) ≤ w 2 * tensor_liouville_eq_lem D w c := by
    apply Valuation.map_sub_le
    · rw [Valuation.map_mul]; exact mul_le_mul' hA hX1
    · rw [Valuation.map_mul]; exact mul_le_mul' hB hX2
  calc w 4 * norm_le_lem w c ^ 3 * _ ≤ w 4 * norm_le_lem w c ^ 3 * (w 2 * tensor_liouville_eq_lem D w c) := mul_le_mul' le_rfl hS
    _ = w 8 * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 3 := by rw [h_dvd_hyp_98]; ac_rfl

theorem artin_galois_eq_lem_6772 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (h_dvd_hyp_98 : (8 : F) ≠ 0) (h0 : δ 0 = 0) (B h : F)
    (hB : B ≠ 0) (hh : h ≠ 0) :
    (B ^ 8 - 1) * symbol D δ (B ^ 8 - 1) h / 2 =
      4 * B ^ 8 * symbol D δ B h + (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B) * (D h / h) := by
  have hD : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp [nsmul_eq_mul, smul_eq_mul]
    ring
  have h2 : (2 : F) ≠ 0 := by
    intro h2
    apply h_dvd_hyp_98
    rw [show (8 : F) = 2 * 4 by norm_num, h2, zero_mul]
  by_cases hg : B ^ 8 - 1 = 0
  · have h_step_hyp_40508 : D B = 0 := by
      have h7 : (8 : F) * B ^ 7 ≠ 0 := mul_ne_zero h_dvd_hyp_98 (pow_ne_zero _ hB)
      have : 8 * B ^ 7 * D B = 0 := by rw [← hD, hg, map_zero]
      exact (mul_eq_zero.mp this).resolve_left h7
    rw [hg, h0]
    unfold symbol
    rw [h_step_hyp_40508]
    field_simp
    ring
  · unfold symbol
    rw [hD]
    field_simp
    ring

theorem artin_galois_eq_lem_5442 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (h_dvd_hyp_98 : (8 : F) ≠ 0) (h0 : δ 0 = 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0) :
    coreArithmeticDef_576 D δ c = (c 3 / c 1) ^ 4 * lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
      (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c) := by
  have h1 := coeff_ne_zero_of_val_lem 1
  have h2 := coeff_ne_zero_of_val_lem 2
  have h3 := coeff_ne_zero_of_val_lem 3
  have hbe : artinGaloisDef_44 c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    unfold artinGaloisDef_44
    field_simp
    linear_combination heq
  have val_fld_4140 : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    unfold lam mvpoly_poly_coeff_ne_zero_lem
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have key := artin_galois_eq_lem_6772 D δ h_dvd_hyp_98 h0 (c 2 / c 3) (c 1 / c 3)
    (div_ne_zero h2 h3) (div_ne_zero h1 h3)
  rw [← val_fld_4140] at key
  rw [← key]
  unfold coreArithmeticDef_576
  rw [hbe, mul_div_cancel_left₀ _ (pow_ne_zero 8 h3)]
  field_simp

theorem artin_galois_le_lem_2244 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact w.map_add_le ih (le_of_eq w.map_one)

theorem artin_galois_le_lem_694 {F : Type} [Field F] (w : Valuation F Γ) (x : F)
    (hx : 1 ≤ w x) (n k : ℕ) (hk : k ≤ 7) : w ((n : F) * x ^ k) ≤ w x ^ 7 := by
  rw [w.map_mul, w.map_pow]
  calc w (n : F) * w x ^ k ≤ 1 * w x ^ k :=
        mul_le_mul_of_nonneg_right (artin_galois_le_lem_2244 w n) zero_le'
    _ = w x ^ k := one_mul _
    _ ≤ w x ^ 7 := pow_le_pow_right₀ hx hk

theorem artin_galois_lt_lem_708 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (B : F)
    (hB : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 := by
  by_contra hx'
  have hx := not_lt.mp hx'
  set x := B - 1 with h_step_hyp_6264
  have coreArithmeticDef_2274 : x ^ 8 = (B ^ 8 - 1) - 2 * ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5
      + (35 : ℕ) * x ^ 4 + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1) := by
    rw [h_step_hyp_6264]; push_cast; ring
  have hpos : 0 < w x := lt_of_lt_of_le zero_lt_one hx
  have h7 : 0 < w x ^ 7 := pow_pos hpos 7
  have hQ : w ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5 + (35 : ℕ) * x ^ 4
      + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1) ≤ w x ^ 7 := by
    have t := artin_galois_le_lem_694 w x hx
    refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le
      (w.map_add_le (t _ _ (by norm_num)) (t _ _ (by norm_num))) (t _ _ (by norm_num)))
      (t _ _ (by norm_num))) (t _ _ (by norm_num))) (t _ _ (by norm_num))) (t _ _ (by norm_num))
  have h_eq_hyp_7878 : w x ^ 7 ≤ w x ^ 8 := pow_le_pow_right₀ hx (by norm_num)
  have h_step_hyp_41014 : 1 ≤ w x ^ 8 := one_le_pow₀ hx
  have h_le_hyp_4116 : w (2 * ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5 + (35 : ℕ) * x ^ 4
      + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1)) < w x ^ 8 := by
    rw [w.map_mul]
    calc _ ≤ w 2 * w x ^ 7 := mul_le_mul_of_nonneg_left hQ zero_le'
      _ < w x ^ 7 := mul_lt_of_lt_one_left h7 h2
      _ ≤ w x ^ 8 := h_eq_hyp_7878
  have hlt : w (x ^ 8) < w x ^ 8 := by
    rw [coreArithmeticDef_2274]
    exact w.map_sub_lt (lt_of_lt_of_le hB h_step_hyp_41014) h_le_hyp_4116
  rw [w.map_pow] at hlt
  exact lt_irrefl _ hlt

theorem artin_galois_le_lem_120 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (h_le_hyp_11598 : (2 : F) ≠ 0)
    (B u : F) (T : Γ) (hB1 : w (B - 1) < 1)
    (hr : w (u - (B ^ 4 - 1)) ≤ max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))) :
    (w u * T ^ 2) ^ 2 ≤
      max (T ^ 4 * w (B ^ 8 - 1) ^ 2 / max (w (B ^ 8 - 1)) (w 4)) ((w 2 * T ^ 2) ^ 2) := by
  have hB : w B = 1 := by
    have := w.map_one_add_of_lt hB1
    rwa [add_sub_cancel] at this
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, w (B ^ k - 1) ≤ 1 := fun k => by
    refine (w.map_sub _ _).trans (max_le ?_ ?_) <;> simp [hB]
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, w.map_pow]
  set log_sum_prod_exists_lem := w 2 with matrix_linear_eq_zero_lem_508
  set s := w (B ^ 2 - 1) with hs
  set t := w (B ^ 4 - 1) with ht
  set n := w (B ^ 8 - 1) with hn
  have hs1 : s ≤ 1 := deriv_coeff_nat_deg_le_lem_6 2
  have hnt : n ≤ t := by
    have e : B ^ 8 - 1 = (B ^ 4 - 1) * (B ^ 4 + 1) := by ring
    have h_le_hyp_6364 : w (B ^ 4 + 1) ≤ 1 := by
      refine (w.map_add _ _).trans (max_le ?_ ?_) <;> simp [hB]
    rw [hn, e, w.map_mul]
    simpa using mul_le_mul_right h_le_hyp_6364 t
  have h_le_hyp_7232 : log_sum_prod_exists_lem ≤ 1 := h2.le
  have h_step_hyp_5502 : w (2 * (B ^ 2 - 1)) ≤ log_sum_prod_exists_lem := by
    rw [w.map_mul]; simpa using mul_le_mul_right hs1 log_sum_prod_exists_lem
  have h_le_hyp_3382 : w 4 ≤ log_sum_prod_exists_lem := by
    rw [h4, pow_two]; simpa using mul_le_mul_right h_le_hyp_7232 log_sum_prod_exists_lem
  have hu : w u ≤ max (w (u - (B ^ 4 - 1))) t := by
    have := w.map_add (u - (B ^ 4 - 1)) (B ^ 4 - 1)
    rwa [sub_add_cancel] at this
  rcases le_or_gt t log_sum_prod_exists_lem with hc | hc
  · have hum : w u ≤ log_sum_prod_exists_lem :=
      hu.trans (max_le (hr.trans (max_le h_step_hyp_5502 (max_le h_le_hyp_3382 (hnt.trans hc)))) hc)
    refine le_max_of_le_right ?_
    exact pow_le_pow_left' (mul_le_mul_left hum _) 2
  · have matrix_linear_exists_lem_1318 : t ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hc)
    have core_arithmetic_eq_lem_4152 : t ^ 2 ≤ n := by
      have e : (B ^ 4 - 1) ^ 2 = (B ^ 8 - 1) - 2 * (B ^ 4 - 1) := by ring
      have h1 : t ^ 2 ≤ max n (log_sum_prod_exists_lem * t) := by
        have := w.map_sub (B ^ 8 - 1) (2 * (B ^ 4 - 1))
        rwa [← e, w.map_pow, w.map_mul] at this
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exfalso
        have h' := mul_le_mul_left h t⁻¹
        rw [pow_two, mul_inv_cancel_right₀ matrix_linear_exists_lem_1318, mul_inv_cancel_right₀ matrix_linear_exists_lem_1318] at h'
        exact absurd h' (not_le.mpr hc)
    have core_arithmetic_le_lem_1142 : n ≠ 0 := by
      intro h0; rw [h0] at core_arithmetic_eq_lem_4152
      exact matrix_linear_exists_lem_1318 (pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm core_arithmetic_eq_lem_4152 zero_le'))
    have hmax : max n (w 4) = n := by
      refine max_eq_left ?_
      rw [h4]; exact (pow_le_pow_left' hc.le 2).trans core_arithmetic_eq_lem_4152
    have hut : w u ≤ t :=
      hu.trans (max_le (hr.trans (max_le (h_step_hyp_5502.trans hc.le)
        (max_le (h_le_hyp_3382.trans hc.le) hnt))) le_rfl)
    refine le_max_of_le_left ?_
    rw [hmax, pow_two n, ← mul_assoc, mul_div_cancel_right₀ _ core_arithmetic_le_lem_1142]
    calc (w u * T ^ 2) ^ 2 ≤ (t * T ^ 2) ^ 2 := pow_le_pow_left' (mul_le_mul_left hut _) 2
      _ = T ^ 4 * t ^ 2 := by rw [mul_pow, ← pow_mul]; exact mul_comm _ _
      _ ≤ T ^ 4 * n := mul_le_mul_right core_arithmetic_eq_lem_4152 _

theorem artin_galois_ne_zero_lem_730 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (n : ℕ) (hn : n ≠ 0) : (n : F) ≠ 0 := by
  intro h
  have h' : algebraMap K F (n : K) = algebraMap K F 0 := by rw [map_natCast, map_zero, h]
  exact (Nat.cast_ne_zero.mpr hn) ((algebraMap K F).injective h')

theorem artin_galois_le_lem_776 {x y t : Γ} (ht : t ≠ 0) (h : x ≤ t * y) : x / t ≤ y := by
  rw [div_le_iff₀ (zero_lt_iff.mpr ht), mul_comm]
  exact h

theorem artin_galois_le_lem_1604 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) :
    w 8 ≤ w 2 := by
  have e : (8 : F) = 2 * (2 * 2) := by norm_num
  rw [e, map_mul, map_mul]
  exact mul_le_of_le_one_right' (mul_le_one' h2.le h2.le)

theorem artin_galois_le_lem_1564 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (h2 : w 2 < 1) (hap : ConvexMeasureNs14 2 w δ) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (coeff_ne_zero_of_val_lem : ∀ i, c i ≠ 0) (hc : ∀ i, w (c i) = norm_le_lem w c) (hb : absDef w c < 1) :
    (w (lam D c * polynomial_rings_eq_lem D δ c 0) / norm_le_lem w c ^ 3) ^ 2 ≤ max (IsCoreArithmeticLtPred20 D w δ c) ((w 2 * tensor_liouville_eq_lem D w c ^ 2) ^ 2) := by
  have h_dvd_hyp_98 : (8 : F) ≠ 0 := by
    exact_mod_cast artin_galois_ne_zero_lem_730 (K := K) (F := F) 8 (by norm_num)
  have h_le_hyp_11598 : (2 : F) ≠ 0 := by
    exact_mod_cast artin_galois_ne_zero_lem_730 (K := K) (F := F) 2 (by norm_num)
  have h0 : δ 0 = 0 := by simpa using hap.add 0 0
  have val_fld_4070 : norm_le_lem w c ≠ 0 := by rw [← hc 0]; exact (map_ne_zero w).mpr (coeff_ne_zero_of_val_lem 0)
  have matrix_linear_le_lem_796 : ∀ i j, w (c i / c j) = 1 := fun i j => by rw [map_div₀, hc, hc, div_self val_fld_4070]
  have hwB : w (c 2 / c 3) = 1 := matrix_linear_le_lem_796 2 3
  have h_step_hyp_42296 : w (c 3 / c 1) = 1 := matrix_linear_le_lem_796 3 1
  have h_le_hyp_7358 : w (c 1 * c 2 * c 3) = norm_le_lem w c ^ 3 := by rw [map_mul, map_mul, hc, hc, hc, pow_three']
  have hbe : artinGaloisDef_44 c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    rw [artinGaloisDef_44, mul_sub, mul_one, ← mul_pow, mul_div_cancel₀ _ (coeff_ne_zero_of_val_lem 3)]
    linear_combination heq
  have hnb : absDef w c = w ((c 2 / c 3) ^ 8 - 1) := by
    rw [absDef, hbe, map_mul, map_pow, hc 3, mul_comm, mul_div_assoc, div_self (pow_ne_zero 8 val_fld_4070),
      mul_one]
  have hem : IsCoreArithmeticEqPred w c = 1 := by rw [IsCoreArithmeticEqPred, hc, hc, max_self, div_self val_fld_4070]
  have hL : w (lam D c) ≤ tensor_liouville_eq_lem D w c := by
    rw [lam, map_div₀, map_mul, hc, hc, ← pow_two, tensor_liouville_eq_lem, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
      (Finset.mem_univ (3, 1))) _
  have matrix_linear_eq_lem_13028 : w (coreArithmeticDef_576 D δ c) ^ 2 ≤ IsCoreArithmeticLtPred20 D w δ c := by
    rw [IsCoreArithmeticLtPred20, if_pos (by rw [hem, one_pow]; exact hb)]
    exact le_max_right _ _
  have hz2 : coreArithmeticDef D w c ≤ IsCoreArithmeticLtPred20 D w δ c := by
    rw [IsCoreArithmeticLtPred20]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hpos : coreArithmeticDef D w c =
      tensor_liouville_eq_lem D w c ^ 4 * w ((c 2 / c 3) ^ 8 - 1) ^ 2 / max (w ((c 2 / c 3) ^ 8 - 1)) (w 4) := by
    rw [coreArithmeticDef, hem, hnb]
    simp only [one_pow, one_mul, mul_one]
  have hB1 := artin_galois_lt_lem_708 w h2 (c 2 / c 3) (by rw [← hnb]; exact hb)
  have hr := (core_arithmetic_eq_lem_21646 K F w δ h2 hap).2 (c 2 / c 3) hB1
  have hE := artin_galois_le_lem_120 w h2 h_le_hyp_11598 (c 2 / c 3) _ (tensor_liouville_eq_lem D w c) hB1 hr
  have hC := artin_galois_eq_lem_5442 D δ c h_dvd_hyp_98 h0 heq coeff_ne_zero_of_val_lem
  have h_coeff_nat_deg_eq_hyp_2 := artin_galois_le_lem_2166 D w δ hap c coeff_ne_zero_of_val_lem hc
  have hP : w (coreArithmeticDef_576 D δ c) =
      w (lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c)) := by
    rw [hC, map_mul, map_mul, map_mul, map_pow, h_step_hyp_42296, one_pow, one_mul]
  have h_eq_hyp_322 : (c 2 / c 3) ^ 8 * (lam D c * polynomial_rings_eq_lem D δ c 0) =
      c 1 * c 2 * c 3 * (lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c) -
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c ^ 2) -
      (c 2 / c 3) ^ 8 * lam D c *
        (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - polynomial_rings_eq_lem D δ c 0) := by
    ring
  have hx : w ((c 2 / c 3) ^ 8 * (lam D c * polynomial_rings_eq_lem D δ c 0)) = w (lam D c * polynomial_rings_eq_lem D δ c 0) := by
    rw [map_mul, map_pow, hwB, one_pow, one_mul]
  have h1 : w (lam D c * polynomial_rings_eq_lem D δ c 0) ≤ max (norm_le_lem w c ^ 3 * max (w (coreArithmeticDef_576 D δ c))
      (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * tensor_liouville_eq_lem D w c ^ 2))
      (tensor_liouville_eq_lem D w c * (w 8 * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 3)) := by
    rw [← hx, h_eq_hyp_322]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ ?_)
    · rw [map_mul, h_le_hyp_7358, hP]
      refine mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl ?_)) _
      rw [map_mul, map_pow]
      exact mul_le_mul_right (pow_le_pow_left' hL 2) _
    · rw [map_mul, map_mul, map_pow, hwB, one_pow, one_mul]
      exact mul_le_mul' hL h_coeff_nat_deg_eq_hyp_2
  have hY : w (lam D c * polynomial_rings_eq_lem D δ c 0) ≤ norm_le_lem w c ^ 3 * max (w (coreArithmeticDef_576 D δ c))
      (max (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * tensor_liouville_eq_lem D w c ^ 2)
        (w 2 * tensor_liouville_eq_lem D w c ^ 2)) := by
    refine le_trans h1 (max_le ?_ ?_)
    · exact mul_le_mul_right (max_le_max le_rfl (le_max_left _ _)) _
    · have e : tensor_liouville_eq_lem D w c * (w 8 * tensor_liouville_eq_lem D w c * norm_le_lem w c ^ 3) = norm_le_lem w c ^ 3 * (w 8 * tensor_liouville_eq_lem D w c ^ 2) := by
        rw [pow_two]; ac_rfl
      rw [e]
      refine mul_le_mul_right (le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))) _
      exact mul_le_mul_left (artin_galois_le_lem_1604 w h2) _
  refine le_trans (pow_le_pow_left' (artin_galois_le_lem_776 (pow_ne_zero 3 val_fld_4070) hY) 2) ?_
  rcases max_choice (w (coreArithmeticDef_576 D δ c))
      (max (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * tensor_liouville_eq_lem D w c ^ 2)
        (w 2 * tensor_liouville_eq_lem D w c ^ 2)) with h | h <;> rw [h]
  · exact le_trans matrix_linear_eq_lem_13028 (le_max_left _ _)
  · rcases max_choice
        (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * tensor_liouville_eq_lem D w c ^ 2)
        (w 2 * tensor_liouville_eq_lem D w c ^ 2) with h' | h' <;> rw [h']
    · exact le_trans hE (max_le_max (by rw [← hpos]; exact hz2) le_rfl)
    · exact le_max_right _ _

theorem artin_galois_lt_lem_336 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (g : F) (Y : Γ) (hY : Y ≠ 0)
    (hg : S.polynomial_rings_lt_lem_158 g = Y) : S.w d 2 * S.w d g ^ 2 < Y ^ 2 := by
  have hg0 : g ≠ 0 := fun h => hY (by rw [← hg, h, map_zero])
  have h_mem_hyp_2592 : Y ^ 2 ≠ 0 := pow_ne_zero 2 hY
  rw [← map_pow, ← map_mul]
  by_cases h0 : S.w d (2 * g ^ 2) = 0
  · rw [h0]; exact zero_lt_iff.mpr h_mem_hyp_2592
  have h_ne_zero_hyp_740 : (2 : F) * g ^ 2 ≠ 0 := fun h => h0 (by rw [h, map_zero])
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by simpa using S.small
  have hgp : S.polynomial_rings_lt_lem_158 (g ^ 2) ≠ 0 := by simpa using pow_ne_zero 2 hg0
  apply artin_galois_ne_zero_lem_478 h_mem_hyp_2592
  rw [S.size]
  have e : Y ^ 2 = S.polynomial_rings_lt_lem_158 (g ^ 2) := by rw [map_pow, hg]
  rw [e]
  apply artin_galois_lt_lem_610 (by simpa using h_ne_zero_hyp_740) hgp (by rw [S.prop_fld_810, S.prop_fld_810])
  rw [map_mul]
  calc S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (g ^ 2) < 1 * S.polynomial_rings_lt_lem_158 (g ^ 2) :=
        mul_lt_mul_of_pos_right polynomial_rings_eq_of_mvpoly_poly_lem_560 (zero_lt_iff.mpr hgp)
    _ = S.polynomial_rings_lt_lem_158 (g ^ 2) := one_mul _


theorem artin_galois_prop_lem_198 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a) (hC : ∀ d q, ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (hF : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ S.polynomial_rings_lt_lem_158 ((mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) - (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (hE : ∀ d, tensor_liouville_eq_lem D (S.w d) a = max (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3))) (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) →
      S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) * polynomial_rings_eq_lem D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) 0) ≤
        tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 * norm_le_lem (S.w d) a ^ 3 := by
  intro d s hR
  have hζ1 : S.w d (algebraMap K F z) = 1 := artin_galois_eq_lem_4828 _ z hz
  have h2 : S.w d 2 < 1 := by
    by_cases h_le_hyp_11598 : S.w d (2 : F) = 0
    · rw [h_le_hyp_11598]; exact zero_lt_one
    have h0 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by simpa using S.small
    have h_ne_zero_hyp_740 : (2 : F) ≠ 0 := fun h => h_le_hyp_11598 (by rw [h, map_zero])
    apply artin_galois_ne_zero_lem_478 one_ne_zero
    rw [S.size]
    have := artin_galois_lt_lem_610 (γ := S.polynomial_rings_lt_lem_158 (2 : F)) (γ' := S.polynomial_rings_lt_lem_158 1) (by simpa using h_ne_zero_hyp_740)
      (by simp) (by rw [S.prop_fld_810, S.prop_fld_810]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_hyp_27408 := h_card_hyp_78 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs (2, s)
  have hxi := (h_step_hyp_27408.2 hR).1
  have htop := artin_galois_eq_lem_8840 S a hO d
  have h_exp_le_hyp_16 : ∀ i, S.w d (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s) i) = norm_le_lem (S.w d) a := by
    intro i
    fin_cases i <;> cases s <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, map_mul, hζ1, htop]
  have hnc : norm_le_lem (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) = norm_le_lem (S.w d) a :=
    artin_galois_eq_lem_330 _ _ _ h_exp_le_hyp_16
  have hDA := artin_galois_eq_lem_9020 D (S.w d) a z hζ1 (2, s)
  have hb : absDef (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) < 1 := by
    have hR' := hR
    unfold CombinatoricsGraphNs72 at hR'
    rw [if_neg (hC d (2, s))] at hR'
    exact hR'.2.1
  have hF' := artin_galois_le_lem_1564 core_arithmetic_eq_lem_21646 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) h2
    (S.ap d) h_step_hyp_27408.1.eq h_step_hyp_27408.1.ne (fun i => by rw [h_exp_le_hyp_16, hnc]) hb
  have val_fld_4140 : S.w d (lam D (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) *
      polynomial_rings_eq_lem D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) 0) =
      S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) * polynomial_rings_eq_lem D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) 0) := by
    have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
    have prop_fld_972 : algebraMap K F z ≠ 0 := fun h => by
      rw [h, map_zero] at hζ1; exact zero_ne_one hζ1
    have polynomial_rings_lt_lem_106 := hs.ne 1
    have polynomial_rings_eq_lem_5864 := hs.ne 3
    cases s
    · have e : lam D (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, false)) = mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) := by
        simp only [lam, complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, mvpoly_poly_coeff_ne_zero_lem]
        simp [Derivation.leibniz, hD]
        field_simp
      rw [e]
    · have e : lam D (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, true)) = -(mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) := by
        simp only [lam, complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, mvpoly_poly_coeff_ne_zero_lem]
        simp [Derivation.leibniz, hD]
        field_simp
        ring
      rw [e, neg_mul, Valuation.map_neg]
  rw [val_fld_4140, hnc, hDA.2, ← hxi] at hF'
  have hX := ht.1.2.2.2 d
  rw [hB] at hX
  have h_lt_hyp_838 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hlt : S.w d 2 * tensor_liouville_eq_lem D (S.w d) a ^ 2 < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 := by
    rw [hE d]
    rcases max_choice (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3))) (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)))
      with hm | hm
    · rw [hm]; exact artin_galois_lt_lem_336 S d _ _ h_lt_hyp_838 hF.1
    · rw [hm]; exact artin_galois_lt_lem_336 S d _ _ h_lt_hyp_838 hF.2.1
  have matrix_linear_eq_lem_662 : (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4 := by rw [← pow_mul]
  have hsq : (S.w d 2 * tensor_liouville_eq_lem D (S.w d) a ^ 2) ^ 2 ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4 := by
    rw [← matrix_linear_eq_lem_662]; exact pow_le_pow_left' (le_of_lt hlt) 2
  have hk : (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) * polynomial_rings_eq_lem D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) 0) /
      norm_le_lem (S.w d) a ^ 3) ^ 2 ≤ (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) ^ 2 := by
    rw [matrix_linear_eq_lem_662]; exact le_trans hF' (max_le hX hsq)
  have core_arithmetic_eq_lem_1694 := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hk
  have core_arithmetic_le_lem_1142 : norm_le_lem (S.w d) a ^ 3 ≠ 0 :=
    pow_ne_zero 3 (by rw [← htop 0]; simpa using hs.ne 0)
  calc _ = S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) * polynomial_rings_eq_lem D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) 0) /
        norm_le_lem (S.w d) a ^ 3 * norm_le_lem (S.w d) a ^ 3 := (div_mul_cancel₀ _ core_arithmetic_le_lem_1142).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_1694 zero_le

theorem artin_galois_eq_lem_1912 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    matrixLinearDef_900 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  simp [matrixLinearDef_900]

theorem artin_galois_eq_lem_2518 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    matrixLinearDef_900 (γ * γ') = matrixLinearDef_900 γ + matrixLinearDef_900 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul, artin_galois_eq_lem_1912, artin_galois_eq_lem_1912,
    artin_galois_eq_lem_1912, toAdd_mul, ofLex_add, Prod.fst_add]

theorem abs_eq_lem_1240 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : matrixLinearDef_900 (γ ^ n) = n * matrixLinearDef_900 γ := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one, artin_galois_eq_lem_1912]
    simp
  | succ n ih =>
    rw [pow_succ, artin_galois_eq_lem_2518 (pow_ne_zero _ h) h, ih]
    push_cast
    ring

theorem artin_galois_eq_lem_10006 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (b : Fin 4 → F) (φ : F) :
    polynomial_rings_eq_lem D δ b 0 - polynomial_rings_eq_lem D δ' b 0 = 4 * ((δ (b 1) - δ' (b 1) - φ * D (b 1)) * mvpoly_poly_coeff_ne_zero_lem D b 2 3 -
      (δ (b 2) - δ' (b 2) - φ * D (b 2)) * mvpoly_poly_coeff_ne_zero_lem D b 1 3 +
      (δ (b 3) - δ' (b 3) - φ * D (b 3)) * mvpoly_poly_coeff_ne_zero_lem D b 1 2) := by
  simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, mvpoly_poly_coeff_ne_zero_lem, Fin.succAbove]
  ring

theorem artin_galois_prop_lem_820 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a) (hC : ∀ d q, ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (hF : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ S.polynomial_rings_lt_lem_158 ((mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) - (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (hE : ∀ d, tensor_liouville_eq_lem D (S.w d) a = max (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3))) (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) * (polynomial_rings_eq_lem D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) 0 -
      polynomial_rings_eq_lem D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) 0)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 * norm_le_lem (S.w d) a ^ 3 := by
  intro d s
  have hu0 : S.polynomial_rings_lt_lem_158 (algebraMap K F z) = 1 := artin_galois_eq_lem_4828 _ z hz
  obtain ⟨hnA, hep⟩ := artin_galois_eq_lem_9020 D S.polynomial_rings_lt_lem_158 a z hu0 (2, s)
  obtain ⟨φ, hφ⟩ := S.compat d
  have h_mem_hyp_552 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.polynomial_rings_lt_lem_158 (a i))
    have hk' : norm_le_lem S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  set c := complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s) with hc
  set g := mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) with hg
  have h_exp_le_hyp_16 : ∀ i, S.polynomial_rings_lt_lem_158 (c i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
    intro i
    cases s <;> fin_cases i <;> simp [hc, complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, map_mul, hu0, h_mem_hyp_552]
  have hnz : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := by rw [← h_mem_hyp_552 0]; simpa using hs.ne 0
  have hg0 : g ≠ 0 :=
    div_ne_zero (hs.core_arithmetic_exists_lem_1016 1 3 (by decide)) (mul_ne_zero (hs.ne 1) (hs.ne 3))
  have h_norm_hyp_174 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≠ 0 := by rw [← hF.1]; simpa using hg0
  have matrix_linear_eq_lem_8968 : ∀ j k, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c j k) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 := by
    intro j k
    have h1 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c j k) ≤
        Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) :=
      Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) (Finset.mem_univ (j, k))
    have h2 : Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2)) =
        tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 c * norm_le_lem S.polynomial_rings_lt_lem_158 c ^ 2 := by
      rw [tensor_liouville_eq_lem, div_mul_cancel₀ _ (pow_ne_zero _ (by rw [hnA]; exact hnz))]
    rw [h2, hep, hnA] at h1
    exact h1
  have h2 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by simpa using S.small
  have he : ∀ i, S.polynomial_rings_lt_lem_158 (S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) ≤ S.polynomial_rings_lt_lem_158 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a := by
    intro i
    have := hφ (c i)
    rw [h_exp_le_hyp_16 i] at this
    simpa using this
  have h_abs_hyp_36 : ∀ i j k, S.polynomial_rings_lt_lem_158 ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * mvpoly_poly_coeff_ne_zero_lem D c j k) ≤
      S.polynomial_rings_lt_lem_158 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2) := by
    intro i j k
    rw [map_mul]
    exact mul_le_mul' (he i) (matrix_linear_eq_lem_8968 j k)
  have hdiff : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D (S.δ d) c 0 - polynomial_rings_eq_lem D S.δ0 c 0) ≤
      S.polynomial_rings_lt_lem_158 4 * (S.polynomial_rings_lt_lem_158 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2)) := by
    rw [artin_galois_eq_lem_10006 D (S.δ d) S.δ0 c φ, map_mul]
    refine mul_le_mul' le_rfl ?_
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (h_abs_hyp_36 1 2 3) (h_abs_hyp_36 2 1 3)) (h_abs_hyp_36 3 1 2)
  set y := g ^ 2 * a 0 ^ 3 with hy
  have hwy : S.polynomial_rings_lt_lem_158 y = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3 := by
    rw [hy, map_mul, map_pow, map_pow, hF.1, h_mem_hyp_552]
  have hy0 : S.polynomial_rings_lt_lem_158 y ≠ 0 := by
    rw [hwy]; exact mul_ne_zero (pow_ne_zero _ h_norm_hyp_174) (pow_ne_zero _ hnz)
  have h_dvd_hyp_98 : S.polynomial_rings_lt_lem_158 (8 : F) = S.polynomial_rings_lt_lem_158 4 * S.polynomial_rings_lt_lem_158 2 := by rw [← map_mul]; norm_num
  have h_eq_hyp_8048 : S.polynomial_rings_lt_lem_158 (8 : F) < 1 := by
    have e : (8 : F) = 2 ^ 3 := by norm_num
    rw [e, map_pow]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have h_eq_hyp_2556 : S.polynomial_rings_lt_lem_158 (g * (polynomial_rings_eq_lem D (S.δ d) c 0 - polynomial_rings_eq_lem D S.δ0 c 0)) < S.polynomial_rings_lt_lem_158 y := by
    rw [map_mul, hF.1]
    calc tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D (S.δ d) c 0 - polynomial_rings_eq_lem D S.δ0 c 0)
        ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * (S.polynomial_rings_lt_lem_158 4 * (S.polynomial_rings_lt_lem_158 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2))) :=
          mul_le_mul' le_rfl hdiff
      _ = S.polynomial_rings_lt_lem_158 (8 : F) * S.polynomial_rings_lt_lem_158 y := by
          rw [h_dvd_hyp_98, hwy]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ < S.polynomial_rings_lt_lem_158 y := mul_lt_of_lt_one_left (zero_lt_iff.mpr hy0) h_eq_hyp_8048
  have hnd : S.w d (a 0) = norm_le_lem (S.w d) a := artin_galois_eq_lem_8840 S a hO d 0
  have h_step_hyp_27760 : norm_le_lem (S.w d) a ≠ 0 := by rw [← hnd]; simpa using hs.ne 0
  have h_step_hyp_14068 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 * norm_le_lem (S.w d) a ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h_norm_hyp_174) (pow_ne_zero _ h_step_hyp_27760)
  by_cases hx : g * (polynomial_rings_eq_lem D (S.δ d) c 0 - polynomial_rings_eq_lem D S.δ0 c 0) = 0
  · rw [hx, map_zero]; exact zero_lt_iff.mpr h_step_hyp_14068
  apply artin_galois_ne_zero_lem_478 h_step_hyp_14068
  rw [S.size]
  have hl := artin_galois_lt_lem_610 (by simpa using hx) hy0 (by rw [S.prop_fld_810, S.prop_fld_810]) h_eq_hyp_2556
  have hlg : matrixLinearDef_900 (norm_le_lem (S.w d) a) = matrixLinearDef_900 (norm_le_lem S.polynomial_rings_lt_lem_158 a) := by rw [← hnd, ← h_mem_hyp_552 0, S.size]
  rw [hwy, artin_galois_eq_lem_2518 (pow_ne_zero _ h_norm_hyp_174) (pow_ne_zero _ hnz),
    abs_eq_lem_1240 hnz, ← hlg, ← abs_eq_lem_1240 h_step_hyp_27760,
    ← artin_galois_eq_lem_2518 (pow_ne_zero _ h_norm_hyp_174) (pow_ne_zero _ h_step_hyp_27760)] at hl
  exact hl

theorem artin_galois_prop_lem_1960 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a) (hC : ∀ d q, ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (hF : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ S.polynomial_rings_lt_lem_158 ((mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) - (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (hE : ∀ d, tensor_liouville_eq_lem D (S.w d) a = max (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3))) (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))))
    (hM2 : ∀ s k, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) k - (polynomial_rings_eq_lem D S.δ0 a 0 + a 0 ^ 3 * (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)))) <
      tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3)
    (hK : ∀ d s, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) →
      S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) * polynomial_rings_eq_lem D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) 0) ≤
        tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 * norm_le_lem (S.w d) a ^ 3)
    (hK' : ∀ d s, S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) * (polynomial_rings_eq_lem D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) 0 -
      polynomial_rings_eq_lem D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) 0)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 * norm_le_lem (S.w d) a ^ 3) :
    ∀ d s, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) →
      S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) * (polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3 + mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3))) ≤
        tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 := by
  intro d s hR
  set A := mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) with h_step_hyp_56000
  set c := complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s) with h_step_hyp_13634
  have h_mem_hyp_2608 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have h_mem_hyp_552 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.polynomial_rings_lt_lem_158 (a i))
    have hk' : norm_le_lem S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have h_ne_zero_hyp_894 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le (hO 0 0))
  have ha0 : a 0 ≠ 0 := fun h => h_ne_zero_hyp_894 (by rw [← h_mem_hyp_552 0, h, map_zero])
  have core_arithmetic_exists_lem_828 : S.w d (a 0) = norm_le_lem (S.w d) a := artin_galois_eq_lem_8840 S a hO d 0
  have h_step_hyp_23284 : norm_le_lem (S.w d) a ≠ 0 := by rw [← core_arithmetic_exists_lem_828]; simpa using ha0
  have h1 : S.w d (A * polynomial_rings_eq_lem D S.δ0 c 0) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 * norm_le_lem (S.w d) a ^ 3 := by
    have e : A * polynomial_rings_eq_lem D S.δ0 c 0 =
        A * polynomial_rings_eq_lem D (S.δ d) c 0 - A * (polynomial_rings_eq_lem D (S.δ d) c 0 - polynomial_rings_eq_lem D S.δ0 c 0) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (hK d s hR) (le_of_lt (hK' d s)))
  have h2 : S.w d (A * (polynomial_rings_eq_lem D S.δ0 c 0 - (polynomial_rings_eq_lem D S.δ0 a 0 + a 0 ^ 3 * A))) <
      tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 * norm_le_lem (S.w d) a ^ 3 := by
    have hw0 : S.polynomial_rings_lt_lem_158 (A * (polynomial_rings_eq_lem D S.δ0 c 0 - (polynomial_rings_eq_lem D S.δ0 a 0 + a 0 ^ 3 * A))) <
        tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3 := by
      rw [map_mul, hF.1]
      calc tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 c 0 - (polynomial_rings_eq_lem D S.δ0 a 0 + a 0 ^ 3 * A))
          < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3) :=
            mul_lt_mul_of_pos_left (hM2 s 0) (zero_lt_iff.mpr h_mem_hyp_2608)
        _ = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3 := by rw [← mul_assoc, ← sq]
    obtain ⟨κ, hκ⟩ := S.scale A
    have h_le_hyp_5262 : S.polynomial_rings_lt_lem_158 (algebraMap K F κ) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := hκ.symm.trans hF.1
    have h_step_hyp_18804 : algebraMap K F κ ≠ 0 := fun h => h_mem_hyp_2608 (by rw [← h_le_hyp_5262, h, map_zero])
    have h_step_hyp_60974 : S.w d (algebraMap K F κ) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
      rw [← h_le_hyp_5262]
      exact prime_spectrum_fin_place_log_height_ne_zero_lem (by simpa using h_step_hyp_18804) (by simpa using h_step_hyp_18804) (S.size _ _)
        (by rw [S.const, S.prop_fld_810])
    have h_nat_deg_ne_zero_hyp_8 : algebraMap K F κ ^ 2 * a 0 ^ 3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ h_step_hyp_18804) (pow_ne_zero _ ha0)
    have h_tot_deg_le_hyp_34 : S.w d (algebraMap K F κ ^ 2 * a 0 ^ 3) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 * norm_le_lem (S.w d) a ^ 3 := by
      rw [map_mul, map_pow, map_pow, h_step_hyp_60974, core_arithmetic_exists_lem_828]
    have h_step_hyp_4904 : S.polynomial_rings_lt_lem_158 (algebraMap K F κ ^ 2 * a 0 ^ 3) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3 := by
      rw [map_mul, map_pow, map_pow, h_le_hyp_5262, h_mem_hyp_552 0]
    rw [← h_tot_deg_le_hyp_34]
    by_cases h_step_hyp_21172 : A * (polynomial_rings_eq_lem D S.δ0 c 0 - (polynomial_rings_eq_lem D S.δ0 a 0 + a 0 ^ 3 * A)) = 0
    · rw [h_step_hyp_21172, map_zero]; exact zero_lt_iff.mpr (by simpa using h_nat_deg_ne_zero_hyp_8)
    apply artin_galois_ne_zero_lem_478 (by simpa using h_nat_deg_ne_zero_hyp_8)
    rw [S.size, S.size]
    exact artin_galois_lt_lem_610 (by simpa using h_step_hyp_21172) (by simpa using h_nat_deg_ne_zero_hyp_8) (by rw [S.prop_fld_810, S.prop_fld_810])
      (h_step_hyp_4904 ▸ hw0)
  have h3 : S.w d (A * (polynomial_rings_eq_lem D S.δ0 a 0 + a 0 ^ 3 * A)) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 * norm_le_lem (S.w d) a ^ 3 := by
    have e : A * (polynomial_rings_eq_lem D S.δ0 a 0 + a 0 ^ 3 * A) =
        A * polynomial_rings_eq_lem D S.δ0 c 0 - A * (polynomial_rings_eq_lem D S.δ0 c 0 - (polynomial_rings_eq_lem D S.δ0 a 0 + a 0 ^ 3 * A)) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 (le_of_lt h2))
  have e : A * (polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3 + A) = A * (polynomial_rings_eq_lem D S.δ0 a 0 + a 0 ^ 3 * A) / a 0 ^ 3 := by
    field_simp
  rw [e, map_div₀, map_pow, core_arithmetic_exists_lem_828]
  exact (div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ h_step_hyp_23284))).mpr h3

theorem artin_galois_eq_lem_9898 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    matrixLinearDef_900 (γ * γ') = matrixLinearDef_900 γ + matrixLinearDef_900 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [matrixLinearDef_900, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul]
  rfl

theorem artin_galois_eq_zero_lem_580 : matrixLinearDef_900 (1 : Γ) = 0 := by
  have h := artin_galois_eq_lem_9898 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
  rw [mul_one] at h
  linarith

theorem artin_galois_prop_lem_1902 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a) (hC : ∀ d q, ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (hF : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ S.polynomial_rings_lt_lem_158 ((mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) - (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (hE : ∀ d, tensor_liouville_eq_lem D (S.w d) a = max (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3))) (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) →
      S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) - mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)) *
          max (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3))) (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 ∧
        S.w d 2 * max (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3))) (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) ^ 2 <
          tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 := by
  intro d s hR
  have hY : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have ht' := artin_galois_eq_lem_8840 S a hO d
  have hu := artin_galois_eq_lem_4828 (S.w d) z hz
  have h2 : S.w d 2 < 1 := by
    by_cases h_le_hyp_11598 : S.w d (2 : F) = 0
    · rw [h_le_hyp_11598]; exact zero_lt_one
    have h0 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by simpa using S.small
    have h_ne_zero_hyp_740 : (2 : F) ≠ 0 := fun h => h_le_hyp_11598 (by rw [h, map_zero])
    apply artin_galois_ne_zero_lem_478 one_ne_zero
    rw [S.size]
    have := artin_galois_lt_lem_610 (γ := S.polynomial_rings_lt_lem_158 (2 : F)) (γ' := S.polynomial_rings_lt_lem_158 1) (by simpa using h_ne_zero_hyp_740)
      (by simp) (by rw [S.prop_fld_810, S.prop_fld_810]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_hyp_27408 := (h_card_hyp_78 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs (2, s)).2 hR
  have hb := ht.1.2.2.2 d
  rw [h_step_hyp_27408.1, hB] at hb
  have hz2 : (polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) *
      tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s))) ^ 2 ≤
      IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) := by
    unfold IsCoreArithmeticLtPred20
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hnn : polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) *
      tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 := by
    have h4 : (polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) *
        tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s))) ^ 2 ≤ (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) ^ 2 := by
      rw [← pow_mul]; exact le_trans hz2 hb
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h4
  have IsSumExistsPred28 := artin_galois_le_lem_1384 D (S.w d) a z (norm_le_lem (S.w d) a) hu ht' (2, s)
  have coeff_ne_zero_of_val_lem := hs.ne
  have e : mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) - mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3) = mvpoly_poly_coeff_ne_zero_lem D a 1 2 / (a 1 * a 2) := by
    have h1 := coeff_ne_zero_of_val_lem 1
    have h2' := coeff_ne_zero_of_val_lem 2
    have h3 := coeff_ne_zero_of_val_lem 3
    simp only [mvpoly_poly_coeff_ne_zero_lem]
    field_simp
    ring
  have hAC : S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) - mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)) ≤
      polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) := by
    rw [e, map_div₀, map_mul, ht', ht', ← sq]
    simpa using IsSumExistsPred28
  have hep : tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) =
      max (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3))) (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) := by
    rw [(artin_galois_eq_lem_9020 D (S.w d) a z hu (2, s)).2, hE d]
  constructor
  · rw [← hep]
    exact le_trans (mul_le_mul_left hAC _) hnn
  · set M := max (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3))) (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) with h_step_hyp_22732
    have h_ne_zero_hyp_1368 : mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) ≠ 0 := by
      intro h0; apply hY; rw [← hF.1, h0, map_zero]
    have prop_fld_1538 : M ≠ 0 := by
      intro h0
      have : S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) ≤ 0 := h0 ▸ le_max_left _ _
      exact h_ne_zero_hyp_1368 ((S.w d).zero_iff.mp (le_antisymm this zero_le))
    have h_step_hyp_8770 : matrixLinearDef_900 M = matrixLinearDef_900 (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) := by
      rcases max_choice (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3))) (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)))
        with h | h
      · rw [h_step_hyp_22732, h, S.size, hF.1]
      · rw [h_step_hyp_22732, h, S.size, hF.2.1]
    by_cases h_le_hyp_11598 : (2 : F) = 0
    · rw [h_le_hyp_11598, map_zero, zero_mul]
      exact zero_lt_iff.mpr (pow_ne_zero 2 hY)
    have core_arithmetic_exists_lem_718 : S.w d (2 : F) ≠ 0 := by simpa using h_le_hyp_11598
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : matrixLinearDef_900 (S.w d 2) < 0 := by
      rw [S.size, ← artin_galois_eq_zero_lem_580]
      have h0 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by simpa using S.small
      have := artin_galois_lt_lem_610 (γ := S.polynomial_rings_lt_lem_158 (2 : F)) (γ' := S.polynomial_rings_lt_lem_158 1) (by simpa using h_le_hyp_11598)
        (by simp) (by rw [S.prop_fld_810, S.prop_fld_810]) (by simpa using h0)
      simpa using this
    apply artin_galois_ne_zero_lem_478 (pow_ne_zero 2 hY)
    rw [sq, sq, artin_galois_eq_lem_9898 core_arithmetic_exists_lem_718 (mul_ne_zero prop_fld_1538 prop_fld_1538),
      artin_galois_eq_lem_9898 prop_fld_1538 prop_fld_1538, artin_galois_eq_lem_9898 hY hY, h_step_hyp_8770]
    linarith

theorem artin_galois_eq_lem_9800 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) :
    ∃ g : F, tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 = S.polynomial_rings_lt_lem_158 g := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.polynomial_rings_lt_lem_158 (a i))
  have hk' : norm_le_lem S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 (a k) := hk
  refine ⟨(mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2 / a k ^ 2) ^ 2, ?_⟩
  have he : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) / norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 := by
    unfold tensor_liouville_eq_lem; rw [hq]
  rw [he, hk', map_pow, map_div₀, map_pow]

theorem artin_galois_lt_lem_914 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (hN : S.polynomial_rings_lt_lem_158 ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) * (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) :
    ∀ d, S.w d ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) * (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) <
      tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 := by
  intro d
  obtain ⟨g, hg⟩ := artin_galois_eq_lem_9800 S a
  have hpos : 0 < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 := lt_of_le_of_lt zero_le hN
  have hg0 : S.polynomial_rings_lt_lem_158 g ≠ 0 := by rw [← hg]; exact ne_of_gt hpos
  by_cases hx : (polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) ^ 2 +
      (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) * (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)) = 0
  · rw [hx, map_zero]; exact hpos
  rw [hg] at hN ⊢
  apply artin_galois_ne_zero_lem_478 hg0
  rw [S.size]
  exact artin_galois_lt_lem_610 (by simpa using hx) hg0 (by rw [S.prop_fld_810, S.prop_fld_810]) hN

theorem artin_galois_le_lem_2564 {F : Type} [Field F] (w : Valuation F Γ) (A C N : F) (e : Γ)
    (hAN : w (A * (N + A)) ≤ e ^ 2) (hAC : w (A - C) * max (w A) (w C) ≤ e ^ 2)
    (h_step_hyp_52646 : w (N ^ 2 + A * C) < e ^ 2) (h2 : w 2 * max (w A) (w C) ^ 2 < e ^ 2) :
    w (N * (N - A)) ≤ e ^ 2 ∧ w (N * (N - C)) ≤ e ^ 2 := by
  set v := max (w A) (w C) with h_step_hyp_52626
  have h_eq_hyp_6772 : ∀ x y z : F, w (x - y - z) ≤ max (max (w x) (w y)) (w z) := fun x y z =>
    le_trans (w.map_sub _ _) (max_le_max (w.map_sub _ _) le_rfl)
  by_cases core_arithmetic_eq_lem_15176 : v ≤ e
  · have ha : w A ≤ e := le_trans (le_max_left _ _) core_arithmetic_eq_lem_15176
    have hc : w C ≤ e := le_trans (le_max_right _ _) core_arithmetic_eq_lem_15176
    have h_step_hyp_32816 : w (A * C) ≤ e ^ 2 := by
      rw [w.map_mul, sq]; exact mul_le_mul' ha hc
    have hN2 : w N ^ 2 ≤ e ^ 2 := by
      have h : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
      rw [← w.map_pow, h]
      exact le_trans (w.map_sub _ _) (max_le h_step_hyp_52646.le h_step_hyp_32816)
    have hn : w N ≤ e := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2
    constructor
    · rw [w.map_mul, sq]
      exact mul_le_mul' hn (le_trans (w.map_sub _ _) (max_le hn ha))
    · rw [w.map_mul, sq]
      exact mul_le_mul' hn (le_trans (w.map_sub _ _) (max_le hn hc))
  · have hv' : e < v := lt_of_not_ge core_arithmetic_eq_lem_15176
    have hE : e ^ 2 < v ^ 2 := pow_lt_pow_left₀ hv' zero_le two_ne_zero
    have hsub : w (A - C) < v := by
      by_contra h
      rw [not_lt] at h
      have : v * v ≤ e ^ 2 := le_trans (mul_le_mul_of_nonneg_right h zero_le) hAC
      rw [← sq] at this
      exact absurd hE (not_lt.2 this)
    have hac : w A = v ∧ w C = v := by
      rcases lt_trichotomy (w A) (w C) with h | h | h
      · have h1 : w (A - C) = w C := w.map_sub_eq_of_lt_right h
        have h2 : v = w C := max_eq_right h.le
        rw [h1, ← h2] at hsub; exact absurd hsub (lt_irrefl _)
      · exact ⟨by rw [h_step_hyp_52626, h, max_self], by rw [h_step_hyp_52626, h, max_self]⟩
      · have h1 : w (A - C) = w A := w.map_sub_eq_of_lt_left h
        have h2 : v = w A := max_eq_left h.le
        rw [h1, ← h2] at hsub; exact absurd hsub (lt_irrefl _)
    obtain ⟨ha, hc⟩ := hac
    have h_step_hyp_9522 : w (A * C) = v ^ 2 := by rw [w.map_mul, ha, hc, sq]
    have hN2 : w N ^ 2 = v ^ 2 := by
      have h : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
      rw [← w.map_pow, h, w.map_sub_eq_of_lt_right (by rw [h_step_hyp_9522]; exact lt_trans h_step_hyp_52646 hE), h_step_hyp_9522]
    have hN : w N = v := le_antisymm
      ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2.le)
      ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2.ge)
    have h_mem_hyp_2742 : w (N * (N + A)) ≤ e ^ 2 := by
      rw [w.map_mul, hN, ← ha, ← w.map_mul]; exact hAN
    have h2' : ∀ X : F, w X = v → w (2 * N * X) < e ^ 2 := by
      intro X hX
      rw [w.map_mul, w.map_mul, hN, hX, mul_assoc, ← sq]; exact h2
    constructor
    · have h : N * (N - A) = N * (N + A) - 2 * N * A := by ring
      rw [h]
      exact le_trans (w.map_sub _ _) (max_le h_mem_hyp_2742 (h2' A ha).le)
    · have h : N * (N - C) = N * (N + A) - N * (A - C) - 2 * N * C := by ring
      have hm : w (N * (A - C)) ≤ e ^ 2 := by
        rw [w.map_mul, hN, mul_comm]; exact hAC
      rw [h]
      exact le_trans (h_eq_hyp_6772 _ _ _) (max_le (max_le h_mem_hyp_2742 hm) (h2' C hc).le)

end ArtinGaloisNs3188

theorem artin_galois_prop_lem_2330 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a) (hC : ∀ d q, ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (hN : S.polynomial_rings_lt_lem_158 ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) * (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (hM2 : ∀ s k, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) k - (polynomial_rings_eq_lem D S.δ0 a 0 + a 0 ^ 3 * (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)))) <
      tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3)
    (hF : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ S.polynomial_rings_lt_lem_158 ((mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) - (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (hE : ∀ d, tensor_liouville_eq_lem D (S.w d) a = max (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3))) (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) → S.w d ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) * ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) - (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)))) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 ∧ S.w d ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) * ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) - (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)))) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 := by
  intro d s hR
  obtain ⟨h1, h2⟩ := ArtinGaloisNs3188.artin_galois_prop_lem_1902 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB
    hO hC hF hE d s hR
  exact ArtinGaloisNs3188.artin_galois_le_lem_2564 (S.w d) _ _ _ _
    (ArtinGaloisNs3188.artin_galois_prop_lem_1960 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO hC hF hE hM2
      (ArtinGaloisNs3188.artin_galois_prop_lem_198 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO hC hF hE)
      (ArtinGaloisNs3188.artin_galois_prop_lem_820 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO hC hF hE)
      d s hR)
    h1 (ArtinGaloisNs3188.artin_galois_lt_lem_914 S a hN d) h2

theorem artin_galois_eq_lem_1628 {x y : Γ} (h : x ^ 2 = y ^ 2) : x = y :=
  (pow_left_strictMonoOn₀ (M₀ := Γ) two_ne_zero).injOn (by simp) (by simp) h

theorem artin_galois_lt_lem_276 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ < matrixLinearDef_900 γ') :
    γ < γ' := by
  rw [coeff_eq_lem_156 h, coeff_eq_lem_156 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem artin_galois_lt_lem_272 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) {g h : F} (hh : h ≠ 0)
    (hlt : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) (d : S.Dir) : S.w d g < S.w d h := by
  have hd : S.w d h ≠ 0 := (S.w d).ne_zero_iff.mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact lt_of_le_of_ne zero_le' (Ne.symm hd)
  have h0 : S.polynomial_rings_lt_lem_158 h ≠ 0 := S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hh
  have matrixLinearDef_936 : S.polynomial_rings_lt_lem_158 g ≠ 0 := S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hg
  have hl : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g) < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 h) := by
    by_contra H
    rcases (not_lt.mp H).lt_or_eq with H | H
    · exact absurd hlt (not_lt.mpr (artin_galois_lt_lem_276 h0 matrixLinearDef_936 H).le)
    · exact absurd hlt (by rw [prime_spectrum_fin_place_log_height_ne_zero_lem h0 matrixLinearDef_936 H (by rw [S.prop_fld_810, S.prop_fld_810])]; exact lt_irrefl _)
  exact artin_galois_lt_lem_276 ((S.w d).ne_zero_iff.mpr hg) hd
    (by rw [S.size, S.size]; exact hl)

theorem artin_galois_eq_lem_3246 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) {g : F} (hg : g ≠ 0)
    (hle : ∀ d, S.w d g ≤ S.polynomial_rings_lt_lem_158 g) (d : S.Dir) : S.w d g = S.polynomial_rings_lt_lem_158 g :=
  artin_galois_eq_lem_9292 S (S.polynomial_rings_lt_lem_158 g) (S.polynomial_rings_lt_lem_158.ne_zero_iff.mpr hg) (S.prop_fld_810 g) (fun d => S.w d g)
    (fun d => (S.w d).ne_zero_iff.mpr hg) hle (fun d => S.size d g) g hg rfl
    (fun _ => le_rfl) d

theorem artin_galois_lt_lem_366 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {x : F} {b : Γ} (hb : 0 < b) (hx : v x ≤ b) : v (2 * x) < b := by
  rw [map_mul]
  calc v 2 * v x ≤ v 2 * b := mul_le_mul_of_nonneg_left hx zero_le'
    _ < 1 * b := mul_lt_mul_of_pos_right h2 hb
    _ = b := one_mul b

theorem artin_galois_eq_lem_6028 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {N X Y : F} {e : Γ} (he : 0 < e) (hX : v X = e) (hY : v Y = e) (hXY : v (X - Y) = e)
    (hN : v (N ^ 2 + X * Y) < e ^ 2) (hNe : v N = e) : v (Y + N) = e := by
  have hle : v (Y + N) ≤ e := (Valuation.map_add _ _ _).trans (by rw [hY, hNe, max_self])
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have h_ideal_eq_hyp_24 : v (N - Y) ≤ e := (Valuation.map_sub _ _ _).trans (by rw [hY, hNe, max_self])
  have mvpoly_poly_tot_deg_le_lem_206 : v ((Y + N) * (N - Y)) < e ^ 2 := by
    rw [map_mul, sq]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt h_ideal_eq_hyp_24 zero_le' he
  have coreArithmeticDef_2274 : Y * (Y + X) = (N ^ 2 + X * Y) - (Y + N) * (N - Y) := by ring
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : v (Y * (Y + X)) < e ^ 2 := by
    rw [coreArithmeticDef_2274]; exact Valuation.map_sub_lt _ hN mvpoly_poly_tot_deg_le_lem_206
  have hYX : v (Y + X) < e := by
    by_contra H
    rw [map_mul, hY, sq] at polynomial_rings_eq_of_mvpoly_poly_lem_560
    exact absurd polynomial_rings_eq_of_mvpoly_poly_lem_560 (not_lt.mpr (mul_le_mul_of_nonneg_left (not_lt.mp H) zero_le'))
  have h_step_hyp_60098 : X - Y = (Y + X) - 2 * Y := by ring
  have : v (X - Y) < e := by
    rw [h_step_hyp_60098]; exact Valuation.map_sub_lt _ hYX (artin_galois_lt_lem_366 v h2 he hY.le)
  rw [hXY] at this
  exact lt_irrefl _ this

theorem artin_galois_lt_lem_338 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {N A C : F} {e : Γ} (hA : v A = e) (hC : v C = e) (hAC : v (A - C) = e)
    (hN : v (N ^ 2 + A * C) < e ^ 2) :
    v N = e ∧ v (N * (N - A)) = e ^ 2 ∧ v (N * (N - C)) = e ^ 2 ∧
      v (N * (N - A) + N * (N - C)) = e ^ 2 ∧ v (N ^ 2 * (N ^ 2 - A * C)) < e ^ 4 := by
  have he : e ≠ 0 := by
    rintro rfl
    simp at hN
  have he0 : 0 < e := lt_of_le_of_ne zero_le' (Ne.symm he)
  have matrix_linear_eq_lem_6442 : 0 < e ^ 2 := pow_pos he0 2
  have h_step_hyp_35098 : v (A * C) = e ^ 2 := by rw [map_mul, hA, hC, sq]
  have hN2 : v (N ^ 2) = e ^ 2 := by
    have coreArithmeticDef_2274 : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
    rw [coreArithmeticDef_2274, Valuation.map_sub_eq_of_lt_right _ (by rw [h_step_hyp_35098]; exact hN), h_step_hyp_35098]
  have hNe : v N = e := artin_galois_eq_lem_1628 (by rw [← map_pow, hN2])
  have h_det_le_hyp : v (C + N) = e := artin_galois_eq_lem_6028 v h2 he0 hA hC hAC hN hNe
  have hAN : v (A + N) = e := by
    refine artin_galois_eq_lem_6028 v h2 he0 hC hA ?_ (by rw [mul_comm]; exact hN) hNe
    rw [Valuation.map_sub_swap]; exact hAC
  have hs1 : v (N * (N - A)) = e ^ 2 := by
    have coreArithmeticDef_2274 : N * (N - A) = (N ^ 2 + A * C) - A * (C + N) := by ring
    have core_arithmetic_eq_lem_15176 : v (A * (C + N)) = e ^ 2 := by rw [map_mul, hA, h_det_le_hyp, sq]
    rw [coreArithmeticDef_2274, Valuation.map_sub_eq_of_lt_right _ (by rw [core_arithmetic_eq_lem_15176]; exact hN), core_arithmetic_eq_lem_15176]
  have det_eq_lem_132 : v (N * (N - C)) = e ^ 2 := by
    have coreArithmeticDef_2274 : N * (N - C) = (N ^ 2 + A * C) - C * (A + N) := by ring
    have core_arithmetic_eq_lem_15176 : v (C * (A + N)) = e ^ 2 := by rw [map_mul, hC, hAN, sq]
    rw [coreArithmeticDef_2274, Valuation.map_sub_eq_of_lt_right _ (by rw [core_arithmetic_eq_lem_15176]; exact hN), core_arithmetic_eq_lem_15176]
  have ht : v (N * (N - A) + N * (N - C)) = e ^ 2 := by
    have coreArithmeticDef_2274 : N * (N - A) + N * (N - C) = N * ((A - C) + 2 * (N - A)) := by ring
    have h_mem_hyp_2742 : v (N - A) ≤ e := (Valuation.map_sub _ _ _).trans (by rw [hA, hNe, max_self])
    rw [coreArithmeticDef_2274, map_mul, Valuation.map_add_eq_of_lt_left _
      (by rw [hAC]; exact artin_galois_lt_lem_366 v h2 he0 h_mem_hyp_2742), hNe, hAC, sq]
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : v (N ^ 2 - A * C) < e ^ 2 := by
    have coreArithmeticDef_2274 : N ^ 2 - A * C = (N ^ 2 + A * C) - 2 * (A * C) := by ring
    rw [coreArithmeticDef_2274]
    exact Valuation.map_sub_lt _ hN (artin_galois_lt_lem_366 v h2 matrix_linear_eq_lem_6442 h_step_hyp_35098.le)
  refine ⟨hNe, hs1, det_eq_lem_132, ht, ?_⟩
  rw [map_mul, hN2, show e ^ 4 = e ^ 2 * e ^ 2 by rw [← pow_add]]
  exact mul_lt_mul_of_pos_left polynomial_rings_eq_of_mvpoly_poly_lem_560 matrix_linear_eq_lem_6442

theorem artin_galois_eq_lem_9068 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (h2 : S.polynomial_rings_lt_lem_158 2 < 1) {N A C : F} {e : Γ}
    (hA : S.polynomial_rings_lt_lem_158 A = e) (hC : S.polynomial_rings_lt_lem_158 C = e) (hAC : S.polynomial_rings_lt_lem_158 (A - C) = e)
    (hN : S.polynomial_rings_lt_lem_158 (N ^ 2 + A * C) < e ^ 2)
    (hS : ∀ d, S.w d (N * (N - A)) ≤ e ^ 2 ∧ S.w d (N * (N - C)) ≤ e ^ 2) (d : S.Dir) :
    S.w d A = e ∧ S.w d C = e ∧ S.w d (A - C) = e := by
  obtain ⟨hNe, h1, h2', ht, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := artin_galois_lt_lem_338 S.polynomial_rings_lt_lem_158 h2 hA hC hAC hN
  have he : e ≠ 0 := by
    rintro rfl
    simp at hN
  have he0 : 0 < e := lt_of_le_of_ne zero_le' (Ne.symm he)
  have val_fld_4070 : N ≠ 0 := S.polynomial_rings_lt_lem_158.ne_zero_iff.mp (by rw [hNe]; exact he)
  have coeff_ne_zero_of_val_lem : ∀ {g : F}, S.polynomial_rings_lt_lem_158 g = e ^ 2 → g ≠ 0 := fun hg =>
    S.polynomial_rings_lt_lem_158.ne_zero_iff.mp (by rw [hg]; exact pow_ne_zero 2 he)
  have hs1 : ∀ d, S.w d (N * (N - A)) = e ^ 2 := fun d => by
    rw [← h1]; exact artin_galois_eq_lem_3246 S (coeff_ne_zero_of_val_lem h1) (fun d => by rw [h1]; exact (hS d).1) d
  have det_eq_lem_132 : ∀ d, S.w d (N * (N - C)) = e ^ 2 := fun d => by
    rw [← h2']; exact artin_galois_eq_lem_3246 S (coeff_ne_zero_of_val_lem h2') (fun d => by rw [h2']; exact (hS d).2) d
  have hst : ∀ d, S.w d (N * (N - A) + N * (N - C)) = e ^ 2 := fun d => by
    rw [← ht]
    refine artin_galois_eq_lem_3246 S (coeff_ne_zero_of_val_lem ht) (fun d => ?_) d
    rw [ht]
    exact (Valuation.map_add _ _ _).trans (by rw [hs1, det_eq_lem_132, max_self])
  have hpr : ∀ d, S.w d (N * (N - A) * (N * (N - C))) = e ^ 4 := fun d => by
    rw [map_mul, hs1, det_eq_lem_132, ← pow_add]
  have h_tot_deg_le_hyp_6 : ∀ d, S.w d N = e := fun d => by
    have hlt : S.w d (N ^ 2 * (N ^ 2 - A * C)) < S.w d (N * (N - A) * (N * (N - C))) :=
      artin_galois_lt_lem_272 S (coeff_ne_zero_of_val_lem h1 |> fun h => mul_ne_zero h (coeff_ne_zero_of_val_lem h2'))
        (by rw [map_mul S.polynomial_rings_lt_lem_158 (N * (N - A)), h1, h2', ← pow_add]; exact polynomial_rings_eq_of_mvpoly_poly_lem_560) d
    have coreArithmeticDef_2274 : (N * (N - A) + N * (N - C)) * N ^ 2 =
        N * (N - A) * (N * (N - C)) + N ^ 2 * (N ^ 2 - A * C) := by ring
    have core_arithmetic_eq_lem_15176 := congrArg (S.w d) coreArithmeticDef_2274
    rw [Valuation.map_add_eq_of_lt_left _ hlt, hpr, map_mul, hst,
      show e ^ 4 = e ^ 2 * e ^ 2 by rw [← pow_add]] at core_arithmetic_eq_lem_15176
    exact artin_galois_eq_lem_1628 (by rw [← map_pow]; exact mul_left_cancel₀ (pow_ne_zero 2 he) core_arithmetic_eq_lem_15176)
  have hq : ∀ d {s : F}, S.w d s ≤ e ^ 2 → S.w d (s * N⁻¹) ≤ e := fun d s hs => by
    rw [map_mul, map_inv₀, h_tot_deg_le_hyp_6]
    calc S.w d s * e⁻¹ ≤ e ^ 2 * e⁻¹ := mul_le_mul_of_nonneg_right hs zero_le'
      _ = e := by rw [sq, mul_assoc, mul_inv_cancel₀ he, mul_one]
  have h_eq_hyp_76 : ∀ d, S.w d A ≤ S.polynomial_rings_lt_lem_158 A := fun d => by
    have coreArithmeticDef_2274 : A = N - N * (N - A) * N⁻¹ := by field_simp; ring
    rw [hA, coreArithmeticDef_2274]
    exact (Valuation.map_sub _ _ _).trans (max_le (h_tot_deg_le_hyp_6 d).le (hq d (hs1 d).le))
  have h_le_hyp_9172 : ∀ d, S.w d C ≤ S.polynomial_rings_lt_lem_158 C := fun d => by
    have coreArithmeticDef_2274 : C = N - N * (N - C) * N⁻¹ := by field_simp; ring
    rw [hC, coreArithmeticDef_2274]
    exact (Valuation.map_sub _ _ _).trans (max_le (h_tot_deg_le_hyp_6 d).le (hq d (det_eq_lem_132 d).le))
  have h_prod_le_hyp_10 : ∀ d, S.w d (A - C) ≤ S.polynomial_rings_lt_lem_158 (A - C) := fun d => by
    have coreArithmeticDef_2274 : A - C = (N * (N - C) - N * (N - A)) * N⁻¹ := by field_simp; ring
    rw [hAC, coreArithmeticDef_2274]
    exact hq d ((Valuation.map_sub _ _ _).trans (by rw [hs1, det_eq_lem_132, max_self]))
  have n0 : ∀ {g : F}, S.polynomial_rings_lt_lem_158 g = e → g ≠ 0 := fun hg =>
    S.polynomial_rings_lt_lem_158.ne_zero_iff.mp (by rw [hg]; exact he)
  exact ⟨(artin_galois_eq_lem_3246 S (n0 hA) h_eq_hyp_76 d).trans hA,
    (artin_galois_eq_lem_3246 S (n0 hC) h_le_hyp_9172 d).trans hC,
    (artin_galois_eq_lem_3246 S (n0 hAC) h_prod_le_hyp_10 d).trans hAC⟩

theorem artin_galois_prop_lem_184 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a) (hC : ∀ d q, ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (hN : S.polynomial_rings_lt_lem_158 ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) * (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (hF : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ S.polynomial_rings_lt_lem_158 ((mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) - (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (hS : ∀ d, S.w d ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) * ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) - (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)))) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 ∧ S.w d ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) * ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) - (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)))) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) :
    ∀ d (f : Fin 3), S.w d (![mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3), mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3), mvpoly_poly_coeff_ne_zero_lem D a 1 2 / (a 1 * a 2)] f) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have hm := artin_galois_eq_lem_9068 S h2 hF.1 hF.2.1 hF.2.2 hN hS
  have h12 : mvpoly_poly_coeff_ne_zero_lem D a 1 2 / (a 1 * a 2) =
      mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) - mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3) := by
    have := hs.ne 1
    have := hs.ne 2
    have := hs.ne 3
    simp only [mvpoly_poly_coeff_ne_zero_lem]
    field_simp
    ring
  intro d f
  fin_cases f
  · exact (hm d).2.1
  · exact (hm d).1
  · show S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 2 / (a 1 * a 2)) = _
    rw [h12]
    exact (hm d).2.2

end ArtinGaloisNs1782

theorem artin_galois_prop_lem_2138 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a) (hC : ∀ d q, ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) :
    ∀ d, (∀ q, ¬ CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ∧ X ^ 2 ≤ tensor_liouville_eq_lem D (S.w d) a ^ 4 := by
  have hN := ArtinGaloisNs1782.artin_galois_prop_lem_330 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO hC
  have hM := ArtinGaloisNs1782.artin_galois_prop_lem_734 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO hC
  have hM2 := ArtinGaloisNs1782.artin_galois_prop_lem_692 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO hC hM
  have hF := ArtinGaloisNs1782.artin_galois_prop_lem_2870 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO hC hN hM hM2
  have hE := ArtinGaloisNs1782.artin_galois_prop_lem_2926 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO hC hF
  have hS : ∀ d, S.w d ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) * ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) - (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)))) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 ∧
      S.w d ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) * ((polynomial_rings_eq_lem D S.δ0 a 0 / a 0 ^ 3) - (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)))) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 := by
    intro d
    by_cases h : ∃ q, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)
    · obtain ⟨⟨i, s⟩, hq⟩ := h
      by_cases hi : i = 2
      · subst hi
        exact ArtinGaloisNs1782.artin_galois_prop_lem_2330 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO hC hN hM2 hF hE d s hq
      · exact ArtinGaloisNs1782.artin_galois_prop_lem_2930 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO hC hN hM hF hE d (i, s) hi hq
    · exact ArtinGaloisNs1782.artin_galois_prop_lem_2826 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO hC d (fun q hq => h ⟨q, hq⟩)
  have hL := ArtinGaloisNs1782.artin_galois_prop_lem_184 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO hC hN hF hS
  have hR := artin_galois_prop_lem_1684 h_card_hyp_78 D S a z X hz hs ht hB hO hC hL
  exact fun d => ⟨hR d, artin_galois_le_lem_3132 S a _ X ht hB hO hC hR d⟩

theorem artin_galois_lt_lem_384 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (g : F) (hg : g ≠ 0)
    (hd : ∀ d, S.w d g ≤ S.polynomial_rings_lt_lem_158 g) :
    ∃ κ : K, S.polynomial_rings_lt_lem_158 (algebraMap K F κ) = S.polynomial_rings_lt_lem_158 g ∧ S.polynomial_rings_lt_lem_158 (g - algebraMap K F κ) < S.polynomial_rings_lt_lem_158 g := by
  obtain ⟨c, hc⟩ := S.scale g
  have hg0 : S.polynomial_rings_lt_lem_158 g ≠ 0 := by simpa using hg
  have hC : algebraMap K F c ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact hg0 hc
  have val_fld_5594 : S.polynomial_rings_lt_lem_158 (algebraMap K F c) ≠ 0 := by simpa using hC
  have h_deriv_hyp_20 : ∀ d, S.w d (algebraMap K F c) = S.polynomial_rings_lt_lem_158 (algebraMap K F c) := fun d =>
    prime_spectrum_fin_place_log_height_ne_zero_lem (by simpa using hC) val_fld_5594 (S.size d _) (by rw [S.const d c, S.prop_fld_810])
  have hpos : 0 < S.polynomial_rings_lt_lem_158 (algebraMap K F c) := zero_lt_iff.mpr val_fld_5594
  obtain ⟨c', hc'⟩ := S.regular (g / algebraMap K F c) fun d => by
    rw [map_div₀, h_deriv_hyp_20, ← hc, div_le_one₀ (by rw [hc]; exact hpos)]
    exact hd d
  have h1 : S.polynomial_rings_lt_lem_158 (g / algebraMap K F c) = 1 := by
    rw [map_div₀, ← hc, div_self hg0]
  have h2 : S.polynomial_rings_lt_lem_158 (algebraMap K F c') = 1 := by
    have e : algebraMap K F c' =
        g / algebraMap K F c - (g / algebraMap K F c - algebraMap K F c') := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [h1]; exact hc'), h1]
  refine ⟨c * c', ?_, ?_⟩
  · rw [map_mul, map_mul, h2, mul_one, hc]
  · have e : g - algebraMap K F (c * c') =
        (g / algebraMap K F c - algebraMap K F c') * algebraMap K F c := by
      rw [map_mul]; field_simp
    rw [e, map_mul, hc]
    exact mul_lt_of_lt_one_left hpos hc'

theorem artin_galois_eq_lem_2182 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (hN : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0)
    (hP : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (hR : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (hQ : S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (hd : ∀ d, S.w d ((a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4)) ≤ 1) :
    ∃ c : K, S.polynomial_rings_lt_lem_158 (algebraMap K F c) = 1 ∧ S.polynomial_rings_lt_lem_158 (algebraMap K F c - 1) = 1 ∧
      S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
        norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 := by
  have val_fld_5996 : norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have h_step_hyp_14068 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h; rw [h, map_zero] at hR; exact val_fld_5996 hR.symm
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
    intro h; rw [h, map_zero] at hP; exact val_fld_5996 hP.symm
  set g := (a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) with h_step_hyp_50890
  have hg1 : S.polynomial_rings_lt_lem_158 g = 1 := by rw [h_step_hyp_50890, map_div₀, hP, hR, div_self val_fld_5996]
  obtain ⟨κ, hκ, h_eq_hyp_3734⟩ := artin_galois_lt_lem_384 S g (div_ne_zero hP0 h_step_hyp_14068)
    (fun d => by rw [hg1]; exact hd d)
  rw [hg1] at hκ h_eq_hyp_3734
  have h_step_hyp_16280 : S.polynomial_rings_lt_lem_158 (g - 1) = 1 := by
    have e : g - 1 = -(a 1 ^ 4 - a 2 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) := by
      rw [h_step_hyp_50890]; field_simp; ring
    rw [e, map_div₀, Valuation.map_neg, hQ, hR, div_self val_fld_5996]
  refine ⟨κ, hκ, ?_, hR, ?_⟩
  · have e : algebraMap K F κ - 1 = -(g - algebraMap K F κ) + (g - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [Valuation.map_neg, h_step_hyp_16280]; exact h_eq_hyp_3734),
      h_step_hyp_16280]
  · have e : (a 0 ^ 4 - a 1 ^ 4) - algebraMap K F κ * (a 0 ^ 4 - a 2 ^ 4) =
        (g - algebraMap K F κ) * (a 0 ^ 4 - a 2 ^ 4) := by
      rw [h_step_hyp_50890]; field_simp
    rw [e, map_mul, hR]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr val_fld_5996) h_eq_hyp_3734

theorem artin_galois_ne_lem_126 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (hs : CoreArithmeticOneNs D a)
    (h : ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧
      ∀ d, S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) :
    ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → ∃ κ : K,
      S.polynomial_rings_lt_lem_158 (algebraMap K F κ) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧
      S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - algebraMap K F κ) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
  intro i j hij hi hj
  obtain ⟨h0, hd⟩ := h i j hij hi hj
  have coeff_ne_zero_of_val_lem : mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) ≠ 0 :=
    div_ne_zero (hs.core_arithmetic_exists_lem_1016 i j hij) (mul_ne_zero (hs.ne i) (hs.ne j))
  obtain ⟨κ, hκ, h_eq_hyp_3734⟩ := artin_galois_lt_lem_384 S _ coeff_ne_zero_of_val_lem (fun d => by rw [h0]; exact hd d)
  exact ⟨κ, hκ.trans h0, h0 ▸ h_eq_hyp_3734⟩

namespace ArtinGaloisNs1156

theorem artin_galois_eq_lem_9544 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ IsCoreArithmeticEqPred w c < 1) : max (w (c 0)) (w (c 1)) = norm_le_lem w c := by
  have hle : max (w (c 0)) (w (c 1)) ≤ norm_le_lem w c :=
    max_le (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1))
  by_cases h0 : norm_le_lem w c = 0
  · exfalso
    apply h
    simp only [IsCoreArithmeticEqPred, h0, div_zero]
    exact zero_lt_one
  · refine le_antisymm hle ?_
    have h1 := not_lt.mp h
    unfold IsCoreArithmeticEqPred at h1
    exact (one_le_div₀ (zero_lt_iff.mpr h0)).mp h1

theorem artin_galois_eq_lem_2124 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_le_lem w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  simp only [norm_le_lem]
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from by decide]
  simp [Finset.sup_insert, max_assoc]

theorem artin_galois_eq_lem_6016 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F)
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have h_dvd_hyp_98 : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, h, Valuation.map_neg, map_one, one_pow]
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h_dvd_hyp_98

theorem artin_galois_prop_lem_1534 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X)
    (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a) :
    (∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a) ∧
    X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 ∧ matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧
    ∀ k, derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 := by
  set ζ := algebraMap K F z with hζ
  have hu : S.polynomial_rings_lt_lem_158 ζ = 1 :=
    artin_galois_eq_lem_6016 S.polynomial_rings_lt_lem_158 ζ (by rw [hζ, ← map_pow, hz, map_neg, map_one])
  have hA' : ¬ ∃ q, IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ q) < 1 := fun ⟨q, hq⟩ => hA q hq
  have hq : ∀ q, max (S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ q 0)) (S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ q 1)) = norm_le_lem S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ q) :=
    fun q => artin_galois_eq_lem_9544 S.polynomial_rings_lt_lem_158 _ (hA q)
  have key : ∀ q, norm_le_lem S.polynomial_rings_lt_lem_158 a ≤ max (S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ q 0)) (S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ q 1)) := by
    intro q
    rw [hq q, artin_galois_eq_lem_2124 S.polynomial_rings_lt_lem_158 a, artin_galois_eq_lem_2124 S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a ζ q)]
    rcases q with ⟨i, s⟩
    simp only [max_le_iff]
    fin_cases i <;> cases s <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, hu, le_max_iff]
  have hle : ∀ i j, max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a := fun i j =>
    max_le (Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (a i)) (Finset.mem_univ i))
      (Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (a i)) (Finset.mem_univ j))
  have linear_recurrence_eq_lem_486 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≤ max (S.polynomial_rings_lt_lem_158 (a 0)) (S.polynomial_rings_lt_lem_158 (a 1)) := by
    simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, hu] using key (0, false)
  have linear_recurrence_eq_lem_500 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≤ max (S.polynomial_rings_lt_lem_158 (a 2)) (S.polynomial_rings_lt_lem_158 (a 3)) := by
    simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, hu] using key (0, true)
  have linear_recurrence_eq_lem_320 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≤ max (S.polynomial_rings_lt_lem_158 (a 0)) (S.polynomial_rings_lt_lem_158 (a 2)) := by
    simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, hu] using key (1, false)
  have linear_recurrence_eq_lem_844 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≤ max (S.polynomial_rings_lt_lem_158 (a 1)) (S.polynomial_rings_lt_lem_158 (a 3)) := by
    simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, hu] using key (1, true)
  have linear_recurrence_eq_lem_372 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≤ max (S.polynomial_rings_lt_lem_158 (a 0)) (S.polynomial_rings_lt_lem_158 (a 3)) := by
    simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, hu] using key (2, false)
  have core_arithmetic_le_of_matrix_zmod_lem : norm_le_lem S.polynomial_rings_lt_lem_158 a ≤ max (S.polynomial_rings_lt_lem_158 (a 2)) (S.polynomial_rings_lt_lem_158 (a 1)) := by
    simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, hu] using key (2, true)
  have hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 :=
    (pow_left_inj₀ zero_le zero_le two_ne_zero).mp (by rw [hB, ← pow_mul])
  have hxi : IsCoreArithmeticExistsPred278 D S.polynomial_rings_lt_lem_158 S.δ0 a ζ = max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) ^ 4 := by
    unfold IsCoreArithmeticExistsPred278
    rw [dite_eq_right ho.1, dite_eq_right hA']
  have hmax : max (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a :=
    (pow_left_inj₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp (by rw [← hxi, ho.2.1, hB])
  have abs_exists_lem_488 : matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a ζ = coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 a := by
    unfold matrix_linear_eq_lem_166
    rw [dite_eq_right ho.1, dite_eq_right hA']
  have hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
    rw [← hmax]
    exact le_max_right _ _
  have hij : ∀ i j, i ≠ j → norm_le_lem S.polynomial_rings_lt_lem_158 a ≤ max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact linear_recurrence_eq_lem_486 | exact linear_recurrence_eq_lem_500 | exact linear_recurrence_eq_lem_320 | exact linear_recurrence_eq_lem_844 | exact linear_recurrence_eq_lem_372 | exact core_arithmetic_le_of_matrix_zmod_lem
      | exact linear_recurrence_eq_lem_486.trans_eq (max_comm _ _) | exact linear_recurrence_eq_lem_500.trans_eq (max_comm _ _)
      | exact linear_recurrence_eq_lem_320.trans_eq (max_comm _ _) | exact linear_recurrence_eq_lem_844.trans_eq (max_comm _ _)
      | exact linear_recurrence_eq_lem_372.trans_eq (max_comm _ _) | exact core_arithmetic_le_of_matrix_zmod_lem.trans_eq (max_comm _ _)
  refine ⟨fun i j h => le_antisymm (hle i j) (hij i j h), hX, hjm, fun k => ?_⟩
  calc derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) ≤ coreArithmeticDef_458 D S.polynomial_rings_lt_lem_158 S.δ0 a :=
          Finset.le_sup (f := fun k => derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a)) (Finset.mem_univ k)
      _ = matrix_linear_eq_lem_166 D S.polynomial_rings_lt_lem_158 S.δ0 a ζ := abs_exists_lem_488.symm
      _ ≤ S.polynomial_rings_lt_lem_158 2 * X := ho.2.2
      _ = S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 := by rw [hX]

theorem artin_galois_eq_lem_6528 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (n m h P R q g : F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (hP : P = b 0 ^ 4 - b 1 ^ 4) (hR : R = b 0 ^ 4 - b 2 ^ 4) (hq : q = mvpoly_poly_coeff_ne_zero_lem D b 1 3)
    (hg : g = h + P * R) (hm : b 0 ^ 7 * m = h * q - b 2 ^ 7 * n) :
    b 2 ^ 6 * (n * R + P * (b 2 * q)) ^ 2 =
      2 * (-(b 2 ^ 10 * b 0 ^ 4 * n ^ 2) + b 2 ^ 6 * n * R * P * (b 2 * q) +
        h * q * b 2 ^ 7 * n + P * R * g * q ^ 2 + q ^ 2 * P * b 0 ^ 4 * (P * b 2 ^ 4 - b 0 ^ 8)) -
      q ^ 2 * g ^ 2 + b 0 ^ 8 * b 2 ^ 6 * (n ^ 2 + b 2 * q * (b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 3)) +
      b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 3 1 * mvpoly_poly_coeff_ne_zero_lem D b 0 1) := by
  have e1 : b 0 ^ 14 * m ^ 2 = (h * q - b 2 ^ 7 * n) ^ 2 := by rw [← hm]; ring
  rw [show b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 3 1 * mvpoly_poly_coeff_ne_zero_lem D b 0 1) =
    b 0 ^ 14 * m ^ 2 + b 0 ^ 14 * (b 3 * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 3 1 * mvpoly_poly_coeff_ne_zero_lem D b 0 1) by ring, e1]
  subst hP hR hq hg
  simp only [mvpoly_poly_coeff_ne_zero_lem]
  linear_combination
    (b 0 ^ 8 * b 1 * (b 1 * D (b 3) - b 3 * D (b 1)) * D (b 3)) * heq -
    (b 0 ^ 8 * b 1 * (b 1 * D (b 3) - b 3 * D (b 1)) * b 3) * hD

theorem artin_galois_prop_lem_1828 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (n m h : F) (N E : Γ)
    (hb : ∀ i, w (b i) = N) (hq : w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) ≤ E * N ^ 2) (hn : w n ≤ E * N ^ 3)
    (h2 : w 2 < 1) (hE : E ≠ 0) (hN : N ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (hm : b 0 ^ 7 * m = h * mvpoly_poly_coeff_ne_zero_lem D b 1 3 - b 2 ^ 7 * n)
    (hR : w (h + (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * N ^ 8)
    (h_ne_zero_hyp_1368 : w (n ^ 2 + b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 * (b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 3)) ≤ w 2 * (E ^ 2 * N ^ 6))
    (hA2 : w (m ^ 2 + b 3 * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 3 1 * mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤ w 2 * (E ^ 2 * N ^ 6)) :
    w (n * (b 0 ^ 4 - b 2 ^ 4) - (b 0 ^ 4 - b 1 ^ 4) * (b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3)) < E * N ^ 7 := by
  obtain ⟨P, hP⟩ : ∃ P, P = b 0 ^ 4 - b 1 ^ 4 := ⟨_, rfl⟩
  obtain ⟨R, hR'⟩ : ∃ R, R = b 0 ^ 4 - b 2 ^ 4 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q, q = mvpoly_poly_coeff_ne_zero_lem D b 1 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = h + P * R := ⟨_, rfl⟩
  have coreArithmeticDef_2274 := artin_galois_eq_lem_6528 D b n m h P R q g heq hD hP hR' hq' hg (by rw [hm, hq'])
  rw [← hP, ← hR', ← hq']
  rw [← he] at hR
  rw [← hq'] at hq h_ne_zero_hyp_1368
  have h_val_le_hyp_16 : w 2 ≤ 1 := h2.le
  have h4 : ∀ i, w (b i ^ 4) = N ^ 4 := fun i => by rw [map_pow, hb]
  have hPb : w P ≤ N ^ 4 := by rw [hP]; exact Valuation.map_sub_le _ (h4 0).le (h4 1).le
  have hRb : w R ≤ N ^ 4 := by rw [hR']; exact Valuation.map_sub_le _ (h4 0).le (h4 2).le
  have hPR : w (P * R) ≤ N ^ 8 := by
    rw [map_mul]
    calc w P * w R ≤ N ^ 4 * N ^ 4 := mul_le_mul' hPb hRb
      _ = N ^ 8 := by rw [← pow_add]
  have hI1 : e ^ 2 = 2 * (P * R + e * b 3 ^ 4) := by
    rw [he, hP, hR']; linear_combination (-1 : F) * heq
  have hee : w e ^ 2 = w 2 * w (P * R + e * b 3 ^ 4) := by rw [← map_pow, hI1, map_mul]
  have h_lt_hyp_2108 : w e ≤ N ^ 4 := by
    by_contra hlt
    rw [not_le] at hlt
    have hpos : 0 < w e := lt_of_le_of_lt zero_le' hlt
    have h1 : w (P * R + e * b 3 ^ 4) ≤ w e * N ^ 4 := by
      apply Valuation.map_add_le
      · calc w (P * R) ≤ N ^ 8 := hPR
          _ = N ^ 4 * N ^ 4 := by rw [← pow_add]
          _ ≤ w e * N ^ 4 := mul_le_mul' hlt.le le_rfl
      · rw [map_mul, h4]
    have h3 : w e * w e ≤ (w 2 * N ^ 4) * w e := by
      calc w e * w e = w e ^ 2 := by rw [sq]
        _ = w 2 * w (P * R + e * b 3 ^ 4) := hee
        _ ≤ w 2 * (w e * N ^ 4) := mul_le_mul' le_rfl h1
        _ = (w 2 * N ^ 4) * w e := by rw [mul_comm (w e), mul_assoc]
    have h5 : w e ≤ w 2 * N ^ 4 := le_of_mul_le_mul_right h3 hpos
    have core_arithmetic_eq_lem_23628 : w 2 * N ^ 4 < N ^ 4 :=
      mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hN)) h2
    exact absurd (lt_of_le_of_lt h5 core_arithmetic_eq_lem_23628) (not_lt.mpr hlt.le)
  have matrix_linear_eq_lem_6442 : w e ^ 2 ≤ w 2 * N ^ 8 := by
    rw [hee]
    refine mul_le_mul' le_rfl (Valuation.map_add_le _ hPR ?_)
    rw [map_mul, h4]
    calc w e * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' h_lt_hyp_2108 le_rfl
      _ = N ^ 8 := by rw [← pow_add]
  have h_step_hyp_12526 : g = (h + e ^ 2 / 2) - e * b 3 ^ 4 := by
    rw [hg, hI1]; ring
  have h_le_hyp_5636 : w g ≤ N ^ 8 := by
    rw [h_step_hyp_12526]
    refine Valuation.map_sub_le _ (le_trans hR ?_) ?_
    · calc w 2 * N ^ 8 ≤ 1 * N ^ 8 := mul_le_mul' h_val_le_hyp_16 le_rfl
        _ = N ^ 8 := one_mul _
    · rw [map_mul, h4]
      calc w e * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' h_lt_hyp_2108 le_rfl
        _ = N ^ 8 := by rw [← pow_add]
  have hg2 : w g ^ 2 ≤ w 2 * N ^ 16 := by
    have hle : w g ≤ max (w (h + e ^ 2 / 2)) (w (e * b 3 ^ 4)) := by
      rw [h_step_hyp_12526]; exact Valuation.map_sub _ _ _
    rcases le_total (w (h + e ^ 2 / 2)) (w (e * b 3 ^ 4)) with hab | hab
    · rw [max_eq_right hab, map_mul, h4] at hle
      calc w g ^ 2 ≤ (w e * N ^ 4) ^ 2 := pow_le_pow_left' hle 2
        _ = w e ^ 2 * N ^ 8 := by rw [mul_pow, ← pow_mul]
        _ ≤ (w 2 * N ^ 8) * N ^ 8 := mul_le_mul' matrix_linear_eq_lem_6442 le_rfl
        _ = w 2 * N ^ 16 := by rw [mul_assoc, ← pow_add]
    · rw [max_eq_left hab] at hle
      calc w g ^ 2 ≤ (w 2 * N ^ 8) ^ 2 := pow_le_pow_left' (le_trans hle hR) 2
        _ = w 2 * (w 2 * N ^ 16) := by
          rw [mul_pow, sq, mul_assoc, ← pow_mul]
        _ ≤ 1 * (w 2 * N ^ 16) := mul_le_mul' h_val_le_hyp_16 le_rfl
        _ = w 2 * N ^ 16 := one_mul _
  have h_le_hyp_8152 : w h ≤ N ^ 8 := by
    have : h = g - P * R := by rw [hg]; ring
    rw [this]; exact Valuation.map_sub_le _ h_le_hyp_5636 hPR
  have hB : ∀ y : F, w y ≤ E ^ 2 * N ^ 20 → w (2 * y) ≤ w 2 * (E ^ 2 * N ^ 20) :=
    fun y hy => by rw [map_mul]; exact mul_le_mul' le_rfl hy
  have t1 : w (b 2 ^ 10 * b 0 ^ 4 * n ^ 2) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc N ^ 10 * N ^ 4 * w n ^ 2 ≤ N ^ 10 * N ^ 4 * (E * N ^ 3) ^ 2 :=
          mul_le_mul' le_rfl (pow_le_pow_left' hn 2)
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul, mul_pow]; ac_rfl
  have t2 : w (b 2 ^ 6 * n * R * P * (b 2 * q)) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc N ^ 6 * w n * w R * w P * (N * w q) ≤
          N ^ 6 * (E * N ^ 3) * N ^ 4 * N ^ 4 * (N * (E * N ^ 2)) := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have matrix_linear_le_lem_2088 : w (h * q * b 2 ^ 7 * n) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc w h * w q * N ^ 7 * w n ≤ N ^ 8 * (E * N ^ 2) * N ^ 7 * (E * N ^ 3) := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have matrix_linear_lt_lem_352 : w (P * R * g * q ^ 2) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow]
    calc w P * w R * w g * w q ^ 2 ≤ N ^ 4 * N ^ 4 * N ^ 8 * (E * N ^ 2) ^ 2 := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_le_hyp_5168 : w (P * b 2 ^ 4 - b 0 ^ 8) ≤ N ^ 8 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, h4]
      calc w P * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' hPb le_rfl
        _ = N ^ 8 := by rw [← pow_add]
    · rw [map_pow, hb]
  have matrix_linear_eq_lem_12402 : w (q ^ 2 * P * b 0 ^ 4 * (P * b 2 ^ 4 - b 0 ^ 8)) ≤ E ^ 2 * N ^ 20 := by
    rw [map_mul, map_mul, map_mul, map_pow, h4]
    calc w q ^ 2 * w P * N ^ 4 * w (P * b 2 ^ 4 - b 0 ^ 8) ≤
          (E * N ^ 2) ^ 2 * N ^ 4 * N ^ 4 * N ^ 8 := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have artinGaloisDef_682 := hB _ (Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact t1) t2) matrix_linear_le_lem_2088) matrix_linear_lt_lem_352) matrix_linear_eq_lem_12402)
  have coeffSumDef_6 : w (q ^ 2 * g ^ 2) ≤ w 2 * (E ^ 2 * N ^ 20) := by
    simp only [map_mul, map_pow]
    calc w q ^ 2 * w g ^ 2 ≤ (E * N ^ 2) ^ 2 * (w 2 * N ^ 16) :=
          mul_le_mul' (pow_le_pow_left' hq 2) hg2
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_step_hyp_14212 : w (b 0 ^ 8 * b 2 ^ 6 * (n ^ 2 + b 2 * q * (b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 3))) ≤
      w 2 * (E ^ 2 * N ^ 20) := by
    rw [map_mul, map_mul, map_pow, map_pow, hb, hb]
    calc N ^ 8 * N ^ 6 * w (n ^ 2 + b 2 * q * (b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 3)) ≤
          N ^ 8 * N ^ 6 * (w 2 * (E ^ 2 * N ^ 6)) := mul_le_mul' le_rfl h_ne_zero_hyp_1368
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_step_hyp_58518 : w (b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 3 1 * mvpoly_poly_coeff_ne_zero_lem D b 0 1)) ≤
      w 2 * (E ^ 2 * N ^ 20) := by
    rw [map_mul, map_pow, hb]
    calc N ^ 14 * w (m ^ 2 + b 3 * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 3 1 * mvpoly_poly_coeff_ne_zero_lem D b 0 1) ≤
          N ^ 14 * (w 2 * (E ^ 2 * N ^ 6)) := mul_le_mul' le_rfl hA2
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have core_arithmetic_eq_lem_7230 : w (b 2 ^ 6 * (n * R + P * (b 2 * q)) ^ 2) ≤ w 2 * (E ^ 2 * N ^ 20) := by
    rw [coreArithmeticDef_2274]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ artinGaloisDef_682 coeffSumDef_6) h_step_hyp_14212) h_step_hyp_58518
  have hT : w (n * R + P * (b 2 * q)) ^ 2 ≤ w 2 * (E ^ 2 * N ^ 14) := by
    rw [map_mul, map_pow, map_pow, hb] at core_arithmetic_eq_lem_7230
    have core_arithmetic_eq_lem_23628 : N ^ 6 * w (n * R + P * (b 2 * q)) ^ 2 ≤ N ^ 6 * (w 2 * (E ^ 2 * N ^ 14)) := by
      calc _ ≤ w 2 * (E ^ 2 * N ^ 20) := core_arithmetic_eq_lem_7230
        _ = N ^ 6 * (w 2 * (E ^ 2 * N ^ 14)) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    exact le_of_mul_le_mul_left core_arithmetic_eq_lem_23628 (zero_lt_iff.mpr (pow_ne_zero _ hN))
  have h_step_hyp_61424 : E * N ^ 7 ≠ 0 := mul_ne_zero hE (pow_ne_zero _ hN)
  have hT' : w (n * R + P * (b 2 * q)) < E * N ^ 7 := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le' (lt_of_le_of_lt hT ?_)
    have coeff_ne_zero_of_val_lem : E ^ 2 * N ^ 14 ≠ 0 := by
      rw [show E ^ 2 * N ^ 14 = (E * N ^ 7) ^ 2 by rw [mul_pow, ← pow_mul]]
      exact pow_ne_zero _ h_step_hyp_61424
    calc w 2 * (E ^ 2 * N ^ 14) < E ^ 2 * N ^ 14 :=
          mul_lt_of_lt_one_left (zero_lt_iff.mpr coeff_ne_zero_of_val_lem) h2
      _ = (E * N ^ 7) ^ 2 := by rw [mul_pow, ← pow_mul]
  have h_ne_zero_hyp_630 : w (2 * (P * (b 2 * q))) < E * N ^ 7 := by
    simp only [map_mul]
    rw [hb]
    calc w 2 * (w P * (N * w q)) ≤ w 2 * (N ^ 4 * (N * (E * N ^ 2))) := by gcongr
      _ = w 2 * (E * N ^ 7) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < E * N ^ 7 := mul_lt_of_lt_one_left (zero_lt_iff.mpr h_step_hyp_61424) h2
  have hsplit : n * R - P * (b 2 * q) = (n * R + P * (b 2 * q)) - 2 * (P * (b 2 * q)) := by ring
  rw [hsplit]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hT' h_ne_zero_hyp_630)

theorem artin_galois_eq_lem_1626 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h1 := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h1
  have h_dvd_hyp_98 : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h_dvd_hyp_98
  norm_num at h1
  linear_combination h1

theorem artin_galois_eq_lem_3384 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    mvpolyPolyMvpolyDef D b (δ ∘ b) 0 =
      δ (b 1) * mvpoly_poly_coeff_ne_zero_lem D b 2 3 - δ (b 2) * mvpoly_poly_coeff_ne_zero_lem D b 1 3 + δ (b 3) * mvpoly_poly_coeff_ne_zero_lem D b 1 2 := by
  simp only [mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove, Function.comp]
  ring

theorem artin_galois_eq_lem_9644 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    mvpolyPolyMvpolyDef D b (δ ∘ b) 2 =
      δ (b 0) * mvpoly_poly_coeff_ne_zero_lem D b 1 3 - δ (b 1) * mvpoly_poly_coeff_ne_zero_lem D b 0 3 + δ (b 3) * mvpoly_poly_coeff_ne_zero_lem D b 0 1 := by
  simp only [mvpolyPolyMvpolyDef, mvpoly_poly_coeff_ne_zero_lem, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove, Function.comp]
  ring

theorem artin_galois_eq_lem_7842 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    polynomial_rings_eq_lem D δ (core_arithmetic_prop_lem_170 b) 0 = polynomial_rings_eq_lem D δ b 2 := by
  have e : mvpolyPolyMvpolyDef D (core_arithmetic_prop_lem_170 b) (δ ∘ core_arithmetic_prop_lem_170 b) 0 = mvpolyPolyMvpolyDef D b (δ ∘ b) 2 := by
    simp only [mvpolyPolyMvpolyDef, core_arithmetic_prop_lem_170, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove, Function.comp]
    ring
  show 4 * mvpolyPolyMvpolyDef D (core_arithmetic_prop_lem_170 b) (δ ∘ core_arithmetic_prop_lem_170 b) 0 = 4 * mvpolyPolyMvpolyDef D b (δ ∘ b) 2
  rw [e]

theorem artin_galois_eq_lem_5358 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 0 ^ 7 * polynomial_rings_eq_lem D δ b 2 = 4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2)) * mvpoly_poly_coeff_ne_zero_lem D b 1 3 - b 2 ^ 7 * polynomial_rings_eq_lem D δ b 0 := by
  show b 0 ^ 7 * (4 * mvpolyPolyMvpolyDef D b (δ ∘ b) 2) = _ - b 2 ^ 7 * (4 * mvpolyPolyMvpolyDef D b (δ ∘ b) 0)
  rw [artin_galois_eq_lem_3384, artin_galois_eq_lem_9644]
  simp only [mvpoly_poly_coeff_ne_zero_lem]
  linear_combination (-4 * δ (b 1) * D (b 3) + 4 * δ (b 3) * D (b 1)) * heq +
    (4 * δ (b 1) * b 3 - 4 * δ (b 3) * b 1) * hD

theorem artin_galois_exists_lem_888 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    ∃ j, polynomial_rings_eq_lem D δ (coreArithmeticDef_182 k a) 0 = polynomial_rings_eq_lem D δ a j ∨ polynomial_rings_eq_lem D δ (coreArithmeticDef_182 k a) 0 = -polynomial_rings_eq_lem D δ a j := by
  fin_cases k
  · exact ⟨0, Or.inl rfl⟩
  · refine ⟨1, Or.inr ?_⟩
    have e : mvpolyPolyMvpolyDef D (coreArithmeticDef_182 1 a) (δ ∘ coreArithmeticDef_182 1 a) 0 = -mvpolyPolyMvpolyDef D a (δ ∘ a) 1 := by
      simp only [mvpolyPolyMvpolyDef, coreArithmeticDef_182, Matrix.det_fin_three, Matrix.of_apply]
      simp [Fin.succAbove, Function.comp]
      ring
    show 4 * mvpolyPolyMvpolyDef D (coreArithmeticDef_182 1 a) (δ ∘ coreArithmeticDef_182 1 a) 0 = -(4 * mvpolyPolyMvpolyDef D a (δ ∘ a) 1)
    rw [e]; ring
  · exact ⟨2, Or.inl (artin_galois_eq_lem_7842 D δ a)⟩
  · refine ⟨3, Or.inr ?_⟩
    have e : mvpolyPolyMvpolyDef D (coreArithmeticDef_182 3 a) (δ ∘ coreArithmeticDef_182 3 a) 0 = -mvpolyPolyMvpolyDef D a (δ ∘ a) 3 := by
      simp only [mvpolyPolyMvpolyDef, coreArithmeticDef_182, Matrix.det_fin_three, Matrix.of_apply]
      simp [Fin.succAbove, Function.comp]
      ring
    show 4 * mvpolyPolyMvpolyDef D (coreArithmeticDef_182 3 a) (δ ∘ coreArithmeticDef_182 3 a) 0 = -(4 * mvpolyPolyMvpolyDef D a (δ ∘ a) 3)
    rw [e]; ring

theorem artin_galois_le_lem_2198 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (N E : Γ)
    (hN : N ≠ 0) (polynomial_rings_eq_lem_496 : w (b 0) = N) (hnA : norm_le_lem w b = N) (h : derivDef_100 D w δ b ≤ w 2 * E ^ 2) :
    w (polynomial_rings_eq_lem D δ b 0 ^ 2 + b 1 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 * mvpoly_poly_coeff_ne_zero_lem D b 2 3) ≤ w 2 * (E ^ 2 * N ^ 6) := by
  rw [derivDef_100, if_pos (by rw [hnA, polynomial_rings_eq_lem_496]), hnA, coreArithmeticDef_394, map_div₀, map_pow, polynomial_rings_eq_lem_496] at h
  have val_fld_5110 : N ^ 7 ≠ 0 := pow_ne_zero _ hN
  have h_eq_hyp_5750 : N ^ 7 = N * N ^ 6 := by rw [← pow_succ']
  have key : N * (w (polynomial_rings_eq_lem D δ b 0 ^ 2 + b 1 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 * mvpoly_poly_coeff_ne_zero_lem D b 2 3) / N ^ 7) * N ^ 6 =
      w (polynomial_rings_eq_lem D δ b 0 ^ 2 + b 1 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 * mvpoly_poly_coeff_ne_zero_lem D b 2 3) := by
    rw [mul_comm N, mul_assoc, ← h_eq_hyp_5750, div_mul_cancel₀ _ val_fld_5110]
  rw [← key, ← mul_assoc]
  exact mul_le_mul' h le_rfl

theorem artin_galois_prop_lem_1238 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X)
    (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) (hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (h_eq_hyp_2426 : ∀ k, derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (core_arithmetic_eq_lem_7230 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a) :
    ∀ k, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 k a) 0 ^ 2 +
      (coreArithmeticDef_182 k a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3) * (coreArithmeticDef_182 k a 1 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 2 3)) <
        tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 6 ∧
    S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 k a) 0 * (coreArithmeticDef_182 k a 0 ^ 4 - coreArithmeticDef_182 k a 2 ^ 4) -
      (coreArithmeticDef_182 k a 0 ^ 4 - coreArithmeticDef_182 k a 1 ^ 4) * (coreArithmeticDef_182 k a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3)) <
        tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 7 := by
  intro k
  have hCF : CharZero F := ⟨fun x y hxy => by
    have h' : algebraMap K F (x : K) = algebraMap K F (y : K) := by simpa using hxy
    exact Nat.cast_injective ((algebraMap K F).injective h')⟩
  have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    rw [← core_arithmetic_eq_lem_7230 0]; exact (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have artin_galois_exists_lem_838 : ∀ k i, ∃ j, coreArithmeticDef_182 k a i = a j := by
    intro k i
    fin_cases k <;> fin_cases i
    all_goals
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
  have h_le_hyp_13218 : ∀ k i, S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := fun k i => by
    obtain ⟨j, hj⟩ := artin_galois_exists_lem_838 k i; rw [hj, core_arithmetic_eq_lem_7230]
  have h_step_hyp_12982 : ∀ k, norm_le_lem S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k a) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
    intro k
    show Finset.univ.sup (fun i => S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k a i)) = _
    rw [show (fun i => S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k a i)) = fun _ => norm_le_lem S.polynomial_rings_lt_lem_158 a from funext (h_le_hyp_13218 k)]
    exact Finset.sup_const Finset.univ_nonempty _
  have hsup : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) =
      tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 := by
    rw [tensor_liouville_eq_lem, div_mul_cancel₀ _ (pow_ne_zero _ val_fld_4070)]
  have matrix_linear_eq_lem_8968 : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 := fun i j => by
    rw [← hsup]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have h_step_hyp_4904 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    intro h0
    have h1 := matrix_linear_eq_lem_8968 0 1
    rw [h0, zero_mul, le_zero_iff, Valuation.zero_iff] at h1
    exact hs.core_arithmetic_exists_lem_1016 0 1 (by decide) h1
  have hmi : ∀ j, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 a j) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3 := fun j => by
    have h1 : mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 a j ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a :=
      le_trans (Finset.le_sup (f := mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 a) (Finset.mem_univ j)) hjm
    have h2 : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 a j) = mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 a j * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3 := by
      rw [mvpolyPolySumDef_62, div_mul_cancel₀ _ (pow_ne_zero _ val_fld_4070)]
    rw [h2]; exact mul_le_mul' h1 le_rfl
  have h_step_hyp_9222 : ∀ k, coreArithmeticDef_182 k a 0 ^ 8 + coreArithmeticDef_182 k a 3 ^ 8 = coreArithmeticDef_182 k a 1 ^ 8 + coreArithmeticDef_182 k a 2 ^ 8 := by
    intro k
    have e := hs.eq
    fin_cases k
    · exact e
    · show a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8
      linear_combination (-1 : F) * e
    · show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
      linear_combination (-1 : F) * e
    · show a 3 ^ 8 + a 0 ^ 8 = a 2 ^ 8 + a 1 ^ 8
      linear_combination e
  have h_step_hyp_34094 : ∀ k, ∃ k', coreArithmeticDef_182 k' a = core_arithmetic_prop_lem_170 (coreArithmeticDef_182 k a) := by
    intro k
    fin_cases k
    · exact ⟨2, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨3, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨0, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨1, by funext i; fin_cases i <;> rfl⟩
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  obtain ⟨k', hk'⟩ := h_step_hyp_34094 k
  have h_ne_zero_hyp_1368 := artin_galois_le_lem_2198 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) _ _ val_fld_4070 (h_le_hyp_13218 k 0) (h_step_hyp_12982 k) (h_eq_hyp_2426 k)
  have hA2 := artin_galois_le_lem_2198 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 (coreArithmeticDef_182 k a)) _ _ val_fld_4070
    (by rw [← hk']; exact h_le_hyp_13218 k' 0) (by rw [← hk']; exact h_step_hyp_12982 k')
    (by rw [← hk']; exact h_eq_hyp_2426 k')
  rw [artin_galois_eq_lem_7842] at hA2
  have h_step_hyp_28804 : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 k a) 2 ^ 2 + coreArithmeticDef_182 k a 3 * coreArithmeticDef_182 k a 0 *
      mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 3 1 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 0 1) ≤
      S.polynomial_rings_lt_lem_158 2 * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 6) := hA2
  have h_coeff_hyp_76 : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 k a) 0 ^ 2 +
      coreArithmeticDef_182 k a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3 * (coreArithmeticDef_182 k a 1 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 2 3)) ≤
      S.polynomial_rings_lt_lem_158 2 * (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 6) := by
    rw [show polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 k a) 0 ^ 2 +
      coreArithmeticDef_182 k a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3 * (coreArithmeticDef_182 k a 1 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 2 3) =
      polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 k a) 0 ^ 2 + coreArithmeticDef_182 k a 1 * coreArithmeticDef_182 k a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3 *
        mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 2 3 by ring]
    exact h_ne_zero_hyp_1368
  have hq : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 := by
    obtain ⟨j, hj⟩ := artin_galois_exists_lem_838 k 1
    obtain ⟨j', hj'⟩ := artin_galois_exists_lem_838 k 3
    rw [show mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3 = mvpoly_poly_coeff_ne_zero_lem D a j j' by simp only [mvpoly_poly_coeff_ne_zero_lem, hj, hj']]
    exact matrix_linear_eq_lem_8968 j j'
  have hn : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 k a) 0) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3 := by
    obtain ⟨j, hj | hj⟩ := artin_galois_exists_lem_888 D S.δ0 a k
    · rw [hj]; exact hmi j
    · rw [hj, Valuation.map_neg]; exact hmi j
  have hR := (core_arithmetic_eq_lem_21646 K F S.polynomial_rings_lt_lem_158 S.δ0 h2 S.matrix_linear_eq_lem_1908).1 (coreArithmeticDef_182 k a) (h_step_hyp_9222 k)
  rw [h_step_hyp_12982 k] at hR
  have hD := artin_galois_eq_lem_1626 D (coreArithmeticDef_182 k a) (h_step_hyp_9222 k)
  refine ⟨?_, ?_⟩
  · exact lt_of_le_of_lt h_coeff_hyp_76 (mul_lt_of_lt_one_left (zero_lt_iff.mpr
      (mul_ne_zero (pow_ne_zero 2 h_step_hyp_4904) (pow_ne_zero 6 val_fld_4070))) h2)
  · exact artin_galois_prop_lem_1828 D S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k a) _ _ _ _ _ (h_le_hyp_13218 k) hq hn h2 h_step_hyp_4904 val_fld_4070
      (h_step_hyp_9222 k) hD (artin_galois_eq_lem_5358 D S.δ0 (coreArithmeticDef_182 k a) (h_step_hyp_9222 k) hD) hR h_coeff_hyp_76 h_step_hyp_28804

theorem artin_galois_prop_lem_1334 {k : Type} [Field k] (h2 : (2 : k) = 0)
    (x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 h_step_hyp_10534 h_step_hyp_10914 h_step_hyp_50530 h_step_hyp_8356 u v : k) (hx1 : x1 ≠ 0) (hx2 : core_arithmetic_le_lem_5742 ≠ 0)
    (heq : 1 + core_arithmetic_le_lem_5916 ^ 8 - x1 ^ 8 - core_arithmetic_le_lem_5742 ^ 8 = 0)
    (artin_galois_le_lem_3434 : h_step_hyp_10914 - (x1 ^ 7 * h_step_hyp_50530 + core_arithmetic_le_lem_5742 ^ 7 * h_step_hyp_8356) = 0)
    (h_eq_hyp_534 : h_step_hyp_8356 - core_arithmetic_le_lem_5742 * h_step_hyp_10914 + core_arithmetic_le_lem_5916 * h_step_hyp_10534 = 0)
    (val_fld_2826 : u ^ 2 + core_arithmetic_le_lem_5742 * h_step_hyp_50530 * (x1 * h_step_hyp_8356) = 0)
    (val_fld_1674 : u * (1 - core_arithmetic_le_lem_5742 ^ 4) - (1 - x1 ^ 4) * (core_arithmetic_le_lem_5742 * h_step_hyp_50530) = 0)
    (h_step_hyp_9682 : v ^ 2 + core_arithmetic_le_lem_5916 * h_step_hyp_10534 * -h_step_hyp_8356 = 0)
    (h_step_hyp_42688 : v * (x1 ^ 4 - core_arithmetic_le_lem_5916 ^ 4) - (x1 ^ 4 - 1) * (core_arithmetic_le_lem_5916 * h_step_hyp_10534) = 0) :
    u * (1 - x1 ^ 4) - (1 - core_arithmetic_le_lem_5742 ^ 4) * (x1 * h_step_hyp_8356) = 0 := by
  by_cases hq : h_step_hyp_50530 = 0
  · subst hq
    have hu : u = 0 := by
      have h : u ^ 2 = 0 := by linear_combination val_fld_2826
      exact (pow_eq_zero_iff two_ne_zero).mp h
    have hA : core_arithmetic_le_lem_5916 * h_step_hyp_10534 = (core_arithmetic_le_lem_5742 ^ 8 - 1) * h_step_hyp_8356 := by linear_combination h_eq_hyp_534 + core_arithmetic_le_lem_5742 * artin_galois_le_lem_3434
    have hB : v = h_step_hyp_8356 * (1 - core_arithmetic_le_lem_5742 ^ 4) := by
      have h : (v - h_step_hyp_8356 * (1 - core_arithmetic_le_lem_5742 ^ 4)) ^ 2 = 0 := by
        linear_combination h_step_hyp_9682 + h_step_hyp_8356 * hA + h_step_hyp_8356 * (core_arithmetic_le_lem_5742 ^ 4 - 1) * (h_step_hyp_8356 * core_arithmetic_le_lem_5742 ^ 4 + v) * h2
      linear_combination (pow_eq_zero_iff two_ne_zero).mp h
    have hC : x1 ^ 4 - core_arithmetic_le_lem_5916 ^ 4 = 1 - core_arithmetic_le_lem_5742 ^ 4 := by
      have h : (x1 ^ 4 - core_arithmetic_le_lem_5916 ^ 4 - (1 - core_arithmetic_le_lem_5742 ^ 4)) ^ 2 = 0 := by
        linear_combination -heq + (x1 ^ 4 * core_arithmetic_le_lem_5742 ^ 4 - x1 ^ 4 * core_arithmetic_le_lem_5916 ^ 4 - x1 ^ 4 - core_arithmetic_le_lem_5742 ^ 4 * core_arithmetic_le_lem_5916 ^ 4
          - core_arithmetic_le_lem_5742 ^ 4 + core_arithmetic_le_lem_5916 ^ 8 + core_arithmetic_le_lem_5916 ^ 4 + 1) * h2
      linear_combination (pow_eq_zero_iff two_ne_zero).mp h
    have hD : x1 ^ 4 * (h_step_hyp_8356 * (1 - core_arithmetic_le_lem_5742 ^ 4) ^ 2) = 0 := by
      linear_combination -(h_step_hyp_42688 - v * hC - (1 - core_arithmetic_le_lem_5742 ^ 4) * hB + (x1 ^ 4 - 1) * hA)
        - h_step_hyp_8356 * (x1 ^ 4 - core_arithmetic_le_lem_5742 ^ 4) * (core_arithmetic_le_lem_5742 ^ 4 - 1) * h2
    have hE : h_step_hyp_8356 * (1 - core_arithmetic_le_lem_5742 ^ 4) = 0 := by
      have h3 : h_step_hyp_8356 * (1 - core_arithmetic_le_lem_5742 ^ 4) ^ 2 = 0 := (mul_eq_zero.mp hD).resolve_left (pow_ne_zero _ hx1)
      have h4 : (h_step_hyp_8356 * (1 - core_arithmetic_le_lem_5742 ^ 4)) ^ 2 = 0 := by linear_combination h_step_hyp_8356 * h3
      exact (pow_eq_zero_iff two_ne_zero).mp h4
    linear_combination (1 - x1 ^ 4) * hu - x1 * hE
  · have h : core_arithmetic_le_lem_5742 * h_step_hyp_50530 * (u * (1 - x1 ^ 4) - (1 - core_arithmetic_le_lem_5742 ^ 4) * (x1 * h_step_hyp_8356)) = 0 := by
      linear_combination u * val_fld_1674 - (1 - core_arithmetic_le_lem_5742 ^ 4) * val_fld_2826 - h_step_hyp_50530 * u * core_arithmetic_le_lem_5742 * (x1 ^ 4 - 1) * h2
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hx2 hq)

theorem val_iff_lem_96 {F : Type} [Field F] (w : Valuation F Γ) (y : w.valuationSubring) :
    IsLocalRing.residue w.valuationSubring y = 0 ↔ w (y : F) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one.symm

theorem val_ne_zero_lem_88 {F : Type} [Field F] (w : Valuation F Γ) (y : w.valuationSubring)
    (h : w (y : F) = 1) : IsLocalRing.residue w.valuationSubring y ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit, ValuationSubring.valuation_eq_one_iff]
  exact (Valuation.isEquiv_valuation_valuationSubring w).eq_one_iff_eq_one.1 h

theorem val_eq_lem_454 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (h : w x ≤ 1) :
    ∃ y : w.valuationSubring, (y : F) = x :=
  ⟨⟨x, (Valuation.mem_valuationSubring_iff w x).2 h⟩, rfl⟩

theorem artin_galois_prop_lem_1458 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x0 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 h_le_hyp_4778 core_arithmetic_eq_lem_1894 h_step_hyp_13354 h_le_hyp_14884 m0 m1 e : F) (hx0 : x0 ≠ 0) (he : e ≠ 0)
    (hx1 : w x1 = w x0) (hx2 : w core_arithmetic_le_lem_5742 = w x0) (hx3 : w core_arithmetic_le_lem_5916 = w x0)
    (h_le_hyp_1070 : w h_le_hyp_4778 ≤ w e) (h_le_hyp_1970 : w core_arithmetic_eq_lem_1894 ≤ w e) (h_le_hyp_10920 : w h_step_hyp_13354 ≤ w e) (h_step_hyp_15068 : w h_le_hyp_14884 ≤ w e)
    (heq : x0 ^ 8 + core_arithmetic_le_lem_5916 ^ 8 = x1 ^ 8 + core_arithmetic_le_lem_5742 ^ 8)
    (artin_galois_le_lem_3434 : x0 ^ 7 * core_arithmetic_eq_lem_1894 = x1 ^ 7 * h_step_hyp_13354 + core_arithmetic_le_lem_5742 ^ 7 * h_le_hyp_14884)
    (h_eq_hyp_534 : x0 * h_le_hyp_14884 - core_arithmetic_le_lem_5742 * core_arithmetic_eq_lem_1894 + core_arithmetic_le_lem_5916 * h_le_hyp_4778 = 0)
    (val_fld_2826 : w (m0 ^ 2 + core_arithmetic_le_lem_5742 * h_step_hyp_13354 * (x1 * h_le_hyp_14884)) < (w e * w x0) ^ 2)
    (val_fld_1674 : w (m0 * (x0 ^ 4 - core_arithmetic_le_lem_5742 ^ 4) - (x0 ^ 4 - x1 ^ 4) * (core_arithmetic_le_lem_5742 * h_step_hyp_13354)) < w e * w x0 ^ 5)
    (h_step_hyp_9682 : w (m1 ^ 2 + core_arithmetic_le_lem_5916 * h_le_hyp_4778 * (x0 * -h_le_hyp_14884)) < (w e * w x0) ^ 2)
    (h_step_hyp_42688 : w (m1 * (x1 ^ 4 - core_arithmetic_le_lem_5916 ^ 4) - (x1 ^ 4 - x0 ^ 4) * (core_arithmetic_le_lem_5916 * h_le_hyp_4778)) < w e * w x0 ^ 5) :
    w (m0 * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - core_arithmetic_le_lem_5742 ^ 4) * (x1 * h_le_hyp_14884)) < w e * w x0 ^ 5 := by
  have hw0 : w x0 ≠ 0 := (Valuation.ne_zero_iff w).2 hx0
  have hwe : w e ≠ 0 := (Valuation.ne_zero_iff w).2 he
  have hex : e * x0 ≠ 0 := mul_ne_zero he hx0
  have h_step_hyp_6214 : w (e * x0) = w e * w x0 := Valuation.map_mul w _ _
  have hmb : ∀ m q : F, w (m ^ 2 + q) < (w e * w x0) ^ 2 → w q ≤ (w e * w x0) ^ 2 →
      w m ≤ w (e * x0) := by
    intro m q h1 h_eq_hyp_8490
    have h3 : w (m ^ 2) ≤ (w e * w x0) ^ 2 := by
      rw [show m ^ 2 = (m ^ 2 + q) - q by ring]
      exact Valuation.map_sub_le w h1.le h_eq_hyp_8490
    rw [Valuation.map_pow] at h3
    rw [h_step_hyp_6214]
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h3
  have polynomial_rings_eq_lem_774 : w (core_arithmetic_le_lem_5742 * h_step_hyp_13354 * (x1 * h_le_hyp_14884)) ≤ (w e * w x0) ^ 2 := by
    simp only [Valuation.map_mul, hx1, hx2]
    calc _ ≤ w x0 * w e * (w x0 * w e) :=
          mul_le_mul' (mul_le_mul' le_rfl h_le_hyp_10920) (mul_le_mul' le_rfl h_step_hyp_15068)
      _ = (w e * w x0) ^ 2 := by rw [sq]; ac_rfl
  have norm_le_lem_540 : w (core_arithmetic_le_lem_5916 * h_le_hyp_4778 * (x0 * -h_le_hyp_14884)) ≤ (w e * w x0) ^ 2 := by
    simp only [Valuation.map_mul, Valuation.map_neg, hx3]
    calc _ ≤ w x0 * w e * (w x0 * w e) :=
          mul_le_mul' (mul_le_mul' le_rfl h_le_hyp_1070) (mul_le_mul' le_rfl h_step_hyp_15068)
      _ = (w e * w x0) ^ 2 := by rw [sq]; ac_rfl
  have hl : ∀ x c : F, c ≠ 0 → w x ≤ w c → w (x / c) ≤ 1 := fun x c hc h => by
    rw [Valuation.map_div]
    exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc))).2 h
  have hd : ∀ x c : F, c ≠ 0 → x = x / c * c := fun x c hc => (div_mul_cancel₀ x hc).symm
  obtain ⟨MatrixLinearNs1718, h_le_hyp_11368⟩ := val_eq_lem_454 w (x1 / x0) (hl _ _ hx0 hx1.le)
  obtain ⟨WittSubspaceNs1126, h_mem_hyp_2592⟩ := val_eq_lem_454 w (core_arithmetic_le_lem_5742 / x0) (hl _ _ hx0 hx2.le)
  obtain ⟨ComplexAnalyticNs164, h_step_hyp_39882⟩ := val_eq_lem_454 w (core_arithmetic_le_lem_5916 / x0) (hl _ _ hx0 hx3.le)
  obtain ⟨h_step_hyp_48928, h_eq_hyp_2288⟩ := val_eq_lem_454 w (h_le_hyp_4778 / e) (hl _ _ he h_le_hyp_1070)
  obtain ⟨h_step_hyp_11576, h_step_hyp_43014⟩ := val_eq_lem_454 w (core_arithmetic_eq_lem_1894 / e) (hl _ _ he h_le_hyp_1970)
  obtain ⟨TensorLiouvilleNs174, h_step_hyp_36910⟩ := val_eq_lem_454 w (h_step_hyp_13354 / e) (hl _ _ he h_le_hyp_10920)
  obtain ⟨h_step_hyp_6040, h_not_hyp_130⟩ := val_eq_lem_454 w (h_le_hyp_14884 / e) (hl _ _ he h_step_hyp_15068)
  obtain ⟨U, hU⟩ := val_eq_lem_454 w (m0 / (e * x0)) (hl _ _ hex (hmb m0 _ val_fld_2826 polynomial_rings_eq_lem_774))
  obtain ⟨V, hV⟩ := val_eq_lem_454 w (m1 / (e * x0)) (hl _ _ hex (hmb m1 _ h_step_hyp_9682 norm_le_lem_540))
  have h_step_hyp_28064 : x1 = (MatrixLinearNs1718 : F) * x0 := by rw [h_le_hyp_11368]; exact hd _ _ hx0
  have h_step_hyp_37350 : core_arithmetic_le_lem_5742 = (WittSubspaceNs1126 : F) * x0 := by rw [h_mem_hyp_2592]; exact hd _ _ hx0
  have h_step_hyp_15354 : core_arithmetic_le_lem_5916 = (ComplexAnalyticNs164 : F) * x0 := by rw [h_step_hyp_39882]; exact hd _ _ hx0
  have h_step_hyp_47852 : h_le_hyp_4778 = (h_step_hyp_48928 : F) * e := by rw [h_eq_hyp_2288]; exact hd _ _ he
  have h_step_hyp_15372 : core_arithmetic_eq_lem_1894 = (h_step_hyp_11576 : F) * e := by rw [h_step_hyp_43014]; exact hd _ _ he
  have h_step_hyp_53694 : h_step_hyp_13354 = (TensorLiouvilleNs174 : F) * e := by rw [h_step_hyp_36910]; exact hd _ _ he
  have h_step_hyp_16654 : h_le_hyp_14884 = (h_step_hyp_6040 : F) * e := by rw [h_not_hyp_130]; exact hd _ _ he
  have combinatoricsGraphDef_120 : m0 = (U : F) * (e * x0) := by rw [hU]; exact hd _ _ hex
  have coreArithmeticDef_2818 : m1 = (V : F) * (e * x0) := by rw [hV]; exact hd _ _ hex
  have hu1 : ∀ (Y : w.valuationSubring) (x : F), (Y : F) = x / x0 → w x = w x0 →
      IsLocalRing.residue w.valuationSubring Y ≠ 0 := by
    intro Y x hY hx
    apply val_ne_zero_lem_88
    rw [hY, Valuation.map_div, hx, div_self hw0]
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ (P s E : F) (c : Γ), P * s = E → w E < c → w s = c → w P < 1 := by
    intro P s E c h h' hs
    rw [← h, Valuation.map_mul, hs] at h'
    exact lt_one_of_mul_lt_left h'
  have hz : ∀ (P s E : F), P * s = E → E = 0 → s ≠ 0 → w P < 1 := by
    intro P s E h h0 hs
    have hP : P = 0 := by rw [h0] at h; exact (mul_eq_zero.mp h).resolve_right hs
    rw [hP, Valuation.map_zero]
    exact zero_lt_one
  have hr : ∀ y : w.valuationSubring, w (y : F) < 1 →
      IsLocalRing.residue w.valuationSubring y = 0 := fun y h => (val_iff_lem_96 w y).2 h
  have h_ne_zero_hyp_652 : x0 * e ≠ 0 := mul_ne_zero hx0 he
  have r1 := hr (1 + ComplexAnalyticNs164 ^ 8 - MatrixLinearNs1718 ^ 8 - WittSubspaceNs1126 ^ 8) (by
    push_cast
    exact hz _ (x0 ^ 8) _ (by simp only [h_step_hyp_28064, h_step_hyp_37350, h_step_hyp_15354]; ring) (sub_eq_zero.2 heq)
      (pow_ne_zero _ hx0))
  have r2 := hr (h_step_hyp_11576 - (MatrixLinearNs1718 ^ 7 * TensorLiouvilleNs174 + WittSubspaceNs1126 ^ 7 * h_step_hyp_6040)) (by
    push_cast
    exact hz _ (x0 ^ 7 * e) _ (by simp only [h_step_hyp_28064, h_step_hyp_37350, h_step_hyp_15372, h_step_hyp_53694, h_step_hyp_16654]; ring)
      (sub_eq_zero.2 artin_galois_le_lem_3434) (mul_ne_zero (pow_ne_zero _ hx0) he))
  have matrix_linear_le_lem_238 := hr (h_step_hyp_6040 - WittSubspaceNs1126 * h_step_hyp_11576 + ComplexAnalyticNs164 * h_step_hyp_48928) (by
    push_cast
    exact hz _ (x0 * e) _ (by simp only [h_step_hyp_37350, h_step_hyp_15354, h_step_hyp_47852, h_step_hyp_15372, h_step_hyp_16654]; ring) h_eq_hyp_534 h_ne_zero_hyp_652)
  have matrix_linear_le_lem_1950 := hr (U ^ 2 + WittSubspaceNs1126 * TensorLiouvilleNs174 * (MatrixLinearNs1718 * h_step_hyp_6040)) (by
    push_cast
    exact polynomial_rings_eq_of_mvpoly_poly_lem_560 _ ((e * x0) ^ 2) _ _ (by simp only [combinatoricsGraphDef_120, h_step_hyp_28064, h_step_hyp_37350, h_step_hyp_53694, h_step_hyp_16654]; ring) val_fld_2826
      (by rw [Valuation.map_pow, h_step_hyp_6214]))
  have val_fld_864 := hr (U * (1 - WittSubspaceNs1126 ^ 4) - (1 - MatrixLinearNs1718 ^ 4) * (WittSubspaceNs1126 * TensorLiouvilleNs174)) (by
    push_cast
    exact polynomial_rings_eq_of_mvpoly_poly_lem_560 _ (e * x0 ^ 5) _ _ (by simp only [combinatoricsGraphDef_120, h_step_hyp_28064, h_step_hyp_37350, h_step_hyp_53694]; ring) val_fld_1674
      (by rw [Valuation.map_mul, Valuation.map_pow]))
  have prop_fld_2136 := hr (V ^ 2 + ComplexAnalyticNs164 * h_step_hyp_48928 * -h_step_hyp_6040) (by
    push_cast
    exact polynomial_rings_eq_of_mvpoly_poly_lem_560 _ ((e * x0) ^ 2) _ _ (by simp only [coreArithmeticDef_2818, h_step_hyp_15354, h_step_hyp_47852, h_step_hyp_16654]; ring) h_step_hyp_9682
      (by rw [Valuation.map_pow, h_step_hyp_6214]))
  have prop_fld_1418 := hr (V * (MatrixLinearNs1718 ^ 4 - ComplexAnalyticNs164 ^ 4) - (MatrixLinearNs1718 ^ 4 - 1) * (ComplexAnalyticNs164 * h_step_hyp_48928)) (by
    push_cast
    exact polynomial_rings_eq_of_mvpoly_poly_lem_560 _ (e * x0 ^ 5) _ _ (by simp only [coreArithmeticDef_2818, h_step_hyp_28064, h_step_hyp_15354, h_step_hyp_47852]; ring) h_step_hyp_42688
      (by rw [Valuation.map_mul, Valuation.map_pow]))
  have prop_fld_2338 := hr (1 + 1) (by
    rw [show (((1 + 1 : w.valuationSubring)) : F) = 2 by push_cast; ring]
    exact h2)
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_neg] at r1 r2 matrix_linear_le_lem_238 matrix_linear_le_lem_1950 val_fld_864 prop_fld_2136 prop_fld_1418 prop_fld_2338
  have key := artin_galois_prop_lem_1334 (by linear_combination prop_fld_2338)
    (IsLocalRing.residue w.valuationSubring MatrixLinearNs1718) (IsLocalRing.residue w.valuationSubring WittSubspaceNs1126)
    (IsLocalRing.residue w.valuationSubring ComplexAnalyticNs164) (IsLocalRing.residue w.valuationSubring h_step_hyp_48928)
    (IsLocalRing.residue w.valuationSubring h_step_hyp_11576) (IsLocalRing.residue w.valuationSubring TensorLiouvilleNs174)
    (IsLocalRing.residue w.valuationSubring h_step_hyp_6040) (IsLocalRing.residue w.valuationSubring U)
    (IsLocalRing.residue w.valuationSubring V)
    (hu1 MatrixLinearNs1718 x1 h_le_hyp_11368 hx1) (hu1 WittSubspaceNs1126 core_arithmetic_le_lem_5742 h_mem_hyp_2592 hx2) (by linear_combination r1) (by linear_combination r2)
    (by linear_combination matrix_linear_le_lem_238) (by linear_combination matrix_linear_le_lem_1950) (by linear_combination val_fld_864)
    (by linear_combination prop_fld_2136) (by linear_combination prop_fld_1418)
  have hT : w ((U * (1 - MatrixLinearNs1718 ^ 4) - (1 - WittSubspaceNs1126 ^ 4) * (MatrixLinearNs1718 * h_step_hyp_6040) : w.valuationSubring) : F) < 1 :=
    (val_iff_lem_96 w _).1 (by
      simp only [map_sub, map_mul, map_pow, map_one]
      linear_combination key)
  push_cast at hT
  have hfac : m0 * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - core_arithmetic_le_lem_5742 ^ 4) * (x1 * h_le_hyp_14884) =
      ((U : F) * (1 - MatrixLinearNs1718 ^ 4) - (1 - WittSubspaceNs1126 ^ 4) * (MatrixLinearNs1718 * h_step_hyp_6040)) * (e * x0 ^ 5) := by
    simp only [combinatoricsGraphDef_120, h_step_hyp_28064, h_step_hyp_37350, h_step_hyp_16654]; ring
  rw [hfac, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
  calc _ < 1 * (w e * w x0 ^ 5) :=
        mul_lt_mul_of_pos_right hT (zero_lt_iff.2 (mul_ne_zero hwe (pow_ne_zero _ hw0)))
    _ = w e * w x0 ^ 5 := one_mul _

theorem artin_galois_prop_lem_1996 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X)
    (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) (hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (h_eq_hyp_2426 : ∀ k, derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (core_arithmetic_eq_lem_7230 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a) :
    ∀ k, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 k a) 0 * (coreArithmeticDef_182 k a 0 ^ 4 - coreArithmeticDef_182 k a 1 ^ 4) -
      (coreArithmeticDef_182 k a 0 ^ 4 - coreArithmeticDef_182 k a 2 ^ 4) * (coreArithmeticDef_182 k a 1 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 2 3)) <
        tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 7 := by
  intro k
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hnA : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := by rw [← core_arithmetic_eq_lem_7230 0]; exact (Valuation.ne_zero_iff _).2 (hs.ne 0)
  have mvpoly_poly_coeff_eq_lem_106 : ∀ k' i, ∃ j, coreArithmeticDef_182 k' a i = a j := by
    intro k' i
    fin_cases k' <;> fin_cases i <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170]
  have hk : ∃ k', coreArithmeticDef_182 k' a = coreArithmeticDef_182 1 (coreArithmeticDef_182 k a) := by
    fin_cases k
    · exact ⟨1, by funext i; fin_cases i <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170]⟩
    · exact ⟨0, by funext i; fin_cases i <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170]⟩
    · exact ⟨3, by funext i; fin_cases i <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170]⟩
    · exact ⟨2, by funext i; fin_cases i <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170]⟩
  have h_step_hyp_46104 : coreArithmeticDef_182 k a 0 ^ 8 + coreArithmeticDef_182 k a 3 ^ 8 = coreArithmeticDef_182 k a 1 ^ 8 + coreArithmeticDef_182 k a 2 ^ 8 := by
    have h := hs.eq
    fin_cases k <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170] <;>
      first | linear_combination h | linear_combination -h
  have h_step_hyp_52604 : coreArithmeticDef_182 k a 0 ^ 7 * D (coreArithmeticDef_182 k a 0) + coreArithmeticDef_182 k a 3 ^ 7 * D (coreArithmeticDef_182 k a 3) =
      coreArithmeticDef_182 k a 1 ^ 7 * D (coreArithmeticDef_182 k a 1) + coreArithmeticDef_182 k a 2 ^ 7 * D (coreArithmeticDef_182 k a 2) := by
    have h := congrArg D h_step_hyp_46104
    simp [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h_dvd_hyp_98 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_dvd_hyp_98
    linear_combination h
  have h_step_hyp_15788 : coreArithmeticDef_182 k a 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 0 3 =
      coreArithmeticDef_182 k a 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3 + coreArithmeticDef_182 k a 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 2 3 := by
    simp only [mvpoly_poly_coeff_ne_zero_lem]
    linear_combination D (coreArithmeticDef_182 k a 3) * h_step_hyp_46104 - coreArithmeticDef_182 k a 3 * h_step_hyp_52604
  have h_step_hyp_1468 : coreArithmeticDef_182 k a 0 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 2 3 - coreArithmeticDef_182 k a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 0 3 +
      coreArithmeticDef_182 k a 3 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 0 2 = 0 := by
    simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
  have hq' : Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) =
      S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) := hq
  have hle : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) := by
    intro i j
    rw [← hq']
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 = S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) := by
    rw [← hq']
    exact div_mul_cancel₀ _ (pow_ne_zero _ hnA)
  have he : mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2 ≠ 0 := by
    intro h0
    have matrix_linear_le_lem_662 := hle 0 1
    rw [h0, Valuation.map_zero] at matrix_linear_le_lem_662
    exact hs.core_arithmetic_exists_lem_1016 0 1 (by decide) ((Valuation.zero_iff _).1 (le_antisymm matrix_linear_le_lem_662 zero_le))
  have hwb : ∀ i, S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := fun i => by
    obtain ⟨j, hj⟩ := mvpoly_poly_coeff_eq_lem_106 k i
    rw [hj, core_arithmetic_eq_lem_7230]
  have polynomial_rings_eq_lem_496 : coreArithmeticDef_182 k a 0 ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hwb 0]; exact hnA)
  have matrix_linear_eq_lem_8968 : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) i j) ≤ S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) := by
    intro i j
    obtain ⟨i', hi⟩ := mvpoly_poly_coeff_eq_lem_106 k i
    obtain ⟨j', hj⟩ := mvpoly_poly_coeff_eq_lem_106 k j
    have h : mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) i j = mvpoly_poly_coeff_ne_zero_lem D a i' j' := by simp only [mvpoly_poly_coeff_ne_zero_lem, hi, hj]
    rw [h]
    exact hle i' j'
  have hc1 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 6 =
      (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) * S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k a 0)) ^ 2 := by
    rw [← hep, hwb 0]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have norm_le_lem_26 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 7 =
      S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) * S.polynomial_rings_lt_lem_158 (coreArithmeticDef_182 k a 0) ^ 5 := by
    rw [← hep, hwb 0]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have h_eq_hyp_3718 := artin_galois_prop_lem_1238 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO h_step_hyp_18170 hX hjm h_eq_hyp_2426 core_arithmetic_eq_lem_7230
  obtain ⟨k', hk'⟩ := hk
  have H0 := h_eq_hyp_3718 k
  have H1 := h_eq_hyp_3718 k'
  rw [hk'] at H1
  have h_eq_hyp_1916 : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 1 (coreArithmeticDef_182 k a)) 0 ^ 2 +
      coreArithmeticDef_182 k a 3 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 0 2 * (coreArithmeticDef_182 k a 0 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 3 2)) <
        tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 6 := H1.1
  have primeZmodPrimeDef_2 : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 1 (coreArithmeticDef_182 k a)) 0 * (coreArithmeticDef_182 k a 1 ^ 4 - coreArithmeticDef_182 k a 3 ^ 4) -
      (coreArithmeticDef_182 k a 1 ^ 4 - coreArithmeticDef_182 k a 0 ^ 4) * (coreArithmeticDef_182 k a 3 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 0 2)) <
        tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 7 := H1.2
  rw [show mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 3 2 = -mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 2 3 by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring] at h_eq_hyp_1916
  rw [hc1] at h_eq_hyp_1916
  rw [norm_le_lem_26] at primeZmodPrimeDef_2
  have h_le_hyp_11360 := H0.1
  have h_eq_hyp_3424 := H0.2
  rw [hc1] at h_le_hyp_11360
  rw [norm_le_lem_26] at h_eq_hyp_3424
  have hfin := artin_galois_prop_lem_1458 S.polynomial_rings_lt_lem_158 h2 (coreArithmeticDef_182 k a 0) (coreArithmeticDef_182 k a 1) (coreArithmeticDef_182 k a 2)
    (coreArithmeticDef_182 k a 3) (mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 0 2) (mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 0 3) (mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3)
    (mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 2 3) (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 k a) 0) (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 1 (coreArithmeticDef_182 k a)) 0)
    (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) polynomial_rings_eq_lem_496 he (by rw [hwb, hwb]) (by rw [hwb, hwb]) (by rw [hwb, hwb])
    (matrix_linear_eq_lem_8968 0 2) (matrix_linear_eq_lem_8968 0 3) (matrix_linear_eq_lem_8968 1 3) (matrix_linear_eq_lem_8968 2 3) h_step_hyp_46104 h_step_hyp_15788 h_step_hyp_1468 h_le_hyp_11360 h_eq_hyp_3424 h_eq_hyp_1916 primeZmodPrimeDef_2
  rw [← norm_le_lem_26] at hfin
  exact hfin

theorem artin_galois_lt_lem_266 {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} {x y : F}
    (hx : w x = N) (hy : w y < N) : w (y ^ 8) < w (x ^ 8) ∧ w (x ^ 8) = N ^ 8 := by
  rw [map_pow, map_pow, hx]
  exact ⟨pow_lt_pow_left₀ hy zero_le (by norm_num), rfl⟩

theorem artin_galois_eq_lem_7700 {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} (hN : N ≠ 0)
    {x y : F} (hx : w x ≤ N) (hy : w y ≤ N) (h : N ^ 8 ≤ w (x ^ 8 - y ^ 8)) :
    w (x ^ 4 - y ^ 4) = N ^ 4 := by
  have h_le_hyp_7894 : w (x ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4
  have h_norm_le_hyp_32 : w (y ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4
  have hs : w (x ^ 4 - y ^ 4) ≤ N ^ 4 := (Valuation.map_sub _ _ _).trans (max_le h_le_hyp_7894 h_norm_le_hyp_32)
  have ha : w (x ^ 4 + y ^ 4) ≤ N ^ 4 := (Valuation.map_add _ _ _).trans (max_le h_le_hyp_7894 h_norm_le_hyp_32)
  refine le_antisymm hs (not_lt.mp fun hlt => ?_)
  have e : x ^ 8 - y ^ 8 = (x ^ 4 - y ^ 4) * (x ^ 4 + y ^ 4) := by ring
  rw [e, map_mul] at h
  have val_fld_5996 : 0 < N ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_step_hyp_9564 : w (x ^ 4 - y ^ 4) * w (x ^ 4 + y ^ 4) < N ^ 8 :=
    calc _ ≤ w (x ^ 4 - y ^ 4) * N ^ 4 := mul_le_mul' le_rfl ha
      _ < N ^ 4 * N ^ 4 := mul_lt_mul_of_pos_right hlt val_fld_5996
      _ = N ^ 8 := by rw [← pow_add]
  exact absurd h (not_le.mpr h_step_hyp_9564)

theorem artin_galois_eq_lem_3668 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {N : Γ}
    (hN : N ≠ 0) {x y : F} (hx : w x ≤ N) (hy : w y ≤ N) (h : N ^ 8 ≤ w (x ^ 8 + y ^ 8)) :
    w (x ^ 4 - y ^ 4) = N ^ 4 := by
  have h_le_hyp_7894 : w (x ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4
  have h_norm_le_hyp_32 : w (y ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4
  have hs : w (x ^ 4 - y ^ 4) ≤ N ^ 4 := (Valuation.map_sub _ _ _).trans (max_le h_le_hyp_7894 h_norm_le_hyp_32)
  refine le_antisymm hs (not_lt.mp fun hlt => ?_)
  have e : x ^ 8 + y ^ 8 = (x ^ 4 - y ^ 4) ^ 2 + 2 * (x ^ 4 * y ^ 4) := by ring
  have h_le_hyp_6158 : 0 < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h1 : w ((x ^ 4 - y ^ 4) ^ 2) < N ^ 8 := by
    rw [map_pow]
    calc _ < (N ^ 4) ^ 2 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
      _ = N ^ 8 := by rw [← pow_mul]
  have h3 : w (2 * (x ^ 4 * y ^ 4)) < N ^ 8 := by
    rw [map_mul, map_mul]
    calc _ ≤ w 2 * (N ^ 4 * N ^ 4) := mul_le_mul' le_rfl (mul_le_mul' h_le_hyp_7894 h_norm_le_hyp_32)
      _ = w 2 * N ^ 8 := by rw [← pow_add]
      _ < N ^ 8 := mul_lt_of_lt_one_left h_le_hyp_6158 h2
  have h_step_hyp_9564 := (Valuation.map_add w _ _).trans_lt (max_lt h1 h3)
  rw [← e] at h_step_hyp_9564
  exact absurd h (not_le.mpr h_step_hyp_9564)

theorem artin_galois_prop_lem_842 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X)
    (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) (hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (h_eq_hyp_2426 : ∀ k, derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (hk : ∃ k, S.polynomial_rings_lt_lem_158 (a k) < norm_le_lem S.polynomial_rings_lt_lem_158 a) :
    S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 := by
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by exact_mod_cast S.small
  obtain ⟨k, hk⟩ := hk
  have h_step_hyp_31388 : ∀ i, i ≠ k → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := fun i hi => by
    have h := h_step_hyp_18170 i k hi
    rcases le_total (S.polynomial_rings_lt_lem_158 (a k)) (S.polynomial_rings_lt_lem_158 (a i)) with hki | hik
    · rwa [max_eq_left hki] at h
    · rw [max_eq_right hik] at h; exact absurd h hk.ne
  have hle : ∀ i, S.polynomial_rings_lt_lem_158 (a i) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a := fun i =>
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (a i)) (Finset.mem_univ i)
  have hN : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_ne k
    rw [← h_step_hyp_31388 i hi]; simpa using hs.ne i
  have CoreArithmeticNs2980 := fun i (hi : i ≠ k) => artin_galois_lt_lem_266 S.polynomial_rings_lt_lem_158 (h_step_hyp_31388 i hi) hk
  have sub := fun i j => artin_galois_eq_lem_7700 S.polynomial_rings_lt_lem_158 hN (hle i) (hle j)
  have add := fun i j => artin_galois_eq_lem_3668 S.polynomial_rings_lt_lem_158 h2 hN (hle i) (hle j)
  have h_eq_hyp_6922 : a 0 ^ 8 - a 1 ^ 8 = a 2 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have h_step_hyp_17738 : a 0 ^ 8 - a 2 ^ 8 = a 1 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have h_eq_hyp_8098 : a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have h_le_hyp_14932 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases h_le_hyp_14932 with rfl | rfl | rfl | rfl
  · have PolynomialRingsNs1186 := CoreArithmeticNs2980 1 (by decide); have MatrixLinearNs1124 := CoreArithmeticNs2980 2 (by decide); have PolynomialRingsNs2176 := CoreArithmeticNs2980 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, add 1 2 ?_⟩
    · exact ((Valuation.map_sub_eq_of_lt_right _ PolynomialRingsNs1186.1).trans PolynomialRingsNs1186.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_right _ MatrixLinearNs1124.1).trans MatrixLinearNs1124.2).ge
    · rw [h_eq_hyp_8098]; exact ((Valuation.map_add_eq_of_lt_right _ PolynomialRingsNs2176.1).trans PolynomialRingsNs2176.2).ge
  · have artinGaloisDef_144 := CoreArithmeticNs2980 0 (by decide); have MatrixLinearNs1124 := CoreArithmeticNs2980 2 (by decide); have PolynomialRingsNs2176 := CoreArithmeticNs2980 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, sub 1 2 ?_⟩
    · exact ((Valuation.map_sub_eq_of_lt_left _ artinGaloisDef_144.1).trans artinGaloisDef_144.2).ge
    · rw [h_step_hyp_17738]; exact ((Valuation.map_sub_eq_of_lt_right _ PolynomialRingsNs2176.1).trans PolynomialRingsNs2176.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_right _ MatrixLinearNs1124.1).trans MatrixLinearNs1124.2).ge
  · have artinGaloisDef_144 := CoreArithmeticNs2980 0 (by decide); have PolynomialRingsNs1186 := CoreArithmeticNs2980 1 (by decide); have PolynomialRingsNs2176 := CoreArithmeticNs2980 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, sub 1 2 ?_⟩
    · rw [h_eq_hyp_6922]; exact ((Valuation.map_sub_eq_of_lt_right _ PolynomialRingsNs2176.1).trans PolynomialRingsNs2176.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_left _ artinGaloisDef_144.1).trans artinGaloisDef_144.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_left _ PolynomialRingsNs1186.1).trans PolynomialRingsNs1186.2).ge
  · have artinGaloisDef_144 := CoreArithmeticNs2980 0 (by decide); have PolynomialRingsNs1186 := CoreArithmeticNs2980 1 (by decide); have MatrixLinearNs1124 := CoreArithmeticNs2980 2 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, add 1 2 ?_⟩
    · rw [h_eq_hyp_6922]; exact ((Valuation.map_sub_eq_of_lt_left _ MatrixLinearNs1124.1).trans MatrixLinearNs1124.2).ge
    · rw [h_step_hyp_17738]; exact ((Valuation.map_sub_eq_of_lt_left _ PolynomialRingsNs1186.1).trans PolynomialRingsNs1186.2).ge
    · rw [h_eq_hyp_8098]; exact ((Valuation.map_add_eq_of_lt_left _ artinGaloisDef_144.1).trans artinGaloisDef_144.2).ge

theorem artin_galois_lt_lem_154 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x y : F) (N : Γ) (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 2 - y ^ 2) < N ^ 2) :
    w (x - y) < N := by
  by_contra hc
  push_neg at hc
  have heq : w (x - y) = N :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (max_le hx hy)) hc
  have hN : N ≠ 0 := by
    rintro rfl
    simp at h
  have val_fld_4070 : 0 < N := zero_lt_iff.mpr hN
  have e : x ^ 2 - y ^ 2 = (x - y) ^ 2 + 2 * y * (x - y) := by ring
  have hs : w (2 * y * (x - y)) < w ((x - y) ^ 2) := by
    rw [map_mul, map_mul, map_pow, heq, sq]
    calc w 2 * w y * N ≤ w 2 * N * N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy zero_le') zero_le'
      _ < N * N := mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left val_fld_4070 h2) val_fld_4070
  rw [e, Valuation.map_add_eq_of_lt_left _ hs, map_pow, heq] at h
  exact lt_irrefl _ h

theorem artin_galois_lt_lem_756 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x y : F) (N : Γ) (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 4 - y ^ 4) < N ^ 4) :
    w (x - y) < N := by
  have hx2 : w (x ^ 2) ≤ N ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le' hx 2
  have hy2 : w (y ^ 2) ≤ N ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le' hy 2
  have e1 : (x ^ 2) ^ 2 - (y ^ 2) ^ 2 = x ^ 4 - y ^ 4 := by ring
  have e2 : (N ^ 2) ^ 2 = N ^ 4 := by rw [← pow_mul]
  refine artin_galois_lt_lem_154 w h2 x y N hx hy ?_
  exact artin_galois_lt_lem_154 w h2 (x ^ 2) (y ^ 2) (N ^ 2) hx2 hy2 (by rw [e1, e2]; exact h)

theorem artin_galois_lt_lem_226 {F : Type} [Field F] (w : Valuation F Γ) (n P R A C : F)
    (M Q : Γ) (hM : 0 < M) (hn : w n ≤ M) (hA : w A ≤ M) (hP : w P < Q) (hR : w R = Q)
    (h1 : w (n ^ 2 + A * C) < M ^ 2) (h3 : w (n * P - R * C) < M * Q) :
    w C < M ∧ w n < M := by
  have h_le_hyp_10786 : w (n * P) < M * Q := by
    rw [map_mul]
    calc w n * w P ≤ M * w P := mul_le_mul_of_nonneg_right hn zero_le'
      _ < M * Q := mul_lt_mul_of_pos_left hP hM
  have h_step_hyp_58062 : w (R * C) < M * Q := by
    have e : R * C = n * P - (n * P - R * C) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h_le_hyp_10786 h3)
  have hC : w C < M := by
    by_contra hc
    push_neg at hc
    rw [map_mul, hR, mul_comm] at h_step_hyp_58062
    exact absurd h_step_hyp_58062 (not_lt.mpr (mul_le_mul_of_nonneg_right hc zero_le'))
  have hAC : w (A * C) < M ^ 2 := by
    rw [map_mul, sq]
    calc w A * w C ≤ M * w C := mul_le_mul_of_nonneg_right hA zero_le'
      _ < M * M := mul_lt_mul_of_pos_left hC hM
  have hn2 : w (n ^ 2) < M ^ 2 := by
    have e : n ^ 2 = (n ^ 2 + A * C) - A * C := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hAC)
  rw [map_pow] at hn2
  exact ⟨hC, lt_of_pow_lt_pow_left₀ 2 hM.le hn2⟩

theorem artin_galois_eq_lem_3458 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (b i) = N) : norm_le_lem w b = N := by
  unfold norm_le_lem
  apply le_antisymm (Finset.sup_le fun i _ => (h i).le)
  rw [← h 0]
  exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)

theorem artin_galois_eq_lem_8506 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : ∀ x, σ (σ x) = x) : norm_le_lem w (a ∘ σ) = norm_le_lem w a ∧ tensor_liouville_eq_lem D w (a ∘ σ) = tensor_liouville_eq_lem D w a := by
  have hn : norm_le_lem w (a ∘ σ) = norm_le_lem w a := by
    unfold norm_le_lem
    apply le_antisymm
    · exact Finset.sup_le fun i _ =>
        Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ i))
    · refine Finset.sup_le fun i _ => ?_
      have := Finset.le_sup (f := fun i => w ((a ∘ σ) i)) (Finset.mem_univ (σ i))
      simpa [hσ] using this
  refine ⟨hn, ?_⟩
  unfold tensor_liouville_eq_lem
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => Finset.le_sup (f := fun q : Fin 4 × Fin 4 =>
      w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D (a ∘ σ) q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
    simpa [mvpoly_poly_coeff_ne_zero_lem, hσ] using this

theorem artin_galois_eq_lem_10060 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    w (polynomial_rings_eq_lem D δ (coreArithmeticDef_182 k a) 0) = w (polynomial_rings_eq_lem D δ a k) := by
  have key : polynomial_rings_eq_lem D δ (coreArithmeticDef_182 k a) 0 = polynomial_rings_eq_lem D δ a k ∨ polynomial_rings_eq_lem D δ (coreArithmeticDef_182 k a) 0 = -polynomial_rings_eq_lem D δ a k := by
    fin_cases k <;>
      first
      | (left; rfl)
      | (left; unfold polynomial_rings_eq_lem; congr 1
         simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, coreArithmeticDef_182, core_arithmetic_prop_lem_170, Fin.succAbove] <;> ring1)
      | (right; unfold polynomial_rings_eq_lem; rw [← mul_neg]; congr 1
         simp [mvpolyPolyMvpolyDef, Matrix.det_fin_three, coreArithmeticDef_182, core_arithmetic_prop_lem_170, Fin.succAbove] <;> ring1)
  rcases key with h | h <;> rw [h]
  rw [Valuation.map_neg]

theorem artin_galois_eq_lem_3196 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    w (polynomial_rings_eq_lem D δ (a ∘ ![0, 2, 1, 3]) k) = w (polynomial_rings_eq_lem D δ a (![0, 2, 1, 3] k)) := by
  have key : polynomial_rings_eq_lem D δ (a ∘ ![0, 2, 1, 3]) k = polynomial_rings_eq_lem D δ a (![0, 2, 1, 3] k) ∨
      polynomial_rings_eq_lem D δ (a ∘ ![0, 2, 1, 3]) k = -polynomial_rings_eq_lem D δ a (![0, 2, 1, 3] k) := by
    fin_cases k <;>
      first
      | (left; simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove] <;> ring1)
      | (right; simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove] <;> ring1)
  rcases key with h | h <;> rw [h]
  rw [Valuation.map_neg]

theorem artin_galois_prop_lem_2240 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (E N : Γ)
    (hE : 0 < E) (hN : 0 < N) (hb : ∀ i, w (b i) = N)
    (matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ E * N ^ 2) (hn : w (polynomial_rings_eq_lem D δ b 0) ≤ E * N ^ 3)
    (h1 : w (polynomial_rings_eq_lem D δ b 0 ^ 2 + (b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3) * (b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 3)) < E ^ 2 * N ^ 6)
    (h2 : w (polynomial_rings_eq_lem D δ b 0 * (b 0 ^ 4 - b 2 ^ 4) - (b 0 ^ 4 - b 1 ^ 4) * (b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3)) <
      E * N ^ 7)
    (h3 : w (polynomial_rings_eq_lem D δ b 0 * (b 0 ^ 4 - b 1 ^ 4) - (b 0 ^ 4 - b 2 ^ 4) * (b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 3)) <
      E * N ^ 7) :
    (w (b 0 ^ 4 - b 1 ^ 4) < N ^ 4 → w (b 0 ^ 4 - b 2 ^ 4) = N ^ 4 →
      w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) < E * N ^ 2 ∧ w (polynomial_rings_eq_lem D δ b 0) < E * N ^ 3) ∧
    (w (b 0 ^ 4 - b 2 ^ 4) < N ^ 4 → w (b 0 ^ 4 - b 1 ^ 4) = N ^ 4 →
      w (mvpoly_poly_coeff_ne_zero_lem D b 1 3) < E * N ^ 2 ∧ w (polynomial_rings_eq_lem D δ b 0) < E * N ^ 3) := by
  have hM : 0 < E * N ^ 3 := mul_pos hE (pow_pos hN 3)
  have h_step_hyp_47514 : E ^ 2 * N ^ 6 = (E * N ^ 3) ^ 2 := by rw [mul_pow, ← pow_mul]
  have h_step_hyp_46400 : E * N ^ 7 = E * N ^ 3 * N ^ 4 := by rw [mul_assoc, ← pow_add]
  have matrix_linear_eq_lem_9940 : E * N ^ 3 = N * (E * N ^ 2) := by rw [mul_left_comm, ← pow_succ']
  have hx : ∀ i j k, w (b i * mvpoly_poly_coeff_ne_zero_lem D b j k) ≤ E * N ^ 3 := by
    intro i j k
    rw [map_mul, hb i, matrix_linear_eq_lem_9940]
    exact mul_le_mul_of_nonneg_left (matrix_linear_eq_lem_8968 j k) zero_le'
  have h_step_hyp_47216 : ∀ i (x : F), w (b i * x) < E * N ^ 3 → w x < E * N ^ 2 := by
    intro i x hx'
    rw [map_mul, hb i, matrix_linear_eq_lem_9940] at hx'
    by_contra hc
    push_neg at hc
    exact absurd hx' (not_lt.mpr (mul_le_mul_of_nonneg_left hc zero_le'))
  rw [h_step_hyp_47514] at h1
  rw [h_step_hyp_46400] at h2 h3
  refine ⟨fun hP hR => ?_, fun hR hP => ?_⟩
  · obtain ⟨hC, hn'⟩ := artin_galois_lt_lem_226 w _ _ _ _ _ _ _ hM hn (hx 2 1 3) hP hR h1 h3
    exact ⟨h_step_hyp_47216 1 _ hC, hn'⟩
  · have h_eq_hyp_8490 : w (polynomial_rings_eq_lem D δ b 0 ^ 2 + (b 1 * mvpoly_poly_coeff_ne_zero_lem D b 2 3) * (b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3)) <
        (E * N ^ 3) ^ 2 := by
      rw [mul_comm (b 1 * _)]
      exact h1
    obtain ⟨hC, hn'⟩ := artin_galois_lt_lem_226 w _ _ _ _ _ _ _ hM hn (hx 1 2 3) hR hP h_eq_hyp_8490 h2
    exact ⟨h_step_hyp_47216 2 _ hC, hn'⟩

theorem artin_galois_prop_lem_2624 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (E N : Γ)
    (hE : 0 < E) (hN : 0 < N) (hb : ∀ i, w (b i) = N) (hep : E ≤ tensor_liouville_eq_lem D w b)
    (hbe : w (b 0 ^ 8 - b 1 ^ 8) < N ^ 8) (matrix_linear_le_lem_662 : w (mvpoly_poly_coeff_ne_zero_lem D b 0 1) < E * N ^ 2)
    (h23 : w (mvpoly_poly_coeff_ne_zero_lem D b 2 3) < E * N ^ 2) (hmi : ∀ k, w (polynomial_rings_eq_lem D δ b k) < E * N ^ 3) :
    CombinatoricsGraphNs72 D w δ b := by
  have hnA : norm_le_lem w b = N := artin_galois_eq_lem_3458 w b N hb
  have hem : IsCoreArithmeticEqPred w b = 1 := by
    rw [IsCoreArithmeticEqPred, hnA, hb 0, hb 1, max_self, div_self hN.ne']
  unfold CombinatoricsGraphNs72
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hx : ∀ i, w (core_arithmetic_prop_lem_170 b i) = N := by
      intro i
      fin_cases i <;> simp [core_arithmetic_prop_lem_170, hb]
    rw [IsCoreArithmeticEqPred, artin_galois_eq_lem_3458 w _ N hx, hx 0, hx 1, max_self, div_self hN.ne']
  · rw [absDef, artinGaloisDef_44, hnA, div_lt_iff₀ (pow_pos hN 8), one_mul]
    exact hbe
  · refine lt_of_lt_of_le ?_ hep
    rw [polynomial_rings_eq_lem_2, hnA, div_lt_iff₀ (pow_pos hN 2)]
    exact max_lt matrix_linear_le_lem_662 h23
  · refine lt_of_lt_of_le ?_ hep
    unfold matrix_linear_ne_zero_lem_760
    rw [Finset.sup_lt_iff (by simpa using hE)]
    intro k _
    rw [mvpolyPolySumDef_62, hnA, div_lt_iff₀ (pow_pos hN 3)]
    exact hmi k

theorem artin_galois_prop_lem_1290 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X)
    (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) (hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (h_eq_hyp_2426 : ∀ k, derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (core_arithmetic_eq_lem_7230 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h_step_hyp_55524 : ∀ k, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 k a) 0 ^ 2 +
        (coreArithmeticDef_182 k a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3) * (coreArithmeticDef_182 k a 1 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 2 3)) <
          tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 6 ∧
      S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 k a) 0 * (coreArithmeticDef_182 k a 0 ^ 4 - coreArithmeticDef_182 k a 2 ^ 4) -
        (coreArithmeticDef_182 k a 0 ^ 4 - coreArithmeticDef_182 k a 1 ^ 4) * (coreArithmeticDef_182 k a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3)) <
          tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 7)
    (h_le_hyp_5428 : ∀ k, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 k a) 0 * (coreArithmeticDef_182 k a 0 ^ 4 - coreArithmeticDef_182 k a 1 ^ 4) -
        (coreArithmeticDef_182 k a 0 ^ 4 - coreArithmeticDef_182 k a 2 ^ 4) * (coreArithmeticDef_182 k a 1 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 2 3)) <
          tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 7) :
    S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 := by
  obtain ⟨N, h_tot_deg_le_hyp_6⟩ : ∃ N, norm_le_lem S.polynomial_rings_lt_lem_158 a = N := ⟨_, rfl⟩
  obtain ⟨E, h_tot_deg_le_hyp_34⟩ : ∃ E, tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a = E := ⟨_, rfl⟩
  rw [h_tot_deg_le_hyp_6] at core_arithmetic_eq_lem_7230 hO h_step_hyp_55524 h_le_hyp_5428 ⊢
  rw [h_tot_deg_le_hyp_34] at hjm h_step_hyp_55524 h_le_hyp_5428
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have val_fld_4070 : N ≠ 0 := by
    rw [← core_arithmetic_eq_lem_7230 0]
    simpa using hs.ne 0
  have hN : 0 < N := zero_lt_iff.mpr val_fld_4070
  have matrix_linear_eq_lem_8968 : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ E * N ^ 2 := by
    intro i j
    rw [← h_tot_deg_le_hyp_34, tensor_liouville_eq_lem, h_tot_deg_le_hyp_6, div_mul_cancel₀ _ (pow_ne_zero _ val_fld_4070)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have h_eq_hyp_6414 : 0 < E := by
    have matrix_linear_le_lem_662 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1) ≠ 0 := by simpa using hs.core_arithmetic_exists_lem_1016 0 1 (by decide)
    refine zero_lt_iff.mpr fun hE => matrix_linear_le_lem_662 (le_antisymm ?_ zero_le')
    simpa [hE] using matrix_linear_eq_lem_8968 0 1
  have hmi : ∀ k, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 a k) ≤ E * N ^ 3 := by
    intro k
    have := le_trans (Finset.le_sup (f := mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 a) (Finset.mem_univ k)) hjm
    rwa [mvpolyPolySumDef_62, h_tot_deg_le_hyp_6, div_le_iff₀ (pow_pos hN 3)] at this
  have val_fld_5760 : ∀ i, S.polynomial_rings_lt_lem_158 (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, core_arithmetic_eq_lem_7230]
  have hle : ∀ i j, S.polynomial_rings_lt_lem_158 (a i ^ 4 - a j ^ 4) ≤ N ^ 4 := fun i j =>
    le_trans (Valuation.map_sub _ _ _) (max_le (val_fld_5760 i).le (val_fld_5760 j).le)
  have h_dvd_hyp_98 : ∀ i j, S.polynomial_rings_lt_lem_158 (a i ^ 4 - a j ^ 4) < N ^ 4 → S.polynomial_rings_lt_lem_158 (a i ^ 8 - a j ^ 8) < N ^ 8 := by
    intro i j h
    have e : a i ^ 8 - a j ^ 8 = (a i ^ 4 - a j ^ 4) * (a i ^ 4 + a j ^ 4) := by ring
    have hs' : S.polynomial_rings_lt_lem_158 (a i ^ 4 + a j ^ 4) ≤ N ^ 4 :=
      le_trans (Valuation.map_add _ _ _) (max_le (val_fld_5760 i).le (val_fld_5760 j).le)
    rw [e, map_mul, show N ^ 8 = N ^ 4 * N ^ 4 by rw [← pow_add]]
    calc _ ≤ S.polynomial_rings_lt_lem_158 (a i ^ 4 - a j ^ 4) * N ^ 4 := mul_le_mul_of_nonneg_left hs' zero_le'
      _ < N ^ 4 * N ^ 4 := mul_lt_mul_of_pos_right h (pow_pos hN 4)
  have h4 : ∀ i j, S.polynomial_rings_lt_lem_158 (a i ^ 8 - a j ^ 8) < N ^ 8 → S.polynomial_rings_lt_lem_158 (a i ^ 4 - a j ^ 4) < N ^ 4 := by
    intro i j h
    refine artin_galois_lt_lem_154 S.polynomial_rings_lt_lem_158 h2 _ _ (N ^ 4) (val_fld_5760 i).le (val_fld_5760 j).le ?_
    have e1 : ∀ x : F, (x ^ 4) ^ 2 = x ^ 8 := fun x => by ring
    rw [e1, e1, ← pow_mul]
    exact h
  have h1 : ∀ i j, S.polynomial_rings_lt_lem_158 (a i ^ 4 - a j ^ 4) < N ^ 4 → S.polynomial_rings_lt_lem_158 (a i - a j) < N := fun i j h =>
    artin_galois_lt_lem_756 S.polynomial_rings_lt_lem_158 h2 _ _ N (core_arithmetic_eq_lem_7230 i).le (core_arithmetic_eq_lem_7230 j).le h
  have h_eq_hyp_3546 : ¬ (S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) < N ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) < N ^ 4) := by
    rintro ⟨hP, hR⟩
    apply hO
    have h_le_hyp_10858 : S.polynomial_rings_lt_lem_158 (a 3 ^ 4 - a 0 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 3 ^ 8 - a 0 ^ 8 = -(a 0 ^ 8 - a 1 ^ 8) - (a 0 ^ 8 - a 2 ^ 8) := by
        linear_combination hs.eq
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ (h_dvd_hyp_98 0 2 hR))
      rw [Valuation.map_neg]
      exact h_dvd_hyp_98 0 1 hP
    have hd : ∀ i, S.polynomial_rings_lt_lem_158 (a i - a 0) < N := by
      intro i
      fin_cases i
      · simpa using hN
      · rw [Valuation.map_sub_swap]
        exact h1 0 1 hP
      · rw [Valuation.map_sub_swap]
        exact h1 0 2 hR
      · exact h1 3 0 h_le_hyp_10858
    intro i j
    have e : a i - a j = (a i - a 0) - (a j - a 0) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hd i) (hd j))
  have h_step_hyp_4030 : ∀ k, ∃ σ : Fin 4 → Fin 4, coreArithmeticDef_182 k a = a ∘ σ := by
    intro k
    fin_cases k
    · exact ⟨id, rfl⟩
    · exact ⟨![1, 0, 3, 2], by funext i; fin_cases i <;> rfl⟩
    · exact ⟨![2, 3, 0, 1], by funext i; fin_cases i <;> rfl⟩
    · exact ⟨![3, 2, 1, 0], by funext i; fin_cases i <;> rfl⟩
  have hI := fun k => artin_galois_prop_lem_2240 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) E N h_eq_hyp_6414 hN
    (by obtain ⟨σ, hσ⟩ := h_step_hyp_4030 k; rw [hσ]; exact fun i => core_arithmetic_eq_lem_7230 (σ i))
    (by obtain ⟨σ, hσ⟩ := h_step_hyp_4030 k; rw [hσ]; exact fun i j => matrix_linear_eq_lem_8968 (σ i) (σ j))
    (by rw [artin_galois_eq_lem_10060]; exact hmi k) (h_step_hyp_55524 k).1 (h_step_hyp_55524 k).2 (h_le_hyp_5428 k)
  have hPf : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = N ^ 4 := by
    by_contra coeff_ne_zero_of_val_lem
    have hP := lt_of_le_of_ne (hle 0 1) coeff_ne_zero_of_val_lem
    have hR : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 := by
      by_contra hne'
      exact h_eq_hyp_3546 ⟨hP, lt_of_le_of_ne (hle 0 2) hne'⟩
    have h23 : S.polynomial_rings_lt_lem_158 (a 2 ^ 4 - a 3 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -hs.eq
      rw [e]
      exact h_dvd_hyp_98 0 1 hP
    have h13 : S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 3 ^ 4) = N ^ 4 := by
      have e : a 1 ^ 4 - a 3 ^ 4 =
          (a 0 ^ 4 - a 2 ^ 4) + (-(a 0 ^ 4 - a 1 ^ 4) + (a 2 ^ 4 - a 3 ^ 4)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, hR]
      rw [hR]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact hP) h23)
    obtain ⟨q0, m0⟩ := (hI 0).1 hP hR
    obtain ⟨-, m1⟩ := (hI 1).1
      (by show S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 0 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact hP)
      (by show S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 3 ^ 4) = N ^ 4; exact h13)
    obtain ⟨core_arithmetic_exists_lem_182, log_sum_prod_exists_lem⟩ := (hI 2).1
      (by show S.polynomial_rings_lt_lem_158 (a 2 ^ 4 - a 3 ^ 4) < N ^ 4; exact h23)
      (by show S.polynomial_rings_lt_lem_158 (a 2 ^ 4 - a 0 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact hR)
    obtain ⟨-, abelian_heights_eq_lem_2914⟩ := (hI 3).1
      (by show S.polynomial_rings_lt_lem_158 (a 3 ^ 4 - a 2 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact h23)
      (by show S.polynomial_rings_lt_lem_158 (a 3 ^ 4 - a 1 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact h13)
    rw [artin_galois_eq_lem_10060] at m0 m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914
    have h_le_hyp_14884 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 2 3) < E * N ^ 2 := q0
    have witt_subspace_lt_lem_56 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 1) < E * N ^ 2 := core_arithmetic_exists_lem_182
    apply ho.1
    refine ⟨(0, false), ?_⟩
    have hch : complex_analytic_eq_lem_4 a (algebraMap K F z) (0, false) = a := rfl
    rw [hch]
    refine artin_galois_prop_lem_2624 D S.polynomial_rings_lt_lem_158 S.δ0 a E N h_eq_hyp_6414 hN core_arithmetic_eq_lem_7230 h_tot_deg_le_hyp_34.ge (h_dvd_hyp_98 0 1 hP) witt_subspace_lt_lem_56 h_le_hyp_14884 ?_
    intro k
    fin_cases k
    exacts [m0, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914]
  have h_poly_hyp_88 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 := by
    by_contra coeff_ne_zero_of_val_lem
    have hR := lt_of_le_of_ne (hle 0 2) coeff_ne_zero_of_val_lem
    have h31 : S.polynomial_rings_lt_lem_158 (a 3 ^ 4 - a 1 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 3 ^ 8 - a 1 ^ 8 = -(a 0 ^ 8 - a 2 ^ 8) := by linear_combination hs.eq
      rw [e, Valuation.map_neg]
      exact h_dvd_hyp_98 0 2 hR
    have h23 : S.polynomial_rings_lt_lem_158 (a 2 ^ 4 - a 3 ^ 4) = N ^ 4 := by
      have e : a 2 ^ 4 - a 3 ^ 4 =
          (a 0 ^ 4 - a 1 ^ 4) + (-(a 0 ^ 4 - a 2 ^ 4) - (a 3 ^ 4 - a 1 ^ 4)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, hPf]
      rw [hPf]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact hR) h31)
    obtain ⟨q0, m0⟩ := (hI 0).2 hR hPf
    obtain ⟨witt_subspace_eq_lem_336, m1⟩ := (hI 1).2
      (by show S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 3 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact h31)
      (by show S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 0 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact hPf)
    obtain ⟨-, log_sum_prod_exists_lem⟩ := (hI 2).2
      (by show S.polynomial_rings_lt_lem_158 (a 2 ^ 4 - a 0 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact hR)
      (by show S.polynomial_rings_lt_lem_158 (a 2 ^ 4 - a 3 ^ 4) = N ^ 4; exact h23)
    obtain ⟨-, abelian_heights_eq_lem_2914⟩ := (hI 3).2
      (by show S.polynomial_rings_lt_lem_158 (a 3 ^ 4 - a 1 ^ 4) < N ^ 4; exact h31)
      (by show S.polynomial_rings_lt_lem_158 (a 3 ^ 4 - a 2 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact h23)
    rw [artin_galois_eq_lem_10060] at m0 m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914
    have hm : ∀ k, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 a k) < E * N ^ 3 := by
      intro k
      fin_cases k
      exacts [m0, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914]
    have h_step_hyp_13354 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 1 3) < E * N ^ 2 := q0
    have h_le_hyp_4778 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 0 2) < E * N ^ 2 := witt_subspace_eq_lem_336
    apply ho.1
    refine ⟨(1, false), ?_⟩
    have hch : complex_analytic_eq_lem_4 a (algebraMap K F z) (1, false) = a ∘ ![0, 2, 1, 3] := by
      funext i
      fin_cases i <;> rfl
    rw [hch]
    have hσ : ∀ x : Fin 4, (![0, 2, 1, 3] : Fin 4 → Fin 4) (![0, 2, 1, 3] x) = x := by decide
    obtain ⟨-, hep⟩ := artin_galois_eq_lem_8506 D S.polynomial_rings_lt_lem_158 a _ hσ
    refine artin_galois_prop_lem_2624 D S.polynomial_rings_lt_lem_158 S.δ0 _ E N h_eq_hyp_6414 hN (fun i => core_arithmetic_eq_lem_7230 _) (hep.trans h_tot_deg_le_hyp_34).ge
      (by show S.polynomial_rings_lt_lem_158 (a 0 ^ 8 - a 2 ^ 8) < N ^ 8; exact h_dvd_hyp_98 0 2 hR) h_le_hyp_4778 h_step_hyp_13354 ?_
    intro k
    rw [artin_galois_eq_lem_3196]
    exact hm _
  exact ⟨hPf, h_poly_hyp_88⟩

theorem artin_galois_lt_lem_242 {x y X Y : Γ} (hx : x ≤ X) (hy : y < Y) (hX : X ≠ 0) :
    x * y < X * Y :=
  lt_of_le_of_lt (mul_le_mul' hx le_rfl) (mul_lt_mul_of_pos_left hy (zero_lt_iff.2 hX))

theorem artin_galois_eq_lem_1038 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (c i) = N) : norm_le_lem w c = N := by
  unfold norm_le_lem
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty N

theorem artin_galois_eq_lem_7186 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (c i) = N) (hN : N ≠ 0) : IsCoreArithmeticEqPred w c = 1 := by
  unfold IsCoreArithmeticEqPred
  rw [artin_galois_eq_lem_1038 w c N h, h 0, h 1, max_self, div_self hN]

theorem artin_galois_le_lem_2180 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (hN : norm_le_lem w a ≠ 0) (i j : Fin 4) :
    w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2 := by
  unfold tensor_liouville_eq_lem
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem artin_galois_le_lem_1090 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (Y : Γ) (hN : norm_le_lem w a ≠ 0)
    (h : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ Y * norm_le_lem w a ^ 2) : tensor_liouville_eq_lem D w a ≤ Y := by
  unfold tensor_liouville_eq_lem
  rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN))]
  exact Finset.sup_le fun q _ => h q.1 q.2

theorem artin_galois_le_lem_1352 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a c : Fin 4 → F) (hN : norm_le_lem w a ≠ 0)
    (hc : ∀ i, ∃ j, c i = a j) (i j : Fin 4) :
    w (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ tensor_liouville_eq_lem D w a * norm_le_lem w a ^ 2 := by
  obtain ⟨i', hi⟩ := hc i
  obtain ⟨j', hj⟩ := hc j
  have e : mvpoly_poly_coeff_ne_zero_lem D c i j = mvpoly_poly_coeff_ne_zero_lem D a i' j' := by simp only [mvpoly_poly_coeff_ne_zero_lem, hi, hj]
  rw [e]
  exact artin_galois_le_lem_2180 D w a hN i' j'

theorem artin_galois_exists_lem_900 {F : Type} [Field F] (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, coreArithmeticDef_182 k a i = a j := by
  fin_cases k <;> fin_cases i <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170]

theorem artin_galois_eq_lem_694 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a c : Fin 4 → F) (σ : Fin 4 → Fin 4) (hc : ∀ i, D (c i) = 0)
    (i j : Fin 4) :
    mvpoly_poly_coeff_ne_zero_lem D (fun k => c k * a (σ k)) i j = c i * c j * mvpoly_poly_coeff_ne_zero_lem D a (σ i) (σ j) := by
  simp only [mvpoly_poly_coeff_ne_zero_lem, Derivation.leibniz, hc, smul_eq_mul, mul_zero, add_zero]
  ring

theorem artin_galois_le_lem_752 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (hx : w x = N) (hy : w y ≤ E * N ^ 2) : w (x * y) ≤ E * N ^ 3 := by
  rw [map_mul, hx]
  calc N * w y ≤ N * (E * N ^ 2) := mul_le_mul' le_rfl hy
    _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']

theorem artin_galois_lt_lem_634 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (hE : E ≠ 0) (hN : N ≠ 0) (hx : w x ≤ E * N ^ 2) (hy : w y < N) :
    w (x * y) < E * N ^ 3 := by
  rw [map_mul, show E * N ^ 3 = E * N ^ 2 * N by rw [mul_assoc, ← pow_succ]]
  exact artin_galois_lt_lem_242 hx hy (mul_ne_zero hE (pow_ne_zero 2 hN))

theorem artin_galois_lt_lem_892 {F : Type} [Field F] (w : Valuation F Γ) (x u : F) (N : Γ)
    (hN : N ≠ 0) (hx : w x = N) (hu : w u < 1) : w (x * u) < N := by
  rw [map_mul, hx]
  calc N * w u < N * 1 := mul_lt_mul_of_pos_left hu (zero_lt_iff.2 hN)
    _ = N := mul_one N

theorem artin_galois_lt_lem_630 {F : Type} [Field F] (w : Valuation F Γ) (n A : F) (T : Γ)
    (h2 : w 2 < 1) (hT : T ≠ 0) (h : w (n - A) < T) (hA : w A ≤ T) : w (-n - A) < T := by
  have e : -n - A = -(n - A) - 2 * A := by ring
  rw [e]
  refine Valuation.map_sub_lt _ (by rw [Valuation.map_neg]; exact h) ?_
  have h' := artin_galois_lt_lem_242 hA h2 hT
  rw [mul_one] at h'
  rwa [map_mul, mul_comm]

theorem artin_galois_lt_lem_560 {F : Type} [Field F] (w : Valuation F Γ) (T M : Γ) (hT : T ≠ 0)
    (hM : M ≠ 0) (n A C P R : F) (hP : w P = M) (h_step_hyp_37434 : w (R - P) < M) (h_log_hyp_526 : w A ≤ T)
    (h2 : w (n * R - P * A) < T * M) (h3 : w (n * P - R * C) < T * M) :
    w (n - A) < T ∧ w (n - C) < T := by
  have prop_fld_1538 : (0 : Γ) < M := zero_lt_iff.2 hM
  have hR : w R = M := by
    have e : R = P + (R - P) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hP]; exact h_step_hyp_37434), hP]
  have hn : w n ≤ T := by
    have h1 : w (n * R) ≤ T * M := by
      have e : n * R = (n * R - P * A) + P * A := by ring
      rw [e]
      refine Valuation.map_add_le _ h2.le ?_
      rw [map_mul, hP, mul_comm M]
      exact mul_le_mul' h_log_hyp_526 le_rfl
    rw [map_mul, hR] at h1
    exact (mul_le_mul_iff_of_pos_right prop_fld_1538).1 h1
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : w (n * (R - P)) < T * M := by
    rw [map_mul]; exact artin_galois_lt_lem_242 hn h_step_hyp_37434 hT
  constructor
  · have e : P * (n - A) = (n * R - P * A) - n * (R - P) := by ring
    have h : w (P * (n - A)) < T * M := by rw [e]; exact Valuation.map_sub_lt _ h2 polynomial_rings_eq_of_mvpoly_poly_lem_560
    rw [map_mul, hP, mul_comm T M] at h
    exact (mul_lt_mul_iff_of_pos_left prop_fld_1538).1 h
  · have e : R * (n - C) = (n * P - R * C) + n * (R - P) := by ring
    have h : w (R * (n - C)) < T * M := by rw [e]; exact Valuation.map_add_lt _ h3 polynomial_rings_eq_of_mvpoly_poly_lem_560
    rw [map_mul, hR, mul_comm T M] at h
    exact (mul_lt_mul_iff_of_pos_left prop_fld_1538).1 h
theorem artin_galois_lt_lem_388 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ : F)
    (h2 : w 2 < 1) (h_le_hyp_11598 : (2 : F) ≠ 0) (hA : ConvexMeasureNs14 2 w δ) (hz : ζ ^ 8 = -1) :
    w (4 * δ ζ - ζ) < 1 := by
  have core_arithmetic_exists_lem_718 : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h_le_hyp_11598)
  have hmul : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h; simpa only [Nat.cast_ofNat] using hA.mul g h
  have matrix_linear_le_lem_250 : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := by
    intro g h; simpa only [Nat.cast_ofNat] using hA.add g h
  have hpr : w (δ 2 - 2) ≤ w 2 * w 2 := by simpa only [Nat.cast_ofNat] using hA.prime
  have hζ : w ζ = 1 := by
    have h_dvd_hyp_98 : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow]
    exact pow_left_injective (by norm_num) h_dvd_hyp_98
  have hι : w (ζ ^ 4) = 1 := by rw [map_pow, hζ, one_pow]
  have h_step_hyp_11552 : (1 + ζ ^ 4) * (1 + ζ ^ 4) = 2 * ζ ^ 4 := by linear_combination hz
  have hs : w (1 + ζ ^ 4) * w (1 + ζ ^ 4) = w 2 := by
    rw [← map_mul, h_step_hyp_11552, map_mul, hι, mul_one]
  have hs1 : w (1 + ζ ^ 4) ≤ 1 := Valuation.map_add_le _ (le_of_eq (map_one w)) (le_of_eq hι)
  have hs0 : w (1 + ζ ^ 4) < 1 := by
    by_contra h
    have h' : 1 ≤ w (1 + ζ ^ 4) := le_of_not_gt h
    have h'' := mul_le_mul' h' h'
    rw [one_mul, hs] at h''
    exact absurd h2 (not_lt.2 h'')
  have core_arithmetic_eq_lem_3242 : w (δ 1) ≤ w 2 := by
    have h := hmul 1 1
    rwa [show δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 by rw [mul_one]; ring, Valuation.map_neg,
      map_one, mul_one, mul_one] at h
  have e1 := hmul (1 + ζ ^ 4) (1 + ζ ^ 4)
  rw [h_step_hyp_11552, hs] at e1
  have e2 := matrix_linear_le_lem_250 1 (ζ ^ 4)
  rw [map_one, hι, max_self, mul_one] at e2
  have matrix_linear_eq_lem_9940 := hmul 2 (ζ ^ 4)
  rw [hι, mul_one] at matrix_linear_eq_lem_9940
  have key : 2 * ζ ^ 4 * (δ (ζ ^ 4) - 1) =
      (δ (2 * ζ ^ 4) - 2 * δ (ζ ^ 4) - ζ ^ 4 * δ 2) -
      (δ (2 * ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4)) -
      2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) - 2 * (1 + ζ ^ 4) * δ 1 +
      ζ ^ 4 * (δ 2 - 2) := by ring
  have hb : w (2 * ζ ^ 4 * (δ (ζ ^ 4) - 1)) ≤ w 2 * w 2 := by
    rw [key]
    have t2 : w (2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4))) ≤ w 2 * w 2 := by
      rw [map_mul, map_mul]
      calc w 2 * w (1 + ζ ^ 4) * w (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) ≤ w 2 * 1 * w 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hs1) e2
        _ = w 2 * w 2 := by rw [mul_one]
    have matrix_linear_le_lem_2088 : w (2 * (1 + ζ ^ 4) * δ 1) ≤ w 2 * w 2 := by
      rw [map_mul, map_mul]
      calc w 2 * w (1 + ζ ^ 4) * w (δ 1) ≤ w 2 * 1 * w 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hs1) core_arithmetic_eq_lem_3242
        _ = w 2 * w 2 := by rw [mul_one]
    have matrix_linear_lt_lem_352 : w (ζ ^ 4 * (δ 2 - 2)) ≤ w 2 * w 2 := by rw [map_mul, hι, one_mul]; exact hpr
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _
      (Valuation.map_sub_le _ matrix_linear_eq_lem_9940 e1) t2) matrix_linear_le_lem_2088) matrix_linear_lt_lem_352
  have hdi : w (δ (ζ ^ 4) - 1) ≤ w 2 := by
    rw [map_mul, map_mul, hι, mul_one] at hb
    exact (mul_le_mul_iff_of_pos_left core_arithmetic_exists_lem_718).1 hb
  have f1 := hmul ζ ζ
  simp only [hζ, mul_one] at f1
  have f2 := hmul (ζ * ζ) (ζ * ζ)
  rw [show ζ * ζ * (ζ * ζ) = ζ ^ 4 by ring] at f2
  simp only [map_mul, hζ, mul_one] at f2
  have h_le_hyp_10096 : w (1 - ζ ^ 4) < 1 := by
    rw [show 1 - ζ ^ 4 = 2 - (1 + ζ ^ 4) by ring]
    exact Valuation.map_sub_lt _ h2 hs0
  have core_arithmetic_eq_of_matrix_lem_356 : ζ ^ 3 * (4 * δ ζ - ζ) = (δ (ζ ^ 4) - 1) -
      (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) -
      2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) + (1 - ζ ^ 4) := by ring
  have hb2 : w (ζ ^ 3 * (4 * δ ζ - ζ)) < 1 := by
    rw [core_arithmetic_eq_of_matrix_lem_356]
    have t1 : w (δ (ζ ^ 4) - 1) < 1 := lt_of_le_of_lt hdi h2
    have t2 : w (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) < 1 :=
      lt_of_le_of_lt f2 h2
    have matrix_linear_le_lem_2088 : w (2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ)) < 1 := by
      simp only [map_mul, hζ, mul_one]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le' h2 (le_of_lt (lt_of_le_of_lt f1 h2))
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _ t1 t2) matrix_linear_le_lem_2088) h_le_hyp_10096
  rwa [map_mul, map_pow, hζ, one_pow, one_mul] at hb2

theorem artin_galois_lt_lem_736 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ x : F)
    (h2 : w 2 < 1) (hA : ConvexMeasureNs14 2 w δ) (hζ : w ζ = 1) (hx : w x ≠ 0) :
    w (4 * (δ (ζ * x) - ζ * δ x - x * δ ζ)) < w x := by
  have hm : w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ w 2 * (w ζ * w x) := by
    simpa only [Nat.cast_ofNat] using hA.mul ζ x
  rw [hζ, one_mul] at hm
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    have h := mul_le_mul' h2.le h2.le
    rwa [one_mul] at h
  rw [map_mul]
  calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (w 2 * w x) := mul_le_mul' h4 hm
    _ = w 2 * w x := one_mul _
    _ < 1 * w x := mul_lt_mul_of_pos_right h2 (zero_lt_iff.2 hx)
    _ = w x := one_mul _

theorem artin_galois_eq_lem_6002 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    polynomial_rings_eq_lem D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 0 =
      ζ ^ 2 * (-(polynomial_rings_eq_lem D δ (coreArithmeticDef_182 0 a) 0) - coreArithmeticDef_182 0 a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 0 a) 1 3) -
      ζ * (mvpoly_poly_coeff_ne_zero_lem D a 1 3 * (a 2 * (4 * δ ζ - ζ)) +
        mvpoly_poly_coeff_ne_zero_lem D a 1 2 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) +
        mvpoly_poly_coeff_ne_zero_lem D a 2 3 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ))) := by
  simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, coreArithmeticDef_182, core_arithmetic_prop_lem_170, mvpoly_poly_coeff_ne_zero_lem, hD]
  ring

theorem artin_galois_eq_lem_5676 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    polynomial_rings_eq_lem D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 1 =
      ζ * (polynomial_rings_eq_lem D δ (coreArithmeticDef_182 3 a) 0 - coreArithmeticDef_182 3 a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 3 a) 1 3) +
      mvpoly_poly_coeff_ne_zero_lem D a 0 2 * (a 1 * (4 * δ ζ - ζ) + 4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) := by
  simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, coreArithmeticDef_182, core_arithmetic_prop_lem_170, mvpoly_poly_coeff_ne_zero_lem, hD]
  ring

theorem artin_galois_eq_lem_9408 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    polynomial_rings_eq_lem D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 2 =
      ζ ^ 2 * (-(polynomial_rings_eq_lem D δ (coreArithmeticDef_182 2 a) 0) - coreArithmeticDef_182 2 a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 2 a) 1 3) +
      ζ * (mvpoly_poly_coeff_ne_zero_lem D a 1 3 * (a 0 * (4 * δ ζ - ζ)) +
        mvpoly_poly_coeff_ne_zero_lem D a 1 0 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) +
        mvpoly_poly_coeff_ne_zero_lem D a 0 3 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ))) := by
  simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, coreArithmeticDef_182, core_arithmetic_prop_lem_170, mvpoly_poly_coeff_ne_zero_lem, hD]
  ring

theorem artin_galois_eq_lem_2260 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    polynomial_rings_eq_lem D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 3 =
      ζ * (polynomial_rings_eq_lem D δ (coreArithmeticDef_182 1 a) 0 - coreArithmeticDef_182 1 a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 1 a) 1 3) -
      mvpoly_poly_coeff_ne_zero_lem D a 0 2 * (a 3 * (4 * δ ζ - ζ) + 4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) := by
  simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove, coreArithmeticDef_182, core_arithmetic_prop_lem_170, mvpoly_poly_coeff_ne_zero_lem, hD]
  ring

theorem artin_galois_prop_lem_1262 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X)
    (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) (hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (h_eq_hyp_2426 : ∀ k, derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (core_arithmetic_eq_lem_7230 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h_step_hyp_55524 : ∀ k, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 k a) 0 ^ 2 +
        (coreArithmeticDef_182 k a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3) * (coreArithmeticDef_182 k a 1 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 2 3)) <
          tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 6 ∧
      S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 k a) 0 * (coreArithmeticDef_182 k a 0 ^ 4 - coreArithmeticDef_182 k a 2 ^ 4) -
        (coreArithmeticDef_182 k a 0 ^ 4 - coreArithmeticDef_182 k a 1 ^ 4) * (coreArithmeticDef_182 k a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3)) <
          tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 7)
    (h_le_hyp_5428 : ∀ k, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 k a) 0 * (coreArithmeticDef_182 k a 0 ^ 4 - coreArithmeticDef_182 k a 1 ^ 4) -
        (coreArithmeticDef_182 k a 0 ^ 4 - coreArithmeticDef_182 k a 2 ^ 4) * (coreArithmeticDef_182 k a 1 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 2 3)) <
          tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 7) :
    S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 := by
  set w := S.polynomial_rings_lt_lem_158 with hw
  set δ := S.δ0 with hδ
  set ζ : F := algebraMap K F z with h_step_hyp_40152
  set N := norm_le_lem w a with h_step_hyp_57466
  set E := tensor_liouville_eq_lem D w a with h_step_hyp_46612
  have h2 : w 2 < 1 := by simpa only [Nat.cast_ofNat] using S.small
  have h_le_hyp_11598 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have h_ne_zero_hyp_1368 : ConvexMeasureNs14 2 w δ := S.matrix_linear_eq_lem_1908
  have h_le_hyp_11242 : ζ ^ 8 = -1 := by rw [h_step_hyp_40152, ← map_pow, hz, map_neg, map_one]
  have hζ : w ζ = 1 := by
    have h_dvd_hyp_98 : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, h_le_hyp_11242, Valuation.map_neg, map_one, one_pow]
    exact pow_left_injective (by norm_num) h_dvd_hyp_98
  have h_step_hyp_21540 : ∀ x, D (ζ * x) = ζ * D x := by
    intro x
    rw [Derivation.leibniz, h_step_hyp_40152, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have hN : N ≠ 0 := by rw [← core_arithmetic_eq_lem_7230 0]; exact (Valuation.ne_zero_iff w).2 (hs.ne 0)
  have matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ E * N ^ 2 := artin_galois_le_lem_2180 D w a hN
  have hE : E ≠ 0 := by
    intro h0
    have h := matrix_linear_eq_lem_8968 0 1
    rw [h0, zero_mul] at h
    exact hs.core_arithmetic_exists_lem_1016 0 1 (by decide) ((Valuation.zero_iff w).1 (le_antisymm h zero_le'))
  have hT : E * N ^ 3 ≠ 0 := mul_ne_zero hE (pow_ne_zero 3 hN)
  have prop_fld_854 : E * N ^ 3 = N * (E * N ^ 2) := by rw [mul_left_comm, ← pow_succ']
  have h_step_hyp_55092 : w (a 1 ^ 4 - a 2 ^ 4) ≤ N ^ 4 :=
    Valuation.map_sub_le _ (le_of_eq (by rw [map_pow, core_arithmetic_eq_lem_7230 1]))
      (le_of_eq (by rw [map_pow, core_arithmetic_eq_lem_7230 2]))
  by_contra coeff_ne_zero_of_val_lem
  have hlt : w (a 1 ^ 4 - a 2 ^ 4) < N ^ 4 := lt_of_le_of_ne h_step_hyp_55092 coeff_ne_zero_of_val_lem
  obtain ⟨matrix_linear_le_lem_662, h_ne_hyp_266⟩ := artin_galois_prop_lem_1290 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO h_step_hyp_18170 hX
    hjm h_eq_hyp_2426 core_arithmetic_eq_lem_7230 h_step_hyp_55524 h_le_hyp_5428
  have h_le_hyp_6158 : (0 : Γ) < N ^ 8 := zero_lt_iff.2 (pow_ne_zero _ hN)
  have hsq : w ((a 1 ^ 4 - a 2 ^ 4) ^ 2) < N ^ 8 := by
    rw [map_pow, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]]
    exact pow_lt_pow_left₀ hlt zero_le' two_ne_zero
  have h_step_hyp_57022 : ∀ x y : F, w x = N → w y = N → w (2 * (x ^ 4 * y ^ 4)) < N ^ 8 := by
    intro x y hx hy
    rw [map_mul, map_mul, map_pow, map_pow, hx, hy, ← pow_add]
    calc w 2 * N ^ (4 + 4) < 1 * N ^ (4 + 4) := mul_lt_mul_of_pos_right h2 h_le_hyp_6158
      _ = N ^ 8 := one_mul _
  have h_step_hyp_56896 : w (a 1 ^ 8 + a 2 ^ 8) < N ^ 8 := by
    rw [show a 1 ^ 8 + a 2 ^ 8 = (a 1 ^ 4 - a 2 ^ 4) ^ 2 + 2 * (a 1 ^ 4 * a 2 ^ 4) by ring]
    exact Valuation.map_add_lt _ hsq (h_step_hyp_57022 _ _ (core_arithmetic_eq_lem_7230 1) (core_arithmetic_eq_lem_7230 2))
  have h_ne_zero_hyp_410 : w (a 0 ^ 4 - a 3 ^ 4) < N ^ 4 := by
    have e : (a 0 ^ 4 - a 3 ^ 4) ^ 2 =
        (a 1 ^ 4 - a 2 ^ 4) ^ 2 + 2 * (a 1 ^ 4 * a 2 ^ 4) - 2 * (a 0 ^ 4 * a 3 ^ 4) := by
      linear_combination hs.eq
    have h : w ((a 0 ^ 4 - a 3 ^ 4) ^ 2) < N ^ 8 := by
      rw [e]
      exact Valuation.map_sub_lt _ (Valuation.map_add_lt _ hsq (h_step_hyp_57022 _ _ (core_arithmetic_eq_lem_7230 1) (core_arithmetic_eq_lem_7230 2)))
        (h_step_hyp_57022 _ _ (core_arithmetic_eq_lem_7230 0) (core_arithmetic_eq_lem_7230 3))
    rw [map_pow, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at h
    exact lt_of_pow_lt_pow_left₀ 2 zero_le' h
  have h23 : w (a 2 ^ 4 - a 3 ^ 4) = N ^ 4 := by
    have hl : w (a 0 ^ 4 - a 3 ^ 4) < w (a 0 ^ 4 - a 2 ^ 4) := by rw [h_ne_hyp_266]; exact h_ne_zero_hyp_410
    rw [show a 2 ^ 4 - a 3 ^ 4 = (a 0 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) by ring,
      w.map_sub_eq_of_lt_right hl, h_ne_hyp_266]
  have h_mem_hyp_1110 : ∀ IsCoreArithmeticLePred110 : Fin 4, w (coreArithmeticDef_182 IsCoreArithmeticLePred110 a 0 ^ 4 - coreArithmeticDef_182 IsCoreArithmeticLePred110 a 1 ^ 4) = N ^ 4 := by
    intro IsCoreArithmeticLePred110
    fin_cases IsCoreArithmeticLePred110 <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170] <;>
      first | exact matrix_linear_le_lem_662 | exact h23 | (rw [Valuation.map_sub_swap]; exact matrix_linear_le_lem_662) |
        (rw [Valuation.map_sub_swap]; exact h23)
  have h_step_hyp_42986 : ∀ IsCoreArithmeticLePred110 : Fin 4, w ((coreArithmeticDef_182 IsCoreArithmeticLePred110 a 0 ^ 4 - coreArithmeticDef_182 IsCoreArithmeticLePred110 a 2 ^ 4) -
      (coreArithmeticDef_182 IsCoreArithmeticLePred110 a 0 ^ 4 - coreArithmeticDef_182 IsCoreArithmeticLePred110 a 1 ^ 4)) < N ^ 4 := by
    intro IsCoreArithmeticLePred110
    rw [show ∀ x y t : F, (x - t) - (x - y) = y - t from fun x y t => by ring]
    fin_cases IsCoreArithmeticLePred110 <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170] <;>
      first | exact hlt | exact h_ne_zero_hyp_410 | (rw [Valuation.map_sub_swap]; exact hlt) |
        (rw [Valuation.map_sub_swap]; exact h_ne_zero_hyp_410)
  have h_le_hyp_13218 : ∀ IsCoreArithmeticLePred110 i, w (coreArithmeticDef_182 IsCoreArithmeticLePred110 a i) = N := by
    intro IsCoreArithmeticLePred110 i
    obtain ⟨j, hj⟩ := artin_galois_exists_lem_900 a IsCoreArithmeticLePred110 i
    rw [hj]; exact core_arithmetic_eq_lem_7230 j
  have h_step_hyp_3000 : ∀ IsCoreArithmeticLePred110 i j, w (mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 IsCoreArithmeticLePred110 a) i j) ≤ E * N ^ 2 := fun IsCoreArithmeticLePred110 =>
    artin_galois_le_lem_1352 D w a (coreArithmeticDef_182 IsCoreArithmeticLePred110 a) hN (artin_galois_exists_lem_900 a IsCoreArithmeticLePred110)
  have h_step_hyp_5882 : ∀ IsCoreArithmeticLePred110, w (coreArithmeticDef_182 IsCoreArithmeticLePred110 a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 IsCoreArithmeticLePred110 a) 1 3) ≤ E * N ^ 3 := fun IsCoreArithmeticLePred110 =>
    artin_galois_le_lem_752 w _ _ N E (h_le_hyp_13218 IsCoreArithmeticLePred110 2) (h_step_hyp_3000 IsCoreArithmeticLePred110 1 3)
  have hrel : ∀ IsCoreArithmeticLePred110, w (polynomial_rings_eq_lem D δ (coreArithmeticDef_182 IsCoreArithmeticLePred110 a) 0 - coreArithmeticDef_182 IsCoreArithmeticLePred110 a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 IsCoreArithmeticLePred110 a) 1 3) <
      E * N ^ 3 ∧ w (polynomial_rings_eq_lem D δ (coreArithmeticDef_182 IsCoreArithmeticLePred110 a) 0 - coreArithmeticDef_182 IsCoreArithmeticLePred110 a 1 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 IsCoreArithmeticLePred110 a) 2 3) <
      E * N ^ 3 := by
    intro IsCoreArithmeticLePred110
    have h_eq_hyp_5750 : E * N ^ 7 = E * N ^ 3 * N ^ 4 := by rw [mul_assoc, ← pow_add]
    have h2' := (h_step_hyp_55524 IsCoreArithmeticLePred110).2
    have h_eq_hyp_9622 := h_le_hyp_5428 IsCoreArithmeticLePred110
    rw [h_eq_hyp_5750] at h2' h_eq_hyp_9622
    exact artin_galois_lt_lem_560 w (E * N ^ 3) (N ^ 4) hT (pow_ne_zero _ hN) _ _ _ _ _ (h_mem_hyp_1110 IsCoreArithmeticLePred110)
      (h_step_hyp_42986 IsCoreArithmeticLePred110) (h_step_hyp_5882 IsCoreArithmeticLePred110) h2' h_eq_hyp_9622
  have h_step_hyp_29956 : w (mvpoly_poly_coeff_ne_zero_lem D a 1 2) < E * N ^ 2 := by
    obtain ⟨h_coeff_hyp_76, h_step_hyp_40238⟩ := hrel 0
    have e : a 3 * mvpoly_poly_coeff_ne_zero_lem D a 1 2 =
        (polynomial_rings_eq_lem D δ (coreArithmeticDef_182 0 a) 0 - coreArithmeticDef_182 0 a 1 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 0 a) 2 3) -
        (polynomial_rings_eq_lem D δ (coreArithmeticDef_182 0 a) 0 - coreArithmeticDef_182 0 a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 0 a) 1 3) := by
      simp only [coreArithmeticDef_182, mvpoly_poly_coeff_ne_zero_lem, Matrix.cons_val_zero]; ring
    have h : w (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 1 2) < E * N ^ 3 := by
      rw [e]; exact Valuation.map_sub_lt _ h_step_hyp_40238 h_coeff_hyp_76
    rw [map_mul, core_arithmetic_eq_lem_7230 3, prop_fld_854] at h
    exact (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hN)).1 h
  have h_step_hyp_918 : w (mvpoly_poly_coeff_ne_zero_lem D a 0 3) < E * N ^ 2 := by
    obtain ⟨hA1, val_fld_5610⟩ := hrel 1
    have e : a 2 * mvpoly_poly_coeff_ne_zero_lem D a 0 3 =
        (polynomial_rings_eq_lem D δ (coreArithmeticDef_182 1 a) 0 - coreArithmeticDef_182 1 a 1 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 1 a) 2 3) -
        (polynomial_rings_eq_lem D δ (coreArithmeticDef_182 1 a) 0 - coreArithmeticDef_182 1 a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 1 a) 1 3) := by
      simp [coreArithmeticDef_182, mvpoly_poly_coeff_ne_zero_lem]; ring
    have h : w (a 2 * mvpoly_poly_coeff_ne_zero_lem D a 0 3) < E * N ^ 3 := by
      rw [e]; exact Valuation.map_sub_lt _ val_fld_5610 hA1
    rw [map_mul, core_arithmetic_eq_lem_7230 2, prop_fld_854] at h
    exact (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hN)).1 h
  have hu : w (4 * δ ζ - ζ) < 1 := artin_galois_lt_lem_388 w δ ζ h2 h_le_hyp_11598 h_ne_zero_hyp_1368 h_le_hyp_11242
  have hr1 : w (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) < N := by
    rw [← core_arithmetic_eq_lem_7230 1]
    exact artin_galois_lt_lem_736 w δ ζ (a 1) h2 h_ne_zero_hyp_1368 hζ (by rw [core_arithmetic_eq_lem_7230 1]; exact hN)
  have h_step_hyp_1978 : w (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) < N := by
    rw [← core_arithmetic_eq_lem_7230 3]
    exact artin_galois_lt_lem_736 w δ ζ (a 3) h2 h_ne_zero_hyp_1368 hζ (by rw [core_arithmetic_eq_lem_7230 3]; exact hN)
  have hau : ∀ i, w (a i * (4 * δ ζ - ζ)) < N := fun i =>
    artin_galois_lt_lem_892 w _ _ N hN (core_arithmetic_eq_lem_7230 i) hu
  have matrix_linear_le_lem_2338 : ∀ x y : F, w x ≤ E * N ^ 2 → w y < N → w (x * y) < E * N ^ 3 :=
    fun x y => artin_galois_lt_lem_634 w x y N E hE hN
  have hz2 : ∀ x : F, w (ζ ^ 2 * x) = w x := fun x => by rw [map_mul, map_pow, hζ, one_pow, one_mul]
  have matrix_linear_eq_lem_13028 : ∀ x : F, w (ζ * x) = w x := fun x => by rw [map_mul, hζ, one_mul]
  have hm0 : w (polynomial_rings_eq_lem D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 0) < E * N ^ 3 := by
    rw [artin_galois_eq_lem_6002 D δ a ζ h_step_hyp_21540]
    refine Valuation.map_sub_lt _ ?_ ?_
    · rw [hz2]; exact artin_galois_lt_lem_630 w _ _ _ h2 hT (hrel 0).1 (h_step_hyp_5882 0)
    · rw [matrix_linear_eq_lem_13028]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (matrix_linear_le_lem_2338 _ _ (matrix_linear_eq_lem_8968 1 3) (hau 2))
        (matrix_linear_le_lem_2338 _ _ (matrix_linear_eq_lem_8968 1 2) h_step_hyp_1978)) (matrix_linear_le_lem_2338 _ _ (matrix_linear_eq_lem_8968 2 3) hr1)
  have hm1 : w (polynomial_rings_eq_lem D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 1) < E * N ^ 3 := by
    rw [artin_galois_eq_lem_5676 D δ a ζ h_step_hyp_21540]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [matrix_linear_eq_lem_13028]; exact (hrel 3).1
    · exact matrix_linear_le_lem_2338 _ _ (matrix_linear_eq_lem_8968 0 2) (Valuation.map_add_lt _ (hau 1) hr1)
  have matrix_linear_eq_zero_lem_508 : w (polynomial_rings_eq_lem D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 2) < E * N ^ 3 := by
    rw [artin_galois_eq_lem_9408 D δ a ζ h_step_hyp_21540]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [hz2]; exact artin_galois_lt_lem_630 w _ _ _ h2 hT (hrel 2).1 (h_step_hyp_5882 2)
    · rw [matrix_linear_eq_lem_13028]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (matrix_linear_le_lem_2338 _ _ (matrix_linear_eq_lem_8968 1 3) (hau 0))
        (matrix_linear_le_lem_2338 _ _ (matrix_linear_eq_lem_8968 1 0) h_step_hyp_1978)) (matrix_linear_le_lem_2338 _ _ (matrix_linear_eq_lem_8968 0 3) hr1)
  have prop_fld_212 : w (polynomial_rings_eq_lem D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 3) < E * N ^ 3 := by
    rw [artin_galois_eq_lem_2260 D δ a ζ h_step_hyp_21540]
    refine Valuation.map_sub_lt _ ?_ ?_
    · rw [matrix_linear_eq_lem_13028]; exact (hrel 1).1
    · exact matrix_linear_le_lem_2338 _ _ (matrix_linear_eq_lem_8968 0 2) (Valuation.map_add_lt _ (hau 3) h_step_hyp_1978)
  apply ho.1
  refine ⟨(2, false), ?_⟩
  have hch : complex_analytic_eq_lem_4 a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := rfl
  rw [hch]
  set b : Fin 4 → F := ![a 0, ζ * a 3, a 2, ζ * a 1] with h_step_hyp_54758
  have h_le_hyp_5800 : ∀ i, w (b i) = N := by
    intro i
    fin_cases i <;> simp [h_step_hyp_54758, matrix_linear_eq_lem_13028, core_arithmetic_eq_lem_7230]
  have h_mvpoly_poly_mem_hyp_4 : norm_le_lem w b = N := artin_galois_eq_lem_1038 w b N h_le_hyp_5800
  have hem : IsCoreArithmeticEqPred w b = 1 := artin_galois_eq_lem_7186 w b N h_le_hyp_5800 hN
  have h_step_hyp_34094 : ∀ i, w (core_arithmetic_prop_lem_170 b i) = N := by
    intro i
    fin_cases i <;> simp [core_arithmetic_prop_lem_170, h_le_hyp_5800]
  have h_step_hyp_41072 : ∀ i, D ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 0 := by
    intro i
    fin_cases i <;> simp [h_step_hyp_40152]
  have hc1 : ∀ i, w ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 1 := by
    intro i
    fin_cases i <;> simp [hζ]
  have h_step_hyp_29738 : ∀ i, (![0, 3, 2, 1] : Fin 4 → Fin 4) ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) = i := by
    intro i
    fin_cases i <;> rfl
  have hbf : b =
      fun k => (![1, ζ, 1, ζ] : Fin 4 → F) k * a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) := by
    rw [h_step_hyp_54758]
    funext k
    fin_cases k <;> simp
  have hwb : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) =
      w (mvpoly_poly_coeff_ne_zero_lem D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j)) := by
    intro i j
    rw [hbf, artin_galois_eq_lem_694 D a _ _ h_step_hyp_41072, map_mul, map_mul, hc1, hc1, one_mul, one_mul]
  have h_step_hyp_11882 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ tensor_liouville_eq_lem D w b * N ^ 2 := by
    intro i j
    rw [← h_mvpoly_poly_mem_hyp_4]
    exact artin_galois_le_lem_2180 D w b (by rw [h_mvpoly_poly_mem_hyp_4]; exact hN) i j
  have h_mem_hyp_680 : E ≤ tensor_liouville_eq_lem D w b := by
    refine artin_galois_le_lem_1090 D w a (tensor_liouville_eq_lem D w b) hN fun i j => ?_
    have h := h_step_hyp_11882 ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j)
    rwa [hwb, h_step_hyp_29738, h_step_hyp_29738] at h
  have hnn : polynomial_rings_eq_lem_2 D w b < tensor_liouville_eq_lem D w b := by
    unfold polynomial_rings_eq_lem_2
    rw [h_mvpoly_poly_mem_hyp_4, div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN)), hwb, hwb]
    have h21 : w (mvpoly_poly_coeff_ne_zero_lem D a 2 1) = w (mvpoly_poly_coeff_ne_zero_lem D a 1 2) := by
      rw [show mvpoly_poly_coeff_ne_zero_lem D a 2 1 = -mvpoly_poly_coeff_ne_zero_lem D a 1 2 by unfold mvpoly_poly_coeff_ne_zero_lem; ring, Valuation.map_neg]
    refine max_lt ?_ ?_
    · exact lt_of_lt_of_le (show w (mvpoly_poly_coeff_ne_zero_lem D a 0 3) < E * N ^ 2 from h_step_hyp_918) (mul_le_mul' h_mem_hyp_680 le_rfl)
    · refine lt_of_lt_of_le ?_ (mul_le_mul' h_mem_hyp_680 le_rfl)
      show w (mvpoly_poly_coeff_ne_zero_lem D a 2 1) < E * N ^ 2
      rw [h21]; exact h_step_hyp_29956
  have h_lt_hyp_2206 : matrix_linear_ne_zero_lem_760 D w δ b < tensor_liouville_eq_lem D w b := by
    refine lt_of_lt_of_le ?_ h_mem_hyp_680
    unfold matrix_linear_ne_zero_lem_760
    rw [Finset.sup_lt_iff (lt_of_le_of_lt bot_le (zero_lt_iff.2 hE))]
    intro k _
    unfold mvpolyPolySumDef_62
    rw [h_mvpoly_poly_mem_hyp_4, div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero 3 hN))]
    fin_cases k
    · exact hm0
    · exact hm1
    · exact matrix_linear_eq_zero_lem_508
    · exact prop_fld_212
  unfold CombinatoricsGraphNs72
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)]
  refine ⟨artin_galois_eq_lem_7186 w (core_arithmetic_prop_lem_170 b) N h_step_hyp_34094 hN, ?_, hnn, h_lt_hyp_2206⟩
  unfold absDef
  rw [h_mvpoly_poly_mem_hyp_4, div_lt_one₀ h_le_hyp_6158]
  have hbe : artinGaloisDef_44 b = a 1 ^ 8 + a 2 ^ 8 := by
    show a 0 ^ 8 - (ζ * a 3) ^ 8 = a 1 ^ 8 + a 2 ^ 8
    rw [mul_pow, h_le_hyp_11242]
    linear_combination hs.eq
  rw [hbe]
  exact h_step_hyp_56896

theorem artin_galois_lt_lem_566 {a b c d : Γ} (h1 : a ≤ b) (h2 : c < d) (hb : b ≠ 0) :
    a * c < b * d :=
  lt_of_le_of_lt (mul_le_mul' h1 (le_refl c)) (mul_lt_mul_of_pos_left h2 (zero_lt_iff.mpr hb))

theorem artin_galois_ne_zero_lem_606 {a c d : Γ} (h : a * c < a * d) (ha : a ≠ 0) : c < d :=
  lt_of_mul_lt_mul_of_le₀ h (zero_lt_iff.mpr ha) le_rfl

theorem artin_galois_lt_lem_774 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {y : F} {M : Γ} (hy : w y ≤ M) (hM : M ≠ 0) : w (2 * y) < M := by
  rw [map_mul]
  calc w 2 * w y < 1 * M := by
        rw [mul_comm (w 2), mul_comm 1]; exact artin_galois_lt_lem_566 hy h2 hM
    _ = M := one_mul M

theorem artin_galois_eq_lem_2444 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {X Q y : F} {M : Γ} (hM : M ≠ 0) (hQ : w Q = M ^ 4) (hy : w y ≤ M ^ 8)
    (hX : X - Q ^ 2 = 2 * y) : w X = M ^ 8 := by
  have h_le_hyp_5894 : w (Q ^ 2) = M ^ 8 := by rw [map_pow, hQ, ← pow_mul]
  rw [← h_le_hyp_5894]
  apply Valuation.map_eq_of_sub_lt
  rw [hX, h_le_hyp_5894]
  exact artin_galois_lt_lem_774 w h2 hy (pow_ne_zero _ hM)

theorem artin_galois_lt_lem_364 {F : Type} [Field F] (w : Valuation F Γ) {x y U V e : F}
    {M E : Γ} (hU : w U = M) (hV : w V = M) (hM : M ≠ 0)
    (hs : w (x * U - y * V) < E * M) (hx : w (x - e * V) < E) : w (y - e * U) < E := by
  have coreArithmeticDef_2274 : V * (y - e * U) = U * (x - e * V) - (x * U - y * V) := by ring
  have h1 : w (U * (x - e * V)) < M * E := by
    rw [map_mul, hU]; exact mul_lt_mul_of_pos_left hx (zero_lt_iff.mpr hM)
  have h2 : w (V * (y - e * U)) < M * E := by
    rw [coreArithmeticDef_2274]; exact Valuation.map_sub_lt _ h1 (by rw [mul_comm M E]; exact hs)
  rw [map_mul, hV] at h2
  exact artin_galois_ne_zero_lem_606 (by simpa using h2) hM

theorem artin_galois_lt_lem_198 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {x e U : F} {E : Γ} (hE : E ≠ 0) (he : w e * w U ≤ E) (hx : w (x - e * U) < E) :
    w (-x - e * U) < E := by
  have coreArithmeticDef_2274 : -x - e * U = -(x - e * U) - 2 * (e * U) := by ring
  rw [coreArithmeticDef_2274]
  refine Valuation.map_sub_lt _ (by rw [Valuation.map_neg]; exact hx) ?_
  exact artin_galois_lt_lem_774 w h2 (by rw [map_mul]; exact he) hE

theorem artin_galois_lt_lem_232 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {x y e tensor_liouville_eq_lem_620 complex_analytic_eq_of_nat_deg_lem h_exists_hyp_138 : F} {E : Γ} (hE : E ≠ 0) (he : w e * w complex_analytic_eq_of_nat_deg_lem ≤ E)
    (hx : w (x - e * (tensor_liouville_eq_lem_620 + complex_analytic_eq_of_nat_deg_lem)) < E) (hy : w (y - e * (complex_analytic_eq_of_nat_deg_lem + h_exists_hyp_138)) < E) :
    w (x + y - e * (tensor_liouville_eq_lem_620 + h_exists_hyp_138)) < E := by
  have coreArithmeticDef_2274 : x + y - e * (tensor_liouville_eq_lem_620 + h_exists_hyp_138) =
      (x - e * (tensor_liouville_eq_lem_620 + complex_analytic_eq_of_nat_deg_lem)) + (y - e * (complex_analytic_eq_of_nat_deg_lem + h_exists_hyp_138)) + 2 * (e * complex_analytic_eq_of_nat_deg_lem) := by ring
  rw [coreArithmeticDef_2274]
  exact Valuation.map_add_lt _ (Valuation.map_add_lt _ hx hy)
    (artin_galois_lt_lem_774 w h2 (by rw [map_mul]; exact he) hE)

theorem artin_galois_prop_lem_452 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x0 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 h_step_hyp_13354 h_le_hyp_14884 n : F) {N E : Γ} (hN : N ≠ 0) (hE : E ≠ 0)
    (hx0 : w x0 = N) (hx1 : w x1 = N) (hx2 : w core_arithmetic_le_lem_5742 = N) (hx3 : w core_arithmetic_le_lem_5916 = N)
    (heq : x0 ^ 8 + core_arithmetic_le_lem_5916 ^ 8 = x1 ^ 8 + core_arithmetic_le_lem_5742 ^ 8)
    (h_le_hyp_10920 : w h_step_hyp_13354 ≤ E * N ^ 2) (h_step_hyp_15068 : w h_le_hyp_14884 ≤ E * N ^ 2)
    (h1 : w (n * (x0 ^ 4 - core_arithmetic_le_lem_5742 ^ 4) - (x0 ^ 4 - x1 ^ 4) * (core_arithmetic_le_lem_5742 * h_step_hyp_13354)) < E * N ^ 7)
    (h3 : w (n * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - core_arithmetic_le_lem_5742 ^ 4) * (x1 * h_le_hyp_14884)) < E * N ^ 7) :
    w (h_step_hyp_13354 / (x1 * core_arithmetic_le_lem_5916) * (core_arithmetic_le_lem_5742 ^ 8 + core_arithmetic_le_lem_5916 ^ 8) - h_le_hyp_14884 / (core_arithmetic_le_lem_5742 * core_arithmetic_le_lem_5916) * (x1 ^ 8 + core_arithmetic_le_lem_5916 ^ 8)) <
      E * N ^ 8 := by
  have coeff_ne_zero_of_val_lem : ∀ {x : F}, w x = N → x ≠ 0 := fun hx h0 => hN (by rw [← hx, h0, map_zero])
  have h4 : ∀ {x : F}, w x = N → w (x ^ 4) = N ^ 4 := fun hx => by rw [map_pow, hx]
  have h_dvd_hyp_98 : ∀ {x : F}, w x = N → w (x ^ 8) = N ^ 8 := fun hx => by rw [map_pow, hx]
  have hm : ∀ {x y : F}, w x = N → w y = N → w (x ^ 4 * y ^ 4) = N ^ 8 := fun hx hy => by
    rw [map_mul, h4 hx, h4 hy, ← pow_add]
  have hP : w (x0 ^ 4 - x1 ^ 4) ≤ N ^ 4 := Valuation.map_sub_le _ (h4 hx0).le (h4 hx1).le
  have hR : w (x0 ^ 4 - core_arithmetic_le_lem_5742 ^ 4) ≤ N ^ 4 := Valuation.map_sub_le _ (h4 hx0).le (h4 hx2).le
  have h_le_hyp_11368 : w (x0 ^ 4 * x1 ^ 4 + core_arithmetic_le_lem_5916 ^ 8 - x1 ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (hm hx0 hx1).le (h_dvd_hyp_98 hx3).le) (h_dvd_hyp_98 hx1).le
  have h_mem_hyp_2592 : w (x0 ^ 4 * core_arithmetic_le_lem_5742 ^ 4 + core_arithmetic_le_lem_5916 ^ 8 - core_arithmetic_le_lem_5742 ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (hm hx0 hx2).le (h_dvd_hyp_98 hx3).le) (h_dvd_hyp_98 hx2).le
  have hA : w (core_arithmetic_le_lem_5742 * h_step_hyp_13354) ≤ E * N ^ 3 := by
    rw [map_mul, hx2]
    calc N * w h_step_hyp_13354 ≤ N * (E * N ^ 2) := mul_le_mul' (le_refl N) h_le_hyp_10920
      _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']
  have hC : w (x1 * h_le_hyp_14884) ≤ E * N ^ 3 := by
    rw [map_mul, hx1]
    calc N * w h_le_hyp_14884 ≤ N * (E * N ^ 2) := mul_le_mul' (le_refl N) h_step_hyp_15068
      _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']
  have IsConvexMeasureExistsPred82 : w (core_arithmetic_le_lem_5742 * h_step_hyp_13354 * (x0 ^ 4 * x1 ^ 4 + core_arithmetic_le_lem_5916 ^ 8 - x1 ^ 8) -
      x1 * h_le_hyp_14884 * (x0 ^ 4 * core_arithmetic_le_lem_5742 ^ 4 + core_arithmetic_le_lem_5916 ^ 8 - core_arithmetic_le_lem_5742 ^ 8)) ≤ E * N ^ 11 := by
    have h_eq_hyp_3380 : E * N ^ 3 * N ^ 8 = E * N ^ 11 := by rw [mul_assoc, ← pow_add]
    apply Valuation.map_sub_le
    · rw [map_mul, ← h_eq_hyp_3380]; exact mul_le_mul' hA h_le_hyp_11368
    · rw [map_mul, ← h_eq_hyp_3380]; exact mul_le_mul' hC h_mem_hyp_2592
  have h_eq_hyp_3380 : N ^ 4 * (E * N ^ 7) = E * N ^ 11 := by rw [mul_left_comm, ← pow_add]
  have h_le_hyp_8370 : E * N ^ 11 ≠ 0 := mul_ne_zero hE (pow_ne_zero _ hN)
  have hX : w (core_arithmetic_le_lem_5742 * h_step_hyp_13354 * (core_arithmetic_le_lem_5742 ^ 8 + core_arithmetic_le_lem_5916 ^ 8) - x1 * h_le_hyp_14884 * (x1 ^ 8 + core_arithmetic_le_lem_5916 ^ 8)) < E * N ^ 11 := by
    have coreArithmeticDef_2274 : core_arithmetic_le_lem_5742 * h_step_hyp_13354 * (core_arithmetic_le_lem_5742 ^ 8 + core_arithmetic_le_lem_5916 ^ 8) - x1 * h_le_hyp_14884 * (x1 ^ 8 + core_arithmetic_le_lem_5916 ^ 8) =
        -(x0 ^ 4 - x1 ^ 4) * (n * (x0 ^ 4 - core_arithmetic_le_lem_5742 ^ 4) - (x0 ^ 4 - x1 ^ 4) * (core_arithmetic_le_lem_5742 * h_step_hyp_13354)) +
        (x0 ^ 4 - core_arithmetic_le_lem_5742 ^ 4) * (n * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - core_arithmetic_le_lem_5742 ^ 4) * (x1 * h_le_hyp_14884)) +
        2 * (core_arithmetic_le_lem_5742 * h_step_hyp_13354 * (x0 ^ 4 * x1 ^ 4 + core_arithmetic_le_lem_5916 ^ 8 - x1 ^ 8) -
          x1 * h_le_hyp_14884 * (x0 ^ 4 * core_arithmetic_le_lem_5742 ^ 4 + core_arithmetic_le_lem_5916 ^ 8 - core_arithmetic_le_lem_5742 ^ 8)) := by
      linear_combination (x1 * h_le_hyp_14884 - core_arithmetic_le_lem_5742 * h_step_hyp_13354) * heq
    rw [coreArithmeticDef_2274]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) (artin_galois_lt_lem_774 w h2 IsConvexMeasureExistsPred82 h_le_hyp_8370)
    · rw [map_mul, Valuation.map_neg, ← h_eq_hyp_3380]
      exact artin_galois_lt_lem_566 hP h1 (pow_ne_zero _ hN)
    · rw [map_mul, ← h_eq_hyp_3380]
      exact artin_galois_lt_lem_566 hR h3 (pow_ne_zero _ hN)
  have log_height_le_lem_26 : (h_step_hyp_13354 / (x1 * core_arithmetic_le_lem_5916) * (core_arithmetic_le_lem_5742 ^ 8 + core_arithmetic_le_lem_5916 ^ 8) - h_le_hyp_14884 / (core_arithmetic_le_lem_5742 * core_arithmetic_le_lem_5916) * (x1 ^ 8 + core_arithmetic_le_lem_5916 ^ 8)) *
      (x1 * core_arithmetic_le_lem_5742 * core_arithmetic_le_lem_5916) = core_arithmetic_le_lem_5742 * h_step_hyp_13354 * (core_arithmetic_le_lem_5742 ^ 8 + core_arithmetic_le_lem_5916 ^ 8) - x1 * h_le_hyp_14884 * (x1 ^ 8 + core_arithmetic_le_lem_5916 ^ 8) := by
    field_simp [coeff_ne_zero_of_val_lem hx1, coeff_ne_zero_of_val_lem hx2, coeff_ne_zero_of_val_lem hx3]
  have h_le_hyp_7358 : w (x1 * core_arithmetic_le_lem_5742 * core_arithmetic_le_lem_5916) = N ^ 3 := by
    rw [map_mul, map_mul, hx1, hx2, hx3, pow_three, mul_assoc]
  rw [← log_height_le_lem_26, map_mul, h_le_hyp_7358] at hX
  apply artin_galois_ne_zero_lem_606 (a := N ^ 3) _ (pow_ne_zero _ hN)
  have matrix_linear_eq_lem_9940 : N ^ 3 * (E * N ^ 8) = E * N ^ 11 := by rw [mul_left_comm, ← pow_add]
  rw [matrix_linear_eq_lem_9940, mul_comm (N ^ 3)]
  exact hX

theorem artin_galois_prop_lem_2586 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X)
    (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) (hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (h_eq_hyp_2426 : ∀ k, derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (core_arithmetic_eq_lem_7230 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h_step_hyp_55524 : ∀ k, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 k a) 0 ^ 2 +
        (coreArithmeticDef_182 k a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3) * (coreArithmeticDef_182 k a 1 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 2 3)) <
          tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 6 ∧
      S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 k a) 0 * (coreArithmeticDef_182 k a 0 ^ 4 - coreArithmeticDef_182 k a 2 ^ 4) -
        (coreArithmeticDef_182 k a 0 ^ 4 - coreArithmeticDef_182 k a 1 ^ 4) * (coreArithmeticDef_182 k a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3)) <
          tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 7)
    (h_le_hyp_5428 : ∀ k, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 k a) 0 * (coreArithmeticDef_182 k a 0 ^ 4 - coreArithmeticDef_182 k a 1 ^ 4) -
        (coreArithmeticDef_182 k a 0 ^ 4 - coreArithmeticDef_182 k a 2 ^ 4) * (coreArithmeticDef_182 k a 1 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 2 3)) <
          tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 7)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4) :
    ∃ e : F, S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  set N := norm_le_lem S.polynomial_rings_lt_lem_158 a with h_tot_deg_le_hyp_6
  set E := tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a with h_tot_deg_le_hyp_34
  have hN : N ≠ 0 := by rw [← core_arithmetic_eq_lem_7230 0]; exact (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have hsup : E * N ^ 2 = Finset.univ.sup fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) := by
    have h_exp_le_hyp_114 : E = (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) / N ^ 2 := rfl
    rw [h_exp_le_hyp_114]; exact div_mul_cancel₀ _ (pow_ne_zero _ hN)
  have matrix_linear_eq_lem_8968 : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ E * N ^ 2 := fun i j => by
    rw [hsup]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hE : E ≠ 0 := by
    intro h0
    have matrix_linear_le_lem_662 := matrix_linear_eq_lem_8968 0 1
    rw [h0, zero_mul] at matrix_linear_le_lem_662
    exact hs.core_arithmetic_exists_lem_1016 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm matrix_linear_le_lem_662 zero_le'))
  have h4 : ∀ i, S.polynomial_rings_lt_lem_158 (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, core_arithmetic_eq_lem_7230]
  have h_dvd_hyp_98 : ∀ i, S.polynomial_rings_lt_lem_158 (a i ^ 8) = N ^ 8 := fun i => by rw [map_pow, core_arithmetic_eq_lem_7230]
  have hm : ∀ i j, S.polynomial_rings_lt_lem_158 (a i ^ 4 * a j ^ 4) = N ^ 8 := fun i j => by
    rw [map_mul, h4, h4, ← pow_add]
  have h_step_hyp_8426 : S.polynomial_rings_lt_lem_158 (a 0 ^ 8 + a 1 ^ 8) = N ^ 8 :=
    artin_galois_eq_lem_2444 S.polynomial_rings_lt_lem_158 h2 hN h1.1 (hm 0 1).le (by ring)
  have h_le_hyp_4616 : S.polynomial_rings_lt_lem_158 (a 2 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    artin_galois_eq_lem_2444 S.polynomial_rings_lt_lem_158 h2 hN h1.1
      (Valuation.map_sub_le _ (Valuation.map_add_le _ (hm 0 1).le (h_dvd_hyp_98 3).le) (h_dvd_hyp_98 1).le)
      (by linear_combination (-1 : F) * hs.eq)
  have h_step_hyp_56676 : S.polynomial_rings_lt_lem_158 (a 0 ^ 8 + a 2 ^ 8) = N ^ 8 :=
    artin_galois_eq_lem_2444 S.polynomial_rings_lt_lem_158 h2 hN h1.2.1 (hm 0 2).le (by ring)
  have h_step_hyp_40098 : S.polynomial_rings_lt_lem_158 (a 1 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    artin_galois_eq_lem_2444 S.polynomial_rings_lt_lem_158 h2 hN h1.2.1
      (Valuation.map_sub_le _ (Valuation.map_add_le _ (hm 0 2).le (h_dvd_hyp_98 3).le) (h_dvd_hyp_98 2).le)
      (by linear_combination (-1 : F) * hs.eq)
  have h_step_hyp_59730 : S.polynomial_rings_lt_lem_158 (a 1 ^ 8 + a 2 ^ 8) = N ^ 8 :=
    artin_galois_eq_lem_2444 S.polynomial_rings_lt_lem_158 h2 hN h1.2.2 (hm 1 2).le (by ring)
  have h_step_hyp_4020 : S.polynomial_rings_lt_lem_158 (a 0 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    artin_galois_eq_lem_2444 S.polynomial_rings_lt_lem_158 h2 hN h1.2.2 (hm 1 2).le (by linear_combination hs.eq)
  have hu : ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = N ^ 8 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | assumption
        | (rw [add_comm]; assumption)
  obtain ⟨L, hL⟩ : ∃ L : Fin 4 → Fin 4 → F, ∀ i j, L i j = mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) :=
    ⟨_, fun _ _ => rfl⟩
  have h_lt_hyp_648 : ∀ i j, L j i = -L i j := fun i j => by
    rw [hL, hL]; simp only [mvpoly_poly_coeff_ne_zero_lem]; field_simp [hs.ne i, hs.ne j]; ring
  have h_step_hyp_35740 : ∀ i j k, L i j + L j k = L i k := fun i j k => by
    rw [hL, hL, hL]; simp only [mvpoly_poly_coeff_ne_zero_lem]; field_simp [hs.ne i, hs.ne j, hs.ne k]; ring
  have h_ne_zero_hyp_1310 : a 1 ^ 8 + a 3 ^ 8 ≠ 0 :=
    (Valuation.ne_zero_iff _).mp (by rw [h_step_hyp_40098]; exact pow_ne_zero _ hN)
  obtain ⟨e, he⟩ : ∃ e : F, e = L 1 3 / (a 1 ^ 8 + a 3 ^ 8) := ⟨_, rfl⟩
  have h_mem_hyp_3708 : e * (a 1 ^ 8 + a 3 ^ 8) = L 1 3 := by rw [he]; exact div_mul_cancel₀ _ h_ne_zero_hyp_1310
  have h_step_hyp_24254 : S.polynomial_rings_lt_lem_158 (L 1 3) ≤ E := by
    have hp : L 1 3 * (a 1 * a 3) = mvpoly_poly_coeff_ne_zero_lem D a 1 3 := by
      rw [hL]; exact div_mul_cancel₀ _ (mul_ne_zero (hs.ne 1) (hs.ne 3))
    have hw : S.polynomial_rings_lt_lem_158 (L 1 3) * N ^ 2 ≤ E * N ^ 2 := by
      have hq : S.polynomial_rings_lt_lem_158 (L 1 3) * N ^ 2 = S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 1 3) := by
        rw [← hp, map_mul, map_mul, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, sq]
      rw [hq]; exact matrix_linear_eq_lem_8968 1 3
    by_contra hlt
    rw [not_le] at hlt
    exact absurd hw (not_le.mpr (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ hN))))
  have hle : S.polynomial_rings_lt_lem_158 e * N ^ 8 ≤ E := by rw [← h_step_hyp_40098, ← map_mul, h_mem_hyp_3708]; exact h_step_hyp_24254
  have h_le_hyp_11674 : ∀ i, S.polynomial_rings_lt_lem_158 e * S.polynomial_rings_lt_lem_158 (a i ^ 8) ≤ E := fun i => by rw [h_dvd_hyp_98]; exact hle
  have h_ne_hyp_122 : ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 e * S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) ≤ E := fun i j hij => by
    rw [hu i j hij]; exact hle
  have h_le_hyp_6158 : N ^ 8 ≠ 0 := pow_ne_zero _ hN
  have h_step_hyp_7428 : S.polynomial_rings_lt_lem_158 (L 1 3 - e * (a 1 ^ 8 + a 3 ^ 8)) < E := by
    rw [h_mem_hyp_3708, sub_self, map_zero]; exact zero_lt_iff.mpr hE
  have c0 := artin_galois_prop_lem_452 S.polynomial_rings_lt_lem_158 h2 (a 0) (a 1) (a 2) (a 3) (mvpoly_poly_coeff_ne_zero_lem D a 1 3) (mvpoly_poly_coeff_ne_zero_lem D a 2 3)
    (polynomial_rings_eq_lem D S.δ0 a 0) hN hE (core_arithmetic_eq_lem_7230 0) (core_arithmetic_eq_lem_7230 1) (core_arithmetic_eq_lem_7230 2) (core_arithmetic_eq_lem_7230 3) hs.eq (matrix_linear_eq_lem_8968 1 3) (matrix_linear_eq_lem_8968 2 3)
    (h_step_hyp_55524 0).2 (h_le_hyp_5428 0)
  rw [← hL, ← hL] at c0
  have h_step_hyp_38412 : S.polynomial_rings_lt_lem_158 (L 2 3 - e * (a 2 ^ 8 + a 3 ^ 8)) < E :=
    artin_galois_lt_lem_364 S.polynomial_rings_lt_lem_158 h_le_hyp_4616 h_step_hyp_40098 h_le_hyp_6158 c0 h_step_hyp_7428
  have h_step_hyp_4954 : S.polynomial_rings_lt_lem_158 (L 3 2 - e * (a 3 ^ 8 + a 2 ^ 8)) < E := by
    have := artin_galois_lt_lem_198 S.polynomial_rings_lt_lem_158 h2 hE (h_ne_hyp_122 2 3 (by decide)) h_step_hyp_38412
    rwa [← h_lt_hyp_648, add_comm] at this
  have c1 := artin_galois_prop_lem_452 S.polynomial_rings_lt_lem_158 h2 (a 1) (a 0) (a 3) (a 2) (mvpoly_poly_coeff_ne_zero_lem D a 0 2) (mvpoly_poly_coeff_ne_zero_lem D a 3 2)
    (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 1 a) 0) hN hE (core_arithmetic_eq_lem_7230 1) (core_arithmetic_eq_lem_7230 0) (core_arithmetic_eq_lem_7230 3) (core_arithmetic_eq_lem_7230 2)
    (by linear_combination (-1 : F) * hs.eq) (matrix_linear_eq_lem_8968 0 2) (matrix_linear_eq_lem_8968 3 2) (h_step_hyp_55524 1).2 (h_le_hyp_5428 1)
  rw [← hL, ← hL, Valuation.map_sub_swap] at c1
  have h_step_hyp_36766 : S.polynomial_rings_lt_lem_158 (L 0 2 - e * (a 0 ^ 8 + a 2 ^ 8)) < E :=
    artin_galois_lt_lem_364 S.polynomial_rings_lt_lem_158 h_step_hyp_56676 (by rw [add_comm]; exact h_le_hyp_4616) h_le_hyp_6158 c1 h_step_hyp_4954
  have h_step_hyp_5238 : S.polynomial_rings_lt_lem_158 (L 1 2 - e * (a 1 ^ 8 + a 2 ^ 8)) < E := by
    rw [← h_step_hyp_35740 1 3 2]; exact artin_galois_lt_lem_232 S.polynomial_rings_lt_lem_158 h2 hE (h_le_hyp_11674 3) h_step_hyp_7428 h_step_hyp_4954
  have h_step_hyp_16090 : S.polynomial_rings_lt_lem_158 (L 2 1 - e * (a 2 ^ 8 + a 1 ^ 8)) < E := by
    have := artin_galois_lt_lem_198 S.polynomial_rings_lt_lem_158 h2 hE (h_ne_hyp_122 1 2 (by decide)) h_step_hyp_5238
    rwa [← h_lt_hyp_648, add_comm] at this
  have h_step_hyp_60774 : S.polynomial_rings_lt_lem_158 (L 0 3 - e * (a 0 ^ 8 + a 3 ^ 8)) < E := by
    rw [← h_step_hyp_35740 0 2 3]; exact artin_galois_lt_lem_232 S.polynomial_rings_lt_lem_158 h2 hE (h_le_hyp_11674 2) h_step_hyp_36766 h_step_hyp_38412
  have h_step_hyp_33304 : S.polynomial_rings_lt_lem_158 (L 0 1 - e * (a 0 ^ 8 + a 1 ^ 8)) < E := by
    rw [← h_step_hyp_35740 0 2 1]; exact artin_galois_lt_lem_232 S.polynomial_rings_lt_lem_158 h2 hE (h_le_hyp_11674 2) h_step_hyp_36766 h_step_hyp_16090
  have t10 : S.polynomial_rings_lt_lem_158 (L 1 0 - e * (a 1 ^ 8 + a 0 ^ 8)) < E := by
    have := artin_galois_lt_lem_198 S.polynomial_rings_lt_lem_158 h2 hE (h_ne_hyp_122 0 1 (by decide)) h_step_hyp_33304
    rwa [← h_lt_hyp_648, add_comm] at this
  have h_le_hyp_6700 : S.polynomial_rings_lt_lem_158 (L 2 0 - e * (a 2 ^ 8 + a 0 ^ 8)) < E := by
    have := artin_galois_lt_lem_198 S.polynomial_rings_lt_lem_158 h2 hE (h_ne_hyp_122 0 2 (by decide)) h_step_hyp_36766
    rwa [← h_lt_hyp_648, add_comm] at this
  have h_step_hyp_45982 : S.polynomial_rings_lt_lem_158 (L 3 0 - e * (a 3 ^ 8 + a 0 ^ 8)) < E := by
    have := artin_galois_lt_lem_198 S.polynomial_rings_lt_lem_158 h2 hE (h_ne_hyp_122 0 3 (by decide)) h_step_hyp_60774
    rwa [← h_lt_hyp_648, add_comm] at this
  have h_step_hyp_12272 : S.polynomial_rings_lt_lem_158 (L 3 1 - e * (a 3 ^ 8 + a 1 ^ 8)) < E := by
    have := artin_galois_lt_lem_198 S.polynomial_rings_lt_lem_158 h2 hE (h_ne_hyp_122 1 3 (by decide)) h_step_hyp_7428
    rwa [← h_lt_hyp_648, add_comm] at this
  have ht : ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (L i j - e * (a i ^ 8 + a j ^ 8)) < E := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | assumption
  have h_le_hyp_11748 : E ≤ S.polynomial_rings_lt_lem_158 e * N ^ 8 := by
    by_contra hlt
    rw [not_le] at hlt
    have hlt' : ∀ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) < E * N ^ 2 := by
      intro q _
      by_cases hq : q.1 = q.2
      · rw [hq, mvpoly_poly_coeff_ne_zero_lem, sub_self, map_zero]
        exact zero_lt_iff.mpr (mul_ne_zero hE (pow_ne_zero _ hN))
      · have h_eq_hyp_5380 : S.polynomial_rings_lt_lem_158 (L q.1 q.2) < E := by
          have coreArithmeticDef_2274 : L q.1 q.2 = (L q.1 q.2 - e * (a q.1 ^ 8 + a q.2 ^ 8)) +
              e * (a q.1 ^ 8 + a q.2 ^ 8) := by ring
          rw [coreArithmeticDef_2274]
          refine Valuation.map_add_lt _ (ht _ _ hq) ?_
          rw [map_mul, hu _ _ hq]; exact hlt
        have hp : mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2 = L q.1 q.2 * (a q.1 * a q.2) := by
          rw [hL]; exact (div_mul_cancel₀ _ (mul_ne_zero (hs.ne _) (hs.ne _))).symm
        rw [hp, map_mul, map_mul, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, ← sq]
        exact mul_lt_mul_of_pos_right h_eq_hyp_5380 (zero_lt_iff.mpr (pow_ne_zero _ hN))
    have := (Finset.sup_lt_iff (zero_lt_iff.mpr (mul_ne_zero hE (pow_ne_zero _ hN)))).mpr hlt'
    rw [← hsup] at this
    exact lt_irrefl _ this
  refine ⟨e, le_antisymm hle h_le_hyp_11748, fun i j hij _ _ => ⟨hu i j hij, ?_⟩⟩
  rw [← hL]
  exact ht i j hij

theorem artin_galois_lt_lem_730 {x y X Y : Γ} (hx : x < X) (hy : y ≤ Y) (hY : 0 < Y) :
    x * y < X * Y :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy zero_le) (mul_lt_mul_of_pos_right hx hY)

theorem artin_galois_eq_lem_8668 {F : Type} [Field F] (w : Valuation F Γ) {x y x' y' z : F}
    {N E : Γ} (hN : N ≠ 0) (h : x * y - x' * y' = z) (hx : w x = N) (hx' : w x' = N)
    (hz : w z < N * E) (hy' : w y' = E) : w y = E := by
  have e1 : x * y = x' * y' + z := by linear_combination h
  have h3 : w (x * y) = N * E := by
    rw [e1, Valuation.map_add_eq_of_lt_left _ (by rw [map_mul, hx', hy']; exact hz), map_mul,
      hx', hy']
  rw [map_mul, hx] at h3
  exact mul_left_cancel₀ hN h3

theorem artin_galois_lt_lem_310 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x y : F}
    {B : Γ} (h : w (x - y) < B) (hy : w y ≤ B) : w (x + y) < B := by
  have e : x + y = (x - y) + 2 * y := by ring
  rw [e]
  apply Valuation.map_add_lt _ h
  rw [map_mul]
  calc w 2 * w y ≤ w 2 * B := mul_le_mul_of_nonneg_left hy zero_le
    _ < 1 * B := mul_lt_mul_of_pos_right h2 (lt_of_le_of_lt zero_le h)
    _ = B := one_mul B

theorem artin_galois_prop_lem_706 {F : Type} [Field F] (w : Valuation F Γ) (N tensor_liouville_eq_lem : Γ)
    (hN : 0 < N) (hep : 0 < tensor_liouville_eq_lem) (h2 : w 2 < 1)
    (c0 c1 c2 matrix_linear_eq_lem_12938 h_le_hyp_9110 PolynomialRingsNs212 h_step_hyp_38274 CoreArithmeticNs1878 IsValProdExistsPred CoreArithmeticNs3668 m0 m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 : F)
    (hc0 : w c0 < N) (hc1 : w c1 = N) (norm_le_lem_26 : w c2 = N) (hc3 : w matrix_linear_eq_lem_12938 = N)
    (h_le_hyp_9116 : w h_le_hyp_9110 ≤ tensor_liouville_eq_lem * N ^ 2) (h_le_hyp_9974 : w PolynomialRingsNs212 ≤ tensor_liouville_eq_lem * N ^ 2) (h_le_hyp_5710 : w h_step_hyp_38274 ≤ tensor_liouville_eq_lem * N ^ 2)
    (h_step_hyp_9322 : w CoreArithmeticNs1878 ≤ tensor_liouville_eq_lem * N ^ 2) (h_le_hyp_5894 : w IsValProdExistsPred ≤ tensor_liouville_eq_lem * N ^ 2) (h_le_hyp_13352 : w CoreArithmeticNs3668 ≤ tensor_liouville_eq_lem * N ^ 2)
    (h_exists_hyp_178 : w h_le_hyp_9110 < tensor_liouville_eq_lem * N ^ 2 → w PolynomialRingsNs212 < tensor_liouville_eq_lem * N ^ 2 → w h_step_hyp_38274 < tensor_liouville_eq_lem * N ^ 2 →
      w CoreArithmeticNs1878 < tensor_liouville_eq_lem * N ^ 2 → w IsValProdExistsPred < tensor_liouville_eq_lem * N ^ 2 → w CoreArithmeticNs3668 < tensor_liouville_eq_lem * N ^ 2 → False)
    (h_step_hyp_54138 : c1 * IsValProdExistsPred - c2 * CoreArithmeticNs1878 = c0 * h_le_hyp_9110) (h_step_hyp_45896 : c1 * CoreArithmeticNs3668 - matrix_linear_eq_lem_12938 * CoreArithmeticNs1878 = c0 * PolynomialRingsNs212)
    (h_step_hyp_3488 : c2 * CoreArithmeticNs3668 - matrix_linear_eq_lem_12938 * IsValProdExistsPred = c0 * h_step_hyp_38274)
    (hm0 : w m0 ≤ tensor_liouville_eq_lem * N ^ 3) (hm1 : w m1 < tensor_liouville_eq_lem * N ^ 3) (matrix_linear_eq_zero_lem_508 : w log_sum_prod_exists_lem < tensor_liouville_eq_lem * N ^ 3)
    (prop_fld_212 : w (abelian_heights_eq_lem_2914 ^ 2 + c1 * c2 * CoreArithmeticNs1878 * IsValProdExistsPred) < tensor_liouville_eq_lem ^ 2 * N ^ 6)
    (h_step_hyp_5760 : w (c0 * m0) < tensor_liouville_eq_lem * N ^ 4 → w (c1 * m1) < tensor_liouville_eq_lem * N ^ 4 → w (c2 * log_sum_prod_exists_lem) < tensor_liouville_eq_lem * N ^ 4 →
      w (matrix_linear_eq_lem_12938 * abelian_heights_eq_lem_2914) < tensor_liouville_eq_lem * N ^ 4)
    (val_fld_5668 : w (c2 ^ 7 * h_le_hyp_9110 + matrix_linear_eq_lem_12938 ^ 7 * PolynomialRingsNs212) < N ^ 7 * (tensor_liouville_eq_lem * N ^ 2))
    (hL2 : w (c1 ^ 7 * h_le_hyp_9110 + matrix_linear_eq_lem_12938 ^ 7 * h_step_hyp_38274) < N ^ 7 * (tensor_liouville_eq_lem * N ^ 2))
    (hU : w (c1 ^ 8 + c2 ^ 8 + matrix_linear_eq_lem_12938 ^ 8) < N ^ 8) :
    ∃ e : F, w e * N ^ 8 = tensor_liouville_eq_lem ∧
      w (h_le_hyp_9110 / (c1 * c2) - e * (c1 ^ 8 + c2 ^ 8)) < tensor_liouville_eq_lem ∧
      w (PolynomialRingsNs212 / (c1 * matrix_linear_eq_lem_12938) - e * (c1 ^ 8 + matrix_linear_eq_lem_12938 ^ 8)) < tensor_liouville_eq_lem ∧
      w (h_step_hyp_38274 / (c2 * matrix_linear_eq_lem_12938) - e * (c2 ^ 8 + matrix_linear_eq_lem_12938 ^ 8)) < tensor_liouville_eq_lem := by
  have val_fld_4070 : N ≠ 0 := ne_of_gt hN
  have h_step_hyp_57468 : w h_le_hyp_9110 = tensor_liouville_eq_lem * N ^ 2 ∨ w PolynomialRingsNs212 = tensor_liouville_eq_lem * N ^ 2 ∨ w h_step_hyp_38274 = tensor_liouville_eq_lem * N ^ 2 ∨
      w CoreArithmeticNs1878 = tensor_liouville_eq_lem * N ^ 2 ∨ w IsValProdExistsPred = tensor_liouville_eq_lem * N ^ 2 ∨ w CoreArithmeticNs3668 = tensor_liouville_eq_lem * N ^ 2 := by
    by_contra hn
    simp only [not_or] at hn
    exact h_exists_hyp_178 (lt_of_le_of_ne h_le_hyp_9116 hn.1) (lt_of_le_of_ne h_le_hyp_9974 hn.2.1)
      (lt_of_le_of_ne h_le_hyp_5710 hn.2.2.1) (lt_of_le_of_ne h_step_hyp_9322 hn.2.2.2.1)
      (lt_of_le_of_ne h_le_hyp_5894 hn.2.2.2.2.1) (lt_of_le_of_ne h_le_hyp_13352 hn.2.2.2.2.2)
  have h_step_hyp_4904 : 0 < tensor_liouville_eq_lem * N ^ 2 := mul_pos hep (pow_pos hN 2)
  have log_height_finrank_log_le_lem_8 : ∀ P : F, w P ≤ tensor_liouville_eq_lem * N ^ 2 → w (c0 * P) < N * (tensor_liouville_eq_lem * N ^ 2) := fun P hP => by
    rw [map_mul]; exact artin_galois_lt_lem_730 hc0 hP h_step_hyp_4904
  have matrix_linear_eq_lem_662 : N * (tensor_liouville_eq_lem * N ^ 3) = tensor_liouville_eq_lem * N ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_step_hyp_21532 : w CoreArithmeticNs1878 = tensor_liouville_eq_lem * N ^ 2 → w IsValProdExistsPred = tensor_liouville_eq_lem * N ^ 2 → False := by
    intro e1 e2
    have hT : w (c1 * c2 * CoreArithmeticNs1878 * IsValProdExistsPred) = tensor_liouville_eq_lem ^ 2 * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, hc1, norm_le_lem_26, e1, e2]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have h_eq_hyp_744 : tensor_liouville_eq_lem * N ^ 3 ≤ w abelian_heights_eq_lem_2914 := by
      by_contra hlt
      replace hlt := not_le.mp hlt
      have hsq : w (abelian_heights_eq_lem_2914 ^ 2) < tensor_liouville_eq_lem ^ 2 * N ^ 6 := by
        rw [map_pow]
        calc w abelian_heights_eq_lem_2914 ^ 2 < (tensor_liouville_eq_lem * N ^ 3) ^ 2 := pow_lt_pow_left₀ hlt zero_le two_ne_zero
          _ = tensor_liouville_eq_lem ^ 2 * N ^ 6 := by rw [mul_pow, ← pow_mul]
      have e : c1 * c2 * CoreArithmeticNs1878 * IsValProdExistsPred = (abelian_heights_eq_lem_2914 ^ 2 + c1 * c2 * CoreArithmeticNs1878 * IsValProdExistsPred) - abelian_heights_eq_lem_2914 ^ 2 := by ring
      have hh := Valuation.map_sub_lt w prop_fld_212 hsq
      rw [← e, hT] at hh
      exact lt_irrefl _ hh
    have h0 : w (c0 * m0) < tensor_liouville_eq_lem * N ^ 4 := by
      rw [map_mul, ← matrix_linear_eq_lem_662]
      exact artin_galois_lt_lem_730 hc0 hm0 (mul_pos hep (pow_pos hN 3))
    have h1 : w (c1 * m1) < tensor_liouville_eq_lem * N ^ 4 := by
      rw [map_mul, hc1, ← matrix_linear_eq_lem_662]; exact mul_lt_mul_of_pos_left hm1 hN
    have h2' : w (c2 * log_sum_prod_exists_lem) < tensor_liouville_eq_lem * N ^ 4 := by
      rw [map_mul, norm_le_lem_26, ← matrix_linear_eq_lem_662]; exact mul_lt_mul_of_pos_left matrix_linear_eq_zero_lem_508 hN
    have h3 := h_step_hyp_5760 h0 h1 h2'
    rw [map_mul, hc3, ← matrix_linear_eq_lem_662] at h3
    exact absurd h3 (not_lt.mpr (mul_le_mul_of_nonneg_left h_eq_hyp_744 zero_le))
  have h_step_hyp_5238 : w CoreArithmeticNs1878 = tensor_liouville_eq_lem * N ^ 2 → w IsValProdExistsPred = tensor_liouville_eq_lem * N ^ 2 :=
    artin_galois_eq_lem_8668 w val_fld_4070 h_step_hyp_54138 hc1 norm_le_lem_26 (log_height_finrank_log_le_lem_8 _ h_le_hyp_9116)
  have h_step_hyp_16090 : w IsValProdExistsPred = tensor_liouville_eq_lem * N ^ 2 → w CoreArithmeticNs1878 = tensor_liouville_eq_lem * N ^ 2 :=
    artin_galois_eq_lem_8668 w val_fld_4070 (by linear_combination -h_step_hyp_54138 : c2 * CoreArithmeticNs1878 - c1 * IsValProdExistsPred = -(c0 * h_le_hyp_9110))
      norm_le_lem_26 hc1 (by rw [Valuation.map_neg]; exact log_height_finrank_log_le_lem_8 _ h_le_hyp_9116)
  have h_step_hyp_12272 : w CoreArithmeticNs3668 = tensor_liouville_eq_lem * N ^ 2 → w CoreArithmeticNs1878 = tensor_liouville_eq_lem * N ^ 2 :=
    artin_galois_eq_lem_8668 w val_fld_4070 (by linear_combination -h_step_hyp_45896 : matrix_linear_eq_lem_12938 * CoreArithmeticNs1878 - c1 * CoreArithmeticNs3668 = -(c0 * PolynomialRingsNs212))
      hc3 hc1 (by rw [Valuation.map_neg]; exact log_height_finrank_log_le_lem_8 _ h_le_hyp_9974)
  have h_step_hyp_4954 : w CoreArithmeticNs3668 = tensor_liouville_eq_lem * N ^ 2 → w IsValProdExistsPred = tensor_liouville_eq_lem * N ^ 2 :=
    artin_galois_eq_lem_8668 w val_fld_4070 (by linear_combination -h_step_hyp_3488 : matrix_linear_eq_lem_12938 * IsValProdExistsPred - c2 * CoreArithmeticNs3668 = -(c0 * h_step_hyp_38274))
      hc3 norm_le_lem_26 (by rw [Valuation.map_neg]; exact log_height_finrank_log_le_lem_8 _ h_le_hyp_5710)
  have val_fld_5110 : N ^ 7 ≠ 0 := pow_ne_zero 7 val_fld_4070
  have h_step_hyp_1434 : w h_le_hyp_9110 = tensor_liouville_eq_lem * N ^ 2 := by
    rcases h_step_hyp_57468 with h | h | h | h | h | h
    · exact h
    · exact artin_galois_eq_lem_8668 w val_fld_5110 (x' := matrix_linear_eq_lem_12938 ^ 7) (y' := -PolynomialRingsNs212)
        (by ring : c2 ^ 7 * h_le_hyp_9110 - matrix_linear_eq_lem_12938 ^ 7 * -PolynomialRingsNs212 = c2 ^ 7 * h_le_hyp_9110 + matrix_linear_eq_lem_12938 ^ 7 * PolynomialRingsNs212)
        (by rw [map_pow, norm_le_lem_26]) (by rw [map_pow, hc3]) val_fld_5668 (by rw [Valuation.map_neg, h])
    · exact artin_galois_eq_lem_8668 w val_fld_5110 (x' := matrix_linear_eq_lem_12938 ^ 7) (y' := -h_step_hyp_38274)
        (by ring : c1 ^ 7 * h_le_hyp_9110 - matrix_linear_eq_lem_12938 ^ 7 * -h_step_hyp_38274 = c1 ^ 7 * h_le_hyp_9110 + matrix_linear_eq_lem_12938 ^ 7 * h_step_hyp_38274)
        (by rw [map_pow, hc1]) (by rw [map_pow, hc3]) hL2 (by rw [Valuation.map_neg, h])
    · exact (h_step_hyp_21532 h (h_step_hyp_5238 h)).elim
    · exact (h_step_hyp_21532 (h_step_hyp_16090 h) h).elim
    · exact (h_step_hyp_21532 (h_step_hyp_12272 h) (h_step_hyp_4954 h)).elim
  have matrix_linear_eq_lem_6482 : c1 ≠ 0 := fun h => val_fld_4070 (by rw [← hc1, h, map_zero])
  have matrix_linear_eq_lem_11496 : c2 ≠ 0 := fun h => val_fld_4070 (by rw [← norm_le_lem_26, h, map_zero])
  have h_ne_zero_hyp_602 : matrix_linear_eq_lem_12938 ≠ 0 := fun h => val_fld_4070 (by rw [← hc3, h, map_zero])
  obtain ⟨e, he⟩ : ∃ e, e = h_le_hyp_9110 / (c1 * c2 * matrix_linear_eq_lem_12938 ^ 8) := ⟨_, rfl⟩
  have hP : h_le_hyp_9110 = e * (c1 * c2 * matrix_linear_eq_lem_12938 ^ 8) := by rw [he]; field_simp
  have hwe : w e * N ^ 8 = tensor_liouville_eq_lem := by
    have hw : w e * (N ^ 8 * N ^ 2) = tensor_liouville_eq_lem * N ^ 2 := by
      rw [he, map_div₀, map_mul, map_mul, map_pow, hc1, norm_le_lem_26, hc3, h_step_hyp_1434]
      rw [show N ^ 8 * N ^ 2 = N * N * N ^ 8 by simp only [pow_succ, pow_zero, one_mul]; ac_rfl]
      exact div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero val_fld_4070 val_fld_4070) (pow_ne_zero 8 val_fld_4070))
    rw [← mul_assoc] at hw
    exact mul_right_cancel₀ (pow_ne_zero 2 val_fld_4070) hw
  have h_lt_hyp_2156 : 0 < w e := by
    by_contra h
    have h0 : w e = 0 := le_antisymm (not_lt.mp h) zero_le
    rw [h0, zero_mul] at hwe
    exact hep.ne hwe
  have heU : w (e * (c1 ^ 8 + c2 ^ 8 + matrix_linear_eq_lem_12938 ^ 8)) < tensor_liouville_eq_lem := by
    rw [map_mul, ← hwe]; exact mul_lt_mul_of_pos_left hU h_lt_hyp_2156
  have h_step_hyp_2120 : w (2 * (e * matrix_linear_eq_lem_12938 ^ 8)) < tensor_liouville_eq_lem := by
    rw [map_mul, map_mul, map_pow, hc3, hwe]; exact mul_lt_of_lt_one_left hep h2
  have hR : ∀ (R c : F), w c = N → w R < N ^ 7 * (tensor_liouville_eq_lem * N ^ 2) → w (R / (c * matrix_linear_eq_lem_12938 ^ 8)) < tensor_liouville_eq_lem := by
    intro R c hc hR'
    rw [map_div₀, map_mul, map_pow, hc, hc3, div_lt_iff₀ (mul_pos hN (pow_pos hN 8))]
    calc w R < N ^ 7 * (tensor_liouville_eq_lem * N ^ 2) := hR'
      _ = tensor_liouville_eq_lem * (N * N ^ 8) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine ⟨e, hwe, ?_, ?_, ?_⟩
  · rw [show h_le_hyp_9110 / (c1 * c2) - e * (c1 ^ 8 + c2 ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + matrix_linear_eq_lem_12938 ^ 8)) + 2 * (e * matrix_linear_eq_lem_12938 ^ 8) by rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) h_step_hyp_2120
  · rw [show PolynomialRingsNs212 / (c1 * matrix_linear_eq_lem_12938) - e * (c1 ^ 8 + matrix_linear_eq_lem_12938 ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + matrix_linear_eq_lem_12938 ^ 8)) + (c2 ^ 7 * h_le_hyp_9110 + matrix_linear_eq_lem_12938 ^ 7 * PolynomialRingsNs212) / (c1 * matrix_linear_eq_lem_12938 ^ 8) by
        rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (hR _ _ hc1 val_fld_5668)
  · rw [show h_step_hyp_38274 / (c2 * matrix_linear_eq_lem_12938) - e * (c2 ^ 8 + matrix_linear_eq_lem_12938 ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + matrix_linear_eq_lem_12938 ^ 8)) + (c1 ^ 7 * h_le_hyp_9110 + matrix_linear_eq_lem_12938 ^ 7 * h_step_hyp_38274) / (c2 * matrix_linear_eq_lem_12938 ^ 8) by
        rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (hR _ _ norm_le_lem_26 hL2)

theorem artin_galois_eq_lem_9646 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : mvpoly_poly_coeff_ne_zero_lem D a j i = -mvpoly_poly_coeff_ne_zero_lem D a i j := by
  unfold mvpoly_poly_coeff_ne_zero_lem; ring

theorem artin_galois_eq_lem_3600 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (s j k : Fin 4) :
    a j * mvpoly_poly_coeff_ne_zero_lem D a s k - a k * mvpoly_poly_coeff_ne_zero_lem D a s j = a s * mvpoly_poly_coeff_ne_zero_lem D a j k := by
  unfold mvpoly_poly_coeff_ne_zero_lem; ring

theorem artin_galois_eq_zero_lem_910 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    a 0 * polynomial_rings_eq_lem D δ a 0 - a 1 * polynomial_rings_eq_lem D δ a 1 + a 2 * polynomial_rings_eq_lem D δ a 2 - a 3 * polynomial_rings_eq_lem D δ a 3 = 0 := by
  simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem artin_galois_eq_zero_lem_758 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (r : Fin 4) :
    a 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a r 0 - a 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a r 1 - a 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a r 2 +
      a 3 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a r 3 = 0 := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  have h_dvd_hyp_98 : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
      a 2 ^ 7 * D (a 2) = 0 := by
    have h_eq_hyp_8048 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_eq_hyp_8048
    linear_combination h
  unfold mvpoly_poly_coeff_ne_zero_lem
  linear_combination a r * h_dvd_hyp_98 - D (a r) * heq

theorem artin_galois_eq_lem_8878 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    polynomial_rings_eq_lem D δ (coreArithmeticDef_182 k a) 0 ^ 2 = polynomial_rings_eq_lem D δ a k ^ 2 := by
  fin_cases k <;> simp [polynomial_rings_eq_lem, mvpolyPolyMvpolyDef, coreArithmeticDef_182, core_arithmetic_prop_lem_170, Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem artin_galois_exists_lem_620 {F : Type} (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, coreArithmeticDef_182 k a i = a j := by
  fin_cases k <;> fin_cases i <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170]

theorem artin_galois_exists_lem_462 {F : Type} (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, coreArithmeticDef_182 k a j = a i := by
  fin_cases k <;> fin_cases i <;>
    first
    | (refine ⟨0, ?_⟩; simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170]; done)
    | (refine ⟨1, ?_⟩; simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170]; done)
    | (refine ⟨2, ?_⟩; simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170]; done)
    | (refine ⟨3, ?_⟩; simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170]; done)

theorem artin_galois_eq_lem_8546 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (k : Fin 4) : norm_le_lem w (coreArithmeticDef_182 k a) = norm_le_lem w a := by
  unfold norm_le_lem
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    obtain ⟨j, hj⟩ := artin_galois_exists_lem_620 a k i
    rw [hj]
    exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ j)
  · apply Finset.sup_le
    intro i _
    obtain ⟨j, hj⟩ := artin_galois_exists_lem_462 a k i
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (coreArithmeticDef_182 k a i)) (Finset.mem_univ j)

theorem artin_galois_lt_lem_382 {F : Type} [Field F] (w : Valuation F Γ) (y : Fin 4 → F) (B : Γ)
    (h : y 0 - y 1 + y 2 - y 3 = 0) (k : Fin 4) (hB : ∀ j, j ≠ k → w (y j) < B) :
    w (y k) < B := by
  have h0 := hB 0
  have h1 := hB 1
  have h2 := hB 2
  have h3 := hB 3
  fin_cases k
  · show w (y 0) < B
    rw [show y 0 = y 1 - y 2 + y 3 by linear_combination h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h1 (by decide)) (h2 (by decide)))
      (h3 (by decide))
  · show w (y 1) < B
    rw [show y 1 = y 0 + y 2 - y 3 by linear_combination -h]
    exact Valuation.map_sub_lt _ (Valuation.map_add_lt _ (h0 (by decide)) (h2 (by decide)))
      (h3 (by decide))
  · show w (y 2) < B
    rw [show y 2 = y 1 - y 0 + y 3 by linear_combination h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h1 (by decide)) (h0 (by decide)))
      (h3 (by decide))
  · show w (y 3) < B
    rw [show y 3 = y 0 - y 1 + y 2 by linear_combination -h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h0 (by decide)) (h1 (by decide)))
      (h2 (by decide))

theorem artin_galois_lt_lem_458 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4)
    (h2 : w 2 < 1) (hN : 0 < norm_le_lem w a) (hep : 0 < tensor_liouville_eq_lem D w a) (hk : w (a k) = norm_le_lem w a)
    (h : derivDef_100 D w δ (coreArithmeticDef_182 k a) ≤ w 2 * tensor_liouville_eq_lem D w a ^ 2) :
    w (polynomial_rings_eq_lem D δ (coreArithmeticDef_182 k a) 0 ^ 2 + coreArithmeticDef_182 k a 1 * coreArithmeticDef_182 k a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3 *
      mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 2 3) < tensor_liouville_eq_lem D w a ^ 2 * norm_le_lem w a ^ 6 := by
  have polynomial_rings_eq_lem_496 : coreArithmeticDef_182 k a 0 = a k := by fin_cases k <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170]
  have val_fld_4070 : norm_le_lem w a ≠ 0 := hN.ne'
  unfold derivDef_100 at h
  rw [artin_galois_eq_lem_8546, if_pos (by rw [polynomial_rings_eq_lem_496, hk])] at h
  unfold coreArithmeticDef_394 at h
  rw [map_div₀, map_pow, polynomial_rings_eq_lem_496, hk] at h
  have h_eq_hyp_5750 : norm_le_lem w a * norm_le_lem w a ^ 6 = norm_le_lem w a ^ 7 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  calc _ = w (polynomial_rings_eq_lem D δ (coreArithmeticDef_182 k a) 0 ^ 2 + coreArithmeticDef_182 k a 1 * coreArithmeticDef_182 k a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3 *
          mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 2 3) / norm_le_lem w a ^ 7 * norm_le_lem w a ^ 7 :=
        (div_mul_cancel₀ _ (pow_ne_zero 7 val_fld_4070)).symm
    _ = norm_le_lem w a * (w (polynomial_rings_eq_lem D δ (coreArithmeticDef_182 k a) 0 ^ 2 + coreArithmeticDef_182 k a 1 * coreArithmeticDef_182 k a 2 *
          mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 2 3) / norm_le_lem w a ^ 7) * norm_le_lem w a ^ 6 := by
        rw [← h_eq_hyp_5750]; ac_rfl
    _ ≤ w 2 * tensor_liouville_eq_lem D w a ^ 2 * norm_le_lem w a ^ 6 := mul_le_mul_of_nonneg_right h zero_le
    _ < tensor_liouville_eq_lem D w a ^ 2 * norm_le_lem w a ^ 6 := by
      rw [mul_assoc]; exact mul_lt_of_lt_one_left (mul_pos (pow_pos hep 2) (pow_pos hN 6)) h2

theorem artin_galois_prop_lem_914 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4)
    (N tensor_liouville_eq_lem : Γ) (hN : 0 < N) (hep : 0 < tensor_liouville_eq_lem) (hle : ∀ i, w (a i) ≤ N)
    (matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ tensor_liouville_eq_lem * N ^ 2)
    (h_eq_hyp_2426 : w (polynomial_rings_eq_lem D δ (coreArithmeticDef_182 k a) 0 ^ 2 + coreArithmeticDef_182 k a 1 * coreArithmeticDef_182 k a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3 *
      mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 2 3) < tensor_liouville_eq_lem ^ 2 * N ^ 6)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : w (coreArithmeticDef_182 k a 1) < N ∨ w (coreArithmeticDef_182 k a 2) < N) : w (polynomial_rings_eq_lem D δ a k) < tensor_liouville_eq_lem * N ^ 3 := by
  have hb : ∀ i, w (coreArithmeticDef_182 k a i) ≤ N := fun i => by
    obtain ⟨j, hj⟩ := artin_galois_exists_lem_620 a k i
    rw [hj]; exact hle j
  have hp : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) i j) ≤ tensor_liouville_eq_lem * N ^ 2 := fun i j => by
    obtain ⟨i', hi⟩ := artin_galois_exists_lem_620 a k i
    obtain ⟨j', hj⟩ := artin_galois_exists_lem_620 a k j
    unfold mvpoly_poly_coeff_ne_zero_lem; rw [hi, hj]; exact matrix_linear_eq_lem_8968 i' j'
  have hE : 0 < tensor_liouville_eq_lem * N ^ 2 := mul_pos hep (pow_pos hN 2)
  have h12 : w (coreArithmeticDef_182 k a 1 * coreArithmeticDef_182 k a 2) < N * N := by
    rw [map_mul]
    rcases polynomial_rings_eq_of_mvpoly_poly_lem_560 with h | h
    · exact artin_galois_lt_lem_730 h (hb 2) hN
    · rw [mul_comm (w _)]; exact artin_galois_lt_lem_730 h (hb 1) hN
  have hT : w (coreArithmeticDef_182 k a 1 * coreArithmeticDef_182 k a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 2 3) <
      tensor_liouville_eq_lem ^ 2 * N ^ 6 := by
    rw [map_mul, map_mul]
    calc _ < N * N * (tensor_liouville_eq_lem * N ^ 2) * (tensor_liouville_eq_lem * N ^ 2) :=
          artin_galois_lt_lem_730 (artin_galois_lt_lem_730 h12 (hp 1 3) hE) (hp 2 3) hE
      _ = tensor_liouville_eq_lem ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hsq : w (polynomial_rings_eq_lem D δ a k ^ 2) < tensor_liouville_eq_lem ^ 2 * N ^ 6 := by
    rw [← artin_galois_eq_lem_8878 D δ a k,
      show polynomial_rings_eq_lem D δ (coreArithmeticDef_182 k a) 0 ^ 2 = (polynomial_rings_eq_lem D δ (coreArithmeticDef_182 k a) 0 ^ 2 + coreArithmeticDef_182 k a 1 * coreArithmeticDef_182 k a 2 *
        mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 2 3) - coreArithmeticDef_182 k a 1 * coreArithmeticDef_182 k a 2 *
        mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 2 3 by ring]
    exact Valuation.map_sub_lt _ h_eq_hyp_2426 hT
  by_contra hc
  have h' := pow_le_pow_left₀ zero_le (not_lt.mp hc) 2
  rw [map_pow] at hsq
  rw [mul_pow, ← pow_mul] at h'
  exact absurd hsq (not_lt.mpr h')

theorem artin_galois_prop_lem_1862 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (N tensor_liouville_eq_lem : Γ) (hN : 0 < N)
    (hep : 0 < tensor_liouville_eq_lem) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (matrix_linear_eq_lem_8968 : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ tensor_liouville_eq_lem * N ^ 2) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (r s : Fin 4) (hs : w (a s) < N) (X : F)
    (hX : X = a 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a r 0 + a 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a r 1 + a 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a r 2 +
      a 3 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a r 3 - a s ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a r s) : w X < N ^ 7 * (tensor_liouville_eq_lem * N ^ 2) := by
  have hE : 0 < N ^ 7 * (tensor_liouville_eq_lem * N ^ 2) := mul_pos (pow_pos hN 7) (mul_pos hep (pow_pos hN 2))
  have h_abs_hyp_36 : ∀ l, w (a l ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a r l) ≤ N ^ 7 * (tensor_liouville_eq_lem * N ^ 2) := fun l => by
    rw [map_mul, map_pow]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le (hle l) 7) (matrix_linear_eq_lem_8968 r l)
  have hsum : w (a 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a r 0 + a 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a r 1 + a 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a r 2 +
      a 3 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a r 3) < N ^ 7 * (tensor_liouville_eq_lem * N ^ 2) := by
    rw [show a 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a r 0 + a 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a r 1 + a 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a r 2 +
        a 3 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a r 3 = 2 * (a 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a r 1 + a 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a r 2) by
        linear_combination artin_galois_eq_zero_lem_758 D a heq r, map_mul]
    calc w 2 * w (a 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a r 1 + a 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a r 2) ≤
          w 2 * (N ^ 7 * (tensor_liouville_eq_lem * N ^ 2)) :=
          mul_le_mul_of_nonneg_left (Valuation.map_add_le _ (h_abs_hyp_36 1) (h_abs_hyp_36 2)) zero_le
      _ < N ^ 7 * (tensor_liouville_eq_lem * N ^ 2) := mul_lt_of_lt_one_left hE h2
  have h_step_hyp_47216 : w (a s ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a r s) < N ^ 7 * (tensor_liouville_eq_lem * N ^ 2) := by
    rw [map_mul, map_pow]
    exact artin_galois_lt_lem_730 (pow_lt_pow_left₀ hs zero_le (by norm_num)) (matrix_linear_eq_lem_8968 r s)
      (mul_pos hep (pow_pos hN 2))
  rw [hX]
  exact Valuation.map_sub_lt _ hsum h_step_hyp_47216

theorem artin_galois_lt_lem_748 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hN : 0 < N) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (s : Fin 4) (hs : w (a s) < N) (X : F)
    (hX : X = a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8 - a s ^ 8) : w X < N ^ 8 := by
  have h_dvd_hyp_98 : ∀ l, w (a l ^ 8) ≤ N ^ 8 := fun l => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle l) 8
  have hsum : w (a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8) < N ^ 8 := by
    rw [show a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8 = 2 * (a 1 ^ 8 + a 2 ^ 8) by
      linear_combination heq, map_mul]
    calc w 2 * w (a 1 ^ 8 + a 2 ^ 8) ≤ w 2 * N ^ 8 :=
          mul_le_mul_of_nonneg_left (Valuation.map_add_le _ (h_dvd_hyp_98 1) (h_dvd_hyp_98 2)) zero_le
      _ < N ^ 8 := mul_lt_of_lt_one_left (pow_pos hN 8) h2
  rw [hX]
  exact Valuation.map_sub_lt _ hsum
    (by rw [map_pow]; exact pow_lt_pow_left₀ hs zero_le (by norm_num))

theorem artin_galois_eq_lem_8558 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (N tensor_liouville_eq_lem : Γ) (hep : 0 < tensor_liouville_eq_lem)
    (h2 : w 2 < 1) (e : F) (hwe : w e * N ^ 8 = tensor_liouville_eq_lem) (i j k : Fin 4) (hk : w (a k) = N)
    (hU : w (a i ^ 8 + a j ^ 8 + a k ^ 8) < N ^ 8)
    (hT : w (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem) :
    (w (a i ^ 8 + a j ^ 8) = N ^ 8 ∧
      w (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem) ∧
    (w (a j ^ 8 + a i ^ 8) = N ^ 8 ∧
      w (mvpoly_poly_coeff_ne_zero_lem D a j i / (a j * a i) - e * (a j ^ 8 + a i ^ 8)) < tensor_liouville_eq_lem) := by
  have h_le_hyp_2760 : w (a k ^ 8) = N ^ 8 := by rw [map_pow, hk]
  have hij : w (a i ^ 8 + a j ^ 8) = N ^ 8 := by
    rw [show a i ^ 8 + a j ^ 8 = (a i ^ 8 + a j ^ 8 + a k ^ 8) - a k ^ 8 by ring,
      Valuation.map_sub_eq_of_lt_right _ (by rw [h_le_hyp_2760]; exact hU), h_le_hyp_2760]
  have h_step_hyp_2120 : w (2 * (e * (a i ^ 8 + a j ^ 8))) < tensor_liouville_eq_lem := by
    rw [map_mul, map_mul, hij, hwe]; exact mul_lt_of_lt_one_left hep h2
  refine ⟨⟨hij, hT⟩, ⟨by rw [add_comm]; exact hij, ?_⟩⟩
  rw [show mvpoly_poly_coeff_ne_zero_lem D a j i / (a j * a i) - e * (a j ^ 8 + a i ^ 8) =
      -(mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) + -(2 * (e * (a i ^ 8 + a j ^ 8))) by
      rw [artin_galois_eq_lem_9646]; ring]
  exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (by rwa [Valuation.map_neg])

theorem artin_galois_prop_lem_476 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X)
    (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) (hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (h_eq_hyp_2426 : ∀ k, derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (hk : ∃ k, S.polynomial_rings_lt_lem_158 (a k) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4) :
    ∃ e : F, S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have hpos : ∀ x : F, x ≠ 0 → 0 < S.polynomial_rings_lt_lem_158 x := fun x hx =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx)
  have hle : ∀ i, S.polynomial_rings_lt_lem_158 (a i) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a := fun i =>
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (a i)) (Finset.mem_univ i)
  have hN : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 a := lt_of_lt_of_le (hpos _ (hs.ne 0)) (hle 0)
  obtain ⟨s, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := hk
  have htop : ∀ i, i ≠ s → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := fun i hi => by
    have h := h_step_hyp_18170 i s hi
    rcases le_total (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a s)) with h' | h'
    · rw [max_eq_right h'] at h
      exact absurd h (ne_of_lt polynomial_rings_eq_of_mvpoly_poly_lem_560)
    · rwa [max_eq_left h'] at h
  have h_step_hyp_46612 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) := by
    unfold tensor_liouville_eq_lem
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')
  have matrix_linear_eq_lem_8968 : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 := fun i j => by
    rw [h_step_hyp_46612]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have h_step_hyp_4904 : 0 < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 :=
    lt_of_lt_of_le (hpos _ (hs.core_arithmetic_exists_lem_1016 0 1 (by decide))) (matrix_linear_eq_lem_8968 0 1)
  have hep : 0 < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := zero_lt_iff.mpr fun h => by
    rw [h, zero_mul] at h_step_hyp_4904
    exact lt_irrefl _ h_step_hyp_4904
  have h_exists_hyp_178 : (∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2) → False := fun h => by
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
    have h' := h q.1 q.2
    rw [h_step_hyp_46612, hq] at h'
    exact lt_irrefl _ h'
  have hmi : ∀ k, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 a k) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3 := fun k => by
    have h := le_trans (Finset.le_sup (f := mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 a) (Finset.mem_univ k)) hjm
    unfold mvpolyPolySumDef_62 at h
    exact (div_le_iff₀ (pow_pos hN 3)).mp h
  have h_step_hyp_52400 := fun k hk => artin_galois_lt_lem_458 D S.polynomial_rings_lt_lem_158 S.δ0 a k h2 hN hep hk (h_eq_hyp_2426 k)
  fin_cases s
  · have hs0 : S.polynomial_rings_lt_lem_158 (a 0) < norm_le_lem S.polynomial_rings_lt_lem_158 a := polynomial_rings_eq_of_mvpoly_poly_lem_560
    obtain ⟨e, hwe, h_step_hyp_14216, h_le_hyp_10192, h_step_hyp_57958⟩ := artin_galois_prop_lem_706 S.polynomial_rings_lt_lem_158 (norm_le_lem S.polynomial_rings_lt_lem_158 a)
      (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) hN hep h2 (a 0) (a 1) (a 2) (a 3) (mvpoly_poly_coeff_ne_zero_lem D a 1 2)
      (mvpoly_poly_coeff_ne_zero_lem D a 1 3) (mvpoly_poly_coeff_ne_zero_lem D a 2 3) (mvpoly_poly_coeff_ne_zero_lem D a 0 1) (mvpoly_poly_coeff_ne_zero_lem D a 0 2)
      (mvpoly_poly_coeff_ne_zero_lem D a 0 3) (polynomial_rings_eq_lem D S.δ0 a 0) (polynomial_rings_eq_lem D S.δ0 a 1) (polynomial_rings_eq_lem D S.δ0 a 2)
      (polynomial_rings_eq_lem D S.δ0 a 3) hs0 (htop 1 (by decide)) (htop 2 (by decide))
      (htop 3 (by decide)) (matrix_linear_eq_lem_8968 _ _) (matrix_linear_eq_lem_8968 _ _) (matrix_linear_eq_lem_8968 _ _) (matrix_linear_eq_lem_8968 _ _) (matrix_linear_eq_lem_8968 _ _) (matrix_linear_eq_lem_8968 _ _)
      (fun h12 h13 h23 polynomial_rings_eq_lem_774 norm_le_lem_540 hq3 => h_exists_hyp_178 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [artin_galois_eq_lem_9646, Valuation.map_neg]; assumption)
          | (simp [mvpoly_poly_coeff_ne_zero_lem]; exact h_step_hyp_4904))
      (artin_galois_eq_lem_3600 D a 0 1 2)
      (artin_galois_eq_lem_3600 D a 0 1 3)
      (artin_galois_eq_lem_3600 D a 0 2 3) (hmi 0)
      (artin_galois_prop_lem_914 D S.polynomial_rings_lt_lem_158 S.δ0 a 1 _ _ hN hep hle matrix_linear_eq_lem_8968
        (h_step_hyp_52400 1 (htop 1 (by decide))) (by simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170, hs0]))
      (artin_galois_prop_lem_914 D S.polynomial_rings_lt_lem_158 S.δ0 a 2 _ _ hN hep hle matrix_linear_eq_lem_8968
        (h_step_hyp_52400 2 (htop 2 (by decide))) (by simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170, hs0]))
      (by
        have h := h_step_hyp_52400 3 (htop 3 (by decide))
        rw [artin_galois_eq_lem_8878] at h
        convert h using 3
        simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170, mvpoly_poly_coeff_ne_zero_lem]
        try ring)
      (fun h0 h1 h2' => artin_galois_lt_lem_382 S.polynomial_rings_lt_lem_158 (fun k => a k * polynomial_rings_eq_lem D S.δ0 a k) _
        (artin_galois_eq_zero_lem_910 D S.δ0 a) 3 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (artin_galois_prop_lem_1862 D S.polynomial_rings_lt_lem_158 a _ _ hN hep h2 hle matrix_linear_eq_lem_8968 hs.eq 1 0 hs0 _
        (by unfold mvpoly_poly_coeff_ne_zero_lem; ring))
      (by
        have h := artin_galois_prop_lem_1862 D S.polynomial_rings_lt_lem_158 a _ _ hN hep h2 hle matrix_linear_eq_lem_8968 hs.eq 2 0 hs0
          (a 3 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 2 3 - a 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 1 2) (by unfold mvpoly_poly_coeff_ne_zero_lem; ring)
        rw [add_comm]
        refine artin_galois_lt_lem_310 S.polynomial_rings_lt_lem_158 h2 h ?_
        rw [map_mul, map_pow, htop 1 (by decide)]
        exact mul_le_mul' le_rfl (matrix_linear_eq_lem_8968 _ _))
      (artin_galois_lt_lem_748 S.polynomial_rings_lt_lem_158 a _ hN h2 hle hs.eq 0 hs0 _ (by ring))
    have h_eq_hyp_8740 := artin_galois_eq_lem_8558 D S.polynomial_rings_lt_lem_158 a _ _ hep h2 e hwe 1 2 3
      (htop 3 (by decide)) (artin_galois_lt_lem_748 S.polynomial_rings_lt_lem_158 a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) h_step_hyp_14216
    have h_step_hyp_46870 := artin_galois_eq_lem_8558 D S.polynomial_rings_lt_lem_158 a _ _ hep h2 e hwe 1 3 2
      (htop 2 (by decide)) (artin_galois_lt_lem_748 S.polynomial_rings_lt_lem_158 a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) h_le_hyp_10192
    have h_step_hyp_56090 := artin_galois_eq_lem_8558 D S.polynomial_rings_lt_lem_158 a _ _ hep h2 e hwe 2 3 1
      (htop 1 (by decide)) (artin_galois_lt_lem_748 S.polynomial_rings_lt_lem_158 a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) h_step_hyp_57958
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact h_eq_hyp_8740.1
      | exact h_eq_hyp_8740.2
      | exact h_step_hyp_46870.1
      | exact h_step_hyp_46870.2
      | exact h_step_hyp_56090.1
      | exact h_step_hyp_56090.2
  · have hs0 : S.polynomial_rings_lt_lem_158 (a 1) < norm_le_lem S.polynomial_rings_lt_lem_158 a := polynomial_rings_eq_of_mvpoly_poly_lem_560
    obtain ⟨e, hwe, h_step_hyp_14216, h_le_hyp_10192, h_step_hyp_57958⟩ := artin_galois_prop_lem_706 S.polynomial_rings_lt_lem_158 (norm_le_lem S.polynomial_rings_lt_lem_158 a)
      (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) hN hep h2 (a 1) (a 0) (a 3) (a 2) (mvpoly_poly_coeff_ne_zero_lem D a 0 3)
      (mvpoly_poly_coeff_ne_zero_lem D a 0 2) (mvpoly_poly_coeff_ne_zero_lem D a 3 2) (mvpoly_poly_coeff_ne_zero_lem D a 1 0) (mvpoly_poly_coeff_ne_zero_lem D a 1 3)
      (mvpoly_poly_coeff_ne_zero_lem D a 1 2) (polynomial_rings_eq_lem D S.δ0 a 1) (polynomial_rings_eq_lem D S.δ0 a 0) (polynomial_rings_eq_lem D S.δ0 a 3)
      (polynomial_rings_eq_lem D S.δ0 a 2) hs0 (htop 0 (by decide)) (htop 3 (by decide))
      (htop 2 (by decide)) (matrix_linear_eq_lem_8968 _ _) (matrix_linear_eq_lem_8968 _ _) (matrix_linear_eq_lem_8968 _ _) (matrix_linear_eq_lem_8968 _ _) (matrix_linear_eq_lem_8968 _ _) (matrix_linear_eq_lem_8968 _ _)
      (fun h12 h13 h23 polynomial_rings_eq_lem_774 norm_le_lem_540 hq3 => h_exists_hyp_178 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [artin_galois_eq_lem_9646, Valuation.map_neg]; assumption)
          | (simp [mvpoly_poly_coeff_ne_zero_lem]; exact h_step_hyp_4904))
      (artin_galois_eq_lem_3600 D a 1 0 3)
      (artin_galois_eq_lem_3600 D a 1 0 2)
      (artin_galois_eq_lem_3600 D a 1 3 2) (hmi 1)
      (artin_galois_prop_lem_914 D S.polynomial_rings_lt_lem_158 S.δ0 a 0 _ _ hN hep hle matrix_linear_eq_lem_8968
        (h_step_hyp_52400 0 (htop 0 (by decide))) (by simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170, hs0]))
      (artin_galois_prop_lem_914 D S.polynomial_rings_lt_lem_158 S.δ0 a 3 _ _ hN hep hle matrix_linear_eq_lem_8968
        (h_step_hyp_52400 3 (htop 3 (by decide))) (by simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170, hs0]))
      (by
        have h := h_step_hyp_52400 2 (htop 2 (by decide))
        rw [artin_galois_eq_lem_8878] at h
        convert h using 3
        simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170, mvpoly_poly_coeff_ne_zero_lem]
        try ring)
      (fun h0 h1 h2' => artin_galois_lt_lem_382 S.polynomial_rings_lt_lem_158 (fun k => a k * polynomial_rings_eq_lem D S.δ0 a k) _
        (artin_galois_eq_zero_lem_910 D S.δ0 a) 2 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (artin_galois_prop_lem_1862 D S.polynomial_rings_lt_lem_158 a _ _ hN hep h2 hle matrix_linear_eq_lem_8968 hs.eq 0 1 hs0 _
        (by unfold mvpoly_poly_coeff_ne_zero_lem; ring))
      (by
        have h := artin_galois_prop_lem_1862 D S.polynomial_rings_lt_lem_158 a _ _ hN hep h2 hle matrix_linear_eq_lem_8968 hs.eq 3 1 hs0
          (a 2 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 3 2 - a 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 0 3) (by unfold mvpoly_poly_coeff_ne_zero_lem; ring)
        rw [add_comm]
        refine artin_galois_lt_lem_310 S.polynomial_rings_lt_lem_158 h2 h ?_
        rw [map_mul, map_pow, htop 0 (by decide)]
        exact mul_le_mul' le_rfl (matrix_linear_eq_lem_8968 _ _))
      (artin_galois_lt_lem_748 S.polynomial_rings_lt_lem_158 a _ hN h2 hle hs.eq 1 hs0 _ (by ring))
    have h_eq_hyp_8740 := artin_galois_eq_lem_8558 D S.polynomial_rings_lt_lem_158 a _ _ hep h2 e hwe 0 3 2
      (htop 2 (by decide)) (artin_galois_lt_lem_748 S.polynomial_rings_lt_lem_158 a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) h_step_hyp_14216
    have h_step_hyp_46870 := artin_galois_eq_lem_8558 D S.polynomial_rings_lt_lem_158 a _ _ hep h2 e hwe 0 2 3
      (htop 3 (by decide)) (artin_galois_lt_lem_748 S.polynomial_rings_lt_lem_158 a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) h_le_hyp_10192
    have h_step_hyp_56090 := artin_galois_eq_lem_8558 D S.polynomial_rings_lt_lem_158 a _ _ hep h2 e hwe 3 2 0
      (htop 0 (by decide)) (artin_galois_lt_lem_748 S.polynomial_rings_lt_lem_158 a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) h_step_hyp_57958
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact h_eq_hyp_8740.1
      | exact h_eq_hyp_8740.2
      | exact h_step_hyp_46870.1
      | exact h_step_hyp_46870.2
      | exact h_step_hyp_56090.1
      | exact h_step_hyp_56090.2
  · have hs0 : S.polynomial_rings_lt_lem_158 (a 2) < norm_le_lem S.polynomial_rings_lt_lem_158 a := polynomial_rings_eq_of_mvpoly_poly_lem_560
    obtain ⟨e, hwe, h_step_hyp_14216, h_le_hyp_10192, h_step_hyp_57958⟩ := artin_galois_prop_lem_706 S.polynomial_rings_lt_lem_158 (norm_le_lem S.polynomial_rings_lt_lem_158 a)
      (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) hN hep h2 (a 2) (a 0) (a 3) (a 1) (mvpoly_poly_coeff_ne_zero_lem D a 0 3)
      (mvpoly_poly_coeff_ne_zero_lem D a 0 1) (mvpoly_poly_coeff_ne_zero_lem D a 3 1) (mvpoly_poly_coeff_ne_zero_lem D a 2 0) (mvpoly_poly_coeff_ne_zero_lem D a 2 3)
      (mvpoly_poly_coeff_ne_zero_lem D a 2 1) (polynomial_rings_eq_lem D S.δ0 a 2) (polynomial_rings_eq_lem D S.δ0 a 0) (polynomial_rings_eq_lem D S.δ0 a 3)
      (polynomial_rings_eq_lem D S.δ0 a 1) hs0 (htop 0 (by decide)) (htop 3 (by decide))
      (htop 1 (by decide)) (matrix_linear_eq_lem_8968 _ _) (matrix_linear_eq_lem_8968 _ _) (matrix_linear_eq_lem_8968 _ _) (matrix_linear_eq_lem_8968 _ _) (matrix_linear_eq_lem_8968 _ _) (matrix_linear_eq_lem_8968 _ _)
      (fun h12 h13 h23 polynomial_rings_eq_lem_774 norm_le_lem_540 hq3 => h_exists_hyp_178 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [artin_galois_eq_lem_9646, Valuation.map_neg]; assumption)
          | (simp [mvpoly_poly_coeff_ne_zero_lem]; exact h_step_hyp_4904))
      (artin_galois_eq_lem_3600 D a 2 0 3)
      (artin_galois_eq_lem_3600 D a 2 0 1)
      (artin_galois_eq_lem_3600 D a 2 3 1) (hmi 2)
      (artin_galois_prop_lem_914 D S.polynomial_rings_lt_lem_158 S.δ0 a 0 _ _ hN hep hle matrix_linear_eq_lem_8968
        (h_step_hyp_52400 0 (htop 0 (by decide))) (by simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170, hs0]))
      (artin_galois_prop_lem_914 D S.polynomial_rings_lt_lem_158 S.δ0 a 3 _ _ hN hep hle matrix_linear_eq_lem_8968
        (h_step_hyp_52400 3 (htop 3 (by decide))) (by simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170, hs0]))
      (by
        have h := h_step_hyp_52400 1 (htop 1 (by decide))
        rw [artin_galois_eq_lem_8878] at h
        convert h using 3
        simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170, mvpoly_poly_coeff_ne_zero_lem]
        try ring)
      (fun h0 h1 h2' => artin_galois_lt_lem_382 S.polynomial_rings_lt_lem_158 (fun k => a k * polynomial_rings_eq_lem D S.δ0 a k) _
        (artin_galois_eq_zero_lem_910 D S.δ0 a) 1 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (artin_galois_prop_lem_1862 D S.polynomial_rings_lt_lem_158 a _ _ hN hep h2 hle matrix_linear_eq_lem_8968 hs.eq 0 2 hs0 _
        (by unfold mvpoly_poly_coeff_ne_zero_lem; ring))
      (by
        have h := artin_galois_prop_lem_1862 D S.polynomial_rings_lt_lem_158 a _ _ hN hep h2 hle matrix_linear_eq_lem_8968 hs.eq 3 2 hs0
          (a 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 3 1 - a 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 0 3) (by unfold mvpoly_poly_coeff_ne_zero_lem; ring)
        rw [add_comm]
        refine artin_galois_lt_lem_310 S.polynomial_rings_lt_lem_158 h2 h ?_
        rw [map_mul, map_pow, htop 0 (by decide)]
        exact mul_le_mul' le_rfl (matrix_linear_eq_lem_8968 _ _))
      (artin_galois_lt_lem_748 S.polynomial_rings_lt_lem_158 a _ hN h2 hle hs.eq 2 hs0 _ (by ring))
    have h_eq_hyp_8740 := artin_galois_eq_lem_8558 D S.polynomial_rings_lt_lem_158 a _ _ hep h2 e hwe 0 3 1
      (htop 1 (by decide)) (artin_galois_lt_lem_748 S.polynomial_rings_lt_lem_158 a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) h_step_hyp_14216
    have h_step_hyp_46870 := artin_galois_eq_lem_8558 D S.polynomial_rings_lt_lem_158 a _ _ hep h2 e hwe 0 1 3
      (htop 3 (by decide)) (artin_galois_lt_lem_748 S.polynomial_rings_lt_lem_158 a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) h_le_hyp_10192
    have h_step_hyp_56090 := artin_galois_eq_lem_8558 D S.polynomial_rings_lt_lem_158 a _ _ hep h2 e hwe 3 1 0
      (htop 0 (by decide)) (artin_galois_lt_lem_748 S.polynomial_rings_lt_lem_158 a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) h_step_hyp_57958
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact h_eq_hyp_8740.1
      | exact h_eq_hyp_8740.2
      | exact h_step_hyp_46870.1
      | exact h_step_hyp_46870.2
      | exact h_step_hyp_56090.1
      | exact h_step_hyp_56090.2
  · have hs0 : S.polynomial_rings_lt_lem_158 (a 3) < norm_le_lem S.polynomial_rings_lt_lem_158 a := polynomial_rings_eq_of_mvpoly_poly_lem_560
    obtain ⟨e, hwe, h_step_hyp_14216, h_le_hyp_10192, h_step_hyp_57958⟩ := artin_galois_prop_lem_706 S.polynomial_rings_lt_lem_158 (norm_le_lem S.polynomial_rings_lt_lem_158 a)
      (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) hN hep h2 (a 3) (a 1) (a 2) (a 0) (mvpoly_poly_coeff_ne_zero_lem D a 1 2)
      (mvpoly_poly_coeff_ne_zero_lem D a 1 0) (mvpoly_poly_coeff_ne_zero_lem D a 2 0) (mvpoly_poly_coeff_ne_zero_lem D a 3 1) (mvpoly_poly_coeff_ne_zero_lem D a 3 2)
      (mvpoly_poly_coeff_ne_zero_lem D a 3 0) (polynomial_rings_eq_lem D S.δ0 a 3) (polynomial_rings_eq_lem D S.δ0 a 1) (polynomial_rings_eq_lem D S.δ0 a 2)
      (polynomial_rings_eq_lem D S.δ0 a 0) hs0 (htop 1 (by decide)) (htop 2 (by decide))
      (htop 0 (by decide)) (matrix_linear_eq_lem_8968 _ _) (matrix_linear_eq_lem_8968 _ _) (matrix_linear_eq_lem_8968 _ _) (matrix_linear_eq_lem_8968 _ _) (matrix_linear_eq_lem_8968 _ _) (matrix_linear_eq_lem_8968 _ _)
      (fun h12 h13 h23 polynomial_rings_eq_lem_774 norm_le_lem_540 hq3 => h_exists_hyp_178 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [artin_galois_eq_lem_9646, Valuation.map_neg]; assumption)
          | (simp [mvpoly_poly_coeff_ne_zero_lem]; exact h_step_hyp_4904))
      (artin_galois_eq_lem_3600 D a 3 1 2)
      (artin_galois_eq_lem_3600 D a 3 1 0)
      (artin_galois_eq_lem_3600 D a 3 2 0) (hmi 3)
      (artin_galois_prop_lem_914 D S.polynomial_rings_lt_lem_158 S.δ0 a 1 _ _ hN hep hle matrix_linear_eq_lem_8968
        (h_step_hyp_52400 1 (htop 1 (by decide))) (by simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170, hs0]))
      (artin_galois_prop_lem_914 D S.polynomial_rings_lt_lem_158 S.δ0 a 2 _ _ hN hep hle matrix_linear_eq_lem_8968
        (h_step_hyp_52400 2 (htop 2 (by decide))) (by simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170, hs0]))
      (by
        have h := h_step_hyp_52400 0 (htop 0 (by decide))
        rw [artin_galois_eq_lem_8878] at h
        convert h using 3
        simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170, mvpoly_poly_coeff_ne_zero_lem]
        try ring)
      (fun h0 h1 h2' => artin_galois_lt_lem_382 S.polynomial_rings_lt_lem_158 (fun k => a k * polynomial_rings_eq_lem D S.δ0 a k) _
        (artin_galois_eq_zero_lem_910 D S.δ0 a) 0 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (artin_galois_prop_lem_1862 D S.polynomial_rings_lt_lem_158 a _ _ hN hep h2 hle matrix_linear_eq_lem_8968 hs.eq 1 3 hs0 _
        (by unfold mvpoly_poly_coeff_ne_zero_lem; ring))
      (by
        have h := artin_galois_prop_lem_1862 D S.polynomial_rings_lt_lem_158 a _ _ hN hep h2 hle matrix_linear_eq_lem_8968 hs.eq 2 3 hs0
          (a 0 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 2 0 - a 1 ^ 7 * mvpoly_poly_coeff_ne_zero_lem D a 1 2) (by unfold mvpoly_poly_coeff_ne_zero_lem; ring)
        rw [add_comm]
        refine artin_galois_lt_lem_310 S.polynomial_rings_lt_lem_158 h2 h ?_
        rw [map_mul, map_pow, htop 1 (by decide)]
        exact mul_le_mul' le_rfl (matrix_linear_eq_lem_8968 _ _))
      (artin_galois_lt_lem_748 S.polynomial_rings_lt_lem_158 a _ hN h2 hle hs.eq 3 hs0 _ (by ring))
    have h_eq_hyp_8740 := artin_galois_eq_lem_8558 D S.polynomial_rings_lt_lem_158 a _ _ hep h2 e hwe 1 2 0
      (htop 0 (by decide)) (artin_galois_lt_lem_748 S.polynomial_rings_lt_lem_158 a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) h_step_hyp_14216
    have h_step_hyp_46870 := artin_galois_eq_lem_8558 D S.polynomial_rings_lt_lem_158 a _ _ hep h2 e hwe 1 0 2
      (htop 2 (by decide)) (artin_galois_lt_lem_748 S.polynomial_rings_lt_lem_158 a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) h_le_hyp_10192
    have h_step_hyp_56090 := artin_galois_eq_lem_8558 D S.polynomial_rings_lt_lem_158 a _ _ hep h2 e hwe 2 0 1
      (htop 1 (by decide)) (artin_galois_lt_lem_748 S.polynomial_rings_lt_lem_158 a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) h_step_hyp_57958
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact h_eq_hyp_8740.1
      | exact h_eq_hyp_8740.2
      | exact h_step_hyp_46870.1
      | exact h_step_hyp_46870.2
      | exact h_step_hyp_56090.1
      | exact h_step_hyp_56090.2

theorem artin_galois_lt_lem_320 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ < matrixLinearDef_900 γ') :
    γ < γ' := by
  rw [coeff_eq_lem_156 h, coeff_eq_lem_156 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem artin_galois_lt_lem_886 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hgh : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g) < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 h) := by
  have hg0 : S.polynomial_rings_lt_lem_158 g ≠ 0 := by simpa using hg
  have infPlaceFinPlaceDiscrDef : S.polynomial_rings_lt_lem_158 h ≠ 0 := by simpa using hh
  rcases lt_trichotomy (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g)) (matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 h)) with hl | hl | hl
  · exact hl
  · exact absurd (prime_spectrum_fin_place_log_height_ne_zero_lem hg0 infPlaceFinPlaceDiscrDef hl (by rw [S.prop_fld_810, S.prop_fld_810])) (ne_of_lt hgh)
  · exact absurd (artin_galois_lt_lem_320 infPlaceFinPlaceDiscrDef hg0 hl) (not_lt_of_gt hgh)

theorem artin_galois_eq_lem_8226 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) {g g' : F} (h : S.polynomial_rings_lt_lem_158 (g' - g) < S.polynomial_rings_lt_lem_158 g)
    (d : S.Dir) : S.w d g' = S.w d g := by
  by_cases h0 : g' - g = 0
  · rw [sub_eq_zero.mp h0]
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero h
  have hl := artin_galois_lt_lem_886 S h0 hg h
  have hlt : S.w d (g' - g) < S.w d g :=
    artin_galois_lt_lem_320 (by simpa using h0) (by simpa using hg)
      (by rw [S.size, S.size]; exact hl)
  have e : g' = g + (g' - g) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ hlt]

theorem artin_galois_lt_lem_548 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) {g h : F} (hgh : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact not_lt_zero hgh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr (by simpa using hh)
  exact artin_galois_lt_lem_320 (by simpa using hg) (by simpa using hh)
    (by rw [S.size, S.size]; exact artin_galois_lt_lem_886 S hg hh hgh)

theorem artin_galois_lt_lem_84 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have hs : S.polynomial_rings_lt_lem_158 2 < S.polynomial_rings_lt_lem_158 1 := by
    have := S.small
    rw [map_one]
    exact_mod_cast this
  have := artin_galois_lt_lem_548 S hs d
  rwa [map_one] at this


theorem artin_galois_prop_lem_3014 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (e : F)
    (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (i j : Fin 4) (hij : i ≠ j) (hi : S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a) (hj : S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir) : S.w d (e * (a i ^ 8 + a j ^ 8)) = S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) := by
  obtain ⟨hu, hl⟩ := he.2 i j hij hi hj
  refine (artin_galois_eq_lem_8226 S ?_ d).symm
  rw [map_mul, hu, he.1]
  exact hl

theorem artin_galois_le_lem_3062 (h_card_hyp_78 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (ht : Top S a (algebraMap K F z) X) (d : S.Dir) (q : Fin 3 × Bool)
    (hq : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) :
    IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≤ X ^ 2 ∧
      IsCoreArithmeticLePred184 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) ≤ S.w d 2 * X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h := (h_card_hyp_78 K F D (S.w d) (S.δ d) a _ (artin_galois_lt_lem_84 S d) (S.ap d) hz' hs q).2 hq
  rw [← h.1, ← h.2.1]
  exact ⟨ht.1.2.2.2 d, ht.2.2.2 d⟩

theorem artin_galois_eq_lem_4102 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    IsPolynomialRingsIffPred48 (γ * γ') = IsPolynomialRingsIffPred48 γ + IsPolynomialRingsIffPred48 γ' ∧ matrixLinearDef_900 (γ * γ') = matrixLinearDef_900 γ + matrixLinearDef_900 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨by ring, trivial⟩

theorem artin_galois_le_lem_3192 {γ X : Γ} (h : γ ≠ 0) (hX : X ≠ 0) (hl : matrixLinearDef_900 γ = matrixLinearDef_900 X)
    (matrix_linear_eq_lem_1488 : IsPolynomialRingsIffPred48 X = 0) (h0 : 0 ≤ IsPolynomialRingsIffPred48 γ) : γ ≤ X :=
  (val_iff_lem h hX hl).mpr (by omega)

theorem artin_galois_eq_lem_2634 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F}
    (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)

theorem artin_galois_eq_lem_2886 {ι : Type} [Fintype ι] (f g : ι → Γ) (τ : ι ≃ ι)
    (h : ∀ i, f i = g (τ i)) : Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => (h i).symm ▸ Finset.le_sup (f := g) (Finset.mem_univ _)
  · refine Finset.sup_le fun j _ => ?_
    rw [← τ.apply_symm_apply j, ← h]
    exact Finset.le_sup (f := f) (Finset.mem_univ _)

theorem artin_galois_eq_lem_9950 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (c : Fin 4 → K) (hc : ∀ i, w (algebraMap K F (c i)) = 1)
    (hb : ∀ i, b i = algebraMap K F (c i) * a (σ i)) :
    norm_le_lem w b = norm_le_lem w a ∧ tensor_liouville_eq_lem D w b = tensor_liouville_eq_lem D w a := by
  have core_arithmetic_eq_lem_15176 : ∀ i, w (b i) = w (a (σ i)) := fun i => by rw [hb, map_mul, hc, one_mul]
  have hp : ∀ i j, w (mvpoly_poly_coeff_ne_zero_lem D b i j) = w (mvpoly_poly_coeff_ne_zero_lem D a (σ i) (σ j)) := by
    intro i j
    have e : mvpoly_poly_coeff_ne_zero_lem D b i j =
        algebraMap K F (c i) * algebraMap K F (c j) * mvpoly_poly_coeff_ne_zero_lem D a (σ i) (σ j) := by
      simp only [mvpoly_poly_coeff_ne_zero_lem, hb, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul]
      ring
    rw [e, map_mul, map_mul, hc, hc, one_mul, one_mul]
  have hN : norm_le_lem w b = norm_le_lem w a := artin_galois_eq_lem_2886 _ _ σ core_arithmetic_eq_lem_15176
  refine ⟨hN, ?_⟩
  unfold tensor_liouville_eq_lem
  rw [hN, artin_galois_eq_lem_2886 (fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
    (fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) (σ.prodCongr σ) fun q => hp q.1 q.2]

theorem artin_galois_exists_lem_216 {K F : Type} [Field K] [Field F] [Algebra K F] (a : Fin 4 → F)
    (z : K) (q : Fin 3 × Bool) :
    ∃ (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → K), (∀ i, c i = 1 ∨ c i = z) ∧
      ∀ i, complex_analytic_eq_lem_4 a (algebraMap K F z) q i = algebraMap K F (c i) * a (σ i) := by
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s
  · exact ⟨1, fun _ => 1, fun _ => Or.inl rfl, fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]⟩
  · exact ⟨⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨Equiv.swap 1 2, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, Equiv.swap_apply_of_ne_of_ne]⟩
  · exact ⟨⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩, ![1, z, 1, z],
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]⟩
  · exact ⟨⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩, ![1, z, 1, z],
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩

theorem artin_galois_eq_lem_9508 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (q : Fin 3 × Bool) :
    norm_le_lem w (complex_analytic_eq_lem_4 a (algebraMap K F z) q) = norm_le_lem w a ∧ tensor_liouville_eq_lem D w (complex_analytic_eq_lem_4 a (algebraMap K F z) q) = tensor_liouville_eq_lem D w a := by
  obtain ⟨σ, c, hc, hb⟩ := artin_galois_exists_lem_216 a z q
  have hu : w (algebraMap K F z) = 1 :=
    artin_galois_eq_lem_2634 w (by rw [← map_pow, hz, map_neg, map_one])
  refine artin_galois_eq_lem_9950 D w a _ σ c (fun i => ?_) hb
  rcases hc i with h | h <;> rw [h]
  · rw [map_one, map_one]
  · exact hu

theorem artin_galois_le_lem_782 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (a : Fin 4 → F) (i j : Fin 4) :
    S.polynomial_rings_lt_lem_158 (a i ^ 4 * a j ^ 4) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := by
  have hi : S.polynomial_rings_lt_lem_158 (a i) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a :=
    Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (a k)) (Finset.mem_univ i)
  have hj : S.polynomial_rings_lt_lem_158 (a j) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a :=
    Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (a k)) (Finset.mem_univ j)
  rw [map_mul, map_pow, map_pow, show 8 = 4 + 4 from rfl, pow_add]
  exact mul_le_mul' (pow_le_pow_left' hi 4) (pow_le_pow_left' hj 4)

theorem artin_galois_eq_lem_748 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (x y c : F) (hN : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0)
    (hy : S.polynomial_rings_lt_lem_158 y = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8) (hc : S.polynomial_rings_lt_lem_158 c ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8) (hxy : x - y = 2 * c)
    (d : S.Dir) : S.w d x = S.w d y := by
  refine artin_galois_eq_lem_8226 S ?_ d
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  rw [hxy, hy, map_mul]
  calc S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 c ≤ S.polynomial_rings_lt_lem_158 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := mul_le_mul' le_rfl hc
    _ < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := mul_lt_of_lt_one_left hpos h2

theorem artin_galois_eq_lem_3686 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0) (hP : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4) (i j : Fin 4)
    (hij : i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have hy : S.polynomial_rings_lt_lem_158 ((a 0 ^ 4 - a 1 ^ 4) ^ 2) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := by rw [map_pow, hP, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact artin_galois_eq_lem_748 S a _ _ _ hN hy (artin_galois_le_lem_782 S a 0 1) (by ring) d
  · exact artin_galois_eq_lem_748 S a _ _ (a 2 ^ 4 * a 2 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 1 ^ 4)
      hN hy (Valuation.map_add_le _ (Valuation.map_sub_le _ (artin_galois_le_lem_782 S a 2 2)
        (artin_galois_le_lem_782 S a 0 0)) (artin_galois_le_lem_782 S a 0 1))
      (by linear_combination heq) d

theorem artin_galois_eq_lem_10376 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0) (hR : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4) (i j : Fin 4)
    (hij : i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.polynomial_rings_lt_lem_158 ((a 0 ^ 4 - a 2 ^ 4) ^ 2) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := by rw [map_pow, hR, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact artin_galois_eq_lem_748 S a _ _ _ hN hy (artin_galois_le_lem_782 S a 0 2) (by ring) d
  · exact artin_galois_eq_lem_748 S a _ _ (a 1 ^ 4 * a 1 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 2 ^ 4)
      hN hy (Valuation.map_add_le _ (Valuation.map_sub_le _ (artin_galois_le_lem_782 S a 1 1)
        (artin_galois_le_lem_782 S a 0 0)) (artin_galois_le_lem_782 S a 0 2))
      (by linear_combination heq) d

theorem artin_galois_eq_lem_4878 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0) (hQ : S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4) (i j : Fin 4)
    (hij : i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.polynomial_rings_lt_lem_158 ((a 1 ^ 4 - a 2 ^ 4) ^ 2) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := by rw [map_pow, hQ, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact artin_galois_eq_lem_748 S a _ _ _ hN hy (artin_galois_le_lem_782 S a 1 2) (by ring) d
  · exact artin_galois_eq_lem_748 S a _ _ (a 1 ^ 4 * a 2 ^ 4) hN hy (artin_galois_le_lem_782 S a 1 2)
      (by linear_combination heq) d

theorem artin_galois_eq_lem_1550 {F : Type} [Field F] (w : Valuation F Γ)
    (e P R Q L1 L2 ArtinGaloisNs1838 PolynomialRingsNs994 PolynomialRingsNs2000 PolynomialRingsNs1746 : F) (h1 : w (e * PolynomialRingsNs994) = w L1) (h2 : w (e * PolynomialRingsNs2000) = w L2)
    (h3 : w (e * PolynomialRingsNs1746) = w ArtinGaloisNs1838) (val_fld_4958 : w PolynomialRingsNs994 = w P ^ 2) (polynomial_rings_le_lem_644 : w PolynomialRingsNs2000 = w R ^ 2)
    (h_lt_hyp_20 : w PolynomialRingsNs1746 = w Q ^ 2) :
    w (e ^ 2 * P ^ 2 * R * Q) ^ 2 = w L1 ^ 2 * w L2 * w ArtinGaloisNs1838 ∧
      w (e ^ 2 * P * R ^ 2 * Q) ^ 2 = w L1 * w L2 ^ 2 * w ArtinGaloisNs1838 := by
  rw [← h1, ← h2, ← h3]
  simp only [map_mul, val_fld_4958, polynomial_rings_le_lem_644, h_lt_hyp_20, pow_succ, pow_zero, one_mul]
  constructor <;> ac_rfl

theorem artin_galois_prop_lem_1274 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hN : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0) (X : Γ)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir) (i j k l m n : Fin 4) (hij : i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3)
    (artin_galois_exists_lem_838 : k = 0 ∧ l = 2 ∨ k = 1 ∧ l = 3) (hmn : m = 1 ∧ n = 2 ∨ m = 0 ∧ n = 3)
    (hi : S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a) (hj : S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hk : S.polynomial_rings_lt_lem_158 (a k) = norm_le_lem S.polynomial_rings_lt_lem_158 a) (hl : S.polynomial_rings_lt_lem_158 (a l) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hm : S.polynomial_rings_lt_lem_158 (a m) = norm_le_lem S.polynomial_rings_lt_lem_158 a) (hn : S.polynomial_rings_lt_lem_158 (a n) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hG : S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) ^ 2 * S.w d (mvpoly_poly_coeff_ne_zero_lem D a k l / (a k * a l)) *
      S.w d (mvpoly_poly_coeff_ne_zero_lem D a m n / (a m * a n)) ≤ X ^ 2)
    (hG' : S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) * S.w d (mvpoly_poly_coeff_ne_zero_lem D a k l / (a k * a l)) ^ 2 *
      S.w d (mvpoly_poly_coeff_ne_zero_lem D a m n / (a m * a n)) ≤ X ^ 2) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have h_ne_hyp_138 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_ne_hyp_34 : k ≠ l := by rcases artin_galois_exists_lem_838 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_ne_hyp_440 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨s1, s2⟩ := artin_galois_eq_lem_1550 (S.w d) e _ _ _ _ _ _ _ _ _
    (artin_galois_prop_lem_3014 S a e he i j h_ne_hyp_138 hi hj d)
    (artin_galois_prop_lem_3014 S a e he k l h_ne_hyp_34 hk hl d)
    (artin_galois_prop_lem_3014 S a e he m n h_ne_hyp_440 hm hn d)
    (artin_galois_eq_lem_3686 S a heq hN h1.1 i j hij d)
    (artin_galois_eq_lem_10376 S a heq hN h1.2.1 k l artin_galois_exists_lem_838 d)
    (artin_galois_eq_lem_4878 S a heq hN h1.2.2 m n hmn d)
  exact ⟨(pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (s1 ▸ hG),
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (s2 ▸ hG')⟩

theorem artin_galois_exists_lem_212 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (w (a i)) (w (a j)) = norm_le_lem w a) :
    (∃ i j : Fin 4, (i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3) ∧ w (a i) = norm_le_lem w a ∧ w (a j) = norm_le_lem w a) ∧
    (∃ i j : Fin 4, (i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3) ∧ w (a i) = norm_le_lem w a ∧ w (a j) = norm_le_lem w a) ∧
    (∃ i j : Fin 4, (i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 3) ∧ w (a i) = norm_le_lem w a ∧ w (a j) = norm_le_lem w a) := by
  have t : ∀ i j : Fin 4, i ≠ j → w (a i) = norm_le_lem w a ∨ w (a j) = norm_le_lem w a := fun i j h => by
    rcases max_choice (w (a i)) (w (a j)) with e | e <;> rw [h_step_hyp_18170 i j h] at e
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  have h_step_hyp_33304 := t 0 1 (by decide)
  have h_step_hyp_36766 := t 0 2 (by decide)
  have h_step_hyp_60774 := t 0 3 (by decide)
  have h_step_hyp_5238 := t 1 2 (by decide)
  have h_step_hyp_7428 := t 1 3 (by decide)
  have h_step_hyp_38412 := t 2 3 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · by_cases h0 : w (a 0) = norm_le_lem w a
    · by_cases h1 : w (a 1) = norm_le_lem w a
      · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩, h0, h1⟩
      · exact ⟨2, 3, Or.inr ⟨rfl, rfl⟩, h_step_hyp_5238.resolve_left h1, h_step_hyp_7428.resolve_left h1⟩
    · exact ⟨2, 3, Or.inr ⟨rfl, rfl⟩, h_step_hyp_36766.resolve_left h0, h_step_hyp_60774.resolve_left h0⟩
  · by_cases h0 : w (a 0) = norm_le_lem w a
    · by_cases h2 : w (a 2) = norm_le_lem w a
      · exact ⟨0, 2, Or.inl ⟨rfl, rfl⟩, h0, h2⟩
      · exact ⟨1, 3, Or.inr ⟨rfl, rfl⟩, h_step_hyp_5238.resolve_right h2, h_step_hyp_38412.resolve_left h2⟩
    · exact ⟨1, 3, Or.inr ⟨rfl, rfl⟩, h_step_hyp_33304.resolve_left h0, h_step_hyp_60774.resolve_left h0⟩
  · by_cases h1 : w (a 1) = norm_le_lem w a
    · by_cases h2 : w (a 2) = norm_le_lem w a
      · exact ⟨1, 2, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
      · exact ⟨0, 3, Or.inr ⟨rfl, rfl⟩, h_step_hyp_36766.resolve_right h2, h_step_hyp_38412.resolve_left h2⟩
    · exact ⟨0, 3, Or.inr ⟨rfl, rfl⟩, h_step_hyp_33304.resolve_right h1, h_step_hyp_7428.resolve_left h1⟩

namespace ArtinGaloisNs2292

theorem artin_galois_le_lem_940 {N m S p q ε X : Γ} (hN : N ≠ 0) (hm : m ≠ 0) (hp : p ≠ 0)
    (h_dvd_hyp_62 : p ≤ N ^ 4) (hε : ε * N ^ 8 * m * N ≤ S) (hq : q < p ^ 2 / N ^ 8)
    (IsConvexMeasureExistsPred82 : (S / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 / ((m / N) ^ 4 * max (p ^ 2 / N ^ 8) q) ≤ X ^ 2) :
    ε ^ 2 * p ^ 2 * N ^ 4 * N ^ 4 ≤ X ∧ ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4 ≤ X := by
  rw [max_eq_left hq.le] at IsConvexMeasureExistsPred82
  have h2 : (ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4) ^ 2 ≤ X ^ 2 := by
    calc (ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4) ^ 2
        = ((ε * N ^ 8 * m * N) / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 /
          ((m / N) ^ 4 * (p ^ 2 / N ^ 8)) := by field_simp
      _ ≤ (S / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 / ((m / N) ^ 4 * (p ^ 2 / N ^ 8)) := by
        gcongr
        all_goals exact zero_le
      _ ≤ X ^ 2 := IsConvexMeasureExistsPred82
  have h3 := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h2
  refine ⟨le_trans ?_ h3, h3⟩
  have h4 : p ^ 2 * N ^ 4 ≤ p * (N ^ 4) ^ 2 := by
    rw [sq, sq, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' h_dvd_hyp_62 le_rfl)
  calc ε ^ 2 * p ^ 2 * N ^ 4 * N ^ 4 = ε ^ 2 * (p ^ 2 * N ^ 4) * N ^ 4 := by
        rw [mul_assoc (ε ^ 2)]
    _ ≤ ε ^ 2 * (p * (N ^ 4) ^ 2) * N ^ 4 := by gcongr
    _ = ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4 := by simp only [mul_assoc]

theorem artin_galois_exists_lem_534 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    ∃ k, norm_le_lem w a = w (a k) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (a i)
  exact ⟨k, hk⟩

theorem artin_galois_ne_zero_lem_736 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) : norm_le_lem w a ≠ 0 := by
  intro h0
  have h := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ (0 : Fin 4))
  have h' : w (a 0) = 0 := le_antisymm (le_of_le_of_eq h h0) zero_le
  exact ha ((Valuation.zero_iff w).mp h')

theorem artin_galois_eq_lem_6844 {F : Type} [Field F] (w : Valuation F Γ) (x y u v : F) (N : Γ)
    (hex : w x = N ∨ w y = N ∨ w u = N ∨ w v = N) (hu : w u ≤ N) (core_arithmetic_eq_lem_15176 : w v ≤ N)
    (hx : w x < N) (hy : w y < N) (heq : u ^ 8 - v ^ 8 = x ^ 8 - y ^ 8) :
    w u = N ∧ w v = N := by
  have hs : w (u ^ 8 - v ^ 8) < N ^ 8 := by
    rw [heq]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
  have hN : w u = N ∨ w v = N := by
    rcases hex with h | h | h | h
    · exact absurd h (ne_of_lt hx)
    · exact absurd h (ne_of_lt hy)
    · exact Or.inl h
    · exact Or.inr h
  rcases hN with h | h
  · refine ⟨h, ?_⟩
    by_contra coeff_ne_zero_of_val_lem
    have hlt : w (v ^ 8) < w (u ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne core_arithmetic_eq_lem_15176 coeff_ne_zero_of_val_lem) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, h] at hs
    exact lt_irrefl _ hs
  · refine ⟨?_, h⟩
    by_contra coeff_ne_zero_of_val_lem
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu coeff_ne_zero_of_val_lem) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, h] at hs
    exact lt_irrefl _ hs

theorem artin_galois_exists_lem_964 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (i j : Fin 4) (MatrixLinearNs996 : Γ)
    (hmax : max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = MatrixLinearNs996) (d : S.Dir) :
    ∃ c, (c = i ∨ c = j) ∧ S.polynomial_rings_lt_lem_158 (a c) = MatrixLinearNs996 ∧
      S.w d (a c) = max (S.w d (a i)) (S.w d (a j)) := by
  rcases lt_trichotomy (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) with h | h | h
  · have hd := artin_galois_lt_lem_548 S h d
    exact ⟨j, Or.inr rfl, by rw [← hmax, max_eq_right h.le], (max_eq_right hd.le).symm⟩
  · have hi : S.polynomial_rings_lt_lem_158 (a i) = MatrixLinearNs996 := by rw [← hmax, h, max_self]
    rcases le_total (S.w d (a i)) (S.w         d (a j)) with hd | hd
    · exact ⟨j, Or.inr rfl, by rw [←           h]; exact hi, (max_eq_right hd).symm⟩
    · exact ⟨i, Or.inl rfl, hi, (max_eq_left   hd).symm⟩
  · have hd := artin_galois_lt_lem_548 S h d
    exact ⟨i, Or.inl rfl, by rw [← hmax, max_eq_left h.le], (max_eq_left hd.le).symm⟩

theorem artin_galois_eq_lem_2240 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (t : Fin 4) (d : S.Dir)
    (ht : S.w d (a t) = norm_le_lem (S.w d) a) : S.polynomial_rings_lt_lem_158 (a t) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
  obtain ⟨k, hk⟩ := artin_galois_exists_lem_534 S.polynomial_rings_lt_lem_158 a
  refine le_antisymm (Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (a i)) (Finset.mem_univ t)) ?_
  rw [hk]
  by_contra h
  have hd := artin_galois_lt_lem_548 S (not_le.mp h) d
  rw [ht] at hd
  exact absurd (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ k)) (not_le.mpr hd)

theorem artin_galois_eq_lem_9336 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (hN : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0)
    (hP : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 1 ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have hy : S.polynomial_rings_lt_lem_158 ((a 0 ^ 4 - a 1 ^ 4) ^ 2) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := by rw [map_pow, hP, ← pow_mul]
  have h1 : S.polynomial_rings_lt_lem_158 (a 1) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a :=
    Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (a k)) (Finset.mem_univ 1)
  have hc : S.polynomial_rings_lt_lem_158 (a 1 ^ 4 * (a 0 ^ 4 - a 1 ^ 4)) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := by
    rw [map_mul, map_pow, hP, show 8 = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' h1 4) le_rfl
  rw [← map_pow]
  exact artin_galois_eq_lem_748 S a _ _ _ hN hy hc (by ring) d

theorem artin_galois_lt_lem_450 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (hN : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0)
    (hP : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4) (c : Fin 4) (d : S.Dir) :
    S.w d 4 * S.w d (a c) ^ 8 < S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hc : S.polynomial_rings_lt_lem_158 (a c) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a :=
    Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (a k)) (Finset.mem_univ c)
  have hpos : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h0 : S.polynomial_rings_lt_lem_158 (4 * a c ^ 8) < S.polynomial_rings_lt_lem_158 ((a 0 ^ 4 - a 1 ^ 4) ^ 2) := by
    rw [map_pow, hP, ← pow_mul, map_mul, map_pow, show (4 : F) = 2 * 2 by norm_num, map_mul]
    calc S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (a c) ^ 8 ≤ S.polynomial_rings_lt_lem_158 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 :=
          mul_le_mul' ((mul_le_mul' le_rfl h2.le).trans_eq (mul_one _)) (pow_le_pow_left' hc 8)
      _ < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := mul_lt_of_lt_one_left hpos h2
  have hd := artin_galois_lt_lem_548 S h0 d
  rwa [map_mul, map_pow, map_pow] at hd

theorem artin_galois_prop_lem_778 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (e : F) (X : Γ) (i j : Fin 4)
    (hN : norm_le_lem w a ≠ 0) (h_le_hyp_5800 : norm_le_lem w b = norm_le_lem w a) (h_step_hyp_34320 : tensor_liouville_eq_lem D w b = tensor_liouville_eq_lem D w a)
    (hbe : w (artinGaloisDef_44 b) = w (a 0 ^ 4 - a 1 ^ 4) ^ 2) (hm0 : max (w (b 0)) (w (b 1)) ≠ 0)
    (hc : max (w (b 0)) (w (b 1)) * norm_le_lem w a = w (a i) * w (a j))
    (hai : a i ≠ 0) (haj : a j ≠ 0)
    (hL : w (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) = w e * norm_le_lem w a ^ 8)
    (hR : w (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem w a ^ 4) (hR' : w (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem w a ^ 4)
    (hP : a 0 ^ 4 - a 1 ^ 4 ≠ 0)
    (hq : w 4 * max (w (b 0)) (w (b 1)) ^ 8 < w (a 0 ^ 4 - a 1 ^ 4) ^ 2)
    (IsConvexMeasureExistsPred82 : coreArithmeticDef D w b ≤ X ^ 2) :
    w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hp : w (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by simpa using hP
  have h_dvd_hyp_62 : w (a 0 ^ 4 - a 1 ^ 4) ≤ norm_le_lem w a ^ 4 := by
    have h0 : w (a 0) ≤ norm_le_lem w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0)
    have h1 : w (a 1) ≤ norm_le_lem w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 1)
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_pow]; exact pow_le_pow_left' h0 4
    · rw [map_pow]; exact pow_le_pow_left' h1 4
  have hij : w (mvpoly_poly_coeff_ne_zero_lem D a i j) = w e * norm_le_lem w a ^ 8 * (w (a i) * w (a j)) := by
    rw [map_div₀, map_mul, div_eq_iff (mul_ne_zero (by simpa using hai) (by simpa using haj))]
      at hL
    exact hL
  have hε : w e * norm_le_lem w a ^ 8 * max (w (b 0)) (w (b 1)) * norm_le_lem w a ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) := by
    rw [mul_assoc _ (max _ _), hc, ← hij]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hq' : w 4 * (max (w (b 0)) (w (b 1)) / norm_le_lem w a) ^ 8 <
      w (a 0 ^ 4 - a 1 ^ 4) ^ 2 / norm_le_lem w a ^ 8 := by
    rw [div_pow, ← mul_div_assoc]
    exact div_lt_div_of_pos_right hq (zero_lt_iff.mpr (pow_ne_zero _ hN))
  unfold coreArithmeticDef absDef IsCoreArithmeticEqPred at IsConvexMeasureExistsPred82
  rw [h_step_hyp_34320, h_le_hyp_5800, hbe] at IsConvexMeasureExistsPred82
  have h := artin_galois_le_lem_940 hN hm0 hp h_dvd_hyp_62 hε hq' IsConvexMeasureExistsPred82
  simp only [map_mul, map_pow, hR, hR']
  exact h

theorem artin_galois_prop_lem_2176 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X)
    (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) (hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (h_eq_hyp_2426 : ∀ k, derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir)
    (s : Bool)
    (hr : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)))
    (hc : IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)) < 1)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (h_step_hyp_50910 : IsCoreArithmeticLePred184 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨h_le_hyp_5800, h_step_hyp_34320⟩ := artin_galois_eq_lem_9508 D (S.w d) a z hz (0, s)
  have hN := artin_galois_ne_zero_lem_736 (S.w d) a (hs.ne 0)
  have val_fld_4070 := artin_galois_ne_zero_lem_736 S.polynomial_rings_lt_lem_158 a (hs.ne 0)
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
    intro h
    have h' := h1.1
    rw [h, map_zero] at h'
    exact pow_ne_zero 4 val_fld_4070 h'.symm
  have hpos : coreArithmeticDef D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)) ≤ X ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) IsConvexMeasureExistsPred82
  have hem : max (S.w d (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s) 0))
      (S.w d (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s) 1)) < norm_le_lem (S.w d) a := by
    unfold IsCoreArithmeticEqPred at hc
    rw [h_le_hyp_5800, div_lt_one₀ (zero_lt_iff.mpr hN)] at hc
    exact hc
  have h_le_hyp_4588 := artin_galois_eq_lem_9336 S a val_fld_4070 h1.1 d
  have hle : ∀ i, S.w d (a i) ≤ norm_le_lem (S.w d) a := fun i =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ i)
  have hw0 : ∀ i, S.w d (a i) ≠ 0 := fun i => by simpa using hs.ne i
  obtain ⟨k, hk⟩ := artin_galois_exists_lem_534 (S.w d) a
  have h_le_hyp_14932 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  cases s
  · have hb : complex_analytic_eq_lem_4 a (algebraMap K F z) (0, false) = a := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
    rw [hb] at hem hpos h_le_hyp_5800 h_step_hyp_34320
    have hx : S.w d (a 0) < norm_le_lem (S.w d) a := (le_max_left _ _).trans_lt hem
    have hy : S.w d (a 1) < norm_le_lem (S.w d) a := (le_max_right _ _).trans_lt hem
    have hex : S.w d (a 0) = norm_le_lem (S.w d) a ∨ S.w d (a 1) = norm_le_lem (S.w d) a ∨
        S.w d (a 2) = norm_le_lem (S.w d) a ∨ S.w d (a 3) = norm_le_lem (S.w d) a := by
      rcases h_le_hyp_14932 with rfl | rfl | rfl | rfl
      · exact Or.inl hk.symm
      · exact Or.inr (Or.inl hk.symm)
      · exact Or.inr (Or.inr (Or.inl hk.symm))
      · exact Or.inr (Or.inr (Or.inr hk.symm))
    obtain ⟨h2, -⟩ := artin_galois_eq_lem_6844 (S.w d) (a 0)                      (a 1) (a 2) (a 3) _ hex (hle 2)
      (hle 3) hx hy (by linear_combination (-1 : F) * hs.eq)
    have h_step_hyp_60864 := artin_galois_eq_lem_2240 S a 2 d h2
    obtain ⟨c, h_ne_zero_hyp_1004, hc0, hcd⟩ := artin_galois_exists_lem_964                     S a 0 1 _ (h_step_hyp_18170 0 1 (by decide)) d
    have hR : S.w d (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2]; exact pow_lt_pow_left₀ hx     zero_le (by norm_num)), map_pow, h2]
    have hR' : S.w d (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2]; exact pow_lt_pow_left₀ hy     zero_le (by norm_num)), map_pow, h2]
    have norm_le_lem_26 : c ≠ 2 := by rcases h_ne_zero_hyp_1004 with rfl | rfl <;> decide
    have hL : S.w d (mvpoly_poly_coeff_ne_zero_lem D a c 2 / (a c * a 2)) = S.w d e * norm_le_lem (S.w d) a ^ 8 := by
      rw [← artin_galois_prop_lem_3014 S a e he c 2 norm_le_lem_26 hc0 h_step_hyp_60864 d,          map_mul]
      rcases h_ne_zero_hyp_1004 with rfl | rfl
      · rw [artin_galois_eq_lem_10376 S a hs.eq val_fld_4070 h1.2.1 0 2 (Or.inl         ⟨rfl, rfl⟩) d, hR, ← pow_mul]
      · rw [artin_galois_eq_lem_4878 S a hs.eq val_fld_4070 h1.2.2 1 2 (Or.inl         ⟨rfl, rfl⟩) d, hR', ← pow_mul]
    refine artin_galois_prop_lem_778 D (S.w d) a a e X c 2 hN                      h_le_hyp_5800 h_step_hyp_34320 h_le_hyp_4588
      (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw0 0)) (le_max_left _ _)))
      (by rw [← hcd, h2]) (hs.ne c) (hs.ne 2) hL hR hR' hP0
      (by rw [← hcd]; exact artin_galois_lt_lem_450 S a val_fld_4070                  h1.1 c d) hpos
  · have hb : complex_analytic_eq_lem_4 a (algebraMap K F z) (0, true) = core_arithmetic_prop_lem_170 a := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
    have polynomial_rings_eq_lem_496 : core_arithmetic_prop_lem_170 a 0 = a 2 := rfl
    have hb1 : core_arithmetic_prop_lem_170 a 1 = a 3 := rfl
    rw [hb] at hem hpos h_le_hyp_5800 h_step_hyp_34320
    rw [polynomial_rings_eq_lem_496, hb1] at hem
    have hx : S.w d (a 2) < norm_le_lem (S.w d) a := (le_max_left _ _).trans_lt hem
    have hy : S.w d (a 3) < norm_le_lem (S.w d) a := (le_max_right _ _).trans_lt hem
    have hex : S.w d (a 2) = norm_le_lem (S.w d) a ∨ S.w d (a 3) = norm_le_lem (S.w d) a ∨
        S.w d (a 0) = norm_le_lem (S.w d) a ∨ S.w d (a 1) = norm_le_lem (S.w d) a := by
      rcases h_le_hyp_14932 with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl hk.symm))
      · exact Or.inr (Or.inr (Or.inr hk.symm))
      · exact Or.inl hk.symm
      · exact Or.inr (Or.inl hk.symm)
    obtain ⟨h0, h_eq_hyp_8490⟩ := artin_galois_eq_lem_6844 (S.w d) (a 2) (a                    3) (a 0) (a 1) _ hex (hle 0)
      (hle 1) hx hy (by linear_combination hs.eq)
    have h_step_hyp_32024 := artin_galois_eq_lem_2240 S a 0 d h0
    obtain ⟨c, h_ne_zero_hyp_1004, hc0, hcd⟩ := artin_galois_exists_lem_964 S a 2                      3 _ (h_step_hyp_18170 2 3 (by decide)) d
    have hR : S.w d (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow, h0]; exact pow_lt_pow_left₀ hx zero_le    (by norm_num)), map_pow, h0]
    have hR' : S.w d (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow, h_eq_hyp_8490]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)), map_pow,
        h_eq_hyp_8490]
    have norm_le_lem_26 : (0 : Fin 4) ≠ c := by rcases h_ne_zero_hyp_1004 with rfl | rfl <;> decide
    have hL : S.w d (mvpoly_poly_coeff_ne_zero_lem D a 0 c / (a 0 * a c)) = S.w d e * norm_le_lem (S.w d) a ^ 8 := by
      rw [← artin_galois_prop_lem_3014 S a e he 0 c norm_le_lem_26 h_step_hyp_32024 hc0 d, map_mul]
      rcases h_ne_zero_hyp_1004 with rfl | rfl
      · rw [artin_galois_eq_lem_10376 S a hs.eq val_fld_4070 h1.2.1 0 2 (Or.inl                ⟨rfl, rfl⟩) d, hR, ← pow_mul]
      · rw [artin_galois_eq_lem_4878 S a hs.eq val_fld_4070 h1.2.2 0 3 (Or.inr                ⟨rfl, rfl⟩) d, hR', ← pow_mul]
    have hbe : artinGaloisDef_44 (core_arithmetic_prop_lem_170 a) = a 0 ^ 8 - a 1 ^ 8 := by
      unfold artinGaloisDef_44
      rw [polynomial_rings_eq_lem_496, hb1]
      linear_combination (-1 : F) * hs.eq
    refine artin_galois_prop_lem_778 D (S.w d) a (core_arithmetic_prop_lem_170 a) e X 0                        c hN h_le_hyp_5800 h_step_hyp_34320
      (by rw [hbe]; exact h_le_hyp_4588)
      (by rw [polynomial_rings_eq_lem_496]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw0 2)) (le_max_left _ _)))
      (by rw [polynomial_rings_eq_lem_496, hb1, ← hcd, h0, mul_comm]) (hs.ne 0) (hs.ne c)   hL hR hR' hP0
      (by rw [polynomial_rings_eq_lem_496, hb1, ← hcd]; exact artin_galois_lt_lem_450 S a                   val_fld_4070 h1.1 c d) hpos

theorem artin_galois_le_lem_1294 (ε N m r p q tensor_liouville_eq_lem h_step_hyp_57514 complexAnalyticDef_66 X : Γ) (hN : N ≠ 0) (hm : m ≠ 0)
    (hr : r ≠ 0) (hep : ε * N ^ 8 * m * N ≤ tensor_liouville_eq_lem * N ^ 2) (hnb : h_step_hyp_57514 * N ^ 8 = r ^ 2)
    (h4 : complexAnalyticDef_66 * m ^ 8 ≤ r ^ 2)
    (IsConvexMeasureExistsPred82 : tensor_liouville_eq_lem ^ 4 * h_step_hyp_57514 ^ 2 / ((m / N) ^ 4 * max h_step_hyp_57514 (complexAnalyticDef_66 * (m / N) ^ 8)) ≤ X ^ 2)
    (hp : p ≤ N ^ 4) (hq : q ≤ N ^ 4) (h_step_hyp_51420 : r ≤ N ^ 4) :
    ε ^ 2 * p ^ 2 * r * q ≤ X ∧ ε ^ 2 * p * r ^ 2 * q ≤ X := by
  have h_le_hyp_6158 : (0 : Γ) < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_ne_zero_hyp_1982 : h_step_hyp_57514 ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hnb
    exact hr ((pow_eq_zero_iff two_ne_zero).mp hnb.symm)
  have h_step_hyp_62116 : max h_step_hyp_57514 (complexAnalyticDef_66 * (m / N) ^ 8) = h_step_hyp_57514 := by
    refine max_eq_left ?_
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ h_le_hyp_6158, hnb]
    exact h4
  rw [h_step_hyp_62116] at IsConvexMeasureExistsPred82
  have ht : m / N ≠ 0 := div_ne_zero hm hN
  have h_val_hyp_120 : ε * N ^ 8 * (m / N) ≤ tensor_liouville_eq_lem := by
    have hN2 : (0 : Γ) < N ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
    rw [← mul_le_mul_iff_left₀ hN2]
    calc ε * N ^ 8 * (m / N) * N ^ 2 = ε * N ^ 8 * (m / N * N) * N := by
          rw [pow_two]; ac_rfl
      _ = ε * N ^ 8 * m * N := by rw [div_mul_cancel₀ _ hN]
      _ ≤ tensor_liouville_eq_lem * N ^ 2 := hep
  generalize m / N = t at IsConvexMeasureExistsPred82 h_val_hyp_120 ht
  have hden : (0 : Γ) < t ^ 4 * h_step_hyp_57514 := zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ ht) h_ne_zero_hyp_1982)
  have hG : (ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ IsConvexMeasureExistsPred82
    rw [le_div_iff₀ hden]
    calc (ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4) ^ 2 * (t ^ 4 * h_step_hyp_57514)
        = ε ^ 4 * N ^ 24 * t ^ 4 * h_step_hyp_57514 * r ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = (ε * N ^ 8 * t) ^ 4 * h_step_hyp_57514 ^ 2 := by
          rw [← hnb]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ tensor_liouville_eq_lem ^ 4 * h_step_hyp_57514 ^ 2 := mul_le_mul' (pow_le_pow_left₀ zero_le h_val_hyp_120 4) le_rfl
  have hG' := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hG
  constructor
  · refine le_trans ?_ hG'
    calc ε ^ 2 * p ^ 2 * r * q ≤ ε ^ 2 * (N ^ 4) ^ 2 * r * N ^ 4 :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hp 2)) le_rfl) hq
      _ = ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4 := by rw [pow_two (N ^ 4)]; ac_rfl
  · refine le_trans ?_ hG'
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hp)
      (by rw [pow_two]; exact mul_le_mul' le_rfl h_step_hyp_51420)) hq

theorem artin_galois_prop_lem_106 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a) (d : S.Dir)
    (k l u v : Fin 4) (hku : k ≠ u) (hkv : k ≠ v) (hlu : l ≠ u) (hlv : l ≠ v) (artin_galois_exists_lem_838 : k ≠ l)
    (huv : u ≠ v) (core_arithmetic_eq_lem_7230 : ∀ t, t = k ∨ t = l ∨ t = u ∨ t = v)
    (heq : a k ^ 8 - a l ^ 8 = a u ^ 8 - a v ^ 8)
    (hc : max (S.w d (a k)) (S.w d (a l)) < norm_le_lem (S.w d) a) :
    ∃ i j, i ≠ j ∧ S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a ∧ S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a ∧
      S.w d (a j) = norm_le_lem (S.w d) a ∧ S.w d (a i) < norm_le_lem (S.w d) a ∧
      max (S.w d (a k)) (S.w d (a l)) = S.w d (a i) := by
  have hle : ∀ t, S.w d (a t) ≤ norm_le_lem (S.w d) a := fun t =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ t)
  have h_le_hyp_10054 : ∀ t, S.polynomial_rings_lt_lem_158 (a t) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a := fun t =>
    Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (a k)) (Finset.mem_univ t)
  have hk : S.w d (a k) < norm_le_lem (S.w d) a := lt_of_le_of_lt (le_max_left _ _) hc
  have hl : S.w d (a l) < norm_le_lem (S.w d) a := lt_of_le_of_lt (le_max_right _ _) hc
  have h_dvd_hyp_98 : ∀ t, S.w d (a t) < norm_le_lem (S.w d) a → S.w d (a t ^ 8) < norm_le_lem (S.w d) a ^ 8 :=
    fun t h => by rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have hK : S.w d (a u ^ 8 - a v ^ 8) < norm_le_lem (S.w d) a ^ 8 :=
    heq ▸ lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (h_dvd_hyp_98 k hk) (h_dvd_hyp_98 l hl))
  have hK' : S.w d (a v ^ 8 - a u ^ 8) < norm_le_lem (S.w d) a ^ 8 := by
    rw [Valuation.map_sub_swap]; exact hK
  have key : ∀ x y, S.w d (a x ^ 8 - a y ^ 8) < norm_le_lem (S.w d) a ^ 8 →
      S.w d (a x) = norm_le_lem (S.w d) a → S.w d (a y) = norm_le_lem (S.w d) a := fun x y hxy hx => by
    by_contra hy
    have hy' := h_dvd_hyp_98 y (lt_of_le_of_ne (hle y) hy)
    have e := Valuation.map_sub_eq_of_lt_left (S.w d)
      (show S.w d (a y ^ 8) < S.w d (a x ^ 8) by rw [map_pow (S.w d) (a x), hx]; exact hy')
    rw [e, map_pow, hx] at hxy
    exact lt_irrefl _ hxy
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w d (a i))
  have ht' : norm_le_lem (S.w d) a = S.w d (a t) := ht
  have htop : S.w d (a u) = norm_le_lem (S.w d) a ∧ S.w d (a v) = norm_le_lem (S.w d) a := by
    rcases core_arithmetic_eq_lem_7230 t with rfl | rfl | rfl | rfl
    · exact absurd ht'.symm (ne_of_lt hk)
    · exact absurd ht'.symm (ne_of_lt hl)
    · exact ⟨ht'.symm, key _ v hK ht'.symm⟩
    · exact ⟨key _ u hK' ht'.symm, ht'.symm⟩
  have top : ∀ x y, x ≠ y → S.w d (a y) ≤ S.w d (a x) → S.polynomial_rings_lt_lem_158 (a x) = norm_le_lem S.polynomial_rings_lt_lem_158 a :=
    fun x y hxy h => by
    by_contra hx
    have hlt : S.polynomial_rings_lt_lem_158 (a x) < norm_le_lem S.polynomial_rings_lt_lem_158 a := lt_of_le_of_ne (h_le_hyp_10054 x) hx
    have hy : S.polynomial_rings_lt_lem_158 (a y) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
      rcases max_choice (S.polynomial_rings_lt_lem_158 (a x)) (S.polynomial_rings_lt_lem_158 (a y)) with e | e <;> rw [h_step_hyp_18170 x y hxy] at e
      · exact absurd e.symm (ne_of_lt hlt)
      · exact e.symm
    exact absurd h (not_le.mpr (artin_galois_lt_lem_548 S
      (show S.polynomial_rings_lt_lem_158 (a x) < S.polynomial_rings_lt_lem_158 (a y) by rw [hy]; exact hlt) d))
  obtain ⟨j, h_step_hyp_53842, hj0⟩ : ∃ j, (j = u ∨ j = v) ∧ S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
    rcases max_choice (S.polynomial_rings_lt_lem_158 (a u)) (S.polynomial_rings_lt_lem_158 (a v)) with e | e <;> rw [h_step_hyp_18170 u v huv] at e
    · exact ⟨u, Or.inl rfl, e.symm⟩
    · exact ⟨v, Or.inr rfl, e.symm⟩
  have h_lt_hyp_170 : S.w d (a j) = norm_le_lem (S.w d) a := by
    rcases h_step_hyp_53842 with rfl | rfl
    exacts [htop.1, htop.2]
  rcases le_total (S.w d (a k)) (S.w d (a l)) with h | h
  · refine ⟨l, j, ?_, top l k (Ne.symm artin_galois_exists_lem_838) h, hj0, h_lt_hyp_170, hl, max_eq_right h⟩
    rcases h_step_hyp_53842 with rfl | rfl
    exacts [hlu, hlv]
  · refine ⟨k, j, ?_, top k l artin_galois_exists_lem_838 h, hj0, h_lt_hyp_170, hk, max_eq_left h⟩
    rcases h_step_hyp_53842 with rfl | rfl
    exacts [hku, hkv]

theorem artin_galois_eq_lem_7986 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (hN : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0)
    (hR : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.polynomial_rings_lt_lem_158 ((a 0 ^ 4 - a 2 ^ 4) ^ 2) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := by rw [map_pow, hR, ← pow_mul]
  rw [← map_pow]
  exact artin_galois_eq_lem_748 S a _ _ (a 0 ^ 4 * a 2 ^ 4 - a 2 ^ 4 * a 2 ^ 4) hN hy
    (Valuation.map_sub_le _ (artin_galois_le_lem_782 S a 0 2) (artin_galois_le_lem_782 S a 2 2))
    (by ring) d

theorem artin_galois_prop_lem_1892 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0) (e : F)
    (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (i j : Fin 4) (hij : i ≠ j) (matrix_linear_eq_zero_lem_1390 : S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a) (hj0 : S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir) (h_lt_hyp_170 : S.w d (a j) = norm_le_lem (S.w d) a) (coreArithmeticDef_2274 : S.w d (a i) < norm_le_lem (S.w d) a) :
    S.w d e * norm_le_lem (S.w d) a ^ 8 * S.w d (a i) * norm_le_lem (S.w d) a ≤
      tensor_liouville_eq_lem D (S.w d) a * norm_le_lem (S.w d) a ^ 2 := by
  have hl := artin_galois_prop_lem_3014 S a e he i j hij matrix_linear_eq_zero_lem_1390 hj0 d
  have hs : S.w d (a i ^ 8 + a j ^ 8) = norm_le_lem (S.w d) a ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, h_lt_hyp_170]
    rw [map_pow, map_pow, h_lt_hyp_170]
    exact pow_lt_pow_left₀ coreArithmeticDef_2274 zero_le (by norm_num)
  have hN : norm_le_lem (S.w d) a ≠ 0 := by rw [← h_lt_hyp_170]; simpa using coeff_ne_zero_of_val_lem j
  have matrix_linear_eq_lem_8968 : S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j) =
      S.w d e * norm_le_lem (S.w d) a ^ 8 * S.w d (a i) * norm_le_lem (S.w d) a := by
    have hm : a i * a j ≠ 0 := mul_ne_zero (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j)
    rw [map_mul, hs] at hl
    rw [← div_mul_cancel₀ (mvpoly_poly_coeff_ne_zero_lem D a i j) hm, map_mul, ← hl, map_mul, h_lt_hyp_170]
    simp only [mul_assoc]
  rw [← matrix_linear_eq_lem_8968]
  unfold tensor_liouville_eq_lem
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
    (Finset.mem_univ (i, j))


theorem artin_galois_prop_lem_1524 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X)
    (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) (hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (h_eq_hyp_2426 : ∀ k, derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir)
    (s : Bool)
    (hr : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)))
    (hc : IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)) < 1)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (h_step_hyp_50910 : IsCoreArithmeticLePred184 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have coeff_ne_zero_of_val_lem := hs.ne
  obtain ⟨h_le_hyp_4398, h_mem_hyp_680⟩ := artin_galois_eq_lem_9508 D (S.w d) a z hz (1, s)
  have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem 0)))
      (Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (a k)) (Finset.mem_univ 0))).ne'
  have hle : ∀ t, S.w d (a t) ≤ norm_le_lem (S.w d) a := fun t =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ t)
  have h_tot_deg_le_hyp_6 : norm_le_lem (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem 0))) (hle 0)).ne'
  have h_step_hyp_14068 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    have h' := h1.2.1
    rw [h, map_zero] at h'
    exact val_fld_4070 ((pow_eq_zero_iff (by norm_num)).mp h'.symm)
  have hc' : max (S.w d (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s) 0))
      (S.w d (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s) 1)) < norm_le_lem (S.w d) a := by
    have h' := hc
    unfold IsCoreArithmeticEqPred at h'
    rwa [h_le_hyp_4398, div_lt_one₀ (zero_lt_iff.mpr h_tot_deg_le_hyp_6)] at h'
  obtain ⟨i, j, hij, matrix_linear_eq_zero_lem_1390, hj0, h_lt_hyp_170, coreArithmeticDef_2274, h_step_hyp_62116, hbe⟩ : ∃ i j, i ≠ j ∧
      S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a ∧ S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a ∧
      S.w d (a j) = norm_le_lem (S.w d) a ∧ S.w d (a i) < norm_le_lem (S.w d) a ∧
      max (S.w d (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s) 0))
        (S.w d (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s) 1)) = S.w d (a i) ∧
      S.w d (artinGaloisDef_44 (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s))) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    cases s
    · have e0 : complex_analytic_eq_lem_4 a (algebraMap K F z) (1, false) 0 = a 0 := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
      have e1 : complex_analytic_eq_lem_4 a (algebraMap K F z) (1, false) 1 = a 2 := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
      have artin_galois_le_lem_2990 : artinGaloisDef_44 (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, false)) = a 0 ^ 8 - a 2 ^ 8 := by
        simp [artinGaloisDef_44, complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
      rw [e0, e1] at hc' ⊢
      rw [artin_galois_le_lem_2990, artin_galois_eq_lem_7986 S a val_fld_4070 h1.2.1 d]
      obtain ⟨i, j, h⟩ := artin_galois_prop_lem_106 S a h_step_hyp_18170 d 0                      2 1 3 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)    (by decide)
        (by linear_combination hs.eq) hc'
      exact ⟨i, j, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩
    · have e0 : complex_analytic_eq_lem_4 a (algebraMap K F z) (1, true) 0 = a 1 := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
      have e1 : complex_analytic_eq_lem_4 a (algebraMap K F z) (1, true) 1 = a 3 := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
      have artin_galois_le_lem_2990 : artinGaloisDef_44 (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, true)) = a 0 ^ 8 - a 2 ^ 8 := by
        simp only [artinGaloisDef_44, complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, if_true]
        simp
        linear_combination (-1 : F) * hs.eq
      rw [e0, e1] at hc' ⊢
      rw [artin_galois_le_lem_2990, artin_galois_eq_lem_7986 S a val_fld_4070 h1.2.1 d]
      obtain ⟨i, j, h⟩ := artin_galois_prop_lem_106 S a h_step_hyp_18170 d                       1 3 0 2 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)   (by decide)
        (by linear_combination (-1 : F) * hs.eq) hc'
      exact ⟨i, j, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩
  have h_step_hyp_16092 : coreArithmeticDef D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)) ≤ X ^ 2 :=
    le_trans (by unfold IsCoreArithmeticLtPred20; exact le_max_of_le_left (le_max_right _ _)) IsConvexMeasureExistsPred82
  unfold coreArithmeticDef IsCoreArithmeticEqPred at h_step_hyp_16092
  rw [h_mem_hyp_680, h_le_hyp_4398, h_step_hyp_62116] at h_step_hyp_16092
  have hnb : absDef (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)) * norm_le_lem (S.w d) a ^ 8 =
      S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    unfold absDef
    rw [h_le_hyp_4398, div_mul_cancel₀ _ (pow_ne_zero _ h_tot_deg_le_hyp_6), hbe]
  have h4 : S.w d 4 * S.w d (a i) ^ 8 ≤ S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have h2 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by
      have := S.small
      exact_mod_cast this
    have h_eq_hyp_1048 : S.polynomial_rings_lt_lem_158 (4 : F) < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) h2
    have hlt : S.polynomial_rings_lt_lem_158 (4 * a i ^ 8) < S.polynomial_rings_lt_lem_158 ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
      rw [map_mul, map_pow, map_pow, matrix_linear_eq_zero_lem_1390, h1.2.1, ← pow_mul]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ val_fld_4070)) h_eq_hyp_1048
    have h' := artin_galois_lt_lem_548 S hlt d
    rw [map_mul, map_pow, map_pow] at h'
    exact h'.le
  have h_le_hyp_5664 : ∀ x y : Fin 4, S.w d (a x ^ 4 - a y ^ 4) ≤ norm_le_lem (S.w d) a ^ 4 := fun x y =>
    Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle x) 4)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle y) 4)
  have hm0 : S.w d (a i) ≠ 0 := (Valuation.ne_zero_iff _).mpr (coeff_ne_zero_of_val_lem i)
  have hr0 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := (Valuation.ne_zero_iff _).mpr h_step_hyp_14068
  have h_norm_lt_hyp_26 := artin_galois_le_lem_1294 (S.w d e) (norm_le_lem (S.w d) a) (S.w d (a i))
    (S.w d (a 0 ^ 4 - a 2 ^ 4)) (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 1 ^ 4 - a 2 ^ 4))
    (tensor_liouville_eq_lem D (S.w d) a) (absDef (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s))) (S.w d 4) X h_tot_deg_le_hyp_6 hm0 hr0
    (artin_galois_prop_lem_1892 S a coeff_ne_zero_of_val_lem e he i j hij matrix_linear_eq_zero_lem_1390 hj0 d h_lt_hyp_170 coreArithmeticDef_2274) hnb h4 h_step_hyp_16092
    (h_le_hyp_5664 0 1) (h_le_hyp_5664 1 2) (h_le_hyp_5664 0 2)
  simp only [map_mul, map_pow]
  exact h_norm_lt_hyp_26

theorem artin_galois_eq_lem_5296 {F : Type} [Field F] (w : Valuation F Γ) (x y u v : F)
    (N : Γ) (h : x ^ 8 + y ^ 8 = u ^ 8 + v ^ 8) (hx : w x < N) (hy : w y < N) (hu : w u ≤ N)
    (core_arithmetic_eq_lem_15176 : w v ≤ N) (hN : w u = N ∨ w v = N) : w u = N ∧ w v = N := by
  have hs : w (u ^ 8 + v ^ 8) < N ^ 8 := by
    rw [← h]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
  rcases hN with hu' | hv'
  · refine ⟨hu', ?_⟩
    by_contra coeff_ne_zero_of_val_lem
    have hlt : w (v ^ 8) < w (u ^ 8) := by
      rw [map_pow, map_pow, hu']
      exact pow_lt_pow_left₀ (lt_of_le_of_ne core_arithmetic_eq_lem_15176 coeff_ne_zero_of_val_lem) zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_left _ hlt, map_pow, hu'] at hs
    exact lt_irrefl _ hs
  · refine ⟨?_, hv'⟩
    by_contra coeff_ne_zero_of_val_lem
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, hv']
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu coeff_ne_zero_of_val_lem) zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_right _ hlt, map_pow, hv'] at hs
    exact lt_irrefl _ hs

theorem artin_galois_eq_lem_9050 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x < N) (hy : w y = N) : w (x ^ 4 - y ^ 4) = N ^ 4 ∧ w (y ^ 4 - x ^ 4) = N ^ 4 := by
  have h : w (x ^ 4) < w (y ^ 4) := by
    rw [map_pow, map_pow, hy]
    exact pow_lt_pow_left₀ hx zero_le (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [Valuation.map_sub_eq_of_lt_right _ h, map_pow, hy]
  · rw [Valuation.map_sub_eq_of_lt_left _ h, map_pow, hy]

theorem artin_galois_exists_lem_730 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (a : Fin 4 → F) (i j : Fin 4) (N : Γ)
    (hij : max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = N) (d : S.Dir) :
    ∃ c, (c = i ∨ c = j) ∧ S.polynomial_rings_lt_lem_158 (a c) = N ∧ S.w d (a c) = max (S.w d (a i)) (S.w d (a j)) := by
  have hi : S.polynomial_rings_lt_lem_158 (a i) ≤ N := by rw [← hij]; exact le_max_left _ _
  have hj : S.polynomial_rings_lt_lem_158 (a j) ≤ N := by rw [← hij]; exact le_max_right _ _
  have matrix_eq_of_mvpoly_poly_lem_14 : S.polynomial_rings_lt_lem_158 (a i) = N ∨ S.polynomial_rings_lt_lem_158 (a j) = N := by
    rcases max_choice (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) with e | e <;> rw [hij] at e
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  rcases le_total (S.w d (a j)) (S.w d (a i)) with h | h
  · by_cases hx : S.polynomial_rings_lt_lem_158 (a i) = N
    · exact ⟨i, Or.inl rfl, hx, (max_eq_left h).symm⟩
    · have hy := matrix_eq_of_mvpoly_poly_lem_14.resolve_left hx
      have hlt : S.polynomial_rings_lt_lem_158 (a i) < S.polynomial_rings_lt_lem_158 (a j) := by rw [hy]; exact lt_of_le_of_ne hi hx
      exact absurd h (not_le.mpr (artin_galois_lt_lem_548 S hlt d))
  · by_cases hy : S.polynomial_rings_lt_lem_158 (a j) = N
    · exact ⟨j, Or.inr rfl, hy, (max_eq_right h).symm⟩
    · have hx := matrix_eq_of_mvpoly_poly_lem_14.resolve_right hy
      have hlt : S.polynomial_rings_lt_lem_158 (a j) < S.polynomial_rings_lt_lem_158 (a i) := by rw [hx]; exact lt_of_le_of_ne hj hy
      exact absurd h (not_le.mpr (artin_galois_lt_lem_548 S hlt d))

theorem artin_galois_prop_lem_1818 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0) (X : Γ)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hQ : S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir) (c1 c2 t1 t2 : Fin 4)
    (hidx : c1 = 0 ∧ c2 = 3 ∧ t1 = 1 ∧ t2 = 2 ∨ c1 = 2 ∧ c2 = 1 ∧ t1 = 0 ∧ t2 = 3)
    (hc : max (S.w d (a c1)) (S.w d (a c2)) < norm_le_lem (S.w d) a)
    (hpos : tensor_liouville_eq_lem D (S.w d) a ^ 4 * (S.w d (a 1 ^ 8 + a 2 ^ 8) / norm_le_lem (S.w d) a ^ 8) ^ 2 /
      ((max (S.w d (a c1)) (S.w d (a c2)) / norm_le_lem (S.w d) a) ^ 4 *
        max (S.w d (a 1 ^ 8 + a 2 ^ 8) / norm_le_lem (S.w d) a ^ 8)
          (S.w d 4 * (max (S.w d (a c1)) (S.w d (a c2)) / norm_le_lem (S.w d) a) ^ 8)) ≤ X ^ 2) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using coeff_ne_zero_of_val_lem 0))
      (Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (a k)) (Finset.mem_univ 0))).ne'
  have h_tot_deg_le_hyp_6 : norm_le_lem (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using coeff_ne_zero_of_val_lem 0))
      (Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0))).ne'
  have h_le_hyp_570 : ∀ i, S.w d (a i) ≤ norm_le_lem (S.w d) a := fun i =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ i)
  have hc1 : S.w d (a c1) < norm_le_lem (S.w d) a := lt_of_le_of_lt (le_max_left _ _) hc
  have norm_le_lem_26 : S.w d (a c2) < norm_le_lem (S.w d) a := lt_of_le_of_lt (le_max_right _ _) hc
  obtain ⟨i0, -, matrix_linear_eq_zero_lem_1390⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.w d (a k))
  have h_step_hyp_4400 : norm_le_lem (S.w d) a = S.w d (a i0) := matrix_linear_eq_zero_lem_1390
  have core_arithmetic_eq_lem_7230 : ∀ i, i = c1 ∨ i = c2 ∨ i = t1 ∨ i = t2 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> intro i <;> fin_cases i <;>
      decide
  have hN' : S.w d (a t1) = norm_le_lem (S.w d) a ∨ S.w d (a t2) = norm_le_lem (S.w d) a := by
    rcases core_arithmetic_eq_lem_7230 i0 with h | h | h | h <;> subst h
    · exact absurd h_step_hyp_4400.symm (ne_of_lt hc1)
    · exact absurd h_step_hyp_4400.symm (ne_of_lt norm_le_lem_26)
    · exact Or.inl h_step_hyp_4400.symm
    · exact Or.inr h_step_hyp_4400.symm
  have heq' : a c1 ^ 8 + a c2 ^ 8 = a t1 ^ 8 + a t2 ^ 8 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact heq
    · linear_combination -heq
  obtain ⟨core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624⟩ := artin_galois_eq_lem_5296 (S.w d) _ _ _ _ _ heq' hc1 norm_le_lem_26 (h_le_hyp_570 t1)
    (h_le_hyp_570 t2) hN'
  have hPR : S.w d (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem (S.w d) a ^ 4 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨(artin_galois_eq_lem_9050 _ _ _ _ hc1 core_arithmetic_eq_lem_1284).1,
        (artin_galois_eq_lem_9050 _ _ _ _ hc1 polynomial_rings_eq_lem_2624).1⟩
    · exact ⟨(artin_galois_eq_lem_9050 _ _ _ _ norm_le_lem_26 core_arithmetic_eq_lem_1284).2,
        (artin_galois_eq_lem_9050 _ _ _ _ hc1 core_arithmetic_eq_lem_1284).2⟩
  have h_le_hyp_5458 : c1 ≠ c2 := by rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  have h_step_hyp_47892 : t1 ≠ t2 := by rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  obtain ⟨c, abs_eq_lem_1044, hc0, hcd⟩ := artin_galois_exists_lem_730 S a c1 c2 _ (h_step_hyp_18170 c1 c2 h_le_hyp_5458) d
  obtain ⟨t, htm, matrix_linear_exists_lem_1318, -⟩ := artin_galois_exists_lem_730 S a t1 t2 _ (h_step_hyp_18170 t1 t2 h_step_hyp_47892) d
  have hct : c ≠ t := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      rcases abs_eq_lem_1044 with rfl | rfl <;> rcases htm with rfl | rfl <;> decide
  have htd : S.w d (a t) = norm_le_lem (S.w d) a := by rcases htm with rfl | rfl <;> assumption
  set M := max (S.w d (a c1)) (S.w d (a c2)) with h_step_hyp_22732
  set CombinatoricsGraphNs1088 := norm_le_lem (S.w d) a with h_step_hyp_54820
  have hM : M ≠ 0 := by rw [← hcd]; simpa using coeff_ne_zero_of_val_lem c
  have h_step_hyp_17038 : S.w d (a c) < CombinatoricsGraphNs1088 := by rw [hcd]; exact hc
  have h_dvd_hyp_98 : S.w d (a c ^ 8) < S.w d (a t ^ 8) := by
    rw [map_pow, map_pow, htd]; exact pow_lt_pow_left₀ h_step_hyp_17038 zero_le (by norm_num)
  have hsum : S.w d (a c ^ 8 + a t ^ 8) = CombinatoricsGraphNs1088 ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right _ h_dvd_hyp_98, map_pow, htd]
  have hl := artin_galois_prop_lem_3014 S a e he c t hct hc0 matrix_linear_exists_lem_1318 d
  rw [map_mul, hsum, map_div₀, map_mul, hcd, htd] at hl
  have matrix_linear_eq_lem_8968 : S.w d (mvpoly_poly_coeff_ne_zero_lem D a c t) = S.w d e * CombinatoricsGraphNs1088 ^ 8 * (M * CombinatoricsGraphNs1088) := by
    rw [hl, div_mul_cancel₀ _ (mul_ne_zero hM h_tot_deg_le_hyp_6)]
  have hep : S.w d e * CombinatoricsGraphNs1088 ^ 7 * M ≤ tensor_liouville_eq_lem D (S.w d) a := by
    have h' : S.w d e * CombinatoricsGraphNs1088 ^ 7 * M = S.w d (mvpoly_poly_coeff_ne_zero_lem D a c t) / CombinatoricsGraphNs1088 ^ 2 := by
      rw [matrix_linear_eq_lem_8968]; field_simp
    rw [h']
    unfold tensor_liouville_eq_lem
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul'
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
        (Finset.mem_univ (c, t))) le_rfl
  have hnb := artin_galois_eq_lem_4878 S a heq val_fld_4070 hQ 1 2 (Or.inl ⟨rfl, rfl⟩) d
  have h_step_hyp_48448 : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hQ; exact pow_ne_zero 4 val_fld_4070 hQ.symm
  have h_step_hyp_19510 : S.w d (a 1 ^ 4 - a 2 ^ 4) ≠ 0 := by simpa using h_step_hyp_48448
  have h4 : S.polynomial_rings_lt_lem_158 (4 : F) < 1 := by
    have h2 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by have := S.small; exact_mod_cast this
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h2.le) h2
  have prop_fld_860 : S.polynomial_rings_lt_lem_158 (4 * a c ^ 8) < S.polynomial_rings_lt_lem_158 ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    rw [map_mul, map_pow, map_pow, hc0, hQ, ← pow_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ val_fld_4070)) h4
  have hdir := artin_galois_lt_lem_548 S prop_fld_860 d
  rw [map_mul, map_pow, map_pow, hcd] at hdir
  have hmax : max (S.w d (a 1 ^ 8 + a 2 ^ 8) / CombinatoricsGraphNs1088 ^ 8) (S.w d 4 * (M / CombinatoricsGraphNs1088) ^ 8) =
      S.w d (a 1 ^ 8 + a 2 ^ 8) / CombinatoricsGraphNs1088 ^ 8 := by
    refine max_eq_left ?_
    rw [hnb, div_pow, ← mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' hdir.le le_rfl
  rw [hmax, hnb] at hpos
  have coreArithmeticDef_2274 : (S.w d e * CombinatoricsGraphNs1088 ^ 7 * M) ^ 4 * (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / CombinatoricsGraphNs1088 ^ 8) ^ 2 /
      ((M / CombinatoricsGraphNs1088) ^ 4 * (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / CombinatoricsGraphNs1088 ^ 8)) =
      (S.w d e ^ 2 * (CombinatoricsGraphNs1088 ^ 4) ^ 2 * CombinatoricsGraphNs1088 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4)) ^ 2 := by
    field_simp
  have hle : (S.w d e ^ 2 * (CombinatoricsGraphNs1088 ^ 4) ^ 2 * CombinatoricsGraphNs1088 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4)) ^ 2 ≤ X ^ 2 := by
    rw [← coreArithmeticDef_2274]
    refine le_trans ?_ hpos
    rw [div_eq_mul_inv, div_eq_mul_inv (tensor_liouville_eq_lem D (S.w d) a ^ 4 * _)]
    exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' hep 4) le_rfl) le_rfl
  have hG := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hle
  have e1 : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e ^ 2 * (CombinatoricsGraphNs1088 ^ 4) ^ 2 * CombinatoricsGraphNs1088 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    simp only [map_mul, map_pow, hPR.1, hPR.2]
  have e2 : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e ^ 2 * (CombinatoricsGraphNs1088 ^ 4) ^ 2 * CombinatoricsGraphNs1088 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    simp only [map_mul, map_pow, hPR.1, hPR.2]; ac_rfl
  exact ⟨e1 ▸ hG, e2 ▸ hG⟩

theorem artin_galois_prop_lem_3004 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X)
    (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) (hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (h_eq_hyp_2426 : ∀ k, derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir)
    (s : Bool)
    (hr : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)))
    (hc : IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) < 1)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (h_step_hyp_50910 : IsCoreArithmeticLePred184 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hu : S.w d (algebraMap K F z) = 1 := artin_galois_eq_lem_2634 _ hz'
  obtain ⟨hnA, hep⟩ := artin_galois_eq_lem_9508 D (S.w d) a z hz (2, s)
  have hpos : coreArithmeticDef D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) ≤ X ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) IsConvexMeasureExistsPred82
  unfold coreArithmeticDef at hpos
  rw [hep] at hpos
  have h_tot_deg_le_hyp_6 : norm_le_lem (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0))
      (Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0))).ne'
  cases s
  · have polynomial_rings_eq_lem_496 : complex_analytic_eq_lem_4 a (algebraMap K F z) (2, false) 0 = a 0 := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
    have hb1 : complex_analytic_eq_lem_4 a (algebraMap K F z) (2, false) 1 = algebraMap     K F z * a 3 := by
      simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
    have hbe : a 0 ^ 8 - (algebraMap K F z * a 3) ^ 8 = a 1 ^ 8 +         a 2 ^ 8 := by
      rw [mul_pow, hz']; linear_combination hs.eq
    have hem : IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, false)) =
        max (S.w d (a 0)) (S.w d (a 3)) / norm_le_lem (S.w d) a := by
      unfold IsCoreArithmeticEqPred; rw [polynomial_rings_eq_lem_496, hb1, map_mul, hu, one_mul, hnA]
    have hnb : absDef (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, false)) =
        S.w d (a 1 ^ 8 + a 2 ^ 8) / norm_le_lem (S.w d) a ^ 8 := by
      unfold absDef artinGaloisDef_44; rw [polynomial_rings_eq_lem_496, hb1, hbe, hnA]
    rw [hem, hnb] at hpos
    rw [hem] at hc
    exact artin_galois_prop_lem_1818 S a hs.eq hs.ne X h_step_hyp_18170 h1.2.2                        e he d 0 3 1 2
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) ((div_lt_one₀ (zero_lt_iff.mpr        h_tot_deg_le_hyp_6)).mp hc) hpos
  · have polynomial_rings_eq_lem_496 : complex_analytic_eq_lem_4 a (algebraMap K F z) (2, true) 0 = a 2 := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
    have hb1 : complex_analytic_eq_lem_4 a (algebraMap K F z) (2, true) 1 = algebraMap     K F z * a 1 := by
      simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
    have hbe : a 2 ^ 8 - (algebraMap K F z * a 1) ^ 8 = a 1 ^ 8          + a 2 ^ 8 := by
      rw [mul_pow, hz']; ring
    have hem : IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, true)) =
        max (S.w d (a 2)) (S.w d (a 1)) / norm_le_lem (S.w d) a := by
      unfold IsCoreArithmeticEqPred; rw [polynomial_rings_eq_lem_496, hb1, map_mul, hu, one_mul, hnA]
    have hnb : absDef (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, true)) =
        S.w d (a 1 ^ 8 + a 2 ^ 8) / norm_le_lem (S.w d) a ^ 8 := by
      unfold absDef artinGaloisDef_44; rw [polynomial_rings_eq_lem_496, hb1, hbe, hnA]
    rw [hem, hnb] at hpos
    rw [hem] at hc
    exact artin_galois_prop_lem_1818 S a hs.eq hs.ne X h_step_hyp_18170 h1.2.2                       e he d 2 1 0 3
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩) ((div_lt_one₀ (zero_lt_iff.mpr       h_tot_deg_le_hyp_6)).mp hc) hpos

theorem artin_galois_eq_lem_4674 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (h : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  rcases max_choice (w x) (w y) with e | e <;> rw [hm] at e
  · refine ⟨e.symm, le_antisymm hy (not_lt.mp fun hlt => ?_)⟩
    have h_dvd_hyp_98 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, ← e]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_dvd_hyp_98, map_pow, ← e] at h
    exact lt_irrefl _ h
  · refine ⟨le_antisymm hx (not_lt.mp fun hlt => ?_), e.symm⟩
    have h_dvd_hyp_98 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, ← e]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h_dvd_hyp_98, map_pow, ← e] at h
    exact lt_irrefl _ h

theorem artin_galois_eq_lem_4440 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hN : norm_le_lem w c ≠ 0) (h : ¬ IsCoreArithmeticEqPred w c < 1) : max (w (c 0)) (w (c 1)) = norm_le_lem w c := by
  have h0 : w (c 0) ≤ norm_le_lem w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ 0)
  have h1 : w (c 1) ≤ norm_le_lem w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ 1)
  refine le_antisymm (max_le h0 h1) (not_lt.mp fun hlt => h ?_)
  unfold IsCoreArithmeticEqPred
  exact (div_lt_one₀ (zero_lt_iff.mpr hN)).mpr hlt

theorem abs_ne_zero_lem_82 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : matrixLinearDef_900 (γ ^ n) = n * matrixLinearDef_900 γ := by
  induction n with
  | zero => simp [matrixLinearDef_900]; rfl
  | succ n ih =>
    rw [pow_succ, (artin_galois_eq_lem_4102 (pow_ne_zero n h) h).2, ih]
    push_cast; ring

theorem artin_galois_prop_lem_2258 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a b : Fin 4 → F) (δ : F → F) (X : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0)
    (hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0) (h2 : (2 : F) ≠ 0)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir)
    (h_step_hyp_19550 : max (S.w d (a 0)) (S.w d (a 1)) = norm_le_lem (S.w d) a)
    (h_step_hyp_28698 : max (S.w d (a 2)) (S.w d (a 3)) = norm_le_lem (S.w d) a)
    (hbe : S.w d (a 0 ^ 8 - a 1 ^ 8) < norm_le_lem (S.w d) a ^ 8)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticLtPred20 D (S.w d) δ b ≤ X ^ 2) (h_eq_hyp_2418 : IsCoreArithmeticEqPred (S.w d) b = 1)
    (h_step_hyp_52364 : absDef (S.w d) b = S.w d (a 0 ^ 8 - a 1 ^ 8) / norm_le_lem (S.w d) a ^ 8)
    (h_eq_hyp_9798 : polynomial_rings_eq_lem_2 D (S.w d) b =
      max (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 0 1)) (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 2 3)) / norm_le_lem (S.w d) a ^ 2)
    (h_step_hyp_8202 : tensor_liouville_eq_lem D (S.w d) b = tensor_liouville_eq_lem D (S.w d) a)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    have : S.polynomial_rings_lt_lem_158 (a 0) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a :=
      Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (a k)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using coeff_ne_zero_of_val_lem 0)) this)
  have h_step_hyp_46502 : S.w d (a 2 ^ 8 - a 3 ^ 8) < norm_le_lem (S.w d) a ^ 8 := by
    rw [show a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 by linear_combination -heq]
    exact hbe
  obtain ⟨h_le_hyp_8910, h_step_hyp_36454⟩ := artin_galois_eq_lem_4674 (S.w d) _ _ _ h_step_hyp_19550 hbe
  obtain ⟨h_le_hyp_10930, h_le_hyp_3294⟩ := artin_galois_eq_lem_4674 (S.w d) _ _ _ h_step_hyp_28698 h_step_hyp_46502
  have core_arithmetic_eq_lem_7230 : ∀ i, S.w d (a i) = norm_le_lem (S.w d) a := fun i => by fin_cases i <;> assumption
  have hN : norm_le_lem (S.w d) a ≠ 0 := by rw [← h_le_hyp_8910]; simpa using coeff_ne_zero_of_val_lem 0
  have h_lt_hyp_628 : 0 < norm_le_lem (S.w d) a := zero_lt_iff.mpr hN
  have h_step_hyp_13736 : matrixLinearDef_900 (1 : Γ) = 0 := by simp [matrixLinearDef_900]; rfl
  obtain ⟨⟨i0, ideal_zmod_eventually_lem, -, matrix_linear_eq_zero_lem_1390, -⟩, -, -⟩ := artin_galois_exists_lem_212 S.polynomial_rings_lt_lem_158 a h_step_hyp_18170
  have h_step_hyp_6798 : matrixLinearDef_900 (norm_le_lem (S.w d) a) = matrixLinearDef_900 (norm_le_lem S.polynomial_rings_lt_lem_158 a) := by rw [← core_arithmetic_eq_lem_7230 i0, ← matrix_linear_eq_zero_lem_1390, S.size]
  have hp0 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by simpa using hP0
  have h_step_hyp_27986 : matrixLinearDef_900 (S.w d (a 0 ^ 4 - a 1 ^ 4)) = 4 * matrixLinearDef_900 (norm_le_lem (S.w d) a) := by
    rw [S.size, h1.1, abs_ne_zero_lem_82 val_fld_4070, h_step_hyp_6798]; norm_num
  have h_le_hyp_11598 : S.w d 2 ≠ 0 := by simpa using h2
  have h_step_hyp_5014 : matrixLinearDef_900 (S.w d 2) < 0 := by
    have hs : S.polynomial_rings_lt_lem_158 2 < S.polynomial_rings_lt_lem_158 1 := by
      have := S.small
      rw [map_one]
      exact_mod_cast this
    have := artin_galois_lt_lem_886 S h2 one_ne_zero hs
    rw [S.size]
    rwa [map_one, h_step_hyp_13736] at this
  have h_step_hyp_34306 : S.w d (2 * a 1 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    have hne2 : S.w d (2 * a 1 ^ 4) ≠ 0 := by
      rw [map_mul, map_pow]; exact mul_ne_zero h_le_hyp_11598 (pow_ne_zero 4 (by simpa using coeff_ne_zero_of_val_lem 1))
    apply artin_galois_lt_lem_320 hne2 hp0
    rw [map_mul, map_pow, core_arithmetic_eq_lem_7230 1, (artin_galois_eq_lem_4102 h_le_hyp_11598 (pow_ne_zero 4 hN)).2,
      abs_ne_zero_lem_82 hN, h_step_hyp_27986]
    push_cast
    linarith
  have h_step_hyp_9888 : S.w d (a 0 ^ 8 - a 1 ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
    rw [show a 0 ^ 8 - a 1 ^ 8 = (a 0 ^ 4 - a 1 ^ 4) * ((a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4) by ring,
      map_mul, Valuation.map_add_eq_of_lt_left _ h_step_hyp_34306, sq]
  have h_dvd_hyp_62 : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_le_lem (S.w d) a ^ 4 := by
    have : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 < (norm_le_lem (S.w d) a ^ 4) ^ 2 := by
      rw [← h_step_hyp_9888, ← pow_mul]; exact hbe
    exact lt_of_pow_lt_pow_left₀ 2 zero_le this
  have hL : ∀ i j, S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) = S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j) / norm_le_lem (S.w d) a ^ 2 :=
    fun i j => by rw [map_div₀, map_mul, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, sq]
  have hN2 : 0 < norm_le_lem (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN)
  have h_step_hyp_47398 : ∀ i j, S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) ≤ tensor_liouville_eq_lem D (S.w d) a := fun i j => by
    rw [hL]
    exact (div_le_div_iff_of_pos_right hN2).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
        (Finset.mem_univ (i, j)))
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, artin_galois_exists_lem_838, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    artin_galois_exists_lem_212 S.polynomial_rings_lt_lem_158 a h_step_hyp_18170
  have h_ne_hyp_138 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_ne_hyp_34 : k ≠ l := by rcases artin_galois_exists_lem_838 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_ne_hyp_440 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have artinGaloisDef_1300 := artin_galois_prop_lem_3014 S a e he i j h_ne_hyp_138 hi hj d
  have lR := artin_galois_prop_lem_3014 S a e he k l h_ne_hyp_34 hk hl d
  have h_log_hyp_48 := artin_galois_prop_lem_3014 S a e he m n h_ne_hyp_440 hm hn d
  rw [map_mul, artin_galois_eq_lem_3686 S a heq val_fld_4070 h1.1 i j hij d] at artinGaloisDef_1300
  rw [map_mul, artin_galois_eq_lem_10376 S a heq val_fld_4070 h1.2.1 k l artin_galois_exists_lem_838 d] at lR
  rw [map_mul, artin_galois_eq_lem_4878 S a heq val_fld_4070 h1.2.2 m n hmn d] at h_log_hyp_48
  have h_step_hyp_51420 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ norm_le_lem (S.w d) a ^ 4 :=
    Valuation.map_sub_le _ (by rw [map_pow, core_arithmetic_eq_lem_7230]) (by rw [map_pow, core_arithmetic_eq_lem_7230])
  have hq4 : S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ norm_le_lem (S.w d) a ^ 4 :=
    Valuation.map_sub_le _ (by rw [map_pow, core_arithmetic_eq_lem_7230]) (by rw [map_pow, core_arithmetic_eq_lem_7230])
  have witt_subspace_eq_lem_2668 : (norm_le_lem (S.w d) a ^ 4) ^ 2 = norm_le_lem (S.w d) a ^ 8 := by rw [← pow_mul]
  have h_le_hyp_8370 : S.w d e * norm_le_lem (S.w d) a ^ 8 ≤ tensor_liouville_eq_lem D (S.w d) a := by
    by_cases hr : S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4
    · have hq : S.w d (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem (S.w d) a ^ 4 :=
        le_antisymm hq4 (not_lt.mp fun hq => hoff ⟨h_dvd_hyp_62, hr, hq⟩)
      rw [hq, witt_subspace_eq_lem_2668] at h_log_hyp_48
      rw [h_log_hyp_48]; exact h_step_hyp_47398 m n
    · have hr' : S.w d (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem (S.w d) a ^ 4 := le_antisymm h_step_hyp_51420 (not_lt.mp hr)
      rw [hr', witt_subspace_eq_lem_2668] at lR
      rw [lR]; exact h_step_hyp_47398 k l
  unfold IsCoreArithmeticLtPred20 at IsConvexMeasureExistsPred82
  have hA := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) IsConvexMeasureExistsPred82
  have hB := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) IsConvexMeasureExistsPred82
  rw [h_eq_hyp_9798, h_step_hyp_8202] at hA
  unfold coreArithmeticDef at hB
  rw [h_step_hyp_8202, h_eq_hyp_2418, h_step_hyp_52364, h_step_hyp_9888] at hB
  simp only [one_pow, one_mul, mul_one] at hB
  have h_le_hyp_6158 : norm_le_lem (S.w d) a ^ 8 ≠ 0 := pow_ne_zero 8 hN
  have h_le_hyp_14736 : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / norm_le_lem (S.w d) a ^ 8 ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hp0) h_le_hyp_6158
  have h_step_hyp_39222 : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / norm_le_lem (S.w d) a ^ 8 * norm_le_lem (S.w d) a ^ 8 =
      S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := div_mul_cancel₀ _ h_le_hyp_6158
  have h4 : S.w d 4 < S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / norm_le_lem (S.w d) a ^ 8 := by
    have matrix_linear_eq_lem_662 : (4 : F) = 2 * 2 := by norm_num
    rw [matrix_linear_eq_lem_662, map_mul]
    apply artin_galois_lt_lem_320 (mul_ne_zero h_le_hyp_11598 h_le_hyp_11598) h_le_hyp_14736
    have hx := (artin_galois_eq_lem_4102 h_le_hyp_14736 h_le_hyp_6158).2
    rw [h_step_hyp_39222, abs_ne_zero_lem_82 hp0, abs_ne_zero_lem_82 hN, h_step_hyp_27986] at hx
    rw [(artin_galois_eq_lem_4102 h_le_hyp_11598 h_le_hyp_11598).2]
    push_cast at hx
    linarith
  rw [max_eq_left (le_of_lt h4), sq (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / norm_le_lem (S.w d) a ^ 8),
    ← mul_assoc, mul_div_cancel_right₀ _ h_le_hyp_14736] at hB
  have val_fld_5668 : S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) ≤
      max (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 0 1)) (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 2 3)) / norm_le_lem (S.w d) a ^ 2 := by
    rw [hL]
    refine (div_le_div_iff_of_pos_right hN2).mpr ?_
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h_mem_hyp_3158 : S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) ≤
      S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / norm_le_lem (S.w d) a ^ 8 * tensor_liouville_eq_lem D (S.w d) a := by
    rw [← artinGaloisDef_1300]
    calc S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2
        = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / norm_le_lem (S.w d) a ^ 8 * (S.w d e * norm_le_lem (S.w d) a ^ 8) := by
          rw [mul_left_comm, h_step_hyp_39222]
      _ ≤ _ := mul_le_mul' le_rfl h_le_hyp_8370
  refine artin_galois_prop_lem_1274 S a heq val_fld_4070 X h1 e he d i j k l m n hij artin_galois_exists_lem_838 hmn hi hj hk hl hm hn
    ?_ ?_
  · calc S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) ^ 2 * S.w d (mvpoly_poly_coeff_ne_zero_lem D a k l / (a k * a l)) *
          S.w d (mvpoly_poly_coeff_ne_zero_lem D a m n / (a m * a n))
        ≤ (max (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 0 1)) (S.w d (mvpoly_poly_coeff_ne_zero_lem D a 2 3)) / norm_le_lem (S.w d) a ^ 2) ^ 2 *
          tensor_liouville_eq_lem D (S.w d) a * tensor_liouville_eq_lem D (S.w d) a :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' val_fld_5668 2) (h_step_hyp_47398 k l)) (h_step_hyp_47398 m n)
      _ = _ := by rw [mul_pow, sq (tensor_liouville_eq_lem D (S.w d) a), mul_assoc]
      _ ≤ X ^ 2 := hA
  · calc S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) * S.w d (mvpoly_poly_coeff_ne_zero_lem D a k l / (a k * a l)) ^ 2 *
          S.w d (mvpoly_poly_coeff_ne_zero_lem D a m n / (a m * a n))
        ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / norm_le_lem (S.w d) a ^ 8 * tensor_liouville_eq_lem D (S.w d) a *
          tensor_liouville_eq_lem D (S.w d) a ^ 2 * tensor_liouville_eq_lem D (S.w d) a :=
          mul_le_mul' (mul_le_mul' h_mem_hyp_3158 (pow_le_pow_left' (h_step_hyp_47398 k l) 2)) (h_step_hyp_47398 m n)
      _ = tensor_liouville_eq_lem D (S.w d) a ^ 4 * (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / norm_le_lem (S.w d) a ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ X ^ 2 := hB


theorem artin_galois_prop_lem_1928 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X)
    (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) (hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (h_eq_hyp_2426 : ∀ k, derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir)
    (s : Bool)
    (hr : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)))
    (hc : ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)) < 1)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (h_step_hyp_50910 : IsCoreArithmeticLePred184 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hb : complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s) = fourCycleEndpoints s a := by simp [complex_analytic_eq_lem_4, lin_indep_exists_lem]
  rw [hb] at hr hc IsConvexMeasureExistsPred82
  have h2 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h =>
    hs.off.1 (by linear_combination (a 0 ^ 4 + a 1 ^ 4) * h)
  have h_step_hyp_62530 : norm_le_lem (S.w d) a ≠ 0 := by
    have : S.w d (a 0) ≤ norm_le_lem (S.w d) a :=
      Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) this)
  have h_step_hyp_34094 : complex_analytic_eq_lem_4 a (algebraMap K F z) (0, true) = core_arithmetic_prop_lem_170 a := by simp [complex_analytic_eq_lem_4, lin_indep_exists_lem, fourCycleEndpoints]
  obtain ⟨h_step_hyp_32678, h_step_hyp_51800⟩ := artin_galois_eq_lem_9508 D (S.w d) a z hz (0, true)
  rw [h_step_hyp_34094] at h_step_hyp_32678 h_step_hyp_51800
  have prop_fld_1970 : core_arithmetic_prop_lem_170 (core_arithmetic_prop_lem_170 a) = a := by funext i; fin_cases i <;> rfl
  have hd : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -hs.eq
  unfold CombinatoricsGraphNs72 at hr
  rw [if_neg hc] at hr
  obtain ⟨h_dvd_hyp_70, hnb, -, -⟩ := hr
  have h_le_hyp_6158 : 0 < norm_le_lem (S.w d) a ^ 8 := zero_lt_iff.mpr (pow_ne_zero 8 h_step_hyp_62530)
  cases s
  · simp only [fourCycleEndpoints, Bool.false_eq_true, if_false] at h_dvd_hyp_70 hnb hc IsConvexMeasureExistsPred82
    have h_step_hyp_19550 := artin_galois_eq_lem_4440 (S.w d) a h_step_hyp_62530 hc
    have h_step_hyp_28698 := artin_galois_eq_lem_4440 (S.w d) (core_arithmetic_prop_lem_170 a) (h_step_hyp_32678 ▸ h_step_hyp_62530)
      (by rw [h_dvd_hyp_70]; exact lt_irrefl 1)
    rw [h_step_hyp_32678] at h_step_hyp_28698
    refine artin_galois_prop_lem_2258 S a a (S.δ d) X hs.eq hs.ne hP0 h2 h_step_hyp_18170 h1 e he d h_step_hyp_19550
      h_step_hyp_28698 ?_ IsConvexMeasureExistsPred82 ?_ rfl rfl rfl hoff
    · unfold absDef artinGaloisDef_44 at hnb
      exact (div_lt_one₀ h_le_hyp_6158).mp hnb
    · unfold IsCoreArithmeticEqPred
      rw [h_step_hyp_19550, div_self h_step_hyp_62530]
  · simp only [fourCycleEndpoints, if_true] at h_dvd_hyp_70 hnb hc IsConvexMeasureExistsPred82
    rw [prop_fld_1970] at h_dvd_hyp_70
    have h_step_hyp_19550 := artin_galois_eq_lem_4440 (S.w d) a h_step_hyp_62530 (by rw [h_dvd_hyp_70]; exact lt_irrefl 1)
    have h_step_hyp_28698 := artin_galois_eq_lem_4440 (S.w d) (core_arithmetic_prop_lem_170 a) (h_step_hyp_32678 ▸ h_step_hyp_62530) hc
    rw [h_step_hyp_32678] at h_step_hyp_28698
    refine artin_galois_prop_lem_2258 S a (core_arithmetic_prop_lem_170 a) (S.δ d) X hs.eq hs.ne hP0 h2 h_step_hyp_18170 h1 e he d
      h_step_hyp_19550 h_step_hyp_28698 ?_ IsConvexMeasureExistsPred82 ?_ ?_ ?_ h_step_hyp_51800 hoff
    · unfold absDef artinGaloisDef_44 at hnb
      rw [h_step_hyp_32678] at hnb
      rw [← hd]
      exact (div_lt_one₀ h_le_hyp_6158).mp hnb
    · unfold IsCoreArithmeticEqPred
      rw [h_step_hyp_32678]
      exact (congrArg (· / norm_le_lem (S.w d) a) h_step_hyp_28698).trans (div_self h_step_hyp_62530)
    · unfold absDef artinGaloisDef_44
      rw [h_step_hyp_32678, ← hd]
      rfl
    · unfold polynomial_rings_eq_lem_2
      rw [h_step_hyp_32678, max_comm]
      rfl

theorem artin_galois_eq_lem_2312 {F : Type} [Field F] (w : Valuation F Γ) (N : Γ) (x y : F)
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : N ≤ max (w x) (w y)) (h_dvd_hyp_98 : w (x ^ 8 - y ^ 8) < N ^ 8) :
    w x = N ∧ w y = N := by
  have key : ∀ u v : F, w u ≤ N → w v = N → w (u ^ 8 - v ^ 8) < N ^ 8 → w u = N := by
    intro u v hu core_arithmetic_eq_lem_15176 h
    by_contra coeff_ne_zero_of_val_lem
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, core_arithmetic_eq_lem_15176]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu coeff_ne_zero_of_val_lem) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, core_arithmetic_eq_lem_15176] at h
    exact lt_irrefl _ h
  rcases le_max_iff.mp hm with h | h
  · have ex : w x = N := le_antisymm hx h
    exact ⟨ex, key y x hy ex (by rw [Valuation.map_sub_swap]; exact h_dvd_hyp_98)⟩
  · have mvpolyPolyMvpolyDef_202 : w y = N := le_antisymm hy h
    exact ⟨key x y hx mvpolyPolyMvpolyDef_202 h_dvd_hyp_98, mvpolyPolyMvpolyDef_202⟩

theorem artin_galois_lt_lem_770 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (heq : b 0 ^ 8 - b 1 ^ 8 = b 2 ^ 8 - b 3 ^ 8) (hr : CombinatoricsGraphNs72 D w δ b) (hc : ¬ IsCoreArithmeticEqPred w b < 1) :
    (∀ i, w (b i) = norm_le_lem w b) ∧ w (b 0 ^ 8 - b 1 ^ 8) < norm_le_lem w b ^ 8 := by
  have hle : ∀ i, w (b i) ≤ norm_le_lem w b := fun i =>
    Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ i)
  have hN : norm_le_lem w b ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff] at this
    exact hb (by simpa using this)
  have hpos : 0 < norm_le_lem w b := zero_lt_iff.mpr hN
  have hac : norm_le_lem w (core_arithmetic_prop_lem_170 b) = norm_le_lem w b :=
    artin_galois_eq_lem_2886 _ _ ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
      fun i => by fin_cases i <;> rfl
  unfold CombinatoricsGraphNs72 at hr
  simp only [hc, ↓reduceIte] at hr
  obtain ⟨h2, h3, -, -⟩ := hr
  unfold IsCoreArithmeticEqPred at hc h2
  unfold absDef artinGaloisDef_44 at h3
  rw [div_lt_one₀ hpos, not_lt] at hc
  rw [hac, div_eq_one_iff_eq hN] at h2
  rw [div_lt_one₀ (pow_pos hpos 8)] at h3
  obtain ⟨e0, e1⟩ := artin_galois_eq_lem_2312 w _ _ _ (hle 0) (hle 1) hc h3
  obtain ⟨e2, matrix_linear_eq_lem_9940⟩ := artin_galois_eq_lem_2312 w _ _ _ (hle 2) (hle 3) h2.ge
    (by rw [← heq]; exact h3)
  refine ⟨fun i => ?_, h3⟩
  fin_cases i
  exacts [e0, e1, e2, matrix_linear_eq_lem_9940]

theorem artin_galois_le_lem_2088 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ)
    (ht : ∀ i, w (b i) = norm_le_lem w b) (hN : norm_le_lem w b ≠ 0) (h4 : w 4 < absDef w b)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticLtPred20 D w δ b ≤ X ^ 2) :
    tensor_liouville_eq_lem D w b ^ 4 * absDef w b ≤ X ^ 2 ∧ polynomial_rings_eq_lem_2 D w b * tensor_liouville_eq_lem D w b ≤ X := by
  have hem : IsCoreArithmeticEqPred w b = 1 := by
    unfold IsCoreArithmeticEqPred
    rw [ht 0, ht 1, max_self, div_self hN]
  have hnb : absDef w b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h4)
  have hp : coreArithmeticDef D w b = tensor_liouville_eq_lem D w b ^ 4 * absDef w b := by
    unfold coreArithmeticDef
    rw [hem, one_pow, one_pow, one_mul, mul_one, max_eq_left h4.le, pow_two, ← mul_assoc,
      mul_div_assoc, div_self hnb, mul_one]
  have hz := IsConvexMeasureExistsPred82
  unfold IsCoreArithmeticLtPred20 at hz
  refine ⟨?_, ?_⟩
  · rw [← hp]
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
  · have := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp this

theorem artin_galois_eq_lem_436 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (d : S.Dir)
    (htop : ∀ i, S.w d (a i) = norm_le_lem (S.w d) a) (coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0) :
    ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.polynomial_rings_lt_lem_158 (a k))
  intro i
  unfold norm_le_lem
  rw [hm]
  exact prime_spectrum_fin_place_log_height_ne_zero_lem (by simpa using coeff_ne_zero_of_val_lem i) (by simpa using coeff_ne_zero_of_val_lem m)
    (by rw [← S.size d, ← S.size d, htop, htop]) (by rw [S.prop_fld_810, S.prop_fld_810])

theorem artin_galois_eq_lem_4202 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (hN : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0)
    (hR : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
  refine artin_galois_eq_lem_748 S a _ _ ((a 0 ^ 4 - a 2 ^ 4) * a 2 ^ 4) hN
    (by rw [map_pow, hR, ← pow_mul]) ?_ (by ring) d
  have h2 : S.polynomial_rings_lt_lem_158 (a 2) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a := Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (a k)) (Finset.mem_univ 2)
  rw [map_mul, hR, map_pow, show 8 = 4 + 4 from rfl, pow_add]
  exact mul_le_mul_right (pow_le_pow_left' h2 4) _

theorem artin_galois_prop_lem_1182 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (hs : CoreArithmeticOneNs D a) (X : Γ)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir) (htop : ∀ i, S.w d (a i) = norm_le_lem (S.w d) a) (h_mem_hyp_3636 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : S.w d (a 0 ^ 8 - a 2 ^ 8) < norm_le_lem (S.w d) a ^ 8)
    (hB : tensor_liouville_eq_lem D (S.w d) a ^ 4 * (S.w d (a 0 ^ 8 - a 2 ^ 8) / norm_le_lem (S.w d) a ^ 8) ≤ X ^ 2)
    (hC : S.w d (mvpoly_poly_coeff_ne_zero_lem D a 0 2) / norm_le_lem (S.w d) a ^ 2 * tensor_liouville_eq_lem D (S.w d) a ≤ X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧
        S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := by rw [← h_mem_hyp_3636 0]; simpa using hs.ne 0
  have hN : norm_le_lem (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hs.ne 0
  have hM : norm_le_lem (S.w d) a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have h_lt_hyp_2154 : 0 < norm_le_lem (S.w d) a ^ 4 := zero_lt_iff.mpr hM
  have h_dvd_hyp_98 : norm_le_lem (S.w d) a ^ 8 = norm_le_lem (S.w d) a ^ 4 * norm_le_lem (S.w d) a ^ 4 := by rw [← pow_add]
  have h_eq_hyp_1778 : S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    rw [← map_pow]; exact artin_galois_eq_lem_4202 S a val_fld_4070 h1.2.1 d
  have hr : S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4 := by
    have := polynomial_rings_eq_of_mvpoly_poly_lem_560
    rw [h_eq_hyp_1778, h_dvd_hyp_98, ← pow_two] at this
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp this
  have h_step_hyp_3296 : ∀ i j, S.w d (a i ^ 4 - a j ^ 4) ≤ norm_le_lem (S.w d) a ^ 4 := fun i j => by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_pow, htop]
  have hPQ : S.w d (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem (S.w d) a ^ 4 := by
    have coreArithmeticDef_660 : a 0 ^ 4 - a 1 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 1 ^ 4 - a 2 ^ 4) := by ring
    have coreArithmeticDef_482 : a 1 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) := by ring
    by_cases hp : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_le_lem (S.w d) a ^ 4
    · have hq : ¬ S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4 := fun hq => hoff ⟨hp, hr, hq⟩
      have eq' : S.w d (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem (S.w d) a ^ 4 :=
        le_antisymm (h_step_hyp_3296 1 2) (not_lt.mp hq)
      refine ⟨?_, eq'⟩
      rw [coreArithmeticDef_660, Valuation.map_sub_eq_of_lt_right _ (by rw [eq']; exact hr), eq']
    · have eq' : S.w d (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem (S.w d) a ^ 4 :=
        le_antisymm (h_step_hyp_3296 0 1) (not_lt.mp hp)
      refine ⟨eq', ?_⟩
      rw [coreArithmeticDef_482, Valuation.map_sub_eq_of_lt_right _ (by rw [eq']; exact hr), eq']
  have hq : ∀ i j, S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) = S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j) / norm_le_lem (S.w d) a ^ 2 :=
    fun i j => by rw [map_div₀, map_mul, htop, htop, pow_two]
  have hep : ∀ i j, S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j) / norm_le_lem (S.w d) a ^ 2 ≤ tensor_liouville_eq_lem D (S.w d) a := fun i j => by
    unfold tensor_liouville_eq_lem
    exact div_le_div_of_nonneg_right (Finset.le_sup
      (f := fun q : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) (Finset.mem_univ (i, j))) zero_le
  have hA : S.w d e * (norm_le_lem (S.w d) a ^ 4 * norm_le_lem (S.w d) a ^ 4) ≤ tensor_liouville_eq_lem D (S.w d) a := by
    have l := artin_galois_prop_lem_3014 S a e he 0 1 (by decide) (h_mem_hyp_3636 0) (h_mem_hyp_3636 1) d
    have u := artin_galois_eq_lem_3686 S a hs.eq val_fld_4070 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d
    rw [map_mul, u, hPQ.1, hq, pow_two] at l
    rw [l]; exact hep 0 1
  have h_step_hyp_31332 : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 * tensor_liouville_eq_lem D (S.w d) a ≤ X := by
    have l := artin_galois_prop_lem_3014 S a e he 0 2 (by decide) (h_mem_hyp_3636 0) (h_mem_hyp_3636 2) d
    have u := artin_galois_eq_lem_10376 S a hs.eq val_fld_4070 h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d
    rw [map_mul, u, hq] at l
    rw [l]; exact hC
  have h_nat_deg_eq_hyp_30 : tensor_liouville_eq_lem D (S.w d) a ^ 4 * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 ≤
      X ^ 2 * (norm_le_lem (S.w d) a ^ 4 * norm_le_lem (S.w d) a ^ 4) := by
    rw [h_eq_hyp_1778, h_dvd_hyp_98] at hB
    have := mul_le_mul_left hB (norm_le_lem (S.w d) a ^ 4 * norm_le_lem (S.w d) a ^ 4)
    rwa [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hM hM)] at this
  simp only [map_mul, map_pow, hPQ.1, hPQ.2]
  generalize S.w d e = E at hA h_step_hyp_31332 h_nat_deg_eq_hyp_30 ⊢
  generalize S.w d (a 0 ^ 4 - a 2 ^ 4) = r at h_step_hyp_31332 h_nat_deg_eq_hyp_30 ⊢
  generalize tensor_liouville_eq_lem D (S.w d) a = p at hA h_step_hyp_31332 h_nat_deg_eq_hyp_30
  generalize norm_le_lem (S.w d) a ^ 4 = M at hA h_nat_deg_eq_hyp_30 h_lt_hyp_2154 hM ⊢
  constructor
  · have key : (E ^ 2 * M ^ 2 * r * M) ^ 2 * (M * M) = (E * (M * M)) ^ 4 * r ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have h2 : (E ^ 2 * M ^ 2 * r * M) ^ 2 * (M * M) ≤ X ^ 2 * (M * M) := by
      rw [key]
      exact le_trans (mul_le_mul_left (pow_le_pow_left' hA 4) _) h_nat_deg_eq_hyp_30
    have h3 := (le_div_iff₀ (mul_pos h_lt_hyp_2154 h_lt_hyp_2154)).mpr h2
    rw [mul_div_cancel_right₀ _ (mul_ne_zero hM hM)] at h3
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h3
  · calc E ^ 2 * M * r ^ 2 * M = (E * (M * M)) * (E * r ^ 2) := by
          simp only [pow_two]; ac_rfl
      _ ≤ p * (E * r ^ 2) := mul_le_mul_left hA _
      _ = E * r ^ 2 * p := mul_comm _ _
      _ ≤ X := h_step_hyp_31332

theorem artin_galois_prop_lem_948 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X)
    (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) (hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (h_eq_hyp_2426 : ∀ k, derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir)
    (s : Bool)
    (hr : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)))
    (hc : ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)) < 1)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (h_step_hyp_50910 : IsCoreArithmeticLePred184 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨hN, hE⟩ := artin_galois_eq_lem_9508 D (S.w d) a z hz (1, s)
  generalize hb : complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s) = b at hr hc IsConvexMeasureExistsPred82 h_step_hyp_50910 hN hE
  have hbv : (b 0 = a 0 ∧ b 1 = a 2 ∧ b 2 = a 1 ∧ b 3 = a 3) ∨
      (b 0 = a 1 ∧ b 1 = a 3 ∧ b 2 = a 0 ∧ b 3 = a 2) := by
    rw [← hb]; cases s <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
  have h_eq_hyp_322 : b 0 ^ 8 - b 1 ^ 8 = a 0 ^ 8 - a 2 ^ 8 := by
    rcases hbv with ⟨h0, h_eq_hyp_8490, -, -⟩ | ⟨h0, h_eq_hyp_8490, -, -⟩ <;> rw [h0, h_eq_hyp_8490]
    linear_combination (-1 : F) * hs.eq
  have heq : b 0 ^ 8 - b 1 ^ 8 = b 2 ^ 8 - b 3 ^ 8 := by
    rcases hbv with ⟨h0, h_eq_hyp_8490, h2, h3⟩ | ⟨h0, h_eq_hyp_8490, h2, h3⟩ <;> rw [h0, h_eq_hyp_8490, h2, h3]
    · linear_combination hs.eq
    · linear_combination (-1 : F) * hs.eq
  have polynomial_rings_eq_lem_496 : b 0 ≠ 0 := by
    rcases hbv with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [h0] <;> exact hs.ne _
  obtain ⟨core_arithmetic_eq_lem_7230, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := artin_galois_lt_lem_770 D (S.w d) (S.δ d) b polynomial_rings_eq_lem_496 heq hr hc
  have htop : ∀ i, S.w d (a i) = norm_le_lem (S.w d) a := by
    have e0 := core_arithmetic_eq_lem_7230 0
    have e1 := core_arithmetic_eq_lem_7230 1
    have e2 := core_arithmetic_eq_lem_7230 2
    have matrix_linear_eq_lem_9940 := core_arithmetic_eq_lem_7230 3
    rw [hN] at e0 e1 e2 matrix_linear_eq_lem_9940
    rcases hbv with ⟨h0, h_eq_hyp_8490, h2, h3⟩ | ⟨h0, h_eq_hyp_8490, h2, h3⟩ <;> rw [h0] at e0 <;> rw [h_eq_hyp_8490] at e1 <;>
      rw [h2] at e2 <;> rw [h3] at matrix_linear_eq_lem_9940 <;> intro i <;> fin_cases i
    exacts [e0, e2, e1, matrix_linear_eq_lem_9940, e2, e0, matrix_linear_eq_lem_9940, e1]
  have h_mem_hyp_3636 := artin_galois_eq_lem_436 S a d htop hs.ne
  have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := by rw [← h_mem_hyp_3636 0]; simpa using hs.ne 0
  have h_tot_deg_le_hyp_6 : norm_le_lem (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hs.ne 0
  have h4 : S.w d 4 < absDef (S.w d) b := by
    unfold absDef artinGaloisDef_44
    rw [h_eq_hyp_322, hN, lt_div_iff₀ (pow_pos (zero_lt_iff.mpr h_tot_deg_le_hyp_6) 8)]
    have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by
      have := S.small
      exact_mod_cast this
    have h_eq_hyp_5498 : S.polynomial_rings_lt_lem_158 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      calc S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 2 ≤ S.polynomial_rings_lt_lem_158 2 * 1 := mul_le_mul_right h2.le _
        _ = S.polynomial_rings_lt_lem_158 2 := mul_one _
        _ < 1 := h2
    have c : S.polynomial_rings_lt_lem_158 (4 * a 0 ^ 8) < S.polynomial_rings_lt_lem_158 ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
      rw [map_mul, map_pow, map_pow, h1.2.1, h_mem_hyp_3636 0, ← pow_mul]
      exact mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.mpr val_fld_4070) 8) h_eq_hyp_5498
    have := artin_galois_lt_lem_548 S c d
    rw [map_mul, map_pow, htop 0, ← artin_galois_eq_lem_4202 S a val_fld_4070 h1.2.1 d] at this
    exact this
  obtain ⟨val_fld_588, hZ2⟩ := artin_galois_le_lem_2088 D (S.w d) (S.δ d) b X core_arithmetic_eq_lem_7230
    (by rw [hN]; exact h_tot_deg_le_hyp_6) h4 IsConvexMeasureExistsPred82
  rw [hN] at polynomial_rings_eq_of_mvpoly_poly_lem_560
  rw [h_eq_hyp_322] at polynomial_rings_eq_of_mvpoly_poly_lem_560
  refine artin_galois_prop_lem_1182 S a hs X h1 e he d htop h_mem_hyp_3636 polynomial_rings_eq_of_mvpoly_poly_lem_560 ?_ ?_ hoff
  · unfold absDef artinGaloisDef_44 at val_fld_588
    rwa [hE, h_eq_hyp_322, hN] at val_fld_588
  · unfold polynomial_rings_eq_lem_2 at hZ2
    rw [hE, hN] at hZ2
    refine le_trans (mul_le_mul_left (div_le_div_of_nonneg_right ?_ zero_le) _) hZ2
    rcases hbv with ⟨h0, h_eq_hyp_8490, h2, h3⟩ | ⟨h0, h_eq_hyp_8490, h2, h3⟩
    · have ep' : mvpoly_poly_coeff_ne_zero_lem D b 0 1 = mvpoly_poly_coeff_ne_zero_lem D a 0 2 := by simp only [mvpoly_poly_coeff_ne_zero_lem, h0, h_eq_hyp_8490]
      rw [ep']; exact le_max_left _ _
    · have ep' : mvpoly_poly_coeff_ne_zero_lem D b 2 3 = mvpoly_poly_coeff_ne_zero_lem D a 0 2 := by simp only [mvpoly_poly_coeff_ne_zero_lem, h2, h3]
      rw [ep']; exact le_max_right _ _

theorem artin_galois_eq_lem_9470 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hs : w (x ^ 8 + y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · exfalso
    have hy : w y = N := by rw [← hm, max_eq_right h.le]
    have h_dvd_hyp_98 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [add_comm, Valuation.map_add_eq_of_lt_left _ h_dvd_hyp_98, map_pow, hy] at hs
    exact lt_irrefl _ hs
  · have hx : w x = N := by rw [← hm, h, max_self]
    refine ⟨hx, ?_⟩
    rw [← h]
    exact hx
  · exfalso
    have hx : w x = N := by rw [← hm, max_eq_left h.le]
    have h_dvd_hyp_98 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_left _ h_dvd_hyp_98, map_pow, hx] at hs
    exact lt_irrefl _ hs

theorem artin_galois_eq_lem_9354 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (N : Γ) (hN : norm_le_lem w b = N) (val_fld_4070 : N ≠ 0) (h : ¬ IsCoreArithmeticEqPred w b < 1) :
    max (w (b 0)) (w (b 1)) = N := by
  have h0 : w (b 0) ≤ norm_le_lem w b := Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ 0)
  have h1 : w (b 1) ≤ norm_le_lem w b := Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ 1)
  rw [hN] at h0 h1
  refine le_antisymm (max_le h0 h1) (not_lt.mp fun hlt => h ?_)
  rw [IsCoreArithmeticEqPred, hN]
  exact (div_lt_one₀ (zero_lt_iff.mpr val_fld_4070)).mpr hlt

theorem artin_galois_ne_zero_lem_446 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) : norm_le_lem w a ≠ 0 := by
  intro h0
  have h : w (a 0) ≤ norm_le_lem w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0)
  rw [h0] at h
  exact ha ((Valuation.zero_iff _).mp (le_antisymm h zero_le))

theorem artin_galois_le_lem_2472 (A M r tensor_liouville_eq_lem X p q : Γ) (hM : M ≠ 0) (hp : p ≤ M) (hq : q ≤ M)
    (h1 : A * M ^ 2 ≤ tensor_liouville_eq_lem) (h2 : tensor_liouville_eq_lem ^ 4 * (r ^ 2 / M ^ 2) ≤ X ^ 2) :
    A ^ 2 * p ^ 2 * q * r ≤ X ∧ A ^ 2 * p * q ^ 2 * r ≤ X := by
  have e : (A * M ^ 2) ^ 4 * (r ^ 2 / M ^ 2) = (A ^ 2 * M ^ 2 * M * r) ^ 2 := by
    rw [← mul_div_assoc, div_eq_iff (pow_ne_zero 2 hM)]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have k : A ^ 2 * M ^ 2 * M * r ≤ X := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp ?_
    rw [← e]
    exact le_trans (mul_le_mul_left (pow_le_pow_left' h1 4) _) h2
  refine ⟨le_trans ?_ k, le_trans ?_ k⟩
  · exact mul_le_mul_left (mul_le_mul' (mul_le_mul_right (pow_le_pow_left' hp 2) _) hq) r
  · calc A ^ 2 * p * q ^ 2 * r ≤ A ^ 2 * M * M ^ 2 * r :=
        mul_le_mul_left (mul_le_mul' (mul_le_mul_right hp _) (pow_le_pow_left' hq 2)) r
      _ = A ^ 2 * M ^ 2 * M * r := by rw [mul_right_comm (A ^ 2) M]

theorem artin_galois_prop_lem_1172 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X)
    (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) (hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (h_eq_hyp_2426 : ∀ k, derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir)
    (s : Bool)
    (hr : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)))
    (hc : ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) < 1)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (h_step_hyp_50910 : IsCoreArithmeticLePred184 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hu : S.w d (algebraMap K F z) = 1 := artin_galois_eq_lem_2634 (S.w d) hz'
  have heq := hs.eq
  have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := artin_galois_ne_zero_lem_446 S.polynomial_rings_lt_lem_158 a (hs.ne 0)
  obtain ⟨h_le_hyp_4490, h_closed_hyp_24⟩ := artin_galois_eq_lem_9508 D (S.w d) a z hz (2, s)
  have h_abs_le_hyp_118 : norm_le_lem (S.w d) (core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s))) = norm_le_lem (S.w d) a := by
    cases s
    · exact (artin_galois_eq_lem_9508 D (S.w d) a z hz (2, true)).1
    · have e : core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, true)) = complex_analytic_eq_lem_4 a (algebraMap K F z) (2, false) := by
        funext i
        fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
      rw [e]
      exact (artin_galois_eq_lem_9508 D (S.w d) a z hz (2, false)).1
  obtain ⟨N, h_step_hyp_57466⟩ : ∃ N, norm_le_lem (S.w d) a = N := ⟨_, rfl⟩
  rw [h_step_hyp_57466] at h_le_hyp_4490 h_abs_le_hyp_118 hoff
  have h_tot_deg_le_hyp_6 : N ≠ 0 := h_step_hyp_57466 ▸ artin_galois_ne_zero_lem_446 (S.w d) a (hs.ne 0)
  have hr' : IsCoreArithmeticEqPred (S.w d) (core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s))) = 1 ∧
      absDef (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) < 1 := by
    have h := hr
    unfold CombinatoricsGraphNs72 at h
    rw [if_neg hc] at h
    exact ⟨h.1, h.2.1⟩
  have hm1 := artin_galois_eq_lem_9354 (S.w d) _ N h_le_hyp_4490 h_tot_deg_le_hyp_6 hc
  have hem : IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) = 1 := by
    rw [IsCoreArithmeticEqPred, h_le_hyp_4490, hm1, div_self h_tot_deg_le_hyp_6]
  have matrix_linear_eq_zero_lem_508 : max (S.w d (core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) 0))
      (S.w d (core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) 1)) = N := by
    have h := hr'.1
    rw [IsCoreArithmeticEqPred, h_abs_le_hyp_118, div_eq_one_iff_eq h_tot_deg_le_hyp_6] at h
    exact h
  have h_step_hyp_260 : max (S.w d (a 0)) (S.w d (a 3)) = N ∧ max (S.w d (a 1)) (S.w d (a 2)) = N ∧
      artinGaloisDef_44 (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) = a 1 ^ 8 + a 2 ^ 8 := by
    cases s
    · have e0 : complex_analytic_eq_lem_4 a (algebraMap K F z) (2, false) 0 = a 0 := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
      have e1 : complex_analytic_eq_lem_4 a (algebraMap K F z) (2, false) 1 = algebraMap K F z * a 3 := by
        simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
      have e2 : core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, false)) 0 = a 2 := by
        simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
      have matrix_linear_eq_lem_9940 : core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, false)) 1 = algebraMap K F z * a 1 := by
        simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
      rw [e0, e1, map_mul, hu, one_mul] at hm1
      rw [e2, matrix_linear_eq_lem_9940, map_mul, hu, one_mul] at matrix_linear_eq_zero_lem_508
      refine ⟨hm1, by rw [max_comm]; exact matrix_linear_eq_zero_lem_508, ?_⟩
      rw [artinGaloisDef_44, e0, e1]
      linear_combination heq - a 3 ^ 8 * hz'
    · have e0 : complex_analytic_eq_lem_4 a (algebraMap K F z) (2, true) 0 = a 2 := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
      have e1 : complex_analytic_eq_lem_4 a (algebraMap K F z) (2, true) 1 = algebraMap K F z * a 1 := by
        simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
      have e2 : core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, true)) 0 = a 0 := by
        simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
      have matrix_linear_eq_lem_9940 : core_arithmetic_prop_lem_170 (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, true)) 1 = algebraMap K F z * a 3 := by
        simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
      rw [e0, e1, map_mul, hu, one_mul] at hm1
      rw [e2, matrix_linear_eq_lem_9940, map_mul, hu, one_mul] at matrix_linear_eq_zero_lem_508
      refine ⟨matrix_linear_eq_zero_lem_508, by rw [max_comm]; exact hm1, ?_⟩
      rw [artinGaloisDef_44, e0, e1]
      linear_combination (-a 1 ^ 8) * hz'
  obtain ⟨hA, hB, hbe⟩ := h_step_hyp_260
  have h_step_hyp_19510 : S.w d (a 1 ^ 8 + a 2 ^ 8) = S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 :=
    artin_galois_eq_lem_4878 S a heq val_fld_4070 h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d
  have h_step_hyp_32704 : absDef (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) =
      S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 := by
    rw [absDef, h_le_hyp_4490, hbe, h_step_hyp_19510]
  have hnb : S.w d (a 1 ^ 8 + a 2 ^ 8) < N ^ 8 := by
    have h := hr'.2
    rw [h_step_hyp_32704, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ h_tot_deg_le_hyp_6)), ← h_step_hyp_19510] at h
    exact h
  obtain ⟨h_step_hyp_30480, h_step_hyp_43548⟩ := artin_galois_eq_lem_9470 (S.w d) (a 1) (a 2) N hB hnb
  obtain ⟨h0d, h_step_hyp_42088⟩ :=
    artin_galois_eq_lem_9470 (S.w d) (a 0) (a 3) N hA (by rw [heq]; exact hnb)
  have core_arithmetic_eq_lem_7230 : ∀ i, S.w d (a i) = N := by
    intro i
    fin_cases i
    exacts [h0d, h_step_hyp_30480, h_step_hyp_43548, h_step_hyp_42088]
  have h4 : ∀ i, S.w d (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, core_arithmetic_eq_lem_7230 i]
  have hRs : S.w d (a 1 ^ 4 - a 2 ^ 4) < N ^ 4 := by
    have h := hnb
    rw [h_step_hyp_19510, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at h
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  have h_abs_le_hyp_186 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub _ _ _).trans (max_le (h4 0).le (h4 1).le)
  have h_step_hyp_35234 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub _ _ _).trans (max_le (h4 0).le (h4 2).le)
  have h_eq_hyp_4996 : S.w d (a 0 ^ 4 - a 1 ^ 4) = N ^ 4 := by
    by_contra coeff_ne_zero_of_val_lem
    have hPl : S.w d (a 0 ^ 4 - a 1 ^ 4) < N ^ 4 := lt_of_le_of_ne h_abs_le_hyp_186 coeff_ne_zero_of_val_lem
    have h_step_hyp_33862 : S.w d (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 :=
      le_antisymm h_step_hyp_35234 (not_lt.mp fun h_step_hyp_27298 => hoff ⟨hPl, h_step_hyp_27298, hRs⟩)
    have e : a 0 ^ 4 - a 1 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) + -(a 1 ^ 4 - a 2 ^ 4) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, h_step_hyp_33862]; exact hRs), h_step_hyp_33862]
      at coeff_ne_zero_of_val_lem
    exact coeff_ne_zero_of_val_lem rfl
  obtain ⟨⟨i, j, hij, matrix_linear_eq_zero_lem_1390, hj0⟩, -, -⟩ := artin_galois_exists_lem_212 S.polynomial_rings_lt_lem_158 a h_step_hyp_18170
  have h_ne_hyp_138 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hE : S.w d e * (N ^ 4) ^ 2 ≤ tensor_liouville_eq_lem D (S.w d) a := by
    have h := artin_galois_prop_lem_3014 S a e he i j h_ne_hyp_138 matrix_linear_eq_zero_lem_1390 hj0 d
    rw [map_mul, artin_galois_eq_lem_3686 S a heq val_fld_4070 h1.1 i j hij d, h_eq_hyp_4996, map_div₀, map_mul,
      core_arithmetic_eq_lem_7230 i, core_arithmetic_eq_lem_7230 j] at h
    rw [h, tensor_liouville_eq_lem, h_step_hyp_57466, ← pow_two]
    exact div_le_div_of_nonneg_right
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
        (Finset.mem_univ (i, j))) zero_le
  have h_step_hyp_60864 : S.polynomial_rings_lt_lem_158 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have h_step_hyp_45880 : S.polynomial_rings_lt_lem_158 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    calc S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 2 ≤ S.polynomial_rings_lt_lem_158 2 * 1 := mul_le_mul_right h_step_hyp_60864.le _
      _ < 1 := by rw [mul_one]; exact h_step_hyp_60864
  have h_eq_hyp_2556 : S.polynomial_rings_lt_lem_158 (4 * a 0 ^ 8) < S.polynomial_rings_lt_lem_158 ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    have ha : S.polynomial_rings_lt_lem_158 (a 0) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a := Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (a k)) (Finset.mem_univ 0)
    rw [map_mul, map_pow, map_pow, h1.2.2, ← pow_mul]
    calc S.polynomial_rings_lt_lem_158 4 * S.polynomial_rings_lt_lem_158 (a 0) ^ 8 ≤ S.polynomial_rings_lt_lem_158 4 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ (4 * 2) :=
          mul_le_mul_right (pow_le_pow_left' ha _) _
      _ < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ (4 * 2) := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ val_fld_4070)) h_step_hyp_45880
  have hlt := artin_galois_lt_lem_548 S h_eq_hyp_2556 d
  rw [map_mul, map_pow, map_pow, h0d] at hlt
  have hr0 : S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have h_step_hyp_55092 : S.w d 4 ≤ S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 :=
    (le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ h_tot_deg_le_hyp_6))).mpr hlt.le
  have h_ne_zero_hyp_1982 : S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 ≠ 0 := div_ne_zero hr0 (pow_ne_zero _ h_tot_deg_le_hyp_6)
  have hZ2 : coreArithmeticDef D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) ≤ X ^ 2 := by
    have h := IsConvexMeasureExistsPred82
    unfold IsCoreArithmeticLtPred20 at h
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h
  rw [coreArithmeticDef, hem, h_closed_hyp_24, h_step_hyp_32704, one_pow, one_pow, mul_one, one_mul, max_eq_left h_step_hyp_55092,
    pow_two (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8), ← mul_assoc,
    mul_div_cancel_right₀ _ h_ne_zero_hyp_1982, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at hZ2
  have hF := artin_galois_le_lem_2472 (S.w d e) (N ^ 4) (S.w d (a 1 ^ 4 - a 2 ^ 4))
    (tensor_liouville_eq_lem D (S.w d) a) X _ _ (pow_ne_zero _ h_tot_deg_le_hyp_6) h_abs_le_hyp_186 h_step_hyp_35234 hE hZ2
  simp only [map_mul, map_pow]
  exact hF

theorem artin_galois_eq_lem_8036 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hP : w (a 0 ^ 4 - a 1 ^ 4) < norm_le_lem w a ^ 4) (hR : w (a 0 ^ 4 - a 2 ^ 4) < norm_le_lem w a ^ 4) :
    ∀ i, w (a i) = norm_le_lem w a := by
  have hle : ∀ i, w (a i) ≤ norm_le_lem w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have combinatoricsGraphDef_88 : ∀ (n : ℕ) (x : F), n ≠ 0 → w (x ^ n) = norm_le_lem w a ^ n → w x = norm_le_lem w a := by
    intro n x hn h
    rw [map_pow] at h
    exact le_antisymm (le_of_pow_le_pow_left₀ hn zero_le h.le)
      (le_of_pow_le_pow_left₀ hn zero_le h.ge)
  have tr : ∀ x y : F, w (y ^ 4 - x ^ 4) < norm_le_lem w a ^ 4 → w x = norm_le_lem w a → w y = norm_le_lem w a := by
    intro x y h hx
    apply combinatoricsGraphDef_88 4 y (by norm_num)
    have h_le_hyp_7894 : w (x ^ 4) = norm_le_lem w a ^ 4 := by rw [map_pow, hx]
    rw [Valuation.map_eq_of_sub_lt w (by rw [h_le_hyp_7894]; exact h), h_le_hyp_7894]
  have matrix_linear_eq_lem_2540 : ∀ x y : F, w (x - y) = w (y - x) := fun x y => by
    rw [← Valuation.map_neg, neg_sub]
  have hP' : w (a 1 ^ 4 - a 0 ^ 4) < norm_le_lem w a ^ 4 := by rw [matrix_linear_eq_lem_2540]; exact hP
  have hR' : w (a 2 ^ 4 - a 0 ^ 4) < norm_le_lem w a ^ 4 := by rw [matrix_linear_eq_lem_2540]; exact hR
  have h0 : w (a 0) = norm_le_lem w a := by
    by_contra h0
    have h1 : w (a 1) ≠ norm_le_lem w a := fun h => h0 (tr _ _ hP h)
    have h2 : w (a 2) ≠ norm_le_lem w a := fun h => h0 (tr _ _ hR h)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => w (a k))
    have hk' : norm_le_lem w a = w (a k) := hk
    have lt : ∀ i, w (a i) ≠ norm_le_lem w a → w (a i ^ 8) < norm_le_lem w a ^ 8 := fun i hi => by
      rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle i) hi) zero_le (by norm_num)
    fin_cases k
    · exact h0 hk'.symm
    · exact h1 hk'.symm
    · exact h2 hk'.symm
    · have matrix_linear_eq_lem_9940 : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by rw [← heq]; ring
      have h3 : w (a 3 ^ 8) = norm_le_lem w a ^ 8 := by rw [map_pow]; exact congrArg (· ^ 8) hk'.symm
      have : w (a 3 ^ 8) < norm_le_lem w a ^ 8 := by
        rw [matrix_linear_eq_lem_9940]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
          (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt 1 h1) (lt 2 h2)))
            (lt 0 h0))
      exact absurd h3 (ne_of_lt this)
  have h1 : w (a 1) = norm_le_lem w a := tr _ _ hP' h0
  have h2 : w (a 2) = norm_le_lem w a := tr _ _ hR' h0
  have hN : norm_le_lem w a ≠ 0 := by
    intro h
    rw [h] at hP
    simp at hP
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · show w (a 3) = norm_le_lem w a
    apply combinatoricsGraphDef_88 8 _ (by norm_num)
    have h_eq_hyp_7938 : w (a 2 ^ 8) = norm_le_lem w a ^ 8 := by rw [map_pow, h2]
    have hS : w (a 0 ^ 4 + a 1 ^ 4) ≤ norm_le_lem w a ^ 4 := by
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_pow]
      · exact pow_le_pow_left' (hle 0) 4
      · exact pow_le_pow_left' (hle 1) 4
    have matrix_linear_eq_lem_9940 : a 3 ^ 8 - a 2 ^ 8 = -((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4)) := by
      linear_combination heq
    have hlt : w (a 3 ^ 8 - a 2 ^ 8) < w (a 2 ^ 8) := by
      rw [matrix_linear_eq_lem_9940, Valuation.map_neg, map_mul, h_eq_hyp_7938, show 8 = 4 + 4 from rfl, pow_add]
      calc w (a 0 ^ 4 - a 1 ^ 4) * w (a 0 ^ 4 + a 1 ^ 4)
          ≤ w (a 0 ^ 4 - a 1 ^ 4) * norm_le_lem w a ^ 4 := mul_le_mul' le_rfl hS
        _ < norm_le_lem w a ^ 4 * norm_le_lem w a ^ 4 :=
          mul_lt_mul_of_pos_right hP (zero_lt_iff.mpr (pow_ne_zero _ hN))
    rw [Valuation.map_eq_of_sub_lt w hlt, h_eq_hyp_7938]

theorem artin_galois_eq_lem_3916 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0) (d : S.Dir)
    (h : ∀ i, S.w d (a i) = norm_le_lem (S.w d) a) : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
  have e : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = S.polynomial_rings_lt_lem_158 (a 0) := fun i =>
    prime_spectrum_fin_place_log_height_ne_zero_lem (by simpa using coeff_ne_zero_of_val_lem i) (by simpa using coeff_ne_zero_of_val_lem 0)
      (by rw [← S.size d, ← S.size d, h, h]) (by rw [S.prop_fld_810, S.prop_fld_810])
  intro i
  rw [e i]
  unfold norm_le_lem
  exact le_antisymm (Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (a k)) (Finset.mem_univ 0))
    (Finset.sup_le fun k _ => (e k).le)

theorem artin_galois_eq_lem_4618 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (e Y : F) (d : S.Dir) (i j : Fin 4)
    (coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0) (htop : ∀ i, S.w d (a i) = norm_le_lem (S.w d) a)
    (hl : S.w d (e * (a i ^ 8 + a j ^ 8)) = S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)))
    (hu : S.w d (a i ^ 8 + a j ^ 8) = S.w d Y ^ 2) :
    S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j) = S.w d e * S.w d Y ^ 2 * norm_le_lem (S.w d) a ^ 2 := by
  have e1 : mvpoly_poly_coeff_ne_zero_lem D a i j = mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) * (a i * a j) := by
    rw [div_mul_cancel₀ _ (mul_ne_zero (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j))]
  rw [e1, map_mul, ← hl]
  simp only [map_mul, htop, hu, sq, mul_assoc]

theorem artin_galois_prop_lem_3032 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (X : Γ) (hs : CoreArithmeticOneNs D a) (val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir) (s : Bool) (core_arithmetic_eq_lem_7230 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (htop : ∀ i, S.w d (a i) = norm_le_lem (S.w d) a)
    (hnx : polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)) *
      tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have coeff_ne_zero_of_val_lem := hs.ne
  have heq := hs.eq
  have hN : norm_le_lem (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using coeff_ne_zero_of_val_lem 0
  have hM : 0 < norm_le_lem (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_eq_hyp_5522 := artin_galois_eq_lem_9508 D (S.w d) a z hz (0, s)
  rw [h_eq_hyp_5522.2] at hnx
  have h_eq_hyp_2554 := artin_galois_eq_lem_4618 S a e _ d 0 1 coeff_ne_zero_of_val_lem htop
    (artin_galois_prop_lem_3014 S a e he 0 1 (by decide) (core_arithmetic_eq_lem_7230 0) (core_arithmetic_eq_lem_7230 1) d)
    (artin_galois_eq_lem_3686 S a heq val_fld_4070 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have h_eq_hyp_9646 := artin_galois_eq_lem_4618 S a e _ d 0 2 coeff_ne_zero_of_val_lem htop
    (artin_galois_prop_lem_3014 S a e he 0 2 (by decide) (core_arithmetic_eq_lem_7230 0) (core_arithmetic_eq_lem_7230 2) d)
    (artin_galois_eq_lem_10376 S a heq val_fld_4070 h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d)
  have det_prime_val_ne_zero_lem := artin_galois_eq_lem_4618 S a e _ d 1 2 coeff_ne_zero_of_val_lem htop
    (artin_galois_prop_lem_3014 S a e he 1 2 (by decide) (core_arithmetic_eq_lem_7230 1) (core_arithmetic_eq_lem_7230 2) d)
    (artin_galois_eq_lem_4878 S a heq val_fld_4070 h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d)
  have hep : ∀ q : Fin 4 × Fin 4,
      S.w d (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) ≤ tensor_liouville_eq_lem D (S.w d) a * norm_le_lem (S.w d) a ^ 2 := by
    intro q
    unfold tensor_liouville_eq_lem
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) (Finset.mem_univ q)
  have hnn : S.w d (mvpoly_poly_coeff_ne_zero_lem D a 0 1) ≤
      polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)) * norm_le_lem (S.w d) a ^ 2 := by
    unfold polynomial_rings_eq_lem_2
    rw [h_eq_hyp_5522.1, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    cases s <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, mvpoly_poly_coeff_ne_zero_lem]
  have hA := le_of_mul_le_mul_right (h_eq_hyp_2554 ▸ hnn) hM
  have hB := le_of_mul_le_mul_right (h_eq_hyp_9646 ▸ hep (0, 2)) hM
  have hC := le_of_mul_le_mul_right (det_prime_val_ne_zero_lem ▸ hep (1, 2)) hM
  apply le_of_pow_le_pow_left₀ two_ne_zero zero_le
  calc S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2
      = (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) ^ 2 *
          ((S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) *
            (S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2)) := by
        simp only [map_mul, pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)) ^ 2 * (tensor_liouville_eq_lem D (S.w d) a * tensor_liouville_eq_lem D (S.w d) a) :=
        mul_le_mul' (pow_le_pow_left' hA 2) (mul_le_mul' hB hC)
    _ = (polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)) * tensor_liouville_eq_lem D (S.w d) a) ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ X ^ 2 := pow_le_pow_left' hnx 2


theorem artin_galois_eq_lem_9106 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hbe : artinGaloisDef_44 b ≠ 0) :
    coreArithmeticDef_576 D δ b = b 3 ^ 5 * lam D b / b 1 ^ 5 *
      ((((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
        ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) +
        (b 2 / b 3) ^ 7 *
          (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3)))) := by
  have h2 : (2 : F) ≠ 0 := by
    have : (algebraMap K F 2) ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hg : artinGaloisDef_44 b / b 3 ^ 8 = (b 2 / b 3) ^ 8 - 1 := by
    unfold artinGaloisDef_44
    field_simp
    linear_combination heq
  have h_step_hyp_46502 : artinGaloisDef_44 b = ((b 2 / b 3) ^ 8 - 1) * b 3 ^ 8 := by
    rw [← hg, div_mul_cancel₀ _ (pow_ne_zero _ h3)]
  have hD : D ((b 2 / b 3) ^ 8 - 1) = 8 * (b 2 / b 3) ^ 7 * D (b 2 / b 3) := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have hB : (b 2 / b 3) ^ 8 - 1 ≠ 0 := by
    rw [← hg]
    exact div_ne_zero hbe (pow_ne_zero _ h3)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  unfold coreArithmeticDef_576 symbol
  rw [hg, hD, h_step_hyp_46502]
  generalize δ ((b 2 / b 3) ^ 8 - 1) = u1
  generalize δ (b 1 / b 3) = core_arithmetic_eq_lem_20322
  generalize δ (b 2 / b 3) = wittMvpolyPolyDef_84
  generalize D (b 1 / b 3) = u4
  generalize D (b 2 / b 3) = h_lt_hyp_1872
  generalize b 2 / b 3 = B at hB ⊢
  field_simp
  ring

theorem artin_galois_eq_lem_5130 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    polynomial_rings_eq_lem D δ b 0 = b 3 ^ 3 * (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3))) +
      4 * b 3 ^ 2 * (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
        D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) := by
  have hq : ∀ x, D (x / b 3) = (b 3 * D x - x * D (b 3)) / b 3 ^ 2 := fun x => by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  unfold polynomial_rings_eq_lem mvpolyPolyMvpolyDef
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Function.comp_apply, hq]
  have matrix_linear_eq_lem_9940 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  simp only [Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, matrix_linear_eq_lem_9940,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  generalize δ (b 1 / b 3) = core_arithmetic_eq_lem_20322
  generalize δ (b 2 / b 3) = wittMvpolyPolyDef_84
  field_simp
  ring

theorem artin_galois_prop_lem_782 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hbe : artinGaloisDef_44 b ≠ 0) (hN : ∀ i, w (b i) = N) (r : F)
    (hr : r = (((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
            D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3)
    (h_prod_mem_hyp_4 : w r < w ((b 2 / b 3) ^ 7 * polynomial_rings_eq_lem D δ b 0 / b 3 ^ 3)) :
    w (coreArithmeticDef_576 D δ b) * N ^ 3 = w (lam D b) * w (polynomial_rings_eq_lem D δ b 0) := by
  have val_fld_4070 : N ≠ 0 := by rw [← hN 3]; simpa using h3
  have hB : w (b 2 / b 3) = 1 := by rw [map_div₀, hN, hN, div_self val_fld_4070]
  have h31 : w (b 3 / b 1) = 1 := by rw [map_div₀, hN, hN, div_self val_fld_4070]
  have key : (((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
      4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) +
      (b 2 / b 3) ^ 7 * (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3))) =
      (b 2 / b 3) ^ 7 * polynomial_rings_eq_lem D δ b 0 / b 3 ^ 3 + r := by
    rw [hr, artin_galois_eq_lem_5130 D δ b h3]
    field_simp
    ring
  have eA : b 3 ^ 5 * lam D b / b 1 ^ 5 = (b 3 / b 1) ^ 5 * lam D b := by
    field_simp
  have core_arithmetic_le_lem_5014 : (b 2 / b 3) ^ 7 * polynomial_rings_eq_lem D δ b 0 / b 3 ^ 3 * b 3 ^ 3 = (b 2 / b 3) ^ 7 * polynomial_rings_eq_lem D δ b 0 := by
    field_simp
  rw [artin_galois_eq_lem_9106 D δ b heq h1 h3 hbe, key, eA, map_mul, map_mul, map_pow, h31,
    one_pow, one_mul, Valuation.map_add_eq_of_lt_left _ h_prod_mem_hyp_4, mul_assoc, ← hN 3, ← map_pow,
    ← map_mul, core_arithmetic_le_lem_5014, map_mul, map_pow, hB, one_pow, one_mul]

theorem artin_galois_eq_lem_816 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : mvpoly_poly_coeff_ne_zero_lem D a i j = - mvpoly_poly_coeff_ne_zero_lem D a j i := by
  unfold mvpoly_poly_coeff_ne_zero_lem
  ring

theorem artin_galois_prop_lem_2358 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (hs : CoreArithmeticOneNs D a)
    (val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir) (core_arithmetic_eq_lem_7230 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (htop : ∀ i, S.w d (a i) = norm_le_lem (S.w d) a) (q : Fin 4 × Fin 4) :
    S.w d (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) ≤ S.w d e * max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2)
      (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2)) (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * norm_le_lem (S.w d) a ^ 2 := by
  have coeff_ne_zero_of_val_lem := hs.ne
  have heq := hs.eq
  have h_eq_hyp_2554 := artin_galois_eq_lem_4618 S a e _ d 0 1 coeff_ne_zero_of_val_lem htop
    (artin_galois_prop_lem_3014 S a e he 0 1 (by decide) (core_arithmetic_eq_lem_7230 0) (core_arithmetic_eq_lem_7230 1) d)
    (artin_galois_eq_lem_3686 S a heq val_fld_4070 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have h_eq_hyp_918 := artin_galois_eq_lem_4618 S a e _ d 2 3 coeff_ne_zero_of_val_lem htop
    (artin_galois_prop_lem_3014 S a e he 2 3 (by decide) (core_arithmetic_eq_lem_7230 2) (core_arithmetic_eq_lem_7230 3) d)
    (artin_galois_eq_lem_3686 S a heq val_fld_4070 h1.1 2 3 (Or.inr ⟨rfl, rfl⟩) d)
  have h_eq_hyp_9646 := artin_galois_eq_lem_4618 S a e _ d 0 2 coeff_ne_zero_of_val_lem htop
    (artin_galois_prop_lem_3014 S a e he 0 2 (by decide) (core_arithmetic_eq_lem_7230 0) (core_arithmetic_eq_lem_7230 2) d)
    (artin_galois_eq_lem_10376 S a heq val_fld_4070 h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d)
  have h_eq_hyp_8284 := artin_galois_eq_lem_4618 S a e _ d 1 3 coeff_ne_zero_of_val_lem htop
    (artin_galois_prop_lem_3014 S a e he 1 3 (by decide) (core_arithmetic_eq_lem_7230 1) (core_arithmetic_eq_lem_7230 3) d)
    (artin_galois_eq_lem_10376 S a heq val_fld_4070 h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
  have det_prime_val_ne_zero_lem := artin_galois_eq_lem_4618 S a e _ d 1 2 coeff_ne_zero_of_val_lem htop
    (artin_galois_prop_lem_3014 S a e he 1 2 (by decide) (core_arithmetic_eq_lem_7230 1) (core_arithmetic_eq_lem_7230 2) d)
    (artin_galois_eq_lem_4878 S a heq val_fld_4070 h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d)
  have h_eq_hyp_3322 := artin_galois_eq_lem_4618 S a e _ d 0 3 coeff_ne_zero_of_val_lem htop
    (artin_galois_prop_lem_3014 S a e he 0 3 (by decide) (core_arithmetic_eq_lem_7230 0) (core_arithmetic_eq_lem_7230 3) d)
    (artin_galois_eq_lem_4878 S a heq val_fld_4070 h1.2.2 0 3 (Or.inr ⟨rfl, rfl⟩) d)
  have matrix_linear_eq_lem_2540 : ∀ i j, S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j) = S.w d (mvpoly_poly_coeff_ne_zero_lem D a j i) := fun i j => by
    rw [artin_galois_eq_lem_816 D a i j, Valuation.map_neg]
  have IsConvexMeasureLtPred50 : S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 * norm_le_lem (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * norm_le_lem (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_trans (le_max_left _ _) (le_max_left _ _))) le_rfl
  have h_le_hyp_9428 : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 * norm_le_lem (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * norm_le_lem (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_trans (le_max_right _ _) (le_max_left _ _))) le_rfl
  have bQ : S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 * norm_le_lem (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * norm_le_lem (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_max_right _ _)) le_rfl
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j
  all_goals first
    | (show S.w d (mvpoly_poly_coeff_ne_zero_lem D a 0 0) ≤ _; simp [mvpoly_poly_coeff_ne_zero_lem])
    | (show S.w d (mvpoly_poly_coeff_ne_zero_lem D a 0 1) ≤ _; rw [h_eq_hyp_2554]; exact IsConvexMeasureLtPred50)
    | (show S.w d (mvpoly_poly_coeff_ne_zero_lem D a 0 2) ≤ _; rw [h_eq_hyp_9646]; exact h_le_hyp_9428)
    | (show S.w d (mvpoly_poly_coeff_ne_zero_lem D a 0 3) ≤ _; rw [h_eq_hyp_3322]; exact bQ)
    | (show S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 0) ≤ _; rw [matrix_linear_eq_lem_2540, h_eq_hyp_2554]; exact IsConvexMeasureLtPred50)
    | (show S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 1) ≤ _; simp [mvpoly_poly_coeff_ne_zero_lem])
    | (show S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 2) ≤ _; rw [det_prime_val_ne_zero_lem]; exact bQ)
    | (show S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3) ≤ _; rw [h_eq_hyp_8284]; exact h_le_hyp_9428)
    | (show S.w d (mvpoly_poly_coeff_ne_zero_lem D a 2 0) ≤ _; rw [matrix_linear_eq_lem_2540, h_eq_hyp_9646]; exact h_le_hyp_9428)
    | (show S.w d (mvpoly_poly_coeff_ne_zero_lem D a 2 1) ≤ _; rw [matrix_linear_eq_lem_2540, det_prime_val_ne_zero_lem]; exact bQ)
    | (show S.w d (mvpoly_poly_coeff_ne_zero_lem D a 2 2) ≤ _; simp [mvpoly_poly_coeff_ne_zero_lem])
    | (show S.w d (mvpoly_poly_coeff_ne_zero_lem D a 2 3) ≤ _; rw [h_eq_hyp_918]; exact IsConvexMeasureLtPred50)
    | (show S.w d (mvpoly_poly_coeff_ne_zero_lem D a 3 0) ≤ _; rw [matrix_linear_eq_lem_2540, h_eq_hyp_3322]; exact bQ)
    | (show S.w d (mvpoly_poly_coeff_ne_zero_lem D a 3 1) ≤ _; rw [matrix_linear_eq_lem_2540, h_eq_hyp_8284]; exact h_le_hyp_9428)
    | (show S.w d (mvpoly_poly_coeff_ne_zero_lem D a 3 2) ≤ _; rw [matrix_linear_eq_lem_2540, h_eq_hyp_918]; exact IsConvexMeasureLtPred50)
    | (show S.w d (mvpoly_poly_coeff_ne_zero_lem D a 3 3) ≤ _; simp [mvpoly_poly_coeff_ne_zero_lem])

theorem artin_galois_prop_lem_930 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (hs : CoreArithmeticOneNs D a) (val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir) (s : Bool) (core_arithmetic_eq_lem_7230 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (htop : ∀ i, S.w d (a i) = norm_le_lem (S.w d) a) (b : Fin 4 → F)
    (hb : b = complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s))
    (hnn : polynomial_rings_eq_lem_2 D (S.w d) b < tensor_liouville_eq_lem D (S.w d) b)
    (hmi : S.w d (polynomial_rings_eq_lem D (S.δ d) b 0) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) * norm_le_lem (S.w d) a ^ 3)
    (h_prod_mem_hyp_4 : S.w d ((((b 2 / b 3) ^ 4 - 1) + (S.δ d ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * S.δ d (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (S.δ d (b 2) -
            (b 2 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 2 / b 3))) -
            D (b 2 / b 3) * (S.δ d (b 1) -
              (b 1 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 1 / b 3))))) / b 3 ^ 3) <
      S.w d ((b 2 / b 3) ^ 7 * polynomial_rings_eq_lem D (S.δ d) b 0 / b 3 ^ 3)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
      S.w d (coreArithmeticDef_576 D (S.δ d) b) := by
  have coeff_ne_zero_of_val_lem := hs.ne
  have heq := hs.eq
  have hN : norm_le_lem (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using coeff_ne_zero_of_val_lem 0
  have hM : 0 < norm_le_lem (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_eq_hyp_5522 := artin_galois_eq_lem_9508 D (S.w d) a z hz (0, s)
  rw [← hb] at h_eq_hyp_5522
  have h_step_hyp_46104 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 := by
    rw [hb]
    cases s
    · simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem] using heq
    · simp only [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, if_true]
      simp
      linear_combination (-1 : F) * heq
  have h_le_hyp_5800 : ∀ i, S.w d (b i) = norm_le_lem (S.w d) a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, htop]
  have polynomial_rings_eq_lem_496 : ∀ i, b i ≠ 0 := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, coeff_ne_zero_of_val_lem]
  have hbe : artinGaloisDef_44 b ≠ 0 := by
    rw [hb]
    unfold artinGaloisDef_44
    cases s
    · simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, sub_eq_zero] using hs.off.1
    · simp only [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, if_true]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      intro h
      apply hs.off.1
      linear_combination h + heq
  have hA := artin_galois_prop_lem_782 D (S.δ d) (S.w d) b (norm_le_lem (S.w d) a) h_step_hyp_46104 (polynomial_rings_eq_lem_496 1) (polynomial_rings_eq_lem_496 3)
    hbe h_le_hyp_5800 _ rfl h_prod_mem_hyp_4
  have h_eq_hyp_2554 := artin_galois_eq_lem_4618 S a e _ d 0 1 coeff_ne_zero_of_val_lem htop
    (artin_galois_prop_lem_3014 S a e he 0 1 (by decide) (core_arithmetic_eq_lem_7230 0) (core_arithmetic_eq_lem_7230 1) d)
    (artin_galois_eq_lem_3686 S a heq val_fld_4070 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have h_eq_hyp_8284 := artin_galois_eq_lem_4618 S a e _ d 1 3 coeff_ne_zero_of_val_lem htop
    (artin_galois_prop_lem_3014 S a e he 1 3 (by decide) (core_arithmetic_eq_lem_7230 1) (core_arithmetic_eq_lem_7230 3) d)
    (artin_galois_eq_lem_10376 S a heq val_fld_4070 h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
  have val_fld_4140 : S.w d (lam D b) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have e1 : S.w d (lam D b) * (S.w d (b 1) * S.w d (b 3)) = S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3) := by
      rw [← map_mul, ← map_mul]
      unfold lam
      rw [div_mul_cancel₀ _ (mul_ne_zero (polynomial_rings_eq_lem_496 1) (polynomial_rings_eq_lem_496 3)), hb]
      cases s
      · simp only [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
        simp only [Bool.false_eq_true, if_false, Matrix.cons_val_zero]
        rw [artin_galois_eq_lem_816, Valuation.map_neg]
      · simp only [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, if_true]
        simp [mvpoly_poly_coeff_ne_zero_lem]
    rw [h_le_hyp_5800, h_le_hyp_5800, ← sq, h_eq_hyp_8284] at e1
    exact mul_right_cancel₀ (pow_ne_zero _ hN) e1
  have h_step_hyp_22772 : S.w d (coreArithmeticDef_576 D (S.δ d) b) =
      S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [val_fld_4140, hmi] at hA
    apply mul_right_cancel₀ (pow_ne_zero 3 hN)
    rw [hA]
    simp only [mul_assoc]
  have hQR : S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    by_contra hlt
    rw [not_le] at hlt
    have hPQ : S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 1 ^ 4 - a 2 ^ 4) := by
      have e2 : a 0 ^ 4 - a 1 ^ 4 = -((a 1 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) := by ring
      rw [e2, Valuation.map_neg, Valuation.map_sub_eq_of_lt_left _ hlt]
    have hmax : max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
      rw [hPQ, max_eq_left (pow_le_pow_left' hlt.le 2), max_self]
    have hep : tensor_liouville_eq_lem D (S.w d) a * norm_le_lem (S.w d) a ^ 2 ≤
        S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 * norm_le_lem (S.w d) a ^ 2 := by
      unfold tensor_liouville_eq_lem
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
      refine Finset.sup_le fun q _ => ?_
      have := artin_galois_prop_lem_2358 S a hs val_fld_4070 h1 e he d core_arithmetic_eq_lem_7230 htop q
      rwa [hmax] at this
    have h_le_hyp_5536 : S.w d (mvpoly_poly_coeff_ne_zero_lem D a 0 1) ≤ polynomial_rings_eq_lem_2 D (S.w d) b * norm_le_lem (S.w d) a ^ 2 := by
      unfold polynomial_rings_eq_lem_2
      rw [h_eq_hyp_5522.1, div_mul_cancel₀ _ (pow_ne_zero _ hN), hb]
      cases s <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, mvpoly_poly_coeff_ne_zero_lem]
    rw [h_eq_hyp_2554] at h_le_hyp_5536
    rw [h_eq_hyp_5522.2] at hnn
    have := lt_of_le_of_lt (le_of_mul_le_mul_right (le_trans hep h_le_hyp_5536) hM) hnn
    exact lt_irrefl _ this
  rw [h_step_hyp_22772]
  simp only [map_mul, map_pow]
  calc S.w d e ^ 2 * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        S.w d (a 1 ^ 4 - a 2 ^ 4)
      ≤ S.w d e ^ 2 * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        S.w d (a 0 ^ 4 - a 2 ^ 4) := mul_le_mul' le_rfl hQR
    _ = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl

theorem artin_galois_le_lem_2060 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : ConvexMeasureNs14 2 w δ) (x y : F) (hy : y ≠ 0) :
    w (δ x - (x / y * δ y + y * δ (x / y))) ≤ w 2 * (w (x / y) * w y) := by
  have h := hA.mul (x / y) y
  rw [div_mul_cancel₀ _ hy] at h
  have e : δ x - (x / y * δ y + y * δ (x / y)) = δ x - x / y * δ y - y * δ (x / y) := by ring
  rw [e]
  simpa using h

theorem artin_galois_prop_lem_984 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (d : S.Dir)
    (b : Fin 4 → F) (T : F) (N : Γ) (h_le_hyp_5800 : ∀ i, S.w d (b i) = N) (polynomial_rings_eq_lem_496 : ∀ i, b i ≠ 0)
    (h_eq_hyp_1326 : S.w d ((b 2 / b 3) ^ 7 * polynomial_rings_eq_lem D (S.δ d) b 0 / b 3 ^ 3) = S.w d T)
    (h_eq_hyp_6942 : S.w d (2 * D (b 1 / b 3)) < S.w d T) (h_step_hyp_40508 : S.w d (2 * D (b 2 / b 3)) < S.w d T)
    (hQ : S.w d (((b 2 / b 3) ^ 4 - 1) * D (b 1 / b 3)) < S.w d T)
    (val_fld_3474 : S.w d ((b 2 / b 3) ^ 4 - 1) < 1) :
    S.w d ((((b 2 / b 3) ^ 4 - 1) + (S.δ d ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * S.δ d (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (S.δ d (b 2) -
            (b 2 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 2 / b 3))) -
            D (b 2 / b 3) * (S.δ d (b 1) -
              (b 1 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 1 / b 3))))) / b 3 ^ 3) <
      S.w d ((b 2 / b 3) ^ 7 * polynomial_rings_eq_lem D (S.δ d) b 0 / b 3 ^ 3) := by
  rw [h_eq_hyp_1326]
  set w := S.w d with hw
  set δ := S.δ d with hδ
  have val_fld_4070 : N ≠ 0 := by rw [← h_le_hyp_5800 0]; simpa using polynomial_rings_eq_lem_496 0
  have h_lt_hyp_628 : 0 < N := zero_lt_iff.mpr val_fld_4070
  have hB : w (b 2 / b 3) = 1 := by rw [map_div₀, h_le_hyp_5800, h_le_hyp_5800, div_self val_fld_4070]
  have hh : w (b 1 / b 3) = 1 := by rw [map_div₀, h_le_hyp_5800, h_le_hyp_5800, div_self val_fld_4070]
  have h2 : w 2 < 1 := artin_galois_lt_lem_84 S d
  have h_val_le_hyp_16 : w 2 ≤ 1 := h2.le
  have h4 : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_of_le_one_left' h_val_le_hyp_16
  have hB1 : w (b 2 / b 3 - 1) < 1 := by
    have e : (b 2 / b 3 - 1) ^ 4 = ((b 2 / b 3) ^ 4 - 1) +
        2 * (-2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1) := by ring
    have hc : w (-2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1) ≤ 1 := by
      have hi : ∀ n : ℕ, w (2 * (b 2 / b 3) ^ n) ≤ 1 := fun n => by
        rw [map_mul, map_pow, hB, one_pow, mul_one]
        exact h_val_le_hyp_16
      have hj : ∀ n : ℕ, w ((b 2 / b 3) ^ n) ≤ 1 := fun n => by
        rw [map_pow, hB, one_pow]
      have e' : -2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1 =
          -(2 * (b 2 / b 3) ^ 3) + (2 * (b 2 / b 3) ^ 2 + (b 2 / b 3) ^ 2) -
            2 * (b 2 / b 3) ^ 1 + (b 2 / b 3) ^ 0 := by ring
      rw [e']
      exact Valuation.map_add_le w (Valuation.map_sub_le w (Valuation.map_add_le w
        (by rw [Valuation.map_neg]; exact hi 3) (Valuation.map_add_le w (hi 2) (hj 2))) (hi 1))
        (hj 0)
    have h_eq_hyp_1048 : w ((b 2 / b 3 - 1) ^ 4) < 1 := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt val_fld_3474 ?_)
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hc) h2
    rw [map_pow] at h_eq_hyp_1048
    exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp h_eq_hyp_1048
  have h_eq_hyp_3792 := (core_arithmetic_eq_lem_21646 K F w δ h2 (S.ap d)).2 (b 2 / b 3) hB1
  have val_fld_2826 := artin_galois_le_lem_2060 w δ (S.ap d) (b 1) (b 3) (polynomial_rings_eq_lem_496 3)
  have val_fld_1674 := artin_galois_le_lem_2060 w δ (S.ap d) (b 2) (b 3) (polynomial_rings_eq_lem_496 3)
  rw [hh, h_le_hyp_5800 3, one_mul] at val_fld_2826
  rw [hB, h_le_hyp_5800 3, one_mul] at val_fld_1674
  have h_step_hyp_28032 : w 2 * w (D (b 1 / b 3)) < w T := by rw [← map_mul]; exact h_eq_hyp_6942
  have h_eq_hyp_5752 : w 2 * w (D (b 2 / b 3)) < w T := by rw [← map_mul]; exact h_step_hyp_40508
  have hε : w ((δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
      ((b 2 / b 3) ^ 4 - 1)) * D (b 1 / b 3)) < w T := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' h_eq_hyp_3792 le_rfl) ?_
    rcases le_total (w (2 * ((b 2 / b 3) ^ 2 - 1))) (max (w 4) (w ((b 2 / b 3) ^ 8 - 1))) with
      hm | hm
    · rw [max_eq_right hm]
      rcases le_total (w 4) (w ((b 2 / b 3) ^ 8 - 1)) with hm' | hm'
      · rw [max_eq_right hm']
        have e : (b 2 / b 3) ^ 8 - 1 = ((b 2 / b 3) ^ 4 - 1) * ((b 2 / b 3) ^ 4 + 1) := by ring
        have hp : w ((b 2 / b 3) ^ 4 + 1) ≤ 1 := by
          refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
          · rw [map_pow, hB, one_pow]
          · rw [map_one]
        rw [e, map_mul]
        refine lt_of_le_of_lt ?_ hQ
        rw [map_mul, mul_assoc, mul_comm (w ((b 2 / b 3) ^ 4 + 1)), ← mul_assoc]
        exact mul_le_of_le_one_right' hp
      · rw [max_eq_left hm']
        exact lt_of_le_of_lt (mul_le_mul' h4 le_rfl) h_step_hyp_28032
    · rw [max_eq_left hm, map_mul]
      have hp : w ((b 2 / b 3) ^ 2 - 1) ≤ 1 := by
        refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
        · rw [map_pow, hB, one_pow]
        · rw [map_one]
      refine lt_of_le_of_lt ?_ h_step_hyp_28032
      exact mul_le_mul' (mul_le_of_le_one_right' hp) le_rfl
  have hL : w ((b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
      (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
        D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3) <
      w T := by
    have e : (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
        (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
          D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3 =
        (b 2 / b 3) ^ 7 * 4 *
        (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
          D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) / b 3 := by
      field_simp
    rw [e, map_div₀, map_mul, map_mul, map_pow, hB, one_pow, one_mul, h_le_hyp_5800 3]
    rw [div_lt_iff₀ h_lt_hyp_628]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl (Valuation.map_sub _ _ _)) ?_
    have linear_recurrence_eq_lem_486 : w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))) ≤
        w 2 * w (D (b 1 / b 3)) * N := by
      rw [map_mul, mul_comm (w 2), mul_assoc]
      exact mul_le_mul' le_rfl val_fld_1674
    have linear_recurrence_eq_lem_500 : w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) ≤
        w 2 * w (D (b 2 / b 3)) * N := by
      rw [map_mul, mul_comm (w 2), mul_assoc]
      exact mul_le_mul' le_rfl val_fld_2826
    have h_step_hyp_55092 : w 4 ≤ 1 := le_trans h4 h_val_le_hyp_16
    rcases le_total (w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))))
      (w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) with hm | hm
    · rw [max_eq_right hm]
      calc w 4 * w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))
          ≤ w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) :=
            mul_le_of_le_one_left' h_step_hyp_55092
        _ ≤ w 2 * w (D (b 2 / b 3)) * N := linear_recurrence_eq_lem_500
        _ < w T * N := mul_lt_mul_of_pos_right h_eq_hyp_5752 h_lt_hyp_628
    · rw [max_eq_left hm]
      calc w 4 * w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))))
          ≤ w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))) :=
            mul_le_of_le_one_left' h_step_hyp_55092
        _ ≤ w 2 * w (D (b 1 / b 3)) * N := linear_recurrence_eq_lem_486
        _ < w T * N := mul_lt_mul_of_pos_right h_step_hyp_28032 h_lt_hyp_628
  have h_step_hyp_23666 : w ((((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
      4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3)) < w T := by
    rw [add_mul]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hQ hε)
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h_step_hyp_23666 hL)

theorem artin_galois_le_lem_1058 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0)
    (hP : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4) (core_arithmetic_eq_lem_7230 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir) :
    S.w d (a 2 ^ 4 - a 3 ^ 4) ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) := by
  have h_step_hyp_60864 : S.polynomial_rings_lt_lem_158 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have log_height_finrank_log_le_lem_8 : ∀ i, S.w d (2 * a i ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := fun i => by
    refine artin_galois_lt_lem_548 S ?_ d
    rw [map_mul, map_pow, core_arithmetic_eq_lem_7230, hP]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ val_fld_4070)) h_step_hyp_60864
  have hs1 : S.w d (a 0 ^ 4 + a 1 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (log_height_finrank_log_le_lem_8 1)]
  by_contra hlt
  rw [not_le] at hlt
  have h_le_hyp_13608 : S.w d (a 2 ^ 4 + a 3 ^ 4) = S.w d (a 2 ^ 4 - a 3 ^ 4) := by
    rw [show a 2 ^ 4 + a 3 ^ 4 = (a 2 ^ 4 - a 3 ^ 4) + 2 * a 3 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (lt_trans (log_height_finrank_log_le_lem_8 3) hlt)]
  have prod : S.w d (a 2 ^ 4 - a 3 ^ 4) * S.w d (a 2 ^ 4 + a 3 ^ 4) =
      S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hs1, h_le_hyp_13608, ← sq, ← sq] at prod
  exact absurd prod (ne_of_gt (pow_lt_pow_left₀ hlt zero_le (by norm_num)))

theorem artin_galois_prop_lem_1564 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (hs : CoreArithmeticOneNs D a) (val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0) (val_fld_2864 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≠ 0)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir) (s : Bool) (core_arithmetic_eq_lem_7230 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (htop : ∀ i, S.w d (a i) = norm_le_lem (S.w d) a)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4) (b : Fin 4 → F)
    (hb : b = complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s))
    (hnn : polynomial_rings_eq_lem_2 D (S.w d) b < tensor_liouville_eq_lem D (S.w d) b)
    (hmi : S.w d (polynomial_rings_eq_lem D (S.δ d) b 0) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) * norm_le_lem (S.w d) a ^ 3)
    (hQb : S.w d (b 2 ^ 4 - b 3 ^ 4) ≤ S.w d (a 0 ^ 4 - a 1 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
      S.w d (coreArithmeticDef_576 D (S.δ d) b) := by
  have coeff_ne_zero_of_val_lem := hs.ne
  have heq := hs.eq
  have hN : norm_le_lem (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using coeff_ne_zero_of_val_lem 0
  have val_fld_5996 : 0 < norm_le_lem (S.w d) a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_le_hyp_5800 : ∀ i, S.w d (b i) = norm_le_lem (S.w d) a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, htop]
  have h_step_hyp_27500 : ∀ i, S.polynomial_rings_lt_lem_158 (b i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, core_arithmetic_eq_lem_7230]
  have polynomial_rings_eq_lem_496 : ∀ i, b i ≠ 0 := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, coeff_ne_zero_of_val_lem]
  have h_step_hyp_60864 : S.polynomial_rings_lt_lem_158 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have h_mem_hyp_4310 := artin_galois_eq_lem_9508 D S.polynomial_rings_lt_lem_158 a z hz (0, s)
  rw [← hb] at h_mem_hyp_4310
  have he0 : e ≠ 0 := by
    rintro rfl
    apply val_fld_2864
    rw [← he.1, map_zero, zero_mul]
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h => pow_ne_zero 4 val_fld_4070 (by rw [← h1.1, h, map_zero])
  have h_step_hyp_14068 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => pow_ne_zero 4 val_fld_4070 (by rw [← h1.2.1, h, map_zero])
  have hT : S.polynomial_rings_lt_lem_158 (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
    rw [map_mul, map_mul, h1.1, h1.2.1, ← he.1, mul_assoc, ← pow_add]
  have h_step_hyp_14018 : ∀ i, D (b i / b 3) = mvpoly_poly_coeff_ne_zero_lem D b 3 i / b 3 ^ 2 := fun i => by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    unfold mvpoly_poly_coeff_ne_zero_lem
    field_simp
  have h_step_hyp_3686 : ∀ i, S.w d (2 * D (b i / b 3)) <
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := fun i => by
    refine artin_galois_lt_lem_548 S ?_ d
    rw [hT, map_mul, h_step_hyp_14018, map_div₀, map_pow, h_step_hyp_27500]
    have hle : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 3 i) / norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ val_fld_4070)), ← h_mem_hyp_4310.2, ← h_mem_hyp_4310.1]
      unfold tensor_liouville_eq_lem
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (by rw [h_mem_hyp_4310.1]; exact val_fld_4070))]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
        (Finset.mem_univ (3, i))
    calc S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D b 3 i) / norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a :=
          mul_le_mul' le_rfl hle
      _ < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := mul_lt_of_lt_one_left (zero_lt_iff.mpr val_fld_2864) h_step_hyp_60864
  have h_eq_hyp_6942 : S.w d (D (b 1 / b 3)) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have h_eq_hyp_8284 := artin_galois_eq_lem_4618 S a e _ d 1 3 coeff_ne_zero_of_val_lem htop
      (artin_galois_prop_lem_3014 S a e he 1 3 (by decide) (core_arithmetic_eq_lem_7230 1) (core_arithmetic_eq_lem_7230 3) d)
      (artin_galois_eq_lem_10376 S a hs.eq val_fld_4070 h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
    have e1 : S.w d (mvpoly_poly_coeff_ne_zero_lem D b 3 1) = S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3) := by
      rw [hb]
      cases s
      · simp only [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
        simp only [Bool.false_eq_true, if_false, Matrix.cons_val_zero]
        rw [artin_galois_eq_lem_816, Valuation.map_neg]
      · simp only [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, if_true]
        simp [mvpoly_poly_coeff_ne_zero_lem]
    rw [h_step_hyp_14018, map_div₀, map_pow, h_le_hyp_5800, e1, h_eq_hyp_8284, mul_div_assoc, div_self (pow_ne_zero _ hN),
      mul_one]
  have h_step_hyp_8006 : S.w d ((b 2 / b 3) ^ 4 - 1) * norm_le_lem (S.w d) a ^ 4 = S.w d (b 2 ^ 4 - b 3 ^ 4) := by
    rw [← h_le_hyp_5800 3, ← map_pow, ← map_mul]
    congr 1
    have h3 := polynomial_rings_eq_lem_496 3
    field_simp
  have hpos : 0 < S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    simp only [← map_mul]
    exact zero_lt_iff.mpr (by simpa using mul_ne_zero (mul_ne_zero he0 hP0) h_step_hyp_14068)
  have hQ : S.w d (((b 2 / b 3) ^ 4 - 1) * D (b 1 / b 3)) <
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, h_eq_hyp_6942, ← mul_lt_mul_iff_of_pos_right val_fld_5996]
    calc S.w d ((b 2 / b 3) ^ 4 - 1) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) *
          norm_le_lem (S.w d) a ^ 4
        = S.w d (b 2 ^ 4 - b 3 ^ 4) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
          rw [← h_step_hyp_8006]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) :=
          mul_le_mul' hQb le_rfl
      _ = (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) *
            S.w d (a 0 ^ 4 - a 2 ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) *
            norm_le_lem (S.w d) a ^ 4 := mul_lt_mul_of_pos_left hon.2 hpos
      _ = S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) * norm_le_lem (S.w d) a ^ 4 := by
          simp only [map_mul]
  have val_fld_3474 : S.w d ((b 2 / b 3) ^ 4 - 1) < 1 := by
    rw [← mul_lt_mul_iff_of_pos_right val_fld_5996, h_step_hyp_8006, one_mul]
    exact lt_of_le_of_lt hQb hon.1
  have h_eq_hyp_1326 : S.w d ((b 2 / b 3) ^ 7 * polynomial_rings_eq_lem D (S.δ d) b 0 / b 3 ^ 3) =
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    have hB : S.w d (b 2 / b 3) = 1 := by rw [map_div₀, h_le_hyp_5800, h_le_hyp_5800, div_self hN]
    rw [map_div₀, map_mul, map_pow, hB, one_pow, one_mul, hmi, map_pow, h_le_hyp_5800 3, mul_div_assoc,
      div_self (pow_ne_zero _ hN), mul_one]
    simp only [map_mul]
  exact artin_galois_prop_lem_930 D S a z hz hs val_fld_4070 h1 e he d s core_arithmetic_eq_lem_7230 htop b hb hnn hmi
    (artin_galois_prop_lem_984 core_arithmetic_eq_lem_21646 D S d b _ _ h_le_hyp_5800 polynomial_rings_eq_lem_496 h_eq_hyp_1326 (h_step_hyp_3686 1) (h_step_hyp_3686 2) hQ val_fld_3474)

theorem artin_galois_eq_lem_6560 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    polynomial_rings_eq_lem D δ' c 0 - polynomial_rings_eq_lem D δ c 0 = 4 * ((δ' (c 1) - δ (c 1) - φ * D (c 1)) * mvpoly_poly_coeff_ne_zero_lem D c 2 3 -
      (δ' (c 2) - δ (c 2) - φ * D (c 2)) * mvpoly_poly_coeff_ne_zero_lem D c 1 3 +
      (δ' (c 3) - δ (c 3) - φ * D (c 3)) * mvpoly_poly_coeff_ne_zero_lem D c 1 2) := by
  have matrix_linear_eq_lem_9940 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  unfold polynomial_rings_eq_lem mvpolyPolyMvpolyDef mvpoly_poly_coeff_ne_zero_lem
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Function.comp_apply]
  simp only [Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, matrix_linear_eq_lem_9940,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

theorem artin_galois_prop_lem_3054 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (c : Fin 4 → F) (e g : F) (MatrixLinearNs996 h_step_hyp_59374 : Γ)
    (val_fld_4070 : MatrixLinearNs996 ≠ 0) (h_lt_hyp_838 : h_step_hyp_59374 ≠ 0) (h_le_hyp_2026 : ∀ i, S.polynomial_rings_lt_lem_158 (c i) = MatrixLinearNs996) (hc0 : ∀ i, c i ≠ 0)
    (hP : S.polynomial_rings_lt_lem_158 (c 0 ^ 4 - c 1 ^ 4) = MatrixLinearNs996 ^ 4) (hR : S.polynomial_rings_lt_lem_158 (c 0 ^ 4 - c 2 ^ 4) = MatrixLinearNs996 ^ 4)
    (matrix_linear_eq_lem_8968 : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c i j) ≤ h_step_hyp_59374 * MatrixLinearNs996 ^ 2)
    (he0 : S.polynomial_rings_lt_lem_158 e * MatrixLinearNs996 ^ 8 = h_step_hyp_59374)
    (h_step_hyp_12128 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8)) < h_step_hyp_59374)
    (h_eq_hyp_3718 : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 c 0 * (c 0 ^ 4 - c 2 ^ 4) - (c 0 ^ 4 - c 1 ^ 4) * (c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3)) <
      h_step_hyp_59374 * MatrixLinearNs996 ^ 7)
    (hg : c 1 ^ 8 + c 3 ^ 8 - (c 0 ^ 4 - c 2 ^ 4) ^ 2 = 2 * g) (h_le_hyp_7400 : S.polynomial_rings_lt_lem_158 g ≤ MatrixLinearNs996 ^ 8)
    (d : S.Dir) :
    S.w d (polynomial_rings_eq_lem D (S.δ d) c 0 * (c 0 ^ 4 - c 2 ^ 4)) =
      S.w d (e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3)) := by
  have h_step_hyp_60864 : S.polynomial_rings_lt_lem_158 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < h_step_hyp_59374 * MatrixLinearNs996 ^ 7 := zero_lt_iff.mpr (mul_ne_zero h_lt_hyp_838 (pow_ne_zero _ val_fld_4070))
  have h_lt_hyp_30 : 0 < MatrixLinearNs996 := zero_lt_iff.mpr val_fld_4070
  obtain ⟨φ, hφ⟩ := S.compat d
  have hη : ∀ i, S.polynomial_rings_lt_lem_158 (S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) ≤ S.polynomial_rings_lt_lem_158 2 * MatrixLinearNs996 := fun i => by
    rw [← h_le_hyp_2026 i]; exact hφ (c i)
  have core_arithmetic_eq_lem_1284 : S.polynomial_rings_lt_lem_158 ((polynomial_rings_eq_lem D (S.δ d) c 0 - polynomial_rings_eq_lem D S.δ0 c 0) * (c 0 ^ 4 - c 2 ^ 4)) < h_step_hyp_59374 * MatrixLinearNs996 ^ 7 := by
    rw [artin_galois_eq_lem_6560, map_mul, map_mul, hR]
    have h_abs_hyp_36 : ∀ i j k, S.polynomial_rings_lt_lem_158 ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * mvpoly_poly_coeff_ne_zero_lem D c j k) ≤
        S.polynomial_rings_lt_lem_158 2 * MatrixLinearNs996 * (h_step_hyp_59374 * MatrixLinearNs996 ^ 2) := fun i j k => by
      rw [map_mul]; exact mul_le_mul' (hη i) (matrix_linear_eq_lem_8968 j k)
    have hsum := Valuation.map_add_le S.polynomial_rings_lt_lem_158 (Valuation.map_sub_le S.polynomial_rings_lt_lem_158 (h_abs_hyp_36 1 2 3) (h_abs_hyp_36 2 1 3))
      (h_abs_hyp_36 3 1 2)
    have h4 : S.polynomial_rings_lt_lem_158 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_le_one' h_step_hyp_60864.le h_step_hyp_60864.le
    calc S.polynomial_rings_lt_lem_158 4 * S.polynomial_rings_lt_lem_158 ((S.δ d (c 1) - S.δ0 (c 1) - φ * D (c 1)) * mvpoly_poly_coeff_ne_zero_lem D c 2 3 -
          (S.δ d (c 2) - S.δ0 (c 2) - φ * D (c 2)) * mvpoly_poly_coeff_ne_zero_lem D c 1 3 +
          (S.δ d (c 3) - S.δ0 (c 3) - φ * D (c 3)) * mvpoly_poly_coeff_ne_zero_lem D c 1 2) * MatrixLinearNs996 ^ 4
        ≤ 1 * (S.polynomial_rings_lt_lem_158 2 * MatrixLinearNs996 * (h_step_hyp_59374 * MatrixLinearNs996 ^ 2)) * MatrixLinearNs996 ^ 4 := mul_le_mul' (mul_le_mul' h4 hsum) le_rfl
      _ = S.polynomial_rings_lt_lem_158 2 * (h_step_hyp_59374 * MatrixLinearNs996 ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < h_step_hyp_59374 * MatrixLinearNs996 ^ 7 := mul_lt_of_lt_one_left hpos h_step_hyp_60864
  have polynomial_rings_le_lem_24 : S.polynomial_rings_lt_lem_158 ((c 0 ^ 4 - c 1 ^ 4) * c 2 * (c 1 * c 3) *
      (mvpoly_poly_coeff_ne_zero_lem D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8))) < h_step_hyp_59374 * MatrixLinearNs996 ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, hP, h_le_hyp_2026, h_le_hyp_2026, h_le_hyp_2026]
    calc MatrixLinearNs996 ^ 4 * MatrixLinearNs996 * (MatrixLinearNs996 * MatrixLinearNs996) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8))
        < MatrixLinearNs996 ^ 4 * MatrixLinearNs996 * (MatrixLinearNs996 * MatrixLinearNs996) * h_step_hyp_59374 :=
          mul_lt_mul_of_pos_left h_step_hyp_12128 (by
            exact zero_lt_iff.mpr (by simp [val_fld_4070]))
      _ = h_step_hyp_59374 * MatrixLinearNs996 ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have matrix_linear_prop_lem_1010 : S.polynomial_rings_lt_lem_158 ((c 0 ^ 4 - c 1 ^ 4) * (c 1 * c 2 * c 3) * e * (2 * g)) < h_step_hyp_59374 * MatrixLinearNs996 ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hP, h_le_hyp_2026, h_le_hyp_2026, h_le_hyp_2026]
    calc MatrixLinearNs996 ^ 4 * (MatrixLinearNs996 * MatrixLinearNs996 * MatrixLinearNs996) * S.polynomial_rings_lt_lem_158 e * (S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g)
        ≤ MatrixLinearNs996 ^ 4 * (MatrixLinearNs996 * MatrixLinearNs996 * MatrixLinearNs996) * S.polynomial_rings_lt_lem_158 e * (S.polynomial_rings_lt_lem_158 2 * MatrixLinearNs996 ^ 8) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl h_le_hyp_7400)
      _ = S.polynomial_rings_lt_lem_158 2 * ((S.polynomial_rings_lt_lem_158 e * MatrixLinearNs996 ^ 8) * MatrixLinearNs996 ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < h_step_hyp_59374 * MatrixLinearNs996 ^ 7 := by rw [he0]; exact mul_lt_of_lt_one_left hpos h_step_hyp_60864
  have hsplit : polynomial_rings_eq_lem D (S.δ d) c 0 * (c 0 ^ 4 - c 2 ^ 4) -
      e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3) =
      (polynomial_rings_eq_lem D (S.δ d) c 0 - polynomial_rings_eq_lem D S.δ0 c 0) * (c 0 ^ 4 - c 2 ^ 4) +
      (polynomial_rings_eq_lem D S.δ0 c 0 * (c 0 ^ 4 - c 2 ^ 4) - (c 0 ^ 4 - c 1 ^ 4) * (c 2 * mvpoly_poly_coeff_ne_zero_lem D c 1 3)) +
      (c 0 ^ 4 - c 1 ^ 4) * c 2 * (c 1 * c 3) *
        (mvpoly_poly_coeff_ne_zero_lem D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8)) +
      (c 0 ^ 4 - c 1 ^ 4) * (c 1 * c 2 * c 3) * e * (2 * g) := by
    rw [← hg]
    have h1 := hc0 1
    have h3 := hc0 3
    field_simp
    ring
  have hT : S.polynomial_rings_lt_lem_158 (e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3)) =
      h_step_hyp_59374 * MatrixLinearNs996 ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_pow, hP, hR, map_mul, map_mul, h_le_hyp_2026, h_le_hyp_2026, h_le_hyp_2026, ← he0]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine artin_galois_eq_lem_8226 S ?_ d
  rw [hsplit, hT]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
    (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt core_arithmetic_eq_lem_1284 h_eq_hyp_3718)) polynomial_rings_le_lem_24)) matrix_linear_prop_lem_1010)

theorem artin_galois_eq_lem_7146 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0)
    (hP : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4) (core_arithmetic_eq_lem_7230 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir) :
    S.w d (a 2 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
  refine le_antisymm (artin_galois_le_lem_1058 S a heq val_fld_4070 hP core_arithmetic_eq_lem_7230 d) ?_
  have h_step_hyp_60864 : S.polynomial_rings_lt_lem_158 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have log_height_finrank_log_le_lem_8 : ∀ i, S.w d (2 * a i ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := fun i => by
    refine artin_galois_lt_lem_548 S ?_ d
    rw [map_mul, map_pow, core_arithmetic_eq_lem_7230, hP]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ val_fld_4070)) h_step_hyp_60864
  have hs1 : S.w d (a 0 ^ 4 + a 1 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (log_height_finrank_log_le_lem_8 1)]
  by_contra hlt
  rw [not_le] at hlt
  have h_le_hyp_13608 : S.w d (a 2 ^ 4 + a 3 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 2 ^ 4 + a 3 ^ 4 = (a 2 ^ 4 - a 3 ^ 4) + 2 * a 3 ^ 4 by ring]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hlt (log_height_finrank_log_le_lem_8 3))
  have prod : S.w d (a 2 ^ 4 - a 3 ^ 4) * S.w d (a 2 ^ 4 + a 3 ^ 4) =
      S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hs1] at prod
  exact absurd prod (ne_of_lt (Decidable.mul_lt_mul'' hlt h_le_hyp_13608 zero_le zero_le))

theorem artin_galois_eq_lem_9838 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0)
    (hP : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4) (core_arithmetic_eq_lem_7230 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a) :
    S.polynomial_rings_lt_lem_158 (a 2 ^ 4 - a 3 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 := by
  have h_step_hyp_60864 : S.polynomial_rings_lt_lem_158 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hle : ∀ x y : Fin 4, ∀ t : F, t = 1 ∨ t = -1 →
      S.polynomial_rings_lt_lem_158 (a x ^ 4 + t * a y ^ 4) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 :=
    fun x y t ht => by
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_pow, core_arithmetic_eq_lem_7230]
      · rcases ht with rfl | rfl <;> simp [core_arithmetic_eq_lem_7230]
  have hs1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 + a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (by
        rw [map_mul, map_pow, core_arithmetic_eq_lem_7230, hP]
        exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ val_fld_4070)) h_step_hyp_60864), hP]
  have hQ := hle 2 3 (-1) (Or.inr rfl)
  have hS := hle 2 3 1 (Or.inl rfl)
  simp only [neg_one_mul, ← sub_eq_add_neg, one_mul] at hQ hS
  refine le_antisymm hQ ?_
  by_contra hlt
  rw [not_le] at hlt
  have prod : S.polynomial_rings_lt_lem_158 (a 2 ^ 4 - a 3 ^ 4) * S.polynomial_rings_lt_lem_158 (a 2 ^ 4 + a 3 ^ 4) =
      S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) * S.polynomial_rings_lt_lem_158 (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hP, hs1] at prod
  have : S.polynomial_rings_lt_lem_158 (a 2 ^ 4 - a 3 ^ 4) * S.polynomial_rings_lt_lem_158 (a 2 ^ 4 + a 3 ^ 4) < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 :=
    lt_of_le_of_lt (mul_le_mul' le_rfl hS)
      (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ val_fld_4070)))
  exact absurd prod (ne_of_lt this)

theorem artin_galois_prop_lem_2752 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X)
    (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) (hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (h_eq_hyp_2426 : ∀ k, derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir)
    (s : Bool)
    (hr : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)))
    (hc : ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)) < 1)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (h_step_hyp_50910 : IsCoreArithmeticLePred184 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have coeff_ne_zero_of_val_lem := hs.ne
  have htop := artin_galois_eq_lem_8036 (S.w d) a hs.eq hon.1 hon.2.1
  have core_arithmetic_eq_lem_7230 := artin_galois_eq_lem_3916 S a coeff_ne_zero_of_val_lem d htop
  have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := by rw [← core_arithmetic_eq_lem_7230 0]; simpa using coeff_ne_zero_of_val_lem 0
  have hem : 1 ≤ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)) := not_lt.mp hc
  have hR := hr
  unfold CombinatoricsGraphNs72 at hR
  rw [if_neg hc] at hR
  have hnb : absDef (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)) <
      IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)) ^ 8 :=
    lt_of_lt_of_le hR.2.1 (one_le_pow₀ hem)
  have hZ' := IsConvexMeasureExistsPred82
  unfold IsCoreArithmeticLtPred20 at hZ'
  rw [if_pos hnb] at hZ'
  have hnx : polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)) *
      tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)) ≤ X :=
    le_of_pow_le_pow_left₀ two_ne_zero zero_le
      (le_trans (by rw [mul_pow]; exact le_trans (le_max_left _ _) (le_max_left _ _)) hZ')
  have h_step_hyp_22772 : S.w d (coreArithmeticDef_576 D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s))) ≤ X :=
    le_of_pow_le_pow_left₀ two_ne_zero zero_le (le_trans (le_max_right _ _) hZ')
  refine ⟨artin_galois_prop_lem_3032 S a z hz X hs val_fld_4070 h1 e he d s core_arithmetic_eq_lem_7230 htop hnx, ?_⟩
  have val_fld_2864 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
  refine le_trans (artin_galois_prop_lem_1564 core_arithmetic_eq_lem_21646 D S a z hz hs val_fld_4070 val_fld_2864 h1 e he d s core_arithmetic_eq_lem_7230 htop
    ⟨hon.1, hon.2.1⟩ _ rfl hR.2.2.1 ?_ ?_) h_step_hyp_22772
  · have h_eq_hyp_3718 := ArtinGaloisNs1156.artin_galois_prop_lem_1238 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO
      h_step_hyp_18170 hX hjm h_eq_hyp_2426 core_arithmetic_eq_lem_7230
    have hN : norm_le_lem (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using coeff_ne_zero_of_val_lem 0
    have h_mem_hyp_4310 := artin_galois_eq_lem_9508 D S.polynomial_rings_lt_lem_158 a z hz (0, s)
    have matrix_linear_eq_lem_8968 : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)) i j) ≤
        tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 := fun i j => by
      rw [← h_mem_hyp_4310.2, ← h_mem_hyp_4310.1]
      unfold tensor_liouville_eq_lem
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (by rw [h_mem_hyp_4310.1]; exact val_fld_4070))]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 =>
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, s)) q.1 q.2)) (Finset.mem_univ (i, j))
    have h_lt_hyp_838 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
    have h_le_hyp_7400 : S.polynomial_rings_lt_lem_158 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := by
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
        (max_le ?_ ?_)) ?_)
      · rw [map_pow, core_arithmetic_eq_lem_7230]
      · rw [map_pow, core_arithmetic_eq_lem_7230]
      · rw [map_mul, map_pow, map_pow, core_arithmetic_eq_lem_7230, core_arithmetic_eq_lem_7230, ← pow_add]
    have h_step_hyp_33862 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := by
      intro h0
      have h_deriv_hyp_28 : a 0 ^ 4 - a 2 ^ 4 = 0 := by simpa using h0
      apply pow_ne_zero 4 val_fld_4070
      rw [← h1.2.1, h_deriv_hyp_28, map_zero]
    cases s
    · have hk : coreArithmeticDef_182 0 a = complex_analytic_eq_lem_4 a (algebraMap K F z) (0, false) := by
        funext i; fin_cases i <;> simp [coreArithmeticDef_182, complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
      have hm := artin_galois_prop_lem_3054 S (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, false)) e
        (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) (norm_le_lem S.polynomial_rings_lt_lem_158 a) (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) val_fld_4070 h_lt_hyp_838
        (fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_eq_lem_7230])
        (fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, coeff_ne_zero_of_val_lem])
        (by simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem] using h1.1) (by simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem] using h1.2.1) matrix_linear_eq_lem_8968 he.1
        (by simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem] using (he.2 1 3 (by decide) (core_arithmetic_eq_lem_7230 1) (core_arithmetic_eq_lem_7230 3)).2)
        (by rw [← hk]; exact ((h_eq_hyp_3718 0).2))
        (by simp only [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]; simp; linear_combination hs.eq) h_le_hyp_7400 d
      have e0 : complex_analytic_eq_lem_4 a (algebraMap K F z) (0, false) 0 = a 0 := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
      have e1 : complex_analytic_eq_lem_4 a (algebraMap K F z) (0, false) 1 = a 1 := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
      have e2 : complex_analytic_eq_lem_4 a (algebraMap K F z) (0, false) 2 = a 2 := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
      have matrix_linear_eq_lem_9940 : complex_analytic_eq_lem_4 a (algebraMap K F z) (0, false) 3 = a 3 := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
      rw [e0, e1, e2, matrix_linear_eq_lem_9940] at hm
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, htop, htop, htop] at hm
      apply mul_right_cancel₀ h_step_hyp_33862
      rw [hm]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have hk : coreArithmeticDef_182 2 a = complex_analytic_eq_lem_4 a (algebraMap K F z) (0, true) := by
        funext i; fin_cases i <;> simp [coreArithmeticDef_182, complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
      have hm := artin_galois_prop_lem_3054 S (complex_analytic_eq_lem_4 a (algebraMap K F z) (0, true)) e
        (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) (norm_le_lem S.polynomial_rings_lt_lem_158 a) (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) val_fld_4070 h_lt_hyp_838
        (fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, core_arithmetic_eq_lem_7230])
        (fun i => by fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, coeff_ne_zero_of_val_lem])
        (by simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170] using
          artin_galois_eq_lem_9838 S a hs.eq val_fld_4070 h1.1 core_arithmetic_eq_lem_7230)
        (by
          have : S.polynomial_rings_lt_lem_158 (a 2 ^ 4 - a 0 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 := by
            rw [← Valuation.map_neg, neg_sub]; exact h1.2.1
          simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170] using this) matrix_linear_eq_lem_8968 he.1
        (by simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, mvpoly_poly_coeff_ne_zero_lem] using (he.2 3 1 (by decide) (core_arithmetic_eq_lem_7230 3) (core_arithmetic_eq_lem_7230 1)).2)
        (by rw [← hk]; exact ((h_eq_hyp_3718 2).2))
        (by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]; linear_combination hs.eq) h_le_hyp_7400 d
      have h_eq_hyp_4996 := artin_galois_eq_lem_7146 S a hs.eq val_fld_4070 h1.1 core_arithmetic_eq_lem_7230 d
      have h_step_hyp_53118 : S.w d (a 2 ^ 4 - a 0 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
        rw [← Valuation.map_neg, neg_sub]
      have e0 : complex_analytic_eq_lem_4 a (algebraMap K F z) (0, true) 0 = a 2 := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
      have e1 : complex_analytic_eq_lem_4 a (algebraMap K F z) (0, true) 1 = a 3 := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
      have e2 : complex_analytic_eq_lem_4 a (algebraMap K F z) (0, true) 2 = a 0 := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
      have matrix_linear_eq_lem_9940 : complex_analytic_eq_lem_4 a (algebraMap K F z) (0, true) 3 = a 1 := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
      rw [e0, e1, e2, matrix_linear_eq_lem_9940] at hm
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, htop, htop, htop, h_eq_hyp_4996,
        h_step_hyp_53118] at hm
      apply mul_right_cancel₀ h_step_hyp_33862
      rw [hm]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · cases s
    · exact artin_galois_le_lem_1058 S a hs.eq val_fld_4070 h1.1 core_arithmetic_eq_lem_7230 d
    · simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]

theorem artin_galois_eq_lem_1028 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hon : w (a 0 ^ 4 - a 1 ^ 4) < norm_le_lem w a ^ 4 ∧ w (a 0 ^ 4 - a 2 ^ 4) < norm_le_lem w a ^ 4 ∧
      w (a 1 ^ 4 - a 2 ^ 4) < norm_le_lem w a ^ 4) :
    ∀ i, w (a i) = norm_le_lem w a := by
  have hle : ∀ i, w (a i) ≤ norm_le_lem w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have h4 : ∀ i, w (a i) ^ 4 = norm_le_lem w a ^ 4 → w (a i) = norm_le_lem w a := fun i h =>
    le_antisymm (hle i) ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : 4 ≠ 0)).mp h.ge)
  have hp : ∀ i j, w (a i ^ 4 - a j ^ 4) < norm_le_lem w a ^ 4 → w (a i) = norm_le_lem w a →
      w (a j) = norm_le_lem w a := by
    intro i j hd hi
    apply h4
    have h_le_hyp_7962 : w (a i ^ 4) = norm_le_lem w a ^ 4 := by rw [map_pow, hi]
    have e : a j ^ 4 = a i ^ 4 - (a i ^ 4 - a j ^ 4) := by ring
    rw [← map_pow, e, Valuation.map_sub_eq_of_lt_left _ (by rw [h_le_hyp_7962]; exact hd), h_le_hyp_7962]
  have h_step_hyp_14074 : ∀ i j, w (a i ^ 4 - a j ^ 4) < norm_le_lem w a ^ 4 → w (a j ^ 4 - a i ^ 4) < norm_le_lem w a ^ 4 :=
    fun i j h => by rwa [Valuation.map_sub_swap]
  have h_step_hyp_9564 : ∀ i, w (a i) < norm_le_lem w a → w (a i ^ 8) < norm_le_lem w a ^ 8 := fun i h => by
    rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  obtain ⟨matrix_linear_le_lem_662, h_ne_hyp_266, h12⟩ := hon
  have h0 : w (a 0) = norm_le_lem w a := by
    by_contra h0
    have convexMeasureDef_642 := lt_of_le_of_ne (hle 0) h0
    have l1 := lt_of_le_of_ne (hle 1) fun h => h0 (hp 1 0 (h_step_hyp_14074 0 1 matrix_linear_le_lem_662) h)
    have sqrtNormIntegralDef := lt_of_le_of_ne (hle 2) fun h => h0 (hp 2 0 (h_step_hyp_14074 0 2 h_ne_hyp_266) h)
    have core_arithmetic_le_lem_1308 : w (a 3) < norm_le_lem w a := by
      refine lt_of_le_of_ne (hle 3) fun h3 => ?_
      have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
      have hlt : w (a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8) < norm_le_lem w a ^ 8 :=
        lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
          (max_lt (h_step_hyp_9564 1 l1) (h_step_hyp_9564 2 sqrtNormIntegralDef))) (h_step_hyp_9564 0 convexMeasureDef_642))
      rw [← e, map_pow, h3] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => w (a k))
    have ht' : norm_le_lem w a = w (a t) := ht
    have core_arithmetic_eq_lem_7230 : ∀ t, w (a t) < norm_le_lem w a := by intro t; fin_cases t <;> assumption
    have hlt := core_arithmetic_eq_lem_7230 t
    rw [← ht'] at hlt
    exact lt_irrefl _ hlt
  have h1 := hp 0 1 matrix_linear_le_lem_662 h0
  have h2 := hp 0 2 h_ne_hyp_266 h0
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · have hpos : 0 < norm_le_lem w a ^ 4 := lt_of_le_of_lt zero_le matrix_linear_le_lem_662
    have hP : w ((a 1 ^ 4 - a 0 ^ 4) * (a 1 ^ 4 + a 0 ^ 4)) < norm_le_lem w a ^ 8 := by
      have hy : w (a 1 ^ 4 + a 0 ^ 4) ≤ norm_le_lem w a ^ 4 :=
        le_trans (Valuation.map_add _ _ _)
          (max_le (by rw [map_pow]; exact pow_le_pow_left' (hle 1) 4)
          (by rw [map_pow]; exact pow_le_pow_left' (hle 0) 4))
      rw [map_mul, show 8 = 4 + 4 from rfl, pow_add]
      calc w (a 1 ^ 4 - a 0 ^ 4) * w (a 1 ^ 4 + a 0 ^ 4)
          ≤ w (a 1 ^ 4 - a 0 ^ 4) * norm_le_lem w a ^ 4 := mul_le_mul' le_rfl hy
        _ < norm_le_lem w a ^ 4 * norm_le_lem w a ^ 4 := mul_lt_mul_of_pos_right (h_step_hyp_14074 0 1 matrix_linear_le_lem_662) hpos
    have h_eq_hyp_7938 : w (a 2 ^ 8) = norm_le_lem w a ^ 8 := by rw [map_pow, h2]
    have e : a 3 ^ 8 = a 2 ^ 8 + (a 1 ^ 4 - a 0 ^ 4) * (a 1 ^ 4 + a 0 ^ 4) := by
      linear_combination heq
    have h_le_hyp_14880 : w (a 3) ^ 8 = norm_le_lem w a ^ 8 := by
      rw [← map_pow, e, Valuation.map_add_eq_of_lt_left _ (by rw [h_eq_hyp_7938]; exact hP), h_eq_hyp_7938]
    exact le_antisymm (hle 3)
      ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : 8 ≠ 0)).mp h_le_hyp_14880.ge)

theorem artin_galois_eq_lem_10112 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (s : Bool) :
    polynomial_rings_eq_lem_2 D w (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)) =
      max (w (mvpoly_poly_coeff_ne_zero_lem D a 0 2)) (w (mvpoly_poly_coeff_ne_zero_lem D a 1 3)) / norm_le_lem w a ^ 2 := by
  have hA := (artin_galois_eq_lem_9508 D w a z hz (1, s)).1
  unfold polynomial_rings_eq_lem_2
  rw [hA]
  cases s
  · rfl
  · exact congrArg (· / norm_le_lem w a ^ 2) (max_comm _ _)

theorem artin_galois_eq_lem_9560 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (d : S.Dir)
    (htop : ∀ i, S.w d (a i) = norm_le_lem (S.w d) a) : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.polynomial_rings_lt_lem_158 (a k))
  intro i
  have hle : S.polynomial_rings_lt_lem_158 (a i) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a := Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (a k)) (Finset.mem_univ i)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have ht' : norm_le_lem S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 (a t) := ht
  rw [ht'] at hlt
  have h := artin_galois_lt_lem_548 S hlt d
  rw [htop i, htop t] at h
  exact lt_irrefl _ h

theorem artin_galois_le_lem_838 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (d : S.Dir)
    (s : Bool) (hr : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)))
    (hc : ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)) < 1)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)) ≤ X ^ 2) :
    S.w d (coreArithmeticDef_576 D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s))) ≤ X := by
  unfold CombinatoricsGraphNs72 at hr
  rw [if_neg hc] at hr
  have hnb : absDef (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)) <
      IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)) ^ 8 :=
    lt_of_lt_of_le hr.2.1 (one_le_pow_of_one_le' (not_lt.mp hc) 8)
  have h2 : S.w d (coreArithmeticDef_576 D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s))) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ IsConvexMeasureExistsPred82
    unfold IsCoreArithmeticLtPred20
    rw [if_pos hnb]
    exact le_max_right _ _
  exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h2

theorem artin_galois_prop_lem_3022 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hN : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir) (s : Bool)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4)
    (tendsto_eq_lem_100 : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) →
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, artin_galois_exists_lem_838, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    artin_galois_exists_lem_212 S.polynomial_rings_lt_lem_158 a h_step_hyp_18170
  have h_ne_hyp_138 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_ne_hyp_34 : k ≠ l := by rcases artin_galois_exists_lem_838 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_ne_hyp_440 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have htop := artin_galois_eq_lem_1028 (S.w d) a heq hon
  have hL : ∀ u v, S.w d (mvpoly_poly_coeff_ne_zero_lem D a u v / (a u * a v)) = S.w d (mvpoly_poly_coeff_ne_zero_lem D a u v) * (norm_le_lem (S.w d) a ^ 2)⁻¹ :=
    fun u v => by rw [map_div₀, map_mul, htop u, htop v, sq, div_eq_mul_inv]
  have h_step_hyp_41426 : ∀ u v, S.w d (mvpoly_poly_coeff_ne_zero_lem D a u v / (a u * a v)) ≤ tensor_liouville_eq_lem D (S.w d) a := fun u v => by
    rw [hL, tensor_liouville_eq_lem, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (u, v))) le_rfl
  set core_arithmetic_le_lem_4224 := polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)) with hnc
  have matrix_linear_eq_lem_14132 : S.w d (mvpoly_poly_coeff_ne_zero_lem D a k l / (a k * a l)) ≤ core_arithmetic_le_lem_4224 := by
    rw [hL, hnc, artin_galois_eq_lem_10112 D (S.w d) a z hz s, div_eq_mul_inv]
    refine mul_le_mul' ?_ le_rfl
    rcases artin_galois_exists_lem_838 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hZ' : (core_arithmetic_le_lem_4224 * tensor_liouville_eq_lem D (S.w d) a) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ IsConvexMeasureExistsPred82
    rw [← (artin_galois_eq_lem_9508 D (S.w d) a z hz (1, s)).2]
    unfold IsCoreArithmeticLtPred20
    exact le_max_of_le_left (le_max_left _ _)
  obtain ⟨s1, s2⟩ := artin_galois_eq_lem_1550 (S.w d) e _ _ _ _ _ _ _ _ _
    (artin_galois_prop_lem_3014 S a e he i j h_ne_hyp_138 hi hj d)
    (artin_galois_prop_lem_3014 S a e he k l h_ne_hyp_34 hk hl d)
    (artin_galois_prop_lem_3014 S a e he m n h_ne_hyp_440 hm hn d)
    (artin_galois_eq_lem_3686 S a heq hN h1.1 i j hij d)
    (artin_galois_eq_lem_10376 S a heq hN h1.2.1 k l artin_galois_exists_lem_838 d)
    (artin_galois_eq_lem_4878 S a heq hN h1.2.2 m n hmn d)
  have sq_le : ∀ γ : Γ, γ ^ 2 ≤ X ^ 2 → γ ≤ X := fun γ h =>
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  refine ⟨?_, ?_⟩
  · by_cases hc : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4)
    · exact tendsto_eq_lem_100 hc
    · replace hc := not_lt.mp hc
      have hA : S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) ≤ S.w d (mvpoly_poly_coeff_ne_zero_lem D a k l / (a k * a l)) := by
        rw [← artin_galois_prop_lem_3014 S a e he i j h_ne_hyp_138 hi hj d,
          ← artin_galois_prop_lem_3014 S a e he k l h_ne_hyp_34 hk hl d, map_mul, map_mul,
          artin_galois_eq_lem_3686 S a heq hN h1.1 i j hij d,
          artin_galois_eq_lem_10376 S a heq hN h1.2.1 k l artin_galois_exists_lem_838 d]
        exact mul_le_mul' le_rfl (pow_le_pow_left' hc 2)
      apply sq_le
      rw [s1]
      calc S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) ^ 2 * S.w d (mvpoly_poly_coeff_ne_zero_lem D a k l / (a k * a l)) *
            S.w d (mvpoly_poly_coeff_ne_zero_lem D a m n / (a m * a n))
          ≤ tensor_liouville_eq_lem D (S.w d) a * core_arithmetic_le_lem_4224 * core_arithmetic_le_lem_4224 * tensor_liouville_eq_lem D (S.w d) a := by
            rw [sq]
            exact mul_le_mul' (mul_le_mul' (mul_le_mul' (h_step_hyp_41426 i j) (hA.trans matrix_linear_eq_lem_14132)) matrix_linear_eq_lem_14132) (h_step_hyp_41426 m n)
        _ = (core_arithmetic_le_lem_4224 * tensor_liouville_eq_lem D (S.w d) a) ^ 2 := by rw [sq]; ac_rfl
        _ ≤ X ^ 2 := hZ'
  · apply sq_le
    rw [s2]
    calc S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) * S.w d (mvpoly_poly_coeff_ne_zero_lem D a k l / (a k * a l)) ^ 2 *
          S.w d (mvpoly_poly_coeff_ne_zero_lem D a m n / (a m * a n))
        ≤ tensor_liouville_eq_lem D (S.w d) a * (core_arithmetic_le_lem_4224 * core_arithmetic_le_lem_4224) * tensor_liouville_eq_lem D (S.w d) a := by
          rw [sq]
          exact mul_le_mul' (mul_le_mul' (h_step_hyp_41426 i j) (mul_le_mul' matrix_linear_eq_lem_14132 matrix_linear_eq_lem_14132)) (h_step_hyp_41426 m n)
      _ = (core_arithmetic_le_lem_4224 * tensor_liouville_eq_lem D (S.w d) a) ^ 2 := by rw [sq]; ac_rfl
      _ ≤ X ^ 2 := hZ'


theorem artin_galois_le_lem_462 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : ConvexMeasureNs14 2 w δ) (h2 : w 2 ≤ 1) (h : F) :
    w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
  have m1 := hA.mul h h
  have log_sum_prod_exists_lem := hA.mul (h ^ 2) (h ^ 2)
  have abelian_heights_eq_lem_2914 := hA.mul (h ^ 4) (h ^ 4)
  have a1 : h ^ 4 * h ^ 4 = h ^ 8 := by ring
  have a2 : h ^ 2 * h ^ 2 = h ^ 4 := by ring
  have a3 : h * h = h ^ 2 := by ring
  rw [a1] at abelian_heights_eq_lem_2914
  rw [a2] at log_sum_prod_exists_lem
  rw [a3] at m1
  simp only [Nat.cast_ofNat] at m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914
  have e : δ (h ^ 8) - 8 * h ^ 7 * δ h = (δ (h ^ 8) - h ^ 4 * δ (h ^ 4) - h ^ 4 * δ (h ^ 4)) +
      2 * h ^ 4 * (δ (h ^ 4) - h ^ 2 * δ (h ^ 2) - h ^ 2 * δ (h ^ 2)) +
      2 * 2 * h ^ 6 * (δ (h ^ 2) - h * δ h - h * δ h) := by ring
  have h4 : w (2 * 2 : F) ≤ 1 := by rw [map_mul]; exact mul_le_one' h2 h2
  rw [e]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
  · refine abelian_heights_eq_lem_2914.trans (le_of_eq ?_)
    simp only [map_pow, ← pow_add]
  · rw [map_mul, map_mul, map_pow]
    calc w 2 * w h ^ 4 * w (δ (h ^ 4) - h ^ 2 * δ (h ^ 2) - h ^ 2 * δ (h ^ 2))
        ≤ 1 * w h ^ 4 * (w 2 * (w (h ^ 2) * w (h ^ 2))) := mul_le_mul' (mul_le_mul' h2 le_rfl) log_sum_prod_exists_lem
      _ = w 2 * w h ^ 8 := by
          simp only [map_pow, one_mul, ← pow_add]
          rw [mul_comm]; simp only [mul_assoc, ← pow_add]
  · rw [map_mul, map_mul, map_pow]
    calc w (2 * 2 : F) * w h ^ 6 * w (δ (h ^ 2) - h * δ h - h * δ h)
        ≤ 1 * w h ^ 6 * (w 2 * (w h * w h)) := mul_le_mul' (mul_le_mul' h4 le_rfl) m1
      _ = w 2 * w h ^ 8 := by
          rw [one_mul, ← sq, mul_comm, mul_assoc, ← pow_add]

theorem artin_galois_prop_lem_1342 {F : Type} [Field F]
    (h_eq_hyp_2080 h_step_hyp_52356 sumDef_148 contDerivSumDef h_step_hyp_15922 h_step_hyp_50966 h_step_hyp_22270 h_step_hyp_59774 h_step_hyp_8762 h B E e1 e2 ρ : F) (hh : h ≠ 0) (hB : B ≠ 0) (hE : E ≠ 0)
    (h2 : (2 : F) ≠ 0) (r1 : h_step_hyp_22270 = h ^ 8 * h_step_hyp_15922 + E * h_step_hyp_50966 + e1) (r2 : h_step_hyp_50966 = 8 * h ^ 7 * h_step_hyp_52356 + e2)
    (matrix_linear_le_lem_238 : h_step_hyp_15922 = 2 * (4 * B ^ 7 * h_eq_hyp_2080 + (B ^ 4 - 1) + ρ)) (matrix_linear_le_lem_1950 : h_step_hyp_59774 = 8 * B ^ 7 * sumDef_148)
    (val_fld_864 : h_step_hyp_8762 = h ^ 8 * h_step_hyp_59774 + E * (8 * h ^ 7 * contDerivSumDef)) :
    h ^ 4 * E * (contDerivSumDef / h) * ((h_step_hyp_22270 * contDerivSumDef - h_step_hyp_52356 * h_step_hyp_8762) / (h ^ 8 * E * h)) / 2 =
      h ^ 4 * (contDerivSumDef / h) * (B ^ 8 * (4 * ((h_eq_hyp_2080 * contDerivSumDef - h_step_hyp_52356 * sumDef_148) / (B * h))) +
        ((B ^ 4 - 1) * (contDerivSumDef / h) + ρ * (contDerivSumDef / h) + (E * e2 + e1) * (contDerivSumDef / h) / (2 * h ^ 8))) := by
  subst r1 r2 matrix_linear_le_lem_238 matrix_linear_le_lem_1950 val_fld_864
  field_simp
  ring

theorem artin_galois_prop_lem_2900 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : ConvexMeasureNs14 2 w δ) (h2 : w 2 < 1)
    (h_ne_zero_hyp_556 : (2 : F) ≠ 0)
    (hrel : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (b : Fin 4 → F) (hb1 : b 1 ≠ 0) (h_mem_hyp_4052 : b 3 ≠ 0) (hw : w (b 1) = w (b 3))
    (c : F) (h_le_hyp_2116 : c ^ 8 = 1) (hB : w (c * (b 0 / b 1) - 1) < 1)
    (hE : (c * (b 0 / b 1)) ^ 8 - 1 ≠ 0)
    (linear_recurrence_eq_lem_486 : w (((c * (b 0 / b 1)) ^ 4 - 1) * lam D b) <
      w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)))
    (linear_recurrence_eq_lem_500 : w (2 * lam D b) < w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)))
    (linear_recurrence_eq_lem_320 : w (((c * (b 0 / b 1)) ^ 8 - 1) * lam D b) <
      w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3))) :
    w (coreArithmeticDef_576 D δ b) = w (lam D b) * w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)) := by
  have hL : lam D b = D (b 1 / b 3) / (b 1 / b 3) := by
    unfold lam mvpoly_poly_coeff_ne_zero_lem
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have hbe : artinGaloisDef_44 b / b 3 ^ 8 = (b 1 / b 3) ^ 8 * ((c * (b 0 / b 1)) ^ 8 - 1) := by
    unfold artinGaloisDef_44
    rw [mul_pow, h_le_hyp_2116, one_mul]
    field_simp
  have h_step_hyp_40776 : artinGaloisDef_44 b / (2 * b 1 ^ 4 * b 3 ^ 4) =
      (b 1 / b 3) ^ 4 * ((c * (b 0 / b 1)) ^ 8 - 1) / 2 := by
    unfold artinGaloisDef_44
    rw [mul_pow, h_le_hyp_2116, one_mul]
    field_simp
  have h_step_hyp_18508 : w (b 1 / b 3) = 1 := by
    rw [map_div₀, hw, div_self (by simpa using h_mem_hyp_4052)]
  have infPlaceFinPlaceDiscrDef : b 1 / b 3 ≠ 0 := div_ne_zero hb1 h_mem_hyp_4052
  have abs_exists_lem_488 : coreArithmeticDef_576 D δ b = artinGaloisDef_44 b / (2 * b 1 ^ 4 * b 3 ^ 4) * lam D b *
      symbol D δ (artinGaloisDef_44 b / b 3 ^ 8) (b 1 / b 3) := by
    unfold coreArithmeticDef_576; ring
  rw [abs_exists_lem_488, h_step_hyp_40776, hbe, hL]
  rw [hL] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320
  generalize c * (b 0 / b 1) = B at *
  generalize b 1 / b 3 = h at *
  have hwB : w B = 1 := by
    have e : B = 1 + (B - 1) := by ring
    rw [e]; exact Valuation.map_one_add_of_lt _ hB
  have hB0 : B ≠ 0 := by intro h0; rw [h0, map_zero] at hwB; exact zero_ne_one hwB
  set E := B ^ 8 - 1 with h_step_hyp_46612
  set L := D h / h with h_log_abs_hyp_20
  set J := 4 * symbol D δ B h with h_log_height_sum_hyp_2
  have hρ := hrel B hB
  have he1 := hA.mul (h ^ 8) E
  have matrix_linear_eq_lem_6442 := artin_galois_le_lem_462 w δ hA h2.le h
  simp only [Nat.cast_ofNat] at he1
  have coreArithmeticDef_2274 := artin_galois_prop_lem_1342 (δ B) (δ h) (D B) (D h) (δ E) (δ (h ^ 8)) (δ (h ^ 8 * E))
    (D E) (D (h ^ 8 * E)) h B E (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))
    (δ (h ^ 8) - 8 * h ^ 7 * δ h) (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) infPlaceFinPlaceDiscrDef hB0 hE h_ne_zero_hyp_556
    (by ring) (by ring) (by field_simp; ring)
    (by rw [h_step_hyp_46612, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero]
        simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring)
    (by rw [Derivation.leibniz, Derivation.leibniz_pow]
        simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring)
  have h_eq_hyp_1326 : h ^ 4 * E / 2 * L * symbol D δ (h ^ 8 * E) h =
      h ^ 4 * L * (B ^ 8 * J + (((B ^ 4 - 1) * L + (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) +
        (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) * L /
          (2 * h ^ 8))) := by
    rw [h_log_abs_hyp_20, h_log_height_sum_hyp_2]; unfold symbol
    rw [← coreArithmeticDef_2274]; ring
  rw [h_eq_hyp_1326]
  have core_arithmetic_exists_lem_718 : w 2 ≠ 0 := by simpa using h_ne_zero_hyp_556
  have h_lt_hyp_1466 : w J ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le linear_recurrence_eq_lem_500)
  have h_step_hyp_54350 : w (B ^ 8 * J) = w J := by rw [map_mul, map_pow, hwB, one_pow, one_mul]
  have t2 : w ((δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) < w J := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' hρ le_rfl) ?_
    have val_fld_2436 : w (B ^ 2 - 1) ≤ 1 :=
      Valuation.map_sub_le _ (by rw [map_pow, hwB, one_pow]) (by rw [map_one])
    have a1 : w (2 * (B ^ 2 - 1)) * w L < w J := by
      refine lt_of_le_of_lt ?_ linear_recurrence_eq_lem_500
      rw [map_mul, map_mul]
      exact mul_le_mul' (by simpa using mul_le_mul' (le_refl (w 2)) val_fld_2436) le_rfl
    have a2 : w 4 * w L < w J := by
      refine lt_of_le_of_lt ?_ linear_recurrence_eq_lem_500
      rw [map_mul, show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_le_mul' (by simpa using mul_le_mul' (le_refl (w 2)) h2.le) le_rfl
    have a3 : w (B ^ 8 - 1) * w L < w J := by rw [← map_mul]; exact linear_recurrence_eq_lem_320
    rcases max_choice (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))) with hm | hm <;> rw [hm]
    · exact a1
    · rcases max_choice (w 4) (w (B ^ 8 - 1)) with hm' | hm' <;> rw [hm']
      · exact a2
      · exact a3
  have matrix_linear_le_lem_2088 : w ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) *
      L / (2 * h ^ 8)) < w J := by
    have e : (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) *
        L / (2 * h ^ 8) = ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) +
          (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) / 2) * L * (h ^ 8)⁻¹ := by
      field_simp
    rw [e, map_mul, map_mul, map_inv₀, map_pow, h_step_hyp_18508, one_pow, inv_one, mul_one]
    refine lt_of_le_of_lt (mul_le_mul' ?_ le_rfl) (show w E * w L < w J by rw [← map_mul]; exact linear_recurrence_eq_lem_320)
    have H : w (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8)))
        ≤ w 2 * w E := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul]
        calc w E * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w E * (w 2 * w h ^ 8) := mul_le_mul' le_rfl matrix_linear_eq_lem_6442
          _ = w 2 * w E := by rw [h_step_hyp_18508, one_pow, mul_one, mul_comm]
      · refine he1.trans (le_of_eq ?_)
        rw [map_pow, h_step_hyp_18508, one_pow, one_mul]
    have e2 : (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) =
        2 * ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) +
          (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) / 2) := by
      field_simp
    rw [e2, map_mul] at H
    have := mul_le_mul' (le_refl (w 2)⁻¹) H
    rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ core_arithmetic_exists_lem_718, one_mul, one_mul] at this
  have h_prod_mem_hyp_4 : w (((B ^ 4 - 1) * L + (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) +
      (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) * L /
        (2 * h ^ 8)) < w (B ^ 8 * J) := by
    rw [h_step_hyp_54350]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt linear_recurrence_eq_lem_486 t2)) matrix_linear_le_lem_2088)
  rw [map_mul, map_mul, Valuation.map_add_eq_of_lt_left _ h_prod_mem_hyp_4, h_step_hyp_54350, map_pow, h_step_hyp_18508, one_pow,
    one_mul]

theorem artin_galois_le_lem_3554 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : ConvexMeasureNs14 2 w δ) (h2 : w 2 ≤ 1) (c : F) (h_eq_hyp_1426 : c ^ 4 = 1) : w (4 * δ c) ≤ w 2 := by
  have hwc : w c = 1 := by
    have h : w c ^ 4 = 1 := by rw [← map_pow, h_eq_hyp_1426, map_one]
    exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)
  have m1 := hA.mul c c
  have log_sum_prod_exists_lem := hA.mul (c ^ 2) (c ^ 2)
  have m0 := hA.mul 1 1
  simp only [Nat.cast_ofNat, map_one, mul_one, one_mul] at m1 log_sum_prod_exists_lem m0
  rw [show c * c = c ^ 2 by ring] at m1
  rw [show c ^ 2 * c ^ 2 = c ^ 4 by ring, h_eq_hyp_1426] at log_sum_prod_exists_lem
  have e : 4 * δ c = c⁻¹ ^ 3 * (-(δ 1 - δ 1 - δ 1) - (δ 1 - c ^ 2 * δ (c ^ 2) - c ^ 2 * δ (c ^ 2)) -
      2 * c ^ 2 * (δ (c ^ 2) - c * δ c - c * δ c)) := by
    have hc0 : c ≠ 0 := by rintro rfl; norm_num at h_eq_hyp_1426
    field_simp
    ring
  rw [e, map_mul, map_pow, map_inv₀, hwc, inv_one, one_pow, one_mul]
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · rw [Valuation.map_neg]; exact m0
  · refine log_sum_prod_exists_lem.trans (le_of_eq ?_)
    rw [map_pow, hwc, one_pow, mul_one, mul_one]
  · rw [map_mul, map_mul, map_pow, hwc, one_pow, mul_one]
    calc w 2 * w (δ (c ^ 2) - c * δ c - c * δ c) ≤ w 2 * (w 2 * (w c * w c)) :=
          mul_le_mul' le_rfl m1
      _ ≤ 1 * w 2 := by rw [hwc, mul_one, mul_one]; exact mul_le_mul' h2 le_rfl
      _ = w 2 := one_mul _

theorem artin_galois_eq_lem_9230 {F : Type} [Field F]
    (x y t c h_step_hyp_32164 h_step_hyp_36304 h_le_hyp_14614 h_step_hyp_36564 h_step_hyp_45978 h_step_hyp_52356 h_step_hyp_26788 h_step_hyp_6000 h_step_hyp_41068 φ derivCoeffNatDegDef CoreArithmeticNs834 PolynomialRingsNs280 Q : F) (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : t ≠ 0) (hc : c ≠ 0) :
    4 * ((h_step_hyp_6000 * ((t * CoreArithmeticNs834 - y * PolynomialRingsNs280) / t ^ 2) - h_step_hyp_41068 * (c * ((y * derivCoeffNatDegDef - x * CoreArithmeticNs834) / y ^ 2))) /
      (c * (x / y) * (y / t))) - Q =
      (4 * (x * (PolynomialRingsNs280 * h_step_hyp_36304 - h_le_hyp_14614 * CoreArithmeticNs834) - derivCoeffNatDegDef * (t * h_step_hyp_36304 - h_le_hyp_14614 * y) + h_step_hyp_32164 * (t * CoreArithmeticNs834 - PolynomialRingsNs280 * y)) -
        Q * (x * y * t)) / (x * y * t) +
      4 * ((h_step_hyp_6000 - h_step_hyp_26788 - φ * (c * ((y * derivCoeffNatDegDef - x * CoreArithmeticNs834) / y ^ 2))) / (c * (x / y))) *
        (((t * CoreArithmeticNs834 - y * PolynomialRingsNs280) / t ^ 2) / (y / t)) -
      4 * ((h_step_hyp_41068 - h_step_hyp_52356 - φ * ((t * CoreArithmeticNs834 - y * PolynomialRingsNs280) / t ^ 2)) / (y / t)) *
        (((y * derivCoeffNatDegDef - x * CoreArithmeticNs834) / y ^ 2) / (x / y)) +
      4 * ((h_step_hyp_26788 - c * h_step_hyp_45978 - x / y * h_step_hyp_36564) / (c * (x / y))) * (((t * CoreArithmeticNs834 - y * PolynomialRingsNs280) / t ^ 2) / (y / t)) +
      4 * h_step_hyp_36564 / c * (((t * CoreArithmeticNs834 - y * PolynomialRingsNs280) / t ^ 2) / (y / t)) -
      4 * ((h_step_hyp_32164 - x / y * h_step_hyp_36304 - y * h_step_hyp_45978) / x) * (((t * CoreArithmeticNs834 - y * PolynomialRingsNs280) / t ^ 2) / (y / t)) +
      4 * ((h_step_hyp_36304 - y / t * h_le_hyp_14614 - t * h_step_hyp_52356) / y) * (((y * derivCoeffNatDegDef - x * CoreArithmeticNs834) / y ^ 2) / (x / y)) := by
  field_simp
  ring

theorem artin_galois_le_lem_2470 {F : Type} [Field F] (w : Valuation F Γ) (ε den d : F) (Λ : Γ)
    (h2 : w 2 ≤ 1) (hden : den ≠ 0) (hε : w ε ≤ w 2 * w den) (hd : w d ≤ Λ) :
    w (4 * (ε / den) * d) ≤ w 2 * Λ := by
  have hw0 : w den ≠ 0 := by simpa using hden
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have hq : w (ε / den) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    have := mul_le_mul' hε (le_refl (w den)⁻¹)
    rwa [mul_assoc, mul_inv_cancel₀ hw0, mul_one] at this
  rw [map_mul, map_mul]
  calc w 4 * w (ε / den) * w d ≤ 1 * w 2 * Λ := mul_le_mul' (mul_le_mul' h4 hq) hd
    _ = w 2 * Λ := by rw [one_mul]

theorem artin_galois_prop_lem_970 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (hA : ConvexMeasureNs14 2 w δ)
    (φ : F) (hφ : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1)
    (x y t c Q : F) (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) (h_eq_hyp_1426 : c ^ 4 = 1) (h_step_hyp_3686 : D c = 0)
    (Λ : Γ) (hΛ : Λ ≠ 0) (l1 : w (D x / x - D y / y) ≤ Λ) (sqrtNormIntegralDef : w (D y / y - D t / t) ≤ Λ)
    (hn : w (4 * (x * (D t * δ y - δ t * D y) - D x * (t * δ y - δ t * y) +
      δ x * (t * D y - D t * y)) - Q * (x * y * t)) < Λ * w (x * y * t)) :
    w (4 * symbol D δ' (c * (x / y)) (y / t) - Q) < Λ := by
  have hc : c ≠ 0 := by rintro rfl; norm_num at h_eq_hyp_1426
  have hwc : w c = 1 := by
    have h : w c ^ 4 = 1 := by rw [← map_pow, h_eq_hyp_1426, map_one]
    exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)
  have hDA : D (x / y) = (y * D x - x * D y) / y ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have h_eq_hyp_6942 : D (y / t) = (t * D y - y * D t) / t ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have h_step_hyp_11050 : D (c * (x / y)) = c * ((y * D x - x * D y) / y ^ 2) := by
    rw [Derivation.leibniz, h_step_hyp_3686, hDA]; simp only [smul_eq_mul, mul_zero, add_zero]
  have polynomialRingsDef_188 : ((t * D y - y * D t) / t ^ 2) / (y / t) = D y / y - D t / t := by field_simp
  have dA : ((y * D x - x * D y) / y ^ 2) / (x / y) = D x / x - D y / y := by field_simp
  have h2' := h2.le
  have h_le_hyp_10762 : w 2 * Λ < Λ := mul_lt_of_lt_one_left (zero_lt_iff.mpr hΛ) h2
  have hφ1 := hφ (c * (x / y))
  rw [h_step_hyp_11050] at hφ1
  have hφ2 := hφ (y / t)
  rw [h_eq_hyp_6942] at hφ2
  have abelian_heights_eq_lem_2914 := hA.mul c (x / y)
  have val_fld_1812 := hA.mul (x / y) y
  rw [div_mul_cancel₀ x hy] at val_fld_1812
  have val_fld_5106 := hA.mul (y / t) t
  rw [div_mul_cancel₀ y ht] at val_fld_5106
  simp only [Nat.cast_ofNat] at abelian_heights_eq_lem_2914 val_fld_1812 val_fld_5106
  unfold symbol
  rw [h_eq_hyp_6942, h_step_hyp_11050, artin_galois_eq_lem_9230 x y t c (δ x) (δ y) (δ t) (δ c) (δ (x / y)) (δ (y / t))
    (δ (c * (x / y))) (δ' (c * (x / y))) (δ' (y / t)) φ (D x) (D y) (D t) Q hx hy ht hc, polynomialRingsDef_188, dA]
  have h_ne_zero_hyp_480 : x * y * t ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) ht
  have t0 : w ((4 * (x * (D t * δ y - δ t * D y) - D x * (t * δ y - δ t * y) +
      δ x * (t * D y - D t * y)) - Q * (x * y * t)) / (x * y * t)) < Λ := by
    have hw0 : w (x * y * t) ≠ 0 := by simpa using h_ne_zero_hyp_480
    rw [map_div₀, div_eq_mul_inv]
    calc _ < Λ * w (x * y * t) * (w (x * y * t))⁻¹ :=
          mul_lt_mul_of_pos_right hn (zero_lt_iff.mpr (inv_ne_zero hw0))
      _ = Λ := by rw [mul_assoc, mul_inv_cancel₀ hw0, mul_one]
  have t1 := artin_galois_le_lem_2470 w _ _ _ Λ h2' (mul_ne_zero hc (div_ne_zero hx hy)) hφ1 sqrtNormIntegralDef
  have t2 := artin_galois_le_lem_2470 w _ _ _ Λ h2' (div_ne_zero hy ht) hφ2 l1
  have matrix_linear_le_lem_2088 := artin_galois_le_lem_2470 w _ _ _ Λ h2' (mul_ne_zero hc (div_ne_zero hx hy))
    (abelian_heights_eq_lem_2914.trans (le_of_eq (by rw [map_mul]))) sqrtNormIntegralDef
  have matrix_linear_eq_lem_12402 := artin_galois_le_lem_2470 w _ _ (D y / y - D t / t) Λ h2' hx
    (val_fld_1812.trans (le_of_eq (by rw [← map_mul, div_mul_cancel₀ x hy]))) sqrtNormIntegralDef
  have matrix_linear_prop_lem_1706 := artin_galois_le_lem_2470 w _ _ (D x / x - D y / y) Λ h2' hy
    (val_fld_5106.trans (le_of_eq (by rw [← map_mul, div_mul_cancel₀ y ht]))) l1
  have matrix_linear_lt_lem_352 : w (4 * δ c / c * (D y / y - D t / t)) ≤ w 2 * Λ := by
    rw [map_mul, map_div₀, hwc, div_one]
    exact mul_le_mul' (artin_galois_le_lem_3554 w δ hA h2' c h_eq_hyp_1426) sqrtNormIntegralDef
  have L := fun {u v : F} (hu : w u < Λ) (core_arithmetic_eq_lem_15176 : w v < Λ) =>
    (⟨lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hu core_arithmetic_eq_lem_15176),
      lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hu core_arithmetic_eq_lem_15176)⟩ : w (u + v) < Λ ∧ w (u - v) < Λ)
  exact (L (L (L (L (L (L t0 (t1.trans_lt h_le_hyp_10762)).1 (t2.trans_lt h_le_hyp_10762)).2 (matrix_linear_le_lem_2088.trans_lt h_le_hyp_10762)).1
    (matrix_linear_lt_lem_352.trans_lt h_le_hyp_10762)).1 (matrix_linear_eq_lem_12402.trans_lt h_le_hyp_10762)).2 (matrix_linear_prop_lem_1706.trans_lt h_le_hyp_10762)).1

theorem artin_galois_lt_lem_640 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (z : K) (hz : z ^ 8 = -1) (A : F) (hA : w (A ^ 4 - 1) < 1) :
    ∃ κ : K, κ ^ 4 = 1 ∧ w (algebraMap K F κ * A - 1) < 1 := by
  set ι := z ^ 4 with hι
  have h_step_hyp_11552 : ι ^ 2 = -1 := by rw [hι, ← pow_mul]; exact hz
  have hι' : (algebraMap K F ι) ^ 2 = -1 := by rw [← map_pow, h_step_hyp_11552, map_neg, map_one]
  by_contra hno
  push_neg at hno
  have h1 := hno 1 (by norm_num)
  have h2 := hno (-1) (by norm_num)
  have h3 := hno ι (by rw [show 4 = 2 * 2 from rfl, pow_mul, h_step_hyp_11552]; norm_num)
  have h4 := hno (-ι) (by rw [show 4 = 2 * 2 from rfl, pow_mul, neg_sq, h_step_hyp_11552]; norm_num)
  have e : (algebraMap K F 1 * A - 1) * (algebraMap K F (-1) * A - 1) *
      ((algebraMap K F ι * A - 1) * (algebraMap K F (-ι) * A - 1)) = -(A ^ 4 - 1) := by
    simp only [map_one, map_neg]
    linear_combination (A ^ 2 - 1) * A ^ 2 * hι'
  have := one_le_mul (one_le_mul h1 h2) (one_le_mul h3 h4)
  have hA' : w (-(A ^ 4 - 1)) < 1 := by rwa [Valuation.map_neg]
  rw [← e, map_mul, map_mul, map_mul] at hA'
  exact absurd hA' (not_lt.mpr this)

theorem artin_galois_prop_lem_3106 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (b : Fin 4 → F) (polynomial_rings_eq_lem_496 : b 0 ≠ 0) (hb1 : b 1 ≠ 0)
    (h_mem_hyp_4052 : b 3 ≠ 0) (Q : F) (hQ : S.polynomial_rings_lt_lem_158 Q = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (hep : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≠ 0)
    (hn : S.polynomial_rings_lt_lem_158 (4 * (b 0 * (D (b 3) * S.δ0 (b 1) - S.δ0 (b 3) * D (b 1)) -
      D (b 0) * (b 3 * S.δ0 (b 1) - S.δ0 (b 3) * b 1) + S.δ0 (b 0) * (b 3 * D (b 1) -
        D (b 3) * b 1)) - Q * (b 0 * b 1 * b 3)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * S.polynomial_rings_lt_lem_158 (b 0 * b 1 * b 3))
    (l1 : S.polynomial_rings_lt_lem_158 (D (b 0) / b 0 - D (b 1) / b 1) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (sqrtNormIntegralDef : S.polynomial_rings_lt_lem_158 (D (b 1) / b 1 - D (b 3) / b 3) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (h_le_hyp_4022 : S.polynomial_rings_lt_lem_158 (lam D b) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) (d : S.Dir) (hw : S.w d (b 1) = S.w d (b 3))
    (val_fld_5760 : S.w d ((b 0 / b 1) ^ 4 - 1) < 1) (hE : (b 0 / b 1) ^ 8 - 1 ≠ 0)
    (schemes_curves_mem_lem_272 : S.w d ((b 0 / b 1) ^ 4 - 1) * S.w d (lam D b) < S.w d Q) :
    S.w d (coreArithmeticDef_576 D (S.δ d) b) = S.w d (lam D b) * S.w d Q := by
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at this
  have hs0 : S.polynomial_rings_lt_lem_158 2 < 1 := by have := S.small; exact_mod_cast this
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  obtain ⟨κ, h_le_hyp_1802, hB⟩ := artin_galois_lt_lem_640 (S.w d) z hz (b 0 / b 1) val_fld_5760
  set c := algebraMap K F κ with h_step_hyp_53444
  have h_eq_hyp_1426 : c ^ 4 = 1 := by rw [h_step_hyp_53444, ← map_pow, h_le_hyp_1802, map_one]
  have h_le_hyp_2116 : c ^ 8 = 1 := by rw [show 8 = 4 * 2 from rfl, pow_mul, h_eq_hyp_1426, one_pow]
  have h_step_hyp_3686 : D c = 0 := Derivation.map_algebraMap D κ
  have matrix_linear_eq_lem_1908 := S.matrix_linear_eq_lem_1908
  have h_lt_hyp_1466 := artin_galois_prop_lem_970 D S.polynomial_rings_lt_lem_158 S.δ0 (S.δ d) matrix_linear_eq_lem_1908 φ hφ hs0 (b 0) (b 1) (b 3) c Q
    polynomial_rings_eq_lem_496 hb1 h_mem_hyp_4052 h_eq_hyp_1426 h_step_hyp_3686 (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) hep l1 sqrtNormIntegralDef hn
  set J := 4 * symbol D (S.δ d) (c * (b 0 / b 1)) (b 1 / b 3) with h_log_height_sum_hyp_2
  have h_mem_hyp_1720 : S.polynomial_rings_lt_lem_158 J = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
    rw [← hQ]; exact Valuation.map_eq_of_sub_lt _ (by rw [hQ]; exact h_lt_hyp_1466)
  have h_disjoint_hyp_26 : S.w d J = S.w d Q := artin_galois_eq_lem_8226 S (by rw [hQ]; exact h_lt_hyp_1466) d
  have hwB : S.w d (c * (b 0 / b 1)) = 1 := by
    have e : c * (b 0 / b 1) = 1 + (c * (b 0 / b 1) - 1) := by ring
    rw [e]; exact Valuation.map_one_add_of_lt _ hB
  have val_fld_3474 : (c * (b 0 / b 1)) ^ 4 - 1 = (b 0 / b 1) ^ 4 - 1 := by rw [mul_pow, h_eq_hyp_1426, one_mul]
  have linear_recurrence_eq_lem_486 : S.w d (((c * (b 0 / b 1)) ^ 4 - 1) * lam D b) < S.w d J := by
    rw [val_fld_3474, map_mul, h_disjoint_hyp_26]; exact schemes_curves_mem_lem_272
  have linear_recurrence_eq_lem_500 : S.w d (2 * lam D b) < S.w d J := by
    refine artin_galois_lt_lem_548 S ?_ d
    rw [h_mem_hyp_1720, map_mul]
    calc S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (lam D b) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := mul_le_mul' le_rfl h_le_hyp_4022
      _ < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := mul_lt_of_lt_one_left (zero_lt_iff.mpr hep) hs0
  have linear_recurrence_eq_lem_320 : S.w d (((c * (b 0 / b 1)) ^ 8 - 1) * lam D b) < S.w d J := by
    refine lt_of_le_of_lt ?_ linear_recurrence_eq_lem_486
    have e : (c * (b 0 / b 1)) ^ 8 - 1 =
        ((c * (b 0 / b 1)) ^ 4 - 1) * ((c * (b 0 / b 1)) ^ 4 + 1) := by
      ring
    have h_le_hyp_6364 : S.w d ((c * (b 0 / b 1)) ^ 4 + 1) ≤ 1 :=
      Valuation.map_add_le _ (by rw [map_pow, hwB, one_pow]) (by rw [map_one])
    rw [e, map_mul, map_mul, map_mul]
    calc S.w d ((c * (b 0 / b 1)) ^ 4 - 1) * S.w d ((c * (b 0 / b 1)) ^ 4 + 1) * S.w d (lam D b)
        ≤ S.w d ((c * (b 0 / b 1)) ^ 4 - 1) * 1 * S.w d (lam D b) :=
          mul_le_mul' (mul_le_mul' le_rfl h_le_hyp_6364) le_rfl
      _ = _ := by rw [mul_one]
  have h_exp_le_hyp_114 : (c * (b 0 / b 1)) ^ 8 - 1 ≠ 0 := by rw [mul_pow, h_le_hyp_2116, one_mul]; exact hE
  have hrel := (core_arithmetic_eq_lem_21646 K F (S.w d) (S.δ d) (artin_galois_lt_lem_84 S d) (S.ap d)).2
  rw [artin_galois_prop_lem_2900 D (S.w d) (S.δ d) (S.ap d) (artin_galois_lt_lem_84 S d) h_ne_zero_hyp_556 hrel b
    hb1 h_mem_hyp_4052 hw c h_le_hyp_2116 hB h_exp_le_hyp_114 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320, h_disjoint_hyp_26]

theorem artin_galois_eq_lem_4038 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    polynomial_rings_eq_lem D δ (coreArithmeticDef_182 1 a) 0 = 4 * (a 0 * (D (a 3) * δ (a 2) - δ (a 3) * D (a 2)) -
      D (a 0) * (a 3 * δ (a 2) - δ (a 3) * a 2) + δ (a 0) * (a 3 * D (a 2) - D (a 3) * a 2)) := by
  unfold polynomial_rings_eq_lem mvpolyPolyMvpolyDef coreArithmeticDef_182
  congr 1
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem artin_galois_eq_lem_6034 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    polynomial_rings_eq_lem D δ (coreArithmeticDef_182 0 a) 0 = 4 * (a 1 * (D (a 2) * δ (a 3) - δ (a 2) * D (a 3)) -
      D (a 1) * (a 2 * δ (a 3) - δ (a 2) * a 3) + δ (a 1) * (a 2 * D (a 3) - D (a 2) * a 3)) := by
  unfold polynomial_rings_eq_lem mvpolyPolyMvpolyDef coreArithmeticDef_182
  congr 1
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem artin_galois_lt_lem_452 (r p e N : Γ) (hr : r ≠ 0) (he : e ≠ 0) (hp : p ≠ 0)
    (hN : N ≠ 0) (h : p < N ^ 4) : r / N ^ 4 * (e * p ^ 2) < p * e * r := by
  have val_fld_5996 : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  have e1 : r / N ^ 4 * (e * p ^ 2) = p * e * r * (p * (N ^ 4)⁻¹) := by
    rw [div_eq_mul_inv, sq]; ac_rfl
  have hlt : p * (N ^ 4)⁻¹ < 1 := by
    calc p * (N ^ 4)⁻¹ < N ^ 4 * (N ^ 4)⁻¹ :=
          mul_lt_mul_of_pos_right h (zero_lt_iff.mpr (inv_ne_zero val_fld_5996))
      _ = 1 := mul_inv_cancel₀ val_fld_5996
  rw [e1]
  exact mul_lt_of_lt_one_right (zero_lt_iff.mpr (mul_ne_zero (mul_ne_zero hp he) hr)) hlt

theorem artin_galois_lt_lem_480 {F : Type} [Field F] (w : Valuation F Γ) (N tensor_liouville_eq_lem : Γ)
    (n R P e m u s x y t : F) (hN : N ≠ 0) (h2 : w 2 < 1) (hR : w R = N ^ 4) (hP : w P = N ^ 4)
    (he : w e * N ^ 8 = tensor_liouville_eq_lem) (hep : tensor_liouville_eq_lem ≠ 0) (hx : w x = N) (hy : w y = N) (ht : w t = N)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (h_eq_hyp_3718 : w (n * R - P * (t * m)) < tensor_liouville_eq_lem * N ^ 7) (hm : w (m / (x * y) - e * u) < tensor_liouville_eq_lem)
    (hu : u - R ^ 2 = 2 * s) (hs : w s ≤ N ^ 8) :
    w (n - P * e * R * (x * y * t)) < tensor_liouville_eq_lem * w (x * y * t) := by
  have h_step_hyp_14068 : R ≠ 0 := by intro h0; rw [h0, map_zero] at hR; exact pow_ne_zero 4 hN hR.symm
  have h_ne_zero_hyp_480 : w (x * y * t) = N ^ 3 := by
    rw [map_mul, map_mul, hx, hy, ht]; simp only [pow_succ, pow_zero, one_mul]
  have key : n - P * e * R * (x * y * t) = ((n * R - P * (t * m)) +
      P * t * (x * y) * (m / (x * y) - e * u) + P * (x * y * t) * e * (2 * s)) / R := by
    rw [← hu]; field_simp; ring
  have h_lt_hyp_1798 : 0 < tensor_liouville_eq_lem * N ^ 7 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have polynomial_rings_eq_lem_4406 : w (P * t * (x * y) * (m / (x * y) - e * u)) < tensor_liouville_eq_lem * N ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, hP, ht, hx, hy]
    calc N ^ 4 * N * (N * N) * w (m / (x * y) - e * u) = N ^ 7 * w (m / (x * y) - e * u) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ < N ^ 7 * tensor_liouville_eq_lem := mul_lt_mul_of_pos_left hm (zero_lt_iff.mpr (pow_ne_zero _ hN))
      _ = tensor_liouville_eq_lem * N ^ 7 := mul_comm _ _
  have polynomial_rings_eq_lem_3516 : w (P * (x * y * t) * e * (2 * s)) < tensor_liouville_eq_lem * N ^ 7 := by
    rw [map_mul, map_mul, map_mul, hP, h_ne_zero_hyp_480, map_mul]
    calc N ^ 4 * N ^ 3 * w e * (w 2 * w s) ≤ N ^ 4 * N ^ 3 * w e * (w 2 * N ^ 8) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hs)
      _ = w 2 * (tensor_liouville_eq_lem * N ^ 7) := by
          rw [← he]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < tensor_liouville_eq_lem * N ^ 7 := mul_lt_of_lt_one_left h_lt_hyp_1798 h2
  have hsum : w ((n * R - P * (t * m)) + P * t * (x * y) * (m / (x * y) - e * u) +
      P * (x * y * t) * e * (2 * s)) < tensor_liouville_eq_lem * N ^ 7 :=
    lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt h_eq_hyp_3718 polynomial_rings_eq_lem_4406)) polynomial_rings_eq_lem_3516)
  rw [key, map_div₀, hR, h_ne_zero_hyp_480, div_eq_mul_inv]
  have val_fld_5996 : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  calc _ < tensor_liouville_eq_lem * N ^ 7 * (N ^ 4)⁻¹ :=
        mul_lt_mul_of_pos_right hsum (zero_lt_iff.mpr (inv_ne_zero val_fld_5996))
    _ = tensor_liouville_eq_lem * N ^ 3 := by
      rw [show N ^ 7 = N ^ 3 * N ^ 4 by rw [← pow_add], ← mul_assoc, mul_assoc _ (N ^ 4),
        mul_inv_cancel₀ val_fld_5996, mul_one]

theorem artin_galois_lt_lem_844 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hN : N ≠ 0) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hR : w (a 0 ^ 4 - a 2 ^ 4) = N ^ 4) :
    w ((a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) < N ^ 4 := by
  set x := (a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) with h_step_hyp_6264
  have h4 : ∀ i j, w (a i ^ 4 * a j ^ 4) ≤ N ^ 8 := fun i j => by
    rw [map_mul, map_pow, map_pow, show 8 = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' (hle i) 4) (pow_le_pow_left' (hle j) 4)
  have h_le_hyp_15230 : w x ≤ N ^ 4 := by
    have h_eq_hyp_1048 : ∀ i, w (a i ^ 4) ≤ N ^ 4 := fun i => by
      rw [map_pow]; exact pow_le_pow_left' (hle i) 4
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (h_eq_hyp_1048 1) (h_eq_hyp_1048 3))
      (Valuation.map_sub_le _ (h_eq_hyp_1048 0) (h_eq_hyp_1048 2))
  refine lt_of_le_of_ne h_le_hyp_15230 fun hx => ?_
  have e : x ^ 2 + 2 * ((a 0 ^ 4 - a 2 ^ 4) * x) =
      2 * (a 0 ^ 4 * a 2 ^ 4 - a 1 ^ 4 * a 3 ^ 4 - (a 0 ^ 4 * a 0 ^ 4 - a 1 ^ 4 * a 1 ^ 4)) := by
    rw [h_step_hyp_6264]; linear_combination heq
  have h_le_hyp_6158 : (0 : Γ) < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_step_hyp_47216 : w (2 * ((a 0 ^ 4 - a 2 ^ 4) * x)) < N ^ 8 := by
    rw [map_mul, map_mul, hR, hx, ← pow_add]; exact mul_lt_of_lt_one_left h_le_hyp_6158 h2
  have h_eq_hyp_6070 : w (x ^ 2) = N ^ 8 := by rw [map_pow, hx, ← pow_mul]
  have hlhs : w (x ^ 2 + 2 * ((a 0 ^ 4 - a 2 ^ 4) * x)) = N ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [h_eq_hyp_6070]; exact h_step_hyp_47216), h_eq_hyp_6070]
  have hrhs : w (2 * (a 0 ^ 4 * a 2 ^ 4 - a 1 ^ 4 * a 3 ^ 4 -
      (a 0 ^ 4 * a 0 ^ 4 - a 1 ^ 4 * a 1 ^ 4))) < N ^ 8 := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl (Valuation.map_sub_le _
      (Valuation.map_sub_le _ (h4 0 2) (h4 1 3)) (Valuation.map_sub_le _ (h4 0 0) (h4 1 1)))) ?_
    exact mul_lt_of_lt_one_left h_le_hyp_6158 h2
  rw [e] at hlhs
  exact absurd hlhs (ne_of_lt hrhs)

theorem artin_galois_prop_lem_916 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (h_eq_hyp_3718 : ∀ k, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 k a) 0 ^ 2 +
      (coreArithmeticDef_182 k a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3) * (coreArithmeticDef_182 k a 1 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 2 3)) <
        tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 6 ∧
    S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 k a) 0 * (coreArithmeticDef_182 k a 0 ^ 4 - coreArithmeticDef_182 k a 2 ^ 4) -
      (coreArithmeticDef_182 k a 0 ^ 4 - coreArithmeticDef_182 k a 1 ^ 4) * (coreArithmeticDef_182 k a 2 * mvpoly_poly_coeff_ne_zero_lem D (coreArithmeticDef_182 k a) 1 3)) <
        tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 7)
    (d : S.Dir) (s : Bool)
    (hr : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)))
    (hc : ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)) < 1)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4)
    (hPR : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    intro h0
    have h := Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (a k)) (Finset.mem_univ 0)
    change S.polynomial_rings_lt_lem_158 (a 0) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a at h
    rw [h0] at h
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have htd := artin_galois_eq_lem_1028 (S.w d) a hs.eq hon
  have core_arithmetic_eq_lem_7230 := artin_galois_eq_lem_9560 S a d htd
  have h_tot_deg_le_hyp_6 : norm_le_lem (S.w d) a ≠ 0 := by rw [← htd 0]; simpa using hs.ne 0
  have h_step_hyp_19650 : S.polynomial_rings_lt_lem_158 2 < 1 := by have := S.small; exact_mod_cast this
  have hle : ∀ i, S.polynomial_rings_lt_lem_158 (a i) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a := fun i => le_of_eq (core_arithmetic_eq_lem_7230 i)
  have artin_galois_exists_of_mvpoly_poly_lem_16 : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 := fun i j => by
    unfold tensor_liouville_eq_lem
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    intro h0
    have := artin_galois_exists_of_mvpoly_poly_lem_16 0 1
    rw [h0, zero_mul] at this
    exact hs.core_arithmetic_exists_lem_1016 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm this zero_le))
  have he0 : e ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_mul] at he; exact hep he.1.symm
  have hN2 : S.polynomial_rings_lt_lem_158 (a 0) * S.polynomial_rings_lt_lem_158 (a 0) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 := by rw [core_arithmetic_eq_lem_7230 0, sq]
  have pdiv : ∀ i j k l, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a k * a l)) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := fun i j k l => by
    rw [map_div₀, map_mul, core_arithmetic_eq_lem_7230 k, core_arithmetic_eq_lem_7230 l, ← sq, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
    exact artin_galois_exists_of_mvpoly_poly_lem_16 i j
  have dl : ∀ i j, S.polynomial_rings_lt_lem_158 (D (a i) / a i - D (a j) / a j) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := fun i j => by
    have e1 : D (a i) / a i - D (a j) / a j = mvpoly_poly_coeff_ne_zero_lem D a j i / (a j * a i) := by
      unfold mvpoly_poly_coeff_ne_zero_lem; field_simp [hs.ne i, hs.ne j]
    rw [e1]; exact pdiv j i j i
  have h_eq_hyp_9112 := artin_galois_lt_lem_844 S.polynomial_rings_lt_lem_158 a (norm_le_lem S.polynomial_rings_lt_lem_158 a) hN h_step_hyp_19650 hle hs.eq h1.2.1
  have h_step_hyp_61654 : S.w d (a 1 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) :=
    artin_galois_eq_lem_8226 S (by rw [h1.2.1]; exact h_eq_hyp_9112) d
  have h_step_hyp_29058 : S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 3 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 := by
    rw [← h1.2.1]; exact Valuation.map_eq_of_sub_lt _ (by rw [h1.2.1]; exact h_eq_hyp_9112)
  have h_step_hyp_50382 : S.w d (a 1 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    have e' : a 1 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) := by ring
    rw [e', Valuation.map_sub_eq_of_lt_right _ hPR]
  have val_fld_4140 : S.w d (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
    rw [← artin_galois_prop_lem_3014 S a e he 2 3 (by decide) (core_arithmetic_eq_lem_7230 2) (core_arithmetic_eq_lem_7230 3) d, map_mul,
      artin_galois_eq_lem_3686 S a hs.eq hN h1.1 2 3 (Or.inr ⟨rfl, rfl⟩) d]
  have hP0 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by
    have : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
      intro h; apply hs.off.1; linear_combination (a 0 ^ 4 + a 1 ^ 4) * h
    simpa using this
  have h_step_hyp_14068 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := by
    have : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
      intro h; apply hs.off.2.1; linear_combination (a 0 ^ 4 + a 2 ^ 4) * h
    simpa using this
  have hed : S.w d e ≠ 0 := by simpa using he0
  have h_step_hyp_37394 : S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 0 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 := by rw [Valuation.map_sub_swap, h1.1]
  have h_step_hyp_20682 : ∀ u v : F, S.polynomial_rings_lt_lem_158 u = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 → S.polynomial_rings_lt_lem_158 v = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 →
      S.polynomial_rings_lt_lem_158 (u * e * v) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := fun u v hu core_arithmetic_eq_lem_15176 => by
    rw [map_mul, map_mul, hu, core_arithmetic_eq_lem_15176, ← he.1, mul_comm (norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4), mul_assoc, ← pow_add]
  have hE := artin_galois_le_lem_838 S a z X d s hr hc IsConvexMeasureExistsPred82
  have hgoal : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 *
        (S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
    simp only [map_mul, map_pow, h_step_hyp_50382, sq]; ac_rfl
  rw [hgoal]
  cases s with
  | false =>
    have hch : complex_analytic_eq_lem_4 a (algebraMap K F z) (1, false) = ![a 0, a 2, a 1, a 3] := by
      ext i; fin_cases i <;> rfl
    rw [hch] at hE
    have CoreArithmeticNs3744 : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 1 a) 0 * (a 1 ^ 4 - a 3 ^ 4) -
        (a 1 ^ 4 - a 0 ^ 4) * (a 3 * mvpoly_poly_coeff_ne_zero_lem D a 0 2)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 7 := (h_eq_hyp_3718 1).2
    rw [artin_galois_eq_lem_4038] at CoreArithmeticNs3744
    have hn := artin_galois_lt_lem_480 S.polynomial_rings_lt_lem_158 (norm_le_lem S.polynomial_rings_lt_lem_158 a) (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) _ (a 1 ^ 4 - a 3 ^ 4)
      (a 1 ^ 4 - a 0 ^ 4) e (mvpoly_poly_coeff_ne_zero_lem D a 0 2) (a 0 ^ 8 + a 2 ^ 8)
      (a 2 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 3 ^ 4 + a 1 ^ 4 * a 3 ^ 4) (a 0) (a 2) (a 3) hN h_step_hyp_19650 h_step_hyp_29058
      h_step_hyp_37394 he.1 hep (core_arithmetic_eq_lem_7230 0) (core_arithmetic_eq_lem_7230 2) (core_arithmetic_eq_lem_7230 3) (hs.ne 0) (hs.ne 2) CoreArithmeticNs3744
      (he.2 0 2 (by decide) (core_arithmetic_eq_lem_7230 0) (core_arithmetic_eq_lem_7230 2)).2 (by linear_combination hs.eq)
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (artin_galois_le_lem_782 S a 2 2)
        (artin_galois_le_lem_782 S a 3 3)) (artin_galois_le_lem_782 S a 1 3))
    have h_log_hyp_290 : lam D ![a 0, a 2, a 1, a 3] = -(mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)) := by
      unfold lam mvpoly_poly_coeff_ne_zero_lem; simp; ring
    have val_fld_5760 : S.w d ((a 0 / a 2) ^ 4 - 1) = S.w d (a 0 ^ 4 - a 2 ^ 4) / norm_le_lem (S.w d) a ^ 4 := by
      have e1 : (a 0 / a 2) ^ 4 - 1 = (a 0 ^ 4 - a 2 ^ 4) / a 2 ^ 4 := by
        field_simp [hs.ne 2]
      rw [e1, map_div₀, map_pow, htd 2]
    have h_ne_zero_hyp_538 := artin_galois_prop_lem_3106 core_arithmetic_eq_lem_21646 D S a z hz ![a 0, a 2, a 1, a 3] (hs.ne 0) (hs.ne 2)
      (hs.ne 3) ((a 1 ^ 4 - a 0 ^ 4) * e * (a 1 ^ 4 - a 3 ^ 4)) (h_step_hyp_20682 _ _ h_step_hyp_37394 h_step_hyp_29058) hep hn
      (dl 0 2) (dl 2 3) (by rw [h_log_hyp_290, Valuation.map_neg]; exact pdiv 2 3 2 3) d
      (show S.w d (a 2) = S.w d (a 3) by rw [htd 2, htd 3])
      (show S.w d ((a 0 / a 2) ^ 4 - 1) < 1 by
        rw [val_fld_5760, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ h_tot_deg_le_hyp_6))]; exact hon.2.1)
      (show (a 0 / a 2) ^ 8 - 1 ≠ 0 by
        have e1 : (a 0 / a 2) ^ 8 - 1 = (a 0 ^ 8 - a 2 ^ 8) / a 2 ^ 8 := by field_simp [hs.ne 2]
        rw [e1]; exact div_ne_zero (sub_ne_zero.mpr hs.off.2.1) (pow_ne_zero _ (hs.ne 2)))
      (show S.w d ((a 0 / a 2) ^ 4 - 1) * S.w d (lam D ![a 0, a 2, a 1, a 3]) <
          S.w d ((a 1 ^ 4 - a 0 ^ 4) * e * (a 1 ^ 4 - a 3 ^ 4)) by
        rw [val_fld_5760, h_log_hyp_290, Valuation.map_neg, val_fld_4140, map_mul, map_mul,
          Valuation.map_sub_swap _ (a 1 ^ 4) (a 0 ^ 4), h_step_hyp_61654]
        exact artin_galois_lt_lem_452 _ _ _ _ h_step_hyp_14068 hed hP0 h_tot_deg_le_hyp_6 hon.1)
    rw [h_ne_zero_hyp_538, h_log_hyp_290, Valuation.map_neg, val_fld_4140, map_mul, map_mul,
      Valuation.map_sub_swap _ (a 1 ^ 4) (a 0 ^ 4), h_step_hyp_61654] at hE
    exact hE
  | true =>
    have hch : complex_analytic_eq_lem_4 a (algebraMap K F z) (1, true) = ![a 1, a 3, a 0, a 2] := by
      ext i; fin_cases i <;> rfl
    rw [hch] at hE
    have PolynomialRingsNs1206 : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (coreArithmeticDef_182 0 a) 0 * (a 0 ^ 4 - a 2 ^ 4) -
        (a 0 ^ 4 - a 1 ^ 4) * (a 2 * mvpoly_poly_coeff_ne_zero_lem D a 1 3)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 7 := (h_eq_hyp_3718 0).2
    rw [artin_galois_eq_lem_6034] at PolynomialRingsNs1206
    have hn := artin_galois_lt_lem_480 S.polynomial_rings_lt_lem_158 (norm_le_lem S.polynomial_rings_lt_lem_158 a) (tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) _ (a 0 ^ 4 - a 2 ^ 4)
      (a 0 ^ 4 - a 1 ^ 4) e (mvpoly_poly_coeff_ne_zero_lem D a 1 3) (a 1 ^ 8 + a 3 ^ 8)
      (a 1 ^ 4 * a 1 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 2 ^ 4) (a 1) (a 3) (a 2) hN h_step_hyp_19650 h1.2.1
      h1.1 he.1 hep (core_arithmetic_eq_lem_7230 1) (core_arithmetic_eq_lem_7230 3) (core_arithmetic_eq_lem_7230 2) (hs.ne 1) (hs.ne 3) PolynomialRingsNs1206
      (he.2 1 3 (by decide) (core_arithmetic_eq_lem_7230 1) (core_arithmetic_eq_lem_7230 3)).2 (by linear_combination hs.eq)
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (artin_galois_le_lem_782 S a 1 1)
        (artin_galois_le_lem_782 S a 0 0)) (artin_galois_le_lem_782 S a 0 2))
    have h_log_hyp_290 : lam D ![a 1, a 3, a 0, a 2] = mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3) := by
      unfold lam mvpoly_poly_coeff_ne_zero_lem; simp; ring
    have val_fld_5760 : S.w d ((a 1 / a 3) ^ 4 - 1) = S.w d (a 0 ^ 4 - a 2 ^ 4) / norm_le_lem (S.w d) a ^ 4 := by
      have e1 : (a 1 / a 3) ^ 4 - 1 = (a 1 ^ 4 - a 3 ^ 4) / a 3 ^ 4 := by
        field_simp [hs.ne 3]
      rw [e1, map_div₀, map_pow, htd 3, h_step_hyp_61654]
    have h_ne_zero_hyp_538 := artin_galois_prop_lem_3106 core_arithmetic_eq_lem_21646 D S a z hz ![a 1, a 3, a 0, a 2] (hs.ne 1) (hs.ne 3)
      (hs.ne 2) ((a 0 ^ 4 - a 1 ^ 4) * e * (a 0 ^ 4 - a 2 ^ 4)) (h_step_hyp_20682 _ _ h1.1 h1.2.1) hep hn
      (dl 1 3) (dl 3 2) (by rw [h_log_hyp_290]; exact pdiv 2 3 2 3) d
      (show S.w d (a 3) = S.w d (a 2) by rw [htd 3, htd 2])
      (show S.w d ((a 1 / a 3) ^ 4 - 1) < 1 by
        rw [val_fld_5760, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ h_tot_deg_le_hyp_6))]; exact hon.2.1)
      (show (a 1 / a 3) ^ 8 - 1 ≠ 0 by
        have e1 : (a 1 / a 3) ^ 8 - 1 = (a 0 ^ 8 - a 2 ^ 8) / a 3 ^ 8 := by
          rw [div_pow, div_sub_one (pow_ne_zero _ (hs.ne 3))]
          congr 1; linear_combination (-1 : F) * hs.eq
        rw [e1]; exact div_ne_zero (sub_ne_zero.mpr hs.off.2.1) (pow_ne_zero _ (hs.ne 3)))
      (show S.w d ((a 1 / a 3) ^ 4 - 1) * S.w d (lam D ![a 1, a 3, a 0, a 2]) <
          S.w d ((a 0 ^ 4 - a 1 ^ 4) * e * (a 0 ^ 4 - a 2 ^ 4)) by
        rw [val_fld_5760, h_log_hyp_290, val_fld_4140, map_mul, map_mul]
        exact artin_galois_lt_lem_452 _ _ _ _ h_step_hyp_14068 hed hP0 h_tot_deg_le_hyp_6 hon.1)
    rw [h_ne_zero_hyp_538, h_log_hyp_290, val_fld_4140, map_mul, map_mul] at hE
    exact hE


theorem artin_galois_prop_lem_2666 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X)
    (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) (hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (h_eq_hyp_2426 : ∀ k, derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir)
    (s : Bool)
    (hr : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)))
    (hc : ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)) < 1)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (h_step_hyp_50910 : IsCoreArithmeticLePred184 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    intro h0
    have h := Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (a k)) (Finset.mem_univ 0)
    change S.polynomial_rings_lt_lem_158 (a 0) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a at h
    rw [h0] at h
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  exact artin_galois_prop_lem_3022 S a z X hz hs.eq hN h_step_hyp_18170 h1 e he d s IsConvexMeasureExistsPred82 hon
    (fun hPR => artin_galois_prop_lem_916 core_arithmetic_eq_lem_21646 D S a z X hz hs h1 e he
      (artin_galois_prop_lem_1238 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO h_step_hyp_18170 hX hjm h_eq_hyp_2426
        (artin_galois_eq_lem_9560 S a d (artin_galois_eq_lem_1028 (S.w d) a hs.eq hon)))
      d s hr hc IsConvexMeasureExistsPred82 hon hPR)

theorem artin_galois_eq_lem_6654 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hon : w (a 0 ^ 4 - a 1 ^ 4) < norm_le_lem w a ^ 4 ∧ w (a 0 ^ 4 - a 2 ^ 4) < norm_le_lem w a ^ 4 ∧
      w (a 1 ^ 4 - a 2 ^ 4) < norm_le_lem w a ^ 4) :
    ∀ i, w (a i) = norm_le_lem w a := by
  have hle : ∀ i, w (a i) ≤ norm_le_lem w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have hlt : ∀ i (n : ℕ), n ≠ 0 → w (a i) ≠ norm_le_lem w a → w (a i ^ n) < norm_le_lem w a ^ n :=
    fun i n hn h => by
      rw [map_pow]
      refine not_le.mp fun hc => h (le_antisymm (hle i) ?_)
      exact (pow_le_pow_iff_left₀ zero_le zero_le hn).mp hc
  have hd : ∀ i j, w (a i) = norm_le_lem w a → w (a j) ≠ norm_le_lem w a →
      w (a i ^ 4 - a j ^ 4) = norm_le_lem w a ^ 4 := fun i j hi hj => by
    have hji : w (a j ^ 4) < w (a i ^ 4) := by
      rw [map_pow w (a i), hi]; exact hlt j 4 (by norm_num) hj
    rw [Valuation.map_sub_eq_of_lt_left _ hji, map_pow, hi]
  have hd' : ∀ i j, w (a i) = norm_le_lem w a → w (a j) ≠ norm_le_lem w a →
      w (a j ^ 4 - a i ^ 4) = norm_le_lem w a ^ 4 := fun i j hi hj => by
    rw [Valuation.map_sub_swap]; exact hd i j hi hj
  obtain ⟨matrix_linear_le_lem_662, h_ne_hyp_266, h12⟩ := hon
  have c0 : w (a 0) = norm_le_lem w a → w (a 1) = norm_le_lem w a ∧ w (a 2) = norm_le_lem w a := fun h0 =>
    ⟨by_contra fun hc => by rw [hd 0 1 h0 hc] at matrix_linear_le_lem_662; exact lt_irrefl _ matrix_linear_le_lem_662,
      by_contra fun hc => by rw [hd 0 2 h0 hc] at h_ne_hyp_266; exact lt_irrefl _ h_ne_hyp_266⟩
  have c1 : w (a 1) = norm_le_lem w a → w (a 0) = norm_le_lem w a := fun h1 =>
    by_contra fun hc => by rw [hd' 1 0 h1 hc] at matrix_linear_le_lem_662; exact lt_irrefl _ matrix_linear_le_lem_662
  have c2 : w (a 2) = norm_le_lem w a → w (a 0) = norm_le_lem w a := fun h2 =>
    by_contra fun hc => by rw [hd' 2 0 h2 hc] at h_ne_hyp_266; exact lt_irrefl _ h_ne_hyp_266
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => w (a k))
  have hk' : w (a k) = norm_le_lem w a := hk.symm
  have hN : norm_le_lem w a ≠ 0 := by
    intro h0
    have h4 := matrix_linear_le_lem_662
    rw [h0, zero_pow (by norm_num)] at h4
    exact not_lt_zero h4
  by_cases h0 : w (a 0) = norm_le_lem w a
  · obtain ⟨h1, h2⟩ := c0 h0
    have h3 : w (a 3) = norm_le_lem w a := by
      by_contra hc
      have e : a 3 ^ 8 = a 2 ^ 8 - (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4) := by
        linear_combination heq
      have hS : w (a 0 ^ 4 + a 1 ^ 4) ≤ norm_le_lem w a ^ 4 :=
        Valuation.map_add_le _ (by rw [map_pow, h0]) (by rw [map_pow, h1])
      have hpos : 0 < norm_le_lem w a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
      have h_step_hyp_47216 : w ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4)) < w (a 2 ^ 8) := by
        rw [map_mul, map_pow, h2, show norm_le_lem w a ^ 8 = norm_le_lem w a ^ 4 * norm_le_lem w a ^ 4 by rw [← pow_add]]
        calc w (a 0 ^ 4 - a 1 ^ 4) * w (a 0 ^ 4 + a 1 ^ 4)
            ≤ w (a 0 ^ 4 - a 1 ^ 4) * norm_le_lem w a ^ 4 := mul_le_mul' le_rfl hS
          _ < norm_le_lem w a ^ 4 * norm_le_lem w a ^ 4 := mul_lt_mul_of_pos_right matrix_linear_le_lem_662 hpos
      have h_dvd_hyp_98 := hlt 3 8 (by norm_num) hc
      rw [e, Valuation.map_sub_eq_of_lt_left _ h_step_hyp_47216, map_pow, h2] at h_dvd_hyp_98
      exact lt_irrefl _ h_dvd_hyp_98
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · exfalso
    have n1 : w (a 1) ≠ norm_le_lem w a := fun h => h0 (c1 h)
    have polynomial_rings_not_lem_24 : w (a 2) ≠ norm_le_lem w a := fun h => h0 (c2 h)
    have h3 : w (a 3) = norm_le_lem w a := by
      fin_cases k
      · exact absurd hk' h0
      · exact absurd hk' n1
      · exact absurd hk' polynomial_rings_not_lem_24
      · exact hk'
    have h_step_hyp_52878 : w (a 0 ^ 8) < w (a 3 ^ 8) := by
      rw [map_pow w (a 3), h3]; exact hlt 0 8 (by norm_num) h0
    have hl : w (a 0 ^ 8 + a 3 ^ 8) = norm_le_lem w a ^ 8 := by
      rw [Valuation.map_add_eq_of_lt_right _ h_step_hyp_52878, map_pow, h3]
    have hr : w (a 1 ^ 8 + a 2 ^ 8) < norm_le_lem w a ^ 8 :=
      Valuation.map_add_lt _ (hlt 1 8 (by norm_num) n1) (hlt 2 8 (by norm_num) polynomial_rings_not_lem_24)
    rw [← heq, hl] at hr
    exact lt_irrefl _ hr

theorem artin_galois_le_lem_994 (u p r q N E X : Γ) (hq : min p r ≤ q) (hN : u * q ^ 2 ≤ N)
    (hP : u * p ^ 2 ≤ E) (hR : u * r ^ 2 ≤ E) (h : N * E ≤ X) :
    u ^ 2 * p ^ 2 * r * q ≤ X ∧ u ^ 2 * p * r ^ 2 * q ≤ X := by
  rcases le_total p r with hpr | hpr
  · rw [min_eq_left hpr] at hq
    have hX : u * q ^ 2 * (u * r ^ 2) ≤ X := le_trans (mul_le_mul' hN hR) h
    constructor
    · refine le_trans ?_ hX
      calc u ^ 2 * p ^ 2 * r * q = u * u * (p * p * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (q * r * r * q) := by gcongr
        _ = u * q ^ 2 * (u * r ^ 2) := by simp only [pow_two]; ac_rfl
    · refine le_trans ?_ hX
      calc u ^ 2 * p * r ^ 2 * q = u * u * (p * r * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (q * r * r * q) := by gcongr
        _ = u * q ^ 2 * (u * r ^ 2) := by simp only [pow_two]; ac_rfl
  · rw [min_eq_right hpr] at hq
    have hX : u * q ^ 2 * (u * p ^ 2) ≤ X := le_trans (mul_le_mul' hN hP) h
    constructor
    · refine le_trans ?_ hX
      calc u ^ 2 * p ^ 2 * r * q = u * u * (p * p * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (p * p * q * q) := by gcongr
        _ = u * q ^ 2 * (u * p ^ 2) := by simp only [pow_two]; ac_rfl
    · refine le_trans ?_ hX
      calc u ^ 2 * p * r ^ 2 * q = u * u * (p * r * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (p * p * q * q) := by gcongr
        _ = u * q ^ 2 * (u * p ^ 2) := by simp only [pow_two]; ac_rfl

theorem artin_galois_eq_lem_7972 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (s : Bool) :
    polynomial_rings_eq_lem_2 D w (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) =
      max (w (mvpoly_poly_coeff_ne_zero_lem D a 0 3)) (w (mvpoly_poly_coeff_ne_zero_lem D a 1 2)) / norm_le_lem w a ^ 2 := by
  have hu : w (algebraMap K F z) = 1 :=
    artin_galois_eq_lem_2634 w (by rw [← map_pow, hz, map_neg, map_one])
  have h21 : w (mvpoly_poly_coeff_ne_zero_lem D a 2 1) = w (mvpoly_poly_coeff_ne_zero_lem D a 1 2) := by
    rw [show mvpoly_poly_coeff_ne_zero_lem D a 2 1 = -mvpoly_poly_coeff_ne_zero_lem D a 1 2 by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring, Valuation.map_neg]
  unfold polynomial_rings_eq_lem_2
  rw [(artin_galois_eq_lem_9508 D w a z hz (2, s)).1]
  cases s
  · have e1 : mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, false)) 0 1 =
        algebraMap K F z * mvpoly_poly_coeff_ne_zero_lem D a 0 3 := by
      simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, mvpoly_poly_coeff_ne_zero_lem, Derivation.leibniz]; ring
    have e2 : mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, false)) 2 3 =
        algebraMap K F z * mvpoly_poly_coeff_ne_zero_lem D a 2 1 := by
      simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, mvpoly_poly_coeff_ne_zero_lem, Derivation.leibniz]; ring
    rw [e1, e2, map_mul, map_mul, hu, one_mul, one_mul, h21]
  · have e1 : mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, true)) 0 1 =
        algebraMap K F z * mvpoly_poly_coeff_ne_zero_lem D a 2 1 := by
      simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, mvpoly_poly_coeff_ne_zero_lem, Derivation.leibniz]; ring
    have e2 : mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, true)) 2 3 =
        algebraMap K F z * mvpoly_poly_coeff_ne_zero_lem D a 0 3 := by
      simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, mvpoly_poly_coeff_ne_zero_lem, Derivation.leibniz]; ring
    rw [e1, e2, map_mul, map_mul, hu, one_mul, one_mul, h21, max_comm]

theorem artin_galois_prop_lem_722 (h_card_hyp_78 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (ht : Top S a (algebraMap K F z) X)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir) (s : Bool)
    (hr : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)))
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4)
    (hq : min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    intro h0
    have h' : S.polynomial_rings_lt_lem_158 (a 0) ≤ 0 := by
      rw [← h0]; exact Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (a k)) (Finset.mem_univ 0)
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h' zero_le))
  have htop := artin_galois_eq_lem_6654 (S.w d) a hs.eq hon
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, artin_galois_exists_lem_838, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    artin_galois_exists_lem_212 S.polynomial_rings_lt_lem_158 a h_step_hyp_18170
  have h_ne_hyp_138 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_ne_hyp_34 : k ≠ l := by rcases artin_galois_exists_lem_838 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_ne_hyp_440 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hL : ∀ x y, x ≠ y → S.polynomial_rings_lt_lem_158 (a x) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a y) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.w d (mvpoly_poly_coeff_ne_zero_lem D a x y) / norm_le_lem (S.w d) a ^ 2 = S.w d e * S.w d (a x ^ 8 + a y ^ 8) := by
    intro x y hxy hx hy
    rw [← map_mul, artin_galois_prop_lem_3014 S a e he x y hxy hx hy d, map_div₀, map_mul, htop x,
      htop y, sq]
  have core_arithmetic_le_lem_4218 : S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 ≤
      polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) := by
    rw [artin_galois_eq_lem_7972 D (S.w d) a z hz s,
      ← artin_galois_eq_lem_4878 S a hs.eq hN h1.2.2 m n hmn d, ← hL m n h_ne_hyp_440 hm hn,
      div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul' ?_ le_rfl
    rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_right _ _
    · exact le_max_left _ _
  have h_ne_hyp_390 : ∀ x y, x ≠ y → S.polynomial_rings_lt_lem_158 (a x) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a y) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.w d e * S.w d (a x ^ 8 + a y ^ 8) ≤ tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) := by
    intro x y hxy hx hy
    rw [(artin_galois_eq_lem_9508 D (S.w d) a z hz (2, s)).2, ← hL x y hxy hx hy]
    unfold tensor_liouville_eq_lem
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (x, y))) le_rfl
  have hP : S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 ≤
      tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) := by
    rw [← artin_galois_eq_lem_3686 S a hs.eq hN h1.1 i j hij d]; exact h_ne_hyp_390 i j h_ne_hyp_138 hi hj
  have hR : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 ≤
      tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) := by
    rw [← artin_galois_eq_lem_10376 S a hs.eq hN h1.2.1 k l artin_galois_exists_lem_838 d]; exact h_ne_hyp_390 k l h_ne_hyp_34 hk hl
  have IsConvexMeasureExistsPred82 := (artin_galois_le_lem_3062 h_card_hyp_78 D S a z X hz hs ht d (2, s) hr).1
  have coeff_ne_zero_of_val_lem : polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) *
      tensor_liouville_eq_lem D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) ≤ X := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans ?_ IsConvexMeasureExistsPred82)
    unfold IsCoreArithmeticLtPred20
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  obtain ⟨g1, g2⟩ := artin_galois_le_lem_994 _ _ _ _ _ _ X hq core_arithmetic_le_lem_4218 hP hR coeff_ne_zero_of_val_lem
  simp only [map_mul, map_pow]
  exact ⟨g1, g2⟩

theorem artin_galois_le_lem_1440 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (e : F) (X : Γ)
    (hq : ¬ min (w (a 0 ^ 4 - a 1 ^ 4)) (w (a 0 ^ 4 - a 2 ^ 4)) ≤ w (a 1 ^ 4 - a 2 ^ 4))
    (hG : w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hlt := lt_min_iff.mp (not_le.mp hq)
  have hsum : a 0 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + (a 1 ^ 4 - a 2 ^ 4) := by ring
  have hpr : w (a 0 ^ 4 - a 2 ^ 4) = w (a 0 ^ 4 - a 1 ^ 4) := by
    rw [hsum, Valuation.map_add_eq_of_lt_left _ hlt.1]
  refine ⟨hG, le_of_eq_of_le ?_ hG⟩
  simp only [map_mul, map_pow, hpr]
  simp only [pow_two]
  ac_rfl

theorem artin_galois_prop_lem_70 (h_card_hyp_78 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (ht : Top S a (algebraMap K F z) X)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir) (s : Bool)
    (hr : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)))
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4)
    (hH : ¬ min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4) →
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  by_cases hq : min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)
  · exact artin_galois_prop_lem_722 h_card_hyp_78 D S a z X hz hs ht h_step_hyp_18170 h1 e he d s hr hon hq
  · exact artin_galois_le_lem_1440 (S.w d) a e X hq (hH hq)

theorem artin_galois_prop_lem_666 (h_card_hyp_78 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (ht : Top S a (algebraMap K F z) X) (d : S.Dir) (s : Bool)
    (hr : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)))
    (hc : ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) < 1) :
    S.w d (coreArithmeticDef_576 D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s))) ≤ X := by
  have IsConvexMeasureExistsPred82 := (artin_galois_le_lem_3062 h_card_hyp_78 D S a z X hz hs ht d (2, s) hr).1
  have hR := hr
  unfold CombinatoricsGraphNs72 at hR
  rw [if_neg hc] at hR
  have hnb : absDef (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) <
      IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) ^ 8 :=
    lt_of_lt_of_le hR.2.1 (one_le_pow_of_one_le' (not_lt.mp hc) 8)
  refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans ?_ IsConvexMeasureExistsPred82)
  unfold IsCoreArithmeticLtPred20
  rw [if_pos hnb]
  exact le_max_right _ _

theorem artin_galois_prop_lem_1730 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) : ConvexMeasureNs14 2 S.polynomial_rings_lt_lem_158 (S.δ d) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have A := S.matrix_linear_eq_lem_1908
  have c2 : ((2 : ℕ) : F) = 2 := by norm_num
  have hδ : ∀ g, S.δ d g = S.δ0 g + φ * D g + (S.δ d g - S.δ0 g - φ * D g) := fun g => by ring
  have hr : ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := hφ
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · rw [c2]
    have A1 := A.add g h
    rw [c2] at A1
    have e : S.δ d (g + h) - S.δ d g - S.δ d h = (S.δ0 (g + h) - S.δ0 g - S.δ0 h) +
        ((S.δ d (g + h) - S.δ0 (g + h) - φ * D (g + h)) -
          (S.δ d g - S.δ0 g - φ * D g) - (S.δ d h - S.δ0 h - φ * D h)) := by
      rw [map_add]; ring
    rw [e]
    refine Valuation.map_add_le _ A1
      (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_)
    · exact le_trans (hr (g + h)) (mul_le_mul' le_rfl (Valuation.map_add _ _ _))
    · exact le_trans (hr g) (mul_le_mul' le_rfl (le_max_left _ _))
    · exact le_trans (hr h) (mul_le_mul' le_rfl (le_max_right _ _))
  · rw [c2]
    have A1 := A.mul g h
    rw [c2] at A1
    have e : S.δ d (g * h) - g * S.δ d h - h * S.δ d g =
        (S.δ0 (g * h) - g * S.δ0 h - h * S.δ0 g) +
        ((S.δ d (g * h) - S.δ0 (g * h) - φ * D (g * h)) -
          g * (S.δ d h - S.δ0 h - φ * D h) - h * (S.δ d g - S.δ0 g - φ * D g)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [e]
    refine Valuation.map_add_le _ A1
      (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_)
    · exact le_trans (hr (g * h)) (le_of_eq (by rw [map_mul]))
    · rw [map_mul]
      calc S.polynomial_rings_lt_lem_158 g * S.polynomial_rings_lt_lem_158 (S.δ d h - S.δ0 h - φ * D h) ≤ S.polynomial_rings_lt_lem_158 g * (S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 h) :=
            mul_le_mul' le_rfl (hr h)
        _ = S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 g * S.polynomial_rings_lt_lem_158 h) := by rw [mul_left_comm]
    · rw [map_mul]
      calc S.polynomial_rings_lt_lem_158 h * S.polynomial_rings_lt_lem_158 (S.δ d g - S.δ0 g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 h * (S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g) :=
            mul_le_mul' le_rfl (hr g)
        _ = S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 g * S.polynomial_rings_lt_lem_158 h) := by rw [mul_left_comm, mul_comm (S.polynomial_rings_lt_lem_158 h)]
  · rw [c2]
    have A1 := A.prime
    rw [c2] at A1
    have hD : D (2 : F) = 0 := by
      rw [show (2 : F) = algebraMap K F 2 from (map_ofNat (algebraMap K F) 2).symm]
      exact D.map_algebraMap 2
    have e : S.δ d 2 - 2 = (S.δ0 2 - 2) + (S.δ d 2 - S.δ0 2 - φ * D 2) := by
      rw [hD]; ring
    rw [e]
    exact Valuation.map_add_le _ A1 (hr 2)


theorem artin_galois_eq_lem_4264 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (φ g h : F) :
    symbol D (fun x => δ x + φ * D x) g h = symbol D δ g h := by
  unfold symbol
  congr 1
  ring

theorem artin_galois_lt_lem_790 {F : Type} [Field F] (w : Valuation F Γ) (t : F)
    (h2 : w 2 < 1) (ht : w t ≤ 1) (hs : w (t ^ 2 - 1) < 1) : w (t - 1) < 1 := by
  have h1 : w (t - 1) ≤ 1 := Valuation.map_sub_le _ ht (le_of_eq (map_one w))
  have e : (t - 1) ^ 2 = (t ^ 2 - 1) - 2 * (t - 1) := by ring
  have hb : w ((t - 1) ^ 2) < 1 := by
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) h2
  by_contra hc
  rw [map_pow] at hb
  exact absurd hb (not_lt.mpr (one_le_pow_of_one_le' (not_lt.mp hc) 2))

theorem artin_galois_lt_lem_170 {F : Type} [Field F] (w : Valuation F Γ) (ζ x : F)
    (h2 : w 2 < 1) (hζ : ζ ^ 8 = -1) (hx : w (x ^ 4 - 1) < 1) : w (ζ * x - 1) < 1 := by
  have h4 : w (x ^ 4) = 1 := by
    have e : x ^ 4 = 1 + (x ^ 4 - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hx), map_one]
  have hx1 : w x = 1 := by
    rw [map_pow] at h4
    rcases lt_trichotomy (w x) 1 with h | h | h
    · exact absurd h4 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd h4 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have matrix_linear_eq_lem_13028 : w ζ = 1 := by
    have h_dvd_hyp_98 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd h_dvd_hyp_98 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd h_dvd_hyp_98 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have hx2 : w (x ^ 2 - 1) < 1 :=
    artin_galois_lt_lem_790 w (x ^ 2) h2 (by rw [map_pow, hx1, one_pow])
      (by rw [← pow_mul]; exact hx)
  have hxx : w (x - 1) < 1 := artin_galois_lt_lem_790 w x h2 (le_of_eq hx1) hx2
  have h_le_hyp_11242 : w (ζ ^ 8 - 1) < 1 := by
    rw [hζ, show (-1 : F) - 1 = -2 by ring, Valuation.map_neg]; exact h2
  have h_step_hyp_11988 : w (ζ ^ 4 - 1) < 1 :=
    artin_galois_lt_lem_790 w (ζ ^ 4) h2 (by rw [map_pow, matrix_linear_eq_lem_13028, one_pow])
      (by rw [← pow_mul]; exact h_le_hyp_11242)
  have hz2 : w (ζ ^ 2 - 1) < 1 :=
    artin_galois_lt_lem_790 w (ζ ^ 2) h2 (by rw [map_pow, matrix_linear_eq_lem_13028, one_pow])
      (by rw [← pow_mul]; exact h_step_hyp_11988)
  have h_eq_hyp_7932 : w (ζ - 1) < 1 := artin_galois_lt_lem_790 w ζ h2 (le_of_eq matrix_linear_eq_lem_13028) hz2
  have e : ζ * x - 1 = ζ * (x - 1) + (ζ - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ h_eq_hyp_7932)
  rw [map_mul, matrix_linear_eq_lem_13028, one_mul]
  exact hxx

theorem artin_galois_eq_lem_6974 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (B h L g : F) (h2 : (2 : F) ≠ 0) (hh : h ≠ 0) (hg0 : g ≠ 0)
    (h_eq_hyp_986 : D g = 8 * B ^ 7 * D B) (hL : D h = L * h) :
    g * L * symbol D δ g h / 2 = L * (L * (B ^ 4 - 1) +
      L * (δ g / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) + 4 * B ^ 8 * symbol D δ B h) := by
  unfold symbol
  rw [h_eq_hyp_986, hL]
  field_simp
  ring

theorem artin_galois_eq_lem_9268 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (h_step_hyp_21540 : D ζ = 0) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0)
    (hbe : a 0 ^ 8 + a 3 ^ 8 ≠ 0) (htwo : (2 : F) ≠ 0) :
    coreArithmeticDef_576 D δ (complex_analytic_eq_lem_4 a ζ (2, false)) = (a 1 / a 3) ^ 4 * ((mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) *
      ((mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) * (δ ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * δ (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        4 * (ζ * a 2 / a 1) ^ 8 * symbol D δ (ζ * a 2 / a 1) (a 3 / a 1))) := by
  have prop_fld_972 : ζ ≠ 0 := by
    intro h0; rw [h0] at hζ; norm_num at hζ
  have h0 := coeff_ne_zero_of_val_lem 0
  have h1 := coeff_ne_zero_of_val_lem 1
  have h2 := coeff_ne_zero_of_val_lem 2
  have h3 := coeff_ne_zero_of_val_lem 3
  have hc : complex_analytic_eq_lem_4 a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := by
    funext i; fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
  have hg : (a 0 ^ 8 - (ζ * a 3) ^ 8) / (ζ * a 1) ^ 8 = (ζ * a 2 / a 1) ^ 8 - 1 := by
    field_simp
    rw [hζ]
    linear_combination heq
  have hh : ζ * a 3 / (ζ * a 1) = a 3 / a 1 := by field_simp
  have hg0 : (ζ * a 2 / a 1) ^ 8 - 1 ≠ 0 := by
    rw [← hg]
    refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero prop_fld_972 h1))
    rw [mul_pow, hζ]
    intro hc0; apply hbe; linear_combination hc0
  have hB : ζ * a 2 / a 1 ≠ 0 := div_ne_zero (mul_ne_zero prop_fld_972 h2) h1
  have h_eq_hyp_986 : D ((ζ * a 2 / a 1) ^ 8 - 1) =
      8 * (ζ * a 2 / a 1) ^ 7 * D (ζ * a 2 / a 1) := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp only [nsmul_eq_mul, smul_eq_mul, sub_zero]
    push_cast
    ring
  have hL : D (a 3 / a 1) = (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) * (a 3 / a 1) := by
    rw [Derivation.leibniz_div]
    simp only [mvpoly_poly_coeff_ne_zero_lem, smul_eq_mul]
    field_simp
  have hs := artin_galois_eq_lem_6974 D δ (ζ * a 2 / a 1) (a 3 / a 1)
    (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) _ htwo (div_ne_zero h3 h1) hg0 h_eq_hyp_986 hL
  rw [← hs, hc]
  simp only [coreArithmeticDef_576, artinGaloisDef_44, lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_three, Matrix.tail_cons]
  rw [hg, hh]
  have matrix_linear_eq_lem_8968 : mvpoly_poly_coeff_ne_zero_lem D ![a 0, ζ * a 3, a 2, ζ * a 1] 3 1 = ζ ^ 2 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 := by
    simp [mvpoly_poly_coeff_ne_zero_lem, Derivation.leibniz, h_step_hyp_21540]
    ring
  rw [matrix_linear_eq_lem_8968]
  generalize symbol D δ ((ζ * a 2 / a 1) ^ 8 - 1) (a 3 / a 1) = S
  field_simp
  rw [hζ]
  linear_combination (mvpoly_poly_coeff_ne_zero_lem D a 1 3 * S) * heq

theorem artin_galois_le_lem_3312 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : ConvexMeasureNs14 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ - ζ ^ 5) ≤ w 2 := by
  have htwo : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have matrix_linear_eq_lem_13028 : w ζ = 1 := by
    have h_dvd_hyp_98 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd h_dvd_hyp_98 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd h_dvd_hyp_98 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have hN : norm_le_lem w ![1, 0, 0, ζ] = 1 := by
    unfold norm_le_lem
    refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
    · fin_cases i <;> simp [matrix_linear_eq_lem_13028]
    · have := Finset.le_sup (f := fun i => w (![1, 0, 0, ζ] i)) (Finset.mem_univ 0)
      simpa using this
  obtain ⟨hA, -⟩ := core_arithmetic_eq_lem_21646 K F w δ h2 hap
  have hT := hA ![1, 0, 0, ζ] (by simp [hζ])
  simp only [hN, one_pow, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] at hT
  have core_arithmetic_eq_lem_3242 : w (δ 1) ≤ w 2 := by
    have m := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at m
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at m
    push_cast at m
    exact m
  have h_step_hyp_21354 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' (le_of_lt h2) (le_of_lt h2)
  set T := 4 * (1 * δ 1 + ζ ^ 7 * δ ζ - 0 ^ 7 * δ 0 - 0 ^ 7 * δ 0) +
    (1 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 with h_step_hyp_60652
  have e : 4 * δ ζ - ζ ^ 5 = -ζ * T + 4 * ζ * δ 1 := by
    rw [h_step_hyp_60652]
    field_simp
    linear_combination (8 * δ ζ + ζ) * hζ
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, Valuation.map_neg, matrix_linear_eq_lem_13028, one_mul]
    exact hT
  · rw [map_mul, map_mul, matrix_linear_eq_lem_13028, mul_one]
    calc w 4 * w (δ 1) ≤ 1 * w 2 := mul_le_mul' h_step_hyp_21354 core_arithmetic_eq_lem_3242
      _ = w 2 := one_mul _

theorem artin_galois_lt_lem_54 {F : Type} [Field F] (w : Valuation F Γ) (u v : F)
    (h2 : w 2 < 1) (h : w (u ^ 2 - v ^ 2) < w v ^ 2) : w (u - v) < w v := by
  by_contra hc
  have hc' : w v ≤ w (u - v) := not_lt.mp hc
  have abs_sum_le_lem_246 : w v ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at h
    exact not_lt_zero h
  have hpos : 0 < w (u - v) := lt_of_lt_of_le (zero_lt_iff.mpr abs_sum_le_lem_246) hc'
  have e : (u - v) ^ 2 = (u ^ 2 - v ^ 2) - 2 * v * (u - v) := by ring
  have h1 : w (u ^ 2 - v ^ 2) < w (u - v) ^ 2 := lt_of_lt_of_le h (pow_le_pow_left' hc' 2)
  have h3 : w (2 * v * (u - v)) < w (u - v) ^ 2 := by
    rw [map_mul, map_mul, pow_two]
    have h4 : w 2 * w (u - v) < w (u - v) := mul_lt_of_lt_one_left hpos h2
    calc w 2 * w v * w (u - v) ≤ w 2 * w (u - v) * w (u - v) :=
          mul_le_mul' (mul_le_mul' le_rfl hc') le_rfl
      _ < w (u - v) * w (u - v) := mul_lt_mul_of_pos_right h4 hpos
  have h5 := Valuation.map_sub w (u ^ 2 - v ^ 2) (2 * v * (u - v))
  rw [← e, map_pow] at h5
  exact lt_irrefl _ (lt_of_le_of_lt h5 (max_lt h1 h3))

theorem artin_galois_eq_lem_4550 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) :
    mvpolyPolyMvpolyDef D a b 0 = b 1 * mvpoly_poly_coeff_ne_zero_lem D a 2 3 - b 2 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 + b 3 * mvpoly_poly_coeff_ne_zero_lem D a 1 2 := by
  unfold mvpolyPolyMvpolyDef mvpoly_poly_coeff_ne_zero_lem
  rw [Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem artin_galois_eq_lem_10454 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0)
    (h3 : a 3 ≠ 0) :
    symbol D δ (a 2 / a 1) (a 3 / a 1) + mvpolyPolyMvpolyDef D a (δ ∘ a) 0 / (a 1 * a 2 * a 3) =
      ((δ (a 3) - a 3 / a 1 * δ (a 1) - a 1 * δ (a 3 / a 1)) * mvpoly_poly_coeff_ne_zero_lem D a 1 2 -
        (δ (a 2) - a 2 / a 1 * δ (a 1) - a 1 * δ (a 2 / a 1)) * mvpoly_poly_coeff_ne_zero_lem D a 1 3) /
        (a 1 * a 2 * a 3) := by
  rw [artin_galois_eq_lem_4550]
  unfold symbol
  simp only [Function.comp, mvpoly_poly_coeff_ne_zero_lem]
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem artin_galois_lt_lem_910 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (a : Fin 4 → F) (N T : Γ)
    (hN : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = N) (val_fld_4070 : N ≠ 0) (val_fld_2864 : T ≠ 0)
    (matrix_linear_eq_lem_8968 : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ T * N ^ 2) :
    S.polynomial_rings_lt_lem_158 (4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) +
      polynomial_rings_eq_lem D S.δ0 a 0 / (a 1 * a 2 * a 3)) < T := by
  have c2 : ((2 : ℕ) : F) = 2 := by norm_num
  have ha : ∀ i, a i ≠ 0 := fun i h0 => val_fld_4070 (by rw [← hN i, h0, map_zero])
  have h1 := ha 1
  have h2 := ha 2
  have h3 := ha 3
  obtain ⟨φ, hφ⟩ := S.compat d
  have A := artin_galois_prop_lem_1730 S d
  have key : 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) + polynomial_rings_eq_lem D S.δ0 a 0 / (a 1 * a 2 * a 3) =
      4 * (((S.δ d (a 3) - a 3 / a 1 * S.δ d (a 1) - a 1 * S.δ d (a 3 / a 1)) * mvpoly_poly_coeff_ne_zero_lem D a 1 2 -
        (S.δ d (a 2) - a 2 / a 1 * S.δ d (a 1) - a 1 * S.δ d (a 2 / a 1)) * mvpoly_poly_coeff_ne_zero_lem D a 1 3) -
        ((S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * mvpoly_poly_coeff_ne_zero_lem D a 2 3 -
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * mvpoly_poly_coeff_ne_zero_lem D a 1 3 +
          (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * mvpoly_poly_coeff_ne_zero_lem D a 1 2)) / (a 1 * a 2 * a 3) := by
    have hs := artin_galois_eq_lem_10454 D (S.δ d) a h1 h2 h3
    rw [artin_galois_eq_lem_4550] at hs
    have e1 := eq_sub_of_add_eq hs
    unfold polynomial_rings_eq_lem
    rw [artin_galois_eq_lem_4550, e1]
    simp only [Function.comp, mvpoly_poly_coeff_ne_zero_lem]
    field_simp
    ring
  have core_arithmetic_exists_lem_718 : S.polynomial_rings_lt_lem_158 2 < 1 := by
    have := S.small
    rwa [c2] at this
  have hq : ∀ i, S.polynomial_rings_lt_lem_158 (a i / a 1) = 1 := fun i => by rw [map_div₀, hN, hN, div_self val_fld_4070]
  have hex : ∀ i, S.polynomial_rings_lt_lem_158 (S.δ d (a i) - a i / a 1 * S.δ d (a 1) - a 1 * S.δ d (a i / a 1)) ≤
      S.polynomial_rings_lt_lem_158 2 * N := fun i => by
    have m := A.mul (a i / a 1) (a 1)
    rw [div_mul_cancel₀ _ h1, c2, hq i, hN 1, one_mul] at m
    exact m
  have hE : ∀ k, S.polynomial_rings_lt_lem_158 (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.polynomial_rings_lt_lem_158 2 * N := fun k => by
    have m := hφ (a k)
    rwa [c2, hN k] at m
  have hp : ∀ (u : F) i j, S.polynomial_rings_lt_lem_158 u ≤ S.polynomial_rings_lt_lem_158 2 * N →
      S.polynomial_rings_lt_lem_158 (u * mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ S.polynomial_rings_lt_lem_158 2 * N * (T * N ^ 2) := fun u i j hu => by
    rw [map_mul]
    exact mul_le_mul' hu (matrix_linear_eq_lem_8968 i j)
  have hB := Valuation.map_sub_le _
    (Valuation.map_sub_le _ (hp _ 1 2 (hex 3)) (hp _ 1 3 (hex 2)))
    (Valuation.map_add_le _ (Valuation.map_sub_le _ (hp _ 2 3 (hE 1)) (hp _ 1 3 (hE 2)))
      (hp _ 1 2 (hE 3)))
  have h4 : S.polynomial_rings_lt_lem_158 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' core_arithmetic_exists_lem_718.le core_arithmetic_exists_lem_718.le
  have prop_fld_854 : N * N * N ≠ 0 := mul_ne_zero (mul_ne_zero val_fld_4070 val_fld_4070) val_fld_4070
  rw [key, map_div₀, map_mul, map_mul, map_mul, hN 1, hN 2, hN 3]
  calc _ ≤ 1 * (S.polynomial_rings_lt_lem_158 2 * N * (T * N ^ 2)) / (N * N * N) := by
        rw [div_eq_mul_inv _ (N * N * N), div_eq_mul_inv _ (N * N * N)]
        exact mul_le_mul' (mul_le_mul' h4 hB) le_rfl
    _ = S.polynomial_rings_lt_lem_158 2 * T := by
        rw [one_mul, div_eq_mul_inv, show S.polynomial_rings_lt_lem_158 2 * N * (T * N ^ 2) = S.polynomial_rings_lt_lem_158 2 * T * (N * N * N) by
          simp only [pow_two]; ac_rfl, mul_inv_cancel_right₀ prop_fld_854]
    _ < T := mul_lt_of_lt_one_left (zero_lt_iff.mpr val_fld_2864) core_arithmetic_exists_lem_718

theorem artin_galois_prop_lem_2844 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (a : Fin 4 → F) (e : F) (N T : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = N) (val_fld_4070 : N ≠ 0) (hT : S.polynomial_rings_lt_lem_158 e * N ^ 8 = T) (val_fld_2864 : T ≠ 0)
    (matrix_linear_eq_lem_8968 : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ T * N ^ 2)
    (h13 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) < T)
    (h23 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3) - e * (a 2 ^ 8 + a 3 ^ 8)) < T)
    (hm : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 a 0) ≤ T * N ^ 3)
    (h_eq_hyp_2426 : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 a 0 ^ 2 + a 1 * a 2 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 * mvpoly_poly_coeff_ne_zero_lem D a 2 3) ≤
      S.polynomial_rings_lt_lem_158 2 * T ^ 2 * N ^ 6) :
    S.polynomial_rings_lt_lem_158 ((mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) ^ 2 -
      (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2) < T ^ 2 := by
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < T := zero_lt_iff.mpr val_fld_2864
  have h_lt_hyp_628 : 0 < N := zero_lt_iff.mpr val_fld_4070
  have coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0 := fun i h0 => val_fld_4070 (by rw [← hN i, h0, map_zero])
  have hs := artin_galois_lt_lem_910 S d a N T hN val_fld_4070 val_fld_2864 matrix_linear_eq_lem_8968
  have hsub : ∀ x y : F, ∀ g : Γ, S.polynomial_rings_lt_lem_158 x < g → S.polynomial_rings_lt_lem_158 y < g → S.polynomial_rings_lt_lem_158 (x - y) < g :=
    fun x y g hx hy => by
      rw [sub_eq_add_neg]; exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])
  have hml : ∀ x y : F, S.polynomial_rings_lt_lem_158 x ≤ T → S.polynomial_rings_lt_lem_158 y < T → S.polynomial_rings_lt_lem_158 (x * y) < T ^ 2 := fun x y hx hy => by
    rw [map_mul, sq]
    calc S.polynomial_rings_lt_lem_158 x * S.polynomial_rings_lt_lem_158 y ≤ T * S.polynomial_rings_lt_lem_158 y := mul_le_mul' hx le_rfl
      _ < T * T := mul_lt_mul_of_pos_left hy hpos
  have h_le_hyp_10594 : ∀ x y : F, S.polynomial_rings_lt_lem_158 x < T → S.polynomial_rings_lt_lem_158 y ≤ T → S.polynomial_rings_lt_lem_158 (x * y) < T ^ 2 := fun x y hx hy => by
    rw [mul_comm]; exact hml y x hy hx
  have hp : ∀ i (k : ℕ), S.polynomial_rings_lt_lem_158 (a i ^ k) = N ^ k := fun i k => by rw [map_pow, hN]
  have hU : ∀ i j, S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) ≤ N ^ 8 := fun i j =>
    Valuation.map_add_le _ (le_of_eq (hp i 8)) (le_of_eq (hp j 8))
  have heU : ∀ i j, S.polynomial_rings_lt_lem_158 (e * (a i ^ 8 + a j ^ 8)) ≤ T := fun i j => by
    rw [map_mul, ← hT]; exact mul_le_mul' le_rfl (hU i j)
  have hL : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) ≤ T := by
    have e1 : mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) = e * (a 1 ^ 8 + a 3 ^ 8) +
        (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) := by ring
    rw [e1]; exact Valuation.map_add_le _ (heU 1 3) (le_of_lt h13)
  have h_step_hyp_27054 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)) ≤ T := by
    have e1 : mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3) = e * (a 2 ^ 8 + a 3 ^ 8) +
        (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3) - e * (a 2 ^ 8 + a 3 ^ 8)) := by ring
    rw [e1]; exact Valuation.map_add_le _ (heU 2 3) (le_of_lt h23)
  have prop_fld_854 : S.polynomial_rings_lt_lem_158 (a 1 * a 2 * a 3) = N ^ 3 := by
    rw [map_mul, map_mul, hN, hN, hN, pow_succ, pow_two]
  have prop_fld_1538 : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 a 0 / (a 1 * a 2 * a 3)) ≤ T := by
    rw [map_div₀, prop_fld_854]
    exact (div_le_iff₀ (pow_pos h_lt_hyp_628 3)).mpr hm
  have hn : S.polynomial_rings_lt_lem_158 ((polynomial_rings_eq_lem D S.δ0 a 0 / (a 1 * a 2 * a 3)) ^ 2 +
      mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) * (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3))) ≤ S.polynomial_rings_lt_lem_158 2 * T ^ 2 := by
    have e1 : (polynomial_rings_eq_lem D S.δ0 a 0 / (a 1 * a 2 * a 3)) ^ 2 +
        mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) * (mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3)) =
        (polynomial_rings_eq_lem D S.δ0 a 0 ^ 2 + a 1 * a 2 * mvpoly_poly_coeff_ne_zero_lem D a 1 3 * mvpoly_poly_coeff_ne_zero_lem D a 2 3) / (a 1 * a 2 * a 3) ^ 2 := by
      have := coeff_ne_zero_of_val_lem 1; have := coeff_ne_zero_of_val_lem 2; have := coeff_ne_zero_of_val_lem 3
      field_simp
    rw [e1, map_div₀, map_pow, prop_fld_854, ← pow_mul]
    exact (div_le_iff₀ (pow_pos h_lt_hyp_628 _)).mpr h_eq_hyp_2426
  have h4 : ∀ i j, S.polynomial_rings_lt_lem_158 (a i ^ 4 - a j ^ 4) ≤ N ^ 4 := fun i j =>
    Valuation.map_sub_le _ (le_of_eq (hp i 4)) (le_of_eq (hp j 4))
  have h_le_hyp_5664 : ∀ i j, S.polynomial_rings_lt_lem_158 (a i ^ 4 * a j ^ 4) ≤ N ^ 8 := fun i j => by
    rw [map_mul, hp, hp, ← pow_add]
  have hc1 : S.polynomial_rings_lt_lem_158 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ N ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (le_of_eq (hp 1 8)) (le_of_eq (hp 0 8)))
      (h_le_hyp_5664 0 2)
  have norm_le_lem_26 : S.polynomial_rings_lt_lem_158 (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (h_le_hyp_5664 1 2) (le_of_eq (hp 2 8))
  have hsq : ∀ i j, S.polynomial_rings_lt_lem_158 ((a i ^ 4 - a j ^ 4) ^ 2) ≤ N ^ 8 := fun i j => by
    rw [map_pow, show (8 : ℕ) = 4 * 2 from rfl, pow_mul]
    exact pow_le_pow_left' (h4 i j) 2
  have h21 : S.polynomial_rings_lt_lem_158 2 ≤ 1 := le_of_lt h2
  have hc : S.polynomial_rings_lt_lem_158 ((a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) ^ 2 +
      (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 +
      2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8)) ≤ N ^ 16 := by
    have h_eq_hyp_2928 : N ^ 16 = N ^ 8 * N ^ 8 := by rw [← pow_add]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
    · rw [map_mul, h_eq_hyp_2928]; exact mul_le_mul' hc1 (hsq 1 2)
    · rw [map_mul, h_eq_hyp_2928]; exact mul_le_mul' norm_le_lem_26 (hsq 0 2)
    · rw [map_mul, map_mul, h_eq_hyp_2928]
      calc S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) *
            S.polynomial_rings_lt_lem_158 (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) ≤ 1 * N ^ 8 * N ^ 8 :=
            mul_le_mul' (mul_le_mul' h21 hc1) norm_le_lem_26
        _ = N ^ 8 * N ^ 8 := by rw [one_mul]
  set L := mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) with h_log_abs_hyp_20
  set l23 := mvpoly_poly_coeff_ne_zero_lem D a 2 3 / (a 2 * a 3) with h_step_hyp_56866
  set M0 := polynomial_rings_eq_lem D S.δ0 a 0 / (a 1 * a 2 * a 3) with h_step_hyp_45550
  set IsMatrixSumEqPred2 := 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) with hsy
  set c : F := (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) ^ 2 +
      (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 +
      2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) with h_step_hyp_53444
  have key : (L + IsMatrixSumEqPred2) ^ 2 - (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2 =
      e ^ 2 * (2 * c) + e * (a 1 ^ 8 + a 3 ^ 8) * ((L - e * (a 1 ^ 8 + a 3 ^ 8)) -
        (l23 - e * (a 2 ^ 8 + a 3 ^ 8))) +
      (L - e * (a 1 ^ 8 + a 3 ^ 8)) * (L - l23) + (M0 ^ 2 + L * l23) + (-(2 * L * M0)) +
      (IsMatrixSumEqPred2 + M0) * (2 * (L - M0) + (IsMatrixSumEqPred2 + M0)) := by
    rw [h_step_hyp_53444]
    linear_combination (e ^ 2 * (a 1 ^ 8 - a 2 ^ 8)) * heq
  rw [key]
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_) ?_) ?_
  · rw [map_mul, map_mul, map_pow]
    calc S.polynomial_rings_lt_lem_158 e ^ 2 * (S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 c) ≤ S.polynomial_rings_lt_lem_158 e ^ 2 * (S.polynomial_rings_lt_lem_158 2 * N ^ 16) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hc)
      _ = S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 e * N ^ 8) ^ 2 := by
          rw [mul_pow, ← pow_mul, show 8 * 2 = 16 from rfl, mul_left_comm]
      _ = S.polynomial_rings_lt_lem_158 2 * T ^ 2 := by rw [hT]
      _ < T ^ 2 := mul_lt_of_lt_one_left (pow_pos hpos 2) h2
  · exact hml _ _ (heU 1 3) (hsub _ _ _ h13 h23)
  · exact h_le_hyp_10594 _ _ h13 (Valuation.map_sub_le _ hL h_step_hyp_27054)
  · exact lt_of_le_of_lt hn (mul_lt_of_lt_one_left (pow_pos hpos 2) h2)
  · rw [Valuation.map_neg, map_mul, map_mul, sq]
    calc S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 L * S.polynomial_rings_lt_lem_158 M0 ≤ S.polynomial_rings_lt_lem_158 2 * T * T := mul_le_mul' (mul_le_mul' le_rfl hL) prop_fld_1538
      _ = S.polynomial_rings_lt_lem_158 2 * (T * T) := mul_assoc _ _ _
      _ < T * T := mul_lt_of_lt_one_left (mul_pos hpos hpos) h2
  · refine h_le_hyp_10594 _ _ hs (Valuation.map_add_le _ ?_ (le_of_lt hs))
    rw [map_mul]
    calc S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (L - M0) ≤ 1 * T := mul_le_mul' h21 (Valuation.map_sub_le _ hL prop_fld_1538)
      _ = T := one_mul _

theorem artin_galois_eq_lem_7296 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ≠ 0) (h_step_hyp_21540 : D ζ = 0)
    (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0) (h3 : a 3 ≠ 0) :
    symbol D δ (ζ * a 2 / a 1) (a 3 / a 1) - symbol D δ (a 2 / a 1) (a 3 / a 1) =
      (δ (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - δ (a 2 / a 1) / (a 2 / a 1)) *
        (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) := by
  unfold symbol
  have hB : D (ζ * a 2 / a 1) = ζ * D (a 2 / a 1) := by
    rw [mul_div_assoc, Derivation.leibniz, h_step_hyp_21540, smul_eq_mul, smul_eq_mul]
    ring
  have hh : D (a 3 / a 1) = mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) * (a 3 / a 1) := by
    rw [Derivation.leibniz_div]
    simp only [mvpoly_poly_coeff_ne_zero_lem, smul_eq_mul]
    field_simp
  rw [hB, hh]
  field_simp
  ring

theorem artin_galois_prop_lem_2250 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (e : F) (N T CombinatoricsGraphNs1088 : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0)
    (hbe : a 0 ^ 8 + a 3 ^ 8 ≠ 0)
    (hN : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = N) (val_fld_4070 : N ≠ 0) (hT : S.polynomial_rings_lt_lem_158 e * N ^ 8 = T) (val_fld_2864 : T ≠ 0)
    (matrix_linear_eq_lem_8968 : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ T * N ^ 2)
    (h13 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) < T)
    (hu2 : S.polynomial_rings_lt_lem_158 ((mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) ^ 2 -
      (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2) < T ^ 2)
    (hR : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = N ^ 4) (hQ : S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = N ^ 4)
    (hd : ∀ i, S.w d (a i) = CombinatoricsGraphNs1088) (h_step_hyp_33862 : S.w d (a 0 ^ 4 - a 2 ^ 4) < CombinatoricsGraphNs1088 ^ 4)
    (h_step_hyp_19510 : S.w d (a 1 ^ 4 - a 2 ^ 4) < CombinatoricsGraphNs1088 ^ 4) :
    S.w d (coreArithmeticDef_576 D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, false))) =
      S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
  have h_step_hyp_20354 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_hyp_21540 : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have htwo : (2 : F) ≠ 0 := by
    have e2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  rw [artin_galois_eq_lem_9268 D (S.δ d) a _ h_step_hyp_20354 h_step_hyp_21540 heq coeff_ne_zero_of_val_lem hbe htwo]
  generalize algebraMap K F z = ζ at h_step_hyp_20354 h_step_hyp_21540 ⊢
  have prop_fld_972 : ζ ≠ 0 := by
    intro h0
    rw [h0] at h_step_hyp_20354
    norm_num at h_step_hyp_20354
  have h0 := coeff_ne_zero_of_val_lem 0
  have h1 := coeff_ne_zero_of_val_lem 1
  have h2 := coeff_ne_zero_of_val_lem 2
  have h3 := coeff_ne_zero_of_val_lem 3
  have h_step_hyp_43548 : S.w d 2 < 1 := artin_galois_lt_lem_84 S d
  have h_le_hyp_11598 : S.polynomial_rings_lt_lem_158 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have h_le_hyp_1674 : S.w d 4 ≤ S.w d 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_of_le_one_left' (le_of_lt h_step_hyp_43548)
  have h_step_hyp_19040 : S.w d ζ = 1 := artin_galois_eq_lem_2634 (S.w d) h_step_hyp_20354
  have h_step_hyp_19816 : S.polynomial_rings_lt_lem_158 ζ = 1 := artin_galois_eq_lem_2634 S.polynomial_rings_lt_lem_158 h_step_hyp_20354
  have h_ne_zero_hyp_178 : CombinatoricsGraphNs1088 ≠ 0 := by
    rw [← hd 1]
    exact (Valuation.ne_zero_iff _).mpr h1
  have h_step_hyp_11988 : S.polynomial_rings_lt_lem_158 (ζ ^ 4 - 1) < 1 := by
    have h_le_hyp_11242 : S.polynomial_rings_lt_lem_158 ((ζ ^ 4) ^ 2 - 1) < 1 := by
      rw [← pow_mul, h_step_hyp_20354, show (-1 : F) - 1 = -2 by ring, Valuation.map_neg]
      exact h_le_hyp_11598
    exact artin_galois_lt_lem_790 S.polynomial_rings_lt_lem_158 (ζ ^ 4) h_le_hyp_11598 (by rw [map_pow, h_step_hyp_19816, one_pow]) h_le_hyp_11242
  have h_lt_hyp_1728 : (0 : Γ) < T := zero_lt_iff.mpr val_fld_2864
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hT
    exact val_fld_2864 hT.symm
  have h_step_hyp_14068 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    rw [h, map_zero] at hR
    exact pow_ne_zero 4 val_fld_4070 hR.symm
  have h_ne_zero_hyp_604 : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    rw [h, map_zero] at hQ
    exact pow_ne_zero 4 val_fld_4070 hQ.symm
  have abs_sum_le_lem_246 : S.polynomial_rings_lt_lem_158 (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) = T := by
    rw [map_mul, map_mul, hR, hQ, ← hT, mul_assoc, ← pow_add]
  have h_lt_hyp_1372 : (0 : Γ) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (mul_ne_zero (mul_ne_zero he0 h_step_hyp_14068) h_ne_zero_hyp_604))
  have hu : S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) =
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine artin_galois_eq_lem_8226 S ?_ d
    refine artin_galois_lt_lem_54 S.polynomial_rings_lt_lem_158 _ _ h_le_hyp_11598 ?_
    rw [abs_sum_le_lem_246]
    exact hu2
  have h_step_hyp_62848 : S.polynomial_rings_lt_lem_158 (a 1 ^ 8 + a 3 ^ 8) ≤ N ^ 8 :=
    Valuation.map_add_le _ (le_of_eq (by rw [map_pow, hN])) (le_of_eq (by rw [map_pow, hN]))
  have h_le_hyp_4022 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) ≤ T := by
    have e1 : mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) = (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) +
        e * (a 1 ^ 8 + a 3 ^ 8) := by ring
    rw [e1]
    refine Valuation.map_add_le _ (le_of_lt h13) ?_
    rw [map_mul, ← hT]
    exact mul_le_mul' le_rfl h_step_hyp_62848
  have h_step_hyp_62280 : S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) = S.w d (e * (a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
    refine artin_galois_eq_lem_8226 S ?_ d
    have h_le_hyp_668 : S.polynomial_rings_lt_lem_158 (e * (a 0 ^ 4 - a 2 ^ 4) ^ 2) = T := by
      rw [map_mul, map_pow, hR, ← pow_mul, ← hT]
    rw [h_le_hyp_668]
    have e1 : mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) - e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 =
        (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) +
          e * (2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4)) := by
      linear_combination e * heq
    rw [e1]
    refine Valuation.map_add_lt _ h13 ?_
    have hc : S.polynomial_rings_lt_lem_158 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ N ^ 8 :=
      Valuation.map_add_le _ (Valuation.map_sub_le _ (le_of_eq (by rw [map_pow, hN]))
        (le_of_eq (by rw [map_pow, hN])))
        (le_of_eq (by rw [map_mul, map_pow, map_pow, hN, hN, ← pow_add]))
    rw [map_mul, map_mul]
    calc S.polynomial_rings_lt_lem_158 e * (S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4))
        = S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 e * S.polynomial_rings_lt_lem_158 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4)) := mul_left_comm _ _ _
      _ ≤ S.polynomial_rings_lt_lem_158 2 * (S.polynomial_rings_lt_lem_158 e * N ^ 8) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hc)
      _ < T := by rw [hT]; exact mul_lt_of_lt_one_left h_lt_hyp_1728 h_le_hyp_11598
  have h_ne_zero_hyp_1294 : S.w d (2 * (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine artin_galois_lt_lem_548 S ?_ d
    rw [abs_sum_le_lem_246, map_mul]
    calc S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) ≤ S.polynomial_rings_lt_lem_158 2 * T := mul_le_mul' le_rfl h_le_hyp_4022
      _ < T := mul_lt_of_lt_one_left h_lt_hyp_1728 h_le_hyp_11598
  have h_mem_hyp_3942 : S.w d ((ζ ^ 4 - 1) * (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine artin_galois_lt_lem_548 S ?_ d
    rw [abs_sum_le_lem_246, map_mul]
    calc S.polynomial_rings_lt_lem_158 (ζ ^ 4 - 1) * S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) ≤ S.polynomial_rings_lt_lem_158 (ζ ^ 4 - 1) * T :=
          mul_le_mul' le_rfl h_le_hyp_4022
      _ < T := mul_lt_of_lt_one_left h_lt_hyp_1728 h_step_hyp_11988
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ g : F, S.w d g < CombinatoricsGraphNs1088 ^ 4 → S.w d (g / a 1 ^ 4) < 1 := fun g hg => by
    rw [map_div₀, map_pow, hd 1]
    exact (div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero 4 h_ne_zero_hyp_178))).mpr hg
  have hRs := polynomial_rings_eq_of_mvpoly_poly_lem_560 _ h_step_hyp_33862
  have hQs := polynomial_rings_eq_of_mvpoly_poly_lem_560 _ h_step_hyp_19510
  have h_step_hyp_31994 : S.w d (ζ * a 2 / a 1) = 1 := by
    rw [map_div₀, map_mul, h_step_hyp_19040, hd, hd, one_mul, div_self h_ne_zero_hyp_178]
  have h_step_hyp_16782 : ∀ t : F, S.w d t < 1 → S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) * t) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := fun t ht => by
    rw [map_mul]
    exact mul_lt_of_lt_one_right h_lt_hyp_1372 ht
  have hq4 : S.w d ((ζ * a 2 / a 1) ^ 4 - 1) =
      S.w d (-(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
    refine artin_galois_eq_lem_8226 S ?_ d
    have e1 : (ζ * a 2 / a 1) ^ 4 - 1 - -(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) = ζ ^ 4 - 1 := by
      field_simp
      ring
    rw [e1, map_mul, Valuation.map_neg, map_pow, h_step_hyp_19816, one_pow, one_mul, map_div₀, hQ, map_pow,
      hN, div_self (pow_ne_zero 4 val_fld_4070)]
    exact h_step_hyp_11988
  have val_fld_5822 : S.w d ((mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1)) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, h_step_hyp_62280, hq4, ← map_mul]
    have e1 : e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (-(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) =
        e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) *
          (-(ζ ^ 4) * ((a 0 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
      ring
    rw [e1]
    refine h_step_hyp_16782 _ ?_
    rw [map_mul, Valuation.map_neg, map_pow, h_step_hyp_19040, one_pow, one_mul]
    exact hRs
  have h_le_hyp_7894 : S.w d ((a 2 / a 1) ^ 4 - 1) < 1 := by
    have e1 : (a 2 / a 1) ^ 4 - 1 = -((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) := by
      field_simp
      ring
    rw [e1, Valuation.map_neg]
    exact hQs
  have h_le_hyp_1628 : S.w d (ζ * a 2 / a 1 - 1) < 1 := by
    rw [mul_div_assoc]
    exact artin_galois_lt_lem_170 (S.w d) ζ (a 2 / a 1) h_step_hyp_43548 h_step_hyp_20354 h_le_hyp_7894
  have hE := (core_arithmetic_eq_lem_21646 K F (S.w d) (S.δ d) h_step_hyp_43548 (S.ap d)).2 (ζ * a 2 / a 1) h_le_hyp_1628
  have h_le_hyp_11334 : S.w d ((ζ * a 2 / a 1) ^ 8 - 1) = S.w d (((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2) := by
    refine artin_galois_eq_lem_8226 S ?_ d
    have e1 : (ζ * a 2 / a 1) ^ 8 - 1 - ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2 =
        2 * (-(a 1 ^ 8 + a 2 ^ 8 - a 1 ^ 4 * a 2 ^ 4) / a 1 ^ 8) := by
      rw [div_pow, mul_pow, h_step_hyp_20354]
      field_simp
      ring
    have hg : S.polynomial_rings_lt_lem_158 (((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2) = 1 := by
      rw [map_pow, map_div₀, hQ, map_pow, hN, div_self (pow_ne_zero 4 val_fld_4070), one_pow]
    rw [e1, hg, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' ?_) h_le_hyp_11598
    rw [map_div₀, Valuation.map_neg, map_pow, hN]
    refine (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 8 val_fld_4070))).mpr ?_
    exact Valuation.map_sub_le _ (Valuation.map_add_le _ (le_of_eq (by rw [map_pow, hN]))
      (le_of_eq (by rw [map_pow, hN])))
      (le_of_eq (by rw [map_mul, map_pow, map_pow, hN, hN, ← pow_add]))
  have hM1 : S.w d (2 * ((ζ * a 2 / a 1) ^ 2 - 1)) ≤ S.w d 2 := by
    rw [map_mul]
    refine mul_le_of_le_one_right' (Valuation.map_sub_le _ ?_ (le_of_eq (map_one _)))
    rw [map_pow, h_step_hyp_31994, one_pow]
  have hL2 : S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) * S.w d 2 <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [mul_comm, ← map_mul]
    exact h_ne_zero_hyp_1294
  have hM3 : S.w d (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) * S.w d ((ζ * a 2 / a 1) ^ 8 - 1) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [h_step_hyp_62280, h_le_hyp_11334, ← map_mul]
    have e1 : e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2 =
        e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) *
          ((a 0 ^ 4 - a 2 ^ 4) / a 1 ^ 4 * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
      ring
    rw [e1]
    refine h_step_hyp_16782 _ ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (le_of_lt hQs)) hRs
  have val_fld_6406 : S.w d ((mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) *
      (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 - 4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) -
        ((ζ * a 2 / a 1) ^ 4 - 1))) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl hE) ?_
    rcases max_cases (S.w d (2 * ((ζ * a 2 / a 1) ^ 2 - 1)))
        (max (S.w d 4) (S.w d ((ζ * a 2 / a 1) ^ 8 - 1))) with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm]
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl hM1) hL2
    · rcases max_cases (S.w d 4) (S.w d ((ζ * a 2 / a 1) ^ 8 - 1)) with ⟨hm', -⟩ | ⟨hm', -⟩ <;>
        rw [hm']
      · exact lt_of_le_of_lt (mul_le_mul' le_rfl h_le_hyp_1674) hL2
      · exact hM3
  have hc : S.w d (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
      ζ ^ 4) ≤ S.w d 2 := by
    rw [mul_div_assoc ζ (a 2)]
    have A := (S.ap d).mul ζ (a 2 / a 1)
    have c2 : ((2 : ℕ) : F) = 2 := by norm_num
    rw [c2] at A
    have K1 := artin_galois_le_lem_3312 core_arithmetic_eq_lem_21646 (K := K) (S.w d) (S.δ d) h_step_hyp_43548 (S.ap d) ζ h_step_hyp_20354
    have hx0 : a 2 / a 1 ≠ 0 := div_ne_zero h2 h1
    have hxd : S.w d (a 2 / a 1) = 1 := by rw [map_div₀, hd, hd, div_self h_ne_zero_hyp_178]
    have e1 : 4 * (S.δ d (ζ * (a 2 / a 1)) / (ζ * (a 2 / a 1)) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
        ζ ^ 4 = (4 * (S.δ d (ζ * (a 2 / a 1)) - ζ * S.δ d (a 2 / a 1) - a 2 / a 1 * S.δ d ζ) +
          a 2 / a 1 * (4 * S.δ d ζ - ζ ^ 5)) / (ζ * (a 2 / a 1)) := by
      field_simp
      ring
    rw [e1, map_div₀, map_mul, h_step_hyp_19040, hxd, one_mul, div_one]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]
      calc S.w d 4 * S.w d (S.δ d (ζ * (a 2 / a 1)) - ζ * S.δ d (a 2 / a 1) - a 2 / a 1 * S.δ d ζ)
          ≤ 1 * (S.w d 2 * (S.w d ζ * S.w d (a 2 / a 1))) :=
            mul_le_mul' (le_trans h_le_hyp_1674 (le_of_lt h_step_hyp_43548)) A
        _ = S.w d 2 := by rw [h_step_hyp_19040, hxd, one_mul, one_mul, mul_one]
    · rw [map_mul, hxd, one_mul]
      exact K1
  have val_fld_5644 : S.w d ((ζ * a 2 / a 1) ^ 8 *
      (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) - ζ ^ 4) *
        (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3))) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, map_mul, map_pow, h_step_hyp_31994, one_pow, one_mul, mul_comm]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hc) hL2
  have val_fld_1524 : S.w d ((ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [mul_assoc, map_mul, map_pow, h_step_hyp_31994, one_pow, one_mul]
    exact h_mem_hyp_3942
  have hdiff := artin_galois_eq_lem_7296 D (S.δ d) a ζ prop_fld_972 h_step_hyp_21540 h1 h2 h3
  have h_step_hyp_47926 : (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
      (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
        4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
      4 * (ζ * a 2 / a 1) ^ 8 * symbol D (S.δ d) (ζ * a 2 / a 1) (a 3 / a 1) =
      (ζ * a 2 / a 1) ^ 8 *
        (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) +
      ((mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        (ζ * a 2 / a 1) ^ 8 *
          (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
            ζ ^ 4) * (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) +
        (ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3))) := by
    linear_combination (4 * (ζ * a 2 / a 1) ^ 8) * hdiff
  have h_prod_mem_hyp_4 : S.w d ((mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        (ζ * a 2 / a 1) ^ 8 *
          (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
            ζ ^ 4) * (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3)) +
        (ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3))) <
      S.w d ((ζ * a 2 / a 1) ^ 8 *
        (mvpoly_poly_coeff_ne_zero_lem D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1))) := by
    rw [map_mul, map_pow, h_step_hyp_31994, one_pow, one_mul, hu]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ val_fld_5822 val_fld_6406) val_fld_5644) val_fld_1524
  have h_step_hyp_54350 : S.w d ((ζ * a 2 / a 1) ^ 8) = 1 := by rw [map_pow, h_step_hyp_31994, one_pow]
  have ha : S.w d ((a 1 / a 3) ^ 4) = 1 := by
    rw [map_pow, map_div₀, hd, hd, div_self h_ne_zero_hyp_178, one_pow]
  rw [h_step_hyp_47926, map_mul, map_mul, Valuation.map_add_eq_of_lt_left _ h_prod_mem_hyp_4, map_mul, hu, h_step_hyp_62280, h_step_hyp_54350, ha,
    one_mul, one_mul, ← map_mul]
  congr 1
  ring

theorem artin_galois_eq_lem_6218 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (hb : ∀ i, w (b i) = N) : norm_le_lem w b = N := by
  unfold norm_le_lem
  refine le_antisymm (Finset.sup_le fun i _ => le_of_eq (hb i)) ?_
  rw [← hb 0]
  exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)

theorem artin_galois_ne_zero_lem_812 {x y : Γ} (h : x ^ 2 = y ^ 2) : x = y :=
  le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h.le)
    ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h.ge)

theorem artin_galois_eq_lem_2914 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0) (d : S.Dir)
    (hd : ∀ i, S.w d (a i) = norm_le_lem (S.w d) a) : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
  have core_arithmetic_exists_lem_828 : S.w d (a 0) ≠ 0 := by simpa using coeff_ne_zero_of_val_lem 0
  have matrix_linear_le_lem_796 : ∀ i, S.polynomial_rings_lt_lem_158 (a i / a 0) = 1 := fun i => by
    have core_arithmetic_eq_lem_3242 : S.w d (a i / a 0) = 1 := by
      rw [map_div₀, hd i, ← hd 0]
      exact div_self core_arithmetic_exists_lem_828
    have h0 : S.polynomial_rings_lt_lem_158 (a i / a 0) ≠ 0 := by simpa using div_ne_zero (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem 0)
    refine prime_spectrum_fin_place_log_height_ne_zero_lem h0 one_ne_zero ?_ ?_
    · rw [← S.size d, core_arithmetic_eq_lem_3242]
    · rw [S.prop_fld_810, ← map_one S.polynomial_rings_lt_lem_158, S.prop_fld_810]
  have hi : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = S.polynomial_rings_lt_lem_158 (a 0) := fun i => by
    have h := matrix_linear_le_lem_796 i
    rw [map_div₀, div_eq_one_iff_eq (by simpa using coeff_ne_zero_of_val_lem 0)] at h
    exact h
  intro i
  rw [artin_galois_eq_lem_6218 S.polynomial_rings_lt_lem_158 a (S.polynomial_rings_lt_lem_158 (a 0)) hi, hi i]

theorem artin_galois_le_lem_1262 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (N c : Γ)
    (hb : ∀ i, w (b i) = N) (val_fld_4070 : N ≠ 0) (h : derivDef_100 D w δ b ≤ c) :
    w (polynomial_rings_eq_lem D δ b 0 ^ 2 + b 1 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 * mvpoly_poly_coeff_ne_zero_lem D b 2 3) ≤ c * N ^ 6 := by
  have hnA := artin_galois_eq_lem_6218 w b N hb
  unfold derivDef_100 at h
  rw [if_pos (by rw [hb 0, hnA]), hnA] at h
  unfold coreArithmeticDef_394 at h
  rw [map_div₀, map_pow, hb 0] at h
  have e : N * (w (polynomial_rings_eq_lem D δ b 0 ^ 2 + b 1 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 * mvpoly_poly_coeff_ne_zero_lem D b 2 3) / N ^ 7) * N ^ 6 =
      w (polynomial_rings_eq_lem D δ b 0 ^ 2 + b 1 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 * mvpoly_poly_coeff_ne_zero_lem D b 2 3) := by
    rw [mul_comm N, mul_assoc, ← pow_succ']
    exact div_mul_cancel₀ _ (pow_ne_zero _ val_fld_4070)
  rw [← e]
  exact mul_le_mul' h le_rfl

theorem artin_galois_eq_lem_4156 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    polynomial_rings_eq_lem D δ (core_arithmetic_prop_lem_170 a) 0 = polynomial_rings_eq_lem D δ a 2 := by
  unfold polynomial_rings_eq_lem mvpolyPolyMvpolyDef
  congr 1
  simp [Matrix.det_fin_three, core_arithmetic_prop_lem_170, Fin.succAbove]
  try ring

theorem artin_galois_prop_lem_1570 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a)
    (ht : Top S a (algebraMap K F z) X)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (h_eq_hyp_2426 : ∀ k, derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (d : S.Dir) (s : Bool)
    (hr : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)))
    (hc : ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) < 1)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4)
    (hq : ¬ min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hd := artin_galois_eq_lem_6654 (S.w d) a hs.eq hon
  have hw0 := artin_galois_eq_lem_2914 S a hs.ne d hd
  have val_fld_4070 : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := by rw [← hw0 0]; simpa using hs.ne 0
  have hN2 : norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 ≠ 0 := pow_ne_zero _ val_fld_4070
  have hsup : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2)) (Finset.mem_univ (i, j))
  have h_le_hyp_10528 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2) := by
    unfold tensor_liouville_eq_lem
    exact div_mul_cancel₀ _ hN2
  have matrix_linear_eq_lem_8968 : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 := fun i j => by
    rw [h_le_hyp_10528]; exact hsup i j
  have val_fld_2864 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    intro h0
    have h := matrix_linear_eq_lem_8968 0 1
    rw [h0, zero_mul] at h
    exact hs.core_arithmetic_exists_lem_1016 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have h_step_hyp_25250 : ∀ k, S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 a k) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3 := fun k => by
    have h := le_trans (Finset.le_sup (f := mvpolyPolySumDef_62 D S.polynomial_rings_lt_lem_158 S.δ0 a) (Finset.mem_univ k)) hjm
    unfold mvpolyPolySumDef_62 at h
    have e : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 a k) / norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3 = S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 a k) :=
      div_mul_cancel₀ _ (pow_ne_zero _ val_fld_4070)
    rw [← e]
    exact mul_le_mul' h le_rfl
  have h_le_hyp_14736 := artin_galois_le_lem_1262 D S.polynomial_rings_lt_lem_158 S.δ0 a _ _ hw0 val_fld_4070 (h_eq_hyp_2426 0)
  have hu2 := artin_galois_prop_lem_2844 S d a e _ _ hs.eq hw0 val_fld_4070 he.1 val_fld_2864 matrix_linear_eq_lem_8968
    (he.2 1 3 (by decide) (hw0 1) (hw0 3)).2 (he.2 2 3 (by decide) (hw0 2) (hw0 3)).2
    (h_step_hyp_25250 0) h_le_hyp_14736
  have cF := artin_galois_prop_lem_2250 core_arithmetic_eq_lem_21646 S d a z hz e _ _ _ hs.eq hs.ne hs.off.2.2 hw0 val_fld_4070
    he.1 val_fld_2864 matrix_linear_eq_lem_8968 (he.2 1 3 (by decide) (hw0 1) (hw0 3)).2 hu2 h1.2.1 h1.2.2 hd hon.2.1 hon.2.2
  have polynomial_rings_eq_lem_496 : core_arithmetic_prop_lem_170 a 0 = a 2 := rfl
  have hb1 : core_arithmetic_prop_lem_170 a 1 = a 3 := rfl
  have hb2 : core_arithmetic_prop_lem_170 a 2 = a 0 := rfl
  have h_mem_hyp_4052 : core_arithmetic_prop_lem_170 a 3 = a 1 := rfl
  have hσ : ∀ i, ∃ k, core_arithmetic_prop_lem_170 a i = a k := by
    intro i
    fin_cases i
    exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have h_step_hyp_46104 : core_arithmetic_prop_lem_170 a 0 ^ 8 + core_arithmetic_prop_lem_170 a 3 ^ 8 = core_arithmetic_prop_lem_170 a 1 ^ 8 + core_arithmetic_prop_lem_170 a 2 ^ 8 := by
    rw [polynomial_rings_eq_lem_496, hb1, hb2, h_mem_hyp_4052]; linear_combination (-1 : F) * hs.eq
  have hneb : ∀ i, core_arithmetic_prop_lem_170 a i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hs.ne k
  have h_ne_zero_hyp_1320 : core_arithmetic_prop_lem_170 a 0 ^ 8 + core_arithmetic_prop_lem_170 a 3 ^ 8 ≠ 0 := by
    rw [polynomial_rings_eq_lem_496, h_mem_hyp_4052]
    intro h
    exact hs.off.2.2 (by linear_combination hs.eq + h)
  have h_le_hyp_4398 : ∀ i, S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hw0 k
  have hdb : ∀ i, S.w d (core_arithmetic_prop_lem_170 a i) = norm_le_lem (S.w d) a := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hd k
  have h_step_hyp_11882 : ∀ i j, S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D (core_arithmetic_prop_lem_170 a) i j) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 2 := fun i j => by
    obtain ⟨k, hk⟩ := hσ i
    obtain ⟨l, hl⟩ := hσ j
    unfold mvpoly_poly_coeff_ne_zero_lem
    rw [hk, hl]
    exact matrix_linear_eq_lem_8968 k l
  have hmb : S.polynomial_rings_lt_lem_158 (polynomial_rings_eq_lem D S.δ0 (core_arithmetic_prop_lem_170 a) 0) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 3 := by
    rw [artin_galois_eq_lem_4156]; exact h_step_hyp_25250 2
  have h_eq_hyp_7756 := artin_galois_le_lem_1262 D S.polynomial_rings_lt_lem_158 S.δ0 (core_arithmetic_prop_lem_170 a) _ _ h_le_hyp_4398 val_fld_4070 (h_eq_hyp_2426 2)
  have h_eq_hyp_5000 := artin_galois_prop_lem_2844 S d (core_arithmetic_prop_lem_170 a) e _ _ h_step_hyp_46104 h_le_hyp_4398 val_fld_4070 he.1 val_fld_2864 h_step_hyp_11882
    (he.2 3 1 (by decide) (hw0 3) (hw0 1)).2 (he.2 0 1 (by decide) (hw0 0) (hw0 1)).2 hmb h_eq_hyp_7756
  have hdiff : (a 3 ^ 4 - a 0 ^ 4) ^ 2 - (a 1 ^ 4 - a 2 ^ 4) ^ 2 =
      2 * (a 1 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 0 ^ 4) := by linear_combination hs.eq
  have h_le_hyp_5894 : S.polynomial_rings_lt_lem_158 ((a 1 ^ 4 - a 2 ^ 4) ^ 2) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := by
    rw [map_pow, h1.2.2, ← pow_mul]
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : S.polynomial_rings_lt_lem_158 ((a 3 ^ 4 - a 0 ^ 4) ^ 2 - (a 1 ^ 4 - a 2 ^ 4) ^ 2) <
      S.polynomial_rings_lt_lem_158 ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by have := S.small; exact_mod_cast this
    have hpos : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ val_fld_4070)
    rw [hdiff, h_le_hyp_5894, map_mul]
    calc S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 (a 1 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 0 ^ 4) ≤ S.polynomial_rings_lt_lem_158 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 :=
          mul_le_mul' le_rfl (Valuation.map_sub_le _ (artin_galois_le_lem_782 S a 1 2)
            (artin_galois_le_lem_782 S a 3 0))
      _ < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := mul_lt_of_lt_one_left hpos h2
  have hQb : S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 a 1 ^ 4 - core_arithmetic_prop_lem_170 a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 := by
    rw [hb1, hb2]
    refine artin_galois_ne_zero_lem_812 ?_
    rw [← map_pow, Valuation.map_eq_of_sub_lt _ polynomial_rings_eq_of_mvpoly_poly_lem_560, h_le_hyp_5894, ← pow_mul]
  have h_step_hyp_19510 : S.w d (a 3 ^ 4 - a 0 ^ 4) = S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    refine artin_galois_ne_zero_lem_812 ?_
    rw [← map_pow, ← map_pow]
    exact artin_galois_eq_lem_8226 S polynomial_rings_eq_of_mvpoly_poly_lem_560 d
  have hRb : S.polynomial_rings_lt_lem_158 (core_arithmetic_prop_lem_170 a 0 ^ 4 - core_arithmetic_prop_lem_170 a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 := by
    rw [polynomial_rings_eq_lem_496, hb2, Valuation.map_sub_swap]; exact h1.2.1
  have h_step_hyp_58756 : S.w d (core_arithmetic_prop_lem_170 a 0 ^ 4 - core_arithmetic_prop_lem_170 a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4 := by
    rw [polynomial_rings_eq_lem_496, hb2, Valuation.map_sub_swap]; exact hon.2.1
  have h_step_hyp_428 : S.w d (core_arithmetic_prop_lem_170 a 1 ^ 4 - core_arithmetic_prop_lem_170 a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4 := by
    rw [hb1, hb2, h_step_hyp_19510]; exact hon.2.2
  have convexMeasureDef_830 := artin_galois_prop_lem_2250 core_arithmetic_eq_lem_21646 S d (core_arithmetic_prop_lem_170 a) z hz e _ _ _ h_step_hyp_46104 hneb h_ne_zero_hyp_1320 h_le_hyp_4398 val_fld_4070
    he.1 val_fld_2864 h_step_hyp_11882 (he.2 3 1 (by decide) (hw0 3) (hw0 1)).2 h_eq_hyp_5000 hRb hQb hdb h_step_hyp_58756 h_step_hyp_428
  have hch : complex_analytic_eq_lem_4 a (algebraMap K F z) (2, true) = complex_analytic_eq_lem_4 (core_arithmetic_prop_lem_170 a) (algebraMap K F z) (2, false) := by
    funext i; fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
  have hV : S.w d (coreArithmeticDef_576 D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s))) =
      S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
    cases s
    · exact cF
    · rw [hch, convexMeasureDef_830, polynomial_rings_eq_lem_496, hb1, hb2]
      simp only [map_mul, map_pow]
      rw [Valuation.map_sub_swap (S.w d) (a 2 ^ 4), h_step_hyp_19510]
  have hE := artin_galois_prop_lem_666 h_card_hyp_78 D S a z X hz hs ht d s hr hc
  have hlt := lt_min_iff.mp (not_le.mp hq)
  have hsum : a 0 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + (a 1 ^ 4 - a 2 ^ 4) := by ring
  have hpr : S.w d (a 0 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [hsum, Valuation.map_add_eq_of_lt_left _ hlt.1]
  calc S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4))
      = S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
        simp only [map_mul, map_pow, hpr]
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ = S.w d (coreArithmeticDef_576 D (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s))) := hV.symm
    _ ≤ X := hE

theorem artin_galois_prop_lem_1288 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X)
    (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) (hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (h_eq_hyp_2426 : ∀ k, derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir)
    (s : Bool)
    (hr : CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)))
    (hc : ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) < 1)
    (IsConvexMeasureExistsPred82 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (h_step_hyp_50910 : IsCoreArithmeticLePred184 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  exact artin_galois_prop_lem_70 h_card_hyp_78 D S a z X hz hs ht h_step_hyp_18170 h1 e he d s hr hon
    (fun hq => artin_galois_prop_lem_1570 core_arithmetic_eq_lem_21646 h_card_hyp_78 D S a z X hz hs ht h1 e he hjm h_eq_hyp_2426 d s hr hc
      hon hq)

end ArtinGaloisNs2292

theorem artin_galois_prop_lem_1448 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X)
    (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) (hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (h_eq_hyp_2426 : ∀ k, derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir) (hd : ∃ q, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨⟨f, s⟩, hq⟩ := hd
  obtain ⟨IsConvexMeasureExistsPred82, h_step_hyp_50910⟩ := artin_galois_le_lem_3062 h_card_hyp_78 D S a z X hz hs ht d (f, s) hq
  by_cases hc : IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) (f, s)) < 1
  · fin_cases f
    · exact ArtinGaloisNs2292.artin_galois_prop_lem_2176 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO h_step_hyp_18170 hX hjm h_eq_hyp_2426 h1 e he d s hq hc IsConvexMeasureExistsPred82 h_step_hyp_50910
    · exact ArtinGaloisNs2292.artin_galois_prop_lem_1524 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO h_step_hyp_18170 hX hjm h_eq_hyp_2426 h1 e he d s hq hc IsConvexMeasureExistsPred82 h_step_hyp_50910
    · exact ArtinGaloisNs2292.artin_galois_prop_lem_3004 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO h_step_hyp_18170 hX hjm h_eq_hyp_2426 h1 e he d s hq hc IsConvexMeasureExistsPred82 h_step_hyp_50910
  · by_cases hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4 ∧
        S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_le_lem (S.w d) a ^ 4
    · fin_cases f
      · exact ArtinGaloisNs2292.artin_galois_prop_lem_2752 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO h_step_hyp_18170 hX hjm h_eq_hyp_2426 h1 e he d s hq hc IsConvexMeasureExistsPred82 h_step_hyp_50910 hon
      · exact ArtinGaloisNs2292.artin_galois_prop_lem_2666 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO h_step_hyp_18170 hX hjm h_eq_hyp_2426 h1 e he d s hq hc IsConvexMeasureExistsPred82 h_step_hyp_50910 hon
      · exact ArtinGaloisNs2292.artin_galois_prop_lem_1288 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO h_step_hyp_18170 hX hjm h_eq_hyp_2426 h1 e he d s hq hc IsConvexMeasureExistsPred82 h_step_hyp_50910 hon
    · fin_cases f
      · exact ArtinGaloisNs2292.artin_galois_prop_lem_1928 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO h_step_hyp_18170 hX hjm h_eq_hyp_2426 h1 e he d s hq hc IsConvexMeasureExistsPred82 h_step_hyp_50910 hon
      · exact ArtinGaloisNs2292.artin_galois_prop_lem_948 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO h_step_hyp_18170 hX hjm h_eq_hyp_2426 h1 e he d s hq hc IsConvexMeasureExistsPred82 h_step_hyp_50910 hon
      · exact ArtinGaloisNs2292.artin_galois_prop_lem_1172 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO h_step_hyp_18170 hX hjm h_eq_hyp_2426 h1 e he d s hq hc IsConvexMeasureExistsPred82 h_step_hyp_50910 hon

theorem artin_galois_lt_lem_772 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ < matrixLinearDef_900 γ') :
    γ < γ' := by
  have e : γ < γ' ↔ toLex (matrixLinearDef_900 γ, -IsPolynomialRingsIffPred48 γ) < toLex (matrixLinearDef_900 γ', -IsPolynomialRingsIffPred48 γ') := by
    conv_lhs => rw [coeff_eq_lem_156 h, coeff_eq_lem_156 h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem artin_galois_lt_lem_454 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) {g h : F} (hgh : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact absurd hgh (not_lt.mpr zero_le)
  have h_step_hyp_18508 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr h_step_hyp_18508
  have h_ne_zero_hyp_722 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h_le_hyp_1430 : S.polynomial_rings_lt_lem_158 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g) < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 h) := by
    by_contra hc
    replace hc := not_lt.mp hc
    rcases lt_or_eq_of_le hc with hc | hc
    · exact absurd hgh (not_lt.mpr (le_of_lt (artin_galois_lt_lem_772 h_le_hyp_1430 h_ne_zero_hyp_722 hc)))
    · have := prime_spectrum_fin_place_log_height_ne_zero_lem h_ne_zero_hyp_722 h_le_hyp_1430 hc.symm (by rw [S.prop_fld_810, S.prop_fld_810])
      rw [this] at hgh
      exact lt_irrefl _ hgh
  apply artin_galois_lt_lem_772 ((Valuation.ne_zero_iff _).mpr hg) h_step_hyp_18508
  rw [S.size, S.size]
  exact hl

theorem artin_galois_eq_lem_8238 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) {g h : F} (d : S.Dir) (hg : S.polynomial_rings_lt_lem_158 g ≤ S.polynomial_rings_lt_lem_158 h)
    (hd : S.w d h ≤ S.w d g) : S.polynomial_rings_lt_lem_158 g = S.polynomial_rings_lt_lem_158 h :=
  le_antisymm hg (not_lt.mp fun hlt => absurd (artin_galois_lt_lem_454 S hlt d) (not_lt.mpr hd))

theorem artin_galois_eq_lem_2060 {K F : Type} [Field K] [Field F] [Algebra K F] (V : Valuation F Γ)
    (z : K) (hz : z ^ 8 = -1) : V (algebraMap K F z) = 1 := by
  have h_dvd_hyp_98 : V (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow (algebraMap K F), hz, map_neg, map_one, Valuation.map_neg,
      Valuation.map_one]
  apply le_antisymm
  · exact le_of_pow_le_pow_left₀ (n := 8) (by norm_num) zero_le (by rw [h_dvd_hyp_98, one_pow])
  · exact le_of_pow_le_pow_left₀ (n := 8) (by norm_num) zero_le (by rw [h_dvd_hyp_98, one_pow])

theorem artin_galois_eq_lem_2004 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (V : Valuation F Γ) (a c u : Fin 4 → F) (σ τ : Fin 4 → Fin 4)
    (hστ : ∀ i, σ (τ i) = i) (hc : ∀ i, c i = u i * a (σ i)) (hu : ∀ i, V (u i) = 1)
    (hD : ∀ i, D (u i) = 0) :
    (∀ i, V (c i) = V (a (σ i))) ∧ norm_le_lem V c = norm_le_lem V a ∧ tensor_liouville_eq_lem D V c = tensor_liouville_eq_lem D V a := by
  have h1 : ∀ i, V (c i) = V (a (σ i)) := fun i => by rw [hc, map_mul, hu, one_mul]
  have h2 : ∀ i j, V (mvpoly_poly_coeff_ne_zero_lem D c i j) = V (mvpoly_poly_coeff_ne_zero_lem D a (σ i) (σ j)) := fun i j => by
    have e : mvpoly_poly_coeff_ne_zero_lem D c i j = u i * u j * mvpoly_poly_coeff_ne_zero_lem D a (σ i) (σ j) := by
      simp only [mvpoly_poly_coeff_ne_zero_lem, hc, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]
      ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hn : norm_le_lem V c = norm_le_lem V a := by
    unfold norm_le_lem
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (h1 i).le.trans
        (Finset.le_sup (f := fun i => V (a i)) (Finset.mem_univ (σ i)))
    · refine Finset.sup_le fun i _ => ?_
      have := h1 (τ i)
      rw [hστ] at this
      exact this.symm.le.trans (Finset.le_sup (f := fun i => V (c i)) (Finset.mem_univ (τ i)))
  refine ⟨h1, hn, ?_⟩
  unfold tensor_liouville_eq_lem
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (h2 q.1 q.2).le.trans
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => V (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2)))
  · refine Finset.sup_le fun q _ => ?_
    have := h2 (τ q.1) (τ q.2)
    rw [hστ, hστ] at this
    exact this.symm.le.trans
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => V (mvpoly_poly_coeff_ne_zero_lem D c q.1 q.2))
        (Finset.mem_univ (τ q.1, τ q.2)))

theorem artin_galois_eq_lem_10610 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ σ τ : Fin 4 → Fin 4, ∃ u : Fin 4 → F, (∀ i, σ (τ i) = i) ∧
      (∀ i, complex_analytic_eq_lem_4 a ζ q i = u i * a (σ i)) ∧ (∀ i, u i = 1 ∨ u i = ζ) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · refine ⟨id, id, fun _ => 1, fun i => rfl, fun i => ?_, fun i => Or.inl rfl⟩
    simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
  · refine ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
  · refine ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
  · refine ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]
  · refine ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], ?_, ?_, ?_⟩ <;>
      intro i <;> fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
  · refine ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], ?_, ?_, ?_⟩ <;>
      intro i <;> fin_cases i <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]

theorem artin_galois_le_lem_1364 (E Q N t tensor_liouville_eq_lem P : Γ) (hN : 0 < N) (ht : 0 < t)
    (hP : P = E * N ^ 8 * (N * (t * N))) (hPl : P ≤ tensor_liouville_eq_lem * N ^ 2) (hQ : Q ≤ (t * N) ^ 4 * N ^ 12) :
    E ^ 2 * Q ≤ (t * tensor_liouville_eq_lem) ^ 2 := by
  have hpos : 0 < (t * N ^ 10) ^ 2 := pow_pos (mul_pos ht (pow_pos hN 10)) 2
  rw [← mul_le_mul_iff_left₀ hpos]
  calc E ^ 2 * Q * (t * N ^ 10) ^ 2 = P ^ 2 * Q := by
        rw [hP]
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ (tensor_liouville_eq_lem * N ^ 2) ^ 2 * ((t * N) ^ 4 * N ^ 12) :=
        mul_le_mul' (pow_le_pow_left₀ zero_le hPl 2) hQ
    _ = (t * tensor_liouville_eq_lem) ^ 2 * (t * N ^ 10) ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl

theorem artin_galois_le_lem_310 (p r s m N : Γ) (hp : p ≤ N ^ 4) (hr : r ≤ N ^ 4) (hs : s ≤ N ^ 4)
    (h : p ≤ m ^ 4 ∨ r ≤ m ^ 4 ∨ s ≤ m ^ 4) :
    p ^ 2 * r * s ≤ m ^ 4 * N ^ 12 ∧ p * r ^ 2 * s ≤ m ^ 4 * N ^ 12 := by
  rcases h with h | h | h
  · constructor
    · calc p ^ 2 * r * s ≤ m ^ 4 * N ^ 4 * N ^ 4 * N ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' h hp) hr) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ m ^ 4 * (N ^ 4 * N ^ 4) * N ^ 4 :=
            mul_le_mul' (mul_le_mul' h (by rw [pow_two]; exact mul_le_mul' hr hr)) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · constructor
    · calc p ^ 2 * r * s ≤ N ^ 4 * N ^ 4 * m ^ 4 * N ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' hp hp) h) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ N ^ 4 * (m ^ 4 * N ^ 4) * N ^ 4 :=
            mul_le_mul' (mul_le_mul' hp (by rw [pow_two]; exact mul_le_mul' h hr)) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · constructor
    · calc p ^ 2 * r * s ≤ N ^ 4 * N ^ 4 * N ^ 4 * m ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' hp hp) hr) h
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ N ^ 4 * (N ^ 4 * N ^ 4) * m ^ 4 :=
            mul_le_mul' (mul_le_mul' hp (by rw [pow_two]; exact mul_le_mul' hr hr)) h
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem artin_galois_le_lem_2606 {F : Type} [Field F] (V : Valuation F Γ) (x y : F) (m : Γ)
    (hx : V x ≤ m) (hy : V y ≤ m) : V (x ^ 4 - y ^ 4) ≤ m ^ 4 :=
  Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4)
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4)

theorem artin_galois_le_lem_926 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (d : S.Dir) (x y s t : F) (m : Γ)
    (he : x ^ 8 - y ^ 8 = s ^ 8 - t ^ 8) (hs : S.w d s ≤ m) (ht : S.w d t ≤ m)
    (h2 : S.polynomial_rings_lt_lem_158 (2 * y ^ 4) < S.polynomial_rings_lt_lem_158 (x ^ 4 - y ^ 4)) : S.w d (x ^ 4 - y ^ 4) ≤ m ^ 4 := by
  have hf : x ^ 8 - y ^ 8 = (x ^ 4 - y ^ 4) * (x ^ 4 - y ^ 4 + 2 * y ^ 4) := by ring
  have matrix_linear_le_lem_250 : S.w d (x ^ 4 - y ^ 4 + 2 * y ^ 4) = S.w d (x ^ 4 - y ^ 4) :=
    Valuation.map_add_eq_of_lt_left _ (artin_galois_lt_lem_454 S h2 d)
  have hb : S.w d (s ^ 8 - t ^ 8) ≤ m ^ 8 :=
    Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hs 8)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le ht 8)
  rw [← he, hf, map_mul, matrix_linear_le_lem_250, ← pow_two] at hb
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [← pow_mul]; exact hb)

theorem artin_galois_le_lem_3728 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (d : S.Dir) (x y s t : F) (m : Γ)
    (he : x ^ 8 + y ^ 8 = s ^ 8 + t ^ 8) (hs : S.w d s ≤ m) (ht : S.w d t ≤ m)
    (h2 : S.polynomial_rings_lt_lem_158 (2 * x ^ 4 * y ^ 4) < S.polynomial_rings_lt_lem_158 ((x ^ 4 - y ^ 4) ^ 2)) :
    S.w d (x ^ 4 - y ^ 4) ≤ m ^ 4 := by
  have hf : s ^ 8 + t ^ 8 = (x ^ 4 - y ^ 4) ^ 2 + 2 * x ^ 4 * y ^ 4 := by rw [← he]; ring
  have matrix_linear_le_lem_250 : S.w d ((x ^ 4 - y ^ 4) ^ 2 + 2 * x ^ 4 * y ^ 4) = S.w d ((x ^ 4 - y ^ 4) ^ 2) :=
    Valuation.map_add_eq_of_lt_left _ (artin_galois_lt_lem_454 S h2 d)
  have hb : S.w d (s ^ 8 + t ^ 8) ≤ m ^ 8 :=
    Valuation.map_add_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hs 8)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le ht 8)
  rw [hf, matrix_linear_le_lem_250, map_pow] at hb
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [← pow_mul]; exact hb)

theorem artin_galois_prop_lem_1936 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (hs : CoreArithmeticOneNs D a)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4) (d : S.Dir) (i j : Fin 4) (hij : i ≠ j) (m : Γ)
    (hi : S.w d (a i) ≤ m) (hj : S.w d (a j) ≤ m) :
    S.w d ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤
        m ^ 4 * norm_le_lem (S.w d) a ^ 12 ∧
      S.w d ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
        m ^ 4 * norm_le_lem (S.w d) a ^ 12 := by
  have hle : ∀ k, S.w d (a k) ≤ norm_le_lem (S.w d) a := fun k =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)
  have h_le_hyp_10054 : ∀ k, S.polynomial_rings_lt_lem_158 (a k) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a := fun k =>
    Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (a k)) (Finset.mem_univ k)
  have val_fld_4070 : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hs.ne 0))) (h_le_hyp_10054 0)
  have h2 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by simpa using S.small
  have det_eq_lem_132 : ∀ y x : F, S.polynomial_rings_lt_lem_158 y ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 x = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 →
      S.polynomial_rings_lt_lem_158 (2 * y ^ 4) < S.polynomial_rings_lt_lem_158 x := by
    intro y x hy hx
    rw [hx, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hy 4))
      (mul_lt_of_lt_one_left (pow_pos val_fld_4070 4) h2)
  have h_le_hyp_13608 : ∀ x y : F, S.polynomial_rings_lt_lem_158 x ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 y ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (x ^ 4 - y ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 →
      S.polynomial_rings_lt_lem_158 (2 * x ^ 4 * y ^ 4) < S.polynomial_rings_lt_lem_158 ((x ^ 4 - y ^ 4) ^ 2) := by
    intro x y hx hy hΔ
    rw [map_pow, hΔ, map_mul, map_mul, map_pow, map_pow, mul_assoc, pow_two]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left₀ zero_le hx 4)
      (pow_le_pow_left₀ zero_le hy 4)))
      (mul_lt_of_lt_one_left (mul_pos (pow_pos val_fld_4070 4) (pow_pos val_fld_4070 4)) h2)
  have h_eq_hyp_6922 : a 0 ^ 8 - a 1 ^ 8 = a 2 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have h_step_hyp_17738 : a 0 ^ 8 - a 2 ^ 8 = a 1 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have h_eq_hyp_8098 : a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 := hs.eq.symm
  have key : S.w d (a 0 ^ 4 - a 1 ^ 4) ≤ m ^ 4 ∨ S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ m ^ 4 ∨
      S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ m ^ 4 := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Or.inl (artin_galois_le_lem_2606 _ _ _ m hi hj)
    · exact Or.inr (Or.inl (artin_galois_le_lem_2606 _ _ _ m hi hj))
    · exact Or.inr (Or.inr (artin_galois_le_lem_3728 S d _ _ _ _ m h_eq_hyp_8098 hi hj
        (h_le_hyp_13608 _ _ (h_le_hyp_10054 1) (h_le_hyp_10054 2) h1.2.2)))
    · exact Or.inl (artin_galois_le_lem_2606 _ _ _ m hj hi)
    · exact absurd rfl hij
    · exact Or.inr (Or.inr (artin_galois_le_lem_2606 _ _ _ m hi hj))
    · exact Or.inr (Or.inl (artin_galois_le_lem_926 S d _ _ _ _ m h_step_hyp_17738 hi hj
        (det_eq_lem_132 _ _ (h_le_hyp_10054 2) h1.2.1)))
    · exact Or.inr (Or.inl (artin_galois_le_lem_2606 _ _ _ m hj hi))
    · exact Or.inr (Or.inr (artin_galois_le_lem_2606 _ _ _ m hj hi))
    · exact absurd rfl hij
    · exact Or.inl (artin_galois_le_lem_926 S d _ _ _ _ m h_eq_hyp_6922 hi hj (det_eq_lem_132 _ _ (h_le_hyp_10054 1) h1.1))
    · exact Or.inr (Or.inr (artin_galois_le_lem_3728 S d _ _ _ _ m h_eq_hyp_8098 hj hi
        (h_le_hyp_13608 _ _ (h_le_hyp_10054 1) (h_le_hyp_10054 2) h1.2.2)))
    · exact Or.inr (Or.inl (artin_galois_le_lem_926 S d _ _ _ _ m h_step_hyp_17738 hj hi
        (det_eq_lem_132 _ _ (h_le_hyp_10054 2) h1.2.1)))
    · exact Or.inl (artin_galois_le_lem_926 S d _ _ _ _ m h_eq_hyp_6922 hj hi (det_eq_lem_132 _ _ (h_le_hyp_10054 1) h1.1))
    · exact absurd rfl hij
  have := artin_galois_le_lem_310 _ _ _ m _ (artin_galois_le_lem_2606 _ _ _ _ (hle 0) (hle 1))
    (artin_galois_le_lem_2606 _ _ _ _ (hle 0) (hle 2)) (artin_galois_le_lem_2606 _ _ _ _ (hle 1) (hle 2))
    key
  simp only [map_mul, map_pow]
  exact this

theorem artin_galois_prop_lem_2066 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a c : Fin 4 → F) (X : Γ) (hs : CoreArithmeticOneNs D a)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir) (i j : Fin 4) (hij : i ≠ j)
    (hc0 : S.w d (c 0) = S.w d (a i)) (hc1 : S.w d (c 1) = S.w d (a j))
    (hnA : norm_le_lem (S.w d) c = norm_le_lem (S.w d) a) (hep : tensor_liouville_eq_lem D (S.w d) c = tensor_liouville_eq_lem D (S.w d) a)
    (hem : IsCoreArithmeticEqPred (S.w d) c < 1) (hR : ¬ CombinatoricsGraphNs72 D (S.w d) (S.δ d) c)
    (hxi : max (suppCoeffSumDef_2 D (S.w d) c * tensor_liouville_eq_lem D (S.w d) a) (mvpolyPolySumDef_62 D (S.w d) (S.δ d) c 2 ^ 2) ^ 2 ≤ X ^ 2)
    (hdiag : ∀ m, S.w d (a i) ≤ m → S.w d (a j) ≤ m →
      S.w d ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤
          m ^ 4 * norm_le_lem (S.w d) a ^ 12 ∧
        S.w d ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
          m ^ 4 * norm_le_lem (S.w d) a ^ 12) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hle : ∀ k, S.w d (a k) ≤ norm_le_lem (S.w d) a := fun k =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)
  have h_le_hyp_10054 : ∀ k, S.polynomial_rings_lt_lem_158 (a k) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a := fun k =>
    Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (a k)) (Finset.mem_univ k)
  have hpos : ∀ k, 0 < S.w d (a k) := fun k =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hs.ne k))
  have val_fld_4070 : 0 < norm_le_lem (S.w d) a := lt_of_lt_of_le (hpos 0) (hle 0)
  have h_step_hyp_3646 : IsCoreArithmeticEqPred (S.w d) c = max (S.w d (a i)) (S.w d (a j)) / norm_le_lem (S.w d) a := by
    rw [IsCoreArithmeticEqPred, hc0, hc1, hnA]
  have hmN : max (S.w d (a i)) (S.w d (a j)) < norm_le_lem (S.w d) a := by
    rw [h_step_hyp_3646] at hem
    exact (div_lt_one₀ val_fld_4070).mp hem
  have hX1 : max (suppCoeffSumDef_2 D (S.w d) c * tensor_liouville_eq_lem D (S.w d) a) (mvpolyPolySumDef_62 D (S.w d) (S.δ d) c 2 ^ 2) ≤ X :=
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le hxi
  have hXe : (IsCoreArithmeticEqPred (S.w d) c * tensor_liouville_eq_lem D (S.w d) a) ^ 2 ≤ X := by
    rw [CombinatoricsGraphNs72, if_pos hem, hep] at hR
    by_cases hp : suppCoeffSumDef_2 D (S.w d) c < IsCoreArithmeticEqPred (S.w d) c * tensor_liouville_eq_lem D (S.w d) a
    · have hq : IsCoreArithmeticEqPred (S.w d) c * tensor_liouville_eq_lem D (S.w d) a ≤ mvpolyPolySumDef_62 D (S.w d) (S.δ d) c 2 :=
        not_lt.mp fun h => hR ⟨hp, h⟩
      exact (pow_le_pow_left₀ zero_le hq 2).trans ((le_max_right _ _).trans hX1)
    · refine le_trans ?_ ((le_max_left _ _).trans hX1)
      rw [pow_two]
      exact mul_le_mul' (not_lt.mp hp) (mul_le_of_le_one_left zero_le hem.le)
  obtain ⟨i', h_step_hyp_34232, h_step_hyp_21912⟩ : ∃ i', S.w d (a i') = max (S.w d (a i)) (S.w d (a j)) ∧
      (i' = i ∨ i' = j) := by
    rcases le_total (S.w d (a i)) (S.w d (a j)) with h | h
    · exact ⟨j, (max_eq_right h).symm, Or.inr rfl⟩
    · exact ⟨i, (max_eq_left h).symm, Or.inl rfl⟩
  have hi'0 : S.polynomial_rings_lt_lem_158 (a i') = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
    obtain ⟨l', h_step_hyp_59914, hl'⟩ : ∃ l', (l' = i ∨ l' = j) ∧ S.polynomial_rings_lt_lem_158 (a l') = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
      rcases le_total (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) with h | h
      · exact ⟨j, Or.inr rfl, (max_eq_right h).symm.trans (h_step_hyp_18170 i j hij)⟩
      · exact ⟨i, Or.inl rfl, (max_eq_left h).symm.trans (h_step_hyp_18170 i j hij)⟩
    have hd' : S.w d (a l') ≤ S.w d (a i') := by
      rw [h_step_hyp_34232]
      rcases h_step_hyp_59914 with h | h <;> rw [h]
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact (artin_galois_eq_lem_8238 S d ((h_le_hyp_10054 i').trans hl'.symm.le) hd').trans hl'
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun k => S.w d (a k)
  have h_le_hyp_13218 : S.w d (a k) = norm_le_lem (S.w d) a := hk.symm
  have core_arithmetic_exists_lem_758 : S.polynomial_rings_lt_lem_158 (a k) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun k => S.polynomial_rings_lt_lem_158 (a k)
    exact (artin_galois_eq_lem_8238 S d ((h_le_hyp_10054 k).trans hl.le)
      ((hle l).trans h_le_hyp_13218.symm.le)).trans hl.symm
  have hki : k ≠ i' := by
    intro h
    rw [h, h_step_hyp_34232] at h_le_hyp_13218
    rw [h_le_hyp_13218] at hmN
    exact lt_irrefl _ hmN
  obtain ⟨h_le_hyp_14442, hdiff⟩ := he.2 k i' hki core_arithmetic_exists_lem_758 hi'0
  have h_step_hyp_63356 : S.polynomial_rings_lt_lem_158 (e * (a k ^ 8 + a i' ^ 8)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
    rw [map_mul, h_le_hyp_14442, he.1]
  have h0 : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a k i' / (a k * a i') - e * (a k ^ 8 + a i' ^ 8)) <
      S.polynomial_rings_lt_lem_158 (e * (a k ^ 8 + a i' ^ 8)) := by
    rw [h_step_hyp_63356]
    exact hdiff
  have h_step_hyp_53082 := Valuation.map_eq_of_sub_lt _ (artin_galois_lt_lem_454 S h0 d)
  have hsum : S.w d (a k ^ 8 + a i' ^ 8) = norm_le_lem (S.w d) a ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_left, map_pow, h_le_hyp_13218]
    rw [map_pow, map_pow, h_le_hyp_13218, h_step_hyp_34232]
    exact pow_lt_pow_left₀ hmN zero_le (by norm_num)
  have h_eq_hyp_1834 : IsCoreArithmeticEqPred (S.w d) c * norm_le_lem (S.w d) a = S.w d (a i') := by
    rw [h_step_hyp_3646, div_mul_cancel₀ _ val_fld_4070.ne', h_step_hyp_34232]
  have matrix_linear_exists_lem_1318 : 0 < IsCoreArithmeticEqPred (S.w d) c := by
    refine zero_lt_iff.mpr fun h0 => ?_
    rw [h0, zero_mul] at h_eq_hyp_1834
    exact (hpos i').ne' h_eq_hyp_1834.symm
  have hP : S.w d (mvpoly_poly_coeff_ne_zero_lem D a k i') = S.w d e * norm_le_lem (S.w d) a ^ 8 *
      (norm_le_lem (S.w d) a * (IsCoreArithmeticEqPred (S.w d) c * norm_le_lem (S.w d) a)) := by
    rw [Valuation.map_div, map_mul, map_mul, hsum, h_le_hyp_13218, ← h_eq_hyp_1834] at h_step_hyp_53082
    exact (div_eq_iff (mul_pos val_fld_4070 (mul_pos matrix_linear_exists_lem_1318 val_fld_4070)).ne').mp h_step_hyp_53082
  have matrix_linear_eq_lem_8968 : S.w d (mvpoly_poly_coeff_ne_zero_lem D a k i') ≤ tensor_liouville_eq_lem D (S.w d) a * norm_le_lem (S.w d) a ^ 2 := by
    unfold tensor_liouville_eq_lem
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 val_fld_4070.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (k, i'))
  have hQ := hdiag (S.w d (a i')) (by rw [h_step_hyp_34232]; exact le_max_left _ _)
    (by rw [h_step_hyp_34232]; exact le_max_right _ _)
  rw [← h_eq_hyp_1834] at hQ
  have e1 : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) =
      e ^ 2 * ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by ring
  have e2 : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4) =
      e ^ 2 * ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) := by ring
  rw [e1, e2]
  constructor
  · rw [map_mul, map_pow]
    exact (artin_galois_le_lem_1364 _ _ _ _ _ _ val_fld_4070 matrix_linear_exists_lem_1318 hP matrix_linear_eq_lem_8968 hQ.1).trans hXe
  · rw [map_mul, map_pow]
    exact (artin_galois_le_lem_1364 _ _ _ _ _ _ val_fld_4070 matrix_linear_exists_lem_1318 hP matrix_linear_eq_lem_8968 hQ.2).trans hXe

theorem artin_galois_prop_lem_2584 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X)
    (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) (hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (h_eq_hyp_2426 : ∀ k, derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir) (hd : ¬ ∃ q, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (hd' : ∃ q, IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hxi : IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ X ^ 2 := ht.1.2.2.2 d
  unfold IsCoreArithmeticExistsPred278 at hxi
  rw [dif_neg hd, dif_pos hd'] at hxi
  obtain ⟨σ, τ, u, hστ, hc, hu⟩ := artin_galois_eq_lem_10610 a (algebraMap K F z) hd'.choose
  have hu1 : ∀ i, S.w d (u i) = 1 := fun i => by
    rcases hu i with h | h <;> rw [h]
    · exact map_one _
    · exact artin_galois_eq_lem_2060 _ z hz
  have hD : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h <;> rw [h]
    · exact D.map_one_eq_zero
    · exact D.map_algebraMap z
  obtain ⟨h_exp_le_hyp_16, hnA, hep⟩ := artin_galois_eq_lem_2004 D (S.w d) a _ u σ τ hστ hc hu1 hD
  have hinj : Function.Injective σ :=
    Finite.injective_iff_surjective.mpr fun i => ⟨τ i, hστ i⟩
  have matrix_linear_le_lem_662 : σ 0 ≠ σ 1 := hinj.ne (by decide)
  exact artin_galois_prop_lem_2066 D S a _ X hs h_step_hyp_18170 e he d (σ 0) (σ 1) matrix_linear_le_lem_662 (h_exp_le_hyp_16 0) (h_exp_le_hyp_16 1) hnA hep
    hd'.choose_spec (fun h => hd ⟨_, h⟩) hxi
    (fun m hi hj => artin_galois_prop_lem_1936 S a hs h1 d (σ 0) (σ 1) matrix_linear_le_lem_662 m hi hj)

theorem artin_galois_lt_lem_218 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (g h : F) (hgh : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hgh
  have h_nat_deg_le_hyp_12 : S.w d h ≠ 0 := by simpa using hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr h_nat_deg_le_hyp_12
  have hg0 : S.polynomial_rings_lt_lem_158 g ≠ 0 := by simpa using hg
  have infPlaceFinPlaceDiscrDef : S.polynomial_rings_lt_lem_158 h ≠ 0 := by simpa using hh
  have hgd : S.w d g ≠ 0 := by simpa using hg
  have h_eq_hyp_3692 : ∀ {γ γ' : Γ}, γ ≠ 0 → γ' ≠ 0 →
      (γ < γ' ↔ matrixLinearDef_900 γ < matrixLinearDef_900 γ' ∨ matrixLinearDef_900 γ = matrixLinearDef_900 γ' ∧ IsPolynomialRingsIffPred48 γ' < IsPolynomialRingsIffPred48 γ) := by
    intro γ γ' h1 h2
    have e : γ < γ' ↔ toLex (matrixLinearDef_900 γ, -IsPolynomialRingsIffPred48 γ) < toLex (matrixLinearDef_900 γ', -IsPolynomialRingsIffPred48 γ') := by
      conv_lhs => rw [coeff_eq_lem_156 h1, coeff_eq_lem_156 h2]
      rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
    rw [e, Prod.Lex.toLex_lt_toLex]
    simp only [neg_lt_neg_iff]
  have hl : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g) < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 h) := by
    rcases (h_eq_hyp_3692 hg0 infPlaceFinPlaceDiscrDef).mp hgh with h1 | ⟨-, h2⟩
    · exact h1
    · rw [S.prop_fld_810, S.prop_fld_810] at h2
      exact absurd h2 (lt_irrefl _)
  exact (h_eq_hyp_3692 hgd h_nat_deg_le_hyp_12).mpr (Or.inl (by rw [S.size, S.size]; exact hl))

theorem artin_galois_le_lem_3044 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ IsCoreArithmeticEqPred w c < 1) (k : Fin 4) : w (c k) ≤ max (w (c 0)) (w (c 1)) := by
  have hk : w (c k) ≤ norm_le_lem w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ k)
  refine le_trans hk ?_
  by_cases hN : norm_le_lem w c = 0
  · rw [hN]
    exact zero_le'
  simp only [IsCoreArithmeticEqPred, not_lt] at h
  rwa [le_div_iff₀ (zero_lt_iff.mpr hN), one_mul] at h

theorem artin_galois_eq_lem_1094 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (i j : Fin 4) (h0 : w (a 0) ≤ max (w (a i)) (w (a j)))
    (h1 : w (a 1) ≤ max (w (a i)) (w (a j))) (h2 : w (a 2) ≤ max (w (a i)) (w (a j)))
    (h3 : w (a 3) ≤ max (w (a i)) (w (a j))) :
    w (a i) = norm_le_lem w a ∨ w (a j) = norm_le_lem w a := by
  have hm : max (w (a i)) (w (a j)) = norm_le_lem w a := by
    apply le_antisymm
    · exact max_le (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i))
        (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j))
    · refine Finset.sup_le fun k _ => ?_
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
      · exact h3
  rcases max_choice (w (a i)) (w (a j)) with h | h <;> rw [h] at hm
  · exact Or.inl hm
  · exact Or.inr hm

theorem artin_galois_prop_lem_2470 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (e : F) (i j : Fin 4) (B y : F)
    (hN : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0) (hB : S.polynomial_rings_lt_lem_158 B = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4) (hy : S.polynomial_rings_lt_lem_158 y ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8)
    (hby : a i ^ 8 + a j ^ 8 - B ^ 2 = 2 * y) (he0 : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (hl : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir) (hai : a i ≠ 0) (hi : S.w d (a i) = norm_le_lem (S.w d) a)
    (hj : S.w d (a j) = norm_le_lem (S.w d) a) :
    S.w d e * S.w d B ^ 2 ≤ tensor_liouville_eq_lem D (S.w d) a := by
  have h2 : S.polynomial_rings_lt_lem_158 2 < 1 := by simpa using S.small
  have h_le_hyp_6158 : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_nat_deg_eq_hyp_30 : S.polynomial_rings_lt_lem_158 (B ^ 2) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := by
    rw [Valuation.map_pow, hB, ← pow_mul]
  have artin_galois_eq_lem_3756 : S.polynomial_rings_lt_lem_158 (2 * y) < S.polynomial_rings_lt_lem_158 (B ^ 2) := by
    rw [h_nat_deg_eq_hyp_30, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_of_lt_one_left h_le_hyp_6158 h2)
  have hs : a i ^ 8 + a j ^ 8 = B ^ 2 + 2 * y := by rw [← hby]; ring
  have hs0 : S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := by
    rw [hs, Valuation.map_add_eq_of_lt_left _ artin_galois_eq_lem_3756, h_nat_deg_eq_hyp_30]
  have artin_galois_eq_lem_3870 : S.w d (a i ^ 8 + a j ^ 8) = S.w d B ^ 2 := by
    rw [hs, Valuation.map_add_eq_of_lt_left _ (artin_galois_lt_lem_218 S _ _ artin_galois_eq_lem_3756 d), Valuation.map_pow]
  have core_arithmetic_eq_lem_4516 : S.polynomial_rings_lt_lem_158 (e * (a i ^ 8 + a j ^ 8)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
    rw [Valuation.map_mul, hs0, he0]
  have hl' : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) <
      S.polynomial_rings_lt_lem_158 (e * (a i ^ 8 + a j ^ 8)) := by
    rw [core_arithmetic_eq_lem_4516]
    exact hl
  have h_diff_hyp_84 : S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) = S.w d e * S.w d B ^ 2 := by
    have eq : mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) = e * (a i ^ 8 + a j ^ 8) +
        (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) := by ring
    rw [eq, Valuation.map_add_eq_of_lt_left _ (artin_galois_lt_lem_218 S _ _ hl' d),
      Valuation.map_mul, artin_galois_eq_lem_3870]
  rw [← h_diff_hyp_84]
  have h_tot_deg_le_hyp_6 : norm_le_lem (S.w d) a ≠ 0 := by
    rw [← hi]
    simpa using hai
  have hp : S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j) ≤ tensor_liouville_eq_lem D (S.w d) a * norm_le_lem (S.w d) a ^ 2 := by
    unfold tensor_liouville_eq_lem
    rw [div_mul_cancel₀ _ (pow_ne_zero _ h_tot_deg_le_hyp_6)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
      (Finset.mem_univ (i, j))
  rw [map_div₀, Valuation.map_mul, hi, hj, ← sq]
  calc S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j) / norm_le_lem (S.w d) a ^ 2
      ≤ tensor_liouville_eq_lem D (S.w d) a * norm_le_lem (S.w d) a ^ 2 / norm_le_lem (S.w d) a ^ 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' hp le_rfl
    _ = tensor_liouville_eq_lem D (S.w d) a := mul_div_cancel_right₀ _ (pow_ne_zero _ h_tot_deg_le_hyp_6)

theorem artin_galois_le_lem_3140 {F : Type} [Field F] (w : Valuation F Γ) (e P R Q : F) (T X : Γ)
    (hP : w e * w P ^ 2 ≤ T) (hR : w e * w R ^ 2 ≤ T) (hQ : w e * w Q ^ 2 ≤ T)
    (hT : T ^ 4 ≤ X ^ 2) :
    w (e ^ 2 * P ^ 2 * R * Q) ≤ X ∧ w (e ^ 2 * P * R ^ 2 * Q) ≤ X := by
  have val_fld_1524 : T ^ 2 * T * T = T ^ 4 := by rw [← pow_succ, ← pow_succ]
  constructor
  · apply le_of_pow_le_pow_left₀ two_ne_zero zero_le'
    have e1 : w (e ^ 2 * P ^ 2 * R * Q) ^ 2 =
        (w e * w P ^ 2) ^ 2 * (w e * w R ^ 2) * (w e * w Q ^ 2) := by
      simp only [map_mul, sq]
      ac_rfl
    rw [e1]
    exact le_trans (val_fld_1524 ▸ mul_le_mul' (mul_le_mul' (pow_le_pow_left' hP 2) hR) hQ) hT
  · apply le_of_pow_le_pow_left₀ two_ne_zero zero_le'
    have e1 : w (e ^ 2 * P * R ^ 2 * Q) ^ 2 =
        (w e * w R ^ 2) ^ 2 * (w e * w P ^ 2) * (w e * w Q ^ 2) := by
      simp only [map_mul, sq]
      ac_rfl
    rw [e1]
    exact le_trans (val_fld_1524 ▸ mul_le_mul' (mul_le_mul' (pow_le_pow_left' hR 2) hP) hQ) hT

theorem artin_galois_prop_lem_962 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X)
    (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) (hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (h_eq_hyp_2426 : ∀ k, derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir) (hd : ¬ ∃ q, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q))
    (hd' : ¬ ∃ q, IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    have h0 : S.polynomial_rings_lt_lem_158 (a 0) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a :=
      Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (a i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) h0)
  have hT : tensor_liouville_eq_lem D (S.w d) a ^ 4 ≤ X ^ 2 := by
    have h := ht.1.2.2.2 d
    unfold IsCoreArithmeticExistsPred278 at h
    rw [dif_neg hd, dif_neg hd'] at h
    exact le_trans (pow_le_pow_left' (le_max_left _ _) 4) h
  have matrix_linear_eq_lem_13028 : S.w d (algebraMap K F z) = 1 := by
    have h_dvd_hyp_98 : S.w d (algebraMap K F z) ^ 8 = 1 := by
      rw [← Valuation.map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg,
        Valuation.map_one]
    rcases lt_trichotomy (S.w d (algebraMap K F z)) 1 with h | h | h
    · exact absurd h_dvd_hyp_98 (ne_of_lt ((pow_lt_one_iff (by norm_num)).mpr h))
    · exact h
    · exact absurd h_dvd_hyp_98 (ne_of_gt ((one_lt_pow_iff (by norm_num)).mpr h))
  have hc : ∀ q k, S.w d (complex_analytic_eq_lem_4 a (algebraMap K F z) q k) ≤
      max (S.w d (complex_analytic_eq_lem_4 a (algebraMap K F z) q 0)) (S.w d (complex_analytic_eq_lem_4 a (algebraMap K F z) q 1)) :=
    fun q k => artin_galois_le_lem_3044 (S.w d) _ (fun h => hd' ⟨q, h⟩) k
  have witt_subspace_lt_lem_56 := artin_galois_eq_lem_1094 (S.w d) a 0 1
    (le_max_left _ _)
    (le_max_right _ _)
    (by simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, matrix_linear_eq_lem_13028] using hc (0, false) 2)
    (by simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, matrix_linear_eq_lem_13028] using hc (0, false) 3)
  have h_le_hyp_14884 := artin_galois_eq_lem_1094 (S.w d) a 2 3
    (by simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, matrix_linear_eq_lem_13028] using hc (0, true) 2)
    (by simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, matrix_linear_eq_lem_13028] using hc (0, true) 3)
    (le_max_left _ _)
    (le_max_right _ _)
  have h_le_hyp_4778 := artin_galois_eq_lem_1094 (S.w d) a 0 2
    (le_max_left _ _)
    (by simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, matrix_linear_eq_lem_13028] using hc (1, false) 2)
    (le_max_right _ _)
    (by simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, matrix_linear_eq_lem_13028] using hc (1, false) 3)
  have h_step_hyp_13354 := artin_galois_eq_lem_1094 (S.w d) a 1 3
    (by simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, matrix_linear_eq_lem_13028] using hc (1, true) 2)
    (le_max_left _ _)
    (by simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, matrix_linear_eq_lem_13028] using hc (1, true) 3)
    (le_max_right _ _)
  have core_arithmetic_eq_lem_1894 := artin_galois_eq_lem_1094 (S.w d) a 0 3
    (le_max_left _ _)
    (by simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, matrix_linear_eq_lem_13028] using hc (2, false) 3)
    (by simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, matrix_linear_eq_lem_13028] using hc (2, false) 2)
    (le_max_right _ _)
  have matrix_linear_iff_lem_1236 := artin_galois_eq_lem_1094 (S.w d) a 2 1
    (by simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, matrix_linear_eq_lem_13028] using hc (2, true) 2)
    (le_max_right _ _)
    (le_max_left _ _)
    (by simpa [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, matrix_linear_eq_lem_13028] using hc (2, true) 3)
  have hcd : ∀ i, S.w d (a i) = norm_le_lem (S.w d) a → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
    intro i hi
    by_contra h0
    obtain ⟨ideal_zmod_eventually_lem, -, hj0⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.polynomial_rings_lt_lem_158 (a k))
    have e0 : norm_le_lem S.polynomial_rings_lt_lem_158 a = S.polynomial_rings_lt_lem_158 (a ideal_zmod_eventually_lem) := hj0
    have hlt : S.polynomial_rings_lt_lem_158 (a i) < S.polynomial_rings_lt_lem_158 (a ideal_zmod_eventually_lem) := by
      rw [← e0]
      exact lt_of_le_of_ne (Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (a k)) (Finset.mem_univ i)) h0
    have h3 := artin_galois_lt_lem_218 S _ _ hlt d
    have h4 : S.w d (a ideal_zmod_eventually_lem) ≤ norm_le_lem (S.w d) a :=
      Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ ideal_zmod_eventually_lem)
    rw [hi] at h3
    exact lt_irrefl _ (lt_of_lt_of_le h3 h4)
  have key : ∀ i j, i ≠ j → ∀ B y : F, S.polynomial_rings_lt_lem_158 B = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 → S.polynomial_rings_lt_lem_158 y ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 →
      a i ^ 8 + a j ^ 8 - B ^ 2 = 2 * y → S.w d (a i) = norm_le_lem (S.w d) a →
      S.w d (a j) = norm_le_lem (S.w d) a → S.w d e * S.w d B ^ 2 ≤ tensor_liouville_eq_lem D (S.w d) a :=
    fun i j hij B y hB hy hby hi hj => artin_galois_prop_lem_2470 S a e i j B y hN hB hy hby he.1
      (he.2 i j hij (hcd i hi) (hcd j hj)).2 d (hs.ne i) hi hj
  have hle : ∀ i, S.polynomial_rings_lt_lem_158 (a i) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a := fun i =>
    Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (a k)) (Finset.mem_univ i)
  have h_step_hyp_42004 : ∀ i j, S.polynomial_rings_lt_lem_158 (a i ^ 4 * a j ^ 4) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := fun i j => by
    rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' (hle i) 4) (pow_le_pow_left' (hle j) 4)
  have val_fld_5732 : ∀ i, S.polynomial_rings_lt_lem_158 (a i ^ 8) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := fun i => by
    rw [Valuation.map_pow]
    exact pow_le_pow_left' (hle i) 8
  have h_step_hyp_46888 : S.polynomial_rings_lt_lem_158 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (val_fld_5732 1) (val_fld_5732 0)) (h_step_hyp_42004 0 2)
  have h_step_hyp_43192 : S.polynomial_rings_lt_lem_158 (a 2 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 1 ^ 4) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (val_fld_5732 2) (val_fld_5732 0)) (h_step_hyp_42004 0 1)
  have h_eq_hyp_1190 := key 0 1 (by decide) _ _ h1.1 (h_step_hyp_42004 0 1) (by ring)
  have h_step_hyp_49068 := key 0 2 (by decide) _ _ h1.2.1 (h_step_hyp_42004 0 2) (by ring)
  have h_ideal_eq_zero_hyp_2 := key 1 2 (by decide) _ _ h1.2.2 (h_step_hyp_42004 1 2) (by ring)
  have h_eq_hyp_420 := key 0 3 (by decide) _ _ h1.2.2 (h_step_hyp_42004 1 2) (by linear_combination hs.eq)
  have h_step_hyp_43398 := key 1 3 (by decide) _ _ h1.2.1 h_step_hyp_46888 (by linear_combination hs.eq)
  have h_step_hyp_35262 := key 2 3 (by decide) _ _ h1.1 h_step_hyp_43192 (by linear_combination hs.eq)
  have fin := artin_galois_le_lem_3140 (S.w d) e (a 0 ^ 4 - a 1 ^ 4) (a 0 ^ 4 - a 2 ^ 4)
    (a 1 ^ 4 - a 2 ^ 4) (tensor_liouville_eq_lem D (S.w d) a) X
  by_cases t0 : S.w d (a 0) = norm_le_lem (S.w d) a
  · by_cases t1 : S.w d (a 1) = norm_le_lem (S.w d) a
    · by_cases t2 : S.w d (a 2) = norm_le_lem (S.w d) a
      · exact fin (h_eq_hyp_1190 t0 t1) (h_step_hyp_49068 t0 t2) (h_ideal_eq_zero_hyp_2 t1 t2) hT
      · have matrix_linear_le_lem_2088 := h_le_hyp_14884.resolve_left t2
        exact fin (h_eq_hyp_1190 t0 t1) (h_step_hyp_43398 t1 matrix_linear_le_lem_2088) (h_eq_hyp_420 t0 matrix_linear_le_lem_2088) hT
    · have t2 := matrix_linear_iff_lem_1236.resolve_right t1
      have matrix_linear_le_lem_2088 := h_step_hyp_13354.resolve_left t1
      exact fin (h_step_hyp_35262 t2 matrix_linear_le_lem_2088) (h_step_hyp_49068 t0 t2) (h_eq_hyp_420 t0 matrix_linear_le_lem_2088) hT
  · have t1 := witt_subspace_lt_lem_56.resolve_left t0
    have t2 := h_le_hyp_4778.resolve_left t0
    have matrix_linear_le_lem_2088 := core_arithmetic_eq_lem_1894.resolve_left t0
    exact fin (h_step_hyp_35262 t2 matrix_linear_le_lem_2088) (h_step_hyp_43398 t1 matrix_linear_le_lem_2088) (h_ideal_eq_zero_hyp_2 t1 t2) hT

theorem artin_galois_lt_lem_574 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) {x y : F} (h : S.polynomial_rings_lt_lem_158 x < S.polynomial_rings_lt_lem_158 y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have hy0 : S.w d y ≠ 0 := by simpa using hy
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact zero_lt_iff.mpr hy0
  have hx0 : S.polynomial_rings_lt_lem_158 x ≠ 0 := by simpa using hx
  have h_ne_zero_hyp_98 : S.polynomial_rings_lt_lem_158 y ≠ 0 := by simpa using hy
  have hxd : S.w d x ≠ 0 := by simpa using hx
  have hl : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 x) < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 y) := by
    have e := h
    rw [coeff_eq_lem_156 hx0, coeff_eq_lem_156 h_ne_zero_hyp_98, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
      Prod.Lex.toLex_lt_toLex] at e
    rcases e with e | ⟨-, e⟩
    · simpa using e
    · simp [S.prop_fld_810] at e
  rw [coeff_eq_lem_156 hxd, coeff_eq_lem_156 hy0, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  left
  simpa [S.size] using hl

theorem artin_galois_eq_lem_3472 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) {x y : F} (h : S.polynomial_rings_lt_lem_158 (x - y) < S.polynomial_rings_lt_lem_158 y)
    (d : S.Dir) : S.w d x = S.w d y := by
  have e : x = (x - y) + y := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (artin_galois_lt_lem_574 S h d)]

theorem artin_galois_eq_lem_1060 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 p K F D) (c : K) (h : S.polynomial_rings_lt_lem_158 (algebraMap K F c) = 1)
    (d : S.Dir) : S.w d (algebraMap K F c) = 1 := by
  have hc : algebraMap K F c ≠ 0 := by
    intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
  refine prime_spectrum_fin_place_log_height_ne_zero_lem (by simpa using hc) one_ne_zero ?_ ?_
  · rw [S.size, h]
  · rw [S.const d c, ← h, S.prop_fld_810]

theorem artin_galois_prop_lem_2338 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X)
    (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (h_step_hyp_18170 : ∀ i j, i ≠ j → max (S.polynomial_rings_lt_lem_158 (a i)) (S.polynomial_rings_lt_lem_158 (a j)) = norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hX : X = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2) (hjm : matrix_linear_ne_zero_lem_760 D S.polynomial_rings_lt_lem_158 S.δ0 a ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (h_eq_hyp_2426 : ∀ k, derivDef_100 D S.polynomial_rings_lt_lem_158 S.δ0 (coreArithmeticDef_182 k a) ≤ S.polynomial_rings_lt_lem_158 2 * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2)
    (h1 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (e : F) (he : S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (hK : ∃ c : K, S.polynomial_rings_lt_lem_158 (algebraMap K F c) = 1 ∧ S.polynomial_rings_lt_lem_158 (algebraMap K F c - 1) = 1 ∧
      S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)
    (hG : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X) :
    ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      ∀ d, S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
  intro i j hij hi hj d
  obtain ⟨c, hc1, norm_le_lem_26, hR, hPc⟩ := hK
  have hai : ∀ k, S.polynomial_rings_lt_lem_158 (a k) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a := fun k =>
    Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (a i)) (Finset.mem_univ k)
  have hN : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    intro h0
    have h_step_hyp_49946 := hai 0
    rw [h0] at h_step_hyp_49946
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h_step_hyp_49946 zero_le))
  have h2 : S.polynomial_rings_lt_lem_158 (2 : F) < 1 := by simpa using S.small
  have val_fld_5996 : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_le_hyp_6158 : 0 < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h4 : ∀ k, S.polynomial_rings_lt_lem_158 (a k ^ 4) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 := fun k => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hai k) 4
  have h_dvd_hyp_98 : ∀ k l, S.polynomial_rings_lt_lem_158 (a k ^ 4 * a l ^ 4) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := fun k l =>
    calc S.polynomial_rings_lt_lem_158 (a k ^ 4 * a l ^ 4) = S.polynomial_rings_lt_lem_158 (a k ^ 4) * S.polynomial_rings_lt_lem_158 (a l ^ 4) := map_mul _ _ _
      _ ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 := mul_le_mul' (h4 k) (h4 l)
      _ = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := by rw [← pow_add]
  have h_le_hyp_1842 : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 := by
    have e : (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) ^ 2 = 2 * (a 1 ^ 4 * a 1 ^ 4 +
        a 2 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 1 ^ 4 + a 0 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 3 ^ 4 +
        a 1 ^ 4 * a 2 ^ 4 + a 1 ^ 4 * a 3 ^ 4 + a 2 ^ 4 * a 3 ^ 4) := by
      linear_combination hs.eq
    have hu : S.polynomial_rings_lt_lem_158 (a 1 ^ 4 * a 1 ^ 4 + a 2 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 1 ^ 4 +
        a 0 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 3 ^ 4 + a 1 ^ 4 * a 2 ^ 4 + a 1 ^ 4 * a 3 ^ 4 +
        a 2 ^ 4 * a 3 ^ 4) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := by
      repeat' apply Valuation.map_add_le
      all_goals exact h_dvd_hyp_98 _ _
    have hsq : S.polynomial_rings_lt_lem_158 (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) ^ 2 < (norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4) ^ 2 := by
      rw [← map_pow, e, map_mul, ← pow_mul]
      calc _ ≤ S.polynomial_rings_lt_lem_158 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := mul_le_mul' le_rfl hu
        _ < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := mul_lt_of_lt_one_left h_le_hyp_6158 h2
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ t, S.polynomial_rings_lt_lem_158 t ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 →
      S.polynomial_rings_lt_lem_158 (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * t) < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 := fun t ht =>
    lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h_le_hyp_1842 (by
      rw [map_mul]
      calc _ ≤ S.polynomial_rings_lt_lem_158 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 := mul_le_mul' le_rfl ht
        _ < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 := mul_lt_of_lt_one_left val_fld_5996 h2))
  have hwc := artin_galois_eq_lem_1060 S c hc1
  have hc' : S.polynomial_rings_lt_lem_158 (algebraMap K F (1 - c)) = 1 := by
    rw [map_sub, map_one, Valuation.map_sub_swap, norm_le_lem_26]
  have h_eq_hyp_4996 : ∀ d, S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.polynomial_rings_lt_lem_158 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
        S.polynomial_rings_lt_lem_158 (algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [map_mul, hc1, one_mul, hR]; exact hPc
    intro d
    rw [artin_galois_eq_lem_3472 S h d, map_mul, hwc, one_mul]
  have h_step_hyp_19510 : ∀ d, S.w d (a 1 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.polynomial_rings_lt_lem_158 ((a 1 ^ 4 - a 2 ^ 4) - algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4)) <
        S.polynomial_rings_lt_lem_158 (algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [map_mul, hc', one_mul, hR]
      have e : (a 1 ^ 4 - a 2 ^ 4) - algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4) =
          -((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by
        rw [map_sub, map_one]; ring
      rw [e, Valuation.map_neg]; exact hPc
    intro d
    rw [artin_galois_eq_lem_3472 S h d, map_mul, artin_galois_eq_lem_1060 S _ hc', one_mul]
  have h_ne_zero_hyp_410 : ∀ d, S.w d (a 0 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.polynomial_rings_lt_lem_158 ((a 0 ^ 4 - a 3 ^ 4) - (a 1 ^ 4 - a 2 ^ 4)) < S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) := by
      have e : (a 0 ^ 4 - a 3 ^ 4) - (a 1 ^ 4 - a 2 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 1 ^ 4 + a 3 ^ 4) := by ring
      rw [e, h1.2.2]; exact polynomial_rings_eq_of_mvpoly_poly_lem_560 _ (Valuation.map_add_le _ (h4 1) (h4 3))
    intro d; rw [artin_galois_eq_lem_3472 S h d, h_step_hyp_19510]
  have h13 : ∀ d, S.w d (a 1 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.polynomial_rings_lt_lem_158 ((a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) < S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) := by
      have e : (a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 0 ^ 4 + a 3 ^ 4) := by ring
      rw [e, hR]; exact polynomial_rings_eq_of_mvpoly_poly_lem_560 _ (Valuation.map_add_le _ (h4 0) (h4 3))
    intro d; rw [artin_galois_eq_lem_3472 S h d]
  have h23 : ∀ d, S.w d (a 2 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.polynomial_rings_lt_lem_158 ((a 2 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 1 ^ 4)) < S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) := by
      have e : (a 2 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 0 ^ 4 + a 3 ^ 4) := by ring
      rw [e, h1.1]; exact polynomial_rings_eq_of_mvpoly_poly_lem_560 _ (Valuation.map_add_le _ (h4 0) (h4 3))
    intro d; rw [artin_galois_eq_lem_3472 S h d, h_eq_hyp_4996]
  have hsym : ∀ k l d, S.w d (a k ^ 4 - a l ^ 4) = S.w d (a l ^ 4 - a k ^ 4) := by
    intro k l d; rw [← Valuation.map_neg, neg_sub]
  have hT : S.w d (a i ^ 4 - a j ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact h_eq_hyp_4996 d | exact rfl | exact h_step_hyp_19510 d | exact h_ne_zero_hyp_410 d | exact h13 d | exact h23 d
      | exact (hsym _ _ d).trans (h_eq_hyp_4996 d) | exact hsym _ _ d | exact (hsym _ _ d).trans (h_step_hyp_19510 d)
      | exact (hsym _ _ d).trans (h_ne_zero_hyp_410 d) | exact (hsym _ _ d).trans (h13 d)
      | exact (hsym _ _ d).trans (h23 d)
  obtain ⟨hy, happ⟩ := he.2 i j hij hi hj
  have hsq : S.w d ((a i ^ 4 - a j ^ 4) ^ 2) = S.w d (a i ^ 8 + a j ^ 8) := by
    have h : S.polynomial_rings_lt_lem_158 ((a i ^ 4 - a j ^ 4) ^ 2 - (a i ^ 8 + a j ^ 8)) < S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) := by
      have e : (a i ^ 4 - a j ^ 4) ^ 2 - (a i ^ 8 + a j ^ 8) = -(2 * (a i ^ 4 * a j ^ 4)) := by
        ring
      rw [e, Valuation.map_neg, map_mul, hy]
      calc _ ≤ S.polynomial_rings_lt_lem_158 2 * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := mul_le_mul' le_rfl (h_dvd_hyp_98 i j)
        _ < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 := mul_lt_of_lt_one_left h_le_hyp_6158 h2
    exact artin_galois_eq_lem_3472 S h d
  have hE : S.polynomial_rings_lt_lem_158 (e * (a i ^ 8 + a j ^ 8)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by rw [map_mul, hy, he.1]
  have hla : S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    rw [artin_galois_eq_lem_3472 S (by rw [hE]; exact happ) d, map_mul, ← hsq, map_pow, hT]
  have hG' := hG d
  simp only [map_mul, map_pow, h_eq_hyp_4996 d, h_step_hyp_19510 d] at hG'
  have key : (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 2 := by
    rw [← hX, ← hG']
    simp only [mul_pow, pow_succ, pow_zero, one_mul]
    ac_rfl
  rw [hla]
  exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_of_eq key)

end ArtinGaloisNs1156

theorem artin_galois_prop_lem_2614 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a) :
    (∃ c : K, S.polynomial_rings_lt_lem_158 (algebraMap K F c) = 1 ∧ S.polynomial_rings_lt_lem_158 (algebraMap K F c - 1) = 1 ∧
      S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4) ∧
    (∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → ∃ κ : K,
      S.polynomial_rings_lt_lem_158 (algebraMap K F κ) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧
      S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - algebraMap K F κ) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) := by
  have hN : norm_le_lem S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    have h0 : S.polynomial_rings_lt_lem_158 (a 0) ≤ norm_le_lem S.polynomial_rings_lt_lem_158 a :=
      Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (a i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) h0)
  obtain ⟨h_step_hyp_18170, hX, hjm, h_eq_hyp_2426⟩ := ArtinGaloisNs1156.artin_galois_prop_lem_1534 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO
  have key : (S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 1 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧ S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 (a 1 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4) ∧ ∃ e : F, S.polynomial_rings_lt_lem_158 e * norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧ ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a →
      S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a i ^ 8 + a j ^ 8) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 8 ∧
        S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by
    by_cases core_arithmetic_eq_lem_7230 : ∀ i, S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a
    · have h_step_hyp_55524 := ArtinGaloisNs1156.artin_galois_prop_lem_1238 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO h_step_hyp_18170 hX hjm h_eq_hyp_2426 core_arithmetic_eq_lem_7230
      have h_le_hyp_5428 := ArtinGaloisNs1156.artin_galois_prop_lem_1996 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO h_step_hyp_18170 hX hjm h_eq_hyp_2426 core_arithmetic_eq_lem_7230
      obtain ⟨hP, hR⟩ := ArtinGaloisNs1156.artin_galois_prop_lem_1290 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO h_step_hyp_18170 hX hjm h_eq_hyp_2426 core_arithmetic_eq_lem_7230 h_step_hyp_55524 h_le_hyp_5428
      have hQ := ArtinGaloisNs1156.artin_galois_prop_lem_1262 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO h_step_hyp_18170 hX hjm h_eq_hyp_2426 core_arithmetic_eq_lem_7230 h_step_hyp_55524 h_le_hyp_5428
      exact ⟨⟨hP, hR, hQ⟩, ArtinGaloisNs1156.artin_galois_prop_lem_2586 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO h_step_hyp_18170 hX hjm h_eq_hyp_2426 core_arithmetic_eq_lem_7230 h_step_hyp_55524 h_le_hyp_5428 ⟨hP, hR, hQ⟩⟩
    · have hk : ∃ k, S.polynomial_rings_lt_lem_158 (a k) < norm_le_lem S.polynomial_rings_lt_lem_158 a := by
        push_neg at core_arithmetic_eq_lem_7230
        obtain ⟨k, hk⟩ := core_arithmetic_eq_lem_7230
        exact ⟨k, lt_of_le_of_ne (Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (a i)) (Finset.mem_univ k)) hk⟩
      have h1 := ArtinGaloisNs1156.artin_galois_prop_lem_842 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO h_step_hyp_18170 hX hjm h_eq_hyp_2426 hk
      exact ⟨h1, ArtinGaloisNs1156.artin_galois_prop_lem_476 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO h_step_hyp_18170 hX hjm h_eq_hyp_2426 hk h1⟩
  obtain ⟨h1, e, he⟩ := key
  have he0 := he.1
  have h_eq_hyp_5870 := he.2
  have hT : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
  have h_step_hyp_61424 : 0 < X := zero_lt_iff.mpr ht.1.1
  have val_fld_5996 : norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h => val_fld_5996 (by rw [← h1.1, h, map_zero])
  have h_step_hyp_14068 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => val_fld_5996 (by rw [← h1.2.1, h, map_zero])
  have h_ne_zero_hyp_604 : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => val_fld_5996 (by rw [← h1.2.2, h, map_zero])
  have h_ne_zero_hyp_702 : e ≠ 0 := by
    rintro rfl
    apply hT
    rw [← he0, map_zero, zero_mul]
  have h_nonempty_hyp_28 : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_702) hP0) (pow_ne_zero _ h_step_hyp_14068)) h_ne_zero_hyp_604
  have h_poly_hyp_42 : S.polynomial_rings_lt_lem_158 (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X := by
    simp only [map_mul, map_pow, h1.1, h1.2.1, h1.2.2]
    rw [hX, ← he0, mul_pow, ← pow_mul, ← pow_mul]
    simp only [mul_assoc, ← pow_add]
  have h_eq_hyp_7670 : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧ S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
    intro d
    by_cases h_step_hyp_30480 : ∃ q, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)
    · exact ArtinGaloisNs1156.artin_galois_prop_lem_1448 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO h_step_hyp_18170 hX hjm h_eq_hyp_2426 h1 e he d h_step_hyp_30480
    · by_cases h_step_hyp_43548 : ∃ q, IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1
      · exact ArtinGaloisNs1156.artin_galois_prop_lem_2584 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO h_step_hyp_18170 hX hjm h_eq_hyp_2426 h1 e he d h_step_hyp_30480 h_step_hyp_43548
      · exact ArtinGaloisNs1156.artin_galois_prop_lem_962 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO h_step_hyp_18170 hX hjm h_eq_hyp_2426 h1 e he d h_step_hyp_30480 h_step_hyp_43548
  have h_step_hyp_61504 : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X := fun d =>
    artin_galois_eq_lem_9292 S X ht.1.1 ht.1.2.1 (fun d => S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4))) (fun d => by simpa using h_nonempty_hyp_28)
      (fun d => (h_eq_hyp_7670 d).2) (fun d => by rw [S.size, h_poly_hyp_42]) _ h_nonempty_hyp_28 (by rw [h_poly_hyp_42]) (fun d => le_rfl) d
  have h2 : ∀ d, S.w d ((a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4)) ≤ 1 := by
    intro d
    have eq : (a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) = (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) / (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) := by
      rw [div_eq_div_iff h_step_hyp_14068 h_nonempty_hyp_28]
      ring
    rw [eq, map_div₀, h_step_hyp_61504 d, div_le_one₀ h_step_hyp_61424]
    exact (h_eq_hyp_7670 d).1
  have hK := artin_galois_eq_lem_2182 S a hN h1.1 h1.2.1 h1.2.2 h2
  have h4 := ArtinGaloisNs1156.artin_galois_prop_lem_2338 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO h_step_hyp_18170 hX hjm h_eq_hyp_2426 h1 e he hK h_step_hyp_61504
  refine ⟨hK, artin_galois_ne_lem_126 S a hs fun i j hij hi hj => ⟨?_, h4 i j hij hi hj⟩⟩
  obtain ⟨hu, hl⟩ := h_eq_hyp_5870 i j hij hi hj
  have core_arithmetic_eq_lem_15176 : S.polynomial_rings_lt_lem_158 (e * (a i ^ 8 + a j ^ 8)) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := by rw [map_mul, hu, he0]
  have eq : mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) = e * (a i ^ 8 + a j ^ 8) +
      (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) := by ring
  rw [eq, Valuation.map_add_eq_of_lt_left _ (by rw [core_arithmetic_eq_lem_15176]; exact hl), core_arithmetic_eq_lem_15176]

theorem artin_galois_iff_lem_180 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ matrixLinearDef_900 γ < matrixLinearDef_900 γ' ∨ (matrixLinearDef_900 γ = matrixLinearDef_900 γ' ∧ IsPolynomialRingsIffPred48 γ' < IsPolynomialRingsIffPred48 γ) := by
  have e : γ < γ' ↔ toLex (matrixLinearDef_900 γ, -IsPolynomialRingsIffPred48 γ) < toLex (matrixLinearDef_900 γ', -IsPolynomialRingsIffPred48 γ') := by
    conv_lhs => rw [coeff_eq_lem_156 h, coeff_eq_lem_156 h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only at h2; omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only; omega⟩

theorem artin_galois_lt_lem_222 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g h : F} (hgh : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact absurd hgh (not_lt.mpr zero_le)
  have h_step_hyp_46954 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr h_step_hyp_46954
  have h_step_hyp_11082 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h_ne_zero_hyp_1114 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h_step_hyp_37458 : S.polynomial_rings_lt_lem_158 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g) < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 h) := by
    rcases (artin_galois_iff_lem_180 h_ne_zero_hyp_1114 h_step_hyp_37458).mp hgh with h1 | ⟨-, h2⟩
    · exact h1
    · rw [S.prop_fld_810, S.prop_fld_810] at h2
      exact absurd h2 (lt_irrefl 0)
  exact (artin_galois_iff_lem_180 h_step_hyp_11082 h_step_hyp_46954).mpr (Or.inl (by rw [S.size, S.size]; exact hl))

theorem artin_galois_eq_lem_896 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : K) (hc : S.polynomial_rings_lt_lem_158 (algebraMap K F c) = 1) :
    S.w d (algebraMap K F c) = 1 := by
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact zero_ne_one hc
  refine prime_spectrum_fin_place_log_height_ne_zero_lem ((Valuation.ne_zero_iff _).mpr hc0) one_ne_zero ?_ ?_
  · rw [S.size, hc]
  · rw [S.const]
    simp [IsPolynomialRingsIffPred48]
    rfl

theorem artin_galois_eq_lem_6586 {F : Type} [Field F] (v : Valuation F Γ) {x : F} (hx : x ^ 8 = -1) :
    v x = 1 := by
  have h_dvd_hyp_98 : v x ^ 8 = 1 := by rw [← map_pow, hx, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v x) 1 with h | h | h
  · exact absurd h_dvd_hyp_98 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h_dvd_hyp_98 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem artin_galois_not_lem_6 {F : Type} [Field F] (v : Valuation F Γ) {p q r : F}
    (h : v (p - q) = v (q - r)) (hq : v q < v p) (hr : v r < v p) : False := by
  have e1 : v (p - q) = v p := Valuation.map_sub_eq_of_lt_left v hq
  have matrix_linear_eq_lem_9940 : v (q - r) < v p := Valuation.map_sub_lt v hq hr
  rw [← h, e1] at matrix_linear_eq_lem_9940
  exact lt_irrefl _ matrix_linear_eq_lem_9940

theorem artin_galois_eq_lem_5578 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) {p q : F}
    {T : Γ} (hT : T ≠ 0) (hp : v p = T) (hq : v q = T) (hd : v (p - q) = T) :
    v (p ^ 2 - q ^ 2) = T ^ 2 ∧ v (p ^ 2 + q ^ 2) = T ^ 2 := by
  have val_fld_6406 : 0 < T * T := zero_lt_iff.mpr (mul_ne_zero hT hT)
  have hsq : v ((p - q) ^ 2) = T ^ 2 := by rw [map_pow, hd]
  have hs1 : v (2 * q * (p - q)) < v ((p - q) ^ 2) := by
    rw [hsq, map_mul, map_mul, hq, hd, mul_assoc, sq]
    exact mul_lt_of_lt_one_left val_fld_6406 h2
  have det_eq_lem_132 : v (2 * p * q) < v ((p - q) ^ 2) := by
    rw [hsq, map_mul, map_mul, hp, hq, mul_assoc, sq]
    exact mul_lt_of_lt_one_left val_fld_6406 h2
  constructor
  · have e : p ^ 2 - q ^ 2 = (p - q) ^ 2 + 2 * q * (p - q) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left v hs1, hsq]
  · have e : p ^ 2 + q ^ 2 = (p - q) ^ 2 + 2 * p * q := by ring
    rw [e, Valuation.map_add_eq_of_lt_left v det_eq_lem_132, hsq]

theorem artin_galois_not_lem_28 (x : Fin 4 → Γ) (B : Γ) (hle : ∀ k, x k ≤ B) (hex : ∃ k, x k = B)
    (MatrixLinearNs2180 : ¬ (x 1 < x 0 ∧ x 2 < x 0)) (T1 : ¬ (x 0 < x 1 ∧ x 2 < x 1))
    (MatrixLinearNs352 : ¬ (x 0 < x 2 ∧ x 1 < x 2)) (U : ¬ (x 0 < x 3 ∧ x 1 < x 3 ∧ x 2 < x 3))
    (h_not_hyp_110 : ¬ (x 0 = B ∧ x 1 = B ∧ x 2 < B ∧ x 3 < B))
    (h_not_hyp_144 : ¬ (x 0 = B ∧ x 2 = B ∧ x 1 < B ∧ x 3 < B))
    (AbelianHeightsNs302 : ¬ (x 1 = B ∧ x 2 = B ∧ x 0 < B ∧ x 3 < B))
    (i j : Fin 4) (hij : i ≠ j) (hi : x i < B) (hj : x j < B) : False := by
  have hN : ¬ (x 0 < B ∧ x 1 < B ∧ x 2 < B ∧ x 3 < B) := by
    rintro ⟨a0, a1, a2, a3⟩
    obtain ⟨m, hm⟩ := hex
    fin_cases m <;> simp_all
  clear hex
  have convexMeasureDef_642 := hle 0
  have l1 := hle 1
  have sqrtNormIntegralDef := hle 2
  have core_arithmetic_le_lem_1308 := hle 3
  clear hle
  rcases convexMeasureDef_642.lt_or_eq with h0 | h0 <;> rcases l1.lt_or_eq with h1 | h1 <;>
    rcases sqrtNormIntegralDef.lt_or_eq with h2 | h2 <;> rcases core_arithmetic_le_lem_1308.lt_or_eq with h3 | h3 <;>
    fin_cases i <;> fin_cases j <;> simp_all

theorem artin_galois_not_lem_14 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) (B : Γ)
    (hB : B ≠ 0) (h2 : v 2 < 1) (hle : ∀ k, v (b k) ≤ B) (hex : ∃ k, v (b k) = B)
    (heq : b 0 ^ 2 + b 3 ^ 2 = b 1 ^ 2 + b 2 ^ 2)
    (h1 : v (b 0 - b 1) = v (b 0 - b 2)) (h3 : v (b 2 - b 1) = v (b 0 - b 2))
    (i j : Fin 4) (hij : i ≠ j) (hi : v (b i) < B) (hj : v (b j) < B) : False := by
  have artin_galois_ne_zero_lem_828 : v (b 1 - b 0) = v (b 0 - b 2) := by rw [Valuation.map_sub_swap, h1]
  have h_eq_hyp_8098 : v (b 1 - b 2) = v (b 0 - b 2) := by rw [Valuation.map_sub_swap, h3]
  have artin_galois_ne_zero_lem_586 : v (b 2 - b 0) = v (b 0 - b 2) := Valuation.map_sub_swap _ _ _
  have MatrixLinearNs2180 : ¬ (v (b 1) < v (b 0) ∧ v (b 2) < v (b 0)) := fun ⟨hq, hr⟩ =>
    artin_galois_not_lem_6 v (p := b 0) (q := b 1) (r := b 2) (by rw [h1, h_eq_hyp_8098]) hq hr
  have T1 : ¬ (v (b 0) < v (b 1) ∧ v (b 2) < v (b 1)) := fun ⟨hq, hr⟩ =>
    artin_galois_not_lem_6 v (p := b 1) (q := b 0) (r := b 2) (by rw [artin_galois_ne_zero_lem_828]) hq hr
  have MatrixLinearNs352 : ¬ (v (b 0) < v (b 2) ∧ v (b 1) < v (b 2)) := fun ⟨hq, hr⟩ =>
    artin_galois_not_lem_6 v (p := b 2) (q := b 0) (r := b 1) (by rw [artin_galois_ne_zero_lem_586, h1]) hq hr
  have h_step_hyp_15936 : ∀ k l, v (b k) < v (b l) → v (b k ^ 2) < v (b l ^ 2) := fun k l h => by
    rw [map_pow, map_pow]
    exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have U : ¬ (v (b 0) < v (b 3) ∧ v (b 1) < v (b 3) ∧ v (b 2) < v (b 3)) := by
    rintro ⟨matrixLinearDef_936, g1, g2⟩
    have e : b 3 ^ 2 = b 1 ^ 2 + b 2 ^ 2 - b 0 ^ 2 := by linear_combination heq
    have := Valuation.map_sub_lt v (Valuation.map_add_lt v (h_step_hyp_15936 1 3 g1) (h_step_hyp_15936 2 3 g2))
      (h_step_hyp_15936 0 3 matrixLinearDef_936)
    rw [← e] at this
    exact lt_irrefl _ this
  have small : ∀ k l, v (b k) < B → v (b l) < B →
      v (b k ^ 2 - b l ^ 2) < B ^ 2 ∧ v (b k ^ 2 + b l ^ 2) < B ^ 2 := fun k l hk hl => by
    have hk' : v (b k ^ 2) < B ^ 2 := by
      rw [map_pow]; exact pow_lt_pow_left₀ hk zero_le (by norm_num)
    have hl' : v (b l ^ 2) < B ^ 2 := by
      rw [map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    exact ⟨Valuation.map_sub_lt v hk' hl', Valuation.map_add_lt v hk' hl'⟩
  have h_not_hyp_110 : ¬ (v (b 0) = B ∧ v (b 1) = B ∧ v (b 2) < B ∧ v (b 3) < B) := by
    rintro ⟨matrixLinearDef_936, g1, g2, coreArithmeticDef_2204⟩
    have hV : v (b 0 - b 2) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [matrixLinearDef_936]; exact g2), matrixLinearDef_936]
    have := (artin_galois_eq_lem_5578 v h2 hB matrixLinearDef_936 g1 (h1.trans hV)).1
    have e : b 0 ^ 2 - b 1 ^ 2 = b 2 ^ 2 - b 3 ^ 2 := by linear_combination heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 2 3 g2 coreArithmeticDef_2204).1)
  have h_not_hyp_144 : ¬ (v (b 0) = B ∧ v (b 2) = B ∧ v (b 1) < B ∧ v (b 3) < B) := by
    rintro ⟨matrixLinearDef_936, g2, g1, coreArithmeticDef_2204⟩
    have hV : v (b 0 - b 1) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [matrixLinearDef_936]; exact g1), matrixLinearDef_936]
    have := (artin_galois_eq_lem_5578 v h2 hB matrixLinearDef_936 g2 (h1.symm.trans hV)).1
    have e : b 0 ^ 2 - b 2 ^ 2 = b 1 ^ 2 - b 3 ^ 2 := by linear_combination heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 1 3 g1 coreArithmeticDef_2204).1)
  have AbelianHeightsNs302 : ¬ (v (b 1) = B ∧ v (b 2) = B ∧ v (b 0) < B ∧ v (b 3) < B) := by
    rintro ⟨g1, g2, matrixLinearDef_936, coreArithmeticDef_2204⟩
    have hV : v (b 1 - b 0) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [g1]; exact matrixLinearDef_936), g1]
    have := (artin_galois_eq_lem_5578 v h2 hB g2 g1 (h3.trans (artin_galois_ne_zero_lem_828.symm.trans hV))).2
    have e : b 2 ^ 2 + b 1 ^ 2 = b 0 ^ 2 + b 3 ^ 2 := by linear_combination -heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 0 3 matrixLinearDef_936 coreArithmeticDef_2204).2)
  exact artin_galois_not_lem_28 (fun k => v (b k)) B hle hex MatrixLinearNs2180 T1 MatrixLinearNs352 U h_not_hyp_110 h_not_hyp_144 AbelianHeightsNs302 i j hij hi hj

theorem artin_galois_eq_lem_2902 {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (h1 : ∀ k, ∃ l, v (b k) = v (a l)) (h2 : ∀ l, ∃ k, v (a l) = v (b k)) :
    norm_le_lem v b = norm_le_lem v a := by
  unfold norm_le_lem
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    obtain ⟨l, hl⟩ := h1 k
    rw [hl]
    exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ l)
  · refine Finset.sup_le fun l _ => ?_
    obtain ⟨k, hk⟩ := h2 l
    rw [hk]
    exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ k)

theorem artin_galois_lt_lem_40 {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (i j : Fin 4) (hij : i ≠ j) (hi : v (b 0) = v (a i)) (hj : v (b 1) = v (a j))
    (hn : norm_le_lem v b = norm_le_lem v a) (ha : norm_le_lem v a ≠ 0)
    (hno : ∀ i j, i ≠ j → v (a i) < norm_le_lem v a → v (a j) < norm_le_lem v a → False) : ¬ IsCoreArithmeticEqPred v b < 1 := by
  intro h
  unfold IsCoreArithmeticEqPred at h
  rw [hn, div_lt_one₀ (zero_lt_iff.mpr ha), max_lt_iff, hi, hj] at h
  exact hno i j hij h.1 h.2

theorem artin_galois_prop_lem_2060 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hK : (∃ c : K, S.polynomial_rings_lt_lem_158 (algebraMap K F c) = 1 ∧ S.polynomial_rings_lt_lem_158 (algebraMap K F c - 1) = 1 ∧
      S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4)) :
    ∀ d q, ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1 := by
  intro d
  obtain ⟨c, hc1, norm_le_lem_26, hB0, hlt⟩ := hK
  have h2 : S.w d 2 < 1 := by
    have := artin_galois_lt_lem_222 S d (g := 2) (h := 1) (by rw [map_one]; simpa using S.small)
    rwa [map_one] at this
  have h_le_hyp_11242 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.w d (algebraMap K F z) = 1 := artin_galois_eq_lem_6586 _ h_le_hyp_11242
  have h_exp_le_hyp_16 : S.w d (algebraMap K F c) = 1 := artin_galois_eq_lem_896 S d c hc1
  have h_sum_hyp_32 : S.w d (algebraMap K F c - 1) = 1 := by
    rw [← map_one (algebraMap K F), ← map_sub]
    exact artin_galois_eq_lem_896 S d _ (by rw [map_sub, map_one]; exact norm_le_lem_26)
  have hlt' : S.w d ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
      S.w d (a 0 ^ 4 - a 2 ^ 4) := artin_galois_lt_lem_222 S d (by rw [hB0]; exact hlt)
  have e1 : S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have e : a 0 ^ 4 - a 1 ^ 4 = algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4) +
        ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by ring
    have h' : S.w d (algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
      rw [map_mul, h_exp_le_hyp_16, one_mul]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h']; exact hlt'), h']
  have matrix_linear_eq_lem_9940 : S.w d (a 2 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have e : a 2 ^ 4 - a 1 ^ 4 = (algebraMap K F c - 1) * (a 0 ^ 4 - a 2 ^ 4) +
        ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by ring
    have h' : S.w d ((algebraMap K F c - 1) * (a 0 ^ 4 - a 2 ^ 4)) =
        S.w d (a 0 ^ 4 - a 2 ^ 4) := by
      rw [map_mul, h_sum_hyp_32, one_mul]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h']; exact hlt'), h']
  have hle : ∀ k, S.w d (a k) ≤ norm_le_lem (S.w d) a := fun k =>
    Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ k)
  have hnA : norm_le_lem (S.w d) a ≠ 0 := by
    intro h
    have := hle 0
    rw [h] at this
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm this zero_le))
  have hno : ∀ i j, i ≠ j → S.w d (a i) < norm_le_lem (S.w d) a → S.w d (a j) < norm_le_lem (S.w d) a →
      False := by
    intro i j hij hi hj
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (a i))
    refine artin_galois_not_lem_14 (S.w d) (fun k => a k ^ 4) (norm_le_lem (S.w d) a ^ 4) (pow_ne_zero _ hnA)
      h2 (fun k => ?_) ⟨m, ?_⟩ ?_ e1 matrix_linear_eq_lem_9940 i j hij ?_ ?_
    · simp only [map_pow]
      exact pow_le_pow_left₀ zero_le (hle k) 4
    · simp only [map_pow]
      have hm' : norm_le_lem (S.w d) a = S.w d (a m) := hm
      rw [hm']
    · have := hs.eq
      linear_combination this
    · simp only [map_pow]
      exact pow_lt_pow_left₀ hi zero_le (by norm_num)
    · simp only [map_pow]
      exact pow_lt_pow_left₀ hj zero_le (by norm_num)
  rintro ⟨i, s⟩
  fin_cases i <;> cases s
  · exact artin_galois_lt_lem_40 _ a _ 0 1 (by decide) (by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem])
      (by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]) (by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]) hnA hno
  · exact artin_galois_lt_lem_40 _ a _ 2 3 (by decide) (by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170])
      (by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170])
      (artin_galois_eq_lem_2902 _ a _
        (fun k => by fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, Fin.exists_fin_succ]))
      hnA hno
  · exact artin_galois_lt_lem_40 _ a _ 0 2 (by decide) (by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem])
      (by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem])
      (artin_galois_eq_lem_2902 _ a _
        (fun k => by fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, Fin.exists_fin_succ]))
      hnA hno
  · exact artin_galois_lt_lem_40 _ a _ 1 3 (by decide) (by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170])
      (by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170])
      (artin_galois_eq_lem_2902 _ a _
        (fun k => by fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, Fin.exists_fin_succ]))
      hnA hno
  · exact artin_galois_lt_lem_40 _ a _ 0 3 (by decide) (by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem])
      (by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, hζ])
      (artin_galois_eq_lem_2902 _ a _
        (fun k => by fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, hζ, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, hζ, Fin.exists_fin_succ]))
      hnA hno
  · exact artin_galois_lt_lem_40 _ a _ 2 1 (by decide) (by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170])
      (by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, hζ])
      (artin_galois_eq_lem_2902 _ a _
        (fun k => by fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, hζ, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, hζ, Fin.exists_fin_succ]))
      hnA hno

theorem artin_galois_lt_lem_416 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ < matrixLinearDef_900 γ') :
    γ < γ' := by
  rw [coeff_eq_lem_156 h, coeff_eq_lem_156 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem artin_galois_lt_lem_58 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : IsPolynomialRingsIffPred48 γ = 0)
    (ho' : IsPolynomialRingsIffPred48 γ' = 0) (hlt : γ < γ') : matrixLinearDef_900 γ < matrixLinearDef_900 γ' := by
  rw [coeff_eq_lem_156 h, coeff_eq_lem_156 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex] at hlt
  rcases hlt with hlt | ⟨-, hlt⟩
  · exact hlt
  · simp only at hlt
    omega

theorem artin_galois_eq_lem_296 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.polynomial_rings_lt_lem_158 (algebraMap K F c) := by
  by_cases hc : algebraMap K F c = 0
  · rw [hc, map_zero, map_zero]
  · exact prime_spectrum_fin_place_log_height_ne_zero_lem (by simpa using hc) (by simpa using hc) (S.size d _)
      (by rw [S.const d c, S.prop_fld_810])

theorem artin_galois_lt_lem_80 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {x y : F}
    (h : S.polynomial_rings_lt_lem_158 x < S.polynomial_rings_lt_lem_158 y) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  by_cases hx : x = 0
  · subst hx
    rw [map_zero]
    exact zero_lt_iff.mpr (by simpa using hy)
  · apply artin_galois_lt_lem_416 (by simpa using hx) (by simpa using hy)
    rw [S.size, S.size]
    exact artin_galois_lt_lem_58 (by simpa using hx) (by simpa using hy) (S.prop_fld_810 x) (S.prop_fld_810 y) h

theorem artin_galois_eq_lem_6418 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F}
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have h_dvd_hyp_98 : w ζ ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with hl | he | hg
  · exact absurd h_dvd_hyp_98 (ne_of_lt (pow_lt_one₀ zero_le hl (by norm_num)))
  · exact he
  · exact absurd h_dvd_hyp_98 (ne_of_gt (one_lt_pow₀ hg (by norm_num)))

theorem artin_galois_eq_of_bij_lem {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ σ : Fin 4 → Fin 4, Function.Bijective σ ∧ ∃ u : Fin 4 → F, (∀ k, u k = 1 ∨ u k = ζ) ∧
      ∀ k, complex_analytic_eq_lem_4 a ζ q k = u k * a (σ k) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]⟩
  · exact ⟨![2, 3, 0, 1], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨![0, 2, 1, 3], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]⟩
  · exact ⟨![1, 3, 0, 2], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩
  · exact ⟨![0, 3, 2, 1], by decide, ![1, ζ, 1, ζ], fun k => by fin_cases k <;> simp,
      fun k => by fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]⟩
  · exact ⟨![2, 1, 0, 3], by decide, ![1, ζ, 1, ζ], fun k => by fin_cases k <;> simp,
      fun k => by fin_cases k <;> simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170]⟩

theorem bij_eq_lem_24 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (q : Fin 3 × Bool) :
    ∃ σ : Fin 4 → Fin 4, Function.Bijective σ ∧
      (∀ k, w (complex_analytic_eq_lem_4 a (algebraMap K F z) q k) = w (a (σ k))) ∧
      ∀ k l, w (mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a (algebraMap K F z) q) k l) = w (mvpoly_poly_coeff_ne_zero_lem D a (σ k) (σ l)) := by
  obtain ⟨σ, hσ, u, hu, hb⟩ := artin_galois_eq_of_bij_lem a (algebraMap K F z) q
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw : ∀ k, w (u k) = 1 := fun k => by
    rcases hu k with h | h
    · rw [h, map_one]
    · rw [h]
      exact artin_galois_eq_lem_6418 w hζ
  have hD : ∀ k, D (u k) = 0 := fun k => by
    rcases hu k with h | h
    · rw [h, Derivation.map_one_eq_zero]
    · rw [h, Derivation.map_algebraMap]
  refine ⟨σ, hσ, fun k => by rw [hb, map_mul, hw, one_mul], fun k l => ?_⟩
  have e : mvpoly_poly_coeff_ne_zero_lem D (complex_analytic_eq_lem_4 a (algebraMap K F z) q) k l = u k * u l * mvpoly_poly_coeff_ne_zero_lem D a (σ k) (σ l) := by
    simp only [mvpoly_poly_coeff_ne_zero_lem, hb, Derivation.leibniz, hD, smul_eq_mul]
    ring
  rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]

theorem artin_galois_eq_of_bij_lem_4 {F : Type} [Field F] (w : Valuation F Γ) (a b : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Bijective σ) (hb : ∀ k, w (b k) = w (a (σ k))) :
    norm_le_lem w b = norm_le_lem w a := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by
      rw [hb]
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ k))
  · exact Finset.sup_le fun k _ => by
      obtain ⟨j, rfl⟩ := hσ.2 k
      rw [← hb]
      exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem artin_galois_eq_lem_10384 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (N : Γ) (hN : N ≠ 0) (hnA : norm_le_lem w b = N) (h0 : w (b 0) ≤ N) (h1 : w (b 1) ≤ N)
    (h : ¬ IsCoreArithmeticEqPred w b < 1) : w (b 0) = N ∨ w (b 1) = N := by
  unfold IsCoreArithmeticEqPred at h
  rw [hnA, div_lt_one₀ (zero_lt_iff.mpr hN), not_lt] at h
  rcases max_choice (w (b 0)) (w (b 1)) with e | e
  · rw [e] at h
    exact Or.inl (le_antisymm h0 h)
  · rw [e] at h
    exact Or.inr (le_antisymm h1 h)

theorem artin_galois_ne_lem_6 {P : Fin 4 → Prop} (e1 : P 0 ∨ P 1) (e2 : P 0 ∨ P 2)
    (matrix_linear_eq_lem_9940 : P 0 ∨ P 3) (matrix_linear_eq_lem_662 : P 2 ∨ P 3) (matrix_linear_eq_lem_8308 : P 1 ∨ P 3) (core_arithmetic_eq_lem_18972 : P 2 ∨ P 1) :
    ∀ k l, k ≠ l → P k ∨ P l := by
  intro k l artin_galois_exists_lem_838
  fin_cases k <;> fin_cases l <;> simp at artin_galois_exists_lem_838 ⊢ <;> tauto

theorem artin_galois_eq_lem_3332 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (a : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0)
    (i j : Fin 4) (κ : K) (hκ : S.polynomial_rings_lt_lem_158 (algebraMap K F κ) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (hl : S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - algebraMap K F κ) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a) :
    S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * (S.w d (a i) * S.w d (a j)) := by
  rw [← hκ] at hl
  have h2 := artin_galois_lt_lem_80 S d hl
  have h3 := (S.w d).map_add_eq_of_lt_left h2
  rw [add_sub_cancel, artin_galois_eq_lem_296, hκ] at h3
  have e : mvpoly_poly_coeff_ne_zero_lem D a i j = mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) * (a i * a j) :=
    (div_mul_cancel₀ _ (mul_ne_zero (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j))).symm
  rw [e, map_mul, h3, map_mul]

theorem artin_galois_prop_lem_2312 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hK : (∃ c : K, S.polynomial_rings_lt_lem_158 (algebraMap K F c) = 1 ∧ S.polynomial_rings_lt_lem_158 (algebraMap K F c - 1) = 1 ∧
      S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4) ∧
    (∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → ∃ κ : K,
      S.polynomial_rings_lt_lem_158 (algebraMap K F κ) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧
      S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - algebraMap K F κ) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a))
    (hF : ∀ d q, ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) :
    ∀ d q, ¬ CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := by
  intro d q0 h_step_hyp_14068
  have coeff_ne_zero_of_val_lem : ∀ i, a i ≠ 0 := hs.ne
  have hX : X ≠ 0 := ht.1.1
  have h_lt_hyp_838 : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≠ 0 := by
    intro h0
    apply hX
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hN : norm_le_lem (S.w d) a ≠ 0 := by
    intro h0
    have : S.w d (a 0) ≤ norm_le_lem (S.w d) a :=
      Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 0)
    rw [h0] at this
    exact coeff_ne_zero_of_val_lem 0 (by simpa using le_antisymm this zero_le)
  have hsub : ∀ k, S.polynomial_rings_lt_lem_158 (a k) ≠ norm_le_lem S.polynomial_rings_lt_lem_158 a → S.w d (a k) ≠ norm_le_lem (S.w d) a := by
    intro k hk
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.polynomial_rings_lt_lem_158 (a i))
    have h1 : S.polynomial_rings_lt_lem_158 (a k) < S.polynomial_rings_lt_lem_158 (a m) := by
      rw [← hm]
      exact lt_of_le_of_ne (Finset.le_sup (f := fun i => S.polynomial_rings_lt_lem_158 (a i)) (Finset.mem_univ k)) hk
    have h2 := artin_galois_lt_lem_80 S d h1
    exact ne_of_lt (lt_of_lt_of_le h2
      (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ m)))
  have hG : ∀ q, S.w d (complex_analytic_eq_lem_4 a (algebraMap K F z) q 0) = norm_le_lem (S.w d) a ∨
      S.w d (complex_analytic_eq_lem_4 a (algebraMap K F z) q 1) = norm_le_lem (S.w d) a := by
    intro q
    obtain ⟨σ, hσ, hwb, -⟩ := bij_eq_lem_24 D (S.w d) a z hz q
    have hnA := artin_galois_eq_of_bij_lem_4 (S.w d) a _ σ hσ hwb
    refine artin_galois_eq_lem_10384 (S.w d) _ _ hN hnA ?_ ?_ (hF d q)
    · rw [hwb]
      exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ _)
    · rw [hwb]
      exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ _)
  have h_step_hyp_11184 : S.w d (algebraMap K F z) = 1 :=
    artin_galois_eq_lem_6418 _ (by rw [← map_pow, hz, map_neg, map_one])
  have h_ne_hyp_32 : ∀ k l, k ≠ l → S.w d (a k) = norm_le_lem (S.w d) a ∨ S.w d (a l) = norm_le_lem (S.w d) a := by
    have e1 := hG (0, false)
    have e2 := hG (1, false)
    have matrix_linear_eq_lem_9940 := hG (2, false)
    have matrix_linear_eq_lem_662 := hG (0, true)
    have matrix_linear_eq_lem_8308 := hG (1, true)
    have core_arithmetic_eq_lem_18972 := hG (2, true)
    simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem, core_arithmetic_prop_lem_170, h_step_hyp_11184] at e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308 core_arithmetic_eq_lem_18972
    exact artin_galois_ne_lem_6 (P := fun i => S.w d (a i) = norm_le_lem (S.w d) a) e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308 core_arithmetic_eq_lem_18972
  have h_step_hyp_58940 : ∀ i j, i ≠ j → S.w d (a i) = norm_le_lem (S.w d) a → S.w d (a j) = norm_le_lem (S.w d) a →
      tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * norm_le_lem (S.w d) a ^ 2 ≤ S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j) := by
    intro i j hij hi hj
    have matrix_linear_eq_zero_lem_1390 : S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
      by_contra h
      exact hsub i h hi
    have hj0 : S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
      by_contra h
      exact hsub j h hj
    obtain ⟨κ, hκ, hl⟩ := hK.2 i j hij matrix_linear_eq_zero_lem_1390 hj0
    rw [artin_galois_eq_lem_3332 S d a coeff_ne_zero_of_val_lem i j κ hκ hl, hi, hj, sq]
  have CardStruct90 : ∀ q, tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≤ polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := by
    intro q
    obtain ⟨σ, hσ, hwb, matrix_linear_eq_lem_8968⟩ := bij_eq_lem_24 D (S.w d) a z hz q
    have hnA := artin_galois_eq_of_bij_lem_4 (S.w d) a _ σ hσ hwb
    have hnn : polynomial_rings_eq_lem_2 D (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) =
        max (S.w d (mvpoly_poly_coeff_ne_zero_lem D a (σ 0) (σ 1))) (S.w d (mvpoly_poly_coeff_ne_zero_lem D a (σ 2) (σ 3))) / norm_le_lem (S.w d) a ^ 2 := by
      unfold polynomial_rings_eq_lem_2
      rw [hnA, matrix_linear_eq_lem_8968, matrix_linear_eq_lem_8968]
    rw [hnn, le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))]
    by_cases matrix_linear_le_lem_662 : S.w d (a (σ 0)) = norm_le_lem (S.w d) a ∧ S.w d (a (σ 1)) = norm_le_lem (S.w d) a
    · exact le_trans (h_step_hyp_58940 _ _ (hσ.1.ne (by decide)) matrix_linear_le_lem_662.1 matrix_linear_le_lem_662.2) (le_max_left _ _)
    · have hx : ∃ x, ¬ S.w d (a x) = norm_le_lem (S.w d) a ∧ x ≠ σ 2 ∧ x ≠ σ 3 := by
        by_cases h0 : S.w d (a (σ 0)) = norm_le_lem (S.w d) a
        · exact ⟨σ 1, fun h => matrix_linear_le_lem_662 ⟨h0, h⟩, hσ.1.ne (by decide), hσ.1.ne (by decide)⟩
        · exact ⟨σ 0, h0, hσ.1.ne (by decide), hσ.1.ne (by decide)⟩
      obtain ⟨x, hx, hx2, hx3⟩ := hx
      have h2 := (h_ne_hyp_32 x (σ 2) hx2).resolve_left hx
      have h3 := (h_ne_hyp_32 x (σ 3) hx3).resolve_left hx
      exact le_trans (h_step_hyp_58940 _ _ (hσ.1.ne (by decide)) h2 h3) (le_max_right _ _)
  have h : ∃ q, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) := ⟨q0, h_step_hyp_14068⟩
  have hq := h.choose_spec
  set b := complex_analytic_eq_lem_4 a (algebraMap K F z) h.choose with h_step_hyp_54758
  have hxi : IsCoreArithmeticExistsPred278 D (S.w d) (S.δ d) a (algebraMap K F z) = IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) b := by
    unfold IsCoreArithmeticExistsPred278
    rw [dif_pos h]
  unfold CombinatoricsGraphNs72 at hq
  rw [if_neg (hF d h.choose)] at hq
  have hlt : polynomial_rings_eq_lem_2 D (S.w d) b < tensor_liouville_eq_lem D (S.w d) b := hq.2.2.1
  have hz2 : (polynomial_rings_eq_lem_2 D (S.w d) b * tensor_liouville_eq_lem D (S.w d) b) ^ 2 ≤ IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) b := by
    unfold IsCoreArithmeticLtPred20
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have supp_coeff_le_of_mvpoly_poly_lem_80 : IsCoreArithmeticLtPred20 D (S.w d) (S.δ d) b ≤ tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4 := by
    rw [← hxi, ← hB]
    exact ht.1.2.2.2 d
  have hk := CardStruct90 h.choose
  have hpos : 0 < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a := zero_lt_iff.mpr h_lt_hyp_838
  have hm : tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a < polynomial_rings_eq_lem_2 D (S.w d) b * tensor_liouville_eq_lem D (S.w d) b :=
    calc tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ≤ polynomial_rings_eq_lem_2 D (S.w d) b * tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a :=
          mul_le_mul_of_nonneg_right hk zero_le
      _ < polynomial_rings_eq_lem_2 D (S.w d) b * tensor_liouville_eq_lem D (S.w d) b :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt hk hlt) (lt_of_lt_of_le hpos hk)
  have matrix_linear_eq_zero_lem_508 := pow_lt_pow_left₀ hm zero_le (n := 2) (by norm_num)
  rw [← sq, ← pow_mul] at matrix_linear_eq_zero_lem_508
  exact absurd (lt_of_lt_of_le matrix_linear_eq_zero_lem_508 (le_trans hz2 supp_coeff_le_of_mvpoly_poly_lem_80)) (lt_irrefl _)

theorem artin_galois_le_lem_1084 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hle : γ ≤ γ') :
    matrixLinearDef_900 γ ≤ matrixLinearDef_900 γ' := by
  have e : γ ≤ γ' ↔ toLex (matrixLinearDef_900 γ, -IsPolynomialRingsIffPred48 γ) ≤ toLex (matrixLinearDef_900 γ', -IsPolynomialRingsIffPred48 γ') := by
    conv_lhs => rw [coeff_eq_lem_156 h, coeff_eq_lem_156 h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases Prod.Lex.toLex_le_toLex.mp (e.mp hle) with h1 | ⟨h2, -⟩
  · exact h1.le
  · exact h2.le

theorem artin_galois_lt_lem_410 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : matrixLinearDef_900 γ < matrixLinearDef_900 γ') :
    γ < γ' :=
  lt_of_not_ge fun hle => absurd (artin_galois_le_lem_1084 h' h hle) (not_le.mpr hl)

theorem artin_galois_le_lem_3786 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hle : S.w d g ≤ S.w d h) : S.polynomial_rings_lt_lem_158 g ≤ S.polynomial_rings_lt_lem_158 h := by
  have hg0 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have infPlaceFinPlaceDiscrDef : S.polynomial_rings_lt_lem_158 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g) ≤ matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 h) := by
    rw [← S.size d g, ← S.size d h]
    exact artin_galois_le_lem_1084 ((Valuation.ne_zero_iff _).mpr hg)
      ((Valuation.ne_zero_iff _).mpr hh) hle
  rcases hl.lt_or_eq with hl | hl
  · exact (artin_galois_lt_lem_410 hg0 infPlaceFinPlaceDiscrDef hl).le
  · exact (prime_spectrum_fin_place_log_height_ne_zero_lem hg0 infPlaceFinPlaceDiscrDef hl (by rw [S.prop_fld_810, S.prop_fld_810])).le

theorem artin_galois_lt_lem_74 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : S.polynomial_rings_lt_lem_158 g < S.polynomial_rings_lt_lem_158 h) : S.w d g < S.w d h := by
  have hg0 : S.polynomial_rings_lt_lem_158 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have infPlaceFinPlaceDiscrDef : S.polynomial_rings_lt_lem_158 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 g) < matrixLinearDef_900 (S.polynomial_rings_lt_lem_158 h) := by
    rcases (artin_galois_le_lem_1084 hg0 infPlaceFinPlaceDiscrDef hlt.le).lt_or_eq with hl | hl
    · exact hl
    · exact absurd (prime_spectrum_fin_place_log_height_ne_zero_lem hg0 infPlaceFinPlaceDiscrDef hl (by rw [S.prop_fld_810, S.prop_fld_810])) hlt.ne
  apply artin_galois_lt_lem_410 ((Valuation.ne_zero_iff _).mpr hg)
    ((Valuation.ne_zero_iff _).mpr hh)
  rw [S.size d g, S.size d h]
  exact hl

theorem artin_galois_eq_lem_6682 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (i : Fin 4) (hi : S.w d (a i) = norm_le_lem (S.w d) a) : S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a := by
  apply le_antisymm (Finset.le_sup (f := fun k => S.polynomial_rings_lt_lem_158 (a k)) (Finset.mem_univ i))
  apply Finset.sup_le
  intro k _
  apply artin_galois_le_lem_3786 S d (ha k) (ha i)
  rw [hi]
  exact Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)

theorem artin_galois_eq_lem_360 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (i j : Fin 4) (h : norm_le_lem w a ≤ max (w (a i)) (w (a j))) :
    w (a i) = norm_le_lem w a ∨ w (a j) = norm_le_lem w a := by
  have hi : w (a i) ≤ norm_le_lem w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have hj : w (a j) ≤ norm_le_lem w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j)
  rcases max_choice (w (a i)) (w (a j)) with e | e
  · rw [e] at h
    exact Or.inl (le_antisymm hi h)
  · rw [e] at h
    exact Or.inr (le_antisymm hj h)

theorem artin_galois_le_lem_878 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) (h : ¬ IsCoreArithmeticEqPred w a < 1) : norm_le_lem w a ≤ max (w (a 0)) (w (a 1)) := by
  have hpos : 0 < norm_le_lem w a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha))
      (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0))
  unfold IsCoreArithmeticEqPred at h
  rw [div_lt_one₀ hpos] at h
  exact not_lt.mp h

theorem artin_galois_le_lem_262 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    norm_le_lem w a ≤ norm_le_lem w (core_arithmetic_prop_lem_170 a) := by
  apply Finset.sup_le
  intro k _
  have e : a k = core_arithmetic_prop_lem_170 a (k + 2) := by fin_cases k <;> rfl
  rw [e]
  exact Finset.le_sup (f := fun k => w (core_arithmetic_prop_lem_170 a k)) (Finset.mem_univ _)

theorem artin_galois_prop_lem_2596 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (X : Γ) (ha : ∀ i, a i ≠ 0)
    (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hK : ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → ∃ κ : K,
      S.polynomial_rings_lt_lem_158 (algebraMap K F κ) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧
      S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - algebraMap K F κ) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a)
    (d : S.Dir) (i j : Fin 4) (hij : i ≠ j) (hi : S.w d (a i) = norm_le_lem (S.w d) a)
    (hj : S.w d (a j) = norm_le_lem (S.w d) a) : X ^ 2 ≤ tensor_liouville_eq_lem D (S.w d) a ^ 4 := by
  rw [hB]
  apply pow_le_pow_left'
  obtain ⟨κ, hκ, hr⟩ :=
    hK i j hij (artin_galois_eq_lem_6682 S d a ha i hi) (artin_galois_eq_lem_6682 S d a ha j hj)
  by_cases h_le_hyp_5262 : algebraMap K F κ = 0
  · rw [← hκ, h_le_hyp_5262, map_zero]
    exact zero_le
  have h_mem_hyp_782 : S.w d (algebraMap K F κ) = S.polynomial_rings_lt_lem_158 (algebraMap K F κ) :=
    prime_spectrum_fin_place_log_height_ne_zero_lem ((Valuation.ne_zero_iff _).mpr h_le_hyp_5262) ((Valuation.ne_zero_iff _).mpr h_le_hyp_5262)
      (S.size d _) (by rw [S.const, S.prop_fld_810])
  have hwr : S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) = S.w d (algebraMap K F κ) := by
    apply Valuation.map_eq_of_sub_lt
    by_cases hz : mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - algebraMap K F κ = 0
    · rw [hz, map_zero]
      exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h_le_hyp_5262)
    · exact artin_galois_lt_lem_74 S d hz h_le_hyp_5262 (by rw [hκ]; exact hr)
  have matrix_linear_eq_lem_8968 : mvpoly_poly_coeff_ne_zero_lem D a i j = mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) * (a i * a j) :=
    (div_mul_cancel₀ _ (mul_ne_zero (ha i) (ha j))).symm
  have hN : norm_le_lem (S.w d) a ≠ 0 := hi ▸ (Valuation.ne_zero_iff _).mpr (ha i)
  rw [← hκ, ← h_mem_hyp_782, ← hwr]
  unfold tensor_liouville_eq_lem
  rw [le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))]
  calc S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j)) * norm_le_lem (S.w d) a ^ 2 = S.w d (mvpoly_poly_coeff_ne_zero_lem D a i j) := by
        rw [matrix_linear_eq_lem_8968, map_mul, map_mul, hi, hj, sq, div_mul_cancel₀ _ (mul_ne_zero (ha i) (ha j))]
    _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (mvpoly_poly_coeff_ne_zero_lem D a q.1 q.2))
        (Finset.mem_univ (i, j))

theorem artin_galois_prop_lem_2736 (core_arithmetic_eq_lem_21646 : MatrixLinearNs100) (h_card_hyp_78 : Choice) (h_eq_hyp_8192 : IsWittSubspaceEqPred) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : CoreArithmeticNs212 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : CoreArithmeticOneNs D a) (ht : Top S a (algebraMap K F z) X) (ho : CoreArithmeticNs96 D S.polynomial_rings_lt_lem_158 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ IsCoreArithmeticEqPred S.polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ^ 4)
    (hO : ¬ ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a)
    (hK : (∃ c : K, S.polynomial_rings_lt_lem_158 (algebraMap K F c) = 1 ∧ S.polynomial_rings_lt_lem_158 (algebraMap K F c - 1) = 1 ∧
      S.polynomial_rings_lt_lem_158 (a 0 ^ 4 - a 2 ^ 4) = norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4 ∧
      S.polynomial_rings_lt_lem_158 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < norm_le_lem S.polynomial_rings_lt_lem_158 a ^ 4) ∧
    (∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (a i) = norm_le_lem S.polynomial_rings_lt_lem_158 a → S.polynomial_rings_lt_lem_158 (a j) = norm_le_lem S.polynomial_rings_lt_lem_158 a → ∃ κ : K,
      S.polynomial_rings_lt_lem_158 (algebraMap K F κ) = tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a ∧
      S.polynomial_rings_lt_lem_158 (mvpoly_poly_coeff_ne_zero_lem D a i j / (a i * a j) - algebraMap K F κ) < tensor_liouville_eq_lem D S.polynomial_rings_lt_lem_158 a))
    (hF : ∀ d q, ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1)
    (hG : ∀ d q, ¬ CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) :
    ∀ d, X ^ 2 ≤ tensor_liouville_eq_lem D (S.w d) a ^ 4 := by
  intro d
  have ha := hs.ne
  have e0 : complex_analytic_eq_lem_4 a (algebraMap K F z) (0, false) = a := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
  have e1 : complex_analytic_eq_lem_4 a (algebraMap K F z) (0, true) = core_arithmetic_prop_lem_170 a := by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, lin_indep_exists_lem]
  have matrix_linear_le_lem_662 := hF d (0, false)
  have h23 := hF d (0, true)
  rw [e0] at matrix_linear_le_lem_662
  rw [e1] at h23
  have h_step_hyp_33304 := artin_galois_eq_lem_360 (S.w d) a 0 1 (artin_galois_le_lem_878 (S.w d) a (ha 0) matrix_linear_le_lem_662)
  have h_step_hyp_38412 : S.w d (a 2) = norm_le_lem (S.w d) a ∨ S.w d (a 3) = norm_le_lem (S.w d) a := by
    apply artin_galois_eq_lem_360 (S.w d) a 2 3
    exact le_trans (artin_galois_le_lem_262 (S.w d) a)
      (artin_galois_le_lem_878 (S.w d) (core_arithmetic_prop_lem_170 a) (ha 2) h23)
  have st := artin_galois_prop_lem_2596 S a X ha hB hK.2 d
  rcases h_step_hyp_33304 with h0 | h0 <;> rcases h_step_hyp_38412 with h2 | h2
  · exact st 0 2 (by decide) h0 h2
  · exact st 0 3 (by decide) h0 h2
  · exact st 1 2 (by decide) h0 h2
  · exact st 1 3 (by decide) h0 h2

end ArtinGaloisNs1102

theorem ArtinGaloisNs1102 : CoreArithmeticNs228 IdealPrimeStruct48 := by
  intro core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 K F _ _ _ _ _ D S a z X hz hs ht ho
  have hA := ArtinGaloisNs1102.artin_galois_lt_lem_536 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho
  have hB := ArtinGaloisNs1102.artin_galois_eq_lem_4780 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA
  have key : (∀ d q, ¬ IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1) ∧
      (∀ d, ¬ ∃ q, CombinatoricsGraphNs72 D (S.w d) (S.δ d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q)) ∧
      ∀ d, X ^ 2 ≤ tensor_liouville_eq_lem D (S.w d) a ^ 4 := by
    by_cases hO : ∀ i j, S.polynomial_rings_lt_lem_158 (a i - a j) < norm_le_lem S.polynomial_rings_lt_lem_158 a
    · have hC := ArtinGaloisNs1102.artin_galois_prop_lem_2444 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO
      have hD := ArtinGaloisNs1102.artin_galois_prop_lem_2138 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO hC
      exact ⟨hC, fun d ⟨q, hq⟩ => (hD d).1 q hq, fun d => (hD d).2⟩
    · have hK := ArtinGaloisNs1102.artin_galois_prop_lem_2614 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO
      have hF := ArtinGaloisNs1102.artin_galois_prop_lem_2060 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hO hK.1
      have hG := ArtinGaloisNs1102.artin_galois_prop_lem_2312 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO hK hF
      have hH := ArtinGaloisNs1102.artin_galois_prop_lem_2736 core_arithmetic_eq_lem_21646 h_card_hyp_78 h_eq_hyp_8192 D S a z X hz hs ht ho hA hB hO hK hF hG
      exact ⟨hF, fun d ⟨q, hq⟩ => hG d q hq, hH⟩
  intro d
  refine ArtinGaloisNs1102.schemes_curves_mem_lem_314 S a _ X ht key.2.1 (fun d => ?_) d
  have h2 : ¬ ∃ q, IsCoreArithmeticEqPred (S.w d) (complex_analytic_eq_lem_4 a (algebraMap K F z) q) < 1 := fun ⟨q, hq⟩ => key.1 d q hq
  unfold IsCoreArithmeticExistsPred278
  rw [dif_neg (key.2.1 d), dif_neg h2]
  exact le_trans (key.2.2 d) (pow_le_pow_left' (le_max_left _ _) 4)

end Arithmetic2.ArtinGaloisNs1284
