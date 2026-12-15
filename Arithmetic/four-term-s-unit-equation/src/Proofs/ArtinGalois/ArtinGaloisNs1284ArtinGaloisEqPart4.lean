import Proofs.ArtinGalois.ArtinGaloisNs1284AbsSumNe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1284

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 IntermediateField


namespace CoreArithmeticVNs


def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem artin_galois_eq_lem_10274 {x : Γ} (hx : x ≠ 0) : x = mk (matrixLinearDef_900 x) (-IsPolynomialRingsIffPred48 x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [mk, matrixLinearDef_900, IsPolynomialRingsIffPred48, hx, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem submodule_inj_eq_lem {x : Γ} (hx : x ≠ 0) : ∃ r n, x = mk r n := ⟨_, _, artin_galois_eq_lem_10274 hx⟩

theorem artin_galois_eq_lem_9110 (r : ℝ) (n : ℤ) : matrixLinearDef_900 (mk r n) = r := by
  simp [matrixLinearDef_900, mk]

theorem artin_galois_ne_zero_lem_282 (r : ℝ) (n : ℤ) : IsPolynomialRingsIffPred48 (mk r n) = -n := by
  simp [IsPolynomialRingsIffPred48, mk]

theorem artin_galois_ne_zero_lem_2 (r : ℝ) (n : ℤ) : mk r n ≠ 0 := WithZero.coe_ne_zero

theorem artin_galois_iff_lem_20 {r r' : ℝ} {n n' : ℤ} : mk r n ≤ mk r' n' ↔ r < r' ∨ (r = r' ∧ n ≤ n') := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex

theorem artin_galois_iff_lem_6 {r r' : ℝ} {n n' : ℤ} : mk r n < mk r' n' ↔ r < r' ∨ (r = r' ∧ n < n') := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  exact Prod.Lex.toLex_lt_toLex

theorem artin_galois_eq_lem_122 (r r' : ℝ) (n n' : ℤ) : mk r n * mk r' n' = mk (r + r') (n + n') := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem artin_galois_ne_zero_lem_10 : (1 : Γ) = mk 0 0 := rfl

theorem artin_galois_eq_lem_384 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    matrixLinearDef_900 (x * y) = matrixLinearDef_900 x + matrixLinearDef_900 y ∧ IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y := by
  obtain ⟨r, n, rfl⟩ := submodule_inj_eq_lem hx
  obtain ⟨r', n', rfl⟩ := submodule_inj_eq_lem hy
  rw [artin_galois_eq_lem_122]
  refine ⟨by simp [artin_galois_eq_lem_9110], ?_⟩
  simp only [artin_galois_ne_zero_lem_282]
  ring

theorem abs_eq_zero_lem_464 {x y : Γ} (hy : y ≠ 0) (h : x = 0 ∨ matrixLinearDef_900 x < matrixLinearDef_900 y) : x < y := by
  rcases h with h | h
  · rw [h]; exact zero_lt_iff.mpr hy
  · by_cases hx : x = 0
    · rw [hx]; exact zero_lt_iff.mpr hy
    obtain ⟨r, n, rfl⟩ := submodule_inj_eq_lem hx
    obtain ⟨r', n', rfl⟩ := submodule_inj_eq_lem hy
    simp only [artin_galois_eq_lem_9110] at h
    exact artin_galois_iff_lem_6.mpr (Or.inl h)

theorem ideal_val_iff_of_fin_place_lem {x : Γ} (hx : x ≠ 0) (h : matrixLinearDef_900 x = 0) : x ≤ 1 ↔ 0 ≤ IsPolynomialRingsIffPred48 x := by
  obtain ⟨r, n, rfl⟩ := submodule_inj_eq_lem hx
  simp only [artin_galois_eq_lem_9110] at h
  subst h
  rw [artin_galois_ne_zero_lem_10, artin_galois_iff_lem_20, artin_galois_ne_zero_lem_282]
  simp only [lt_irrefl, false_or, true_and]
  omega



structure ConvexMeasureNs30 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K) : Prop where
  matrix_eq_zero_lem_78 : z ^ 8 = -1
  IsSubmoduleMatrixMatrixIffPred : CoreArithmeticOneNs D a
  val_fld_1104 : IsArtinGaloisNePred2 K a
  place : Place K u
  reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1
  del : ∀ g, u (δ g) ≤ u g
  prop_fld_1612 : ∀ g ∈ sum_eq_lem_2612 D δ a (algebraMap K F z), IsPolynomialRingsIffPred48 (w g) = IsPolynomialRingsIffPred48 (u g) ∧ (w g ≤ 1 → u g ≤ 1)

def ComplexAnalyticNs64 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (b : Fin 4 → F) : Prop :=
  ∃ i k, b = coreArithmeticDef_182 k (lin_indep_exists_lem ζ i a)

def IsCoreArithmeticEqZeroPred18 {F : Type} [Field F] (w u : Valuation F Γ) (g : F) : Prop :=
  IsPolynomialRingsIffPred48 (w g) = IsPolynomialRingsIffPred48 (u g) ∧ (u g ≤ 1 → 0 ≤ IsPolynomialRingsIffPred48 (w g))

theorem artin_galois_exists_of_prod_lem_4 {F : Type} [Field F] (L : List F) (e : Fin L.length → ℤ)
    (h : ∏ i, L.get i ^ e i = 0) : ∃ i, L.get i = 0 ∧ e i ≠ 0 := by
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h
  refine ⟨i, ?_, ?_⟩
  · by_contra coeff_ne_zero_of_val_lem
    exact zpow_ne_zero _ coeff_ne_zero_of_val_lem hi
  · intro he
    rw [he, zpow_zero] at hi
    exact one_ne_zero hi

theorem prod_eq_lem_214 {F : Type} [Field F] (L : List F) (i : Fin L.length) :
    ∏ j, L.get j ^ (Pi.single i (1 : ℤ) : Fin L.length → ℤ) j = L.get i := by
  rw [Fintype.prod_eq_single i (fun j hj => by simp [hj])]
  simp

theorem artin_galois_le_lem_3210 {F : Type} [Field F] (L : List F) :
    (∀ x ∈ L, x ∈ IsPolynomialRingsLePred30 1 L) ∧ (1 : F) ∈ IsPolynomialRingsLePred30 0 L ∧
    (∀ (N M : ℕ) (g h : F), g ∈ IsPolynomialRingsLePred30 N L → h ∈ IsPolynomialRingsLePred30 M L → g * h ∈ IsPolynomialRingsLePred30 (N + M) L) ∧
    (∀ (N : ℕ) (g : F), g ∈ IsPolynomialRingsLePred30 N L → g⁻¹ ∈ IsPolynomialRingsLePred30 N L) ∧
    (∀ (N M : ℕ) (g : F), N ≤ M → g ∈ IsPolynomialRingsLePred30 N L → g ∈ IsPolynomialRingsLePred30 M L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := List.get_of_mem hx
    refine ⟨Pi.single i 1, fun j => ?_, (prod_eq_lem_214 L i).symm⟩
    by_cases hj : j = i <;> simp [hj]
  · exact ⟨0, fun i => by simp, by simp⟩
  · rintro N M g h ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
    by_cases h0 : (∏ i, L.get i ^ e i) * ∏ i, L.get i ^ f i = 0
    · rw [h0]
      have hex : ∃ i, L.get i = 0 ∧ (e i ≠ 0 ∨ f i ≠ 0) := by
        rcases mul_eq_zero.mp h0 with h1 | h1
        · obtain ⟨i, hi, coreArithmeticDef_1336⟩ := artin_galois_exists_of_prod_lem_4 L e h1
          exact ⟨i, hi, Or.inl coreArithmeticDef_1336⟩
        · obtain ⟨i, hi, coreArithmeticDef_1336⟩ := artin_galois_exists_of_prod_lem_4 L f h1
          exact ⟨i, hi, Or.inr coreArithmeticDef_1336⟩
      obtain ⟨i, hi, coreArithmeticDef_1336⟩ := hex
      have h1 : (1 : ℤ) ≤ ((N + M : ℕ) : ℤ) := by
        have hN : (0 : ℤ) ≤ N := Nat.cast_nonneg N
        have hM : (0 : ℤ) ≤ M := Nat.cast_nonneg M
        push_cast
        rcases coreArithmeticDef_1336 with coreArithmeticDef_1336 | coreArithmeticDef_1336
        · have := he i
          have := Int.one_le_abs coreArithmeticDef_1336
          linarith
        · have := hf i
          have := Int.one_le_abs coreArithmeticDef_1336
          linarith
      refine ⟨Pi.single i 1, fun j => le_trans ?_ h1, ?_⟩
      · by_cases hj : j = i <;> simp [hj]
      · rw [prod_eq_lem_214, hi]
    · refine ⟨e + f, fun i => ?_, ?_⟩
      · calc |(e + f) i| ≤ |e i| + |f i| := abs_add_le _ _
          _ ≤ N + M := add_le_add (he i) (hf i)
          _ = ((N + M : ℕ) : ℤ) := by push_cast; ring
      · rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Pi.add_apply]
        by_cases hi : L.get i = 0
        · have he0 : e i = 0 := by
            by_contra coeff_ne_zero_of_val_lem
            apply h0
            exact mul_eq_zero.mpr
              (Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_zpow _ coeff_ne_zero_of_val_lem])))
          have core_arithmetic_eq_zero_lem_46 : f i = 0 := by
            by_contra coeff_ne_zero_of_val_lem
            apply h0
            exact mul_eq_zero.mpr
              (Or.inr (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_zpow _ coeff_ne_zero_of_val_lem])))
          rw [he0, core_arithmetic_eq_zero_lem_46]
          simp
        · exact (zpow_add₀ hi _ _).symm
  · rintro N g ⟨e, he, rfl⟩
    refine ⟨-e, fun i => by simpa using he i, ?_⟩
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.neg_apply, zpow_neg]
  · rintro N M g hNM ⟨e, he, rfl⟩
    exact ⟨e, fun i => (he i).trans (by exact_mod_cast hNM), rfl⟩

theorem artin_galois_eq_lem_4058 {F : Type} [Field F] (k : Fin 4) :
    ∃ π : Equiv.Perm (Fin 4), ∀ (x : Fin 4 → F) j, coreArithmeticDef_182 k x j = x (π j) := by
  fin_cases k
  · exact ⟨1, fun x j => by fin_cases j <;> simp [coreArithmeticDef_182]⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, fun x j => by
      fin_cases j <;> simp [coreArithmeticDef_182, Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, fun x j => by
      fin_cases j <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170, Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, fun x j => by
      fin_cases j <;> simp [coreArithmeticDef_182, Equiv.swap_apply_def]⟩

theorem artin_galois_exists_lem_174 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3) :
    ∃ (σ : Equiv.Perm (Fin 4)) (e : Fin 4 → ℕ), ∀ j, lin_indep_exists_lem ζ i a j = ζ ^ e j * a (σ j) := by
  fin_cases i
  · exact ⟨1, fun _ => 0, fun j => by fin_cases j <;> simp [lin_indep_exists_lem]⟩
  · exact ⟨Equiv.swap 1 2, fun _ => 0, fun j => by
      fin_cases j <;> simp [lin_indep_exists_lem, Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 1 3, ![0, 1, 0, 1], fun j => by
      fin_cases j <;> simp [lin_indep_exists_lem, Equiv.swap_apply_def]⟩

theorem artin_galois_exists_lem_914 {F : Type} [Field F] (k k' : Fin 4) (x : Fin 4 → F) :
    ∃ k'', coreArithmeticDef_182 k (coreArithmeticDef_182 k' x) = coreArithmeticDef_182 k'' x := by
  fin_cases k <;> fin_cases k' <;>
  first
  | (refine ⟨0, ?_⟩; funext j; fin_cases j <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170] <;> done)
  | (refine ⟨1, ?_⟩; funext j; fin_cases j <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170] <;> done)
  | (refine ⟨2, ?_⟩; funext j; fin_cases j <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170] <;> done)
  | (refine ⟨3, ?_⟩; funext j; fin_cases j <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170] <;> done)

theorem artin_galois_eq_lem_5782 {F : Type} [Field F] (k : Fin 4) (x : Fin 4 → F)
    (h : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) :
    coreArithmeticDef_182 k x 0 ^ 8 + coreArithmeticDef_182 k x 3 ^ 8 = coreArithmeticDef_182 k x 1 ^ 8 + coreArithmeticDef_182 k x 2 ^ 8 := by
  fin_cases k <;> simp [coreArithmeticDef_182, core_arithmetic_prop_lem_170] <;>
    first | linear_combination h | linear_combination -h

theorem artin_galois_eq_lem_7102 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (hz : ζ ^ 8 = -1) (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    lin_indep_exists_lem ζ i a 0 ^ 8 + lin_indep_exists_lem ζ i a 3 ^ 8 = lin_indep_exists_lem ζ i a 1 ^ 8 + lin_indep_exists_lem ζ i a 2 ^ 8 := by
  fin_cases i <;> simp [lin_indep_exists_lem]
  · linear_combination h
  · linear_combination h
  · linear_combination h + (a 1 ^ 8 - a 3 ^ 8) * hz

theorem artin_galois_exists_lem_592 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) :
    ComplexAnalyticNs64 a ζ a ∧ (∀ q, ComplexAnalyticNs64 a ζ (complex_analytic_eq_lem_4 a ζ q)) ∧ (∀ b k, ComplexAnalyticNs64 a ζ b → ComplexAnalyticNs64 a ζ (coreArithmeticDef_182 k b)) ∧
    (∀ b, ComplexAnalyticNs64 a ζ b → ∃ (σ : Equiv.Perm (Fin 4)) (e : Fin 4 → ℕ), ∀ j, b j = ζ ^ e j * a (σ j)) ∧
    (ζ ^ 8 = -1 → a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 → ∀ b, ComplexAnalyticNs64 a ζ b →
      b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) := by
  refine ⟨⟨0, 0, by funext j; fin_cases j <;> simp [coreArithmeticDef_182, lin_indep_exists_lem]⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, s⟩
    cases s
    · exact ⟨i, 0, by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, coreArithmeticDef_182]⟩
    · exact ⟨i, 2, by simp [complex_analytic_eq_lem_4, fourCycleEndpoints, coreArithmeticDef_182]⟩
  · rintro b k ⟨i, k', rfl⟩
    obtain ⟨k'', h⟩ := artin_galois_exists_lem_914 k k' (lin_indep_exists_lem ζ i a)
    exact ⟨i, k'', h⟩
  · rintro b ⟨i, k, rfl⟩
    obtain ⟨π, hπ⟩ := artin_galois_eq_lem_4058 (F := F) k
    obtain ⟨σ, e, he⟩ := artin_galois_exists_lem_174 a ζ i
    exact ⟨σ * π, e ∘ π, fun j => by rw [hπ, he]; rfl⟩
  · rintro hz ha b ⟨i, k, rfl⟩
    exact artin_galois_eq_lem_5782 k _ (artin_galois_eq_lem_7102 a ζ i hz ha)

theorem artin_galois_mem_lem_1038 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) :
    (2 : F) ∈ complex_analytic_eq_lem_98 D δ a ζ ∧ (∀ j, a j ∈ complex_analytic_eq_lem_98 D δ a ζ) ∧ (∀ p q, mvpoly_poly_coeff_ne_zero_lem D a p q ∈ complex_analytic_eq_lem_98 D δ a ζ) ∧
    ∀ b, ComplexAnalyticNs64 a ζ b → artinGaloisDef_44 b ∈ complex_analytic_eq_lem_98 D δ a ζ ∧ coreArithmeticDef_576 D δ b ∈ complex_analytic_eq_lem_98 D δ a ζ ∧
      coreArithmeticDef_394 D δ b ∈ complex_analytic_eq_lem_98 D δ a ζ ∧ coreArithmeticDef_1270 D δ b ∈ complex_analytic_eq_lem_98 D δ a ζ ∧
      coreArithmeticDef_1270 D δ ![b 0, b 2, b 1, b 3] ∈ complex_analytic_eq_lem_98 D δ a ζ ∧ ∀ m, polynomial_rings_eq_lem D δ b m ∈ complex_analytic_eq_lem_98 D δ a ζ := by
  refine ⟨by simp [complex_analytic_eq_lem_98], fun j => ?_, fun p q => ?_, fun b hb => ?_⟩
  · simp only [complex_analytic_eq_lem_98, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_ofFn]
    exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
  · simp only [complex_analytic_eq_lem_98, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_ofFn]
    exact Or.inl (Or.inr ⟨p, List.mem_finRange p, q, rfl⟩)
  · obtain ⟨i, k, rfl⟩ := hb
    simp only [complex_analytic_eq_lem_98, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_ofFn]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun m => ?_⟩ <;>
      exact Or.inr ⟨i, List.mem_finRange i, k, List.mem_finRange k, by simp⟩

theorem artin_galois_le_lem_182 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (b : Fin 4 → F) (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) (i j : Fin 4)
    (hij : u (b j) ≤ u (b i)) : u (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ u (b i) ^ 2 := by
  by_cases hi : b i = 0
  · have hj : b j = 0 := by
      rw [hi, Valuation.map_zero] at hij
      exact (Valuation.zero_iff u).mp (le_antisymm hij zero_le)
    simp [mvpoly_poly_coeff_ne_zero_lem, hi, hj]
  · obtain ⟨q, hq⟩ : ∃ q, b j = q * b i := ⟨b j / b i, (div_mul_cancel₀ _ hi).symm⟩
    have hui : u (b i) ≠ 0 := (Valuation.ne_zero_iff u).mpr hi
    have polynomial_rings_eq_lem_774 : u q ≤ 1 := by
      have h1 : u q * u (b i) ≤ u (b i) := by rw [← Valuation.map_mul, ← hq]; exact hij
      calc u q = u q * u (b i) * (u (b i))⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hui, mul_one]
        _ ≤ u (b i) * (u (b i))⁻¹ := mul_le_mul' h1 le_rfl
        _ = 1 := mul_inv_cancel₀ hui
    have matrix_linear_eq_lem_8968 : mvpoly_poly_coeff_ne_zero_lem D b i j = b i ^ 2 * D q := by
      simp only [mvpoly_poly_coeff_ne_zero_lem, hq, Derivation.leibniz, smul_eq_mul]
      ring
    rw [matrix_linear_eq_lem_8968, Valuation.map_mul, Valuation.map_pow]
    calc u (b i) ^ 2 * u (D q) ≤ u (b i) ^ 2 * 1 := mul_le_mul' le_rfl (reg q polynomial_rings_eq_lem_774)
      _ = u (b i) ^ 2 := mul_one _

theorem artin_galois_le_lem_3238 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (b : Fin 4 → F) (μ : Γ) (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1)
    (hb : ∀ j, u (b j) ≤ μ) (i j : Fin 4) : u (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ μ ^ 2 := by
  rcases le_total (u (b j)) (u (b i)) with h | h
  · exact (artin_galois_le_lem_182 D u b reg i j h).trans (pow_le_pow_left' (hb i) 2)
  · have hs : mvpoly_poly_coeff_ne_zero_lem D b i j = -mvpoly_poly_coeff_ne_zero_lem D b j i := by simp only [mvpoly_poly_coeff_ne_zero_lem]; ring
    rw [hs, Valuation.map_neg]
    exact (artin_galois_le_lem_182 D u b reg j i h).trans               (pow_le_pow_left' (hb j) 2)

theorem artin_galois_eq_lem_8140 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b c : Fin 4 → F) (k : Fin 4) :
    mvpolyPolyMvpolyDef D b c k = c (k.succAbove 2) * mvpoly_poly_coeff_ne_zero_lem D b (k.succAbove 0) (k.succAbove 1)
      - c (k.succAbove 1) * mvpoly_poly_coeff_ne_zero_lem D b (k.succAbove 0) (k.succAbove 2)
      + c (k.succAbove 0) * mvpoly_poly_coeff_ne_zero_lem D b (k.succAbove 1) (k.succAbove 2) := by
  simp only [mvpolyPolyMvpolyDef, Matrix.det_fin_three, mvpoly_poly_coeff_ne_zero_lem, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem artin_galois_le_lem_666 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (μ : Γ)
    (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) (del : ∀ g, u (δ g) ≤ u g) (hb : ∀ j, u (b j) ≤ μ) :
    (∀ i j, u (mvpoly_poly_coeff_ne_zero_lem D b i j) ≤ μ ^ 2) ∧ (∀ k, u (mvpolyPolyMvpolyDef D b (δ ∘ b) k) ≤ μ ^ 3) ∧
    u (artinGaloisDef_44 b) ≤ μ ^ 8 := by
  have matrix_linear_eq_lem_8968 := artin_galois_le_lem_3238 D u b μ reg hb
  refine ⟨matrix_linear_eq_lem_8968, fun k => ?_, ?_⟩
  · have ht : ∀ r p q, u (δ (b r) * mvpoly_poly_coeff_ne_zero_lem D b p q) ≤ μ ^ 3 := by
      intro r p q
      rw [Valuation.map_mul]
      calc u (δ (b r)) * u (mvpoly_poly_coeff_ne_zero_lem D b p q) ≤ μ * μ ^ 2 :=
            mul_le_mul' ((del _).trans (hb r)) (matrix_linear_eq_lem_8968 p q)
        _ = μ ^ 3 := (pow_succ' μ 2).symm
    rw [artin_galois_eq_lem_8140]
    simp only [Function.comp_apply]
    exact Valuation.map_add_le u (Valuation.map_sub_le u (ht _ _ _) (ht _ _ _)) (ht _ _ _)
  · simp only [artinGaloisDef_44]
    refine Valuation.map_sub_le u ?_ ?_ <;> rw [Valuation.map_pow] <;>
      exact pow_le_pow_left' (hb _) 8

theorem artin_galois_le_lem_1990 {F : Type} [Field F] (u : Valuation F Γ) {x c n : F} (hc : c ≠ 0)
    (hx : x * c = n) (hn : u n ≤ u c) : u x ≤ 1 := by
  have hpos : 0 < u c := zero_lt_iff.mpr ((Valuation.ne_zero_iff u).mpr hc)
  refine le_of_mul_le_mul_right (a := u c) ?_ hpos
  rw [← Valuation.map_mul, hx, one_mul]
  exact hn

theorem artin_galois_le_lem_2758 {F : Type} [Field F] (u : Valuation F Γ) {x y : F} {s t : Γ}
    (hx : u x ≤ s) (hy : u y ≤ t) : u (x * y) ≤ s * t := by
  rw [Valuation.map_mul]
  exact mul_le_mul' hx hy

theorem artin_galois_le_lem_2518 {F : Type} [Field F] (u : Valuation F Γ) {x : F} {s : Γ}
    (hx : u x ≤ s) (n : ℕ) : u (x ^ n) ≤ s ^ n := by
  rw [Valuation.map_pow]
  exact pow_le_pow_left' hx n

theorem artin_galois_le_lem_190 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (μ : Γ) (h2 : u 2 = 1)
    (hm : ∀ k, u (mvpolyPolyMvpolyDef D b (δ ∘ b) k) ≤ μ ^ 3) (k : Fin 4) : u (polynomial_rings_eq_lem D δ b k) ≤ μ ^ 3 := by
  have h4 : u 4 = 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, Valuation.map_mul, h2, one_mul]
  unfold polynomial_rings_eq_lem
  rw [Valuation.map_mul, h4, one_mul]
  exact hm k

theorem artin_galois_le_lem_3618 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (μ : Γ)
    (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) (del : ∀ g, u (δ g) ≤ u g) (h2 : u 2 = 1)
    (hb : ∀ j, u (b j) ≤ μ) (coeff_ne_zero_of_val_lem : ∀ j, b j ≠ 0) :
    (u (b 0) = μ → u (coreArithmeticDef_394 D δ b * b 0) ≤ 1) ∧ (u (b 2) = μ → u (coreArithmeticDef_1270 D δ b * b 2) ≤ 1) ∧
    ((∀ j, u (b j) = μ) → u (coreArithmeticDef_576 D δ b) ≤ 1) := by
  obtain ⟨matrix_linear_eq_lem_8968, artin_galois_exists_of_submodule_matrix_lem, hbe⟩ := artin_galois_le_lem_666 D u δ b μ reg del hb
  have hmi := artin_galois_le_lem_190 D u δ b μ h2 artin_galois_exists_of_submodule_matrix_lem
  have hb1 : ∀ j, u (b j) ≤ μ ^ 1 := fun j => (pow_one μ).symm ▸ hb j
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun core_arithmetic_eq_lem_7230 => ?_⟩
  · refine artin_galois_le_lem_1990 u (c := b 0 ^ 6) (pow_ne_zero _ (coeff_ne_zero_of_val_lem 0)) (n := polynomial_rings_eq_lem D δ b 0 ^ 2 +
      b 1 * b 2 * mvpoly_poly_coeff_ne_zero_lem D b 1 3 * mvpoly_poly_coeff_ne_zero_lem D b 2 3) ?_ ?_
    · have := coeff_ne_zero_of_val_lem 0
      unfold coreArithmeticDef_394
      field_simp
    · rw [Valuation.map_pow, h0]
      refine Valuation.map_add_le u ?_ ?_
      · have := artin_galois_le_lem_2518 u (hmi 0) 2
        rwa [← pow_mul] at this
      · have := artin_galois_le_lem_2758 u (artin_galois_le_lem_2758 u (artin_galois_le_lem_2758 u (hb1 1) (hb1 2))
          (matrix_linear_eq_lem_8968 1 3)) (matrix_linear_eq_lem_8968 2 3)
        rwa [← pow_add, ← pow_add, ← pow_add] at this
  · refine artin_galois_le_lem_1990 u (c := b 2 ^ 13) (pow_ne_zero _ (coeff_ne_zero_of_val_lem 2)) (n := b 0 ^ 7 *
      polynomial_rings_eq_lem D δ b 2 ^ 2 + mvpoly_poly_coeff_ne_zero_lem D b 1 3 * (b 2 ^ 8 * b 3 * mvpoly_poly_coeff_ne_zero_lem D b 0 1 + artinGaloisDef_44 b * b 0 * mvpoly_poly_coeff_ne_zero_lem D b 1 3))
      ?_ ?_
    · have := coeff_ne_zero_of_val_lem 2
      unfold coreArithmeticDef_1270
      field_simp
    · rw [Valuation.map_pow, h0]
      refine Valuation.map_add_le u ?_ ?_
      · have core_arithmetic_eq_lem_23628 := artin_galois_le_lem_2518 u (hmi 2) 2
        rw [← pow_mul] at core_arithmetic_eq_lem_23628
        have := artin_galois_le_lem_2758 u (artin_galois_le_lem_2518 u (hb 0) 7) core_arithmetic_eq_lem_23628
        rwa [← pow_add] at this
      · have hA := artin_galois_le_lem_2758 u (artin_galois_le_lem_2758 u (artin_galois_le_lem_2518 u (hb 2) 8) (hb1 3))
          (matrix_linear_eq_lem_8968 0 1)
        have hB := artin_galois_le_lem_2758 u (artin_galois_le_lem_2758 u hbe (hb1 0)) (matrix_linear_eq_lem_8968 1 3)
        rw [← pow_add, ← pow_add] at hA hB
        have := artin_galois_le_lem_2758 u (matrix_linear_eq_lem_8968 1 3) (Valuation.map_add_le u hA hB)
        rwa [← pow_add] at this
  · by_cases hz : artinGaloisDef_44 b = 0
    · unfold coreArithmeticDef_576
      rw [hz, zero_mul, zero_mul, zero_div, Valuation.map_zero]
      exact zero_le
    have h_le_hyp_11598 : (2 : F) ≠ 0 := by
      intro h
      rw [h, Valuation.map_zero] at h2
      exact zero_ne_one h2
    have hμ : μ ≠ 0 := by
      rw [← core_arithmetic_eq_lem_7230 1]
      exact (Valuation.ne_zero_iff u).mpr (coeff_ne_zero_of_val_lem 1)
    have val_fld_4140 : u (lam D b) ≤ 1 := by
      refine artin_galois_le_lem_1990 u (c := b 1 * b 3) (mul_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)) (n := mvpoly_poly_coeff_ne_zero_lem D b 3 1)
        ?_ ?_
      · have := coeff_ne_zero_of_val_lem 1
        have := coeff_ne_zero_of_val_lem 3
        unfold lam
        field_simp
      · rw [Valuation.map_mul, core_arithmetic_eq_lem_7230 1, core_arithmetic_eq_lem_7230 3, ← pow_two]
        exact matrix_linear_eq_lem_8968 3 1
    have hg : u (artinGaloisDef_44 b / b 3 ^ 8) ≤ 1 := by
      refine artin_galois_le_lem_1990 u (c := b 3 ^ 8) (pow_ne_zero _ (coeff_ne_zero_of_val_lem 3)) (n := artinGaloisDef_44 b) ?_ ?_
      · have := coeff_ne_zero_of_val_lem 3
        field_simp
      · rw [Valuation.map_pow, core_arithmetic_eq_lem_7230 3]
        exact hbe
    have hh : u (b 1 / b 3) ≤ 1 := by
      rw [Valuation.map_div, core_arithmetic_eq_lem_7230 1, core_arithmetic_eq_lem_7230 3, div_self hμ]
    have hN : u (δ (artinGaloisDef_44 b / b 3 ^ 8) * D (b 1 / b 3) - δ (b 1 / b 3) * D (artinGaloisDef_44 b / b 3 ^ 8))
        ≤ 1 := by
      refine le_trans (Valuation.map_sub u _ _) (max_le ?_ ?_)
      · rw [Valuation.map_mul]
        exact mul_le_one' (le_trans (del _) hg) (reg _ hh)
      · rw [Valuation.map_mul]
        exact mul_le_one' (le_trans (del _) hh) (reg _ hg)
    refine artin_galois_le_lem_1990 u (c := 2 * b 1 ^ 5) (mul_ne_zero h_le_hyp_11598 (pow_ne_zero _ (coeff_ne_zero_of_val_lem 1)))
      (n := lam D b * (δ (artinGaloisDef_44 b / b 3 ^ 8) * D (b 1 / b 3) -
        δ (b 1 / b 3) * D (artinGaloisDef_44 b / b 3 ^ 8)) * b 3 ^ 5) ?_ ?_
    · have := coeff_ne_zero_of_val_lem 1
      have := coeff_ne_zero_of_val_lem 3
      unfold coreArithmeticDef_576 symbol
      generalize δ (artinGaloisDef_44 b / b 3 ^ 8) * D (b 1 / b 3) - δ (b 1 / b 3) * D (artinGaloisDef_44 b / b 3 ^ 8) = N
      field_simp
    · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
        Valuation.map_pow, h2, core_arithmetic_eq_lem_7230 1, core_arithmetic_eq_lem_7230 3, one_mul]
      calc u (lam D b) * u _ * μ ^ 5 ≤ 1 * 1 * μ ^ 5 :=
            mul_le_mul' (mul_le_mul' val_fld_4140 hN) le_rfl
        _ = μ ^ 5 := by rw [one_mul, one_mul]

theorem abs_lt_lem_208 (r : ℝ) (n : ℤ) (k : ℕ) : mk r n ^ k = mk (k * r) (k * n) := by
  induction k with
  | zero => rw [pow_zero, artin_galois_ne_zero_lem_10]; simp
  | succ k ih =>
    rw [pow_succ, ih, artin_galois_eq_lem_122]
    push_cast
    congr 1 <;> ring

theorem artin_galois_ne_zero_lem_148 {x : Γ} (h : x ^ 8 = 1) : x = 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨r, n, rfl⟩ := submodule_inj_eq_lem hx
  rw [abs_lt_lem_208, artin_galois_ne_zero_lem_10] at h
  have h1 := congrArg matrixLinearDef_900 h
  have h2 := congrArg IsPolynomialRingsIffPred48 h
  simp only [artin_galois_eq_lem_9110, artin_galois_ne_zero_lem_282] at h1 h2
  push_cast at h1 h2
  have hr : r = 0 := by linarith
  have hn : n = 0 := by omega
  rw [hr, hn, artin_galois_ne_zero_lem_10]

theorem artin_galois_eq_lem_3082 {F : Type} [Field F] (v : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) :
    v ζ = 1 := by
  apply artin_galois_ne_zero_lem_148
  rw [← map_pow, hz, Valuation.map_neg, map_one]

theorem artin_galois_eq_lem_10534 {F : Type} [Field F] (v : Valuation F Γ) {ζ : F} (hz : v ζ = 1)
    {a b : Fin 4 → F} {σ : Equiv.Perm (Fin 4)} {e : Fin 4 → ℕ}
    (he : ∀ j, b j = ζ ^ e j * a (σ j)) (j : Fin 4) : v (b j) = v (a (σ j)) := by
  rw [he, map_mul, map_pow, hz, one_pow, one_mul]

theorem artin_galois_eq_lem_1106 {F : Type} [Field F] (v : Valuation F Γ) {a b : Fin 4 → F}
    (σ : Equiv.Perm (Fin 4)) (core_arithmetic_eq_lem_15176 : ∀ j, v (b j) = v (a (σ j))) : norm_le_lem v b = norm_le_lem v a := by
  unfold norm_le_lem
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    rw [core_arithmetic_eq_lem_15176]
    exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun j _ => ?_
    have := Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ (σ.symm j))
    simpa [core_arithmetic_eq_lem_15176] using this

theorem artin_galois_mem_lem_1076 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) {x y : F} (hx : x ∈ complex_analytic_eq_lem_98 D δ a ζ)
    (hy : y ∈ complex_analytic_eq_lem_98 D δ a ζ) : x / y ∈ sum_eq_lem_2612 D δ a ζ ∧ x * y ∈ sum_eq_lem_2612 D δ a ζ := by
  obtain ⟨h1, -, hmul, hinv, hmono⟩ := artin_galois_le_lem_3210 (complex_analytic_eq_lem_98 D δ a ζ)
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact hmono 2 200 _ (by norm_num) (hmul 1 1 _ _ (h1 x hx) (hinv 1 _ (h1 y hy)))
  · exact hmono 2 200 _ (by norm_num) (hmul 1 1 _ _ (h1 x hx) (h1 y hy))

theorem artin_galois_iff_lem_466 {F : Type} [Field F] (v : Valuation F Γ) {x y : F} (hy : y ≠ 0) :
    v (x / y) ≤ 1 ↔ v x ≤ v y := by
  have hvy : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
  rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr hvy)]

theorem artin_galois_ne_zero_lem_196 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : ConvexMeasureNs30 D w u δ a z) (b : Fin 4 → F) (hb : ComplexAnalyticNs64 a (algebraMap K F z) b) :
    (∀ j, b j ≠ 0) ∧ b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 ∧ norm_le_lem w b = norm_le_lem w a ∧
    norm_le_lem u b = norm_le_lem u a ∧ norm_le_lem u a ≠ 0 ∧ (∀ j j', w (b j) ≤ w (b j') → u (b j) ≤ u (b j')) ∧
    (∀ j j', j ≠ j' → max (u (b j)) (u (b j')) = norm_le_lem u a) ∧ u 2 = 1 ∧ IsPolynomialRingsIffPred48 (w 4) = 0 ∧ w 4 ≠ 0 := by
  set ζ := algebraMap K F z with h_step_hyp_40152
  have h_le_hyp_11242 : ζ ^ 8 = -1 := by rw [h_step_hyp_40152, ← map_pow, h.matrix_eq_zero_lem_78, map_neg, map_one]
  obtain ⟨-, -, -, h_step_hyp_4030, h_val_hyp_110⟩ := artin_galois_exists_lem_592 a ζ
  obtain ⟨σ, e, he⟩ := h_step_hyp_4030 b hb
  have prop_fld_972 : ζ ≠ 0 := by
    intro h0
    rw [h0] at h_le_hyp_11242
    norm_num at h_le_hyp_11242
  have hw := artin_galois_eq_lem_10534 w (artin_galois_eq_lem_3082 w h_le_hyp_11242) he
  have hu := artin_galois_eq_lem_10534 u (artin_galois_eq_lem_3082 u h_le_hyp_11242) he
  obtain ⟨h2g, h_le_hyp_8424, -, -⟩ := artin_galois_mem_lem_1038 D δ a ζ
  have hK : ∀ c : K, c ≠ 0 → algebraMap K F c ≠ 0 := fun c hc =>
    (map_ne_zero_iff _ (algebraMap K F).injective).mpr hc
  have h4 : (4 : F) ≠ 0 := by
    have := hK 4 (by norm_num)
    rwa [map_ofNat] at this
  have matrix_linear_le_lem_796 : ∀ c : K, c ≠ 0 → u (algebraMap K F c) = 1 := by
    intro c hc
    have coeff_ne_zero_of_val_lem : u (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff u).mpr (hK c hc)
    rw [artin_galois_eq_lem_10274 coeff_ne_zero_of_val_lem, h.place.1, h.place.2 c, neg_zero, artin_galois_ne_zero_lem_10]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [he j]
    exact mul_ne_zero (pow_ne_zero _ prop_fld_972) (h.IsSubmoduleMatrixMatrixIffPred.ne _)
  · exact h_val_hyp_110 h_le_hyp_11242 h.IsSubmoduleMatrixMatrixIffPred.eq b hb
  · exact artin_galois_eq_lem_1106 w σ hw
  · exact artin_galois_eq_lem_1106 u σ hu
  · intro h0
    have hle : u (a 0) ≤ norm_le_lem u a := Finset.le_sup (f := fun i => u (a i)) (Finset.mem_univ 0)
    rw [h0, le_zero_iff, Valuation.zero_iff] at hle
    exact h.IsSubmoduleMatrixMatrixIffPred.ne 0 hle
  · intro j j' h_step_hyp_38906
    rw [hw, hw] at h_step_hyp_38906
    rw [hu, hu]
    have coeff_ne_zero_of_val_lem := h.IsSubmoduleMatrixMatrixIffPred.ne (σ j')
    have hmem := (artin_galois_mem_lem_1076 D δ a ζ (h_le_hyp_8424 (σ j)) (h_le_hyp_8424 (σ j'))).1
    have hs := (h.prop_fld_1612 _ hmem).2 ((artin_galois_iff_lem_466 w coeff_ne_zero_of_val_lem).mpr h_step_hyp_38906)
    exact (artin_galois_iff_lem_466 u coeff_ne_zero_of_val_lem).mp hs
  · intro j j' h_step_hyp_38906
    rw [hu, hu]
    exact h.val_fld_1104 u h.place (σ j) (σ j') (σ.injective.ne h_step_hyp_38906)
  · have := matrix_linear_le_lem_796 2 two_ne_zero
    rwa [map_ofNat] at this
  · have hmem : (4 : F) ∈ sum_eq_lem_2612 D δ a ζ := by
      rw [show (4 : F) = 2 * 2 by norm_num]
      exact (artin_galois_mem_lem_1076 D δ a ζ h2g h2g).2
    rw [(h.prop_fld_1612 4 hmem).1]
    have := matrix_linear_le_lem_796 4 (by norm_num)
    rw [map_ofNat] at this
    rw [this, artin_galois_ne_zero_lem_10, artin_galois_ne_zero_lem_282, neg_zero]
  · exact (Valuation.ne_zero_iff w).mpr h4

theorem artin_galois_eq_lem_7266 {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    {z : K} (hz : z ^ 8 = -1) : v (algebraMap K F z) = 1 := by
  have h_dvd_hyp_98 : v (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg, Valuation.map_one]
  rcases lt_trichotomy (v (algebraMap K F z)) 1 with h | h | h
  · exact absurd h_dvd_hyp_98 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h_dvd_hyp_98 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem artin_galois_eq_lem_8460 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (n : ℕ) (x : F) : D (algebraMap K F z ^ n * x) = algebraMap K F z ^ n * D x := by
  rw [← map_pow, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
    smul_eq_mul]

theorem abs_le_lem_1610 {F : Type} [Field F] (L : List F) (N : ℕ) (g : F)
    (hg : g ∈ IsPolynomialRingsLePred30 N L) : ∀ k : ℕ, g ^ k ∈ IsPolynomialRingsLePred30 (k * N) L
  | 0 => by simpa using (artin_galois_le_lem_3210 L).2.1
  | k + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (artin_galois_le_lem_3210 L).2.2.1 _ _ _ _ (abs_le_lem_1610 L N g hg k) hg

theorem artin_galois_prop_lem_510 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w u : Valuation F Γ) (T : Set F) (hP : Place K u)
    (hs : ∀ g ∈ T, IsPolynomialRingsIffPred48 (w g) = IsPolynomialRingsIffPred48 (u g) ∧ (w g ≤ 1 → u g ≤ 1)) {g c : F} (hg : g ∈ T)
    (hw : w c = 1) (hu : u c = 1) : IsCoreArithmeticEqZeroPred18 w u (g * c) := by
  simp only [IsCoreArithmeticEqZeroPred18, map_mul, hw, hu, mul_one]
  refine ⟨(hs g hg).1, fun h1 => ?_⟩
  by_cases h0 : u g = 0
  · have : g = 0 := (Valuation.zero_iff u).mp h0
    rw [this, map_zero]
    simp [IsPolynomialRingsIffPred48]
  · rw [(hs g hg).1]
    exact (ideal_val_iff_of_fin_place_lem h0 (hP.1 g)).mp h1

theorem artin_galois_prop_lem_518 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : ConvexMeasureNs30 D w u δ a z) (b : Fin 4 → F) (hb : ComplexAnalyticNs64 a (algebraMap K F z) b) :
    (∀ j j', IsCoreArithmeticEqZeroPred18 w u (b j / b j')) ∧ (∀ p q j, IsCoreArithmeticEqZeroPred18 w u (mvpoly_poly_coeff_ne_zero_lem D b p q / b j ^ 2)) ∧
    (∀ j, IsCoreArithmeticEqZeroPred18 w u (artinGaloisDef_44 b / b j ^ 8)) ∧ (∀ m j, IsCoreArithmeticEqZeroPred18 w u (polynomial_rings_eq_lem D δ b m / b j ^ 3)) ∧
    (∀ j, IsCoreArithmeticEqZeroPred18 w u (coreArithmeticDef_394 D δ b * b j)) ∧ (∀ j, IsCoreArithmeticEqZeroPred18 w u (coreArithmeticDef_1270 D δ b * b j)) ∧
    (∀ j, IsCoreArithmeticEqZeroPred18 w u (coreArithmeticDef_1270 D δ ![b 0, b 2, b 1, b 3] * b j)) ∧ IsCoreArithmeticEqZeroPred18 w u (coreArithmeticDef_576 D δ b) := by
  set ζ := algebraMap K F z with hζ
  obtain ⟨σ, e, he⟩ := (artin_galois_exists_lem_592 a ζ).2.2.2.1 b hb
  have hC := artin_galois_mem_lem_1038 D δ a ζ
  have hA := artin_galois_le_lem_3210 (complex_analytic_eq_lem_98 D δ a ζ)
  have g1 : ∀ x, x ∈ complex_analytic_eq_lem_98 D δ a ζ → x ∈ IsPolynomialRingsLePred30 1 (complex_analytic_eq_lem_98 D δ a ζ) := hA.1
  have fin : ∀ N g, N ≤ 200 → g ∈ IsPolynomialRingsLePred30 N (complex_analytic_eq_lem_98 D δ a ζ) → g ∈ sum_eq_lem_2612 D δ a ζ :=
    fun N g hN hg => hA.2.2.2.2 N 200 g hN hg
  have S : ∀ g c, g ∈ sum_eq_lem_2612 D δ a ζ → w c = 1 → u c = 1 → IsCoreArithmeticEqZeroPred18 w u (g * c) :=
    fun g c hg hw hu => artin_galois_prop_lem_510 w u _ h.place h.prop_fld_1612 hg hw hu
  have hr : ∀ v : Valuation F Γ, v ζ = 1 := fun v => artin_galois_eq_lem_7266 v h.matrix_eq_zero_lem_78
  have hDz : ∀ (n : ℕ) (x : F), D (ζ ^ n * x) = ζ ^ n * D x := fun n x => artin_galois_eq_lem_8460 D z n x
  have mul := hA.2.2.1
  have inv := hA.2.2.2.1
  have tensorPower := abs_le_lem_1610 (complex_analytic_eq_lem_98 D δ a ζ)
  have ga : ∀ j, a j ∈ IsPolynomialRingsLePred30 1 (complex_analytic_eq_lem_98 D δ a ζ) := fun j => g1 _ (hC.2.1 j)
  have hc := hC.2.2.2 b hb
  refine ⟨fun j j' => ?_, fun p q j => ?_, fun j => ?_, fun m j => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_, ?_⟩
  · have : b j / b j' = (a (σ j) * (a (σ j'))⁻¹) * (ζ ^ e j * (ζ ^ e j')⁻¹) := by
      simp only [he]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (ga _) (inv _ _ (ga _))))
      (by simp [hr]) (by simp [hr])
  · have : mvpoly_poly_coeff_ne_zero_lem D b p q / b j ^ 2 =
        (mvpoly_poly_coeff_ne_zero_lem D a (σ p) (σ q) * (a (σ j) ^ 2)⁻¹) * (ζ ^ e p * ζ ^ e q * ((ζ ^ e j) ^ 2)⁻¹) := by
      simp only [mvpoly_poly_coeff_ne_zero_lem, he, hDz]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ (hC.2.2.1 _ _))
      (inv _ _ (tensorPower 1 _ (ga _) 2)))) (by simp [hr]) (by simp [hr])
  · have : artinGaloisDef_44 b / b j ^ 8 = (artinGaloisDef_44 b * (a (σ j) ^ 8)⁻¹) * ((ζ ^ e j) ^ 8)⁻¹ := by
      rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.1)
      (inv _ _ (tensorPower 1 _ (ga _) 8)))) (by simp [hr]) (by simp [hr])
  · have : polynomial_rings_eq_lem D δ b m / b j ^ 3 = (polynomial_rings_eq_lem D δ b m * (a (σ j) ^ 3)⁻¹) * ((ζ ^ e j) ^ 3)⁻¹ := by
      rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ (hc.2.2.2.2.2 m))
      (inv _ _ (tensorPower 1 _ (ga _) 3)))) (by simp [hr]) (by simp [hr])
  · have : coreArithmeticDef_394 D δ b * b j = (coreArithmeticDef_394 D δ b * a (σ j)) * ζ ^ e j := by rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.2.2.1)         (ga _)))
      (by simp [hr]) (by simp [hr])
  · have : coreArithmeticDef_1270 D δ b * b j = (coreArithmeticDef_1270 D δ b * a (σ j)) * ζ ^ e j := by rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.2.2.2.1)       (ga _)))
      (by simp [hr]) (by simp [hr])
  · have : coreArithmeticDef_1270 D δ ![b 0, b 2, b 1, b 3] * b j =
        (coreArithmeticDef_1270 D δ ![b 0, b 2, b 1, b 3] * a (σ j)) * ζ ^ e j := by rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.2.2.2.2.1) (ga _)))
      (by simp [hr]) (by simp [hr])
  · rw [← mul_one (coreArithmeticDef_576 D δ b)]
    exact S _ _ (fin _ _ (by norm_num) (g1 _ hc.2.1)) (by simp) (by simp)

theorem artin_galois_exists_lem_678 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : ConvexMeasureNs30 D w u δ a z) (b : Fin 4 → F) (hb : ComplexAnalyticNs64 a (algebraMap K F z) b) :
    ∃ linear_recurrence_eq_lem_476, w (b linear_recurrence_eq_lem_476) = norm_le_lem w b ∧ u (b linear_recurrence_eq_lem_476) = norm_le_lem u a ∧ ∀ j, u (b j) ≤ norm_le_lem u a := by
  obtain ⟨_, _, _, hu, _, h_step_hyp_30152, _⟩ := artin_galois_ne_zero_lem_196 D w u δ a z h b hb
  obtain ⟨linear_recurrence_eq_lem_476, -, core_arithmetic_exists_lem_758⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (b i))
  have hle : ∀ j, u (b j) ≤ norm_le_lem u a := fun j => by
    rw [← hu]
    exact Finset.le_sup (f := fun i => u (b i)) (Finset.mem_univ j)
  refine ⟨linear_recurrence_eq_lem_476, core_arithmetic_exists_lem_758.symm, le_antisymm (hle linear_recurrence_eq_lem_476) ?_, hle⟩
  rw [← hu]
  show Finset.univ.sup (fun i => u (b i)) ≤ u (b linear_recurrence_eq_lem_476)
  refine Finset.sup_le fun j _ => h_step_hyp_30152 j linear_recurrence_eq_lem_476 ?_
  exact le_of_le_of_eq (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)) core_arithmetic_exists_lem_758

theorem artin_galois_le_lem_932 {F : Type} [Field F] (w u : Valuation F Γ) (b : Fin 4 → F) (μ : Γ)
    (linear_recurrence_eq_lem_476 : Fin 4) (n : ℕ) (g : F) (hw : w (b linear_recurrence_eq_lem_476) = norm_le_lem w b) (hu : u (b linear_recurrence_eq_lem_476) = μ) (hμ : μ ≠ 0)
    (hg : u g ≤ μ ^ n) (hs : IsCoreArithmeticEqZeroPred18 w u (g / b linear_recurrence_eq_lem_476 ^ n)) : 0 ≤ IsPolynomialRingsIffPred48 (w g / norm_le_lem w b ^ n) := by
  rw [← hw, ← Valuation.map_pow, ← Valuation.map_div]
  refine hs.2 ?_
  rw [Valuation.map_div, Valuation.map_pow, hu]
  exact (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero n hμ))).mpr hg

theorem artin_galois_ne_zero_lem_552 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : ConvexMeasureNs30 D w u δ a z) (b : Fin 4 → F) (hb : ComplexAnalyticNs64 a (algebraMap K F z) b) :
    0 ≤ IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D w b) ∧ IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred w b) = 0 ∧ IsCoreArithmeticEqPred w b ≠ 0 ∧ 0 ≤ IsPolynomialRingsIffPred48 (polynomial_rings_eq_lem_2 D w b) ∧
    0 ≤ IsPolynomialRingsIffPred48 (absDef w b) ∧ 0 ≤ IsPolynomialRingsIffPred48 (suppCoeffSumDef_2 D w b) := by
  obtain ⟨coeff_ne_zero_of_val_lem, _, _, _, hμ, h_step_hyp_30152, hmax, _⟩ := artin_galois_ne_zero_lem_196 D w u δ a z h b hb
  obtain ⟨log_height_finrank_le_lem_62, matrix_linear_eq_lem_8968, hbe, _⟩ := artin_galois_prop_lem_518 D w u δ a z h b hb
  obtain ⟨linear_recurrence_eq_lem_476, hw, hu, hle⟩ := artin_galois_exists_lem_678 D w u δ a z h b hb
  obtain ⟨val_fld_5152, -, h_le_hyp_11256⟩ := artin_galois_le_lem_666 D u δ b (norm_le_lem u a) h.reg h.del hle
  have hP : ∀ p q, 0 ≤ IsPolynomialRingsIffPred48 (w (mvpoly_poly_coeff_ne_zero_lem D b p q) / norm_le_lem w b ^ 2) := fun p q =>
    artin_galois_le_lem_932 w u b _ linear_recurrence_eq_lem_476 2 _ hw hu hμ (val_fld_5152 p q) (matrix_linear_eq_lem_8968 p q linear_recurrence_eq_lem_476)
  have hem : ∃ j, w (b j) = max (w (b 0)) (w (b 1)) ∧ u (b j) = norm_le_lem u a := by
    rcases le_total (w (b 0)) (w (b 1)) with matrix_linear_le_lem_662 | h_step_hyp_48100
    · refine ⟨1, (max_eq_right matrix_linear_le_lem_662).symm, ?_⟩
      have := hmax 0 1 (by decide)
      rwa [max_eq_right (h_step_hyp_30152 0 1 matrix_linear_le_lem_662)] at this
    · refine ⟨0, (max_eq_left h_step_hyp_48100).symm, ?_⟩
      have := hmax 0 1 (by decide)
      rwa [max_eq_left (h_step_hyp_30152 1 0 h_step_hyp_48100)] at this
  obtain ⟨j, hj, h_val_hyp_190⟩ := hem
  have h_step_hyp_3646 : IsCoreArithmeticEqPred w b = w (b j / b linear_recurrence_eq_lem_476) := by
    show max (w (b 0)) (w (b 1)) / norm_le_lem w b = _
    rw [Valuation.map_div, hw, hj]
  refine ⟨?_, ?_, ?_, ?_, artin_galois_le_lem_932 w u b _ linear_recurrence_eq_lem_476 8 _ hw hu hμ h_le_hyp_11256 (hbe linear_recurrence_eq_lem_476), hP 0 1⟩
  · obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2))
    show 0 ≤ IsPolynomialRingsIffPred48 ((Finset.univ.sup fun q : Fin 4 × Fin 4 => w (mvpoly_poly_coeff_ne_zero_lem D b q.1 q.2)) / norm_le_lem w b ^ 2)
    rw [hq]
    exact hP q.1 q.2
  · rw [h_step_hyp_3646, (log_height_finrank_le_lem_62 j linear_recurrence_eq_lem_476).1, Valuation.map_div, h_val_hyp_190, hu, div_self hμ, artin_galois_ne_zero_lem_10, artin_galois_ne_zero_lem_282, neg_zero]
  · rw [h_step_hyp_3646]
    exact (Valuation.ne_zero_iff w).mpr (div_ne_zero (coeff_ne_zero_of_val_lem j) (coeff_ne_zero_of_val_lem linear_recurrence_eq_lem_476))
  · show 0 ≤ IsPolynomialRingsIffPred48 (max (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) / norm_le_lem w b ^ 2)
    rcases max_choice (w (mvpoly_poly_coeff_ne_zero_lem D b 0 1)) (w (mvpoly_poly_coeff_ne_zero_lem D b 2 3)) with hm | hm <;> rw [hm]
    · exact hP 0 1
    · exact hP 2 3

theorem artin_galois_exists_lem_42 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    ∃ j, w (b j) = norm_le_lem w b := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (b i))
  exact ⟨j, hj.symm⟩

theorem artin_galois_eq_lem_888 {F : Type} [Field F] (w u : Valuation F Γ) (b : Fin 4 → F)
    (hmono : ∀ j j', w (b j) ≤ w (b j') → u (b j) ≤ u (b j')) (ideal_zmod_eventually_lem : Fin 4)
    (hj0 : w (b ideal_zmod_eventually_lem) = norm_le_lem w b) : u (b ideal_zmod_eventually_lem) = norm_le_lem u b := by
  apply le_antisymm
  · exact Finset.le_sup (f := fun i => u (b i)) (Finset.mem_univ ideal_zmod_eventually_lem)
  · refine Finset.sup_le fun j _ => hmono j ideal_zmod_eventually_lem ?_
    rw [hj0]
    exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem artin_galois_eq_lem_9012 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h_val_hyp_110 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h0 : w (b 0) ≠ norm_le_lem w b)
    (h2 : w (b 2) ≠ norm_le_lem w b) : w (b 1) = norm_le_lem w b := by
  have hle : ∀ j, w (b j) ≤ norm_le_lem w b := fun j =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)
  by_contra h1
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ := artin_galois_exists_lem_42 w b
  have h3 : w (b 3) = norm_le_lem w b := by
    fin_cases ideal_zmod_eventually_lem
    exacts [absurd hj0 h0, absurd hj0 h1, absurd hj0 h2, hj0]
  have convexMeasureDef_642 : w (b 0) < norm_le_lem w b := lt_of_le_of_ne (hle 0) h0
  have l1 : w (b 1) < norm_le_lem w b := lt_of_le_of_ne (hle 1) h1
  have sqrtNormIntegralDef : w (b 2) < norm_le_lem w b := lt_of_le_of_ne (hle 2) h2
  have e1 : w (b 0 ^ 8 + b 3 ^ 8) = norm_le_lem w b ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, h3]
    rw [map_pow, map_pow, h3]
    exact pow_lt_pow_left₀ convexMeasureDef_642 zero_le (by norm_num)
  have e2 : w (b 1 ^ 8 + b 2 ^ 8) < norm_le_lem w b ^ 8 := by
    apply Valuation.map_add_lt
    · rw [map_pow]; exact pow_lt_pow_left₀ l1 zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ sqrtNormIntegralDef zero_le (by norm_num)
  rw [h_val_hyp_110] at e1
  exact absurd e1 (ne_of_lt e2)

theorem artin_galois_le_lem_2960 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : ConvexMeasureNs30 D w u δ a z) (b : Fin 4 → F) (hb : ComplexAnalyticNs64 a (algebraMap K F z) b) :
    (∀ k, 0 ≤ IsPolynomialRingsIffPred48 (mvpolyPolySumDef_62 D w δ b k)) ∧ 0 ≤ IsPolynomialRingsIffPred48 (derivDef_100 D w δ b) := by
  obtain ⟨coeff_ne_zero_of_val_lem, h_val_hyp_110, -, h_eq_hyp_2426, h_le_hyp_14736, hmono, -, hu2, -, -⟩ := artin_galois_ne_zero_lem_196 D w u δ a z h b hb
  obtain ⟨-, -, -, h_step_hyp_20070, h_mem_hyp_440, h_step_hyp_18880, h_step_hyp_33104, -⟩ := artin_galois_prop_lem_518 D w u δ a z h b hb
  have hbu : ∀ j, u (b j) ≤ norm_le_lem u b := fun j =>
    Finset.le_sup (f := fun i => u (b i)) (Finset.mem_univ j)
  have hE := artin_galois_le_lem_3618 D u δ b (norm_le_lem u b) h.reg h.del hu2 hbu coeff_ne_zero_of_val_lem
  constructor
  · intro k
    obtain ⟨ideal_zmod_eventually_lem, hj0⟩ := artin_galois_exists_lem_42 w b
    have h_eq_hyp_8794 := artin_galois_eq_lem_888 w u b hmono ideal_zmod_eventually_lem hj0
    have hD := (artin_galois_le_lem_666 D u δ b (norm_le_lem u b) h.reg h.del hbu).2.1 k
    have h_lt_hyp_562 : u 4 = 1 := by
      have h4 : (4 : F) = 2 * 2 := by norm_num
      rw [h4, map_mul, hu2, one_mul]
    have hle : u (polynomial_rings_eq_lem D δ b k / b ideal_zmod_eventually_lem ^ 3) ≤ 1 := by
      rw [map_div₀, map_pow, h_eq_hyp_8794, polynomial_rings_eq_lem, map_mul, h_lt_hyp_562, one_mul]
      exact div_le_one_of_le₀ hD zero_le
    have hk := (h_step_hyp_20070 k ideal_zmod_eventually_lem).2 hle
    rw [map_div₀, map_pow, hj0] at hk
    exact hk
  · unfold derivDef_100
    split_ifs with hA hB
    · have hk := (h_mem_hyp_440 0).2 (hE.1 (artin_galois_eq_lem_888 w u b hmono 0 hA))
      rw [map_mul, hA, mul_comm] at hk
      exact hk
    · have hk := (h_step_hyp_18880 2).2 (hE.2.1 (artin_galois_eq_lem_888 w u b hmono 2 hB))
      rw [map_mul, hB, mul_comm] at hk
      exact hk
    · have hw1 := artin_galois_eq_lem_9012 w b h_val_hyp_110 hA hB
      have hb' : ∀ j, u (![b 0, b 2, b 1, b 3] j) ≤ norm_le_lem u b := by
        intro j
        fin_cases j <;> simp [hbu]
      have hne' : ∀ j, ![b 0, b 2, b 1, b 3] j ≠ 0 := by
        intro j
        fin_cases j <;> simp [coeff_ne_zero_of_val_lem]
      have h_exp_le_hyp_114 := artin_galois_le_lem_3618 D u δ ![b 0, b 2, b 1, b 3] (norm_le_lem u b) h.reg h.del hu2 hb' hne'
      have hu1 : u (b 1) = norm_le_lem u b := artin_galois_eq_lem_888 w u b hmono 1 hw1
      have hle : u (coreArithmeticDef_1270 D δ ![b 0, b 2, b 1, b 3] * b 1) ≤ 1 := h_exp_le_hyp_114.2.1 hu1
      have hk := (h_step_hyp_33104 1).2 hle
      rw [map_mul, hw1, mul_comm] at hk
      exact hk

theorem artin_galois_eq_lem_5880 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    norm_le_lem v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ _)

theorem artin_galois_eq_lem_8322 {F : Type} [Field F] (v : Valuation F Γ) (x y : F)
    (h : v (x ^ 8 - y ^ 8) < max (v x) (v y) ^ 8) : v x = v y := by
  by_contra coeff_ne_zero_of_val_lem
  rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hlt | hlt
  · have h_dvd_hyp_98 : v (x ^ 8) < v (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h_dvd_hyp_98, map_pow, max_eq_right hlt.le] at h
    exact lt_irrefl _ h
  · have h_dvd_hyp_98 : v (y ^ 8) < v (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_dvd_hyp_98, map_pow, max_eq_left hlt.le] at h
    exact lt_irrefl _ h

theorem artin_galois_le_lem_2026 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : ConvexMeasureNs30 D w u δ a z) (b : Fin 4 → F) (hb : ComplexAnalyticNs64 a (algebraMap K F z) b) :
    CombinatoricsGraphNs72 D w δ b → absDef w b < IsCoreArithmeticEqPred w b ^ 8 → 0 ≤ IsPolynomialRingsIffPred48 (w (coreArithmeticDef_576 D δ b)) := by
  intro hR hnb
  obtain ⟨coeff_ne_zero_of_val_lem, h_val_hyp_110, -, -, -, hmono, hmax, hu2, -, -⟩ := artin_galois_ne_zero_lem_196 D w u δ a z h b hb
  have hw0 : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (coeff_ne_zero_of_val_lem 0)
  have hN : norm_le_lem w b ≠ 0 := by
    have hle : w (b 0) ≤ norm_le_lem w b := by
      rw [artin_galois_eq_lem_5880]; exact le_max_of_le_left (le_max_left _ _)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hw0) hle)
  have val_fld_4070 : 0 < norm_le_lem w b ^ 8 := pow_pos (zero_lt_iff.mpr hN) 8
  have hbe : w (artinGaloisDef_44 b) < max (w (b 0)) (w (b 1)) ^ 8 := by
    unfold absDef IsCoreArithmeticEqPred at hnb
    rw [div_pow] at hnb
    exact (div_lt_div_iff_of_pos_right val_fld_4070).mp hnb
  have matrix_linear_le_lem_662 : w (b 0) = w (b 1) := artin_galois_eq_lem_8322 w _ _ hbe
  have h_step_hyp_8156 : max (w (b 2)) (w (b 3)) = norm_le_lem w b := by
    unfold CombinatoricsGraphNs72 at hR
    split_ifs at hR with hem
    · unfold IsCoreArithmeticEqPred at hem
      rw [div_lt_one₀ (zero_lt_iff.mpr hN), artin_galois_eq_lem_5880] at hem
      rw [artin_galois_eq_lem_5880]
      have hP : max (w (b 0)) (w (b 1)) < max (w (b 2)) (w (b 3)) := by
        rcases lt_max_iff.mp hem with h' | h'
        · exact absurd h' (lt_irrefl _)
        · exact h'
      exact (max_eq_right hP.le).symm
    · have h_step_hyp_34094 : norm_le_lem w (core_arithmetic_prop_lem_170 b) = norm_le_lem w b := by
        rw [artin_galois_eq_lem_5880, artin_galois_eq_lem_5880]
        simp only [core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        exact max_comm _ _
      have hA := hR.1
      unfold IsCoreArithmeticEqPred at hA
      rw [h_step_hyp_34094, div_eq_one_iff_eq hN] at hA
      simpa only [core_arithmetic_prop_lem_170, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hA
  have h23 : w (b 2) = w (b 3) := by
    apply artin_galois_eq_lem_8322 w
    have h_step_hyp_46502 : artinGaloisDef_44 b = b 2 ^ 8 - b 3 ^ 8 := by unfold artinGaloisDef_44; linear_combination h_val_hyp_110
    rw [← h_step_hyp_46502, h_step_hyp_8156]
    have hM : max (w (b 0)) (w (b 1)) ≤ norm_le_lem w b := by rw [artin_galois_eq_lem_5880]; exact le_max_left _ _
    exact lt_of_lt_of_le hbe (pow_le_pow_left₀ zero_le hM 8)
  have h_step_hyp_8426 : u (b 0) = u (b 1) := le_antisymm (hmono 0 1 matrix_linear_le_lem_662.le) (hmono 1 0 matrix_linear_le_lem_662.ge)
  have h_le_hyp_4616 : u (b 2) = u (b 3) := le_antisymm (hmono 2 3 h23.le) (hmono 3 2 h23.ge)
  have h_eq_hyp_6922 := hmax 0 1 (by decide)
  have h_sum_mem_hyp_66 := hmax 2 3 (by decide)
  rw [← h_step_hyp_8426, max_self] at h_eq_hyp_6922
  rw [← h_le_hyp_4616, max_self] at h_sum_mem_hyp_66
  have core_arithmetic_eq_lem_7230 : ∀ j, u (b j) = norm_le_lem u a := by
    intro j
    fin_cases j
    exacts [h_eq_hyp_6922, h_step_hyp_8426 ▸ h_eq_hyp_6922, h_sum_mem_hyp_66, h_le_hyp_4616 ▸ h_sum_mem_hyp_66]
  have hE := (artin_galois_le_lem_3618 D u δ b (norm_le_lem u a) h.reg h.del hu2 (fun j => (core_arithmetic_eq_lem_7230 j).le) coeff_ne_zero_of_val_lem).2.2 core_arithmetic_eq_lem_7230
  exact (artin_galois_prop_lem_518 D w u δ a z h b hb).2.2.2.2.2.2.2.2 hE

theorem artin_galois_eq_zero_lem_966 : IsPolynomialRingsIffPred48 (0 : Γ) = 0 := by simp [IsPolynomialRingsIffPred48]

theorem artin_galois_ne_zero_lem_612 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by rw [artin_galois_ne_zero_lem_10, artin_galois_ne_zero_lem_282, neg_zero]

theorem artin_galois_eq_lem_3896 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : IsPolynomialRingsIffPred48 (x * y) = IsPolynomialRingsIffPred48 x + IsPolynomialRingsIffPred48 y :=
  (artin_galois_eq_lem_384 hx hy).2

theorem artin_galois_eq_zero_lem_258 (x : Γ) : IsPolynomialRingsIffPred48 x⁻¹ = -IsPolynomialRingsIffPred48 x := by
  by_cases hx : x = 0
  · rw [hx, inv_zero, artin_galois_eq_zero_lem_966, neg_zero]
  have h1 := artin_galois_eq_lem_3896 hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, artin_galois_ne_zero_lem_612] at h1
  omega

theorem abs_eq_zero_lem_414 (x : Γ) (n : ℕ) : IsPolynomialRingsIffPred48 (x ^ n) = n * IsPolynomialRingsIffPred48 x := by
  by_cases hx : x = 0
  · subst hx
    rcases n with _ | n
    · rw [pow_zero, artin_galois_ne_zero_lem_612, artin_galois_eq_zero_lem_966, mul_zero]
    · rw [zero_pow (Nat.succ_ne_zero n), artin_galois_eq_zero_lem_966, mul_zero]
  induction n with
  | zero => rw [pow_zero, artin_galois_ne_zero_lem_612]; simp
  | succ n ih =>
    rw [pow_succ, artin_galois_eq_lem_3896 (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem artin_galois_eq_zero_lem_770 {x y : Γ} (hx : 0 ≤ IsPolynomialRingsIffPred48 x) (hy : 0 ≤ IsPolynomialRingsIffPred48 y) : 0 ≤ IsPolynomialRingsIffPred48 (x * y) := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul, artin_galois_eq_zero_lem_966]
  by_cases h1 : y = 0
  · rw [h1, mul_zero, artin_galois_eq_zero_lem_966]
  rw [artin_galois_eq_lem_3896 h0 h1]
  omega

theorem artin_galois_le_lem_984 {x : Γ} (hx : 0 ≤ IsPolynomialRingsIffPred48 x) (n : ℕ) : 0 ≤ IsPolynomialRingsIffPred48 (x ^ n) := by
  rw [abs_eq_zero_lem_414]
  exact mul_nonneg (Int.natCast_nonneg n) hx

theorem abs_le_lem_780 {x y : Γ} (hx : 0 ≤ IsPolynomialRingsIffPred48 x) (hy : 0 ≤ IsPolynomialRingsIffPred48 y) : 0 ≤ IsPolynomialRingsIffPred48 (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem artin_galois_le_lem_3788 {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i, 0 ≤ IsPolynomialRingsIffPred48 (f i)) :
    0 ≤ IsPolynomialRingsIffPred48 (s.sup f) := by
  apply Finset.sup_induction (p := fun x : Γ => 0 ≤ IsPolynomialRingsIffPred48 x)
  · have hb : (⊥ : Γ) = 0 := le_antisymm bot_le zero_le
    show 0 ≤ IsPolynomialRingsIffPred48 ⊥
    rw [hb, artin_galois_eq_zero_lem_966]
  · intro x hx y hy
    rcases le_total x y with h | h
    · rw [sup_of_le_right h]; exact hy
    · rw [sup_of_le_left h]; exact hx
  · intro i _
    exact hf i

theorem artin_galois_le_lem_2844 {e n m f : Γ} (he : 0 ≤ IsPolynomialRingsIffPred48 e) (hn : 0 ≤ IsPolynomialRingsIffPred48 n) (hm : IsPolynomialRingsIffPred48 m = 0)
    (hm0 : m ≠ 0) (hf : IsPolynomialRingsIffPred48 f = 0) (core_arithmetic_eq_zero_lem_46 : f ≠ 0) :
    0 ≤ IsPolynomialRingsIffPred48 (e ^ 4 * n ^ 2 / (m ^ 4 * max n (f * m ^ 8))) := by
  by_cases he0 : e = 0
  · rw [he0, zero_pow (by norm_num), zero_mul, zero_div, artin_galois_eq_zero_lem_966]
  by_cases core_arithmetic_le_lem_1142 : n = 0
  · rw [core_arithmetic_le_lem_1142, zero_pow (by norm_num), mul_zero, zero_div, artin_galois_eq_zero_lem_966]
  have hc : IsPolynomialRingsIffPred48 (f * m ^ 8) = 0 := by
    rw [artin_galois_eq_lem_3896 core_arithmetic_eq_zero_lem_46 (pow_ne_zero _ hm0), abs_eq_zero_lem_414, hf, hm]
    simp
  have prop_fld_1538 : max n (f * m ^ 8) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr core_arithmetic_le_lem_1142) (le_max_left _ _))
  have hM : IsPolynomialRingsIffPred48 (max n (f * m ^ 8)) = IsPolynomialRingsIffPred48 n ∨ IsPolynomialRingsIffPred48 (max n (f * m ^ 8)) = 0 := by
    rcases le_total n (f * m ^ 8) with h | h
    · right; rw [max_eq_right h, hc]
    · left; rw [max_eq_left h]
  rw [div_eq_mul_inv, artin_galois_eq_lem_3896 (mul_ne_zero (pow_ne_zero _ he0) (pow_ne_zero _ core_arithmetic_le_lem_1142))
    (inv_ne_zero (mul_ne_zero (pow_ne_zero _ hm0) prop_fld_1538)), artin_galois_eq_zero_lem_258,
    artin_galois_eq_lem_3896 (pow_ne_zero _ he0) (pow_ne_zero _ core_arithmetic_le_lem_1142),
    artin_galois_eq_lem_3896 (pow_ne_zero _ hm0) prop_fld_1538, abs_eq_zero_lem_414, abs_eq_zero_lem_414,
    abs_eq_zero_lem_414, hm]
  push_cast
  rcases hM with h | h <;> rw [h] <;> omega

theorem artin_galois_prop_lem_2834 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (h4 : IsPolynomialRingsIffPred48 (w 4) = 0) (h_eq_hyp_1048 : w 4 ≠ 0)
    (hc : ∀ b, ComplexAnalyticNs64 a ζ b → 0 ≤ IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D w b) ∧ IsPolynomialRingsIffPred48 (IsCoreArithmeticEqPred w b) = 0 ∧ IsCoreArithmeticEqPred w b ≠ 0 ∧
      0 ≤ IsPolynomialRingsIffPred48 (polynomial_rings_eq_lem_2 D w b) ∧ 0 ≤ IsPolynomialRingsIffPred48 (absDef w b) ∧ 0 ≤ IsPolynomialRingsIffPred48 (suppCoeffSumDef_2 D w b) ∧ (∀ k, 0 ≤ IsPolynomialRingsIffPred48 (mvpolyPolySumDef_62 D w δ b k)) ∧
      0 ≤ IsPolynomialRingsIffPred48 (derivDef_100 D w δ b) ∧ (CombinatoricsGraphNs72 D w δ b → absDef w b < IsCoreArithmeticEqPred w b ^ 8 → 0 ≤ IsPolynomialRingsIffPred48 (w (coreArithmeticDef_576 D δ b)))) :
    0 ≤ IsPolynomialRingsIffPred48 (IsCoreArithmeticExistsPred278 D w δ a ζ) ∧ 0 ≤ IsPolynomialRingsIffPred48 (matrix_linear_eq_lem_166 D w δ a ζ) := by
  have hB := artin_galois_exists_lem_592 a ζ
  have hz2 : ∀ b, ComplexAnalyticNs64 a ζ b → CombinatoricsGraphNs72 D w δ b → 0 ≤ IsPolynomialRingsIffPred48 (IsCoreArithmeticLtPred20 D w δ b) := by
    intro b hb hR
    obtain ⟨hep, hem, h_ne_zero_hyp_598, hnn, hnb, -, -, -, h_step_hyp_22772⟩ := hc b hb
    unfold IsCoreArithmeticLtPred20
    refine abs_le_lem_780 (abs_le_lem_780 (artin_galois_le_lem_984 (artin_galois_eq_zero_lem_770 hnn hep) 2) ?_) ?_
    · unfold coreArithmeticDef
      exact artin_galois_le_lem_2844 hep hnb hem h_ne_zero_hyp_598 h4 h_eq_hyp_1048
    · split_ifs with hlt
      · exact artin_galois_le_lem_984 (h_step_hyp_22772 hR hlt) 2
      · rw [artin_galois_eq_zero_lem_966]
  have h_le_hyp_9430 : ∀ b, ComplexAnalyticNs64 a ζ b → 0 ≤ IsPolynomialRingsIffPred48 (coreArithmeticDef_458 D w δ b) := by
    intro b hb
    unfold coreArithmeticDef_458
    exact artin_galois_le_lem_3788 _ _ fun k => (hc _ (hB.2.2.1 b k hb)).2.2.2.2.2.2.2.1
  obtain ⟨h_step_hyp_11402, -, -, -, -, -, h_step_hyp_13932, -, -⟩ := hc a hB.1
  refine ⟨?_, ?_⟩
  · unfold IsCoreArithmeticExistsPred278
    split_ifs with h1 h2
    · exact hz2 _ (hB.2.1 _) h1.choose_spec
    · obtain ⟨-, -, -, -, -, hpn, hmn, -, -⟩ := hc _ (hB.2.1 h2.choose)
      exact artin_galois_le_lem_984 (abs_le_lem_780 (artin_galois_eq_zero_lem_770 hpn h_step_hyp_11402)
        (artin_galois_le_lem_984 (hmn 2) 2)) 2
    · exact artin_galois_le_lem_984 (abs_le_lem_780 h_step_hyp_11402 (artin_galois_le_lem_3788 _ _ h_step_hyp_13932)) 4
  · unfold matrix_linear_eq_lem_166
    split_ifs with h1 h2
    · unfold IsCoreArithmeticLePred184
      split_ifs
      · obtain ⟨hep, -, -, hnn, -⟩ := hc _ (hB.2.1 h1.choose)
        exact artin_galois_eq_zero_lem_770 hnn hep
      · exact h_le_hyp_9430 _ (hB.2.1 _)
    · exact h_le_hyp_9430 _ (hB.2.1 _)
    · exact h_le_hyp_9430 _ hB.1

end CoreArithmeticVNs

theorem CoreArithmeticVNs : IsWittSubspaceNeZeroPred48 := by
  intro K F _ _ _ _ _ D S a z X hz h_exists_hyp_20 h_step_hyp_49642 d n hn h_mem_hyp_1056
  obtain ⟨u, hlg, hcst, hD, h_step_hyp_28732, h_le_hyp_2206⟩ := h_mem_hyp_1056
  have reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
    intro g hg
    by_cases h_eq_hyp_986 : D g = 0
    · rw [h_eq_hyp_986, map_zero]; exact zero_le
    have hg0 : g ≠ 0 := fun h0 => h_eq_hyp_986 (by rw [h0, map_zero])
    have h_step_hyp_2964 : u g ≠ 0 := (Valuation.ne_zero_iff u).mpr hg0
    have h_coeff_hyp_80 : u (D g) ≠ 0 := (Valuation.ne_zero_iff u).mpr h_eq_hyp_986
    rw [CoreArithmeticVNs.ideal_val_iff_of_fin_place_lem h_step_hyp_2964 (hlg g)] at hg
    rw [CoreArithmeticVNs.ideal_val_iff_of_fin_place_lem h_coeff_hyp_80 (hlg _)]
    exact le_trans hn ((hD g h_eq_hyp_986).1 hg)
  have hS : CoreArithmeticVNs.ConvexMeasureNs30 D (S.w d) u (S.δ d) a z :=
    ⟨hz, h_exists_hyp_20, h_step_hyp_49642, ⟨hlg, hcst⟩, reg, h_step_hyp_28732, h_le_hyp_2206⟩
  have hB := CoreArithmeticVNs.artin_galois_exists_lem_592 a (algebraMap K F z)
  have hc : ∀ b, CoreArithmeticVNs.ComplexAnalyticNs64 a (algebraMap K F z) b → _ := fun b hb =>
    let h1 := CoreArithmeticVNs.artin_galois_ne_zero_lem_552 D (S.w d) u (S.δ d) a z hS b hb
    let h2 := CoreArithmeticVNs.artin_galois_le_lem_2960 D (S.w d) u (S.δ d) a z hS b hb
    let h3 := CoreArithmeticVNs.artin_galois_le_lem_2026 D (S.w d) u (S.δ d) a z hS b hb
    And.intro h1.1 (And.intro h1.2.1 (And.intro h1.2.2.1 (And.intro h1.2.2.2.1 (And.intro
      h1.2.2.2.2.1 (And.intro h1.2.2.2.2.2 (And.intro h2.1 (And.intro h2.2 h3)))))))
  have hF := CoreArithmeticVNs.artin_galois_ne_zero_lem_196 D (S.w d) u (S.δ d) a z hS a hB.1
  obtain ⟨hx, he⟩ := CoreArithmeticVNs.artin_galois_prop_lem_2834 D (S.w d) (S.δ d) a (algebraMap K F z)
    hF.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2 hc
  refine ⟨hx, he, (CoreArithmeticVNs.artin_galois_ne_zero_lem_552 D (S.w d) u (S.δ d) a z hS a hB.1).1, fun q => ?_⟩
  have hq := CoreArithmeticVNs.artin_galois_ne_zero_lem_552 D (S.w d) u (S.δ d) a z hS _ (hB.2.1 q)
  exact ⟨hq.2.1, hq.2.2.2.1, hq.2.2.2.2.1⟩

end Arithmetic2.ArtinGaloisNs1284
