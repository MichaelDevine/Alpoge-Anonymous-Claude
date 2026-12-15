import Mathlib
import Proofs.AbelianHeights.XMvpolyPolyStruct20

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.X.PolynomialRingsNs188

open MvPolynomial NumberField IsDedekindDomain AbelianHeightsNs446.G AbelianHeightsNs446.E

noncomputable section

variable {F : Type*} [Field F]

theorem abelian_heights_eq_lem_1506 (y q : Fin 5 → F) (i : Fin 5) : aeval (mvpolyPolyDef_302 y q) (mvpolyPolyDef_290 i) = y i := by
  simp [mvpolyPolyDef_290, mvpolyPolyDef_302]

theorem abelian_heights_eq_lem_3144 (y q : Fin 5 → F) (i : Fin 5) : aeval (mvpolyPolyDef_302 y q) (mvpolyPolyDef_1216 i) = q i := by
  simp only [mvpolyPolyDef_1216, mvpolyPolyDef_302, aeval_X]
  exact Fin.append_right y q i

theorem abelian_heights_eq_lem_136 (y q : Fin 5 → F) (b : Y) : aeval (mvpolyPolyDef_302 y q) (bind₁ mvpolyPolyDef_290 b) = aeval y b := by
  simp only [aeval_bind₁, abelian_heights_eq_lem_1506]

theorem abelian_heights_eq_lem_2578 (y q : Fin 5 → F) (b : Y) : aeval (mvpolyPolyDef_302 y q) (abelianHeightsDef_386 b) = aeval y b :=
  abelian_heights_eq_lem_136 y q b

theorem abelian_heights_ne_zero_lem_158 (y q : Fin 5 → F) : aeval (mvpolyPolyDef_302 y q) abelianHeightsDef_110 = q 0 - y 0 := by
  simp [abelianHeightsDef_110, abelian_heights_eq_lem_1506, abelian_heights_eq_lem_3144]

theorem sum_ne_zero_lem_10 (F : Type*) [Field F] [CharZero F] (j : ℕ) : (j.factorial : F) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)

theorem sum_mem_lem_468 [CharZero F] (y q : Fin 5 → F) (μ : ℕ) (i : Fin 5) :
    aeval (mvpolyPolyDef_302 y q) (mvpolyPolySumDef_6 μ i) = (μ.factorial : F) * q i -
      ∑ j ∈ Finset.range (μ + 1), ((μ.factorial : F) / (j.factorial : F)) *
        aeval y ((D ℤ)^[j] (X i)) * (q 0 - y 0) ^ j := by
  simp only [mvpolyPolySumDef_6, map_sub, map_mul, map_natCast, map_sum, map_pow, abelian_heights_eq_lem_3144, abelian_heights_eq_lem_1506, abelian_heights_eq_lem_136]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ μ := by simpa [Nat.lt_succ_iff] using hj
  rw [Nat.cast_div (Nat.factorial_dvd_factorial hj') (sum_ne_zero_lem_10 F j)]

theorem abelian_heights_prop_of_sum_lem_10 (y q : Fin 5 → F) (μ c : ℕ) :
    aeval (mvpolyPolyDef_302 y q) (polySumDef_12 μ c) = (μ.factorial : F) * (q 0 - y 0) ^ (μ + 1) +
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * aeval (mvpolyPolyDef_302 y q) (mvpolyPolySumDef_6 μ (AbelianHeightsNs446.M.matrixDef_650 i)) := by
  simp [polySumDef_12, abelian_heights_ne_zero_lem_158]

theorem sum_mem_lem_1744 [CharZero F] (y q : Fin 5 → F) (μ T c : ℕ) (t : F) :
    (polySumDef_6 μ T c).eval₂ (ev (mvpolyPolyDef_302 y q)) t = (μ.factorial : F) * T.factorial +
      ∑ i : Fin 3, ∑ j ∈ Finset.Ioo μ T, (c : F) ^ (i.val + 1) * μ.factorial *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (AbelianHeightsNs446.M.matrixDef_650 i))) * t ^ (j - μ - 1) := by
  simp only [polySumDef_6, Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_C,
    Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  congr 1
  · simp [ev]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ T := (Finset.mem_Ioo.1 hj).2.le
  simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast, abelian_heights_eq_lem_2578, eq_intCast,
    Nat.cast_mul, Nat.cast_pow]
  rw [Nat.cast_div (Nat.factorial_dvd_factorial hj') (sum_ne_zero_lem_10 F j)]
  simp

theorem sum_mem_lem_1864 (μ T : ℕ) (h : μ < T) (f : ℕ → F) :
    ∑ j ∈ Finset.range T, f j = ∑ j ∈ Finset.range (μ + 1), f j + ∑ j ∈ Finset.Ioo μ T, f j := by
  rw [← Finset.sum_range_add_sum_Ico f (show μ + 1 ≤ T by omega)]
  congr 1

theorem sum_mem_lem_1772 [CharZero F] (μ T : ℕ) (h : μ < T) (t sumDef_142 : F) (a : ℕ → F) :
    (T.factorial : F) * ((μ.factorial : F) * sumDef_142 - ∑ j ∈ Finset.range (μ + 1),
        ((μ.factorial : F) / (j.factorial : F)) * a j * t ^ j) -
      t ^ (μ + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) * ((T.factorial : F) / j.factorial) *
        a j * t ^ (j - μ - 1) =
    (μ.factorial : F) * ((T.factorial : F) * (sumDef_142 - ∑ j ∈ Finset.range T, a j * t ^ j / (j.factorial : F))) := by
  have e1 : (T.factorial : F) * ∑ j ∈ Finset.range (μ + 1), ((μ.factorial : F) / (j.factorial : F)) * a j * t ^ j =
      ∑ j ∈ Finset.range (μ + 1), (μ.factorial : F) * (T.factorial : F) * (a j * t ^ j / (j.factorial : F)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : t ^ (μ + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) * ((T.factorial : F) / j.factorial) *
        a j * t ^ (j - μ - 1) =
      ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) * (T.factorial : F) * (a j * t ^ j / (j.factorial : F)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj : μ + 1 ≤ j := (Finset.mem_Ioo.1 hj).1
    have : t ^ j = t ^ (μ + 1) * t ^ (j - μ - 1) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  rw [sum_mem_lem_1864 μ T h, mul_sub, e1, e2, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem sum_mem_lem_304 [CharZero F] (y q : Fin 5 → F) (μ T c : ℕ) (h : μ < T) (ht : q 0 - y 0 ≠ 0) :
    (T.factorial : F) * aeval (mvpolyPolyDef_302 y q) (polySumDef_12 μ c) / (q 0 - y 0) ^ μ -
        (q 0 - y 0) * (polySumDef_6 μ T c).eval₂ (ev (mvpolyPolyDef_302 y q)) (q 0 - y 0) =
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * (μ.factorial : F) *
        ((T.factorial : F) * (q (AbelianHeightsNs446.M.matrixDef_650 i) - ∑ j ∈ Finset.range T,
          aeval y ((D ℤ)^[j] (X (AbelianHeightsNs446.M.matrixDef_650 i))) * (q 0 - y 0) ^ j / (j.factorial : F))) / (q 0 - y 0) ^ μ := by
  have htm : (q 0 - y 0) ^ μ ≠ 0 := pow_ne_zero _ ht
  set t := q 0 - y 0 with h_step_hyp_29808
  have hB : (polySumDef_6 μ T c).eval₂ (ev (mvpolyPolyDef_302 y q)) t = (μ.factorial : F) * T.factorial +
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (AbelianHeightsNs446.M.matrixDef_650 i))) * t ^ (j - μ - 1) := by
    rw [sum_mem_lem_1744]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [← Finset.sum_div, eq_div_iff htm]
  calc _ = (T.factorial : F) * aeval (mvpolyPolyDef_302 y q) (polySumDef_12 μ c) - t ^ (μ + 1) *
        (polySumDef_6 μ T c).eval₂ (ev (mvpolyPolyDef_302 y q)) t := by rw [sub_mul, div_mul_cancel₀ _ htm]; ring
    _ = (T.factorial : F) * ∑ i : Fin 3, (c : F) ^ (i.val + 1) * aeval (mvpolyPolyDef_302 y q) (mvpolyPolySumDef_6 μ (AbelianHeightsNs446.M.matrixDef_650 i)) -
        t ^ (μ + 1) * ∑ i : Fin 3, (c : F) ^ (i.val + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (AbelianHeightsNs446.M.matrixDef_650 i))) * t ^ (j - μ - 1) := by
      rw [abelian_heights_prop_of_sum_lem_10, hB]; ring
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_mem_lem_468]
      linear_combination (c : F) ^ (i.val + 1) *
        sum_mem_lem_1772 μ T h t (q (AbelianHeightsNs446.M.matrixDef_650 i)) (fun j => aeval y ((D ℤ)^[j] (X (AbelianHeightsNs446.M.matrixDef_650 i))))

section Abs
variable {F : Type*} [Field F] [NumberField F]

theorem sum_le_of_prime_spectrum_lem_6 (w : HeightOneSpectrum (𝓞 F)) {ι : Type*} (s : Finset ι) (f : ι → F) (b : ℝ)
    (hb : 0 ≤ b) (h : ∀ i ∈ s, Core.primeSpectrumPrimeSpectrumDef_4 w (f i) ≤ b) : Core.primeSpectrumPrimeSpectrumDef_4 w (∑ i ∈ s, f i) ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem prime_spectrum_le_lem_6 (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) : Core.primeSpectrumPrimeSpectrumDef_4 w (n : F) ≤ 1 :=
  NumberField.HeightOneSpectrum.adicAbv_natCast_le_one F w n

theorem prime_spectrum_le_lem_10 (w : HeightOneSpectrum (𝓞 F)) (n : ℤ) : Core.primeSpectrumPrimeSpectrumDef_4 w (n : F) ≤ 1 :=
  NumberField.HeightOneSpectrum.adicAbv_intCast_le_one F w n

theorem abelian_heights_eq_of_prime_spectrum_lem_32 (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.primeSpectrumPrimeSpectrumDef_4 w (a * b) = Core.primeSpectrumPrimeSpectrumDef_4 w a * Core.primeSpectrumPrimeSpectrumDef_4 w b := AbsoluteValue.map_mul _ a b

theorem abelian_heights_eq_of_prime_spectrum_lem_50 (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.primeSpectrumPrimeSpectrumDef_4 w (a / b) = Core.primeSpectrumPrimeSpectrumDef_4 w a / Core.primeSpectrumPrimeSpectrumDef_4 w b := map_div₀ (NumberField.HeightOneSpectrum.adicAbv F w) a b

theorem abelian_heights_eq_of_prime_spectrum_lem_2 (w : HeightOneSpectrum (𝓞 F)) (a : F) (n : ℕ) :
    Core.primeSpectrumPrimeSpectrumDef_4 w (a ^ n) = Core.primeSpectrumPrimeSpectrumDef_4 w a ^ n := AbsoluteValue.map_pow _ a n

theorem abelian_heights_eq_of_prime_spectrum_lem_36 (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.primeSpectrumPrimeSpectrumDef_4 w (a - b) = Core.primeSpectrumPrimeSpectrumDef_4 w (b - a) := AbsoluteValue.map_sub _ a b

end Abs

theorem abelian_heights_eq_lem_522 : PrimeSpectrumStruct := by
  intro F _ _ w y q μ T' c hT' ht h_le_hyp_942
  rw [sum_mem_lem_304 y q μ (T' + μ) c (by omega) ht]
  refine sum_le_of_prime_spectrum_lem_6 w _ _ _ (by positivity) fun i _ => ?_
  obtain ⟨-, -, -, hE⟩ := h_le_hyp_942
  have h_lt_hyp_2190 := hE (AbelianHeightsNs446.M.matrixDef_650 i) (by fin_cases i <;> simp [AbelianHeightsNs446.M.matrixDef_650])
  have core_arithmetic_prop_lem_2528 : 0 < Core.primeSpectrumPrimeSpectrumDef_4 w (q 0 - y 0) := AbsoluteValue.pos _ ht
  rw [abelian_heights_eq_of_prime_spectrum_lem_50, abelian_heights_eq_of_prime_spectrum_lem_32, abelian_heights_eq_of_prime_spectrum_lem_2, div_le_iff₀ (pow_pos core_arithmetic_prop_lem_2528 _), ← pow_add]
  have hc : Core.primeSpectrumPrimeSpectrumDef_4 w ((c : F) ^ (i.val + 1) * (μ.factorial : F)) ≤ 1 := by
    have : (c : F) ^ (i.val + 1) * (μ.factorial : F) = ((c ^ (i.val + 1) * μ.factorial : ℕ) : F) := by
      push_cast; ring
    rw [this]; exact prime_spectrum_le_lem_6 w _
  calc _ ≤ 1 * Core.primeSpectrumPrimeSpectrumDef_4 w (q 0 - y 0) ^ (T' + μ) :=
        mul_le_mul hc h_lt_hyp_2190 (AbsoluteValue.nonneg _ _) zero_le_one
    _ = _ := one_mul _

section h_step_hyp_38268
variable {F : Type*} [Field F] [NumberField F]

theorem abelian_heights_le_of_prime_spectrum_val_lem_6 (w : HeightOneSpectrum (𝓞 F)) (x : F) (h : w.valuation F x ≤ 1) :
    Core.primeSpectrumPrimeSpectrumDef_4 w x ≤ 1 := by
  have h1 := (WithZeroMulInt.toNNReal_le_one_iff
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).2 h
  show (NumberField.HeightOneSpectrum.adicAbv F w) x ≤ 1
  rw [NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast h1

theorem abelian_heights_le_of_prime_spectrum_lem_10 (w : HeightOneSpectrum (𝓞 F)) (z : Fin 10 → F) (hz : ∀ i, Core.primeSpectrumPrimeSpectrumDef_4 w (z i) ≤ 1)
    (P : MvpolyPolyStruct20) : Core.primeSpectrumPrimeSpectrumDef_4 w (aeval z P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using prime_spectrum_le_lem_10 w a
  | add p r hp hr =>
    rw [map_add]
    exact (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le hp hr)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, abelian_heights_eq_of_prime_spectrum_lem_32]
    exact mul_le_one₀ hp (AbsoluteValue.nonneg _ _) (hz i)

theorem abelian_heights_le_of_poly_prime_spectrum_lem_2 (w : HeightOneSpectrum (𝓞 F)) (z : Fin 10 → F) (hz : ∀ i, Core.primeSpectrumPrimeSpectrumDef_4 w (z i) ≤ 1)
    (p : Polynomial MvpolyPolyStruct20) (t : F) (ht : Core.primeSpectrumPrimeSpectrumDef_4 w t ≤ 1) : Core.primeSpectrumPrimeSpectrumDef_4 w (p.eval₂ (ev z) t) ≤ 1 := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine sum_le_of_prime_spectrum_lem_6 w _ _ _ zero_le_one fun n _ => ?_
  rw [abelian_heights_eq_of_prime_spectrum_lem_32, abelian_heights_eq_of_prime_spectrum_lem_2]
  exact mul_le_one₀ (abelian_heights_le_of_prime_spectrum_lem_10 w z hz _) (pow_nonneg (AbsoluteValue.nonneg _ _) _) (pow_le_one₀ (AbsoluteValue.nonneg _ _) ht)

theorem abelian_heights_le_of_prime_spectrum_lem_30 (w : HeightOneSpectrum (𝓞 F)) (a b : F) (ha : Core.primeSpectrumPrimeSpectrumDef_4 w a ≤ 1)
    (hb : Core.primeSpectrumPrimeSpectrumDef_4 w b ≤ 1) (i : ℕ) : Core.primeSpectrumPrimeSpectrumDef_4 w (a ^ i - b ^ i) ≤ Core.primeSpectrumPrimeSpectrumDef_4 w (a - b) := by
  rw [← geom_sum₂_mul, abelian_heights_eq_of_prime_spectrum_lem_32]
  have : Core.primeSpectrumPrimeSpectrumDef_4 w (∑ j ∈ Finset.range i, a ^ j * b ^ (i - 1 - j)) ≤ 1 := by
    refine sum_le_of_prime_spectrum_lem_6 w _ _ _ zero_le_one fun j _ => ?_
    rw [abelian_heights_eq_of_prime_spectrum_lem_32, abelian_heights_eq_of_prime_spectrum_lem_2, abelian_heights_eq_of_prime_spectrum_lem_2]
    exact mul_le_one₀ (pow_le_one₀ (AbsoluteValue.nonneg _ _) ha) (pow_nonneg (AbsoluteValue.nonneg _ _) _)
      (pow_le_one₀ (AbsoluteValue.nonneg _ _) hb)
  calc _ ≤ 1 * Core.primeSpectrumPrimeSpectrumDef_4 w (a - b) := mul_le_mul_of_nonneg_right this (AbsoluteValue.nonneg _ _)
    _ = _ := one_mul _

end h_step_hyp_38268

section WittSubspaceNs1056
variable {F : Type*} [Field F]

theorem sum_eq_zero_lem_236 (k : ℕ) (b : ℕ → F) (MatrixLinearNs948 V s : F) (hs : s ≠ 0)
    (h : ∑ n ∈ Finset.range (k + 1), b n * s ^ n * V ^ (k - n) = 0) :
    ∑ i ∈ Finset.range (k + 1), b (k - i) * MatrixLinearNs948 ^ (k - i) * (MatrixLinearNs948 * V / s) ^ i = 0 := by
  have hsk : s ^ k ≠ 0 := pow_ne_zero _ hs
  have key : s ^ k * ∑ i ∈ Finset.range (k + 1), b (k - i) * MatrixLinearNs948 ^ (k - i) * (MatrixLinearNs948 * V / s) ^ i =
      MatrixLinearNs948 ^ k * ∑ n ∈ Finset.range (k + 1), b n * s ^ n * V ^ (k - n) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_range_reflect (fun n => MatrixLinearNs948 ^ k * (b n * s ^ n * V ^ (k - n)))]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
    have e1 : k + 1 - 1 - i = k - i := by omega
    have e2 : k - (k - i) = i := by omega
    have matrix_linear_eq_lem_9940 : s ^ k = s ^ (k - i) * s ^ i := by rw [← pow_add]; congr 1; omega
    have matrix_linear_eq_lem_662 : MatrixLinearNs948 ^ k = MatrixLinearNs948 ^ (k - i) * MatrixLinearNs948 ^ i := by rw [← pow_add]; congr 1; omega
    simp only [e1, e2]
    rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, div_pow, mul_pow]
    field_simp
  rw [h, mul_zero] at key
  exact (mul_eq_zero.1 key).resolve_left hsk

theorem abelian_heights_eq_lem_2542 (ξ x : Fin 10 → F) (lam : Fin 10 → MvpolyPolyStruct20) (hx : ∀ i, aeval ξ (lam i) = x i) :
    (ev ξ).comp (bind₁ lam : MvpolyPolyStruct20 →ₐ[ℤ] MvpolyPolyStruct20).toRingHom = ev x := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [ev]
  · intro i; simp [ev, hx]

theorem coeff_nat_deg_mem_of_poly_lem_12 (ξ x : Fin 10 → F) (lam : Fin 10 → MvpolyPolyStruct20) (hx : ∀ i, aeval ξ (lam i) = x i)
    (μ T' c : ℕ) (N MatrixLinearNs2128 : Polynomial MvpolyPolyStruct20) (α β' : MvpolyPolyStruct20) (t : F) :
    ((polyPolyDef_4 lam μ T' c N MatrixLinearNs2128 α β').map (ev ξ)).eval t =
      (((T' + μ).factorial : F) ^ MatrixLinearNs2128.natDegree) * aeval ξ α * (N.map (ev ξ)).eval t +
        aeval ξ β' * ∑ i ∈ Finset.range (MatrixLinearNs2128.natDegree + 1), aeval ξ (MatrixLinearNs2128.coeff (MatrixLinearNs2128.natDegree - i)) *
          ((T' + μ).factorial : F) ^ (MatrixLinearNs2128.natDegree - i) *
          (t * (polySumDef_6 μ (T' + μ) c).eval₂ (ev x) t) ^ i := by
  have hb : ((polySumDef_6 μ (T' + μ) c).map (bind₁ lam)).map (ev ξ) = (polySumDef_6 μ (T' + μ) c).map (ev x) := by
    rw [Polynomial.map_map]
    congr 1
    exact abelian_heights_eq_lem_2542 ξ x lam hx
  simp only [polyPolyDef_4, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum,
    Polynomial.map_pow, Polynomial.map_X, hb, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_map]
  simp [ev]

end WittSubspaceNs1056

theorem abelian_heights_le_lem_830 : PolyPrimeSpectrumValStruct := by
  intro F _ _ w y q ξ lam hx hξ μ T' c N MatrixLinearNs2128 α β' ht hN hP hcong
  have h_step_hyp_28326 : ∀ i, Core.primeSpectrumPrimeSpectrumDef_4 w (ξ i) ≤ 1 := fun i => abelian_heights_le_of_prime_spectrum_val_lem_6 w _ (hξ i)
  have hxa : ∀ i, Core.primeSpectrumPrimeSpectrumDef_4 w (mvpolyPolyDef_302 y q i) ≤ 1 := fun i => by rw [← hx i]; exact abelian_heights_le_of_prime_spectrum_lem_10 w ξ h_step_hyp_28326 _
  have core_arithmetic_prop_lem_2528 : Core.primeSpectrumPrimeSpectrumDef_4 w (q 0 - y 0) ≤ 1 := by rw [← abelian_heights_ne_zero_lem_158 y q]; exact abelian_heights_le_of_prime_spectrum_lem_10 w _ hxa _
  set t := q 0 - y 0 with h_step_hyp_29808
  set B := (polySumDef_6 μ (T' + μ) c).eval₂ (ev (mvpolyPolyDef_302 y q)) t with h_step_hyp_36818
  set V := aeval (mvpolyPolyDef_302 y q) (polySumDef_12 μ c) with h_step_hyp_50572
  set k := MatrixLinearNs2128.natDegree with hk
  set MatrixLinearNs948 : F := ((T' + μ).factorial : F) with h_supp_finite_hyp_2
  have h_step_hyp_42998 : Core.primeSpectrumPrimeSpectrumDef_4 w (t * B) ≤ 1 := by
    rw [abelian_heights_eq_of_prime_spectrum_lem_32]
    exact mul_le_one₀ core_arithmetic_prop_lem_2528 (AbsoluteValue.nonneg _ _) (abelian_heights_le_of_poly_prime_spectrum_lem_2 w _ hxa _ t core_arithmetic_prop_lem_2528)
  have htT : Core.primeSpectrumPrimeSpectrumDef_4 w t ^ T' ≤ 1 := pow_le_one₀ (AbsoluteValue.nonneg _ _) core_arithmetic_prop_lem_2528
  have hua : Core.primeSpectrumPrimeSpectrumDef_4 w (MatrixLinearNs948 * V / t ^ μ) ≤ 1 := by
    have : MatrixLinearNs948 * V / t ^ μ = (MatrixLinearNs948 * V / t ^ μ - t * B) + t * B := by ring
    rw [this]
    exact (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le (hcong.trans htT) h_step_hyp_42998)
  have hS0 := sum_eq_zero_lem_236 k (fun n => aeval ξ (MatrixLinearNs2128.coeff n)) MatrixLinearNs948 V (t ^ μ) (pow_ne_zero _ ht) hP
  rw [coeff_nat_deg_mem_of_poly_lem_12 ξ (mvpolyPolyDef_302 y q) lam hx, hN, mul_zero, zero_add, abelian_heights_eq_of_prime_spectrum_lem_32]
  refine (mul_le_of_le_one_left (AbsoluteValue.nonneg _ _) (abelian_heights_le_of_prime_spectrum_lem_10 w ξ h_step_hyp_28326 β')).trans ?_
  rw [← sub_zero (∑ i ∈ Finset.range (k + 1), _), ← hS0, ← Finset.sum_sub_distrib]
  refine sum_le_of_prime_spectrum_lem_6 w _ _ _ (pow_nonneg (AbsoluteValue.nonneg _ _) _) fun i _ => ?_
  rw [← mul_sub, abelian_heights_eq_of_prime_spectrum_lem_32]
  have h1 : Core.primeSpectrumPrimeSpectrumDef_4 w (aeval ξ (MatrixLinearNs2128.coeff (k - i)) * MatrixLinearNs948 ^ (k - i)) ≤ 1 := by
    rw [abelian_heights_eq_of_prime_spectrum_lem_32, abelian_heights_eq_of_prime_spectrum_lem_2]
    exact mul_le_one₀ (abelian_heights_le_of_prime_spectrum_lem_10 w ξ h_step_hyp_28326 _) (pow_nonneg (AbsoluteValue.nonneg _ _) _)
      (pow_le_one₀ (AbsoluteValue.nonneg _ _) (prime_spectrum_le_lem_6 w _))
  have h2 : Core.primeSpectrumPrimeSpectrumDef_4 w ((t * B) ^ i - (MatrixLinearNs948 * V / t ^ μ) ^ i) ≤ Core.primeSpectrumPrimeSpectrumDef_4 w t ^ T' := by
    refine (abelian_heights_le_of_prime_spectrum_lem_30 w _ _ h_step_hyp_42998 hua i).trans ?_
    rw [abelian_heights_eq_of_prime_spectrum_lem_36]
    exact hcong
  calc _ ≤ 1 * Core.primeSpectrumPrimeSpectrumDef_4 w t ^ T' := mul_le_mul h1 h2 (AbsoluteValue.nonneg _ _) zero_le_one
    _ = _ := one_mul _

end
end AbelianHeightsNs446.X.PolynomialRingsNs188

namespace AbelianHeightsNs446.X

theorem abelian_heights_eq_lem_144 : AbelianHeightsNs446.X.PrimeSpectrumStruct := AbelianHeightsNs446.X.PolynomialRingsNs188.abelian_heights_eq_lem_522

theorem abelian_heights_eq_lem_2488 : AbelianHeightsNs446.X.PolyPrimeSpectrumValStruct := AbelianHeightsNs446.X.PolynomialRingsNs188.abelian_heights_le_lem_830

end AbelianHeightsNs446.X
