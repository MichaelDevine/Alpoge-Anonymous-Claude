import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation14

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.X.AuxNs669

open MvPolynomial NumberField IsDedekindDomain aux_sym_8266.G aux_sym_8266.E

noncomputable section

variable {F : Type*} [Field F]

theorem aeval_eq_lem_77 (y q : Fin 5 → F) (i : Fin 5) : aeval (auxDef_2825 y q) (auxDef_2734 i) = y i := by
  simp [auxDef_2734, auxDef_2825]

theorem aeval_eq_lem_160 (y q : Fin 5 → F) (i : Fin 5) : aeval (auxDef_2825 y q) (mvpolyDef_290 i) = q i := by
  simp only [mvpolyDef_290, auxDef_2825, aeval_X]
  exact Fin.append_right y q i

theorem aeval_eq_lem_7 (y q : Fin 5 → F) (b : Y) : aeval (auxDef_2825 y q) (bind₁ auxDef_2734 b) = aeval y b := by
  simp only [aeval_bind₁, aeval_eq_lem_77]

theorem aeval_eq_lem_128 (y q : Fin 5 → F) (b : Y) : aeval (auxDef_2825 y q) (auxDef_5848 b) = aeval y b :=
  aeval_eq_lem_7 y q b

theorem aeval_eq_lem_69 (y q : Fin 5 → F) : aeval (auxDef_2825 y q) auxDef_1531 = q 0 - y 0 := by
  simp [auxDef_1531, aeval_eq_lem_77, aeval_eq_lem_160]

theorem aux_ne_zero_lem_121 (F : Type*) [Field F] [CharZero F] (j : ℕ) : (j.factorial : F) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)

theorem finset_aeval_eq_lem [CharZero F] (y q : Fin 5 → F) (μ : ℕ) (i : Fin 5) :
    aeval (auxDef_2825 y q) (mvpolySumDef_5 μ i) = (μ.factorial : F) * q i -
      ∑ j ∈ Finset.range (μ + 1), ((μ.factorial : F) / (j.factorial : F)) *
        aeval y ((D ℤ)^[j] (X i)) * (q 0 - y 0) ^ j := by
  simp only [mvpolySumDef_5, map_sub, map_mul, map_natCast, map_sum, map_pow, aeval_eq_lem_160, aeval_eq_lem_77, aeval_eq_lem_7]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ μ := by simpa [Nat.lt_succ_iff] using hj
  rw [Nat.cast_div (Nat.factorial_dvd_factorial hj') (aux_ne_zero_lem_121 F j)]

theorem aeval_sum_eq_lem_14 (y q : Fin 5 → F) (μ c : ℕ) :
    aeval (auxDef_2825 y q) (sumDef_144 μ c) = (μ.factorial : F) * (q 0 - y 0) ^ (μ + 1) +
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * aeval (auxDef_2825 y q) (mvpolySumDef_5 μ (aux_sym_8266.M.auxDef_9338 i)) := by
  simp [sumDef_144, aeval_eq_lem_69]

theorem finset_aeval_eq_lem_2 [CharZero F] (y q : Fin 5 → F) (μ T c : ℕ) (t : F) :
    (polyFinsetSumDef_3 μ T c).eval₂ (ev (auxDef_2825 y q)) t = (μ.factorial : F) * T.factorial +
      ∑ i : Fin 3, ∑ j ∈ Finset.Ioo μ T, (c : F) ^ (i.val + 1) * μ.factorial *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (aux_sym_8266.M.auxDef_9338 i))) * t ^ (j - μ - 1) := by
  simp only [polyFinsetSumDef_3, Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_C,
    Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  congr 1
  · simp [ev]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ T := (Finset.mem_Ioo.1 hj).2.le
  simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast, aeval_eq_lem_128, eq_intCast,
    Nat.cast_mul, Nat.cast_pow]
  rw [Nat.cast_div (Nat.factorial_dvd_factorial hj') (aux_ne_zero_lem_121 F j)]
  simp

theorem sum_lem_226 (μ T : ℕ) (h : μ < T) (f : ℕ → F) :
    ∑ j ∈ Finset.range T, f j = ∑ j ∈ Finset.range (μ + 1), f j + ∑ j ∈ Finset.Ioo μ T, f j := by
  rw [← Finset.sum_range_add_sum_Ico f (show μ + 1 ≤ T by omega)]
  congr 1

theorem finset_sum_mem_lem_77 [CharZero F] (μ T : ℕ) (h : μ < T) (t aux_sym_2212 : F) (a : ℕ → F) :
    (T.factorial : F) * ((μ.factorial : F) * aux_sym_2212 - ∑ j ∈ Finset.range (μ + 1),
        ((μ.factorial : F) / (j.factorial : F)) * a j * t ^ j) -
      t ^ (μ + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) * ((T.factorial : F) / j.factorial) *
        a j * t ^ (j - μ - 1) =
    (μ.factorial : F) * ((T.factorial : F) * (aux_sym_2212 - ∑ j ∈ Finset.range T, a j * t ^ j / (j.factorial : F))) := by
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
  rw [sum_lem_226 μ T h, mul_sub, e1, e2, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem finset_aeval_mem_lem_2 [CharZero F] (y q : Fin 5 → F) (μ T c : ℕ) (h : μ < T) (ht : q 0 - y 0 ≠ 0) :
    (T.factorial : F) * aeval (auxDef_2825 y q) (sumDef_144 μ c) / (q 0 - y 0) ^ μ -
        (q 0 - y 0) * (polyFinsetSumDef_3 μ T c).eval₂ (ev (auxDef_2825 y q)) (q 0 - y 0) =
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * (μ.factorial : F) *
        ((T.factorial : F) * (q (aux_sym_8266.M.auxDef_9338 i) - ∑ j ∈ Finset.range T,
          aeval y ((D ℤ)^[j] (X (aux_sym_8266.M.auxDef_9338 i))) * (q 0 - y 0) ^ j / (j.factorial : F))) / (q 0 - y 0) ^ μ := by
  have htm : (q 0 - y 0) ^ μ ≠ 0 := pow_ne_zero _ ht
  set t := q 0 - y 0 with h_step_26333
  have hB : (polyFinsetSumDef_3 μ T c).eval₂ (ev (auxDef_2825 y q)) t = (μ.factorial : F) * T.factorial +
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (aux_sym_8266.M.auxDef_9338 i))) * t ^ (j - μ - 1) := by
    rw [finset_aeval_eq_lem_2]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [← Finset.sum_div, eq_div_iff htm]
  calc _ = (T.factorial : F) * aeval (auxDef_2825 y q) (sumDef_144 μ c) - t ^ (μ + 1) *
        (polyFinsetSumDef_3 μ T c).eval₂ (ev (auxDef_2825 y q)) t := by rw [sub_mul, div_mul_cancel₀ _ htm]; ring
    _ = (T.factorial : F) * ∑ i : Fin 3, (c : F) ^ (i.val + 1) * aeval (auxDef_2825 y q) (mvpolySumDef_5 μ (aux_sym_8266.M.auxDef_9338 i)) -
        t ^ (μ + 1) * ∑ i : Fin 3, (c : F) ^ (i.val + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (aux_sym_8266.M.auxDef_9338 i))) * t ^ (j - μ - 1) := by
      rw [aeval_sum_eq_lem_14, hB]; ring
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [finset_aeval_eq_lem]
      linear_combination (c : F) ^ (i.val + 1) *
        finset_sum_mem_lem_77 μ T h t (q (aux_sym_8266.M.auxDef_9338 i)) (fun j => aeval y ((D ℤ)^[j] (X (aux_sym_8266.M.auxDef_9338 i))))

section Abs
variable {F : Type*} [Field F] [NumberField F]

theorem sum_le_of_finset_lem_115 (w : HeightOneSpectrum (𝓞 F)) {ι : Type*} (s : Finset ι) (f : ι → F) (b : ℝ)
    (hb : 0 ≤ b) (h : ∀ i ∈ s, Core.numberFieldDef_19 w (f i) ≤ b) : Core.numberFieldDef_19 w (∑ i ∈ s, f i) ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem aux_le_lem_7089 (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) : Core.numberFieldDef_19 w (n : F) ≤ 1 :=
  NumberField.HeightOneSpectrum.adicAbv_natCast_le_one F w n

theorem aux_le_lem_9567 (w : HeightOneSpectrum (𝓞 F)) (n : ℤ) : Core.numberFieldDef_19 w (n : F) ≤ 1 :=
  NumberField.HeightOneSpectrum.adicAbv_intCast_le_one F w n

theorem aux_eq_lem_8146 (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.numberFieldDef_19 w (a * b) = Core.numberFieldDef_19 w a * Core.numberFieldDef_19 w b := AbsoluteValue.map_mul _ a b

theorem aux_eq_lem_15818 (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.numberFieldDef_19 w (a / b) = Core.numberFieldDef_19 w a / Core.numberFieldDef_19 w b := map_div₀ (NumberField.HeightOneSpectrum.adicAbv F w) a b

theorem aux_eq_lem_1386 (w : HeightOneSpectrum (𝓞 F)) (a : F) (n : ℕ) :
    Core.numberFieldDef_19 w (a ^ n) = Core.numberFieldDef_19 w a ^ n := AbsoluteValue.map_pow _ a n

theorem aux_eq_lem_9290 (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.numberFieldDef_19 w (a - b) = Core.numberFieldDef_19 w (b - a) := AbsoluteValue.map_sub _ a b

end Abs

theorem aux_lem_5576 : numberFieldAevalEvalDef := by
  intro F _ _ w y q μ T' c hT' ht h_step_3364
  rw [finset_aeval_mem_lem_2 y q μ (T' + μ) c (by omega) ht]
  refine sum_le_of_finset_lem_115 w _ _ _ (by positivity) fun i _ => ?_
  obtain ⟨-, -, -, hE⟩ := h_step_3364
  have h_step_53596 := hE (aux_sym_8266.M.auxDef_9338 i) (by fin_cases i <;> simp [aux_sym_8266.M.auxDef_9338])
  have aux_sym_7163 : 0 < Core.numberFieldDef_19 w (q 0 - y 0) := AbsoluteValue.pos _ ht
  rw [aux_eq_lem_15818, aux_eq_lem_8146, aux_eq_lem_1386, div_le_iff₀ (pow_pos aux_sym_7163 _), ← pow_add]
  have hc : Core.numberFieldDef_19 w ((c : F) ^ (i.val + 1) * (μ.factorial : F)) ≤ 1 := by
    have : (c : F) ^ (i.val + 1) * (μ.factorial : F) = ((c ^ (i.val + 1) * μ.factorial : ℕ) : F) := by
      push_cast; ring
    rw [this]; exact aux_le_lem_7089 w _
  calc _ ≤ 1 * Core.numberFieldDef_19 w (q 0 - y 0) ^ (T' + μ) :=
        mul_le_mul hc h_step_53596 (AbsoluteValue.nonneg _ _) zero_le_one
    _ = _ := one_mul _

section h_step_33793
variable {F : Type*} [Field F] [NumberField F]

theorem aux_le_lem_5740 (w : HeightOneSpectrum (𝓞 F)) (x : F) (h : w.valuation F x ≤ 1) :
    Core.numberFieldDef_19 w x ≤ 1 := by
  have h1 := (WithZeroMulInt.toNNReal_le_one_iff
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).2 h
  show (NumberField.HeightOneSpectrum.adicAbv F w) x ≤ 1
  rw [NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast h1

theorem aeval_le_lem_4 (w : HeightOneSpectrum (𝓞 F)) (z : Fin 10 → F) (hz : ∀ i, Core.numberFieldDef_19 w (z i) ≤ 1)
    (P : aux_sym_703) : Core.numberFieldDef_19 w (aeval z P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using aux_le_lem_9567 w a
  | add p r hp hr =>
    rw [map_add]
    exact (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le hp hr)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, aux_eq_lem_8146]
    exact mul_le_one₀ hp (AbsoluteValue.nonneg _ _) (hz i)

theorem eval_le_of_poly_lem_10 (w : HeightOneSpectrum (𝓞 F)) (z : Fin 10 → F) (hz : ∀ i, Core.numberFieldDef_19 w (z i) ≤ 1)
    (p : Polynomial aux_sym_703) (t : F) (ht : Core.numberFieldDef_19 w t ≤ 1) : Core.numberFieldDef_19 w (p.eval₂ (ev z) t) ≤ 1 := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine sum_le_of_finset_lem_115 w _ _ _ zero_le_one fun n _ => ?_
  rw [aux_eq_lem_8146, aux_eq_lem_1386]
  exact mul_le_one₀ (aeval_le_lem_4 w z hz _) (pow_nonneg (AbsoluteValue.nonneg _ _) _) (pow_le_one₀ (AbsoluteValue.nonneg _ _) ht)

theorem aux_le_lem_10222 (w : HeightOneSpectrum (𝓞 F)) (a b : F) (ha : Core.numberFieldDef_19 w a ≤ 1)
    (hb : Core.numberFieldDef_19 w b ≤ 1) (i : ℕ) : Core.numberFieldDef_19 w (a ^ i - b ^ i) ≤ Core.numberFieldDef_19 w (a - b) := by
  rw [← geom_sum₂_mul, aux_eq_lem_8146]
  have : Core.numberFieldDef_19 w (∑ j ∈ Finset.range i, a ^ j * b ^ (i - 1 - j)) ≤ 1 := by
    refine sum_le_of_finset_lem_115 w _ _ _ zero_le_one fun j _ => ?_
    rw [aux_eq_lem_8146, aux_eq_lem_1386, aux_eq_lem_1386]
    exact mul_le_one₀ (pow_le_one₀ (AbsoluteValue.nonneg _ _) ha) (pow_nonneg (AbsoluteValue.nonneg _ _) _)
      (pow_le_one₀ (AbsoluteValue.nonneg _ _) hb)
  calc _ ≤ 1 * Core.numberFieldDef_19 w (a - b) := mul_le_mul_of_nonneg_right this (AbsoluteValue.nonneg _ _)
    _ = _ := one_mul _

end h_step_33793

section aux_sym_9507
variable {F : Type*} [Field F]

theorem finset_sum_eq_zero_lem_9 (k : ℕ) (b : ℕ → F) (aux_sym_3548 V s : F) (hs : s ≠ 0)
    (h : ∑ n ∈ Finset.range (k + 1), b n * s ^ n * V ^ (k - n) = 0) :
    ∑ i ∈ Finset.range (k + 1), b (k - i) * aux_sym_3548 ^ (k - i) * (aux_sym_3548 * V / s) ^ i = 0 := by
  have hsk : s ^ k ≠ 0 := pow_ne_zero _ hs
  have key : s ^ k * ∑ i ∈ Finset.range (k + 1), b (k - i) * aux_sym_3548 ^ (k - i) * (aux_sym_3548 * V / s) ^ i =
      aux_sym_3548 ^ k * ∑ n ∈ Finset.range (k + 1), b n * s ^ n * V ^ (k - n) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_range_reflect (fun n => aux_sym_3548 ^ k * (b n * s ^ n * V ^ (k - n)))]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
    have e1 : k + 1 - 1 - i = k - i := by omega
    have e2 : k - (k - i) = i := by omega
    have aux_sym_7858 : s ^ k = s ^ (k - i) * s ^ i := by rw [← pow_add]; congr 1; omega
    have aux_sym_755 : aux_sym_3548 ^ k = aux_sym_3548 ^ (k - i) * aux_sym_3548 ^ i := by rw [← pow_add]; congr 1; omega
    simp only [e1, e2]
    rw [aux_sym_7858, aux_sym_755, div_pow, mul_pow]
    field_simp
  rw [h, mul_zero] at key
  exact (mul_eq_zero.1 key).resolve_left hsk

theorem aux_sym_8810 (ξ x : Fin 10 → F) (lam : Fin 10 → aux_sym_703) (hx : ∀ i, aeval ξ (lam i) = x i) :
    (ev ξ).comp (bind₁ lam : aux_sym_703 →ₐ[ℤ] aux_sym_703).toRingHom = ev x := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [ev]
  · intro i; simp [ev, hx]

theorem poly_finset_mem_lem_8 (ξ x : Fin 10 → F) (lam : Fin 10 → aux_sym_703) (hx : ∀ i, aeval ξ (lam i) = x i)
    (μ T' c : ℕ) (N aux_sym_8204 : Polynomial aux_sym_703) (α β' : aux_sym_703) (t : F) :
    ((polyFinsetCoeffDef_11 lam μ T' c N aux_sym_8204 α β').map (ev ξ)).eval t =
      (((T' + μ).factorial : F) ^ aux_sym_8204.natDegree) * aeval ξ α * (N.map (ev ξ)).eval t +
        aeval ξ β' * ∑ i ∈ Finset.range (aux_sym_8204.natDegree + 1), aeval ξ (aux_sym_8204.coeff (aux_sym_8204.natDegree - i)) *
          ((T' + μ).factorial : F) ^ (aux_sym_8204.natDegree - i) *
          (t * (polyFinsetSumDef_3 μ (T' + μ) c).eval₂ (ev x) t) ^ i := by
  have hb : ((polyFinsetSumDef_3 μ (T' + μ) c).map (bind₁ lam)).map (ev ξ) = (polyFinsetSumDef_3 μ (T' + μ) c).map (ev x) := by
    rw [Polynomial.map_map]
    congr 1
    exact aux_sym_8810 ξ x lam hx
  simp only [polyFinsetCoeffDef_11, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum,
    Polynomial.map_pow, Polynomial.map_X, hb, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_map]
  simp [ev]

end aux_sym_9507

theorem aux_lem_23463 : numberFieldPolyAevalDef := by
  intro F _ _ w y q ξ lam hx hξ μ T' c N aux_sym_8204 α β' ht hN hP hcong
  have h_step_25038 : ∀ i, Core.numberFieldDef_19 w (ξ i) ≤ 1 := fun i => aux_le_lem_5740 w _ (hξ i)
  have hxa : ∀ i, Core.numberFieldDef_19 w (auxDef_2825 y q i) ≤ 1 := fun i => by rw [← hx i]; exact aeval_le_lem_4 w ξ h_step_25038 _
  have aux_sym_7163 : Core.numberFieldDef_19 w (q 0 - y 0) ≤ 1 := by rw [← aeval_eq_lem_69 y q]; exact aeval_le_lem_4 w _ hxa _
  set t := q 0 - y 0 with h_step_26333
  set B := (polyFinsetSumDef_3 μ (T' + μ) c).eval₂ (ev (auxDef_2825 y q)) t with h_step_32497
  set V := aeval (auxDef_2825 y q) (sumDef_144 μ c) with h_step_44768
  set k := aux_sym_8204.natDegree with hk
  set aux_sym_3548 : F := ((T' + μ).factorial : F) with h_step_16102
  have h_step_37978 : Core.numberFieldDef_19 w (t * B) ≤ 1 := by
    rw [aux_eq_lem_8146]
    exact mul_le_one₀ aux_sym_7163 (AbsoluteValue.nonneg _ _) (eval_le_of_poly_lem_10 w _ hxa _ t aux_sym_7163)
  have htT : Core.numberFieldDef_19 w t ^ T' ≤ 1 := pow_le_one₀ (AbsoluteValue.nonneg _ _) aux_sym_7163
  have hua : Core.numberFieldDef_19 w (aux_sym_3548 * V / t ^ μ) ≤ 1 := by
    have : aux_sym_3548 * V / t ^ μ = (aux_sym_3548 * V / t ^ μ - t * B) + t * B := by ring
    rw [this]
    exact (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le (hcong.trans htT) h_step_37978)
  have hS0 := finset_sum_eq_zero_lem_9 k (fun n => aeval ξ (aux_sym_8204.coeff n)) aux_sym_3548 V (t ^ μ) (pow_ne_zero _ ht) hP
  rw [poly_finset_mem_lem_8 ξ (auxDef_2825 y q) lam hx, hN, mul_zero, zero_add, aux_eq_lem_8146]
  refine (mul_le_of_le_one_left (AbsoluteValue.nonneg _ _) (aeval_le_lem_4 w ξ h_step_25038 β')).trans ?_
  rw [← sub_zero (∑ i ∈ Finset.range (k + 1), _), ← hS0, ← Finset.sum_sub_distrib]
  refine sum_le_of_finset_lem_115 w _ _ _ (pow_nonneg (AbsoluteValue.nonneg _ _) _) fun i _ => ?_
  rw [← mul_sub, aux_eq_lem_8146]
  have h1 : Core.numberFieldDef_19 w (aeval ξ (aux_sym_8204.coeff (k - i)) * aux_sym_3548 ^ (k - i)) ≤ 1 := by
    rw [aux_eq_lem_8146, aux_eq_lem_1386]
    exact mul_le_one₀ (aeval_le_lem_4 w ξ h_step_25038 _) (pow_nonneg (AbsoluteValue.nonneg _ _) _)
      (pow_le_one₀ (AbsoluteValue.nonneg _ _) (aux_le_lem_7089 w _))
  have h2 : Core.numberFieldDef_19 w ((t * B) ^ i - (aux_sym_3548 * V / t ^ μ) ^ i) ≤ Core.numberFieldDef_19 w t ^ T' := by
    refine (aux_le_lem_10222 w _ _ h_step_37978 hua i).trans ?_
    rw [aux_eq_lem_9290]
    exact hcong
  calc _ ≤ 1 * Core.numberFieldDef_19 w t ^ T' := mul_le_mul h1 h2 (AbsoluteValue.nonneg _ _) zero_le_one
    _ = _ := one_mul _

end
end aux_sym_8266.X.AuxNs669

namespace aux_sym_8266.X

theorem aux_lem_1785 : aux_sym_8266.X.numberFieldAevalEvalDef := aux_sym_8266.X.AuxNs669.aux_lem_5576

theorem aux_lem_25808 : aux_sym_8266.X.numberFieldPolyAevalDef := aux_sym_8266.X.AuxNs669.aux_lem_23463

end aux_sym_8266.X
