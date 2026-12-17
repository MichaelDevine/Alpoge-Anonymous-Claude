import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly52

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace aux_sym_8266.M.DerivationMvpolyNs13

open MvPolynomial aux_sym_8266 aux_sym_8266.M Finset

section
variable (k : Type) [CommRing k]

theorem aux_eq_lem_6407 (i : Fin 5) : e k (X i) = ![0, 0, aux_sym_7821 k ^ 2 - auxDef_14107 k, 4 * (aux_sym_7821 k * auxDef_14107 k - auxDef_12785 k),
    6 * (aux_sym_7821 k * auxDef_12785 k - auxDef_14107 k ^ 2)] i := by
  fin_cases i <;> simp [e, pderiv_X, Pi.single_apply]

theorem aux_eq_lem_7413 (i : Fin 5) : h k (X i) = ![0, 0, 2 * aux_sym_7821 k, 4 * auxDef_14107 k, 6 * auxDef_12785 k] i := by
  fin_cases i <;> simp [h, pderiv_X, Pi.single_apply]

theorem aux_eq_lem_927 (i : Fin 5) : aux_sym_5926 k (X i) = ![0, 0, 1, 0, 0] i := by
  fin_cases i <;> simp [aux_sym_5926, pderiv_X, Pi.single_apply]

theorem aux_sym_5869 (i : Fin 5) : e k (X i) = ![0, 0, X 2 ^ 2 - X 3, 4 * (X 2 * X 3 - X 4),
    6 * (X 2 * X 4 - X 3 ^ 2)] i := by
  fin_cases i <;> simp [e, pderiv_X, aux_sym_7821, auxDef_14107, auxDef_12785]

theorem aux_sym_10169 (i : Fin 5) : h k (X i) = ![0, 0, 2 * X 2, 4 * X 3, 6 * X 4] i := by
  fin_cases i <;> simp [h, pderiv_X, aux_sym_7821, auxDef_14107, auxDef_12785]

theorem aux_sym_5288 (i : Fin 5) : aux_sym_5926 k (X i) = ![0, 0, 1, 0, 0] i := by
  fin_cases i <;> simp [aux_sym_5926, pderiv_X]

theorem aux_eq_lem_12906 (i : Fin 5) : D k (X i) = ![1, -(2 * X 1 ^ 2 * (2 * X 0 - 1)),
    X 1 * (X 2 ^ 2 - X 3) + X 1 * X 0 * (X 0 - 1), X 1 * (4 * (X 2 * X 3 - X 4)),
    X 1 * (6 * (X 2 * X 4 - X 3 ^ 2))] i := by
  fin_cases i
  · exact aux_eq_lem_6763 k
  · exact aux_eq_lem_12326 k
  · exact aux_eq_lem_10204 k
  · exact aux_eq_lem_8468 k
  · exact aux_eq_lem_15099 k

theorem eq_zero_of_derivation_lem_45 (δ : Derivation k (auxDef_8039 k) (auxDef_8039 k)) (n : ℕ) [n.AtLeastTwo] :
    δ (OfNat.ofNat n : auxDef_8039 k) = 0 := by
  rw [← Nat.cast_ofNat (R := auxDef_8039 k)]
  exact δ.map_natCast _

theorem aux_decl_328 (δ : Derivation k (auxDef_8039 k) (auxDef_8039 k)) : δ 2 = 0 := eq_zero_of_derivation_lem_45 k δ 2
theorem aux_sym_5663 (δ : Derivation k (auxDef_8039 k) (auxDef_8039 k)) : δ 4 = 0 := eq_zero_of_derivation_lem_45 k δ 4
theorem aux_sym_7310 (δ : Derivation k (auxDef_8039 k) (auxDef_8039 k)) : δ 6 = 0 := eq_zero_of_derivation_lem_45 k δ 6

end

noncomputable def auxDef_9505 (i : ℕ) : Matrix (Fin 3) (Fin 3) (auxDef_8039 ℚ) := (aux_sym_2822 ℚ).map ((D ℚ)^[i])

theorem eq_of_matrix_lem_114 (P Q : Matrix (Fin 3) (Fin 3) (auxDef_8039 ℚ)) :
    (P * Q).map (D ℚ) = P.map (D ℚ) * Q + P * Q.map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sum_eq_of_matrix_finset_lem (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → Matrix (Fin 3) (Fin 3) (auxDef_8039 ℚ)) :
    (∑ x ∈ s, F x).map (D ℚ) = ∑ x ∈ s, (F x).map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp [Matrix.sum_apply, map_sum]

theorem eq_of_matrix_lem_477 (c : ℕ) (P : Matrix (Fin 3) (Fin 3) (auxDef_8039 ℚ)) :
    (c • P).map (D ℚ) = c • P.map (D ℚ) := by
  refine Matrix.ext fun m k => ?_
  simp only [Matrix.map_apply, Matrix.smul_apply, map_nsmul]

theorem aux_eq_lem_13150 (i : ℕ) : (auxDef_9505 i).map (D ℚ) = auxDef_9505 (i + 1) := by
  refine Matrix.ext fun m k => ?_
  simp only [auxDef_9505, Matrix.map_apply, Function.iterate_succ_apply']

theorem sum_eq_lem_82 (n : ℕ) :
    matrixDef_248 (n + 1) = ∑ aux_sym_9412 ∈ antidiagonal n, n.choose aux_sym_9412.1 • (auxDef_9505 aux_sym_9412.1 * matrixDef_248 aux_sym_9412.2) := by
  induction n with
  | zero =>
    refine Matrix.ext fun m k => ?_
    simp [matrixDef_248, auxDef_9505, Matrix.one_apply, apply_ite (D ℚ)]
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => auxDef_9505 i * matrixDef_248 j) n]
    show (matrixDef_248 (n + 1)).map (D ℚ) + matrixDef_248 (n + 1) * aux_sym_2822 ℚ = _
    rw [ih, sum_eq_of_matrix_finset_lem, Finset.sum_mul]
    simp only [eq_of_matrix_lem_477, eq_of_matrix_lem_114, aux_eq_lem_13150, smul_mul_assoc, matrixDef_248]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun aux_sym_9412 hij => ?_
    rw [← n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
    simp only [mul_add, smul_add, Matrix.mul_assoc]
    abel

theorem aux_lem_29243 (i j : ℕ) : ((i + j).factorial : ℚ)⁻¹ * ((i + j).choose i : ℚ) =
    (i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹ := by
  have h0 := Nat.add_choose_mul_factorial_mul_factorial i j
  rw [← Nat.choose_symm_add] at h0
  have h := congrArg (fun t : ℕ => (t : ℚ)) h0
  push_cast at h
  have hi : (i.factorial : ℚ) ≠ 0 := by positivity
  have hj : (j.factorial : ℚ) ≠ 0 := by positivity
  have hc : ((i + j).choose i : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right i j)).ne'
  rw [← h]
  field_simp

theorem term (i j : ℕ) (x y : auxDef_8039 ℚ) :
    ((i + j).factorial : ℚ)⁻¹ • ((i + j).choose i • (x * y)) =
      ((i.factorial : ℚ)⁻¹ • x) * ((j.factorial : ℚ)⁻¹ • y) := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_mul_smul_comm, aux_lem_29243]

theorem aux_eq_lem_11348 (n : ℕ) (z : auxDef_8039 ℚ) :
    (((n + 1).factorial : ℚ)⁻¹ • z) * ((n : auxDef_8039 ℚ) + 1) = ((n.factorial : ℚ)⁻¹) • z := by
  rw [show ((n : auxDef_8039 ℚ) + 1) = algebraMap ℚ (auxDef_8039 ℚ) (n + 1) by simp, mul_comm,
    ← Algebra.smul_def, smul_smul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp

theorem aux_sym_5726 (k : Fin 3) (x : auxDef_8039 ℚ) :
    V ℚ k (D ℚ x) = D ℚ (V ℚ k x) + ∑ p : Fin 3, aux_sym_2822 ℚ p k * V ℚ p x := by
  have ha : D ℚ (e ℚ x) - e ℚ (D ℚ x) = aux_sym_2906 ℚ * h ℚ x := by
    have key : ⁅D ℚ, e ℚ⁆ = aux_sym_2906 ℚ • h ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [aux_sym_5869, aux_sym_10169, aux_sym_5288, aux_eq_lem_12906, aux_decl_328, aux_sym_5663, aux_sym_7310, aux_sym_2906, aux_sym_2453, aux_sym_6285, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  have hb : D ℚ (h ℚ x) - h ℚ (D ℚ x) = -2 * aux_sym_2453 ℚ * e ℚ x + 2 * aux_sym_2906 ℚ * aux_sym_5926 ℚ x := by
    have key : ⁅D ℚ, h ℚ⁆ = (-2 * aux_sym_2453 ℚ) • e ℚ + (2 * aux_sym_2906 ℚ) • aux_sym_5926 ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [aux_sym_5869, aux_sym_10169, aux_sym_5288, aux_eq_lem_12906, aux_decl_328, aux_sym_5663, aux_sym_7310, aux_sym_2906, aux_sym_2453, aux_sym_6285, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  have hc : D ℚ (aux_sym_5926 ℚ x) - aux_sym_5926 ℚ (D ℚ x) = -(aux_sym_2453 ℚ * h ℚ x) := by
    have key : ⁅D ℚ, aux_sym_5926 ℚ⁆ = (-(aux_sym_2453 ℚ)) • h ℚ := by
      apply MvPolynomial.derivation_ext
      intro i
      rw [Derivation.commutator_apply]
      fin_cases i <;>
        simp [aux_sym_5869, aux_sym_10169, aux_sym_5288, aux_eq_lem_12906, aux_decl_328, aux_sym_5663, aux_sym_7310, aux_sym_2906, aux_sym_2453, aux_sym_6285, Derivation.leibniz,
          Derivation.leibniz_pow] <;> ring
    have := congrArg (fun δ => δ x) key
    simpa [Derivation.commutator_apply] using this
  fin_cases k <;> simp [V, aux_sym_2822, matrixDef_123, Fin.sum_univ_three]
  · linear_combination -ha
  · linear_combination -hb
  · linear_combination -hc

theorem sum_mem_lem_33 (b : auxDef_8039 ℚ) (n : ℕ) : ∀ k : Fin 3, V ℚ k ((D ℚ)^[n] b) =
    ∑ m : Fin 3, ∑ aux_sym_9412 ∈ antidiagonal n,
      n.choose aux_sym_9412.1 • (matrixDef_248 aux_sym_9412.1 m k * (D ℚ)^[aux_sym_9412.2] (V ℚ m b)) := by
  induction n with
  | zero =>
    intro k
    simp [matrixDef_248, Matrix.one_apply]
  | succ n ih =>
    intro k
    have hp : ∀ m : Fin 3, ∑ aux_sym_9412 ∈ antidiagonal (n + 1),
        (n + 1).choose aux_sym_9412.1 • (matrixDef_248 aux_sym_9412.1 m k * (D ℚ)^[aux_sym_9412.2] (V ℚ m b)) =
        ∑ aux_sym_9412 ∈ antidiagonal n, n.choose aux_sym_9412.1 • (matrixDef_248 aux_sym_9412.1 m k * (D ℚ)^[aux_sym_9412.2 + 1] (V ℚ m b)) +
        ∑ aux_sym_9412 ∈ antidiagonal n, n.choose aux_sym_9412.2 • (matrixDef_248 (aux_sym_9412.1 + 1) m k * (D ℚ)^[aux_sym_9412.2] (V ℚ m b)) :=
      fun m => sum_antidiagonal_choose_succ_nsmul
        (fun i j => matrixDef_248 i m k * (D ℚ)^[j] (V ℚ m b)) n
    rw [Finset.sum_congr rfl fun m _ => hp m, Function.iterate_succ_apply', aux_sym_5726, ih]
    simp only [ih, Fin.sum_univ_three, map_add, map_sum, map_nsmul, Derivation.leibniz,
      smul_eq_mul, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun aux_sym_9412 hij => ?_
    rw [← n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
    simp only [matrixDef_248, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Function.iterate_succ_apply', nsmul_eq_mul]
    ring

end aux_sym_8266.M.DerivationMvpolyNs13

namespace aux_sym_8266.M

open MvPolynomial aux_sym_8266 Finset aux_sym_8266.M.DerivationMvpolyNs13

theorem aux_lem_25966 : auxDef_8528 := by
  intro k _ b
  have key : ⁅D k, e k⁆ = aux_sym_2906 k • h k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [aux_sym_5869, aux_sym_10169, aux_sym_5288, aux_eq_lem_12906, aux_decl_328, aux_sym_5663, aux_sym_7310, aux_sym_2906, aux_sym_2453, aux_sym_6285, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem aux_lem_14418 : auxDef_6462 := by
  intro k _ b
  have key : ⁅D k, h k⁆ = (-2 * aux_sym_2453 k) • e k + (2 * aux_sym_2906 k) • aux_sym_5926 k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [aux_sym_5869, aux_sym_10169, aux_sym_5288, aux_eq_lem_12906, aux_decl_328, aux_sym_5663, aux_sym_7310, aux_sym_2906, aux_sym_2453, aux_sym_6285, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem aux_lem_25755 : auxDef_5120 := by
  intro k _ b
  have key : ⁅D k, aux_sym_5926 k⁆ = (-(aux_sym_2453 k)) • h k := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.commutator_apply]
    fin_cases i <;>
      simp [aux_sym_5869, aux_sym_10169, aux_sym_5288, aux_eq_lem_12906, aux_decl_328, aux_sym_5663, aux_sym_7310, aux_sym_2906, aux_sym_2453, aux_sym_6285, Derivation.leibniz,
        Derivation.leibniz_pow] <;> ring
  have := congrArg (fun δ => δ b) key
  simpa [Derivation.commutator_apply] using this

theorem aux_lem_16234 : detDef_12 := by
  intro k _
  simp only [matrixDef_156, V, auxDef_9338, Matrix.det_fin_three, Matrix.of_apply]
  simp [aux_eq_lem_6407, aux_eq_lem_7413, aux_eq_lem_927, AuxNs261]
  ring

theorem aux_lem_16502 : auxDef_802 := by
  intro k _
  have hl := aux_eq_lem_6763 k
  have ha := aux_eq_lem_12326 k
  simp only [aux_sym_6612, map_sub, Derivation.leibniz, smul_eq_mul, hl, ha]
  have h2 : D k (2 : auxDef_8039 k) = 0 := by
    have := (D k).map_natCast 2
    simpa using this
  have h1 : D k (1 : auxDef_8039 k) = 0 := (D k).map_one_eq_zero
  rw [h2, h1]
  ring

theorem aux_lem_27390 : powerSeriesDef_22 := by
  unfold powerSeriesDef_22
  refine Matrix.ext fun m k => PowerSeries.ext fun j => ?_
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, AuxNs5395, Matrix.of_apply, derivationPowerSeriesCoeffDef,
    PowerSeries.coeff_derivative, PowerSeries.coeff_mk, map_add, map_sum,
    PowerSeries.coeff_mul_C, matrixDef_248]
  rw [aux_eq_lem_11348]
  simp only [Derivation.map_smul, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, smul_add,
    Finset.smul_sum, smul_mul_assoc]

theorem aux_lem_18277 : powerSeriesDef_6 := by
  unfold powerSeriesDef_6
  refine Matrix.ext fun m k => PowerSeries.ext fun n => ?_
  rw [Matrix.map_apply, PowerSeries.coeff_derivative, Matrix.mul_apply, map_sum]
  simp only [AuxNs5395, Matrix.of_apply, PowerSeries.coeff_mk, PowerSeries.coeff_mul, powerSeriesDef_30,
    Matrix.map_apply]
  rw [aux_eq_lem_11348, sum_eq_lem_82]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Finset.smul_sum, auxDef_9505,
    Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun aux_sym_9412 hij => ?_
  obtain ⟨i, j⟩ := aux_sym_9412
  have hn : i + j = n := mem_antidiagonal.1 hij
  subst hn
  exact term i j _ _

theorem aux_lem_15328 : sumDef_103 := by
  intro k b
  refine PowerSeries.ext fun n => ?_
  simp only [derivationPowerSeriesCoeffDef, powerSeriesDef_30, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_mul, AuxNs5395,
    Matrix.of_apply, Derivation.map_smul]
  rw [sum_mem_lem_33 b n k]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun aux_sym_9412 hij => ?_
  obtain ⟨i, j⟩ := aux_sym_9412
  have hn : i + j = n := mem_antidiagonal.1 hij
  subst hn
  exact term i j _ _

theorem aux_lem_17743 : powerSeriesCoeffDef_8 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [AuxNs5395, matrixDef_248]
  · simp [AuxNs5395, matrixDef_248, aux_sym_2822, matrixDef_123]
  · simp [AuxNs5395, matrixDef_248, aux_sym_2822, matrixDef_123, Matrix.mul_apply, Fin.sum_univ_three]
    rw [MvPolynomial.smul_eq_C_mul]
    have : (C (2⁻¹ : ℚ) : auxDef_8039 ℚ) * 2 = 1 := by
      rw [show (2 : auxDef_8039 ℚ) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
    linear_combination (aux_sym_2453 ℚ ^ 2) * this

theorem aux_lem_6705 : aux_sym_1090 :=
  ⟨aux_lem_25966, aux_lem_14418, aux_lem_25755, aux_lem_16234, aux_lem_16502, aux_lem_27390, aux_lem_18277, aux_lem_15328,
    aux_lem_17743⟩

end aux_sym_8266.M
