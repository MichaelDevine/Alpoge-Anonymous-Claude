import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs13

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module WithZero aux_sym_5167.D

variable {K : Type} [Field K] [NumberField K]

def coeffSumDef_2 (P : (𝓞 K)[X][X]) : ℝ :=
  ∑ i ∈ P.support, ∑ j ∈ (P.coeff i).support, house (((P.coeff i).coeff j : 𝓞 K) : K)

section h_step_1182
variable {R : Type*} [Semiring R] (f : R → ℝ)

private def coeffSumDef_11 (p : R[X]) : ℝ := ∑ j ∈ p.support, f (p.coeff j)

variable {f}

private theorem coeff_sum_eq_of_finset_lem_12 (h0 : f 0 = 0) {p : R[X]} {s : Finset ℕ}
    (hs : p.support ⊆ s) :
    coeffSumDef_11 f p = ∑ j ∈ s, f (p.coeff j) :=
  Finset.sum_subset hs fun _ _ hj => by rw [notMem_support_iff.mp hj, h0]

private theorem aux_le_lem_2965 (hnn : ∀ a, 0 ≤ f a) (p : R[X]) : 0 ≤ coeffSumDef_11 f p :=
  Finset.sum_nonneg fun _ _ => hnn _

private theorem coeff_le_of_poly_lem_3 (h0 : f 0 = 0) (hnn : ∀ a, 0 ≤ f a) (p : R[X]) (j : ℕ) :
    f (p.coeff j) ≤ coeffSumDef_11 f p := by
  by_cases hj : j ∈ p.support
  · exact Finset.single_le_sum (f := fun i => f (p.coeff i)) (fun i _ => hnn _) hj
  · rw [notMem_support_iff.mp hj, h0]
    exact aux_le_lem_2965 hnn p

private theorem aux_eq_zero_lem_1709 : coeffSumDef_11 f (0 : R[X]) = 0 := by
  simp [coeffSumDef_11]

private theorem aux_lem_20747 (h0 : f 0 = 0) (n : ℕ) (c : R) : coeffSumDef_11 f (monomial n c) =
    f c := by
  rw [coeff_sum_eq_of_finset_lem_12 h0 (support_monomial_subset n c), Finset.sum_singleton,
      coeff_monomial_same]

private theorem aux_le_lem_4107 (h0 : f 0 = 0) (aux_sym_1264 : ∀ a b, f (a + b) ≤ f a + f b) (p q : R[X]) :
    coeffSumDef_11 f (p + q) ≤ coeffSumDef_11 f p + coeffSumDef_11 f q := by
  rw [coeff_sum_eq_of_finset_lem_12 h0 (support_add (p := p) (q := q)),
    coeff_sum_eq_of_finset_lem_12 h0 (Finset.subset_union_left (s₂ := q.support)),
    coeff_sum_eq_of_finset_lem_12 h0 (Finset.subset_union_right (s₁ := p.support)),
        ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by rw [coeff_add]; exact aux_sym_1264 _ _

private theorem sum_le_of_finset_lem_17 (h0 : f 0 = 0) (aux_sym_1264 : ∀ a b, f (a + b) ≤ f a + f b) {ι : Type*}
    (s : Finset ι) (g : ι → R[X]) : coeffSumDef_11 f (∑ i ∈ s, g i) ≤ ∑ i ∈ s, coeffSumDef_11 f (g i) :=
  Finset.le_sum_of_subadditive (coeffSumDef_11 f) aux_eq_zero_lem_1709.le (aux_le_lem_4107 h0 aux_sym_1264) s g

private theorem aux_le_lem_8748 (h0 : f 0 = 0) (aux_sym_1264 : ∀ a b, f (a + b) ≤ f a + f b)
    (hmul : ∀ a b, f (a * b) ≤ f a * f b) (p q : R[X]) :
    coeffSumDef_11 f (p * q) ≤ coeffSumDef_11 f p * coeffSumDef_11 f q := by
  calc coeffSumDef_11 f (p * q)
      = coeffSumDef_11 f (∑ i ∈ p.support, ∑ j ∈ q.support,
          monomial (i + j) (p.coeff i * q.coeff j)) := by
        rw [mul_eq_sum_sum]; rfl
    _ ≤ ∑ i ∈ p.support, coeffSumDef_11 f (∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j)) :=
        sum_le_of_finset_lem_17 h0 aux_sym_1264 _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, coeffSumDef_11 f (monomial (i + j) (p.coeff i * q.coeff j)) :=
        Finset.sum_le_sum fun i _ => sum_le_of_finset_lem_17 h0 aux_sym_1264 _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, f (p.coeff i) * f (q.coeff j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [aux_lem_20747 h0]; exact hmul _ _
    _ = coeffSumDef_11 f p * coeffSumDef_11 f q := by rw [coeffSumDef_11, coeffSumDef_11, Finset.sum_mul_sum]

private theorem aux_le_lem_3661 (h0 : f 0 = 0) (aux_sym_1264 : ∀ a b, f (a + b) ≤ f a + f b) (m : ℕ) (a : R) :
    f (m • a) ≤ m * f a := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [succ_nsmul]
    push_cast
    linarith [aux_sym_1264 (m • a) a]

private theorem poly_le_lem_162 (h0 : f 0 = 0) (aux_sym_1264 : ∀ a b, f (a + b) ≤ f a + f b)
    (hnn : ∀ a, 0 ≤ f a) (p : R[X]) : coeffSumDef_11 f (derivative p) ≤ p.natDegree * coeffSumDef_11 f p := by
  calc coeffSumDef_11 f (derivative p)
      = coeffSumDef_11 f (∑ n ∈ p.support, C (p.coeff n * n) * X ^ (n - 1)) := by
        rw [derivative_apply]; rfl
    _ ≤ ∑ n ∈ p.support, coeffSumDef_11 f (C (p.coeff n * n) * X ^ (n - 1)) := sum_le_of_finset_lem_17 h0 aux_sym_1264 _ _
    _ ≤ ∑ n ∈ p.support, (p.natDegree : ℝ) * f (p.coeff n) := Finset.sum_le_sum fun n hn => by
        rw [C_mul_X_pow_eq_monomial, aux_lem_20747 h0, ← nsmul_eq_mul']
        exact (aux_le_lem_3661 h0 aux_sym_1264 n _).trans <| mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (le_natDegree_of_mem_supp n hn)) (hnn _)
    _ = p.natDegree * coeffSumDef_11 f p := by rw [coeffSumDef_11, Finset.mul_sum]

end h_step_1182

private def auxDef_7747 (a : 𝓞 K) : ℝ := house (a : K)

private theorem aux_eq_zero_lem_1640 : auxDef_7747 (0 : 𝓞 K) = 0 := by
  simp [auxDef_7747, house]

private theorem aux_le_lem_7359 (a : 𝓞 K) : 0 ≤ auxDef_7747 a := house_nonneg _

private theorem aux_le_lem_4565 (a b : 𝓞 K) : auxDef_7747 (a + b) ≤ auxDef_7747 a + auxDef_7747 b := by
  simpa [auxDef_7747] using house_add_le (a : K) b

private theorem aux_le_lem_2292 (a b : 𝓞 K) : auxDef_7747 (a * b) ≤ auxDef_7747 a * auxDef_7747 b := by
  simpa [auxDef_7747] using house_mul_le (a : K) b

private def auxDef_11485 (p : (𝓞 K)[X]) : ℝ := coeffSumDef_11 auxDef_7747 p

private theorem aux_eq_zero_lem_1235 : auxDef_11485 (0 : (𝓞 K)[X]) = 0 := aux_eq_zero_lem_1709

private theorem aux_le_lem_2890 (p : (𝓞 K)[X]) : 0 ≤ auxDef_11485 p :=
  aux_le_lem_2965 aux_le_lem_7359 p

private theorem aux_le_lem_9631 (p q : (𝓞 K)[X]) :
    auxDef_11485 (p + q) ≤ auxDef_11485 p + auxDef_11485 q :=
  aux_le_lem_4107 aux_eq_zero_lem_1640 aux_le_lem_4565 p q

private theorem aux_le_lem_4445 (p q : (𝓞 K)[X]) :
    auxDef_11485 (p * q) ≤ auxDef_11485 p * auxDef_11485 q :=
  aux_le_lem_8748 aux_eq_zero_lem_1640 aux_le_lem_4565 aux_le_lem_2292 p q

private theorem aux_eq_lem_6085 (P : (𝓞 K)[X][X]) : coeffSumDef_2 P = coeffSumDef_11 auxDef_11485 P := rfl

theorem aux_le_lem_2046 (P : (𝓞 K)[X][X]) : 0 ≤ coeffSumDef_2 P :=
  aux_le_lem_2965 aux_le_lem_2890 P

theorem coeff_le_lem_19 (P : (𝓞 K)[X][X]) (i j : ℕ) :
    house (((P.coeff i).coeff j : 𝓞 K) : K) ≤ coeffSumDef_2 P :=
  (coeff_le_of_poly_lem_3 aux_eq_zero_lem_1640 aux_le_lem_7359 (P.coeff i) j).trans
    ((coeff_le_of_poly_lem_3 aux_eq_zero_lem_1235 aux_le_lem_2890 P i).trans_eq (aux_eq_lem_6085 P).symm)

theorem coeff_sum_eq_lem_5 (p : (𝓞 K)[X]) :
    coeffSumDef_2 (C p) = ∑ j ∈ p.support, house ((p.coeff j : 𝓞 K) : K) := by
  rw [aux_eq_lem_6085, ← monomial_zero_left, aux_lem_20747 aux_eq_zero_lem_1235]
  rfl

theorem aux_le_lem_2549 (P Q : (𝓞 K)[X][X]) : coeffSumDef_2 (P + Q) ≤ coeffSumDef_2 P + coeffSumDef_2 Q :=
  aux_le_lem_4107 aux_eq_zero_lem_1235 aux_le_lem_9631 P Q

theorem aux_le_lem_5221 (P Q : (𝓞 K)[X][X]) : coeffSumDef_2 (P * Q) ≤ coeffSumDef_2 P * coeffSumDef_2 Q :=
  aux_le_lem_8748 aux_eq_zero_lem_1235 aux_le_lem_9631 aux_le_lem_4445 P Q

theorem aux_le_lem_3822 (P : (𝓞 K)[X][X]) (n : ℕ) : coeffSumDef_2 (P ^ n) ≤ max 1 (coeffSumDef_2 P) ^ n := by
  induction n with
  | zero =>
    have h1 : house (1 : K) = 1 := by simpa using house_pow (1 : K) 0
    rw [pow_zero, pow_zero, aux_eq_lem_6085, ← C_1, ← monomial_zero_left,
      aux_lem_20747 aux_eq_zero_lem_1235, auxDef_11485, ← C_1, ← monomial_zero_left,
      aux_lem_20747 aux_eq_zero_lem_1640, auxDef_7747]
    simp [h1]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (aux_le_lem_5221 _ _).trans <| mul_le_mul ih (le_max_right _ _) (aux_le_lem_2046 P)
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) n)

theorem poly_le_lem_151 (P : (𝓞 K)[X][X]) :
    coeffSumDef_2 (derivative P) ≤ P.natDegree * coeffSumDef_2 P :=
  poly_le_lem_162 aux_eq_zero_lem_1235 aux_le_lem_9631 aux_le_lem_2890 P

theorem sum_le_of_poly_coeff_lem_2 (P : (𝓞 K)[X][X]) (n : ℕ) (hn : ∀ i, (P.coeff i).natDegree ≤ n) :
    coeffSumDef_2 (P.sum fun i p => monomial i (derivative p)) ≤ n * coeffSumDef_2 P := by
  rw [aux_eq_lem_6085, aux_eq_lem_6085, Polynomial.sum_def]
  calc coeffSumDef_11 auxDef_11485 (∑ i ∈ P.support, monomial i (derivative (P.coeff i)))
      ≤ ∑ i ∈ P.support, coeffSumDef_11 auxDef_11485 (monomial i (derivative (P.coeff i))) :=
        sum_le_of_finset_lem_17 aux_eq_zero_lem_1235 aux_le_lem_9631 _ _
    _ ≤ ∑ i ∈ P.support, (n : ℝ) * auxDef_11485 (P.coeff i) := Finset.sum_le_sum fun i _ => by
        rw [aux_lem_20747 aux_eq_zero_lem_1235]
        exact (poly_le_lem_162 aux_eq_zero_lem_1640 aux_le_lem_4565 aux_le_lem_7359 _).trans <|
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn i)) (aux_le_lem_2890 _)
    _ = n * coeffSumDef_11 auxDef_11485 P := by rw [coeffSumDef_11, Finset.mul_sum]

private theorem exp_coeff_le_lem {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (h : AuxNs302 P n Λ)
    (i j : ℕ) :
    house (((P.coeff i).coeff j : 𝓞 K) : K) ≤ Real.exp Λ := by
  have hl := (h.2 i).2 j
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at hl
  exact (le_max_right _ _).trans hl

theorem exp_le_lem_158 {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (h : AuxNs302 P n Λ) :
    coeffSumDef_2 P ≤ (n + 1) ^ 2 * Real.exp Λ := by
  rw [aux_eq_lem_6085, coeff_sum_eq_of_finset_lem_12 aux_eq_zero_lem_1235
      (supp_subset_range (Nat.lt_succ_of_le h.1))]
  calc ∑ i ∈ Finset.range (n + 1), auxDef_11485 (P.coeff i)
      ≤ ∑ i ∈ Finset.range (n + 1), ((n + 1) * Real.exp Λ : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [auxDef_11485, coeff_sum_eq_of_finset_lem_12 aux_eq_zero_lem_1640
          (supp_subset_range (Nat.lt_succ_of_le (h.2 i).1))]
        calc ∑ j ∈ Finset.range (n + 1), auxDef_7747 ((P.coeff i).coeff j)
            ≤ ∑ j ∈ Finset.range (n + 1), Real.exp Λ :=
              Finset.sum_le_sum fun j _ => exp_coeff_le_lem h i j
          _ = (n + 1) * Real.exp Λ := by simp
    _ = (n + 1) ^ 2 * Real.exp Λ := by simp; ring

theorem of_poly_exp_lem {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (aux_sym_8921 : P.natDegree ≤ n)
    (h_step_13311 : ∀ i, (P.coeff i).natDegree ≤ n) (h : coeffSumDef_2 P ≤ Real.exp Λ) : AuxNs302 P n Λ := by
  refine ⟨aux_sym_8921, fun i => ⟨h_step_13311 i, fun j => ?_⟩⟩
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact max_le (Real.one_le_exp hΛ) ((coeff_le_lem_19 P i j).trans h)

end aux_sym_4781.AuxNs4211
