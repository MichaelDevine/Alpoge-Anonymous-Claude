import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation14
import Proofs.NumberField.NumberFieldMvpolyPolyEq
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq6
import Proofs.Derivation.DerivationMvpolyFinset5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.X.AuxNs669

open MvPolynomial NumberField IsDedekindDomain aux_sym_8266.G aux_sym_8266.E

noncomputable section

def aux_sym_2030 (P : Polynomial aux_sym_703) : ℕ := ∑ i ∈ P.support, aux_sym_1060 (P.coeff i)

theorem aux_eq_zero_lem_251 : aux_sym_1060 (0 : aux_sym_703) = 0 := by simp [aux_sym_1060]

theorem coeff_sum_eq_of_poly_lem_26 (P : Polynomial aux_sym_703) (S : Finset ℕ) (h : P.support ⊆ S) :
    aux_sym_2030 P = ∑ i ∈ S, aux_sym_1060 (P.coeff i) := by
  unfold aux_sym_2030
  apply Finset.sum_subset h
  intro i _ hi
  rw [Polynomial.notMem_support_iff.1 hi, aux_eq_zero_lem_251]

theorem aux_le_lem_10031 (a b : aux_sym_703) : aux_sym_1060 (a + b) ≤ aux_sym_1060 a + aux_sym_1060 b := by
  have := (aux_lem_18040 (Fin 10) (Fin 2) Finset.univ ![a, b]).1
  simpa [Fin.sum_univ_two] using this

theorem aux_le_lem_3409 (a b : aux_sym_703) : aux_sym_1060 (a * b) ≤ aux_sym_1060 a * aux_sym_1060 b := (aux_lem_25414 _ a b).1

theorem le_of_poly_lem_44 (P Q : Polynomial aux_sym_703) : aux_sym_2030 (P + Q) ≤ aux_sym_2030 P + aux_sym_2030 Q := by
  classical
  rw [coeff_sum_eq_of_poly_lem_26 (P + Q) (P.support ∪ Q.support) Polynomial.support_add,
    coeff_sum_eq_of_poly_lem_26 P (P.support ∪ Q.support) Finset.subset_union_left,
    coeff_sum_eq_of_poly_lem_26 Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact aux_le_lem_10031 _ _

theorem sum_le_of_poly_finset_lem_10 {ι : Type*} (s : Finset ι) (f : ι → Polynomial aux_sym_703) :
    aux_sym_2030 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, aux_sym_2030 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_2030]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (le_of_poly_lem_44 _ _).trans (Nat.add_le_add_left ih _)

theorem poly_le_lem_152 (n : ℕ) (a : aux_sym_703) : aux_sym_2030 (Polynomial.monomial n a) ≤ aux_sym_1060 a := by
  classical
  rw [coeff_sum_eq_of_poly_lem_26 _ {n} (Polynomial.support_monomial_subset n a)]
  simp

theorem le_of_poly_lem_92 (P Q : Polynomial aux_sym_703) : aux_sym_2030 (P * Q) ≤ aux_sym_2030 P * aux_sym_2030 Q := by
  rw [Polynomial.mul_eq_sum_sum]
  calc _ ≤ ∑ i ∈ P.support, aux_sym_2030 (Q.sum fun j a => Polynomial.monomial (i + j) (P.coeff i * a)) :=
        sum_le_of_poly_finset_lem_10 _ _
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support, aux_sym_1060 (P.coeff i) * aux_sym_1060 (Q.coeff j) :=
        Finset.sum_le_sum fun i _ => by
          simp only [Polynomial.sum]
          exact (sum_le_of_poly_finset_lem_10 _ _).trans (Finset.sum_le_sum fun j _ =>
            (poly_le_lem_152 _ _).trans (aux_le_lem_3409 _ _))
    _ = aux_sym_2030 P * aux_sym_2030 Q := by rw [aux_sym_2030, aux_sym_2030, Finset.sum_mul_sum]

theorem aux_eq_lem_11630 : aux_sym_1060 (1 : aux_sym_703) = 1 := by simp [aux_sym_1060]

theorem poly_le_lem_41 (a : aux_sym_703) : aux_sym_2030 (Polynomial.C a) ≤ aux_sym_1060 a := by
  rw [← Polynomial.monomial_zero_left]; exact poly_le_lem_152 _ _

theorem poly_le_lem_165 : aux_sym_2030 (Polynomial.X : Polynomial aux_sym_703) ≤ 1 := by
  rw [← Polynomial.monomial_one_one_eq_X]
  exact (poly_le_lem_152 _ _).trans aux_eq_lem_11630.le

theorem le_of_poly_lem_110 (P : Polynomial aux_sym_703) (i : ℕ) : aux_sym_2030 (P ^ i) ≤ aux_sym_2030 P ^ i := by
  induction i with
  | zero => simpa using (poly_le_lem_41 1).trans aux_eq_lem_11630.le
  | succ i ih => rw [pow_succ, pow_succ]; exact (le_of_poly_lem_92 _ _).trans (Nat.mul_le_mul ih le_rfl)

theorem le_of_mvpoly_poly_lem_7 (f : aux_sym_703 →+* aux_sym_703) (P : Polynomial aux_sym_703) (d Mf : ℕ)
    (hf : ∀ a : aux_sym_703, a.totalDegree ≤ d → aux_sym_1060 (f a) ≤ aux_sym_1060 a * Mf)
    (hd : ∀ n, (P.coeff n).totalDegree ≤ d) : aux_sym_2030 (P.map f) ≤ aux_sym_2030 P * Mf := by
  rw [coeff_sum_eq_of_poly_lem_26 _ P.support (Polynomial.support_map_subset f P), aux_sym_2030, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_map]; exact hf _ (hd i)

def aux_sym_7815 (P : Polynomial aux_sym_703) (a b : ℕ) : Prop := ∀ n, (P.coeff n).totalDegree ≤ a + b * n

theorem of_poly_lem_31 {P : Polynomial aux_sym_703} {a b a' b' : ℕ} (h : aux_sym_7815 P a b) (ha : a ≤ a') (hb : b ≤ b') :
    aux_sym_7815 P a' b' := fun n => (h n).trans (Nat.add_le_add ha (Nat.mul_le_mul_right n hb))

theorem of_poly_lem_250 {P Q : Polynomial aux_sym_703} {a b : ℕ} (hP : aux_sym_7815 P a b) (hQ : aux_sym_7815 Q a b) : aux_sym_7815 (P + Q) a b :=
  fun n => by
    rw [Polynomial.coeff_add]
    exact (totalDegree_add _ _).trans (max_le (hP n) (hQ n))

theorem aux_lem_27686 (a b : ℕ) : aux_sym_7815 0 a b := fun n => by simp

theorem sum_mem_of_poly_finset_lem_4 {ι : Type*} (s : Finset ι) (f : ι → Polynomial aux_sym_703) {a b : ℕ}
    (h : ∀ i ∈ s, aux_sym_7815 (f i) a b) : aux_sym_7815 (∑ i ∈ s, f i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_27686 a b
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact of_poly_lem_250 (h x (Finset.mem_insert_self x s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem of_poly_lem_162 {P Q : Polynomial aux_sym_703} {a a' b : ℕ} (hP : aux_sym_7815 P a b) (hQ : aux_sym_7815 Q a' b) :
    aux_sym_7815 (P * Q) (a + a') b := fun n => by
  rw [Polynomial.coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x hx => ?_)
  have hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  refine (totalDegree_mul _ _).trans ?_
  calc _ ≤ (a + b * x.1) + (a' + b * x.2) := Nat.add_le_add (hP x.1) (hQ x.2)
    _ = a + a' + b * n := by rw [← hx]; ring

theorem poly_of_mvpoly_lem_12 (p : aux_sym_703) (a b : ℕ) (h : p.totalDegree ≤ a) : aux_sym_7815 (Polynomial.C p) a b := fun n => by
  rw [Polynomial.coeff_C]
  split_ifs
  · exact h.trans (Nat.le_add_right _ _)
  · simp

theorem poly_of_mvpoly_lem_2 (p : aux_sym_703) (m a b : ℕ) (h : p.totalDegree ≤ a + b * m) :
    aux_sym_7815 (Polynomial.C p * Polynomial.X ^ m) a b := fun n => by
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hn
  · rw [hn]; exact h
  · simp

theorem poly_lem_159 (b : ℕ) : aux_sym_7815 (Polynomial.X : Polynomial aux_sym_703) 0 b := fun n => by
  rw [Polynomial.coeff_X]
  split_ifs <;> simp

theorem poly_lem_19 (a b : ℕ) : aux_sym_7815 (1 : Polynomial aux_sym_703) a b := by
  simpa using poly_of_mvpoly_lem_12 1 a b (by simp)

theorem of_poly_lem_46 {P : Polynomial aux_sym_703} {a b : ℕ} (h : aux_sym_7815 P a b) (i : ℕ) : aux_sym_7815 (P ^ i) (i * a) b := by
  induction i with
  | zero => simpa using poly_lem_19 0 b
  | succ i ih => rw [pow_succ, Nat.succ_mul]; exact of_poly_lem_162 ih h

theorem of_poly_coeff_lem_31 {P : Polynomial aux_sym_703} {a b : ℕ} (h : aux_sym_7815 P a b) (h0 : P.coeff 0 = 0) :
    aux_sym_7815 P 0 (a + b) := fun n => by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h0]
  · calc _ ≤ a + b * n := h n
      _ ≤ 0 + (a + b) * n := by nlinarith

theorem of_mvpoly_poly_lem_44 (f : aux_sym_703 →+* aux_sym_703) {P : Polynomial aux_sym_703} {a b : ℕ}
    (hf : ∀ p : aux_sym_703, (f p).totalDegree ≤ p.totalDegree) (h : aux_sym_7815 P a b) : aux_sym_7815 (P.map f) a b :=
  fun n => by rw [Polynomial.coeff_map]; exact (hf _).trans (h n)

theorem aux_le_lem_3583 (a : ℤ) : aux_sym_1060 (C a : aux_sym_703) ≤ a.natAbs := by
  classical
  by_cases ha : a = 0
  · simp [ha, aux_sym_1060]
  · rw [MvPolynomial.C_apply, aux_sym_1060, MvPolynomial.support_monomial, if_neg ha,
      Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

theorem aux_eq_lem_2334 (i : Fin 10) : aux_sym_1060 (X i : aux_sym_703) = 1 := by
  classical
  simp [aux_sym_1060, MvPolynomial.support_X]

theorem mvpoly_le_lem_275 (b : Y) : (auxDef_5848 b).totalDegree ≤ b.totalDegree ∧ aux_sym_1060 (auxDef_5848 b) ≤ aux_sym_1060 b := by
  have h := aux_lem_28126 (Fin 5) (Fin 10) b auxDef_2734
  refine ⟨h.2 fun i => by simp [auxDef_2734], ?_⟩
  have := h.1 1 le_rfl fun i => by simp [auxDef_2734, aux_eq_lem_2334]
  simpa [auxDef_5848] using this

theorem mvpoly_le_lem_224 (j : ℕ) (i : Fin 5) : (auxDef_5848 ((D ℤ)^[j] (X i))).totalDegree ≤ 1 + 2 * j ∧
    aux_sym_1060 (auxDef_5848 ((D ℤ)^[j] (X i))) ≤ (100 * (j + 1)) ^ j := by
  have h := aux_lem_19739 j i
  have h2 := mvpoly_le_lem_275 ((D ℤ)^[j] (X i))
  exact ⟨h2.1.trans h.1, h2.2.trans h.2⟩

theorem mvpoly_le_lem_221 (n : ℕ) (p : aux_sym_703) : (C ((n : ℕ) : ℤ) * p).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]

theorem aux_lem_25662 (μ T c : ℕ) : aux_sym_7815 (polyFinsetSumDef_3 μ T c) (2 * μ + 3) 2 := by
  unfold polyFinsetSumDef_3
  refine of_poly_lem_250 (poly_of_mvpoly_lem_12 _ _ _ (by rw [totalDegree_C]; exact Nat.zero_le _)) (sum_mem_of_poly_finset_lem_4 _ _ fun i _ => sum_mem_of_poly_finset_lem_4 _ _ fun j hj => ?_)
  refine poly_of_mvpoly_lem_2 _ _ _ _ ((mvpoly_le_lem_221 _ _).trans ((mvpoly_le_lem_224 j _).1.trans ?_))
  have := (Finset.mem_Ioo.1 hj).1
  omega

theorem aux_lem_28847 (μ T c : ℕ) : aux_sym_7815 (polyFinsetSumDef_3 μ T c) (2 * T) 0 := by
  unfold polyFinsetSumDef_3
  refine of_poly_lem_250 (poly_of_mvpoly_lem_12 _ _ _ (by rw [totalDegree_C]; exact Nat.zero_le _)) (sum_mem_of_poly_finset_lem_4 _ _ fun i _ => sum_mem_of_poly_finset_lem_4 _ _ fun j hj => ?_)
  refine poly_of_mvpoly_lem_2 _ _ _ _ ((mvpoly_le_lem_221 _ _).trans ((mvpoly_le_lem_224 j _).1.trans ?_))
  have := (Finset.mem_Ioo.1 hj).2
  omega

theorem poly_le_lem_176 (p : aux_sym_703) (m : ℕ) : aux_sym_2030 (Polynomial.C p * Polynomial.X ^ m) ≤ aux_sym_1060 p := by
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  exact poly_le_lem_152 _ _

theorem aux_le_lem_1549 (μ T c : ℕ) :
    aux_sym_2030 (polyFinsetSumDef_3 μ T c) ≤ (3 * T + 1) * ((c + 1) ^ 3 * μ.factorial * T.factorial * (100 * T) ^ T) := by
  unfold polyFinsetSumDef_3
  set aux_sym_5701 := (c + 1) ^ 3 * μ.factorial * T.factorial * (100 * T) ^ T
  have hT : 1 ≤ (100 * T) ^ T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · simp [h]
    · exact Nat.one_le_pow _ _ (by omega)
  have hc0 : aux_sym_1060 (C ((μ.factorial * T.factorial : ℕ) : ℤ) : aux_sym_703) ≤ aux_sym_5701 := by
    refine (aux_le_lem_3583 _).trans ?_
    simp only [Int.natAbs_natCast, aux_sym_5701]
    have : 1 ≤ (c + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    calc μ.factorial * T.factorial = 1 * μ.factorial * T.factorial * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul this le_rfl) le_rfl) hT
  have h_step_12338 : ∀ i : Fin 3, ∀ j ∈ Finset.Ioo μ T,
      aux_sym_2030 (Polynomial.C (C ((c ^ (i.val + 1) * μ.factorial * (T.factorial / j.factorial) : ℕ) : ℤ) *
        auxDef_5848 ((D ℤ)^[j] (X (aux_sym_8266.M.auxDef_9338 i)))) * Polynomial.X ^ (j - μ - 1)) ≤ aux_sym_5701 := by
    intro i j hj
    have h_step_23378 : j < T := (Finset.mem_Ioo.1 hj).2
    refine (poly_le_lem_176 _ _).trans ((aux_le_lem_3409 _ _).trans ?_)
    refine Nat.mul_le_mul ((aux_le_lem_3583 _).trans ?_) ((mvpoly_le_lem_224 j _).2.trans ?_)
    · simp only [Int.natAbs_natCast]
      refine Nat.mul_le_mul (Nat.mul_le_mul ?_ le_rfl) (Nat.div_le_self _ _)
      calc c ^ (i.val + 1) ≤ (c + 1) ^ (i.val + 1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (c + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    · calc (100 * (j + 1)) ^ j ≤ (100 * T) ^ j := Nat.pow_le_pow_left (by omega) _
        _ ≤ (100 * T) ^ T := Nat.pow_le_pow_right (by omega) h_step_23378.le
  refine (le_of_poly_lem_44 _ _).trans ?_
  refine (Nat.add_le_add ((poly_le_lem_41 _).trans hc0) ((sum_le_of_poly_finset_lem_10 _ _).trans (Finset.sum_le_sum fun i _ =>
    (sum_le_of_poly_finset_lem_10 _ _).trans (Finset.sum_le_sum (h_step_12338 i))))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_Ioo, smul_eq_mul]
  have : T - μ - 1 ≤ T := by omega
  nlinarith

theorem mvpoly_le_lem_339 (p : aux_sym_703) (n : ℕ) : (p * C ((n : ℕ) : ℤ)).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]

theorem aux_le_lem_4236 (p : aux_sym_703) (n : ℕ) : aux_sym_1060 (p * C ((n : ℕ) : ℤ)) ≤ aux_sym_1060 p * n :=
  (aux_le_lem_3409 _ _).trans (Nat.mul_le_mul le_rfl ((aux_le_lem_3583 _).trans (by simp)))

theorem aux_le_lem_6849 (p : aux_sym_703) (n : ℕ) : aux_sym_1060 (C ((n : ℕ) : ℤ) * p) ≤ n * aux_sym_1060 p :=
  (aux_le_lem_3409 _ _).trans (Nat.mul_le_mul ((aux_le_lem_3583 _).trans (by simp)) le_rfl)

theorem poly_of_mvpoly_coeff_lem_4 (lam : Fin 10 → aux_sym_703) (μ T' c : ℕ) (N aux_sym_8204 : Polynomial aux_sym_703) (α β' : aux_sym_703)
    (a1 b dα h_step_27517 aux_sym_2809 aux_sym_2935 : ℕ)
    (hX : aux_sym_7815 (Polynomial.X * (polyFinsetSumDef_3 μ (T' + μ) c).map (bind₁ lam)) a1 b)
    (hα : α.totalDegree ≤ dα) (hβ : β'.totalDegree ≤ h_step_27517) (hN : aux_sym_7815 N aux_sym_2809 0)
    (hP : ∀ n, (aux_sym_8204.coeff n).totalDegree ≤ aux_sym_2935) :
    aux_sym_7815 (polyFinsetCoeffDef_11 lam μ T' c N aux_sym_8204 α β') (dα + aux_sym_2809 + (h_step_27517 + (aux_sym_2935 + aux_sym_8204.natDegree * a1))) b := by
  unfold polyFinsetCoeffDef_11
  refine of_poly_lem_250 (of_poly_lem_31 (a' := dα + aux_sym_2809 + (h_step_27517 + (aux_sym_2935 + aux_sym_8204.natDegree * a1)))
    (of_poly_lem_162 (poly_of_mvpoly_lem_12 _ dα b ((mvpoly_le_lem_221 _ _).trans hα)) (of_poly_lem_31 hN le_rfl (Nat.zero_le b)))
    (by omega) le_rfl) (of_poly_lem_31 (a' := dα + aux_sym_2809 + (h_step_27517 + (aux_sym_2935 + aux_sym_8204.natDegree * a1)))
    (of_poly_lem_162 (poly_of_mvpoly_lem_12 _ h_step_27517 b hβ) (sum_mem_of_poly_finset_lem_4 (a := aux_sym_2935 + aux_sym_8204.natDegree * a1) _ _ fun i hi => ?_)) (by omega) le_rfl)
  have hi : i ≤ aux_sym_8204.natDegree := by simpa [Nat.lt_succ_iff] using hi
  exact of_poly_lem_31 (of_poly_lem_162 (poly_of_mvpoly_lem_12 _ aux_sym_2935 b ((mvpoly_le_lem_339 _ _).trans (hP _))) (of_poly_lem_46 hX i))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _) le_rfl

theorem poly_finset_le_lem_9 (lam : Fin 10 → aux_sym_703) (μ T' c : ℕ) (N aux_sym_8204 : Polynomial aux_sym_703) (α β' : aux_sym_703) (P : ℕ)
    (hP1 : 1 ≤ P) (h_step_52942 : aux_sym_2030 (Polynomial.X * (polyFinsetSumDef_3 μ (T' + μ) c).map (bind₁ lam)) ≤ P) :
    aux_sym_2030 (polyFinsetCoeffDef_11 lam μ T' c N aux_sym_8204 α β') ≤ (T' + μ).factorial ^ aux_sym_8204.natDegree * aux_sym_1060 α * aux_sym_2030 N +
      aux_sym_1060 β' * ((∑ n ∈ Finset.range (aux_sym_8204.natDegree + 1), aux_sym_1060 (aux_sym_8204.coeff n)) *
        (T' + μ).factorial ^ aux_sym_8204.natDegree * P ^ aux_sym_8204.natDegree) := by
  unfold polyFinsetCoeffDef_11
  set k := aux_sym_8204.natDegree
  set aux_sym_3548 := (T' + μ).factorial
  refine (le_of_poly_lem_44 _ _).trans (Nat.add_le_add ((le_of_poly_lem_92 _ _).trans (Nat.mul_le_mul
    ((poly_le_lem_41 _).trans ((aux_le_lem_3409 _ _).trans (Nat.mul_le_mul ((aux_le_lem_3583 _).trans (by simp)) le_rfl)))
    le_rfl)) ((le_of_poly_lem_92 _ _).trans (Nat.mul_le_mul (poly_le_lem_41 _) ?_)))
  refine (sum_le_of_poly_finset_lem_10 _ _).trans ?_
  have h_step_16102 : ∀ i ∈ Finset.range (k + 1), aux_sym_3548 ^ (k - i) ≤ aux_sym_3548 ^ k := fun i _ =>
    Nat.pow_le_pow_right (Nat.factorial_pos _) (Nat.sub_le _ _)
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), aux_sym_1060 (aux_sym_8204.coeff (k - i)) * aux_sym_3548 ^ k * P ^ k :=
        Finset.sum_le_sum fun i hi => by
          have hi' : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
          refine (le_of_poly_lem_92 _ _).trans (Nat.mul_le_mul ((poly_le_lem_41 _).trans ((aux_le_lem_4236 _ _).trans
            (Nat.mul_le_mul le_rfl (h_step_16102 i hi)))) ((le_of_poly_lem_110 _ _).trans ?_))
          exact (Nat.pow_le_pow_left h_step_52942 i).trans (Nat.pow_le_pow_right hP1 hi')
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact Finset.sum_range_reflect (fun n => aux_sym_1060 (aux_sym_8204.coeff n)) (k + 1)

theorem poly_le_lem_117 (lam : Fin 10 → aux_sym_703) (M : ℕ) (hM : 1 ≤ M) (aux_sym_6910 : ∀ i, aux_sym_1060 (lam i) ≤ M)
    (μ T c : ℕ) :
    aux_sym_2030 (Polynomial.X * (polyFinsetSumDef_3 μ T c).map (bind₁ lam)) ≤ aux_sym_2030 (polyFinsetSumDef_3 μ T c) * M ^ (2 * T) := by
  refine (le_of_poly_lem_92 _ _).trans ?_
  refine (Nat.mul_le_mul poly_le_lem_165 le_rfl).trans ?_
  rw [one_mul]
  refine le_of_mvpoly_poly_lem_7 _ _ (2 * T) _ (fun a ha => ?_) (fun n => by simpa using aux_lem_28847 μ T c n)
  refine ((aux_lem_28126 (Fin 10) (Fin 10) a lam).1 M hM aux_sym_6910).trans (Nat.mul_le_mul le_rfl ?_)
  exact Nat.pow_le_pow_right hM ha

end
end aux_sym_8266.X.AuxNs669
