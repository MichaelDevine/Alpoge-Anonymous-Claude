import Proofs.LinearRecurrence.PositivityAbsLe2324

noncomputable section

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

variable {S : Type} [CommRing S]

private theorem coeff_nat_deg_le_lem_48 {p q : S[X][X]} {a b : ℕ}
    (hp : ∀ i, (p.coeff i).natDegree ≤ a) (hq : ∀ j, (q.coeff j).natDegree ≤ b) (l : ℕ) :
    ((p * q).coeff l).natDegree ≤ a + b := by
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ =>
    natDegree_mul_le.trans (Nat.add_le_add (hp _) (hq _))

private theorem coeff_nat_deg_le_lem_4 {p q : S[X][X][X]} {a b : ℕ}
    (hp : ∀ i j, ((p.coeff i).coeff j).natDegree ≤ a)
    (hq : ∀ i j, ((q.coeff i).coeff j).natDegree ≤ b) (i j : ℕ) :
    (((p * q).coeff i).coeff j).natDegree ≤ a + b := by
  rw [coeff_mul, finset_sum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ => coeff_nat_deg_le_lem_48 (hp x.1) (hq x.2) j

private theorem card_coeff_nat_deg_le_lem_6 {ι : Type} (t : Finset ι) (f : ι → S[X][X][X])
    {D : ℕ} (hf : ∀ k ∈ t, ∀ i j, (((f k).coeff i).coeff j).natDegree ≤ D) (i j : ℕ) :
    (((∏ k ∈ t, f k).coeff i).coeff j).natDegree ≤ t.card * D := by
  classical
  induction t using Finset.induction_on generalizing i j with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, zero_mul, Nat.le_zero, coeff_one]
    split_ifs
    · rw [coeff_one]
      split_ifs <;> simp
    · simp
  | insert k t hk ih =>
    rw [Finset.prod_insert hk, Finset.card_insert_of_notMem hk]
    have h := coeff_nat_deg_le_lem_4 (hf k (Finset.mem_insert_self k t))
      (ih fun k' hk' => hf k' (Finset.mem_insert_of_mem hk')) i j
    calc _ ≤ D + t.card * D := h
      _ = (t.card + 1) * D := by ring

private theorem det_card_le_of_matrix_lem_28 {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι S[X][X][X]) {D : ℕ}
    (hM : ∀ a b i j, (((M a b).coeff i).coeff j).natDegree ≤ D) (i j : ℕ) :
    (((M.det).coeff i).coeff j).natDegree ≤ Fintype.card ι * D := by
  rw [Matrix.det_apply, finset_sum_coeff, finset_sum_coeff]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def, coeff_smul, coeff_smul]
  refine (natDegree_smul_le _ _).trans ?_
  have h := card_coeff_nat_deg_le_lem_6 Finset.univ (fun a => M (σ a) a)
    (fun a _ => hM (σ a) a) i j
  rwa [Finset.card_univ] at h

private theorem coeff_nat_deg_le_of_matrix_lem {ι : Type} [DecidableEq ι]
    (A : Matrix ι ι S[X][X]) {D : ℕ} (hA : ∀ a b i, ((A a b).coeff i).natDegree ≤ D)
    (a b : ι) (i j : ℕ) :
    ((((if a = b then (C X : S[X][X][X]) else 0) - (A a b).map C).coeff i).coeff j).natDegree ≤
      D := by
  rw [coeff_sub, coeff_sub, coeff_map]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · split_ifs
    · rw [coeff_C]
      split_ifs
      · rw [coeff_X]
        split_ifs <;> simp
      · simp
    · simp
  · rw [coeff_C]
    split_ifs
    · exact hA a b i
    · simp

private theorem coeff_nat_deg_sum_le_lem_8 {m : ℕ} (n E : ℕ) (P : S[X][X]) (Q : Fin m → S[X][X])
    (a : Fin m → S[X]) (ha : ∀ i, (a i).natDegree ≤ E) (hP : ∀ l, (P.coeff l).natDegree ≤ n * E)
    (hQ : ∀ i l, ((Q i).coeff l).natDegree ≤ n * E) (l : ℕ) :
    ((P + ∑ i, C (a i) * X * Q i).coeff l).natDegree ≤ (n + 1) * E := by
  rw [coeff_add, finset_sum_coeff]
  refine (natDegree_add_le _ _).trans (max_le ((hP l).trans (Nat.mul_le_mul_right E
    (Nat.le_succ n))) (natDegree_sum_le_of_forall_le _ _ fun i _ => ?_))
  rcases l with _ | l
  · rw [mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero, natDegree_zero]
    exact Nat.zero_le _
  · rw [mul_assoc, coeff_C_mul, coeff_X_mul]
    calc _ ≤ (a i).natDegree + ((Q i).coeff l).natDegree := natDegree_mul_le
      _ ≤ E + n * E := Nat.add_le_add (ha i) (hQ i l)
      _ = (n + 1) * E := by ring

private theorem coeff_nat_deg_le_lem_8 {s m : ℕ} (D : ℕ) (c : Fin m → S[X])
    (e : Fin m → Fin s → ℤ) {E : ℕ} (hc : ∀ i, (c i).natDegree ≤ E) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)) (l : ℕ),
      ((IsSumAbsExistsPred D c e n v b).coeff l).natDegree ≤ n * E := by
  intro n
  induction n with
  | zero => intro v b l; simp [IsSumAbsExistsPred]
  | succ n ih =>
    intro v b l
    rw [IsSumAbsExistsPred]
    split_ifs with core_arithmetic_prop_lem_2620 hu hd
    · rw [Pi.single_apply]
      split_ifs
      · rw [coeff_one]
        split_ifs <;> simp
      · simp
    · exact coeff_nat_deg_sum_le_lem_8 n E _ _ _
        (fun i => natDegree_mul_le.trans (by rw [natDegree_neg, natDegree_intCast]; simpa using hc i))
        (ih _ _) (fun i => ih _ _) l
    · exact coeff_nat_deg_sum_le_lem_8 n E _ _ _
        (fun i => natDegree_mul_le.trans (by rw [natDegree_intCast]; simpa using hc i))
        (ih _ _) (fun i => ih _ _) l
    · simp

theorem coeff_nat_deg_le_lem_28 {s m : ℕ} (D₀ E : ℕ) (c : Fin m → S[X])
    (e : Fin m → Fin s → ℤ) (hc : ∀ i, (c i).natDegree ≤ E)
    (a b : Fin s → Fin (2 * linearRecurrenceDef_132 s D₀)) (l : ℕ) :
    ((matrixCoeffDef_22 D₀ c e a b).coeff l).natDegree ≤ (linearRecurrenceDef_234 s D₀ + 1) * E := by
  rw [matrixCoeffDef_22, finset_sum_coeff]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  rw [coeff_C_mul]
  calc _ ≤ (c i).natDegree + ((IsSumAbsExistsPred (linearRecurrenceDef_132 s D₀) c e (linearRecurrenceDef_234 s D₀)
        (IsMatrixLinearLePred90 (linearRecurrenceDef_132 s D₀) a + e i) b).coeff l).natDegree := natDegree_mul_le
    _ ≤ E + linearRecurrenceDef_234 s D₀ * E :=
        Nat.add_le_add (hc i) (coeff_nat_deg_le_lem_8 _ c e hc _ _ _ l)
    _ = (linearRecurrenceDef_234 s D₀ + 1) * E := by ring

theorem nat_deg_le_lem_242 {s m : ℕ} (D₀ E : ℕ) (c : Fin m → S[X])
    (e : Fin m → Fin s → ℤ) (hc : ∀ i, (c i).natDegree ≤ E) :
    (linearRecurrenceDef_60 D₀ c e).natDegree ≤
      (2 * linearRecurrenceDef_132 s D₀) ^ s * ((linearRecurrenceDef_234 s D₀ + 1) * E) := by
  have diff_det_eq_of_matrix_lem_6 : polyPolyMatrixDef (matrixCoeffDef_22 D₀ c e) = (Matrix.of fun a b =>
      (if a = b then (C X : S[X][X][X]) else 0) - (matrixCoeffDef_22 D₀ c e a b).map C).det := rfl
  rw [linearRecurrenceDef_60, trailingCoeff, leadingCoeff, diff_det_eq_of_matrix_lem_6]
  refine (det_card_le_of_matrix_lem_28 _ (D := (linearRecurrenceDef_234 s D₀ + 1) * E)
    (fun a b i j => ?_) _ _).trans (le_of_eq ?_)
  · rw [Matrix.of_apply]
    exact coeff_nat_deg_le_of_matrix_lem (matrixCoeffDef_22 D₀ c e)
      (coeff_nat_deg_le_lem_28 D₀ E c e hc) a b i j
  · simp

end Arithmetic2.Roth.Positivity
