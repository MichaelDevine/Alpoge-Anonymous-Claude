module
public import Proofs.Matrix.MatrixDetFinsetDefs

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037 MvPolynomial

variable {ι : Type}

private def coeffSumDef_11 (q : MvPolynomial ι ℤ) : ℕ := ∑ a ∈ q.support, (q.coeff a).natAbs

private theorem coeff_sum_eq_of_finset_lem_12 {q : MvPolynomial ι ℤ} {s : Finset (ι →₀ ℕ)} (h : q.support ⊆ s) :
    ∑ a ∈ s, (q.coeff a).natAbs = coeffSumDef_11 q := by
  refine (Finset.sum_subset h fun a _ ha => ?_).symm
  rw [MvPolynomial.mem_support_iff, not_not] at ha
  simp [ha]

private theorem le_of_mvpoly_lem_113 (p q : MvPolynomial ι ℤ) : coeffSumDef_11 (p + q) ≤ coeffSumDef_11 p + coeffSumDef_11 q := by
  classical
  calc coeffSumDef_11 (p + q) = ∑ a ∈ p.support ∪ q.support, ((p + q).coeff a).natAbs :=
        (coeff_sum_eq_of_finset_lem_12 support_add).symm
    _ ≤ ∑ a ∈ p.support ∪ q.support, ((p.coeff a).natAbs + (q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by
          rw [show (p + q).coeff a = p.coeff a + q.coeff a by simp]
          exact Int.natAbs_add_le _ _
    _ = coeffSumDef_11 p + coeffSumDef_11 q := by
        rw [Finset.sum_add_distrib, coeff_sum_eq_of_finset_lem_12 Finset.subset_union_left,
          coeff_sum_eq_of_finset_lem_12 Finset.subset_union_right]

private theorem sum_le_of_mvpoly_finset_lem_5 {α : Type*} (s : Finset α) (f : α → MvPolynomial ι ℤ) :
    coeffSumDef_11 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffSumDef_11 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffSumDef_11]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (le_of_mvpoly_lem_113 _ _).trans (Nat.add_le_add_left ih _)

private theorem aux_lem_20747 (m : ι →₀ ℕ) (c : ℤ) : coeffSumDef_11 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [coeffSumDef_11, hc]
  · simp [coeffSumDef_11, support_monomial, hc]

private theorem le_of_mvpoly_lem_7 (p q : MvPolynomial ι ℤ) : coeffSumDef_11 (p * q) ≤ coeffSumDef_11 p * coeffSumDef_11 q := by
  have hpq : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support, monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp [monomial_mul_monomial]
  rw [hpq]
  calc _ ≤ ∑ a ∈ p.support, coeffSumDef_11 (∑ b ∈ q.support, monomial (a + b) (p.coeff a * q.coeff b)) :=
        sum_le_of_mvpoly_finset_lem_5 _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, coeffSumDef_11 (monomial (a + b) (p.coeff a * q.coeff b)) :=
        Finset.sum_le_sum fun a _ => sum_le_of_mvpoly_finset_lem_5 _ _
    _ = ∑ a ∈ p.support, ∑ b ∈ q.support, (p.coeff a).natAbs * (q.coeff b).natAbs := by
        simp [aux_lem_20747, Int.natAbs_mul]
    _ = coeffSumDef_11 p * coeffSumDef_11 q := by rw [coeffSumDef_11, coeffSumDef_11, Finset.sum_mul_sum]

private theorem aux_sym_6714 {g h : ℕ} {q : MvPolynomial ι ℤ} (hq : aux_sym_388 g q) (hgh : g ≤ h) : aux_sym_388 h q :=
  ⟨hq.1.trans hgh, hq.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem mvpoly_lem_243 (q : MvPolynomial ι ℤ) : aux_sym_388 (q.totalDegree + coeffSumDef_11 q) q :=
  ⟨Nat.le_add_right _ _, (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))⟩

private theorem aux_lem_16499 {g : ℕ} {q : MvPolynomial ι ℤ} (hq : aux_sym_388 g q) : aux_sym_388 g (-q) := by
  refine ⟨by rw [totalDegree_neg]; exact hq.1, ?_⟩
  simpa [support_neg] using hq.2

private theorem aux_lem_33424 {g h : ℕ} {p q : MvPolynomial ι ℤ} (hp : aux_sym_388 g p) (hq : aux_sym_388 h q) :
    aux_sym_388 (g + h + 1) (p + q) := by
  refine ⟨(totalDegree_add p q).trans (max_le (by have := hp.1; omega) (by have := hq.1; omega)), ?_⟩
  have h1 : 2 ^ g ≤ 2 ^ (g + h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ h ≤ 2 ^ (g + h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (g + h + 1) = 2 ^ (g + h) * 2 := pow_succ _ _
  have := le_of_mvpoly_lem_113 p q
  have := hp.2
  have := hq.2
  unfold coeffSumDef_11 at *
  omega

private theorem aux_lem_8754 {g h : ℕ} {p q : MvPolynomial ι ℤ} (hp : aux_sym_388 g p) (hq : aux_sym_388 h q) :
    aux_sym_388 (g + h) (p * q) := by
  refine ⟨(totalDegree_mul p q).trans (Nat.add_le_add hp.1 hq.1), ?_⟩
  calc _ = coeffSumDef_11 (p * q) := rfl
    _ ≤ coeffSumDef_11 p * coeffSumDef_11 q := le_of_mvpoly_lem_7 p q
    _ ≤ 2 ^ g * 2 ^ h := Nat.mul_le_mul hp.2 hq.2
    _ = 2 ^ (g + h) := (pow_add _ _ _).symm

def aux_sym_405 (q : MvPolynomial ι ℤ) : ℕ := sInf {g | aux_sym_388 g q}

theorem iff_of_mvpoly_lem_12 {g : ℕ} {q : MvPolynomial ι ℤ} : aux_sym_405 q ≤ g ↔ aux_sym_388 g q := by
  refine ⟨fun h => aux_sym_6714 (Nat.sInf_mem (s := {g | aux_sym_388 g q}) ⟨_, mvpoly_lem_243 q⟩) h, fun h => Nat.sInf_le h⟩

theorem mvpoly_eq_zero_lem_33 : aux_sym_405 (0 : MvPolynomial ι ℤ) = 0 := by
  refine Nat.le_zero.mp (iff_of_mvpoly_lem_12.mpr ⟨by simp, by simp⟩)

theorem mvpoly_eq_zero_lem_40 : aux_sym_405 (1 : MvPolynomial ι ℤ) = 0 := by
  classical
  refine Nat.le_zero.mp (iff_of_mvpoly_lem_12.mpr ⟨by simp, ?_⟩)
  rw [← C_1, support_C]
  simp

theorem eq_of_mvpoly_lem_36 (q : MvPolynomial ι ℤ) : aux_sym_405 (-q) = aux_sym_405 q := by
  refine le_antisymm (iff_of_mvpoly_lem_12.mpr (aux_lem_16499 (iff_of_mvpoly_lem_12.mp le_rfl))) ?_
  refine iff_of_mvpoly_lem_12.mpr ?_
  simpa using aux_lem_16499 (iff_of_mvpoly_lem_12.mp (le_refl (aux_sym_405 (-q))))

theorem le_of_mvpoly_lem_93 (q r : MvPolynomial ι ℤ) : aux_sym_405 (q * r) ≤ aux_sym_405 q + aux_sym_405 r :=
  iff_of_mvpoly_lem_12.mpr (aux_lem_8754 (iff_of_mvpoly_lem_12.mp le_rfl) (iff_of_mvpoly_lem_12.mp le_rfl))

theorem le_of_mvpoly_lem_163 (q r : MvPolynomial ι ℤ) : aux_sym_405 (q + r) ≤ aux_sym_405 q + aux_sym_405 r + 1 :=
  iff_of_mvpoly_lem_12.mpr (aux_lem_33424 (iff_of_mvpoly_lem_12.mp le_rfl) (iff_of_mvpoly_lem_12.mp le_rfl))

variable (ι) in
def mvpolyDef_84 : AuxStruct2 (MvPolynomial ι ℤ) where
  size := aux_sym_405
  size_zero := mvpoly_eq_zero_lem_33
  size_one := mvpoly_eq_zero_lem_40
  aux_sym_8390 := eq_of_mvpoly_lem_36
  aux_sym_9371 := le_of_mvpoly_lem_93
  aux_sym_7953 := le_of_mvpoly_lem_163

theorem iff_of_mvpoly_lem_32 {g : ℕ} {q : MvPolynomial ι ℤ} : (mvpolyDef_84 ι).size q ≤ g ↔ aux_sym_388 g q :=
  iff_of_mvpoly_lem_12

theorem aux_le_lem_7552 (l : ι) : (mvpolyDef_84 ι).size (X l) ≤ 1 := by
  classical
  refine iff_of_mvpoly_lem_32.mpr ⟨by rw [totalDegree_X], ?_⟩
  rw [X, support_monomial]
  simp

end aux_sym_5167.aux_sym_3096
