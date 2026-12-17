module
public import Proofs.Derivation.DerivationMvpolyFinsetEq2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs2285
open MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs6472 aux_sym_5167.V.AuxNs1303.DerivationMvpolyNs44
open Fintype (card)

theorem le_of_mvpoly_lem_32 {σ : Type} (P Q : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (P + Q) ≤ mvpolyCoeffSumDef_18 P + mvpolyCoeffSumDef_18 Q := by
  classical
  unfold mvpolyCoeffSumDef_18
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      rw [show (P + Q).coeff a = P.coeff a + Q.coeff a from by simp]
      exact Int.natAbs_add_le _ _

theorem mvpoly_eq_lem_168 {σ : Type} (i : σ) : mvpolyCoeffSumDef_18 (X i : MvPolynomial σ ℤ) = 1 := by
  classical
  unfold mvpolyCoeffSumDef_18
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  simp

theorem eq_of_mvpoly_lem_133 {σ : Type} (P : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (-P) = mvpolyCoeffSumDef_18 P := by
  unfold mvpolyCoeffSumDef_18
  rw [MvPolynomial.support_neg]
  simp only [MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem mvpoly_lem_297 {σ : Type} (i j : σ) : mvpolyCoeffSumDef_18 (X i * X j : MvPolynomial σ ℤ) = 1 := by
  classical
  unfold mvpolyCoeffSumDef_18
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  simp [MvPolynomial.support_monomial, MvPolynomial.coeff_monomial]

theorem mvpoly_card_le_lem_6 {ι : Type} [Fintype ι] : mvpolyCoeffSumDef_18 (∑ i, X i : MvPolynomial ι ℤ) ≤ card ι := by
  classical
  have key : ∀ s : Finset ι, mvpolyCoeffSumDef_18 (∑ i ∈ s, X i : MvPolynomial ι ℤ) ≤ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [mvpolyCoeffSumDef_18]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      have := le_of_mvpoly_lem_32 (X i) (∑ i ∈ s, X i)
      rw [mvpoly_eq_lem_168] at this
      omega
  simpa using key Finset.univ

theorem aux_le_lem_131 (L : ℕ) : L ≤ size L :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le)

theorem aux_lem_12409 {σ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (aux_sym_8921 : P.totalDegree ≤ b)
    (hnorm : mvpolyCoeffSumDef_18 P ≤ b) : aux_sym_270 X b P :=
  ⟨aux_sym_8921, hnorm.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hX b))⟩

theorem aux_lem_30828 {σ : Type} {X b b' : ℕ} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (h : b ≤ b') (hP : aux_sym_270 X b P) :
    aux_sym_270 X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩

variable {F : Type} [Field F] {𝒢 : Germ F} {a X L : ℕ}

theorem aux_lem_20275 {L' k k' : ℕ} (h : 𝒢.AuxNs1374 a X L k) (hL : L ≤ L') (hk : L' + aux_sym_4185 a k' ≤ L + aux_sym_4185 a k) :
    𝒢.AuxNs1374 a X L' k' :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (aux_lem_30828 (by have := h.2.2.1; omega) (aux_sym_7553 hk) hs)⟩

variable [CharZero F]

theorem sum_of_card_lem_6 (hR : derivationMvpolyLogDef) (hs : 𝒢.s ≤ a) (h_step_4123 : a ≤ L) (hX : 2 ≤ X) {ι : Type} [Fintype ι]
    (hι : card ι ≤ a) (t : ι → 𝒢.K) (ht : ∀ i, 𝒢.aux_sym_8954 X L (t i)) : 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 1) (∑ i, t i) := by
  classical
  have h := (hR F 𝒢 a X L).2.2.2.1 ι t (∑ i, MvPolynomial.X i) hs h_step_4123 hX (hι.trans (Nat.lt_two_pow_self).le) ht
    (aux_lem_12409 hX ((MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => by
      rw [MvPolynomial.totalDegree_X]; have := aux_le_lem_3984 L; omega))
      (mvpoly_card_le_lem_6.trans (hι.trans (h_step_4123.trans (aux_le_lem_131 L)))))
  simpa [map_sum, MvPolynomial.aeval_X] using h

theorem aeval_of_mvpoly_lem_26 (hR : derivationMvpolyLogDef) (hs : 𝒢.s ≤ a) (h_step_4123 : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a)
    (P : MvPolynomial (Fin 2) ℤ) (aux_sym_8921 : P.totalDegree ≤ 2) (hnorm : mvpolyCoeffSumDef_18 P ≤ 2) {x y : 𝒢.K} (hx : 𝒢.aux_sym_8954 X L x)
    (hy : 𝒢.aux_sym_8954 X L y) : 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 1) (aeval ![x, y] P) :=
  (hR F 𝒢 a X L).2.2.2.1 (Fin 2) ![x, y] P hs h_step_4123 hX
    (by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) ha) (fun l => by fin_cases l <;> assumption)
    (aux_lem_12409 hX (aux_sym_8921.trans (aux_le_lem_3984 L)) (hnorm.trans (aux_le_lem_3984 L)))

theorem aux_lem_24050 (hR : derivationMvpolyLogDef) (hs : 𝒢.s ≤ a) (h_step_4123 : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a) {x y : 𝒢.K}
    (hx : 𝒢.aux_sym_8954 X L x) (hy : 𝒢.aux_sym_8954 X L y) : 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 1) (x - y) := by
  have h := aeval_of_mvpoly_lem_26 hR hs h_step_4123 hX ha (MvPolynomial.X 0 + -MvPolynomial.X 1)
    ((MvPolynomial.totalDegree_add _ _).trans (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_neg]))
    ((le_of_mvpoly_lem_32 _ _).trans (by simp [mvpoly_eq_lem_168, eq_of_mvpoly_lem_133])) hx hy
  simpa [sub_eq_add_neg] using h

theorem aux_lem_30819 (hR : derivationMvpolyLogDef) (hs : 𝒢.s ≤ a) (h_step_4123 : a ≤ L) (hX : 2 ≤ X) (ha : 1 ≤ a) {x y : 𝒢.K}
    (hx : 𝒢.aux_sym_8954 X L x) (hy : 𝒢.aux_sym_8954 X L y) : 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 1) (x * y) := by
  have h := aeval_of_mvpoly_lem_26 hR hs h_step_4123 hX ha (MvPolynomial.X 0 * MvPolynomial.X 1)
    ((MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])) (by rw [mvpoly_lem_297]; omega)
    hx hy
  simpa using h

end aux_sym_5167.V.AuxNs1303.AuxNs2285
