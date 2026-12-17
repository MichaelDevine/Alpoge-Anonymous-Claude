import Proofs.MvPolynomial.MvpolyFinsetCoeff25
import Mathlib.Algebra.MvPolynomial.PDeriv

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs4048.AuxNs1882
open MvPolynomial

section wittMatrixDef
variable {τ : Type} [Fintype τ]

def mvpolyDef_88 (x v : τ → ℚ) (P : MvPolynomial τ ℤ) : ℚ := ∑ l, aeval x (pderiv l P) * v l

variable (x v : τ → ℚ)

theorem eq_of_mvpoly_lem_246 (P Q : MvPolynomial τ ℤ) :
    mvpolyDef_88 x v (P + Q) = mvpolyDef_88 x v P + mvpolyDef_88 x v Q := by
  simp [mvpolyDef_88, add_mul, Finset.sum_add_distrib]

theorem eq_of_mvpoly_lem_114 (P Q : MvPolynomial τ ℤ) :
    mvpolyDef_88 x v (P - Q) = mvpolyDef_88 x v P - mvpolyDef_88 x v Q := by
  simp [mvpolyDef_88, sub_mul, Finset.sum_sub_distrib]

theorem aux_eq_zero_lem_126 (z : ℤ) : mvpolyDef_88 x v (C z) = 0 := by simp [mvpolyDef_88]

theorem aux_eq_lem_11061 [DecidableEq τ] (u : τ) : mvpolyDef_88 x v (X u) = v u := by
  simp [mvpolyDef_88, pderiv_X, Pi.single_apply]

theorem aeval_eq_of_mvpoly_lem_243 (P Q : MvPolynomial τ ℤ) :
    mvpolyDef_88 x v (P * Q) = aeval x P * mvpolyDef_88 x v Q + aeval x Q * mvpolyDef_88 x v P := by
  simp only [mvpolyDef_88, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem of_mvpoly_lem_152 (z : ℤ) (P : MvPolynomial τ ℤ) : mvpolyDef_88 x v (C z * P) =
    z * mvpolyDef_88 x v P := by
  rw [aeval_eq_of_mvpoly_lem_243, aux_eq_zero_lem_126]
  simp

theorem aeval_eq_of_mvpoly_lem_5 (P : MvPolynomial τ ℤ) (n : ℕ) :
    mvpolyDef_88 x v (P ^ n) = n * aeval x P ^ (n - 1) * mvpolyDef_88 x v P := by
  simp only [mvpolyDef_88, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul, map_natCast,
    map_pow, Finset.mul_sum, mul_assoc]

theorem sum_eq_of_mvpoly_finset_lem_7 {ι : Type} (t : Finset ι) (f : ι → MvPolynomial τ ℤ) :
    mvpolyDef_88 x v (∑ i ∈ t, f i) = ∑ i ∈ t, mvpolyDef_88 x v (f i) := by
  simp only [mvpolyDef_88, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem mvpoly_aeval_eq_lem_122 [DecidableEq τ] (j : τ) (P : MvPolynomial τ ℤ) :
    mvpolyDef_88 x (fun l => if l = j then 1 else 0) P = aeval x (pderiv j P) := by
  simp [mvpolyDef_88]

omit [Fintype τ] in
theorem mvpoly_aeval_eq_lem_91 {σ : Type} [Fintype σ] [DecidableEq σ] (φ : σ → MvPolynomial τ ℤ)
    (p : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval φ p) = ∑ l,
        aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul,
        Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm, mul_left_comm]

omit [Fintype τ] in
theorem aux_sym_2151 {σ : Type} (φ : σ → MvPolynomial τ ℤ) (p : MvPolynomial σ ℤ) :
    aeval x (aeval φ p) = aeval (fun l => aeval x (φ l)) p := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

theorem mvpoly_aeval_eq_lem_110 {σ : Type} [Fintype σ] [DecidableEq σ] (φ : σ → MvPolynomial τ ℤ)
    (p : MvPolynomial σ ℤ) :
    mvpolyDef_88 x v (aeval φ p) = ∑ l, aeval (fun m => aeval x (φ m)) (pderiv l p) * mvpolyDef_88 x v
        (φ l) := by
  simp only [mvpolyDef_88, mvpoly_aeval_eq_lem_91, map_sum, map_mul, aux_sym_2151, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end wittMatrixDef

def aux_sym_5556 {σ : Type} (q : ℤ) (c : ℕ) (P : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  ∑ m ∈ P.support, monomial m (P.coeff m * q ^ (c - m.sum fun _ e => e))

theorem aeval_eq_lem_34 {σ R : Type} [CommRing R] [Algebra ℤ R] (q : ℤ) {c : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.totalDegree ≤ c) (z : σ → R) :
    aeval (fun l => algebraMap ℤ R q * z l) (aux_sym_5556 q c P) = algebraMap ℤ R q ^ c * aeval z P := by
  conv_rhs => rw [P.as_sum]
  simp only [aux_sym_5556, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := (le_totalDegree hm).trans hP
  have aux_sym_8200 : (m.prod fun l e => (algebraMap ℤ R q * z l) ^ e) =
      algebraMap ℤ R q ^ (m.sum fun _ e => e) * m.prod fun l e => z l ^ e := by
    simp only [mul_pow, Finsupp.prod_mul]
    congr 1
    simp [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  have hc : algebraMap ℤ R q ^ c =
      algebraMap ℤ R q ^ (c - m.sum fun _ e => e) * algebraMap ℤ R q ^ (m.sum fun _ e => e) := by
    rw [← pow_add, Nat.sub_add_cancel hm']
  rw [aux_sym_8200, hc, map_mul, map_pow]
  ring

theorem mvpoly_aeval_lem_9 {d : ℕ} (q : ℤ) {c : ℕ} {P : MvPolynomial (Fin d) ℤ} (hP : P.totalDegree ≤ c)
    (a t : Fin d → ℚ) :
    ∑ l, aeval (fun m => (q : ℚ) * a m) (pderiv l (aux_sym_5556 q c P)) * ((q : ℚ) * t l) =
      (q : ℚ) ^ c * ∑ l, aeval a (pderiv l P) * t l := by
  have h := congrArg (mvpolyDef_88 a t) (aeval_eq_lem_34 q hP (X : Fin d → MvPolynomial (Fin d) ℤ))
  have e : ∀ m, mvpolyDef_88 a t (algebraMap ℤ (MvPolynomial (Fin d) ℤ) q * X m) = q * t m := by
    intro m
    rw [MvPolynomial.algebraMap_eq, of_mvpoly_lem_152, aux_eq_lem_11061]
  have aux_sym_10896 : ∀ m, aeval a (algebraMap ℤ (MvPolynomial (Fin d) ℤ) q * X m) = q * a m := by
    intro m
    simp [MvPolynomial.algebraMap_eq]
  rw [mvpoly_aeval_eq_lem_110] at h
  simp only [e, aux_sym_10896] at h
  rw [MvPolynomial.algebraMap_eq, ← map_pow, of_mvpoly_lem_152, aeval_X_left_apply] at h
  simpa [mvpolyDef_88] using h

theorem mvpoly_eq_lem_16 {σ : Type} (z : ℤ) : aux_sym_4781.mvpolyCoeffSumDef_18 (C z : MvPolynomial σ ℤ) = z.natAbs := by
  rw [C_apply, aux_sym_4781.aux_lem_10125]

theorem mvpoly_eq_lem_26 {σ : Type} (u : σ) : aux_sym_4781.mvpolyCoeffSumDef_18 (X u : MvPolynomial σ ℤ) = 1 :=
  (aux_sym_4781.aux_lem_10125 (Finsupp.single u 1) 1).trans Int.natAbs_one

theorem mvpoly_lem_81 {σ : Type} (z : ℤ) (u : σ) : aux_sym_4781.mvpolyCoeffSumDef_18 (C z * X u : MvPolynomial σ ℤ) =
    z.natAbs := by
  rw [C_mul_X_eq_monomial, aux_sym_4781.aux_lem_10125]

theorem mvpoly_le_lem_182 {σ : Type} (z : ℤ) (u : σ) :
    (C z * X u : MvPolynomial σ ℤ).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))

theorem le_of_mvpoly_lem_46 {σ : Type} (P Q : MvPolynomial σ ℤ) : aux_sym_4781.mvpolyCoeffSumDef_18 (P - Q) ≤
    aux_sym_4781.mvpolyCoeffSumDef_18 P + aux_sym_4781.mvpolyCoeffSumDef_18 Q := by
  rw [sub_eq_add_neg]
  exact (aux_sym_4781.le_of_mvpoly_lem_32 _ _).trans (by rw [aux_sym_4781.eq_of_mvpoly_lem_133])

theorem card_sum_le_of_mvpoly_lem_3 {σ ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) {B : ℕ}
    (h : ∀ i ∈ t, aux_sym_4781.mvpolyCoeffSumDef_18 (f i) ≤ B) : aux_sym_4781.mvpolyCoeffSumDef_18 (∑ i ∈ t, f i) ≤ t.card * B :=
  (aux_sym_4781.sum_le_of_mvpoly_finset_lem_16 _ _).trans (by simpa using Finset.sum_le_card_nsmul t _ B h)

theorem mvpoly_sum_le_of_finset_lem_5 {σ ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) {B : ℕ}
    (h : ∀ i ∈ t, (f i).totalDegree ≤ B) : (∑ i ∈ t, f i).totalDegree ≤ B :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem eq_of_mvpoly_lem_278 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    aux_sym_4781.mvpolyCoeffSumDef_18 (rename f P) = aux_sym_4781.mvpolyCoeffSumDef_18 P := by
  classical
  unfold aux_sym_4781.mvpolyCoeffSumDef_18
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h =>
      Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

end aux_sym_4781.aux_sym_9190.AuxNs4048.AuxNs1882
