module
public import Proofs.MvPolynomial.MvpolyPolyMatrix48

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_7037

open MvPolynomial Finset

variable {σ τ : Type}

private def mvpolyCoeffSumDef_22 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem mvpoly_iff_lem_9 {g : ℕ} {P : MvPolynomial σ ℤ} :
    aux_sym_388 g P ↔ P.totalDegree ≤ g ∧ mvpolyCoeffSumDef_22 P ≤ 2 ^ g := Iff.rfl

private theorem coeff_sum_eq_of_finset_lem_3 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : mvpolyCoeffSumDef_22 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem le_of_mvpoly_lem_175 (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P + Q) ≤ mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q := by
  classical
  rw [coeff_sum_eq_of_finset_lem_3 (support_add (p := P) (q := Q)),
    coeff_sum_eq_of_finset_lem_3 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_sum_eq_of_finset_lem_3 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem eq_of_mvpoly_lem_107 (P : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_22 (-P) = mvpolyCoeffSumDef_22 P := by
  simp [mvpolyCoeffSumDef_22, support_neg, Int.natAbs_neg]

private theorem aux_lem_17249 (m : σ →₀ ℕ) (c : ℤ) :
    mvpolyCoeffSumDef_22 (monomial m c) = c.natAbs := by
  classical
  unfold mvpolyCoeffSumDef_22
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem mvpoly_eq_lem_236 : mvpolyCoeffSumDef_22 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, aux_lem_17249]; rfl

private theorem sum_le_of_mvpoly_finset_lem_10 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, mvpolyCoeffSumDef_22 (f j) := by
  classical
  refine Finset.induction_on s (by simp [mvpolyCoeffSumDef_22]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (le_of_mvpoly_lem_175 _ _).trans (Nat.add_le_add_left ih _)

private theorem le_of_mvpoly_lem_62 (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P * Q) ≤ mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := by
  calc mvpolyCoeffSumDef_22 (P * Q)
      = mvpolyCoeffSumDef_22 (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
        conv_lhs => rw [P.as_sum, Q.as_sum]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, mvpolyCoeffSumDef_22 (∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := sum_le_of_mvpoly_finset_lem_10 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_finset_lem_10 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => aux_lem_17249 _ _))
    _ = mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := by
        unfold mvpolyCoeffSumDef_22
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

private theorem le_of_mvpoly_lem_65 (P : MvPolynomial σ ℤ) (k : ℕ) :
    mvpolyCoeffSumDef_22 (P ^ k) ≤ mvpolyCoeffSumDef_22 P ^ k := by
  induction k with
  | zero => simp [mvpoly_eq_lem_236]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (le_of_mvpoly_lem_62 _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem prod_le_of_mvpoly_finset_lem_11 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, mvpolyCoeffSumDef_22 (f j) := by
  classical
  refine Finset.induction_on s (by simp [mvpoly_eq_lem_236]) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (le_of_mvpoly_lem_62 _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem le_of_mvpoly_coeff_lem_6 {P : MvPolynomial τ ℤ} {R : MvPolynomial σ ℤ}
    {e : (τ →₀ ℕ) → σ →₀ ℕ} (he : Function.Injective e) (h : ∀ d, P.coeff d = R.coeff (e d)) :
    mvpolyCoeffSumDef_22 P ≤ mvpolyCoeffSumDef_22 R := by
  classical
  calc mvpolyCoeffSumDef_22 P = ∑ m ∈ P.support.image e, (R.coeff m).natAbs := by
        rw [Finset.sum_image fun a _ b _ hab => he hab]
        exact Finset.sum_congr rfl fun d _ => by rw [h]
    _ ≤ mvpolyCoeffSumDef_22 R := Finset.sum_le_sum_of_subset fun m hm => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
        rw [mem_support_iff, ← h]
        exact mem_support_iff.mp hd

private theorem sum_le_lem_25 {f g : σ →₀ ℕ} (h : f ≤ g) :
    (f.sum fun _ e => e) ≤ g.sum fun _ e => e := by
  have hg : g = f + (g - f) := (add_tsub_cancel_of_le h).symm
  conv_rhs => rw [hg]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_right _ _

private theorem aux_le_lem_438 (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  have h := sum_le_lem_25 (Finsupp.single_le_iff.mpr (le_refl (m i)))
  rwa [Finsupp.sum_single_index rfl] at h

private theorem mvpoly_sum_le_lem_13 (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).totalDegree ≤ m.sum fun _ e => e := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [totalDegree_monomial _ hc]

private theorem mvpoly_card_le_of_finset_lem_3 {ι : Type} {g : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, aux_sym_388 g (f i)) :
    (∑ i ∈ s, f i).totalDegree ≤ g ∧ mvpolyCoeffSumDef_22 (∑ i ∈ s, f i) ≤ s.card * 2 ^ g := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (hf i hi).1), ?_⟩
  refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans ?_
  rw [← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).2

private theorem mvpoly_aeval_le_lem_13 {b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, aux_sym_388 b (Q i)) (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      mvpolyCoeffSumDef_22 (aeval Q (monomial m c)) ≤ c.natAbs * 2 ^ (b * m.sum fun _ e => e) := by
  rw [aeval_monomial, algebraMap_eq]
  have aux_sym_8200 : m.prod (fun i k => Q i ^ k) = ∏ i ∈ m.support, Q i ^ m i := rfl
  have aux_sym_8921 : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [aux_sym_8200, aux_sym_8921]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finset.mul_sum]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_comm b]
    exact Nat.mul_le_mul_left _ (hQ i).1
  · refine (le_of_mvpoly_lem_62 _ _).trans ?_
    rw [C_apply, aux_lem_17249]
    refine Nat.mul_le_mul_left _ ((prod_le_of_mvpoly_finset_lem_11 _ _).trans ?_)
    calc ∏ i ∈ m.support, mvpolyCoeffSumDef_22 (Q i ^ m i) ≤ ∏ i ∈ m.support, (2 ^ b) ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (le_of_mvpoly_lem_65 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _))
      _ = 2 ^ (b * ∑ i ∈ m.support, m i) := by
          simp_rw [← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

private theorem aux_lem_32127 (m : σ ⊕ τ →₀ ℕ) (c : ℤ) :
    sumAlgEquiv ℤ σ τ (monomial m c) =
      monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn)
        (monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) c) := by
  simp only [sumAlgEquiv, AlgEquiv.trans_apply, ← single_eq_monomial]
  rw [AddMonoidAlgebra.domCongr_single, AddMonoidAlgebra.curryAlgEquiv_single]
  rfl

private theorem coeff_eq_of_mvpoly_lem_63 (R : MvPolynomial (σ ⊕ τ) ℤ) (a : σ →₀ ℕ)
    (b : τ →₀ ℕ) : ((sumAlgEquiv ℤ σ τ R).coeff a).coeff b = R.coeff (a.sumElim b) := by
  classical
  induction R using MvPolynomial.induction_on' with
  | monomial m c =>
    have key : m = a.sumElim b ↔ m.comapDomain Sum.inl Sum.inl_injective.injOn = a ∧
        m.comapDomain Sum.inr Sum.inr_injective.injOn = b := by
      constructor
      · rintro rfl
        constructor <;> ext <;> simp
      · rintro ⟨rfl, rfl⟩
        ext (i | i) <;> simp
    rw [aux_lem_32127, coeff_monomial]
    by_cases h1 : m.comapDomain Sum.inl Sum.inl_injective.injOn = a <;>
      by_cases h2 : m.comapDomain Sum.inr Sum.inr_injective.injOn = b <;>
      simp [key, h1, h2, coeff_monomial]
  | add p q hp hq => simp [hp, hq]

private theorem poly_eq_of_mvpoly_lem_24 (p : MvPolynomial σ ℤ) :
    optionEquivLeft ℤ σ (rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, optionEquivLeft_X_some]

private theorem coeff_sum_eq_of_mvpoly_lem_69 (R : MvPolynomial (Option σ) ℤ) {n : ℕ}
    (hn : (optionEquivLeft ℤ σ R).natDegree < n) :
    R = ∑ k ∈ range n, rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k := by
  apply (optionEquivLeft ℤ σ).injective
  simp only [map_sum, map_mul, map_pow, poly_eq_of_mvpoly_lem_24, optionEquivLeft_X_none]
  exact Polynomial.as_sum_range_C_mul_X_pow' _ hn

private theorem aux_le_lem_1316 (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

variable {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem aux_lem_27466 (h : g ≤ g') (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem aux_lem_17869 (m : σ →₀ ℕ) (c : ℤ) (hm : (m.sum fun _ e => e) ≤ g)
    (hc : c.natAbs ≤ 2 ^ g) : aux_sym_388 g (monomial m c) :=
  mvpoly_iff_lem_9.mpr ⟨(mvpoly_sum_le_lem_13 m c).trans hm, by rwa [aux_lem_17249]⟩

private theorem mvpoly_lem_83 : aux_sym_388 g (0 : MvPolynomial σ ℤ) := by
  simpa using aux_lem_17869 (σ := σ) (g := g) 0 0 (by simp) (by simp)

private theorem mvpoly_lem_226 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  aux_lem_17869 _ _ (by simp) (by simp)

private theorem mvpoly_lem_66 (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : aux_sym_388 g (C m : MvPolynomial σ ℤ) :=
  aux_lem_17869 _ _ (by simp) hm

private theorem aux_lem_16499 (hP : aux_sym_388 g P) : aux_sym_388 g (-P) := by
  rw [mvpoly_iff_lem_9] at *
  exact ⟨by rw [totalDegree_neg]; exact hP.1, by rw [eq_of_mvpoly_lem_107]; exact hP.2⟩

private theorem aux_lem_33424 (hP : aux_sym_388 g P) (hQ : aux_sym_388 g Q) : aux_sym_388 (g + 1) (P + Q) := by
  rw [mvpoly_iff_lem_9] at *
  refine ⟨(totalDegree_add _ _).trans (max_le (hP.1.trans g.le_succ) (hQ.1.trans g.le_succ)),
    (le_of_mvpoly_lem_175 P Q).trans ?_⟩
  rw [pow_succ]
  omega

private theorem aux_lem_8754 (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) := by
  rw [mvpoly_iff_lem_9] at *
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1), (le_of_mvpoly_lem_62 _ _).trans ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul hP.2 hQ.2

private theorem aux_lem_9332 (hP : aux_sym_388 g P) (k : ℕ) : aux_sym_388 (k * g) (P ^ k) := by
  rw [mvpoly_iff_lem_9] at *
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (le_of_mvpoly_lem_65 P k).trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)⟩
  rw [← pow_mul, mul_comm]

private theorem mvpoly_lem_307 (hP : aux_sym_388 g P) (i : σ) : aux_sym_388 (2 * g) (pderiv i P) := by
  rw [mvpoly_iff_lem_9] at *
  have hsum : pderiv i P =
      ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (mvpoly_sum_le_lem_13 _ _).trans ((sum_le_lem_25 tsub_le_self).trans ?_)
    exact (le_totalDegree hm).trans (hP.1.trans (by omega))
  · refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans ?_
    calc ∑ m ∈ P.support, mvpolyCoeffSumDef_22 (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * g := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [aux_lem_17249, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((aux_le_lem_438 m i).trans ((le_totalDegree hm).trans hP.1))
      _ = mvpolyCoeffSumDef_22 P * g := by rw [mvpolyCoeffSumDef_22, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hP.2 (aux_le_lem_1316 g)
      _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

private theorem aux_sym_10023 (f : σ → τ) (hP : aux_sym_388 g P) : aux_sym_388 g (rename f P) := by
  rw [mvpoly_iff_lem_9] at *
  refine ⟨(totalDegree_rename_le f P).trans hP.1, le_trans ?_ hP.2⟩
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, aux_lem_17249]

private theorem card_le_of_mvpoly_lem_6 (P : MvPolynomial σ ℤ) :
    P.support.card ≤ mvpolyCoeffSumDef_22 P := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun m hm => Int.natAbs_pos.mpr (mem_support_iff.mp hm)

private theorem aeval_of_mvpoly_lem_47 (hP : aux_sym_388 g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, aux_sym_388 g' (f i)) : aux_sym_388 (g + g * g') (aeval f P) := by
  have hsum : aeval f P = ∑ m ∈ P.support, aeval f (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  have hm : ∀ m ∈ P.support, g' * (m.sum fun _ e => e) ≤ g * g' := fun m hm => by
    rw [mul_comm g]
    exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hP.1)
  rw [mvpoly_iff_lem_9] at *
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hmem => ?_)
    exact ((mvpoly_aeval_le_lem_13 f hf m _).1.trans (hm m hmem)).trans (Nat.le_add_left _ _)
  · refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans ?_
    calc ∑ m ∈ P.support, mvpolyCoeffSumDef_22 (aeval f (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ (g * g') :=
          Finset.sum_le_sum fun m hmem => (mvpoly_aeval_le_lem_13 f hf m _).2.trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (hm m hmem)))
      _ = mvpolyCoeffSumDef_22 P * 2 ^ (g * g') := by rw [mvpolyCoeffSumDef_22, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ (g * g') := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + g * g') := by rw [pow_add]

private theorem sum_of_mvpoly_lem_2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, aux_sym_388 g (f i)) : aux_sym_388 (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨h1, h2⟩ := mvpoly_card_le_of_finset_lem_3 s f hf
  refine mvpoly_iff_lem_9.mpr ⟨h1.trans (Nat.le_add_right _ _), h2.trans ?_⟩
  rw [pow_add, mul_comm (2 ^ g)]
  exact Nat.mul_le_mul_right _ (aux_le_lem_1316 _)

private theorem prod_of_mvpoly_lem_2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, aux_sym_388 g (f i)) : aux_sym_388 (s.card * g) (∏ i ∈ s, f i) := by
  refine mvpoly_iff_lem_9.mpr ⟨(totalDegree_finsetProd _ _).trans ?_, (prod_le_of_mvpoly_finset_lem_11 _ _).trans ?_⟩
  · rw [← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).1
  · calc ∏ i ∈ s, mvpolyCoeffSumDef_22 (f i) ≤ ∏ _i ∈ s, 2 ^ g :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i hi => (hf i hi).2
      _ = 2 ^ (s.card * g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

private theorem det_of_mvpoly_matrix_lem_9 [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, aux_sym_388 g (M i j)) : aux_sym_388 (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  have h_step_12338 : ∀ p : Equiv.Perm τ,
      aux_sym_388 (Fintype.card τ * g) (Equiv.Perm.sign p • ∏ i, M (p i) i) := by
    intro p
    have aux_sym_8200 := prod_of_mvpoly_lem_2 Finset.univ (fun i => M (p i) i) fun i _ => hM _ _
    rw [Finset.card_univ] at aux_sym_8200
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h]
    · simpa using aux_sym_8200
    · rw [Units.neg_smul, one_smul]
      exact aux_lem_16499 aux_sym_8200
  rw [Matrix.det_apply]
  obtain ⟨h1, h2⟩ := mvpoly_card_le_of_finset_lem_3 Finset.univ _ fun p _ => h_step_12338 p
  refine mvpoly_iff_lem_9.mpr ⟨h1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)), h2.trans ?_⟩
  rw [Finset.card_univ, Fintype.card_perm]
  set n := Fintype.card τ
  calc n.factorial * 2 ^ (n * g) ≤ 2 ^ (n * n) * 2 ^ (n * g) := by
        refine Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left (aux_le_lem_1316 n) n
    _ = 2 ^ (n * (g + n)) := by rw [← pow_add, mul_add, add_comm]

private theorem coeff_of_mvpoly_lem_27 (R : MvPolynomial (σ ⊕ τ) ℤ) (hR : aux_sym_388 g R)
    (a : σ →₀ ℕ) : aux_sym_388 g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
  rw [mvpoly_iff_lem_9] at *
  refine ⟨Finset.sup_le fun b hb => ?_,
    (le_of_mvpoly_coeff_lem_6 (e := a.sumElim) ?_ (coeff_eq_of_mvpoly_lem_63 R a)).trans hR.2⟩
  · have hmem : a.sumElim b ∈ R.support := by
      rw [mem_support_iff, ← coeff_eq_of_mvpoly_lem_63]
      exact mem_support_iff.mp hb
    refine le_trans ?_ ((le_totalDegree hmem).trans hR.1)
    rw [Finsupp.sum_sumElim]
    exact Nat.le_add_left _ _
  · intro b b' h
    ext i
    simpa using DFunLike.congr_fun h (Sum.inr i)

private theorem of_mvpoly_option_lem_19 (R : MvPolynomial (Option σ) ℤ) (hR : aux_sym_388 g R) :
    AuxNs4315 g (optionEquivLeft ℤ σ R) := by
  rw [mvpoly_iff_lem_9] at hR
  refine ⟨?_, fun k => mvpoly_iff_lem_9.mpr
    ⟨(totalDegree_coeff_optionEquivLeft_le (p := R) (i := k)).trans hR.1,
      (le_of_mvpoly_coeff_lem_6 (e := fun d => d.optionElim k) ?_
      fun d => optionEquivLeft_coeff_coeff (p := R) (m := k) (d := d)).trans hR.2⟩⟩
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree R none).trans hR.1
  · intro d d' h
    ext i
    simpa using DFunLike.congr_fun h (some i)

private theorem of_mvpoly_option_lem_9 (R : MvPolynomial (Option σ) ℤ)
    (hq : AuxNs4315 g (optionEquivLeft ℤ σ R)) : aux_sym_388 (2 * g + 1) R := by
  rw [coeff_sum_eq_of_mvpoly_lem_69 R (n := g + 1) (Nat.lt_succ_of_le hq.1), mvpoly_iff_lem_9]
  have hX : ∀ k, mvpolyCoeffSumDef_22 (X none ^ k : MvPolynomial (Option σ) ℤ) = 1 := fun k => by
    rw [X_pow_eq_monomial, aux_lem_17249]
    rfl
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    have := (totalDegree_rename_le some _).trans (hq.2 k).1
    have := Finset.mem_range.mp hk
    omega
  · refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans ?_
    calc ∑ k ∈ range (g + 1),
          mvpolyCoeffSumDef_22 (rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k)
        ≤ ∑ _k ∈ range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => by
          refine (le_of_mvpoly_lem_62 _ _).trans ?_
          rw [hX, mul_one]
          exact (mvpoly_iff_lem_9.mp (aux_sym_10023 some (hq.2 k))).2
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ (aux_le_lem_1316 _)
      _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; ring_nf

theorem aux_lem_31905 : AuxNs3435 := by
  intro σ τ g g' P Q
  refine ⟨aux_lem_27466, mvpoly_lem_83, mvpoly_lem_226, mvpoly_lem_66, aux_lem_16499, aux_lem_33424, aux_lem_8754,
    aux_lem_9332, mvpoly_lem_307, fun hP f => aux_sym_10023 f hP,
    fun hP => (card_le_of_mvpoly_lem_6 P).trans (mvpoly_iff_lem_9.mp hP).2, aeval_of_mvpoly_lem_47,
    fun s f hf => ⟨sum_of_mvpoly_lem_2 s f hf, prod_of_mvpoly_lem_2 s f hf⟩, fun M hM => det_of_mvpoly_matrix_lem_9 M hM,
    coeff_of_mvpoly_lem_27, of_mvpoly_option_lem_19, of_mvpoly_option_lem_9⟩

end aux_sym_5167.V.aux_sym_7037
