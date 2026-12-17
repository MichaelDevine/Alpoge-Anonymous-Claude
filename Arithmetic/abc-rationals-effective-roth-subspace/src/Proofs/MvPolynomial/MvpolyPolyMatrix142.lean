import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs13

namespace aux_sym_4781.AuxNs508

open MvPolynomial aux_sym_5167.V.aux_sym_7037

variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private def mvpolyCoeffSumDef_22 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_eq_of_finset_lem_3 {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    mvpolyCoeffSumDef_22 P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.mp hm, Int.natAbs_zero]

private theorem le_of_mvpoly_lem_175 (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P + Q) ≤ mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q := by
  classical
  rw [coeff_sum_eq_of_finset_lem_3 support_add,
    coeff_sum_eq_of_finset_lem_3 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_sum_eq_of_finset_lem_3 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem eq_of_mvpoly_lem_107 (P : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_22 (-P) = mvpolyCoeffSumDef_22 P := by
  simp [mvpolyCoeffSumDef_22]

private theorem aux_lem_17249 (m : σ →₀ ℕ) (c : ℤ) :
    mvpolyCoeffSumDef_22 (monomial m c) = c.natAbs := by
  classical
  rw [mvpolyCoeffSumDef_22, support_monomial]
  split_ifs with h <;> simp [h]

private theorem mvpoly_eq_lem_236 : mvpolyCoeffSumDef_22 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, aux_lem_17249, Int.natAbs_one]

private theorem sum_le_of_mvpoly_finset_lem_10 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, mvpolyCoeffSumDef_22 (f j) :=
  Finset.le_sum_of_subadditive mvpolyCoeffSumDef_22 (by simp [mvpolyCoeffSumDef_22]) le_of_mvpoly_lem_175 s f

private theorem le_of_mvpoly_lem_62 (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P * Q) ≤ mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := by
  calc mvpolyCoeffSumDef_22 (P * Q)
      = mvpolyCoeffSumDef_22 (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        (sum_le_of_mvpoly_finset_lem_10 _ _).trans <| Finset.sum_le_sum fun a _ =>
          (sum_le_of_mvpoly_finset_lem_10 _ _).trans_eq (Finset.sum_congr rfl fun b _ => aux_lem_17249 _ _)
    _ = mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := by
        simp only [mvpolyCoeffSumDef_22, Int.natAbs_mul, Finset.sum_mul_sum]

private theorem prod_le_of_mvpoly_finset_lem_11 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, mvpolyCoeffSumDef_22 (f j) :=
  Finset.le_prod_of_submultiplicative mvpolyCoeffSumDef_22 mvpoly_eq_lem_236.le le_of_mvpoly_lem_62 s f

private theorem le_of_mvpoly_lem_65 (P : MvPolynomial σ ℤ) (k : ℕ) :
    mvpolyCoeffSumDef_22 (P ^ k) ≤ mvpolyCoeffSumDef_22 P ^ k := by
  simpa using prod_le_of_mvpoly_finset_lem_11 (Finset.range k) fun _ => P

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

private theorem card_le_of_mvpoly_lem_6 (P : MvPolynomial σ ℤ) :
    P.support.card ≤ mvpolyCoeffSumDef_22 P := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun m hm => Int.natAbs_pos.mpr (mem_support_iff.mp hm)

private theorem aeval_sum_le_of_mvpoly_lem_3 {b : ℕ} (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, aux_sym_388 b (f i)) (m : σ →₀ ℕ) (c : ℤ) :
    (aeval f (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      mvpolyCoeffSumDef_22 (aeval f (monomial m c)) ≤ c.natAbs * 2 ^ (b * m.sum fun _ e => e) := by
  have aux_sym_8921 : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod, aux_sym_8921, Finset.mul_sum]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (totalDegree_pow _ _).trans (by rw [mul_comm b]; exact Nat.mul_le_mul_left _ (hf i).1)
  · refine (le_of_mvpoly_lem_62 _ _).trans ?_
    rw [C_apply, aux_lem_17249, ← Finset.prod_pow_eq_pow_sum]
    refine Nat.mul_le_mul_left _ ((prod_le_of_mvpoly_finset_lem_11 _ _).trans ?_)
    refine Finset.prod_le_prod fun i _ => (le_of_mvpoly_lem_65 _ _).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (hf i).2 _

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
    R = ∑ k ∈ Finset.range n, rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k := by
  apply (optionEquivLeft ℤ σ).injective
  simp only [map_sum, map_mul, map_pow, poly_eq_of_mvpoly_lem_24, optionEquivLeft_X_none]
  exact Polynomial.as_sum_range_C_mul_X_pow' _ hn

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388.mono (hP : aux_sym_388 g P) (h : g ≤ g') : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388.aux_decl_206 (m : σ →₀ ℕ) (c : ℤ) (hm : (m.sum fun _ e => e) ≤ g)
    (hc : c.natAbs ≤ 2 ^ g) : aux_sym_388 g (MvPolynomial.monomial m c) :=
  ⟨(totalDegree_monomial_le m c).trans hm, (aux_lem_17249 m c).trans_le hc⟩

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388.aux_sym_256 (g : ℕ) : aux_sym_388 g (0 : MvPolynomial σ ℤ) := by
  simp [aux_sym_388]

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388.aux_sym_62 (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, mvpoly_eq_lem_236.trans_le Nat.one_le_two_pow⟩

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388.X (i : σ) : aux_sym_388 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  aux_sym_388.aux_decl_206 _ _ (by simp) (by simp)

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388.C {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) :
    aux_sym_388 g (MvPolynomial.C m : MvPolynomial σ ℤ) :=
  aux_sym_388.aux_decl_206 _ _ (by simp) hm

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388.aux_sym_191 (hP : aux_sym_388 g P) : aux_sym_388 g (-P) :=
  ⟨(totalDegree_neg P).trans_le hP.1, (eq_of_mvpoly_lem_107 P).trans_le hP.2⟩

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388.add (hP : aux_sym_388 g P) (hQ : aux_sym_388 g Q) :
    aux_sym_388 (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add _ _).trans (max_le (hP.1.trans g.le_succ) (hQ.1.trans g.le_succ)),
    (le_of_mvpoly_lem_175 P Q).trans ?_⟩
  have := hP.2
  have := hQ.2
  rw [pow_succ]
  unfold mvpolyCoeffSumDef_22
  omega

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388.mul (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) :
    aux_sym_388 (g + g') (P * Q) :=
  ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1),
    (le_of_mvpoly_lem_62 _ _).trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add _ _ _).symm)⟩

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388.pow (hP : aux_sym_388 g P) (k : ℕ) : aux_sym_388 (k * g) (P ^ k) := by
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (le_of_mvpoly_lem_65 P k).trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)⟩
  rw [← pow_mul, mul_comm]

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388.aux_decl_121 (hP : aux_sym_388 g P) (i : σ) :
    aux_sym_388 (2 * g) (MvPolynomial.pderiv i P) := by
  have hsum : MvPolynomial.pderiv i P =
      ∑ m ∈ P.support, MvPolynomial.monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ((Finsupp.degree_mono tsub_le_self).trans ?_)
    exact (le_totalDegree hm).trans (hP.1.trans (by omega))
  · refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans ?_
    calc ∑ m ∈ P.support,
          mvpolyCoeffSumDef_22 (MvPolynomial.monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * g := Finset.sum_le_sum fun m hm => by
          rw [aux_lem_17249, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _
            ((monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree P i).trans hP.1))
      _ = mvpolyCoeffSumDef_22 P * g := Finset.sum_mul .. |>.symm
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hP.2 Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388.rename (f : σ → τ) (hP : aux_sym_388 g P) :
    aux_sym_388 g (MvPolynomial.rename f P) := by
  refine ⟨(totalDegree_rename_le f P).trans hP.1, le_trans ?_ hP.2⟩
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
  rw [rename_monomial, aux_lem_17249]

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388.aux_le_lem_8643 (hP : aux_sym_388 g P) : P.support.card ≤ 2 ^ g :=
  (card_le_of_mvpoly_lem_6 P).trans hP.2

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388.aeval (hP : aux_sym_388 g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, aux_sym_388 g' (f i)) : aux_sym_388 (g + g * g') (MvPolynomial.aeval f P) := by
  have hsum : MvPolynomial.aeval f P =
      ∑ m ∈ P.support, MvPolynomial.aeval f (MvPolynomial.monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  have hm : ∀ m ∈ P.support, g' * (m.sum fun _ e => e) ≤ g * g' := fun m hm => by
    rw [mul_comm g]
    exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hP.1)
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hmem => ?_)
    exact ((aeval_sum_le_of_mvpoly_lem_3 f hf m _).1.trans (hm m hmem)).trans (Nat.le_add_left _ _)
  · refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans ?_
    calc ∑ m ∈ P.support, mvpolyCoeffSumDef_22 (MvPolynomial.aeval f (MvPolynomial.monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ (g * g') :=
          Finset.sum_le_sum fun m hmem => (aeval_sum_le_of_mvpoly_lem_3 f hf m _).2.trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (hm m hmem)))
      _ = mvpolyCoeffSumDef_22 P * 2 ^ (g * g') := Finset.sum_mul .. |>.symm
      _ ≤ 2 ^ (g + g * g') := (Nat.mul_le_mul_right _ hP.2).trans_eq (pow_add _ _ _).symm

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388.aux_sym_39 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, aux_sym_388 g (f i)) : aux_sym_388 (g + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i hi => (hf i hi).1.trans (Nat.le_add_right _ _)),
    (sum_le_of_mvpoly_finset_lem_10 _ _).trans ?_⟩
  calc ∑ i ∈ s, mvpolyCoeffSumDef_22 (f i) ≤ s.card * 2 ^ g := Finset.sum_le_card_nsmul _ _ _ fun i hi =>
        (hf i hi).2
    _ ≤ 2 ^ s.card * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (g + s.card) := by rw [pow_add, mul_comm]

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388.aux_decl_100 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, aux_sym_388 g (f i)) : aux_sym_388 (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd _ _).trans ?_, (prod_le_of_mvpoly_finset_lem_11 _ _).trans ?_⟩
  · exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).1
  · calc ∏ i ∈ s, mvpolyCoeffSumDef_22 (f i) ≤ ∏ _i ∈ s, 2 ^ g := Finset.prod_le_prod fun i hi => (hf i hi).2
      _ = 2 ^ (s.card * g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388.det [Fintype τ] [DecidableEq τ]
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ i j, aux_sym_388 g (M i j)) :
    aux_sym_388 (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  set n := Fintype.card τ
  have h_step_12338 (p : Equiv.Perm τ) : aux_sym_388 (n * g) (Equiv.Perm.sign p • ∏ i, M (p i) i) := by
    have aux_sym_8200 := aux_sym_388.aux_decl_100 Finset.univ (fun i => M (p i) i) fun i _ => hM _ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h
    · simpa [h] using aux_sym_8200
    · simpa [h] using aux_sym_8200.aux_sym_191
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ =>
    (h_step_12338 p).1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))),
    (sum_le_of_mvpoly_finset_lem_10 _ _).trans ?_⟩
  calc ∑ p : Equiv.Perm τ, mvpolyCoeffSumDef_22 (Equiv.Perm.sign p • ∏ i, M (p i) i)
      ≤ n.factorial * 2 ^ (n * g) :=
        (Finset.sum_le_card_nsmul _ _ _ fun p _ => (h_step_12338 p).2).trans_eq
          (by rw [Finset.card_univ, Fintype.card_perm, smul_eq_mul])
    _ ≤ 2 ^ (n * n) * 2 ^ (n * g) := by
        refine Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
    _ = 2 ^ (n * (g + n)) := by rw [← pow_add, mul_add, add_comm]

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388.coeff_of_mvpoly_lem_7 (R : MvPolynomial (σ ⊕ τ) ℤ)
    (hR : aux_sym_388 g R) (a : σ →₀ ℕ) : aux_sym_388 g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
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

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388.of_mvpoly_option_lem_2 (R : MvPolynomial (Option σ) ℤ)
    (hR : aux_sym_388 g R) : AuxNs4315 g (optionEquivLeft ℤ σ R) := by
  refine ⟨?_, fun k => ⟨(totalDegree_coeff_optionEquivLeft_le (p := R) (i := k)).trans hR.1,
    (le_of_mvpoly_coeff_lem_6 (e := fun d => d.optionElim k) ?_
      fun d => optionEquivLeft_coeff_coeff (p := R) (m := k) (d := d)).trans hR.2⟩⟩
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree R none).trans hR.1
  · intro d d' h
    ext i
    simpa using DFunLike.congr_fun h (some i)

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_388.of_mvpoly_option_lem_30 (R : MvPolynomial (Option σ) ℤ)
    (hR : AuxNs4315 g (optionEquivLeft ℤ σ R)) : aux_sym_388 (2 * g + 1) R := by
  rw [coeff_sum_eq_of_mvpoly_lem_69 R (n := g + 1) (Nat.lt_succ_of_le hR.1)]
  have hX (k : ℕ) : mvpolyCoeffSumDef_22 (MvPolynomial.X none ^ k : MvPolynomial (Option σ) ℤ) = 1 := by
    rw [X_pow_eq_monomial, aux_lem_17249, Int.natAbs_one]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    have := (totalDegree_rename_le some _).trans (hR.2 k).1
    have := Finset.mem_range.mp hk
    omega
  · refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans ?_
    calc ∑ k ∈ Finset.range (g + 1), mvpolyCoeffSumDef_22
          (MvPolynomial.rename some ((optionEquivLeft ℤ σ R).coeff k) * MvPolynomial.X none ^ k)
        ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ =>
          (le_of_mvpoly_lem_62 _ _).trans (by rw [hX, mul_one]; exact ((hR.2 k).rename some).2)
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; ring_nf

theorem aux_lem_3500 : AuxNs3435 := fun _ _ _ _ _ _ =>
  ⟨fun h hP => hP.mono h, .aux_sym_256 _, .X, fun _ => .C, .aux_sym_191, .add, .mul, .pow, .aux_decl_121,
    fun hP f => hP.rename f, aux_sym_388.aux_le_lem_8643, aux_sym_388.aeval,
    fun s f hf => ⟨.aux_sym_39 s f hf, .aux_decl_100 s f hf⟩, fun M hM => .det M hM,
    aux_sym_388.coeff_of_mvpoly_lem_7, aux_sym_388.of_mvpoly_option_lem_2,
    aux_sym_388.of_mvpoly_option_lem_30⟩

theorem _root_.aux_sym_5167.V.aux_sym_7037.AuxNs4315.mono {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : AuxNs4315 g q) (h : g ≤ g') : AuxNs4315 g' q :=
  ⟨hq.1.trans h, fun k => (hq.2 k).mono h⟩

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_6190.mono {F : Type} [CommRing F] {t : σ → F} {e e' : ℕ}
    (ht : aux_sym_6190 e t) (h : e ≤ e') : aux_sym_6190 e' t :=
  let ⟨H, hH, hb, hz⟩ := ht; ⟨H, hH, hb.mono h, hz⟩

theorem _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_9536.mono {K : Type} [CommRing K] {y : τ → K} {x : K}
    (hx : aux_sym_9536 g y x) (h : g ≤ g') : aux_sym_9536 g' y x :=
  aux_sym_6190.mono hx h

theorem _root_.aux_sym_5167.V.aux_sym_7037.AuxNs6360.mono {K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : AuxNs6360 g w x) (h : g ≤ g') : AuxNs6360 g' w x :=
  let ⟨a, b, ha, hb, aux_sym_8036, he⟩ := hx; ⟨a, b, ha.mono h, hb.mono h, aux_sym_8036, he⟩

theorem _root_.aux_sym_5167.V.aux_sym_7037.AuxNs1828.AuxStruct302.mono (E : AuxNs1828) {ι : Type} [Fintype ι] {w : ι → E.K}
    (hw : E.AuxStruct302 g w) (h : g ≤ g') : E.AuxStruct302 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => (hw.2.2 l).mono h⟩

end aux_sym_4781.AuxNs508
