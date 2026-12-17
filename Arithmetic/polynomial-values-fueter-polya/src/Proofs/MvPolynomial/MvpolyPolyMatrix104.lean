module
public import Proofs.MvPolynomial.MvpolyPolyMatrix48

@[expose] public section

namespace AuxNs3019.AuxNs6255

open MvPolynomial aux_sym_5167.V.aux_sym_7037

variable {σ τ : Type}

private def coeffSumDef_11 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem mvpoly_iff_lem_9 {g : ℕ} {P : MvPolynomial σ ℤ} :
    aux_sym_388 g P ↔ P.totalDegree ≤ g ∧ coeffSumDef_11 P ≤ 2 ^ g := Iff.rfl

private theorem sum_le_lem_11 {α β : Type*} {s : Finset β} {t : Finset α} (φ : β → α)
    (hφ : Set.InjOn φ s) (hst : ∀ b ∈ s, φ b ∈ t) (h : α → ℕ) :
    ∑ b ∈ s, h (φ b) ≤ ∑ a ∈ t, h a := by
  classical
  rw [← Finset.sum_image hφ]
  exact Finset.sum_le_sum_of_subset fun a ha => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    exact hst b hb

private theorem coeff_sum_eq_of_finset_lem_12 (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : coeffSumDef_11 P = ∑ a ∈ S, (P.coeff a).natAbs := by
  refine Finset.sum_subset h fun a _ ha => ?_
  have : P.coeff a = 0 := by simpa using ha
  simp [this]

private theorem eq_of_mvpoly_lem_291 (P : MvPolynomial σ ℤ) : coeffSumDef_11 (-P) = coeffSumDef_11 P := by
  simp [coeffSumDef_11, support_neg]

private theorem aux_le_lem_4107 (P Q : MvPolynomial σ ℤ) :
    coeffSumDef_11 (P + Q) ≤ coeffSumDef_11 P + coeffSumDef_11 Q := by
  classical
  rw [coeff_sum_eq_of_finset_lem_12 (P + Q) support_add,
    coeff_sum_eq_of_finset_lem_12 P Finset.subset_union_left,
    coeff_sum_eq_of_finset_lem_12 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem sum_le_of_finset_lem_17 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffSumDef_11 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffSumDef_11 (f i) := by
  classical
  refine Finset.induction_on s (by simp [coeffSumDef_11]) ?_
  intro j s hj ih
  rw [Finset.sum_insert hj, Finset.sum_insert hj]
  exact (aux_le_lem_4107 _ _).trans (Nat.add_le_add_left ih _)

private theorem aux_lem_20747 (s : σ →₀ ℕ) (c : ℤ) : coeffSumDef_11 (monomial s c) ≤ c.natAbs := by
  classical
  rw [coeff_sum_eq_of_finset_lem_12 _ support_monomial_subset]
  simp

private theorem mvpoly_le_lem_179 (m : ℤ) : coeffSumDef_11 (C m : MvPolynomial σ ℤ) ≤ m.natAbs := by
  rw [C_apply]; exact aux_lem_20747 _ _

private theorem mvpoly_le_lem_49 : coeffSumDef_11 (1 : MvPolynomial σ ℤ) ≤ 1 := by
  rw [← C_1]; exact mvpoly_le_lem_179 1

private theorem aux_le_lem_8748 (P Q : MvPolynomial σ ℤ) :
    coeffSumDef_11 (P * Q) ≤ coeffSumDef_11 P * coeffSumDef_11 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  rw [h]
  calc _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
        refine (sum_le_of_finset_lem_17 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        refine (sum_le_of_finset_lem_17 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        exact (aux_lem_20747 _ _).trans (Int.natAbs_mul _ _).le
    _ = coeffSumDef_11 P * coeffSumDef_11 Q := by rw [coeffSumDef_11, coeffSumDef_11, Finset.sum_mul_sum]

private theorem prod_le_of_mvpoly_finset_lem_5 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffSumDef_11 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffSumDef_11 (f i) := by
  classical
  refine Finset.induction_on s (by simpa using mvpoly_le_lem_49) ?_
  intro j s hj ih
  rw [Finset.prod_insert hj, Finset.prod_insert hj]
  exact (aux_le_lem_8748 _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem le_of_mvpoly_lem_64 (P : MvPolynomial σ ℤ) (k : ℕ) :
    coeffSumDef_11 (P ^ k) ≤ coeffSumDef_11 P ^ k := by
  induction k with
  | zero => simpa using mvpoly_le_lem_49
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (aux_le_lem_8748 _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem aux_le_lem_438 (a : σ →₀ ℕ) (i : σ) : a i ≤ a.sum fun _ e => e := by
  have hle : Finsupp.single i (a i) ≤ a := Finsupp.single_le_iff.2 le_rfl
  conv_rhs => rw [← tsub_add_cancel_of_le hle]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  exact Nat.le_add_left _ _

private theorem aux_sym_6714 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem mvpoly_lem_226 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  mvpoly_iff_lem_9.2 ⟨(totalDegree_X i).le,
    (aux_lem_20747 (Finsupp.single i 1) 1).trans (by norm_num)⟩

private theorem mvpoly_lem_66 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    aux_sym_388 g (C m : MvPolynomial σ ℤ) :=
  mvpoly_iff_lem_9.2 ⟨by rw [totalDegree_C]; exact Nat.zero_le g, (mvpoly_le_lem_179 m).trans hm⟩

private theorem aux_lem_16499 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) : aux_sym_388 g (-P) :=
  mvpoly_iff_lem_9.2 ⟨by rw [totalDegree_neg]; exact hP.1, by rw [eq_of_mvpoly_lem_291]; exact hP.2⟩

private theorem aux_lem_33424 {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g Q) :
    aux_sym_388 (g + 1) (P + Q) := by
  refine mvpoly_iff_lem_9.2 ⟨(totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ g))
    (hQ.1.trans (Nat.le_succ g))), (aux_le_lem_4107 P Q).trans ?_⟩
  have h1 := hP.2
  have h2 := hQ.2
  rw [pow_succ]
  change coeffSumDef_11 P ≤ 2 ^ g at h1
  change coeffSumDef_11 Q ≤ 2 ^ g at h2
  omega

private theorem aux_lem_8754 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (hQ : aux_sym_388 g' Q) :
    aux_sym_388 (g + g') (P * Q) :=
  mvpoly_iff_lem_9.2 ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (aux_le_lem_8748 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem aux_lem_9332 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (k : ℕ) :
    aux_sym_388 (k * g) (P ^ k) :=
  mvpoly_iff_lem_9.2 ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (le_of_mvpoly_lem_64 P k).trans
      ((Nat.pow_le_pow_left hP.2 k).trans (by rw [mul_comm k g, pow_mul]))⟩

private theorem mvpoly_coeff_mem_lem_8 (P : MvPolynomial σ ℤ) (i : σ) : pderiv i P =
    ∑ a ∈ P.support, monomial (a - Finsupp.single i 1) (P.coeff a * (a i : ℤ)) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  simp only [pderiv_monomial]

private theorem mvpoly_coeff_le_lem_25 (P : MvPolynomial σ ℤ) (i : σ) (a : σ →₀ ℕ)
    (ha : a ∈ P.support) :
    (monomial (a - Finsupp.single i 1) (P.coeff a * (a i : ℤ))).totalDegree ≤ P.totalDegree := by
  by_cases hi : a i = 0
  · simp [hi]
  · refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
    have hle : Finsupp.single i 1 ≤ a := Finsupp.single_le_iff.2 (by omega)
    conv_rhs => rw [← tsub_add_cancel_of_le hle]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Nat.le_add_right _ _

private theorem mvpoly_lem_307 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (i : σ) :
    aux_sym_388 (2 * g) (pderiv i P) := by
  rw [mvpoly_coeff_mem_lem_8]
  refine mvpoly_iff_lem_9.2 ⟨totalDegree_finsetSum_le fun a ha =>
    (mvpoly_coeff_le_lem_25 P i a ha).trans (hP.1.trans (by omega)), ?_⟩
  calc _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs * g := by
        refine (sum_le_of_finset_lem_17 _ _).trans (Finset.sum_le_sum fun a ha =>
          (aux_lem_20747 _ _).trans ?_)
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul_left _ ((aux_le_lem_438 a i).trans ((le_totalDegree ha).trans hP.1))
    _ = coeffSumDef_11 P * g := by rw [coeffSumDef_11, Finset.sum_mul]
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hP.2 Nat.lt_two_pow_self.le
    _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

private theorem aux_sym_10023 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (f : σ → τ) :
    aux_sym_388 g (rename f P) := by
  refine mvpoly_iff_lem_9.2 ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  have h : rename f P = ∑ a ∈ P.support, monomial (Finsupp.mapDomain f a) (P.coeff a) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    simp only [rename_monomial]
  rw [h]
  exact ((sum_le_of_finset_lem_17 _ _).trans
    (Finset.sum_le_sum fun a _ => aux_lem_20747 _ _)).trans hP.2

private theorem aux_le_lem_8643 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) :
    P.support.card ≤ 2 ^ g := by
  refine le_trans ?_ hP.2
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun a ha => Int.natAbs_pos.2 (mem_support_iff.1 ha)
private theorem prod_mem_of_mvpoly_sum_lem {g g' : ℕ} (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, aux_sym_388 g' (f i))
    (a : σ →₀ ℕ) (ha : (∑ i ∈ a.support, a i) ≤ g) :
    aux_sym_388 (g * g') (∏ i ∈ a.support, f i ^ a i) := by
  refine mvpoly_iff_lem_9.2 ⟨(totalDegree_finsetProd _ _).trans ?_, (prod_le_of_mvpoly_finset_lem_5 _ _).trans ?_⟩
  · calc ∑ i ∈ a.support, (f i ^ a i).totalDegree ≤ ∑ i ∈ a.support, a i * g' :=
          Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i).1)
      _ = (∑ i ∈ a.support, a i) * g' := (Finset.sum_mul _ _ _).symm
      _ ≤ g * g' := Nat.mul_le_mul_right _ ha
  · calc ∏ i ∈ a.support, coeffSumDef_11 (f i ^ a i) ≤ ∏ i ∈ a.support, 2 ^ (g' * a i) :=
          Finset.prod_le_prod fun i _ => (le_of_mvpoly_lem_64 _ _).trans
            ((Nat.pow_le_pow_left (hf i).2 _).trans (by rw [pow_mul]))
      _ = 2 ^ (g' * ∑ i ∈ a.support, a i) := by rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
      _ ≤ 2 ^ (g * g') := Nat.pow_le_pow_right two_pos
          ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_right _ ha))

private theorem aeval_of_mvpoly_lem_47 {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, aux_sym_388 g' (f i)) : aux_sym_388 (g + g * g') (aeval f P) := by
  have h : aeval f P = ∑ a ∈ P.support, C (P.coeff a) * ∏ i ∈ a.support, f i ^ a i := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    simp only [aeval_monomial, Finsupp.prod, algebraMap_eq]
  have h_step_12338 : ∀ a ∈ P.support, aux_sym_388 (g * g') (∏ i ∈ a.support, f i ^ a i) := fun a ha =>
    prod_mem_of_mvpoly_sum_lem f hf a ((le_totalDegree ha).trans hP.1)
  rw [h]
  refine mvpoly_iff_lem_9.2 ⟨totalDegree_finsetSum_le fun a ha => ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (h_step_12338 a ha).1.trans (Nat.le_add_left _ _)
  · calc _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs * 2 ^ (g * g') :=
          (sum_le_of_finset_lem_17 _ _).trans (Finset.sum_le_sum fun a ha =>
            (aux_le_lem_8748 _ _).trans (Nat.mul_le_mul (mvpoly_le_lem_179 _) (h_step_12338 a ha).2))
      _ = coeffSumDef_11 P * 2 ^ (g * g') := by rw [coeffSumDef_11, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ (g * g') := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + g * g') := (pow_add _ _ _).symm

private theorem sum_prod_mem_of_mvpoly_lem_6 {ι : Type*} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, aux_sym_388 g (f i)) :
    aux_sym_388 (g + s.card) (∑ i ∈ s, f i) ∧ aux_sym_388 (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨mvpoly_iff_lem_9.2 ⟨totalDegree_finsetSum_le fun i hi =>
    (hf i hi).1.trans (Nat.le_add_right _ _), ?_⟩, mvpoly_iff_lem_9.2 ⟨?_, ?_⟩⟩
  · calc coeffSumDef_11 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffSumDef_11 (f i) := sum_le_of_finset_lem_17 _ _
      _ ≤ s.card • 2 ^ g := Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).2
      _ ≤ 2 ^ s.card * 2 ^ g := by
          rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (g + s.card) := by rw [← pow_add, Nat.add_comm]
  · calc (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := totalDegree_finsetProd _ _
      _ ≤ s.card • g := Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).1
      _ = s.card * g := smul_eq_mul _ _
  · calc coeffSumDef_11 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffSumDef_11 (f i) := prod_le_of_mvpoly_finset_lem_5 _ _
      _ ≤ (2 ^ g) ^ s.card := Finset.prod_le_pow_card _ _ _ fun i hi => (hf i hi).2
      _ = 2 ^ (s.card * g) := by rw [← pow_mul, Nat.mul_comm]

private theorem det_of_mvpoly_matrix_lem_9 {ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ}
    (M : Matrix ι ι (MvPolynomial σ ℤ)) (hM : ∀ i j, aux_sym_388 g (M i j)) :
    aux_sym_388 (Fintype.card ι * (g + Fintype.card ι)) M.det := by
  have h_step_56076 : ∀ e : Equiv.Perm ι,
      ((Equiv.Perm.sign e : ℤ) : MvPolynomial σ ℤ) = C (Equiv.Perm.sign e : ℤ) := fun e => by
    rw [← map_intCast (C : ℤ →+* MvPolynomial σ ℤ), Int.cast_id]
  have aux_sym_8200 : ∀ e : Equiv.Perm ι, aux_sym_388 (Fintype.card ι * g) (∏ i, M (e i) i) := fun e => by
    have := (sum_prod_mem_of_mvpoly_lem_6 Finset.univ (fun i => M (e i) i) (fun i _ => hM _ _)).2
    rwa [Finset.card_univ] at this
  rw [Matrix.det_apply']
  refine mvpoly_iff_lem_9.2 ⟨totalDegree_finsetSum_le fun e _ => ?_, ?_⟩
  · rw [h_step_56076]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (aux_sym_8200 e).1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  · calc _ ≤ ∑ _e : Equiv.Perm ι, 2 ^ (Fintype.card ι * g) :=
          (sum_le_of_finset_lem_17 _ _).trans (Finset.sum_le_sum fun e _ => by
            rw [h_step_56076]
            refine (aux_le_lem_8748 _ _).trans ?_
            have h1 := mvpoly_le_lem_179 (σ := σ) (Equiv.Perm.sign e : ℤ)
            rw [Int.units_natAbs] at h1
            calc _ ≤ 1 * 2 ^ (Fintype.card ι * g) := Nat.mul_le_mul h1 (aux_sym_8200 e).2
              _ = _ := Nat.one_mul _)
      _ = (Fintype.card ι).factorial * 2 ^ (Fintype.card ι * g) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]
      _ ≤ 2 ^ (Fintype.card ι * Fintype.card ι) * 2 ^ (Fintype.card ι * g) :=
          Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (by
            rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
      _ = 2 ^ (Fintype.card ι * (g + Fintype.card ι)) := by rw [← pow_add]; congr 1; ring
private theorem coeff_eq_of_mvpoly_lem_63 (R : MvPolynomial (σ ⊕ τ) ℤ) (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    ((sumAlgEquiv ℤ σ τ R).coeff a).coeff b = R.coeff (a.sumElim b) := by
  have h : ((sumAlgEquiv ℤ σ τ R).coeff a).coeff b =
      R.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)) := by
    simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
      AddMonoidAlgebra.curryAddEquiv]
  rw [h, Finsupp.sumFinsuppAddEquivProdFinsupp_symm_apply]

private theorem coeff_of_mvpoly_lem_27 {g : ℕ} {R : MvPolynomial (σ ⊕ τ) ℤ} (hR : aux_sym_388 g R)
    (a : σ →₀ ℕ) : aux_sym_388 g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
  have hmem : ∀ b ∈ ((sumAlgEquiv ℤ σ τ R).coeff a).support, a.sumElim b ∈ R.support := fun b hb =>
    mem_support_iff.2 (by rw [← coeff_eq_of_mvpoly_lem_63]; exact mem_support_iff.1 hb)
  refine mvpoly_iff_lem_9.2 ⟨?_, ?_⟩
  · unfold totalDegree
    refine Finset.sup_le fun b hb => ?_
    have h1 : (a.sumElim b).sum (fun _ e => e) = (a.sum fun _ e => e) + b.sum fun _ e => e :=
      Finsupp.sum_sumElim _ _ _
    have h2 := le_totalDegree (hmem b hb)
    have h3 := hR.1
    omega
  · calc coeffSumDef_11 ((sumAlgEquiv ℤ σ τ R).coeff a)
        = ∑ b ∈ ((sumAlgEquiv ℤ σ τ R).coeff a).support, (R.coeff (a.sumElim b)).natAbs := by
          simp only [coeffSumDef_11, coeff_eq_of_mvpoly_lem_63]
      _ ≤ coeffSumDef_11 R := sum_le_lem_11 (fun b => a.sumElim b)
          (fun b _ b' _ h => Finsupp.ext fun x => by
            simpa using DFunLike.congr_fun h (Sum.inr x)) hmem fun m => (R.coeff m).natAbs
      _ ≤ 2 ^ g := hR.2

private theorem of_mvpoly_option_lem_19 {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : aux_sym_388 g R) : AuxNs4315 g (optionEquivLeft ℤ σ R) := by
  refine ⟨?_, fun k => mvpoly_iff_lem_9.2
    ⟨(totalDegree_coeff_optionEquivLeft_le ℤ σ R k).trans hR.1, ?_⟩⟩
  · rw [natDegree_optionEquivLeft]; exact (degreeOf_le_totalDegree R none).trans hR.1
  · calc coeffSumDef_11 ((optionEquivLeft ℤ σ R).coeff k)
        = ∑ d ∈ ((optionEquivLeft ℤ σ R).coeff k).support, (R.coeff (d.optionElim k)).natAbs := by
          simp only [coeffSumDef_11, optionEquivLeft_coeff_coeff]
      _ ≤ coeffSumDef_11 R := sum_le_lem_11 (fun d : σ →₀ ℕ => d.optionElim k)
          (fun d _ d' _ h => by simpa [Finsupp.some_optionElim] using congrArg Finsupp.some h)
          (fun d hd => mem_support_iff.2 (by
            rw [← optionEquivLeft_coeff_coeff]; exact mem_support_iff.1 hd))
          fun m => (R.coeff m).natAbs
      _ ≤ 2 ^ g := hR.2

private theorem of_mvpoly_option_lem_9 {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : AuxNs4315 g (optionEquivLeft ℤ σ R)) : aux_sym_388 (2 * g + 1) R := by
  have hcoeff : ∀ m, R.coeff m = ((optionEquivLeft ℤ σ R).coeff (m none)).coeff m.some :=
      fun m => by
    rw [optionEquivLeft_coeff_coeff, Finsupp.optionElim_some]
  have hmem : ∀ m ∈ R.support,
      m none ≤ g ∧ m.some ∈ ((optionEquivLeft ℤ σ R).coeff (m none)).support := by
    intro m hm
    have h := mem_support_iff.1 hm
    rw [hcoeff] at h
    exact ⟨(Polynomial.le_natDegree_of_ne_zero fun h0 => h (by simp [h0])).trans hR.1,
      mem_support_iff.2 h⟩
  refine mvpoly_iff_lem_9.2 ⟨?_, ?_⟩
  · unfold totalDegree
    refine Finset.sup_le fun m hm => ?_
    obtain ⟨h1, h2⟩ := hmem m hm
    have h3 := le_totalDegree h2
    have h4 := (hR.2 (m none)).1
    have h5 : m.sum (fun _ e => e) = m none + m.some.sum fun _ e => e :=
      Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl)
    omega
  · have h_step_23817 : ∀ k, ∑ m ∈ R.support with m none = k, (R.coeff m).natAbs ≤
        coeffSumDef_11 ((optionEquivLeft ℤ σ R).coeff k) := by
      intro k
      have hc : ∑ m ∈ R.support with m none = k, (R.coeff m).natAbs =
          ∑ m ∈ R.support with m none = k,
            (((optionEquivLeft ℤ σ R).coeff k).coeff m.some).natAbs :=
        Finset.sum_congr rfl fun m hm => by rw [hcoeff, (Finset.mem_filter.1 hm).2]
      rw [hc]
      refine sum_le_lem_11 (fun m : Option σ →₀ ℕ => m.some) ?_ ?_
        (fun d : σ →₀ ℕ => (((optionEquivLeft ℤ σ R).coeff k).coeff d).natAbs)
      · intro m hm m' hm' h
        have hk := (Finset.mem_filter.1 hm).2
        have hk' := (Finset.mem_filter.1 hm').2
        have h' : m.some = m'.some := h
        calc m = m.some.optionElim (m none) := (Finsupp.optionElim_some m).symm
          _ = m'.some.optionElim (m' none) := by rw [h', hk, hk']
          _ = m' := Finsupp.optionElim_some m'
      · intro m hm
        obtain ⟨hm1, hk⟩ := Finset.mem_filter.1 hm
        rw [← hk]
        exact (hmem m hm1).2
    have hsplit : coeffSumDef_11 R =
        ∑ k ∈ Finset.range (g + 1), ∑ m ∈ R.support with m none = k, (R.coeff m).natAbs :=
      (Finset.sum_fiberwise_of_maps_to (s := R.support) (t := Finset.range (g + 1))
        (g := fun m : Option σ →₀ ℕ => m none) (f := fun m => (R.coeff m).natAbs)
        (fun m hm => Finset.mem_range.2 (by have := (hmem m hm).1; omega))).symm
    calc coeffSumDef_11 R
        = ∑ k ∈ Finset.range (g + 1), ∑ m ∈ R.support with m none = k, (R.coeff m).natAbs := hsplit
      _ ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g :=
          Finset.sum_le_sum fun k _ => (h_step_23817 k).trans (hR.2 k).2
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; congr 1; omega

theorem aux_lem_4960 : AuxNs3435 := by
  intro σ τ g g' P Q
  refine ⟨fun h hP => aux_sym_6714 h hP, mvpoly_iff_lem_9.2 ⟨by simp, by simp [coeffSumDef_11]⟩,
    fun i => mvpoly_lem_226 i, fun m hm => mvpoly_lem_66 m hm, fun hP => aux_lem_16499 hP,
    fun hP hQ => aux_lem_33424 hP hQ, fun hP hQ => aux_lem_8754 hP hQ, fun hP k => aux_lem_9332 hP k,
    fun hP i => mvpoly_lem_307 hP i, fun hP f => aux_sym_10023 hP f, fun hP => aux_le_lem_8643 hP,
    fun hP f hf => aeval_of_mvpoly_lem_47 hP f hf, fun s f hf => sum_prod_mem_of_mvpoly_lem_6 s f hf, ?_,
    fun R hR a => coeff_of_mvpoly_lem_27 hR a, fun R hR => of_mvpoly_option_lem_19 hR,
    fun R hR => of_mvpoly_option_lem_9 hR⟩
  intro _ _ M hM
  exact det_of_mvpoly_matrix_lem_9 M hM

end AuxNs3019.AuxNs6255
