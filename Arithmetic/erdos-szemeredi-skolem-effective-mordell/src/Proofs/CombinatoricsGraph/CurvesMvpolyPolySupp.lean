module
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170

@[expose] public section

namespace Corollaries.Curves

open MvPolynomial Arithmetic2.V.EffectiveForm

variable {σ τ : Type}

private def mvpolyPolySuppDef_64 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem tot_deg_iff_of_mvpoly_poly_lem_2 {g : ℕ} {P : MvPolynomial σ ℤ} :
    Bounded2 g P ↔ P.totalDegree ≤ g ∧ mvpolyPolySuppDef_64 P ≤ 2 ^ g := Iff.rfl

private theorem sum_le_of_inj_lem {α β : Type*} {s : Finset β} {t : Finset α} (φ : β → α)
    (hφ : Set.InjOn φ s) (hst : ∀ b ∈ s, φ b ∈ t) (h : α → ℕ) :
    ∑ b ∈ s, h (φ b) ≤ ∑ a ∈ t, h a := by
  classical
  rw [← Finset.sum_image hφ]
  exact Finset.sum_le_sum_of_subset fun a ha => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    exact hst b hb

private theorem coeff_sum_mem_of_mvpoly_poly_lem_74 (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : mvpolyPolySuppDef_64 P = ∑ a ∈ S, (P.coeff a).natAbs := by
  refine Finset.sum_subset h fun a _ ha => ?_
  have : P.coeff a = 0 := by simpa using ha
  simp [this]

private theorem mvpoly_poly_supp_eq_lem_42 (P : MvPolynomial σ ℤ) : mvpolyPolySuppDef_64 (-P) = mvpolyPolySuppDef_64 P := by
  simp [mvpolyPolySuppDef_64, support_neg]

private theorem abelian_heights_le_of_mvpoly_poly_lem_14 (P Q : MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_64 (P + Q) ≤ mvpolyPolySuppDef_64 P + mvpolyPolySuppDef_64 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_74 (P + Q) support_add,
    coeff_sum_mem_of_mvpoly_poly_lem_74 P Finset.subset_union_left,
    coeff_sum_mem_of_mvpoly_poly_lem_74 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem sum_le_of_mvpoly_poly_lem_10 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_64 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyPolySuppDef_64 (f i) := by
  classical
  refine Finset.induction_on s (by simp [mvpolyPolySuppDef_64]) ?_
  intro j s hj ih
  rw [Finset.sum_insert hj, Finset.sum_insert hj]
  exact (abelian_heights_le_of_mvpoly_poly_lem_14 _ _).trans (Nat.add_le_add_left ih _)

private theorem mvpoly_poly_supp_eq_zero_lem_20 (s : σ →₀ ℕ) (c : ℤ) : mvpolyPolySuppDef_64 (monomial s c) ≤ c.natAbs := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_74 _ support_monomial_subset]
  simp

private theorem mvpoly_poly_le_lem_178 (m : ℤ) : mvpolyPolySuppDef_64 (C m : MvPolynomial σ ℤ) ≤ m.natAbs := by
  rw [C_apply]; exact mvpoly_poly_supp_eq_zero_lem_20 _ _

private theorem mvpoly_poly_le_lem_36 : mvpolyPolySuppDef_64 (1 : MvPolynomial σ ℤ) ≤ 1 := by
  rw [← C_1]; exact mvpoly_poly_le_lem_178 1

private theorem polynomial_rings_le_of_mvpoly_poly_lem_154 (P Q : MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_64 (P * Q) ≤ mvpolyPolySuppDef_64 P * mvpolyPolySuppDef_64 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  rw [h]
  calc _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
        refine (sum_le_of_mvpoly_poly_lem_10 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        refine (sum_le_of_mvpoly_poly_lem_10 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        exact (mvpoly_poly_supp_eq_zero_lem_20 _ _).trans (Int.natAbs_mul _ _).le
    _ = mvpolyPolySuppDef_64 P * mvpolyPolySuppDef_64 Q := by rw [mvpolyPolySuppDef_64, mvpolyPolySuppDef_64, Finset.sum_mul_sum]

private theorem prod_le_of_mvpoly_poly_lem_10 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_64 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mvpolyPolySuppDef_64 (f i) := by
  classical
  refine Finset.induction_on s (by simpa using mvpoly_poly_le_lem_36) ?_
  intro j s hj ih
  rw [Finset.prod_insert hj, Finset.prod_insert hj]
  exact (polynomial_rings_le_of_mvpoly_poly_lem_154 _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem polynomial_rings_le_of_mvpoly_poly_lem_56 (P : MvPolynomial σ ℤ) (k : ℕ) :
    mvpolyPolySuppDef_64 (P ^ k) ≤ mvpolyPolySuppDef_64 P ^ k := by
  induction k with
  | zero => simpa using mvpoly_poly_le_lem_36
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (polynomial_rings_le_of_mvpoly_poly_lem_154 _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem deg_le_lem_6 (a : σ →₀ ℕ) (i : σ) : a i ≤ a.sum fun _ e => e := by
  have hle : Finsupp.single i (a i) ≤ a := Finsupp.single_le_iff.2 le_rfl
  conv_rhs => rw [← tsub_add_cancel_of_le hle]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  exact Nat.le_add_left _ _

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem mvpoly_poly_inj_le_lem_8 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  tot_deg_iff_of_mvpoly_poly_lem_2.2 ⟨(totalDegree_X i).le,
    (mvpoly_poly_supp_eq_zero_lem_20 (Finsupp.single i 1) 1).trans (by norm_num)⟩

private theorem mvpoly_poly_tot_deg_le_lem_60 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    Bounded2 g (C m : MvPolynomial σ ℤ) :=
  tot_deg_iff_of_mvpoly_poly_lem_2.2 ⟨by rw [totalDegree_C]; exact Nat.zero_le g, (mvpoly_poly_le_lem_178 m).trans hm⟩

private theorem mvpoly_poly_tot_deg_eq_lem_20 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) : Bounded2 g (-P) :=
  tot_deg_iff_of_mvpoly_poly_lem_2.2 ⟨by rw [totalDegree_neg]; exact hP.1, by rw [mvpoly_poly_supp_eq_lem_42]; exact hP.2⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1126 {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g Q) :
    Bounded2 (g + 1) (P + Q) := by
  refine tot_deg_iff_of_mvpoly_poly_lem_2.2 ⟨(totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ g))
    (hQ.1.trans (Nat.le_succ g))), (abelian_heights_le_of_mvpoly_poly_lem_14 P Q).trans ?_⟩
  have h1 := hP.2
  have h2 := hQ.2
  rw [pow_succ]
  change mvpolyPolySuppDef_64 P ≤ 2 ^ g at h1
  change mvpolyPolySuppDef_64 Q ≤ 2 ^ g at h2
  omega

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  tot_deg_iff_of_mvpoly_poly_lem_2.2 ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (polynomial_rings_le_of_mvpoly_poly_lem_154 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) :
    Bounded2 (k * g) (P ^ k) :=
  tot_deg_iff_of_mvpoly_poly_lem_2.2 ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (polynomial_rings_le_of_mvpoly_poly_lem_56 P k).trans
      ((Nat.pow_le_pow_left hP.2 k).trans (by rw [mul_comm k g, pow_mul]))⟩

private theorem deriv_supp_mem_of_mvpoly_poly_lem_4 (P : MvPolynomial σ ℤ) (i : σ) : pderiv i P =
    ∑ a ∈ P.support, monomial (a - Finsupp.single i 1) (P.coeff a * (a i : ℤ)) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  simp only [pderiv_monomial]

private theorem coeff_tot_deg_le_of_mvpoly_poly_lem_20 (P : MvPolynomial σ ℤ) (i : σ) (a : σ →₀ ℕ)
    (ha : a ∈ P.support) :
    (monomial (a - Finsupp.single i 1) (P.coeff a * (a i : ℤ))).totalDegree ≤ P.totalDegree := by
  by_cases hi : a i = 0
  · simp [hi]
  · refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
    have hle : Finsupp.single i 1 ≤ a := Finsupp.single_le_iff.2 (by omega)
    conv_rhs => rw [← tsub_add_cancel_of_le hle]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Nat.le_add_right _ _

private theorem deriv_prop_of_mvpoly_poly_lem_30 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (i : σ) :
    Bounded2 (2 * g) (pderiv i P) := by
  rw [deriv_supp_mem_of_mvpoly_poly_lem_4]
  refine tot_deg_iff_of_mvpoly_poly_lem_2.2 ⟨totalDegree_finsetSum_le fun a ha =>
    (coeff_tot_deg_le_of_mvpoly_poly_lem_20 P i a ha).trans (hP.1.trans (by omega)), ?_⟩
  calc _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs * g := by
        refine (sum_le_of_mvpoly_poly_lem_10 _ _).trans (Finset.sum_le_sum fun a ha =>
          (mvpoly_poly_supp_eq_zero_lem_20 _ _).trans ?_)
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul_left _ ((deg_le_lem_6 a i).trans ((le_totalDegree ha).trans hP.1))
    _ = mvpolyPolySuppDef_64 P * g := by rw [mvpolyPolySuppDef_64, Finset.sum_mul]
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hP.2 Nat.lt_two_pow_self.le
    _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (f : σ → τ) :
    Bounded2 g (rename f P) := by
  refine tot_deg_iff_of_mvpoly_poly_lem_2.2 ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  have h : rename f P = ∑ a ∈ P.support, monomial (Finsupp.mapDomain f a) (P.coeff a) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    simp only [rename_monomial]
  rw [h]
  exact ((sum_le_of_mvpoly_poly_lem_10 _ _).trans
    (Finset.sum_le_sum fun a _ => mvpoly_poly_supp_eq_zero_lem_20 _ _)).trans hP.2

private theorem card_supp_le_of_mvpoly_poly_lem_30 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    P.support.card ≤ 2 ^ g := by
  refine le_trans ?_ hP.2
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun a ha => Int.natAbs_pos.2 (mem_support_iff.1 ha)
private theorem supp_prod_mem_of_mvpoly_poly_lem {g g' : ℕ} (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, Bounded2 g' (f i))
    (a : σ →₀ ℕ) (ha : (∑ i ∈ a.support, a i) ≤ g) :
    Bounded2 (g * g') (∏ i ∈ a.support, f i ^ a i) := by
  refine tot_deg_iff_of_mvpoly_poly_lem_2.2 ⟨(totalDegree_finsetProd _ _).trans ?_, (prod_le_of_mvpoly_poly_lem_10 _ _).trans ?_⟩
  · calc ∑ i ∈ a.support, (f i ^ a i).totalDegree ≤ ∑ i ∈ a.support, a i * g' :=
          Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i).1)
      _ = (∑ i ∈ a.support, a i) * g' := (Finset.sum_mul _ _ _).symm
      _ ≤ g * g' := Nat.mul_le_mul_right _ ha
  · calc ∏ i ∈ a.support, mvpolyPolySuppDef_64 (f i ^ a i) ≤ ∏ i ∈ a.support, 2 ^ (g' * a i) :=
          Finset.prod_le_prod fun i _ => (polynomial_rings_le_of_mvpoly_poly_lem_56 _ _).trans
            ((Nat.pow_le_pow_left (hf i).2 _).trans (by rw [pow_mul]))
      _ = 2 ^ (g' * ∑ i ∈ a.support, a i) := by rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
      _ ≤ 2 ^ (g * g') := Nat.pow_le_pow_right two_pos
          ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_right _ ha))

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_82 {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, Bounded2 g' (f i)) : Bounded2 (g + g * g') (aeval f P) := by
  have h : aeval f P = ∑ a ∈ P.support, C (P.coeff a) * ∏ i ∈ a.support, f i ^ a i := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    simp only [aeval_monomial, Finsupp.prod, algebraMap_eq]
  have h_abs_hyp_36 : ∀ a ∈ P.support, Bounded2 (g * g') (∏ i ∈ a.support, f i ^ a i) := fun a ha =>
    supp_prod_mem_of_mvpoly_poly_lem f hf a ((le_totalDegree ha).trans hP.1)
  rw [h]
  refine tot_deg_iff_of_mvpoly_poly_lem_2.2 ⟨totalDegree_finsetSum_le fun a ha => ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (h_abs_hyp_36 a ha).1.trans (Nat.le_add_left _ _)
  · calc _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs * 2 ^ (g * g') :=
          (sum_le_of_mvpoly_poly_lem_10 _ _).trans (Finset.sum_le_sum fun a ha =>
            (polynomial_rings_le_of_mvpoly_poly_lem_154 _ _).trans (Nat.mul_le_mul (mvpoly_poly_le_lem_178 _) (h_abs_hyp_36 a ha).2))
      _ = mvpolyPolySuppDef_64 P * 2 ^ (g * g') := by rw [mvpolyPolySuppDef_64, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ (g * g') := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + g * g') := (pow_add _ _ _).symm

private theorem sum_prod_mem_of_mvpoly_poly_lem_16 {ι : Type*} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) ∧ Bounded2 (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨tot_deg_iff_of_mvpoly_poly_lem_2.2 ⟨totalDegree_finsetSum_le fun i hi =>
    (hf i hi).1.trans (Nat.le_add_right _ _), ?_⟩, tot_deg_iff_of_mvpoly_poly_lem_2.2 ⟨?_, ?_⟩⟩
  · calc mvpolyPolySuppDef_64 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyPolySuppDef_64 (f i) := sum_le_of_mvpoly_poly_lem_10 _ _
      _ ≤ s.card • 2 ^ g := Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).2
      _ ≤ 2 ^ s.card * 2 ^ g := by
          rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (g + s.card) := by rw [← pow_add, Nat.add_comm]
  · calc (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := totalDegree_finsetProd _ _
      _ ≤ s.card • g := Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).1
      _ = s.card * g := smul_eq_mul _ _
  · calc mvpolyPolySuppDef_64 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mvpolyPolySuppDef_64 (f i) := prod_le_of_mvpoly_poly_lem_10 _ _
      _ ≤ (2 ^ g) ^ s.card := Finset.prod_le_pow_card _ _ _ fun i hi => (hf i hi).2
      _ = 2 ^ (s.card * g) := by rw [← pow_mul, Nat.mul_comm]

private theorem det_card_prop_of_mvpoly_poly_lem_8 {ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ}
    (M : Matrix ι ι (MvPolynomial σ ℤ)) (hM : ∀ i j, Bounded2 g (M i j)) :
    Bounded2 (Fintype.card ι * (g + Fintype.card ι)) M.det := by
  have h_step_hyp_63322 : ∀ e : Equiv.Perm ι,
      ((Equiv.Perm.sign e : ℤ) : MvPolynomial σ ℤ) = C (Equiv.Perm.sign e : ℤ) := fun e => by
    rw [← map_intCast (C : ℤ →+* MvPolynomial σ ℤ), Int.cast_id]
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ e : Equiv.Perm ι, Bounded2 (Fintype.card ι * g) (∏ i, M (e i) i) := fun e => by
    have := (sum_prod_mem_of_mvpoly_poly_lem_16 Finset.univ (fun i => M (e i) i) (fun i _ => hM _ _)).2
    rwa [Finset.card_univ] at this
  rw [Matrix.det_apply']
  refine tot_deg_iff_of_mvpoly_poly_lem_2.2 ⟨totalDegree_finsetSum_le fun e _ => ?_, ?_⟩
  · rw [h_step_hyp_63322]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (mvpoly_poly_tot_deg_le_lem_206 e).1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  · calc _ ≤ ∑ _e : Equiv.Perm ι, 2 ^ (Fintype.card ι * g) :=
          (sum_le_of_mvpoly_poly_lem_10 _ _).trans (Finset.sum_le_sum fun e _ => by
            rw [h_step_hyp_63322]
            refine (polynomial_rings_le_of_mvpoly_poly_lem_154 _ _).trans ?_
            have h1 := mvpoly_poly_le_lem_178 (σ := σ) (Equiv.Perm.sign e : ℤ)
            rw [Int.units_natAbs] at h1
            calc _ ≤ 1 * 2 ^ (Fintype.card ι * g) := Nat.mul_le_mul h1 (mvpoly_poly_tot_deg_le_lem_206 e).2
              _ = _ := Nat.one_mul _)
      _ = (Fintype.card ι).factorial * 2 ^ (Fintype.card ι * g) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]
      _ ≤ 2 ^ (Fintype.card ι * Fintype.card ι) * 2 ^ (Fintype.card ι * g) :=
          Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (by
            rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
      _ = 2 ^ (Fintype.card ι * (g + Fintype.card ι)) := by rw [← pow_add]; congr 1; ring
private theorem coeff_eq_of_mvpoly_poly_lem_292 (R : MvPolynomial (σ ⊕ τ) ℤ) (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    ((sumAlgEquiv ℤ σ τ R).coeff a).coeff b = R.coeff (a.sumElim b) := by
  have h : ((sumAlgEquiv ℤ σ τ R).coeff a).coeff b =
      R.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)) := by
    simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
      AddMonoidAlgebra.curryAddEquiv]
  rw [h, Finsupp.sumFinsuppAddEquivProdFinsupp_symm_apply]

private theorem coeff_prop_of_mvpoly_poly_lem_66 {g : ℕ} {R : MvPolynomial (σ ⊕ τ) ℤ} (hR : Bounded2 g R)
    (a : σ →₀ ℕ) : Bounded2 g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
  have hmem : ∀ b ∈ ((sumAlgEquiv ℤ σ τ R).coeff a).support, a.sumElim b ∈ R.support := fun b hb =>
    mem_support_iff.2 (by rw [← coeff_eq_of_mvpoly_poly_lem_292]; exact mem_support_iff.1 hb)
  refine tot_deg_iff_of_mvpoly_poly_lem_2.2 ⟨?_, ?_⟩
  · unfold totalDegree
    refine Finset.sup_le fun b hb => ?_
    have h1 : (a.sumElim b).sum (fun _ e => e) = (a.sum fun _ e => e) + b.sum fun _ e => e :=
      Finsupp.sum_sumElim _ _ _
    have h2 := le_totalDegree (hmem b hb)
    have h3 := hR.1
    omega
  · calc mvpolyPolySuppDef_64 ((sumAlgEquiv ℤ σ τ R).coeff a)
        = ∑ b ∈ ((sumAlgEquiv ℤ σ τ R).coeff a).support, (R.coeff (a.sumElim b)).natAbs := by
          simp only [mvpolyPolySuppDef_64, coeff_eq_of_mvpoly_poly_lem_292]
      _ ≤ mvpolyPolySuppDef_64 R := sum_le_of_inj_lem (fun b => a.sumElim b)
          (fun b _ b' _ h => Finsupp.ext fun x => by
            simpa using DFunLike.congr_fun h (Sum.inr x)) hmem fun m => (R.coeff m).natAbs
      _ ≤ 2 ^ g := hR.2

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_118 {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : Bounded2 g R) : PolynomialRingsNs1488 g (optionEquivLeft ℤ σ R) := by
  refine ⟨?_, fun k => tot_deg_iff_of_mvpoly_poly_lem_2.2
    ⟨(totalDegree_coeff_optionEquivLeft_le ℤ σ R k).trans hR.1, ?_⟩⟩
  · rw [natDegree_optionEquivLeft]; exact (degreeOf_le_totalDegree R none).trans hR.1
  · calc mvpolyPolySuppDef_64 ((optionEquivLeft ℤ σ R).coeff k)
        = ∑ d ∈ ((optionEquivLeft ℤ σ R).coeff k).support, (R.coeff (d.optionElim k)).natAbs := by
          simp only [mvpolyPolySuppDef_64, optionEquivLeft_coeff_coeff]
      _ ≤ mvpolyPolySuppDef_64 R := sum_le_of_inj_lem (fun d : σ →₀ ℕ => d.optionElim k)
          (fun d _ d' _ h => by simpa [Finsupp.some_optionElim] using congrArg Finsupp.some h)
          (fun d hd => mem_support_iff.2 (by
            rw [← optionEquivLeft_coeff_coeff]; exact mem_support_iff.1 hd))
          fun m => (R.coeff m).natAbs
      _ ≤ 2 ^ g := hR.2

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_44 {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : PolynomialRingsNs1488 g (optionEquivLeft ℤ σ R)) : Bounded2 (2 * g + 1) R := by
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
  refine tot_deg_iff_of_mvpoly_poly_lem_2.2 ⟨?_, ?_⟩
  · unfold totalDegree
    refine Finset.sup_le fun m hm => ?_
    obtain ⟨h1, h2⟩ := hmem m hm
    have h3 := le_totalDegree h2
    have h4 := (hR.2 (m none)).1
    have h5 : m.sum (fun _ e => e) = m none + m.some.sum fun _ e => e :=
      Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl)
    omega
  · have h_step_hyp_26934 : ∀ k, ∑ m ∈ R.support with m none = k, (R.coeff m).natAbs ≤
        mvpolyPolySuppDef_64 ((optionEquivLeft ℤ σ R).coeff k) := by
      intro k
      have hc : ∑ m ∈ R.support with m none = k, (R.coeff m).natAbs =
          ∑ m ∈ R.support with m none = k,
            (((optionEquivLeft ℤ σ R).coeff k).coeff m.some).natAbs :=
        Finset.sum_congr rfl fun m hm => by rw [hcoeff, (Finset.mem_filter.1 hm).2]
      rw [hc]
      refine sum_le_of_inj_lem (fun m : Option σ →₀ ℕ => m.some) ?_ ?_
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
    have hsplit : mvpolyPolySuppDef_64 R =
        ∑ k ∈ Finset.range (g + 1), ∑ m ∈ R.support with m none = k, (R.coeff m).natAbs :=
      (Finset.sum_fiberwise_of_maps_to (s := R.support) (t := Finset.range (g + 1))
        (g := fun m : Option σ →₀ ℕ => m none) (f := fun m => (R.coeff m).natAbs)
        (fun m hm => Finset.mem_range.2 (by have := (hmem m hm).1; omega))).symm
    calc mvpolyPolySuppDef_64 R
        = ∑ k ∈ Finset.range (g + 1), ∑ m ∈ R.support with m none = k, (R.coeff m).natAbs := hsplit
      _ ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g :=
          Finset.sum_le_sum fun k _ => (h_step_hyp_26934 k).trans (hR.2 k).2
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; congr 1; omega

theorem combinatorics_graph_eq_lem_840 : CombinatoricsGraphNs518 := by
  intro σ τ g g' P Q
  refine ⟨fun h hP => witt_subspace_prop_of_mvpoly_poly_lem_190 h hP, tot_deg_iff_of_mvpoly_poly_lem_2.2 ⟨by simp, by simp [mvpolyPolySuppDef_64]⟩,
    fun i => mvpoly_poly_inj_le_lem_8 i, fun m hm => mvpoly_poly_tot_deg_le_lem_60 m hm, fun hP => mvpoly_poly_tot_deg_eq_lem_20 hP,
    fun hP hQ => polynomial_rings_prop_of_mvpoly_poly_lem_1126 hP hQ, fun hP hQ => polynomial_rings_prop_of_mvpoly_poly_lem_300 hP hQ, fun hP k => polynomial_rings_prop_of_mvpoly_poly_lem_318 hP k,
    fun hP i => deriv_prop_of_mvpoly_poly_lem_30 hP i, fun hP f => polynomial_rings_prop_of_mvpoly_poly_lem_1020 hP f, fun hP => card_supp_le_of_mvpoly_poly_lem_30 hP,
    fun hP f hf => combinatorics_graph_prop_of_mvpoly_poly_lem_82 hP f hf, fun s f hf => sum_prod_mem_of_mvpoly_poly_lem_16 s f hf, ?_,
    fun R hR a => coeff_prop_of_mvpoly_poly_lem_66 hR a, fun R hR => combinatorics_graph_prop_of_mvpoly_poly_lem_118 hR,
    fun R hR => combinatorics_graph_prop_of_mvpoly_poly_lem_44 hR⟩
  intro _ _ M hM
  exact det_card_prop_of_mvpoly_poly_lem_8 M hM

end Corollaries.Curves
