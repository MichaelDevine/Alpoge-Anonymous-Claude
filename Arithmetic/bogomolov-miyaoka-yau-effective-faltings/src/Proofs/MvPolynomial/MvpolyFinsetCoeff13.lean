import Proofs.General.AuxLemmas707

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93

private def sumDef_55 {σ : Type} (m : σ →₀ ℕ) : ℕ := m.sum fun _ e => e

private lemma aux_eq_lem_12049 {σ : Type} (a b : σ →₀ ℕ) : sumDef_55 (a + b) = sumDef_55 a + sumDef_55 b :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma eq_of_option_lem_33 {σ : Type} (m : Option σ →₀ ℕ) : sumDef_55 m = m none + sumDef_55 m.some :=
  Finsupp.sum_option_index m _ (fun _ => rfl) (fun _ _ _ => rfl)

private def aux_sym_257 {σ : Type} (c : ℕ) (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ m ∈ P.support, (P.coeff m).natAbs * c ^ sumDef_55 m

private lemma coeff_sum_eq_of_mvpoly_lem_42 {σ : Type} (c : ℕ) (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : aux_sym_257 c P = ∑ m ∈ S, (P.coeff m).natAbs * c ^ sumDef_55 m := by
  unfold aux_sym_257
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm]
  simp

private lemma le_of_mvpoly_lem_96 {σ : Type} (c : ℕ) (P Q : MvPolynomial σ ℤ) :
    aux_sym_257 c (P + Q) ≤ aux_sym_257 c P + aux_sym_257 c Q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_42 c (P + Q) (support_add (p := P) (q := Q)),
    coeff_sum_eq_of_mvpoly_lem_42 c P Finset.subset_union_left, coeff_sum_eq_of_mvpoly_lem_42 c Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp, ← add_mul]
  exact Nat.mul_le_mul_right _ (Int.natAbs_add_le _ _)

private lemma mvpoly_eq_zero_lem_27 {σ : Type} (c : ℕ) : aux_sym_257 c (0 : MvPolynomial σ ℤ) = 0 := by
  simp [aux_sym_257]

private lemma sum_le_of_mvpoly_finset_lem_4 {σ ι : Type} (c : ℕ) (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    aux_sym_257 c (∑ i ∈ s, f i) ≤ ∑ i ∈ s, aux_sym_257 c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpoly_eq_zero_lem_27]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (le_of_mvpoly_lem_96 c _ _).trans (Nat.add_le_add_left ih _)

private lemma aux_eq_lem_12067 {σ : Type} (c : ℕ) (m : σ →₀ ℕ) (a : ℤ) :
    aux_sym_257 c (monomial m a) = a.natAbs * c ^ sumDef_55 m := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_42 c _ support_monomial_subset]
  simp

private lemma aux_eq_lem_13123 {σ : Type} (c : ℕ) (P : MvPolynomial σ ℤ) : aux_sym_257 c (-P) = aux_sym_257 c P := by
  simp [aux_sym_257]

private lemma le_of_mvpoly_lem_78 {σ : Type} (c : ℕ) (P Q : MvPolynomial σ ℤ) :
    aux_sym_257 c (P * Q) ≤ aux_sym_257 c P * aux_sym_257 c Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (sum_le_of_mvpoly_finset_lem_4 c _ _).trans ?_
  rw [aux_sym_257, aux_sym_257, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_finset_lem_4 c _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, aux_eq_lem_12067, aux_eq_lem_12049, Int.natAbs_mul, pow_add]
  exact le_of_eq (by ring)

section Seminorm

variable {R σ : Type} [CommRing R] (γ : σ → R)

private def mvpolyAevalDef_42 (a : R) : Set ℕ := {n | ∃ P : MvPolynomial σ ℤ, aeval γ P = a ∧ aux_sym_257 2 P ≤ n}

private lemma le_of_mvpoly_aeval_lem {a : R} {P : MvPolynomial σ ℤ} (h : aeval γ P = a) :
    sInf (mvpolyAevalDef_42 γ a) ≤ aux_sym_257 2 P :=
  Nat.sInf_le ⟨P, h, le_rfl⟩

private lemma mvpoly_aeval_le_lem_4 (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) (a : R) :
    ∃ P : MvPolynomial σ ℤ, aeval γ P = a ∧ aux_sym_257 2 P ≤ sInf (mvpolyAevalDef_42 γ a) := by
  obtain ⟨P, hP⟩ := hγ a
  exact Nat.sInf_mem (s := mvpolyAevalDef_42 γ a) ⟨_, P, hP, le_rfl⟩

private lemma le_of_mvpoly_aeval_lem_6 (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) (a : R) :
    sInf (mvpolyAevalDef_42 γ (-a)) ≤ sInf (mvpolyAevalDef_42 γ a) := by
  obtain ⟨P, hP, hw⟩ := mvpoly_aeval_le_lem_4 γ hγ a
  refine (le_of_mvpoly_aeval_lem γ (P := -P) (by rw [map_neg, hP])).trans ?_
  rwa [aux_eq_lem_13123]

private def mvpolyAevalDef_46 (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) : RingSeminorm R where
  toFun a := ((sInf (mvpolyAevalDef_42 γ a) : ℕ) : ℝ)
  map_zero' := by
    have h := le_of_mvpoly_aeval_lem γ (P := 0) (map_zero _)
    rw [mvpoly_eq_zero_lem_27] at h
    simp [Nat.le_zero.mp h]
  add_le' a b := by
    obtain ⟨P, hP, hwP⟩ := mvpoly_aeval_le_lem_4 γ hγ a
    obtain ⟨Q, hQ, h_step_46369⟩ := mvpoly_aeval_le_lem_4 γ hγ b
    have h := le_of_mvpoly_aeval_lem γ (P := P + Q) (by rw [map_add, hP, hQ])
    exact_mod_cast h.trans ((le_of_mvpoly_lem_96 2 P Q).trans (Nat.add_le_add hwP h_step_46369))
  neg' a := by
    have h := le_of_mvpoly_aeval_lem_6 γ hγ (-a)
    rw [neg_neg] at h
    exact_mod_cast le_antisymm (le_of_mvpoly_aeval_lem_6 γ hγ a) h
  mul_le' a b := by
    obtain ⟨P, hP, hwP⟩ := mvpoly_aeval_le_lem_4 γ hγ a
    obtain ⟨Q, hQ, h_step_46369⟩ := mvpoly_aeval_le_lem_4 γ hγ b
    have h := le_of_mvpoly_aeval_lem γ (P := P * Q) (by rw [map_mul, hP, hQ])
    exact_mod_cast h.trans ((le_of_mvpoly_lem_78 2 P Q).trans (Nat.mul_le_mul hwP h_step_46369))

private lemma eq_of_mvpoly_aeval_lem (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) (a : R) :
    mvpolyAevalDef_46 γ hγ a = ((sInf (mvpolyAevalDef_42 γ a) : ℕ) : ℝ) := rfl

end Seminorm

private lemma of_mvpoly_lem_420 {σ : Type} {P : MvPolynomial σ ℤ} {s : ℕ} (h : aux_sym_257 2 P ≤ 2 ^ s) :
    aux_sym_388 s P := by
  refine ⟨Finset.sup_le fun m hm => ?_, ?_⟩
  · have hc : 1 ≤ (P.coeff m).natAbs := Int.natAbs_pos.mpr (mem_support_iff.mp hm)
    have hm' : 2 ^ sumDef_55 m ≤ 2 ^ s :=
      calc 2 ^ sumDef_55 m ≤ (P.coeff m).natAbs * 2 ^ sumDef_55 m := Nat.le_mul_of_pos_left _ hc
        _ ≤ aux_sym_257 2 P := Finset.single_le_sum (f := fun m => (P.coeff m).natAbs * 2 ^ sumDef_55 m)
            (fun _ _ => Nat.zero_le _) hm
        _ ≤ 2 ^ s := h
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hm'
  · refine le_trans (Finset.sum_le_sum fun m _ => ?_) h
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

private lemma prod_eq_of_option_lem_6 {R σ : Type} [CommRing R] (x : σ → R) (t : R) (m : Option σ →₀ ℕ) :
    (m.prod fun o e => (fun o => o.elim t x) o ^ e) = t ^ m none * m.some.prod fun i e => x i ^ e :=
  Finsupp.prod_option_index m _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

private lemma mvpoly_aeval_eq_of_option_lem_2 {σ : Type} (N s : ℕ) (P : MvPolynomial (Option σ) ℤ) (hP : aux_sym_388 s P) :
    ∃ P₀ : MvPolynomial σ ℤ, aux_sym_388 (s * (N + 1)) P₀ ∧
      ∀ (R : Type) [CommRing R] (x : σ → R) (t : R), N * t = 1 →
        aeval x P₀ = N ^ s * aeval (fun o => o.elim t x) P := by
  have aux_sym_8921 : ∀ m ∈ P.support, sumDef_55 m ≤ s := fun m hm => (le_totalDegree hm).trans hP.1
  refine ⟨∑ m ∈ P.support, monomial m.some (P.coeff m * (N : ℤ) ^ (s - m none)), ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    have h := aux_sym_8921 m hm
    rw [eq_of_option_lem_33] at h
    exact (show sumDef_55 m.some ≤ s by omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · have hN : (N + 1) ^ s ≤ 2 ^ (N * s) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self) _
    have hw : aux_sym_257 1 (∑ m ∈ P.support, monomial m.some (P.coeff m * (N : ℤ) ^ (s - m none))) ≤
        (N + 1) ^ s * 2 ^ s := by
      refine (sum_le_of_mvpoly_finset_lem_4 1 _ _).trans ?_
      calc ∑ m ∈ P.support, aux_sym_257 1 (monomial m.some (P.coeff m * (N : ℤ) ^ (s - m none)))
          ≤ ∑ m ∈ P.support, (N + 1) ^ s * (P.coeff m).natAbs := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [aux_eq_lem_12067, one_pow, mul_one, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
              mul_comm]
            exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.le_succ N) _).trans
              (Nat.pow_le_pow_right (Nat.succ_pos N) (Nat.sub_le _ _)))
        _ = (N + 1) ^ s * ∑ m ∈ P.support, (P.coeff m).natAbs := by rw [Finset.mul_sum]
        _ ≤ (N + 1) ^ s * 2 ^ s := Nat.mul_le_mul_left _ hP.2
    have h1 : ∀ Q : MvPolynomial σ ℤ, ∑ a ∈ Q.support, (Q.coeff a).natAbs = aux_sym_257 1 Q := by
      intro Q; simp [aux_sym_257]
    rw [h1]
    refine hw.trans ((Nat.mul_le_mul_right _ hN).trans (le_of_eq ?_))
    rw [← pow_add]
    ring_nf
  · intro R _ x t h
    conv_rhs => rw [P.as_sum]
    simp only [map_sum, aeval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hk : m none ≤ s := by
      have := aux_sym_8921 m hm
      rw [eq_of_option_lem_33] at this
      omega
    have key : (N : R) ^ s * t ^ m none = (N : R) ^ (s - m none) := by
      have hs : (N : R) ^ s = (N : R) ^ (s - m none) * (N : R) ^ m none := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      rw [hs, mul_assoc, ← mul_pow, h, one_pow, mul_one]
    rw [prod_eq_of_option_lem_6]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    linear_combination (-((P.coeff m : R) * m.some.prod fun i e => x i ^ e)) * key

theorem aux_lem_14428 : mvpolyOptionAevalDef_18 := by
  refine ⟨fun R σ _ γ hγ => ⟨mvpolyAevalDef_46 γ hγ, ?_, fun i => ?_, fun a s ha => ?_⟩,
    fun σ N s P hP => mvpoly_aeval_eq_of_option_lem_2 N s P hP⟩
  · rw [eq_of_mvpoly_aeval_lem]
    have h := le_of_mvpoly_aeval_lem γ (P := 1) (map_one _)
    have h1 : aux_sym_257 2 (1 : MvPolynomial σ ℤ) = 1 := by
      rw [← C_1, C_apply, aux_eq_lem_12067]
      simp [sumDef_55]
    rw [h1] at h
    exact_mod_cast h
  · rw [eq_of_mvpoly_aeval_lem]
    have h := le_of_mvpoly_aeval_lem γ (P := X i) (aeval_X γ i)
    have h2 : aux_sym_257 2 (X i : MvPolynomial σ ℤ) = 2 := by
      rw [X, aux_eq_lem_12067]
      simp [sumDef_55]
    rw [h2] at h
    exact_mod_cast h
  · rw [eq_of_mvpoly_aeval_lem] at ha
    obtain ⟨P, hP, hw⟩ := mvpoly_aeval_le_lem_4 γ hγ a
    have ha' : sInf (mvpolyAevalDef_42 γ a) ≤ 2 ^ s := by exact_mod_cast ha
    refine ⟨P, ?_, hP⟩
    have hb := of_mvpoly_lem_420 (hw.trans ha')
    exact ⟨hb.1.trans (Nat.le_succ s), hb.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s))⟩

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93
