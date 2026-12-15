import Proofs.CoreArithmetic.CoreArithmeticNs46CoreArithmeticEq

noncomputable section

open MvPolynomial Arithmetic2.V.EffectiveForm

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46

private def polynomialRingsDef_284 {σ : Type} (m : σ →₀ ℕ) : ℕ := m.sum fun _ e => e

private lemma polynomial_rings_eq_lem_5394 {σ : Type} (a b : σ →₀ ℕ) : polynomialRingsDef_284 (a + b) = polynomialRingsDef_284 a + polynomialRingsDef_284 b :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma mvpoly_poly_eq_lem_1204 {σ : Type} (m : Option σ →₀ ℕ) : polynomialRingsDef_284 m = m none + polynomialRingsDef_284 m.some :=
  Finsupp.sum_option_index m _ (fun _ => rfl) (fun _ _ _ => rfl)

private def mvpolyPolyIdealDef {σ : Type} (c : ℕ) (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ m ∈ P.support, (P.coeff m).natAbs * c ^ polynomialRingsDef_284 m

private lemma coeff_sum_mem_of_mvpoly_poly_lem_36 {σ : Type} (c : ℕ) (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : mvpolyPolyIdealDef c P = ∑ m ∈ S, (P.coeff m).natAbs * c ^ polynomialRingsDef_284 m := by
  unfold mvpolyPolyIdealDef
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm]
  simp

private lemma polynomial_rings_le_of_mvpoly_poly_lem_88 {σ : Type} (c : ℕ) (P Q : MvPolynomial σ ℤ) :
    mvpolyPolyIdealDef c (P + Q) ≤ mvpolyPolyIdealDef c P + mvpolyPolyIdealDef c Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_36 c (P + Q) (support_add (p := P) (q := Q)),
    coeff_sum_mem_of_mvpoly_poly_lem_36 c P Finset.subset_union_left, coeff_sum_mem_of_mvpoly_poly_lem_36 c Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp, ← add_mul]
  exact Nat.mul_le_mul_right _ (Int.natAbs_add_le _ _)

private lemma mvpoly_poly_sum_eq_zero_lem_6 {σ : Type} (c : ℕ) : mvpolyPolyIdealDef c (0 : MvPolynomial σ ℤ) = 0 := by
  simp [mvpolyPolyIdealDef]

private lemma sum_le_of_mvpoly_poly_lem_18 {σ ι : Type} (c : ℕ) (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyPolyIdealDef c (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyPolyIdealDef c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpoly_poly_sum_eq_zero_lem_6]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (polynomial_rings_le_of_mvpoly_poly_lem_88 c _ _).trans (Nat.add_le_add_left ih _)

private lemma polynomial_rings_eq_lem_5400 {σ : Type} (c : ℕ) (m : σ →₀ ℕ) (a : ℤ) :
    mvpolyPolyIdealDef c (monomial m a) = a.natAbs * c ^ polynomialRingsDef_284 m := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_36 c _ support_monomial_subset]
  simp

private lemma polynomial_rings_eq_lem_5906 {σ : Type} (c : ℕ) (P : MvPolynomial σ ℤ) : mvpolyPolyIdealDef c (-P) = mvpolyPolyIdealDef c P := by
  simp [mvpolyPolyIdealDef]

private lemma polynomial_rings_le_of_mvpoly_poly_lem_72 {σ : Type} (c : ℕ) (P Q : MvPolynomial σ ℤ) :
    mvpolyPolyIdealDef c (P * Q) ≤ mvpolyPolyIdealDef c P * mvpolyPolyIdealDef c Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (sum_le_of_mvpoly_poly_lem_18 c _ _).trans ?_
  rw [mvpolyPolyIdealDef, mvpolyPolyIdealDef, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_poly_lem_18 c _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, polynomial_rings_eq_lem_5400, polynomial_rings_eq_lem_5394, Int.natAbs_mul, pow_add]
  exact le_of_eq (by ring)

section Seminorm

variable {R σ : Type} [CommRing R] (γ : σ → R)

private def IsMvpolyPolyAbsExistsPred32 (a : R) : Set ℕ := {n | ∃ P : MvPolynomial σ ℤ, aeval γ P = a ∧ mvpolyPolyIdealDef 2 P ≤ n}

private lemma polynomial_rings_le_of_mvpoly_poly_lem_6 {a : R} {P : MvPolynomial σ ℤ} (h : aeval γ P = a) :
    sInf (IsMvpolyPolyAbsExistsPred32 γ a) ≤ mvpolyPolyIdealDef 2 P :=
  Nat.sInf_le ⟨P, h, le_rfl⟩

private lemma mvpoly_poly_le_lem_18 (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) (a : R) :
    ∃ P : MvPolynomial σ ℤ, aeval γ P = a ∧ mvpolyPolyIdealDef 2 P ≤ sInf (IsMvpolyPolyAbsExistsPred32 γ a) := by
  obtain ⟨P, hP⟩ := hγ a
  exact Nat.sInf_mem (s := IsMvpolyPolyAbsExistsPred32 γ a) ⟨_, P, hP, le_rfl⟩

private lemma polynomial_rings_le_of_mvpoly_poly_lem_132 (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) (a : R) :
    sInf (IsMvpolyPolyAbsExistsPred32 γ (-a)) ≤ sInf (IsMvpolyPolyAbsExistsPred32 γ a) := by
  obtain ⟨P, hP, hw⟩ := mvpoly_poly_le_lem_18 γ hγ a
  refine (polynomial_rings_le_of_mvpoly_poly_lem_6 γ (P := -P) (by rw [map_neg, hP])).trans ?_
  rwa [polynomial_rings_eq_lem_5906]

private def mvpolyPolyDef_648 (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) : RingSeminorm R where
  toFun a := ((sInf (IsMvpolyPolyAbsExistsPred32 γ a) : ℕ) : ℝ)
  map_zero' := by
    have h := polynomial_rings_le_of_mvpoly_poly_lem_6 γ (P := 0) (map_zero _)
    rw [mvpoly_poly_sum_eq_zero_lem_6] at h
    simp [Nat.le_zero.mp h]
  add_le' a b := by
    obtain ⟨P, hP, hwP⟩ := mvpoly_poly_le_lem_18 γ hγ a
    obtain ⟨Q, hQ, h_step_hyp_52394⟩ := mvpoly_poly_le_lem_18 γ hγ b
    have h := polynomial_rings_le_of_mvpoly_poly_lem_6 γ (P := P + Q) (by rw [map_add, hP, hQ])
    exact_mod_cast h.trans ((polynomial_rings_le_of_mvpoly_poly_lem_88 2 P Q).trans (Nat.add_le_add hwP h_step_hyp_52394))
  neg' a := by
    have h := polynomial_rings_le_of_mvpoly_poly_lem_132 γ hγ (-a)
    rw [neg_neg] at h
    exact_mod_cast le_antisymm (polynomial_rings_le_of_mvpoly_poly_lem_132 γ hγ a) h
  mul_le' a b := by
    obtain ⟨P, hP, hwP⟩ := mvpoly_poly_le_lem_18 γ hγ a
    obtain ⟨Q, hQ, h_step_hyp_52394⟩ := mvpoly_poly_le_lem_18 γ hγ b
    have h := polynomial_rings_le_of_mvpoly_poly_lem_6 γ (P := P * Q) (by rw [map_mul, hP, hQ])
    exact_mod_cast h.trans ((polynomial_rings_le_of_mvpoly_poly_lem_72 2 P Q).trans (Nat.mul_le_mul hwP h_step_hyp_52394))

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_52 (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) (a : R) :
    mvpolyPolyDef_648 γ hγ a = ((sInf (IsMvpolyPolyAbsExistsPred32 γ a) : ℕ) : ℝ) := rfl

end Seminorm

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_1048 {σ : Type} {P : MvPolynomial σ ℤ} {s : ℕ} (h : mvpolyPolyIdealDef 2 P ≤ 2 ^ s) :
    Bounded2 s P := by
  refine ⟨Finset.sup_le fun m hm => ?_, ?_⟩
  · have hc : 1 ≤ (P.coeff m).natAbs := Int.natAbs_pos.mpr (mem_support_iff.mp hm)
    have hm' : 2 ^ polynomialRingsDef_284 m ≤ 2 ^ s :=
      calc 2 ^ polynomialRingsDef_284 m ≤ (P.coeff m).natAbs * 2 ^ polynomialRingsDef_284 m := Nat.le_mul_of_pos_left _ hc
        _ ≤ mvpolyPolyIdealDef 2 P := Finset.single_le_sum (f := fun m => (P.coeff m).natAbs * 2 ^ polynomialRingsDef_284 m)
            (fun _ _ => Nat.zero_le _) hm
        _ ≤ 2 ^ s := h
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hm'
  · refine le_trans (Finset.sum_le_sum fun m _ => ?_) h
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

private lemma polynomial_rings_eq_lem_5056 {R σ : Type} [CommRing R] (x : σ → R) (t : R) (m : Option σ →₀ ℕ) :
    (m.prod fun o e => (fun o => o.elim t x) o ^ e) = t ^ m none * m.some.prod fun i e => x i ^ e :=
  Finsupp.prod_option_index m _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

private lemma mvpoly_poly_eq_lem_424 {σ : Type} (N s : ℕ) (P : MvPolynomial (Option σ) ℤ) (hP : Bounded2 s P) :
    ∃ P₀ : MvPolynomial σ ℤ, Bounded2 (s * (N + 1)) P₀ ∧
      ∀ (R : Type) [CommRing R] (x : σ → R) (t : R), N * t = 1 →
        aeval x P₀ = N ^ s * aeval (fun o => o.elim t x) P := by
  have IsPolyCoeffNatDegLePred6 : ∀ m ∈ P.support, polynomialRingsDef_284 m ≤ s := fun m hm => (le_totalDegree hm).trans hP.1
  refine ⟨∑ m ∈ P.support, monomial m.some (P.coeff m * (N : ℤ) ^ (s - m none)), ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    have h := IsPolyCoeffNatDegLePred6 m hm
    rw [mvpoly_poly_eq_lem_1204] at h
    exact (show polynomialRingsDef_284 m.some ≤ s by omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · have hN : (N + 1) ^ s ≤ 2 ^ (N * s) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self) _
    have hw : mvpolyPolyIdealDef 1 (∑ m ∈ P.support, monomial m.some (P.coeff m * (N : ℤ) ^ (s - m none))) ≤
        (N + 1) ^ s * 2 ^ s := by
      refine (sum_le_of_mvpoly_poly_lem_18 1 _ _).trans ?_
      calc ∑ m ∈ P.support, mvpolyPolyIdealDef 1 (monomial m.some (P.coeff m * (N : ℤ) ^ (s - m none)))
          ≤ ∑ m ∈ P.support, (N + 1) ^ s * (P.coeff m).natAbs := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [polynomial_rings_eq_lem_5400, one_pow, mul_one, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
              mul_comm]
            exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.le_succ N) _).trans
              (Nat.pow_le_pow_right (Nat.succ_pos N) (Nat.sub_le _ _)))
        _ = (N + 1) ^ s * ∑ m ∈ P.support, (P.coeff m).natAbs := by rw [Finset.mul_sum]
        _ ≤ (N + 1) ^ s * 2 ^ s := Nat.mul_le_mul_left _ hP.2
    have h1 : ∀ Q : MvPolynomial σ ℤ, ∑ a ∈ Q.support, (Q.coeff a).natAbs = mvpolyPolyIdealDef 1 Q := by
      intro Q; simp [mvpolyPolyIdealDef]
    rw [h1]
    refine hw.trans ((Nat.mul_le_mul_right _ hN).trans (le_of_eq ?_))
    rw [← pow_add]
    ring_nf
  · intro R _ x t h
    conv_rhs => rw [P.as_sum]
    simp only [map_sum, aeval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hk : m none ≤ s := by
      have := IsPolyCoeffNatDegLePred6 m hm
      rw [mvpoly_poly_eq_lem_1204] at this
      omega
    have key : (N : R) ^ s * t ^ m none = (N : R) ^ (s - m none) := by
      have hs : (N : R) ^ s = (N : R) ^ (s - m none) * (N : R) ^ m none := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      rw [hs, mul_assoc, ← mul_pow, h, one_pow, mul_one]
    rw [polynomial_rings_eq_lem_5056]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    linear_combination (-((P.coeff m : R) * m.some.prod fun i e => x i ^ e)) * key

theorem polynomial_rings_eq_lem_3202 : MvpolyPolySurjStruct4 := by
  refine ⟨fun R σ _ γ hγ => ⟨mvpolyPolyDef_648 γ hγ, ?_, fun i => ?_, fun a s ha => ?_⟩,
    fun σ N s P hP => mvpoly_poly_eq_lem_424 N s P hP⟩
  · rw [polynomial_rings_eq_of_mvpoly_poly_lem_52]
    have h := polynomial_rings_le_of_mvpoly_poly_lem_6 γ (P := 1) (map_one _)
    have h1 : mvpolyPolyIdealDef 2 (1 : MvPolynomial σ ℤ) = 1 := by
      rw [← C_1, C_apply, polynomial_rings_eq_lem_5400]
      simp [polynomialRingsDef_284]
    rw [h1] at h
    exact_mod_cast h
  · rw [polynomial_rings_eq_of_mvpoly_poly_lem_52]
    have h := polynomial_rings_le_of_mvpoly_poly_lem_6 γ (P := X i) (aeval_X γ i)
    have h2 : mvpolyPolyIdealDef 2 (X i : MvPolynomial σ ℤ) = 2 := by
      rw [X, polynomial_rings_eq_lem_5400]
      simp [polynomialRingsDef_284]
    rw [h2] at h
    exact_mod_cast h
  · rw [polynomial_rings_eq_of_mvpoly_poly_lem_52] at ha
    obtain ⟨P, hP, hw⟩ := mvpoly_poly_le_lem_18 γ hγ a
    have ha' : sInf (IsMvpolyPolyAbsExistsPred32 γ a) ≤ 2 ^ s := by exact_mod_cast ha
    refine ⟨P, ?_, hP⟩
    have hb := polynomial_rings_prop_of_mvpoly_poly_lem_1048 (hw.trans ha')
    exact ⟨hb.1.trans (Nat.le_succ s), hb.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s))⟩

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46
