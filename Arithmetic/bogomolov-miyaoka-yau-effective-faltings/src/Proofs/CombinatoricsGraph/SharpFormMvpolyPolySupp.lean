module
public import Proofs.PolynomialRings.SharpFormCoreArithmeticNs88

@[expose] public section

namespace Arithmetic2.V.SharpForm

open Arithmetic2.V.EffectiveForm

private def IsMvpolyPolySuppLePred22 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private lemma coeff_sum_mem_of_mvpoly_poly_lem_58 {σ : Type} (P : MvPolynomial σ ℤ) {T : Finset (σ →₀ ℕ)}
    (hT : P.support ⊆ T) : IsMvpolyPolySuppLePred22 P = ∑ a ∈ T, (P.coeff a).natAbs := by
  unfold IsMvpolyPolySuppLePred22
  refine Finset.sum_subset hT fun a _ ha => ?_
  rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]

private lemma combinatorics_graph_le_of_mvpoly_poly_lem_58 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (P + Q) ≤ IsMvpolyPolySuppLePred22 P + IsMvpolyPolySuppLePred22 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_58 (P + Q) MvPolynomial.support_add,
    coeff_sum_mem_of_mvpoly_poly_lem_58 P Finset.subset_union_left, coeff_sum_mem_of_mvpoly_poly_lem_58 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private lemma sum_le_of_mvpoly_poly_lem_24 {σ ι : Type} (T : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (∑ i ∈ T, f i) ≤ ∑ i ∈ T, IsMvpolyPolySuppLePred22 (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [IsMvpolyPolySuppLePred22]
  | insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (combinatorics_graph_le_of_mvpoly_poly_lem_58 _ _).trans (Nat.add_le_add_left ih _)

private lemma mvpoly_poly_supp_le_lem_102 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    IsMvpolyPolySuppLePred22 (MvPolynomial.monomial m c) ≤ c.natAbs := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_58 _ MvPolynomial.support_monomial_subset]
  simp

private lemma combinatorics_graph_le_of_mvpoly_poly_lem_24 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (P * Q) ≤ IsMvpolyPolySuppLePred22 P * IsMvpolyPolySuppLePred22 Q := by
  classical
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  rw [h]
  refine (sum_le_of_mvpoly_poly_lem_24 _ _).trans ?_
  rw [IsMvpolyPolySuppLePred22, IsMvpolyPolySuppLePred22, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_poly_lem_24 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  exact (mvpoly_poly_supp_le_lem_102 _ _).trans (Int.natAbs_mul _ _).le

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_300 {σ : Type} {b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 b P)
    (hQ : Bounded2 b Q) : Bounded2 (2 * b) (P * Q) := by
  obtain ⟨hP1, hP2⟩ := hP
  obtain ⟨h_step_hyp_9322, h_le_hyp_5894⟩ := hQ
  refine ⟨(MvPolynomial.totalDegree_mul P Q).trans (by omega), ?_⟩
  have h := combinatorics_graph_le_of_mvpoly_poly_lem_24 P Q
  unfold IsMvpolyPolySuppLePred22 at h
  calc _ ≤ _ := h
    _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul hP2 h_le_hyp_5894
    _ = 2 ^ (2 * b) := by rw [← pow_add, two_mul]

private lemma mvpoly_poly_prop_lem_102 {γ : Type} {g : ℕ} {s : MvPolynomial (Option γ) ℤ}
    (hs : Bounded2 g s) : PolynomialRingsNs1488 g (MvPolynomial.optionEquivLeft ℤ γ s) := by
  classical
  obtain ⟨IsPolyCoeffNatDegLePred6, hnorm⟩ := hs
  refine ⟨?_, fun k => ⟨?_, ?_⟩⟩
  · rw [MvPolynomial.natDegree_optionEquivLeft]
    exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans IsPolyCoeffNatDegLePred6
  · exact (MvPolynomial.totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans IsPolyCoeffNatDegLePred6
  · refine le_trans ?_ hnorm
    set G := (MvPolynomial.optionEquivLeft ℤ γ s).coeff k with hG
    calc ∑ d ∈ G.support, (G.coeff d).natAbs
        = ∑ d ∈ G.support, (s.coeff (d.optionElim k)).natAbs := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [hG, MvPolynomial.optionEquivLeft_coeff_coeff]
      _ = ∑ a ∈ G.support.image fun d => d.optionElim k, (s.coeff a).natAbs := by
          rw [Finset.sum_image]
          intro d _ d' _ h
          ext i
          simpa using congrArg (fun e => e (some i)) h
      _ ≤ _ := Finset.sum_le_sum_of_subset (by
          intro a ha
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
          rw [hG, MvPolynomial.mem_support_iff, MvPolynomial.optionEquivLeft_coeff_coeff] at hd
          exact MvPolynomial.mem_support_iff.mpr hd)

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_614 {γ : Type} {b : ℕ} {s s' : MvPolynomial (Option γ) ℤ}
    (hs : Bounded2 b s) (hs' : Bounded2 b s') :
    PolynomialRingsNs1488 (2 * b)
      (MvPolynomial.optionEquivLeft ℤ γ s * MvPolynomial.optionEquivLeft ℤ γ s') := by
  rw [← map_mul]
  exact mvpoly_poly_prop_lem_102 (polynomial_rings_prop_of_mvpoly_poly_lem_300 hs hs')

private lemma matrix_linear_eq_lem_4510 {γ : Type} (s : MvPolynomial (Option γ) ℤ) (j : ℕ)
    (α : Option γ →₀ ℕ) :
    ((MvPolynomial.optionEquivLeft ℤ γ).symm
        (Polynomial.hasseDeriv j (MvPolynomial.optionEquivLeft ℤ γ s))).coeff α =
      ((α none + j).choose j : ℤ) * s.coeff (α + Finsupp.single none j) := by
  rw [← MvPolynomial.optionEquivLeft_coeff_some_coeff_none, AlgEquiv.apply_symm_apply,
    Polynomial.hasseDeriv_coeff]
  have h : α.some.optionElim (α none + j) = α + Finsupp.single none j := by
    ext o
    cases o <;> simp
  rw [← h, ← MvPolynomial.optionEquivLeft_coeff_coeff, ← map_natCast (MvPolynomial.C (σ := γ)),
    MvPolynomial.coeff_C_mul]

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_1084 {γ : Type} {b : ℕ} {s : MvPolynomial (Option γ) ℤ} (hs : Bounded2 b s)
    (j : ℕ) : Bounded2 (2 * b) ((MvPolynomial.optionEquivLeft ℤ γ).symm
      (Polynomial.hasseDeriv j (MvPolynomial.optionEquivLeft ℤ γ s))) := by
  classical
  set P := (MvPolynomial.optionEquivLeft ℤ γ).symm
    (Polynomial.hasseDeriv j (MvPolynomial.optionEquivLeft ℤ γ s)) with hP
  obtain ⟨IsPolyCoeffNatDegLePred6, hnorm⟩ := hs
  have hmem : ∀ α ∈ P.support, α + Finsupp.single none j ∈ s.support := by
    intro α hα
    rw [MvPolynomial.mem_support_iff, hP, matrix_linear_eq_lem_4510] at hα
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hα)
  have hsum : ∀ α : Option γ →₀ ℕ,
      (α + Finsupp.single none j).sum (fun _ e => e) = (α.sum fun _ e => e) + j := by
    intro α
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  refine ⟨?_, ?_⟩
  · refine Finset.sup_le fun α hα => ?_
    have h := MvPolynomial.le_totalDegree (hmem α hα)
    rw [hsum] at h
    omega
  · have hch : ∀ α ∈ P.support, (α none + j).choose j ≤ 2 ^ b := by
      intro α hα
      have h1 := MvPolynomial.monomial_le_degreeOf none (hmem α hα)
      have h2 := MvPolynomial.degreeOf_le_totalDegree s none
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h1
      exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos (by omega))
    calc ∑ α ∈ P.support, (P.coeff α).natAbs
        = ∑ α ∈ P.support,
            (α none + j).choose j * (s.coeff (α + Finsupp.single none j)).natAbs := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [hP, matrix_linear_eq_lem_4510, Int.natAbs_mul]
          simp
      _ ≤ ∑ α ∈ P.support, 2 ^ b * (s.coeff (α + Finsupp.single none j)).natAbs :=
          Finset.sum_le_sum fun α hα => Nat.mul_le_mul_right _ (hch α hα)
      _ = 2 ^ b * ∑ a ∈ P.support.image (· + Finsupp.single none j), (s.coeff a).natAbs := by
          rw [← Finset.mul_sum, Finset.sum_image fun _ _ _ _ h => add_right_cancel h]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_left _ ((Finset.sum_le_sum_of_subset (by
          intro a ha
          obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp ha
          exact hmem α hα)).trans hnorm)
      _ = 2 ^ (2 * b) := by rw [← pow_add, two_mul]

private lemma mvpoly_poly_eq_lem_18 {Ω γ : Type} [Field Ω] (y : Option γ → Ω)
    (P : MvPolynomial (Option γ) ℤ) :
    MvPolynomial.aeval y P = ((MvPolynomial.optionEquivLeft ℤ γ P).map
      (MvPolynomial.aeval (y ∘ some)).toRingHom).eval (y none) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private lemma mvpoly_poly_eq_zero_lem_60 {Ω γ : Type} [Field Ω] [CharZero Ω]
    (v : Derivation ℚ Ω Ω) (z : γ → Ω) (hz : ∀ k, v (z k) = 0) (r : MvPolynomial γ ℤ) :
    v (MvPolynomial.aeval z r) = 0 := by
  induction r using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, hz, smul_zero, smul_zero, add_zero]

private lemma poly_coeff_nat_deg_ne_zero_lem_10 {Ω : Type} [Field Ω] [CharZero Ω] (v : Derivation ℚ Ω Ω) :
    ∀ (n : ℕ) (p : Polynomial Ω), p.natDegree ≤ n → p ≠ 0 → (∀ k, v (p.coeff k) = 0) →
      ∀ a, p.eval a = 0 → v a = 0 := by
  intro n
  induction n with
  | zero =>
    intro p hp hp0 _ a ha
    rw [Polynomial.eq_C_of_natDegree_le_zero hp, Polynomial.eval_C] at ha
    rw [Polynomial.eq_C_of_natDegree_le_zero hp, ha, map_zero] at hp0
    exact absurd rfl hp0
  | succ n ih =>
    intro p hp hp0 core_arithmetic_eq_lem_15176 a ha
    have key : v (p.eval a) = (Polynomial.derivative p).eval a * v a := by
      rw [Polynomial.eval_eq_sum, Polynomial.derivative_eval, Polynomial.sum_def,
        Polynomial.sum_def, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Derivation.leibniz, Derivation.leibniz_pow, core_arithmetic_eq_lem_15176 k, smul_zero, add_zero]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
    rw [ha, map_zero] at key
    by_cases hd : (Polynomial.derivative p).eval a = 0
    · have core_arithmetic_exists_lem_828 : Polynomial.derivative p ≠ 0 := by
        intro h
        have h0 := Polynomial.derivative_eq_zero.mp h
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval_C] at ha
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, ha, map_zero] at hp0
        exact hp0 rfl
      refine ih _ ?_ core_arithmetic_exists_lem_828 (fun k => ?_) a hd
      · exact (Polynomial.natDegree_derivative_le p).trans (by omega)
      · rw [Polynomial.coeff_derivative, Derivation.leibniz, core_arithmetic_eq_lem_15176, smul_zero, add_zero]
        simp
    · exact (mul_eq_zero.mp key.symm).resolve_left hd

private lemma combinatorics_graph_iff_lem_512 {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω}
    {n : ℕ} (𝒲 : CoreArithmeticNs88 O n) (D v : Derivation ℚ Ω Ω) (c z : Ω) (hz : v z = 0) :
    𝒲.MatrixLinearExpansionNs (D + c • v) z ↔ 𝒲.MatrixLinearExpansionNs D z := by
  simp only [CoreArithmeticNs88.MatrixLinearExpansionNs, Derivation.add_apply, Derivation.smul_apply, hz, smul_zero, add_zero]

private lemma combinatorics_graph_prop_lem_270 {Ω : Type} [CommMonoid Ω] (CoreArithmeticInjNs2 : Ω → Prop)
    (hmul : ∀ y y', CoreArithmeticInjNs2 y → CoreArithmeticInjNs2 y' → CoreArithmeticInjNs2 (y * y')) (x : Ω) (f : Ω → Ω) (m : Multiset Ω)
    (hx : CoreArithmeticInjNs2 x) (hm : ∀ a ∈ m, CoreArithmeticInjNs2 (f a)) : CoreArithmeticInjNs2 (x * (m.map f).prod) := by
  induction m using Multiset.induction_on with
  | empty => simpa using hx
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm]
    exact hmul _ _ (hm a (by simp)) (ih fun b hb => hm b (by simp [hb]))

private lemma combinatorics_graph_prop_of_mvpoly_poly_lem_52 {Ω γ : Type} [Field Ω] {O : ValuationSubring Ω} {N : ℕ}
    (𝒲 : CoreArithmeticNs88 O N) (y : Option γ → Ω) {b : ℕ} (s : MvPolynomial (Option γ) ℤ)
    (hs : Bounded2 b s) (h_le_hyp_5800 : b ≤ N)
    (matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ (g : Polynomial Ω) (x : Ω), g ≠ 0 → g.natDegree ≤ N →
      (∀ k, g.coeff k = 0 ∨ g.coeff k ∈ 𝒲.H) → g.eval x = 0 → x = 0 ∨ x ∈ 𝒲.H)
    (hH : ∀ P, Bounded2 (2 * b) P → MvPolynomial.aeval y P = 0 ∨ MvPolynomial.aeval y P ∈ 𝒲.H)
    (hs0 : MvPolynomial.aeval y s ≠ 0) (a : Ω)
    (ha : ((MvPolynomial.optionEquivLeft ℤ γ s).map
      (MvPolynomial.aeval (y ∘ some)).toRingHom).eval a = 0) :
    y none - a ∈ 𝒲.H := by
  have zmodDef_48 := mvpoly_poly_eq_lem_18 y s
  have coeff_ne_zero_of_val_lem : (MvPolynomial.optionEquivLeft ℤ γ s).map
      (MvPolynomial.aeval (y ∘ some)).toRingHom ≠ 0 := by
    intro h
    rw [h, Polynomial.eval_zero] at zmodDef_48
    exact hs0 zmodDef_48
  have hcoeff : ∀ k, (Polynomial.taylor (y none) ((MvPolynomial.optionEquivLeft ℤ γ s).map
      (MvPolynomial.aeval (y ∘ some)).toRingHom)).coeff k = MvPolynomial.aeval y
        ((MvPolynomial.optionEquivLeft ℤ γ).symm
          (Polynomial.hasseDeriv k (MvPolynomial.optionEquivLeft ℤ γ s))) := by
    intro k
    rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_map, mvpoly_poly_eq_lem_18 y,
      AlgEquiv.apply_symm_apply]
  rcases matrix_linear_eq_of_mvpoly_poly_lem_444 (Polynomial.taylor (y none) ((MvPolynomial.optionEquivLeft ℤ γ s).map
      (MvPolynomial.aeval (y ∘ some)).toRingHom)) (a - y none)
      (by rwa [Ne, Polynomial.taylor_eq_zero])
      (by
        rw [Polynomial.natDegree_taylor]
        exact Polynomial.natDegree_map_le.trans ((mvpoly_poly_prop_lem_102 hs).1.trans h_le_hyp_5800))
      (fun k => by
        rw [hcoeff]
        exact hH _ (polynomial_rings_prop_of_mvpoly_poly_lem_1084 hs k))
      (by rw [Polynomial.taylor_eval, sub_add_cancel, ha]) with h | h
  · rw [sub_eq_zero] at h
    rw [h] at ha
    exact absurd (zmodDef_48.trans ha) hs0
  · have hm1 : (-1 : Ω) ∈ 𝒲.H := (𝒲.unit (-1) (by simp)).1
    have h' := (𝒲.mul _ hm1 _ h).1
    rwa [neg_one_mul, neg_sub] at h'

theorem combinatorics_graph_eq_lem_1636 : IsPolynomialRingsEqPred1452 := by
  intro h_ne_zero_hyp_354 hRS Ω γ _ _ _ y v b S hb hvt hvy hS
  classical
  have h_step_hyp_18170 := fun p (hp : p ∈ S ×ˢ S) => hRS Ω γ (y ∘ some) (2 * b)
    (MvPolynomial.optionEquivLeft ℤ γ p.1 * MvPolynomial.optionEquivLeft ℤ γ p.2) (by omega)
    (polynomial_rings_prop_of_mvpoly_poly_lem_614 (hS _ (Finset.mem_product.mp hp).1) (hS _ (Finset.mem_product.mp hp).2))
  choose! T hTcard h_step_hyp_16254 h_step_hyp_30502 using h_step_hyp_18170
  refine ⟨(S ×ˢ S).biUnion T, ?_, ?_, ?_⟩
  · calc ((S ×ˢ S).biUnion T).card ≤ ∑ p ∈ S ×ˢ S, (T p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ S ×ˢ S, (2 * b + 1) ^ 19 :=
          Finset.sum_le_sum fun p hp => hTcard p hp
      _ = S.card ^ 2 * (2 * b + 1) ^ 19 := by
          rw [Finset.sum_const, Finset.card_product, smul_eq_mul, sq]
  · intro s hs
    obtain ⟨p, hp, mvpoly_poly_submodule_exists_lem_6⟩ := Finset.mem_biUnion.mp hs
    exact h_step_hyp_16254 p hp s mvpoly_poly_submodule_exists_lem_6
  · intro O N 𝒲 D hN hH hS'
    have h_step_hyp_47996 := fun p (hp : p ∈ S ×ˢ S) => h_step_hyp_30502 p hp O N 𝒲 D hN
      fun s hs => hS' s (Finset.mem_biUnion.mpr ⟨p, hp, hs⟩)
    obtain ⟨-, h_step_hyp_53498, -, matrix_linear_eq_of_mvpoly_poly_lem_444⟩ := h_ne_zero_hyp_354 Ω O N 𝒲 D
    have h_step_hyp_14332 : ∀ r : MvPolynomial γ ℤ, v ((MvPolynomial.aeval (y ∘ some)).toRingHom r) = 0 :=
      fun r => mvpoly_poly_eq_zero_lem_60 v (y ∘ some) (fun k => hvy k) r
    have coeff_ne_zero_of_val_lem : ∀ s, MvPolynomial.aeval y s ≠ 0 → (MvPolynomial.optionEquivLeft ℤ γ s).map
        (MvPolynomial.aeval (y ∘ some)).toRingHom ≠ 0 := fun s hs0 h =>
      hs0 (by rw [mvpoly_poly_eq_lem_18 y, h, Polynomial.eval_zero])
    have h_mvpoly_poly_ne_zero_hyp_26 : ∀ s, MvPolynomial.aeval y s ≠ 0 → ∀ a, ((MvPolynomial.optionEquivLeft ℤ γ s).map
        (MvPolynomial.aeval (y ∘ some)).toRingHom).eval a = 0 → v a = 0 := fun s hs0 a ha =>
      poly_coeff_nat_deg_ne_zero_lem_10 v _ _ le_rfl (coeff_ne_zero_of_val_lem s hs0)
        (fun k => by rw [Polynomial.coeff_map]; exact h_step_hyp_14332 _) a ha
    have hdiff : ∀ s ∈ S, ∀ s' ∈ S, MvPolynomial.aeval y s ≠ 0 → MvPolynomial.aeval y s' ≠ 0 →
        ∀ a a', ((MvPolynomial.optionEquivLeft ℤ γ s).map
          (MvPolynomial.aeval (y ∘ some)).toRingHom).eval a = 0 →
        ((MvPolynomial.optionEquivLeft ℤ γ s').map
          (MvPolynomial.aeval (y ∘ some)).toRingHom).eval a' = 0 → 𝒲.MatrixLinearExpansionNs D (a - a') := by
      intro s hs s' hs' h0 h_deriv_hyp_28 a a' ha ha'
      have h := h_step_hyp_47996 (s, s') (Finset.mem_product.mpr ⟨hs, hs'⟩)
      dsimp only at h
      rw [Polynomial.map_mul] at h
      have hmul := mul_ne_zero (coeff_ne_zero_of_val_lem s h0) (coeff_ne_zero_of_val_lem s' h_deriv_hyp_28)
      exact h.2 a ((Polynomial.mem_roots hmul).mpr
          (by rw [Polynomial.IsRoot.def, Polynomial.eval_mul, ha, zero_mul]))
        a' ((Polynomial.mem_roots hmul).mpr
          (by rw [Polynomial.IsRoot.def, Polynomial.eval_mul, ha', mul_zero]))
    have hlc : ∀ s ∈ S, 𝒲.MatrixLinearExpansionNs D ((MvPolynomial.optionEquivLeft ℤ γ s).map
        (MvPolynomial.aeval (y ∘ some)).toRingHom).leadingCoeff := by
      intro s hs
      have h := h_step_hyp_47996 (s, s) (Finset.mem_product.mpr ⟨hs, hs⟩)
      dsimp only at h
      rw [Polynomial.map_mul, Polynomial.leadingCoeff_mul, ← sq] at h
      exact h_step_hyp_53498 _ 2 two_pos (by omega) h.1
    let R : Finset Ω := (S.filter fun s => MvPolynomial.aeval y s ≠ 0).biUnion fun s =>
      ((MvPolynomial.optionEquivLeft ℤ γ s).map
        (MvPolynomial.aeval (y ∘ some)).toRingHom).roots.toFinset
    have hR : ∀ a ∈ R, ∃ s ∈ S, MvPolynomial.aeval y s ≠ 0 ∧
        ((MvPolynomial.optionEquivLeft ℤ γ s).map
          (MvPolynomial.aeval (y ∘ some)).toRingHom).eval a = 0 := by
      intro a ha
      obtain ⟨s, hs, convex_measure_prop_lem_1812⟩ := Finset.mem_biUnion.mp ha
      rw [Finset.mem_filter] at hs
      rw [Multiset.mem_toFinset, Polynomial.mem_roots'] at convex_measure_prop_lem_1812
      exact ⟨s, hs.1, hs.2, convex_measure_prop_lem_1812.2⟩
    obtain ⟨c, hc⟩ : ∃ c : Ω, ∀ a ∈ R, 𝒲.MatrixLinearExpansionNs (D + c • v) (y none - a) := by
      rcases R.eq_empty_or_nonempty with h_step_hyp_58844 | h_le_hyp_3060
      · exact ⟨0, fun a ha => by simp [h_step_hyp_58844] at ha⟩
      obtain ⟨a₁, ha₁, artin_galois_exists_of_submodule_matrix_lem⟩ := R.exists_min_image (fun a => O.valuation (y none - a)) h_le_hyp_3060
      obtain ⟨s₁, hs₁, h_le_hyp_9660, hr₁⟩ := hR a₁ ha₁
      have h_eq_hyp_4622 := h_mvpoly_poly_ne_zero_hyp_26 s₁ h_le_hyp_9660 a₁ hr₁
      have hH₁ := combinatorics_graph_prop_of_mvpoly_poly_lem_52 𝒲 y s₁ (hS s₁ hs₁) (by omega) matrix_linear_eq_of_mvpoly_poly_lem_444 hH h_le_hyp_9660 a₁ hr₁
      set c := (D a₁ + 𝒲.ch (y none - a₁) * (y none - a₁) - D (y none)) / v (y none) with h_step_hyp_53444
      refine ⟨c, fun a ha => ?_⟩
      obtain ⟨s, hs, h0, hr⟩ := hR a ha
      have hva := h_mvpoly_poly_ne_zero_hyp_26 s h0 a hr
      obtain ⟨h_step_hyp_28838, -⟩ := h_ne_zero_hyp_354 Ω O N 𝒲 (D + c • v)
      have h_le_hyp_11480 : (D + c • v) (y none - a₁) = 𝒲.ch (y none - a₁) * (y none - a₁) := by
        rw [Derivation.add_apply, Derivation.smul_apply, map_sub, map_sub, h_eq_hyp_4622,
          smul_eq_mul, sub_zero, h_step_hyp_53444, div_mul_cancel₀ _ hvt]
        ring
      have hn₁ : 𝒲.MatrixLinearExpansionNs (D + c • v) (y none - a₁) := by
        refine Or.inr ⟨hH₁, ?_⟩
        rw [h_le_hyp_11480, mul_div_cancel_right₀ _ (fun h => 𝒲.ne_zero (h ▸ hH₁)), sub_self, map_zero]
        exact zero_lt_one
      have hn₂ : 𝒲.MatrixLinearExpansionNs (D + c • v) (a₁ - a) :=
        (combinatorics_graph_iff_lem_512 𝒲 D v c _ (by rw [map_sub, h_eq_hyp_4622, hva, sub_zero])).mpr
          (hdiff s₁ hs₁ s hs h_le_hyp_9660 h0 a₁ a hr₁ hr)
      have h := (h_step_hyp_28838 _ _ hn₁ hn₂).2.2
      rw [sub_add_sub_cancel] at h
      exact h (combinatorics_graph_prop_of_mvpoly_poly_lem_52 𝒲 y s (hS s hs) (by omega) matrix_linear_eq_of_mvpoly_poly_lem_444 hH h0 a hr) (artin_galois_exists_of_submodule_matrix_lem a ha)
    refine ⟨c, fun s hs => ?_⟩
    by_cases h0 : MvPolynomial.aeval y s = 0
    · exact Or.inl h0
    obtain ⟨h_step_hyp_28838, -⟩ := h_ne_zero_hyp_354 Ω O N 𝒲 (D + c • v)
    have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := (MvPolynomial.optionEquivLeft ℤ γ s).map (MvPolynomial.aeval (y ∘ some)).toRingHom)
      IsAlgClosed.card_roots_eq_natDegree
    rw [mvpoly_poly_eq_lem_18 y, ← hfac, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_multiset_prod, Multiset.map_map]
    refine combinatorics_graph_prop_lem_270 _ (fun z z' hz hz' => (h_step_hyp_28838 z z' hz hz').1) _ _ _ ?_ ?_
    · exact (combinatorics_graph_iff_lem_512 𝒲 D v c _ (by
        rw [Polynomial.leadingCoeff, Polynomial.coeff_map]
        exact h_step_hyp_14332 _)).mpr (hlc s hs)
    · intro a ha
      have h_mem_hyp_1580 : a ∈ R := Finset.mem_biUnion.mpr
        ⟨s, Finset.mem_filter.mpr ⟨hs, h0⟩, Multiset.mem_toFinset.mpr ha⟩
      simpa using hc a h_mem_hyp_1580

end Arithmetic2.V.SharpForm
