module
public import Proofs.PolynomialRings.CurvesSubadditiveTensorNorm
public import Proofs.MatrixLinear.CurvesPolynomialRingsEq
public import Proofs.PolynomialRings.CurvesShiftMvpolyPoly248
public import Proofs.MatrixLinear.CoreArithmeticNs3454DetSumEq
public import Proofs.PolynomialRings.CoreArithmeticNs3454CoeffEqNat
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3454CoeffNatDeg

@[expose] public section

noncomputable section
namespace Corollaries.Curves

namespace CombinatoricsGraphNs620

open MvPolynomial Arithmetic2.V.EffectiveForm PolynomialRingsShiftNs2

private theorem poly_eq_lem_344 {L J : Type} [Field L] [DecidableEq J] (j₀ : J) (γ : J →₀ ℕ)
    (a : L) :
    mvpolyPolyDef_248 j₀ (monomial γ a) =
      Polynomial.C (monomial (γ.erase j₀) a) * (Polynomial.X + Polynomial.C (X j₀)) ^ γ j₀ := by
  have hγ : γ = γ.erase j₀ + Finsupp.single j₀ (γ j₀) := by
    ext j
    by_cases hj : j = j₀
    · simp [hj]
    · simp [hj, Finsupp.erase_ne]
  have h_prod_mem_hyp_4 : mvpolyPolyDef_248 j₀ (monomial (γ.erase j₀) a) = Polynomial.C (monomial (γ.erase j₀) a) := by
    rw [mvpolyPolyDef_248, aeval_monomial, monomial_eq, map_mul, Finsupp.prod, Finsupp.prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' : j ≠ j₀ := by
      rintro rfl
      exact Finsupp.mem_support_iff.mp hj Finsupp.erase_same
    rw [ite_eq_right hj', add_zero, map_pow]
  have hsplit : monomial γ a = monomial (γ.erase j₀) a * X j₀ ^ γ j₀ := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, ← hγ]
  have hX : mvpolyPolyDef_248 j₀ (X j₀ : MvPolynomial J L) = Polynomial.X + Polynomial.C (X j₀) := by
    rw [mvpolyPolyDef_248, aeval_X, ite_eq_left rfl, add_comm]
  rw [hsplit, map_mul, map_pow, h_prod_mem_hyp_4, hX]

private theorem coeff_eq_of_mvpoly_poly_lem_240 {L J : Type} [Field L] [DecidableEq J] (j₀ : J)
    (F : MvPolynomial J L)
    (i : ℕ) (β : J →₀ ℕ) :
    ((mvpolyPolyDef_248 j₀ F).coeff i).coeff β = ((β j₀ + i).choose i : L) * F.coeff
        (β + Finsupp.single j₀ i) := by
  conv_lhs => rw [F.as_sum, map_sum, Polynomial.finsetSum_coeff, coeff_sum]
  conv_rhs => rw [F.as_sum, coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [poly_eq_lem_344, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, X_pow_eq_monomial,
    ← map_natCast (C : L →+* MvPolynomial J L), mul_comm
        (monomial _ (1 : L)), C_mul_monomial, mul_one,
    monomial_mul_monomial, coeff_monomial, coeff_monomial]
  by_cases hik : i ≤ γ j₀
  · have key : γ.erase j₀ + Finsupp.single j₀ (γ j₀ - i) = β ↔ γ = β + Finsupp.single j₀ i := by
      constructor
      · rintro rfl
        ext j
        by_cases hj : j = j₀
        · simp only [hj, Finsupp.add_apply, Finsupp.erase_same, Finsupp.single_eq_same]
          omega
        · simp [hj, Finsupp.erase_ne]
      · rintro rfl
        ext j
        by_cases hj : j = j₀
        · simp [hj]
        · simp [hj, Finsupp.erase_ne]
    by_cases h : γ = β + Finsupp.single j₀ i
    · rw [ite_eq_left (key.mpr h), ite_eq_left h]
      have hβ : β j₀ + i = γ j₀ := by rw [h]; simp
      rw [hβ, mul_comm]
    · rw [ite_eq_right (mt key.mp h), ite_eq_right h, mul_zero]
  · have hch : (γ j₀).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h : γ ≠ β + Finsupp.single j₀ i := by
      intro h
      have := congrArg (fun f : J →₀ ℕ => f j₀) h
      simp at this
      omega
    rw [hch, ite_eq_right h]
    simp

private theorem card_supp_le_of_mvpoly_poly_lem_30 {L J : Type} [Field L] [Fintype J] {n : ℕ} {F : MvPolynomial J L}
    (hF : F.IsHomogeneous n) : F.support.card ≤ (n + 1) ^ Fintype.card J := by
  classical
  have hle : ∀ β ∈ F.support, ∀ j, β j ≤ n := by
    intro β hβ j
    have IsPolyCoeffNatDegLePred6 : Finsupp.degree β = n := by
      by_contra h
      exact (mem_support_iff.mp hβ) (hF.coeff_eq_zero h)
    exact IsPolyCoeffNatDegLePred6 ▸ Finsupp.le_degree j β
  calc F.support.card ≤ (Finset.univ : Finset (J → Fin (n + 1))).card := by
        refine Finset.card_le_card_of_injOn
            (fun β j => (⟨min (β j) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1))) (by
          intro β _
          exact Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
        intro β hβ γ hγ h
        ext j
        have := congrFun h j
        simp only [Fin.mk.injEq] at this
        rwa [min_eq_left (hle β hβ j), min_eq_left (hle γ hγ j)] at this
    _ = (n + 1) ^ Fintype.card J := by simp

private theorem card_supp_le_of_mvpoly_poly_lem {L J : Type} [Field L] [DecidableEq J] (j₀ : J)
    (F : MvPolynomial J L) (i : ℕ) : ((mvpolyPolyDef_248 j₀ F).coeff i).support.card ≤ F.support.card := by
  refine Finset.card_le_card_of_injOn (fun β => β + Finsupp.single j₀ i) ?_ ?_
  · intro β hβ
    simp only [Finset.mem_coe, mem_support_iff] at hβ ⊢
    rw [coeff_eq_of_mvpoly_poly_lem_240] at hβ
    exact right_ne_zero_of_mul hβ
  · intro β _ γ _ h
    exact add_right_cancel h

private theorem coeff_mem_of_mvpoly_poly_lem_74 (hsum : MatrixDetCardStruct6) {L M J : Type} [Field L] [CharZero L]
    [DecidableEq J]
    {K : ℕ} (S : IsSubadditiveTensorNorm L M K) (wt : J → M → ℤ) (j₀ : J) {n : ℕ} {F : MvPolynomial J L}
    (hF : F.IsHomogeneous n) {α : M → ℤ} {ρ : ℝ} {l : ℕ}
    (hFc : ∀ β : J →₀ ℕ, F.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ l) (i : ℕ) (β : J →₀ ℕ) :
    ((mvpolyPolyDef_248 j₀ F).coeff i).coeff β ∈ S.V (α + i • wt j₀ + β.sum fun j k => k • wt j) ρ
    (l + n) := by
  rw [coeff_eq_of_mvpoly_poly_lem_240]
  by_cases h0 : F.coeff (β + Finsupp.single j₀ i) = 0
  · rw [h0, mul_zero]
    exact S.zero_mem _ _ _
  have IsPolyCoeffNatDegLePred6 : Finsupp.degree (β + Finsupp.single j₀ i) = n := by
    by_contra h
    exact h0 (hF.coeff_eq_zero h)
  have hle : β j₀ + i ≤ n := by
    have := Finsupp.le_degree j₀ (β + Finsupp.single j₀ i)
    simpa [IsPolyCoeffNatDegLePred6] using this
  have hch : (((β j₀ + i).choose i : ℤ) : L) ∈ S.V 0 0 n :=
    (hsum L M K S).2.1 _ n (by
      simpa using (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hle))
  have hmul := S.mul_mem _ _ _ _ _ _ _ _ hch (hFc (β + Finsupp.single j₀ i))
  have hw : (0 : M → ℤ) + (α + (β + Finsupp.single j₀ i).sum fun j k => k • wt j) =
      α + i • wt j₀ + β.sum fun j k => k • wt j := by
    rw [Finsupp.sum_add_index' (h := fun j k => k • wt j) (fun _ => zero_smul ℕ _)
      (fun _ _ _ => add_smul _ _ _), Finsupp.sum_single_index (h := fun j k => k • wt j)
          (zero_smul ℕ _)]
    abel
  rw [Int.cast_natCast, hw, zero_add, add_comm n l] at hmul
  exact hmul

private theorem coeff_sum_mem_of_mvpoly_poly_lem_50 (hsum : MatrixDetCardStruct6) {L M J : Type} [Field L] [CharZero L] {K : ℕ}
    (S : IsSubadditiveTensorNorm L M K) (wt : J → M → ℤ) {l : ℕ} (P : Fin l → MvPolynomial J L) (c : Fin l → ℕ)
    (α : M → ℤ)
    (ρ : ℝ) (lam IsNormNormLePred sumDef_80 : ℕ) (hc : ∀ i, c i ≤ 2 ^ IsNormNormLePred) (hl : l ≤ 2 ^ sumDef_80)
    (hP : ∀ i (β : J →₀ ℕ), (P i).coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ lam)
    (β : J →₀ ℕ) :
    (∑ i, (c i : L) • P i).coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ (lam + IsNormNormLePred + sumDef_80) := by
  obtain ⟨hs, hz, -⟩ := hsum L M K S
  rw [coeff_sum]
  refine hs (Fin l) Finset.univ (fun i => ((c i : L) • P i).coeff β) _ ρ (lam + IsNormNormLePred) sumDef_80
      (by simpa using hl)
    fun i _ => ?_
  have h1 : ((c i : ℤ) : L) ∈ S.V 0 0 IsNormNormLePred := hz (c i) IsNormNormLePred (by simpa using hc i)
  have h2 := S.mul_mem _ _ _ _ _ _ _ _ h1 (hP i β)
  rw [Int.cast_natCast, zero_add, zero_add, add_comm IsNormNormLePred lam] at h2
  simpa [coeff_smul, smul_eq_mul] using h2

private theorem poly_mem_of_mvpoly_lem (hsum : MatrixDetCardStruct6) {R M : Type} [CommRing R] [Algebra ℚ R] {K : ℕ}
    (S' : IsSubadditiveTensorNorm R M K) (w : M → ℤ) {f g : Polynomial R} (n : ℕ) {α : M → ℤ} {ρ : ℝ} {l : ℕ}
    (hf : ∀ i : ℕ, f.coeff i ∈ S'.V (α + i • w) ρ l)
        (hg : ∀ i : ℕ, g.coeff i ∈ S'.V (α + i • w) ρ l) :
    Polynomial.resultant f g n n ∈ S'.V ((2 * n) • α + n ^ 2 • w) (2 * n * ρ)
        ((n + n) * (l + (n + n))) := by
  have h := (hsum R M K S').2.2 (Fin (n + n)) (Polynomial.sylvester f g n n)
    (fun i => (i : ℕ) • w)
    (fun j => α - (Fin.addCases (motive := fun _ => ℕ) (fun j₁ : Fin n => (j₁ : ℕ))
      (fun j₁ : Fin n => (j₁ : ℕ)) j) • w)
    (fun _ => 0) (fun _ => ρ) l ?_
  · rw [Fintype.card_fin] at h
    rw [Polynomial.resultant]
    convert h using 2
    · funext m
      simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, PolynomialRingsShiftNs2.polynomial_rings_prop_of_sum_lem_38,
        Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      push_cast
      simp only [nsmul_eq_mul]
      push_cast
      ring
    · simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  · intro i j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, zero_add]
      split_ifs with hi
      · have e : (i : ℕ) • w + (α - (j₁ : ℕ) • w) = α + ((i : ℕ) - j₁) • w := by
          have : (i : ℕ) • w = ((i : ℕ) - j₁) • w + (j₁ : ℕ) • w := by
            rw [← add_smul, Nat.sub_add_cancel hi.1]
          rw [this]
          abel
        rw [e]
        exact hg _
      · exact S'.zero_mem _ _ _
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, zero_add]
      split_ifs with hi
      · have e : (i : ℕ) • w + (α - (j₁ : ℕ) • w) = α + ((i : ℕ) - j₁) • w := by
          have : (i : ℕ) • w = ((i : ℕ) - j₁) • w + (j₁ : ℕ) • w := by
            rw [← add_smul, Nat.sub_add_cancel hi.1]
          rw [this]
          abel
        rw [e]
        exact hf _
      · exact S'.zero_mem _ _ _

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_60 (hsum : MatrixDetCardStruct6) (h_step_hyp_40776 : MvpolyPolyCardStruct24) {L M J : Type}
    [Field L]
    [CharZero L] [Fintype J] [DecidableEq J] {K : ℕ} (S : IsSubadditiveTensorNorm L M K) (wt : J → M → ℤ) (j₀ : J)
    (n : ℕ)
    {l' : ℕ} (P₁ : MvPolynomial J L) (P : Fin l' → MvPolynomial J L) (c : Fin l' → ℕ) (α : M → ℤ)
    (ρ : ℝ)
    (lam : ℕ) (hc : ∀ i, c i ≤ (n * l') ^ l') (h_step_hyp_20940 : P₁.IsHomogeneous n)
        (h_step_hyp_40060 : ∀ i, (P i).IsHomogeneous n)
    (hP₁ : ∀ β : J →₀ ℕ, P₁.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ lam)
    (hP : ∀ i (β : J →₀ ℕ), (P i).coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ lam)
    (β : J →₀ ℕ) :
    (Polynomial.resultant (mvpolyPolyDef_248 j₀ P₁) (mvpolyPolyDef_248 j₀ (∑ i, (c i : L) • P i)) n n).coeff β ∈
      S.V ((2 * n) • α + n ^ 2 • wt j₀ + β.sum fun j k => k • wt j) (2 * n * ρ)
        ((n + n) * (lam + (n * l') ^ l' + l' + n + (n + 1) ^ Fintype.card J + (n + n))) := by
  have hQ := coeff_sum_mem_of_mvpoly_poly_lem_50 hsum S wt P c α ρ lam ((n * l') ^ l') l'
    (fun i => (hc i).trans ((n * l') ^ l').lt_two_pow_self.le) l'.lt_two_pow_self.le hP
  have h_step_hyp_30602 : ∀ β : J →₀ ℕ, P₁.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ
      (lam + (n * l') ^ l' + l') :=
    fun β => S.mono _ _ _ _ _ le_rfl (by omega) (hP₁ β)
  have h_step_hyp_16638 : (∑ i, (c i : L) • P i).IsHomogeneous n :=
    IsHomogeneous.sum _ _ _ fun i _ => by
      rw [smul_eq_C_mul]
      exact (h_step_hyp_40060 i).C_mul _
  obtain ⟨S', -, -, core_arithmetic_prop_lem_2620, hout⟩ := h_step_hyp_40776 L M K S ((n + 1) ^ Fintype.card J) J wt
  have entry : ∀ F : MvPolynomial J L, F.IsHomogeneous n →
      (∀ β : J →₀ ℕ, F.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) ρ (lam + (n * l') ^ l' + l')) →
        ∀ i : ℕ, (mvpolyPolyDef_248 j₀ F).coeff i ∈ S'.V (α + i • wt j₀) ρ
          (lam + (n * l') ^ l' + l' + n + (n + 1) ^ Fintype.card J) := by
    intro F hF hFc i
    refine core_arithmetic_prop_lem_2620 _ _ _ _ (coeff_mem_of_mvpoly_poly_lem_74 hsum S wt j₀ hF hFc i) ?_
    exact (card_supp_le_of_mvpoly_poly_lem j₀ F i).trans ((card_supp_le_of_mvpoly_poly_lem_30 hF).trans
      ((n + 1) ^ Fintype.card J).lt_two_pow_self.le)
  exact hout _ _ _ _ (poly_mem_of_mvpoly_lem hsum S' (wt j₀) n (entry P₁ h_step_hyp_20940 h_step_hyp_30602) (entry _ h_step_hyp_16638 hQ)) β

private theorem mvpoly_poly_card_eq_lem_2 (L : Type) [Field L] [CharZero L] (g : ℕ) (W : Submodule L (Fin g → L))
    (n : ℕ)
    (hn : 0 < n) (ℋ : Finset (MvPolynomial (Fin g) L)) (v : Fin g → L) (hs : SchemesCurvesNs554 W n ℋ)
    (core_arithmetic_eq_lem_15176 : v ∉ W) :
    ∃ (i₁ : Fin ℋ.card) (h_step_hyp_15582 : Finset (MvPolynomial (Fin g) L)),
      SchemesCurvesNs554 (W ⊔ Submodule.span L {v}) (n ^ 2) h_step_hyp_15582 ∧ h_step_hyp_15582.card ≤ n * ℋ.card ∧
        ∀ H' ∈ h_step_hyp_15582, ∃ κ : Fin (n * ℋ.card), H' = Arithmetic2.CoreArithmeticNs3454.mvpolyPolyMvpolyDef_168 n v
          (ℋ.equivFin.symm i₁ : MvPolynomial (Fin g) L)
              (fun i => (ℋ.equivFin.symm i : MvPolynomial (Fin g) L)) κ := by
  classical
  let IsDiffOnDiffNormMemPred : Fin ℋ.card → MvPolynomial (Fin g) L := fun i =>
      (ℋ.equivFin.symm i : MvPolynomial (Fin g) L)
  have h_eq_hyp_2402 : ∀ i, IsDiffOnDiffNormMemPred i ∈ ℋ := fun i => (ℋ.equivFin.symm i).2
  have hsurj : ∀ H ∈ ℋ, ∃ i, IsDiffOnDiffNormMemPred i = H := fun H hH => ⟨ℋ.equivFin ⟨H, hH⟩, by simp [IsDiffOnDiffNormMemPred]⟩
  have witt_subspace_eq_zero_lem_174 : ∀ y : Fin g → AlgebraicClosure L,
      (∀ i, MvPolynomial.aeval y (IsDiffOnDiffNormMemPred i) = 0) ↔ y ∈ Arithmetic2.CoreArithmeticNs3454.mvpolyPolySubmoduleDef_16
          (AlgebraicClosure L) W := by
    intro y
    refine ⟨fun h => hs.zeros y fun H hH => ?_, fun h i => ?_⟩
    · obtain ⟨i, rfl⟩ := hsurj H hH
      exact h i
    · exact matrix_linear_eq_zero_of_mvpoly_poly_lem_22 hn W (IsDiffOnDiffNormMemPred i) (hs.homogeneous _ (h_eq_hyp_2402 i))
        (hs.invariant _ (h_eq_hyp_2402 i)) h
  obtain ⟨i₁, hv₁⟩ : ∃ i, MvPolynomial.eval v (IsDiffOnDiffNormMemPred i) ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    refine core_arithmetic_eq_lem_15176 (polynomial_rings_mem_of_submodule_lem (Ω := AlgebraicClosure L) W v ((witt_subspace_eq_zero_lem_174 _).mp fun i => ?_))
    have e : ∀ P : MvPolynomial (Fin g) L,
        MvPolynomial.aeval (fun a => algebraMap L (AlgebraicClosure L) (v a)) P =
          algebraMap L (AlgebraicClosure L) (MvPolynomial.eval v P) := by
      intro P
      induction P using MvPolynomial.induction_on <;> simp_all
    rw [e, hcon i, map_zero]
  let H₂ : Fin (n * ℋ.card) → MvPolynomial (Fin g) L := fun κ =>
    ∑ j : Fin ℋ.card, (((κ : ℕ) + 1 : ℕ) : L) ^ ((j : ℕ) + 1) • IsDiffOnDiffNormMemPred j
  have hH₂ : ∀ κ, (H₂ κ).IsHomogeneous n := fun κ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
      rw [MvPolynomial.smul_eq_C_mul]
      exact (hs.homogeneous _ (h_eq_hyp_2402 j)).C_mul _
  have sumDef_264 : ∀ κ, Arithmetic2.CoreArithmeticNs3454.mvpolyPolyMvpolyDef_168 n v (IsDiffOnDiffNormMemPred i₁) IsDiffOnDiffNormMemPred κ =
      Arithmetic2.CoreArithmeticNs3454.mvpolyPolyMvpolyDef_32 n v (IsDiffOnDiffNormMemPred i₁) (H₂ κ) := fun κ => rfl
  refine ⟨i₁, Finset.univ.image (Arithmetic2.CoreArithmeticNs3454.mvpolyPolyMvpolyDef_168 n v (IsDiffOnDiffNormMemPred i₁) IsDiffOnDiffNormMemPred), ⟨?_, ?_, ?_⟩,
    Finset.card_image_le.trans (by simp), fun H' h_lt_hyp_1960 => ?_⟩
  · intro G hG
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    rw [sumDef_264, sq]
    exact Arithmetic2.CoreArithmeticNs3454.mvpoly_poly_coeff_le_lem_14 L g n v _ _ (hs.homogeneous _ (h_eq_hyp_2402 i₁)) (hH₂ κ)
  · intro G hG w hw
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨w₀, hw₀, z, hz', rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz'
    have hinv := Arithmetic2.CoreArithmeticNs3454.mvpoly_poly_eq_lem_1060 L g n v _ _ (hs.homogeneous _ (h_eq_hyp_2402 i₁)) (hH₂ κ)
    have ti₂ : Arithmetic2.CoreArithmeticNs3454.IsMvpolyPolyMvpolyEqPred (H₂ κ) w₀ := by
      unfold Arithmetic2.CoreArithmeticNs3454.IsMvpolyPolyMvpolyEqPred
      simp only [H₂, map_sum, map_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [hs.invariant _ (h_eq_hyp_2402 j) w₀ hw₀]
    rw [sumDef_264]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_392 (hinv.2 w₀ (hs.invariant _ (h_eq_hyp_2402 i₁) w₀ hw₀) ti₂) (hinv.1 c)
  · intro y hy
    exact (Arithmetic2.CoreArithmeticNs3454.combinatorics_graph_eq_lem_3336 L (AlgebraicClosure L) g n ℋ.card IsDiffOnDiffNormMemPred W v i₁
      (fun j => hs.homogeneous _ (h_eq_hyp_2402 j)) witt_subspace_eq_zero_lem_174 hv₁ y).mp
      fun κ => hy _ (Finset.mem_image_of_mem _ (Finset.mem_univ κ))
  · obtain ⟨κ, -, rfl⟩ := Finset.mem_image.mp h_lt_hyp_1960
    exact ⟨κ, rfl⟩

private theorem sum_eq_of_mvpoly_poly_lem_14 {L A J : Type} [Field L] [Fintype J] {l : ℕ} (u : J → A → L)
    (a : Fin l → L)
    (F : Fin l → MvPolynomial A L) : mvpolyPolyDerivDef_50 u (∑ i, a i • F i) = ∑ i, a i • mvpolyPolyDerivDef_50 u (F i) := by
  simp only [mvpolyPolyDerivDef_50, map_sum, map_smul]

private theorem matrix_linear_eq_lem_192 (L A : Type) [Field L] [CharZero L] [Finite A] (W : Submodule L (A → L))
    (n : ℕ)
    (hn : 0 < n) (ℋ : Finset (MvPolynomial A L)) (v : A → L) (hs : SchemesCurvesNs554 W n ℋ) (core_arithmetic_eq_lem_15176 : v ∉ W) :
    ∃ h_step_hyp_15582 : Finset (MvPolynomial A L), SchemesCurvesNs554 (W ⊔ Submodule.span L {v}) (n ^ 2) h_step_hyp_15582 ∧
      ∃ l ≤ ℋ.card, h_step_hyp_15582.card ≤ n * l ∧ ∀ H' ∈ h_step_hyp_15582, ∃ (H₁ : MvPolynomial A L)
          (IsDiffOnDiffNormMemPred : Fin l → MvPolynomial A L)
        (c : Fin l → ℕ), H₁ ∈ ℋ ∧ (∀ i, IsDiffOnDiffNormMemPred i ∈ ℋ) ∧ (∀ i, c i ≤ (n * l) ^ l) ∧
        ∀ (J : Type) [Fintype J] [DecidableEq J] (u : J → A → L) (j₀ : J), u j₀ = v →
          mvpolyPolyDerivDef_50 u H' = Polynomial.resultant (mvpolyPolyDef_248 j₀ (mvpolyPolyDerivDef_50 u H₁))
            (mvpolyPolyDef_248 j₀ (∑ i, (c i : L) • mvpolyPolyDerivDef_50 u (IsDiffOnDiffNormMemPred i))) n n := by
  classical
  have := Fintype.ofFinite A
  let e := Fintype.equivFin A
  let φ : (A → L) →ₗ[L] (Fin (Fintype.card A) → L) := LinearMap.funLeft L L e.symm
  have h_step_hyp_6570 : φ v ∉ W.map φ := by
    rintro ⟨w, hw, hwv⟩
    have h_step_hyp_38444 : w = v := funext fun a => by simpa [φ] using congrFun hwv (e a)
    exact core_arithmetic_eq_lem_15176 (h_step_hyp_38444 ▸ hw)
  obtain ⟨i₁, h_step_hyp_17836, hsF, h_eq_hyp_3116, h_step_hyp_28152⟩ := mvpoly_poly_card_eq_lem_2 L _ (W.map φ) n hn
    (ℋ.image (MvPolynomial.rename e)) (φ v) (mvpoly_poly_prop_lem_14 e hs) h_step_hyp_6570
  have hpre : ∀ i : Fin (ℋ.image (MvPolynomial.rename e)).card, ∃ H ∈ ℋ,
      MvPolynomial.rename e H =
          ((ℋ.image (MvPolynomial.rename e)).equivFin.symm i : MvPolynomial _ L) :=
    fun i => Finset.mem_image.mp ((ℋ.image (MvPolynomial.rename e)).equivFin.symm i).2
  choose IsDiffOnDiffNormMemPred h_eq_hyp_2402 h_step_hyp_39292 using hpre
  refine ⟨h_step_hyp_17836.image (MvPolynomial.rename e.symm), ?_, _, Finset.card_image_le,
    Finset.card_image_le.trans h_eq_hyp_3116, fun H' h_lt_hyp_1960 => ?_⟩
  · have hcomp : (LinearMap.funLeft L L e.symm.symm).comp φ = LinearMap.id :=
      LinearMap.ext fun x => funext fun a => by simp [φ]
    have hW : (W.map φ ⊔ Submodule.span L {φ v}).map (LinearMap.funLeft L L e.symm.symm) =
        W ⊔ Submodule.span L {v} := by
      rw [Submodule.map_sup, ← Submodule.map_comp, hcomp, Submodule.map_id, Submodule.map_span,
        Set.image_singleton, ← LinearMap.comp_apply, hcomp, LinearMap.id_apply]
    rw [← hW]
    exact mvpoly_poly_prop_lem_14 e.symm hsF
  obtain ⟨ArtinGaloisNs928, h_le_hyp_14450, rfl⟩ := Finset.mem_image.mp h_lt_hyp_1960
  obtain ⟨κ, rfl⟩ := h_step_hyp_28152 ArtinGaloisNs928 h_le_hyp_14450
  have hκ : (κ : ℕ) + 1 ≤ n * (ℋ.image (MvPolynomial.rename e)).card := κ.isLt
  refine ⟨IsDiffOnDiffNormMemPred i₁, IsDiffOnDiffNormMemPred, fun i => ((κ : ℕ) + 1) ^ ((i : ℕ) + 1), h_eq_hyp_2402 i₁, h_eq_hyp_2402, fun i => ?_, ?_⟩
  · exact (Nat.pow_le_pow_left hκ _).trans (Nat.pow_le_pow_right (by omega) i.isLt)
  · intro J _ _ u j₀ hu
    have h_step_hyp_16948 : ∀ H : MvPolynomial A L,
        mvpolyPolyDerivDef_50 (fun j => u j ∘ e.symm) (MvPolynomial.rename e H) = mvpolyPolyDerivDef_50 u H := by
      intro H
      rw [mvpoly_poly_eq_lem_2510]
      congr 1
      funext j a
      simp
    rw [mvpoly_poly_eq_lem_2510, Arithmetic2.CoreArithmeticNs3454.mvpolyPolyMvpolyDef_168,
      poly_eq_of_mvpoly_lem_78 (fun j => u j ∘ e.symm) (φ v) j₀ (by rw [hu]; rfl), sum_eq_of_mvpoly_poly_lem_14]
    congr 2
    · rw [← h_step_hyp_39292 i₁, h_step_hyp_16948]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← h_step_hyp_39292 i, h_step_hyp_16948, Nat.cast_pow]

private theorem combinatorics_graph_le_lem_2786 (hB : IsPolynomialRingsLePred138) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b x y : ℕ}
    (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  obtain ⟨-, -, -, -, h, -⟩ := hB G hG
  obtain ⟨h1, h2, h3, -⟩ := h i b x y hx hy
  exact ⟨h1, h2, h3⟩

private theorem core_arithmetic_le_lem_1612 (hB : IsPolynomialRingsLePred138) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j b x : ℕ}
    (hx : x ≤ G^[i] b)
    (hij : i ≤ j) : x ≤ G^[j] b := by
  obtain ⟨-, -, -, h, -⟩ := hB G hG
  exact hx.trans (h i j b b hij le_rfl)

private theorem polynomial_rings_le_lem_1310 (hB : IsPolynomialRingsLePred138) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {x N l lam c : ℕ} (hN : N ≤ x)
    (hl : l ≤ x) (val_fld_4140 : lam ≤ x) (hc : c ≤ x) :
    N ^ 2 ≤ G^[99] x ∧ N * l ≤ G^[99] x ∧
      (N + N) * (lam + (N * l) ^ l + l + N + (N + 1) ^ c + (N + N)) ≤ G^[99] x := by
  have z : ∀ y, y ≤ x → y ≤ G^[0] x := fun y hy => by simpa using hy
  have up : ∀ {i j y}, y ≤ G^[i] x → i ≤ j → y ≤ G^[j] x := fun hy hij => core_arithmetic_le_lem_1612 hB hG hy hij
  have one : 1 ≤ G^[1] x := by
    obtain ⟨h, -⟩ := hB G hG
    have := h x
    simp only [Function.iterate_one]
    omega
  have hN1 : N ≤ G^[1] x := up (z N hN) (by norm_num)
  have val_fld_1682 : l ≤ G^[1] x := up (z l hl) (by norm_num)
  have h_eq_hyp_2344 : N * l ≤ G^[1] x := (combinatorics_graph_le_lem_2786 hB hG (z N hN) (z l hl)).2.1
  have hNN : N + N ≤ G^[1] x := (combinatorics_graph_le_lem_2786 hB hG (z N hN) (z N hN)).1
  have deriv_coeff_nat_deg_le_lem_6 : (N * l) ^ l ≤ G^[2] x := (combinatorics_graph_le_lem_2786 hB hG h_eq_hyp_2344 val_fld_1682).2.2
  have h_eq_hyp_562 : N + 1 ≤ G^[2] x := (combinatorics_graph_le_lem_2786 hB hG hN1 one).1
  have hpc : (N + 1) ^ c ≤ G^[3] x := (combinatorics_graph_le_lem_2786 hB hG h_eq_hyp_562 (up (z c hc) (by norm_num))).2.2
  have s1 : lam + (N * l) ^ l ≤ G^[3] x := (combinatorics_graph_le_lem_2786 hB hG (up (z lam val_fld_4140) (by norm_num)) deriv_coeff_nat_deg_le_lem_6).1
  have s2 : lam + (N * l) ^ l + l ≤ G^[4] x := (combinatorics_graph_le_lem_2786 hB hG s1 (up (z l hl) (by norm_num))).1
  have witt_subspace_eq_lem_2272 : lam + (N * l) ^ l + l + N ≤ G^[5] x :=
      (combinatorics_graph_le_lem_2786 hB hG s2 (up (z N hN) (by norm_num))).1
  have witt_subspace_eq_lem_3180 : lam + (N * l) ^ l + l + N + (N + 1) ^ c ≤ G^[6] x :=
    (combinatorics_graph_le_lem_2786 hB hG witt_subspace_eq_lem_2272 (up hpc (by norm_num))).1
  have witt_subspace_le_lem_560 : lam + (N * l) ^ l + l + N + (N + 1) ^ c + (N + N) ≤ G^[7] x :=
    (combinatorics_graph_le_lem_2786 hB hG (up witt_subspace_eq_lem_3180 (by norm_num)) (up hNN (by norm_num))).1
  have core_arithmetic_eq_lem_5898 := (combinatorics_graph_le_lem_2786 hB hG (up hNN (by norm_num)) witt_subspace_le_lem_560).2.1
  refine ⟨up ?_ (by norm_num : 1 ≤ 99), up h_eq_hyp_2344 (by norm_num), up core_arithmetic_eq_lem_5898 (by norm_num)⟩
  rw [sq]
  exact (combinatorics_graph_le_lem_2786 hB hG (z N hN) (z N hN)).2.1

private theorem combinatorics_graph_eq_lem_1180 (hB : IsPolynomialRingsLePred138) (hsum : MatrixDetCardStruct6) (h_step_hyp_40776 : MvpolyPolyCardStruct24)
    {G : ℕ → ℕ}
    (hG : CoreArithmeticNs3170 G) {L A : Type} [Field L] [CharZero L] [Fintype A] (n g : ℕ) (hn : 0 < n)
    (ℋ : Finset (MvPolynomial A L)) (v : Module.Basis A L (A → L)) (h₀ : SchemesCurvesNs554 ⊥ n ℋ)
    (hng : n ≤ g)
    (h_card_le_hyp_336 : ℋ.card ≤ g) (s : Finset A) :
    ∃ (N : ℕ) (h_step_hyp_15582 : Finset (MvPolynomial A L)) (e : A → ℕ), 0 < N ∧
      SchemesCurvesNs554 (Submodule.span L (v '' ↑s)) N h_step_hyp_15582 ∧ (∀ b, e b + N ≤ 2 ^ s.card * N) ∧
      N ≤ G^[99 * s.card] g ∧ h_step_hyp_15582.card ≤ G^[99 * s.card] g ∧
      ∀ (M J : Type) [Fintype J] (K : ℕ) (S : IsSubadditiveTensorNorm L M K) (wt : J → M → ℤ) (u : J → A → L)
          (j : A → J)
        (η : ℝ), Fintype.card J ≤ g → (∀ b, u (j b) = v b) →
        (∀ H ∈ ℋ, ∀ β : J →₀ ℕ, (mvpolyPolyDerivDef_50 u H).coeff β ∈ S.V (β.sum fun i k => k • wt i) (η * n) g) →
          ∀ H ∈ h_step_hyp_15582, ∀ β : J →₀ ℕ, (mvpolyPolyDerivDef_50 u H).coeff β ∈
            S.V (∑ b, e b • wt (j b) + β.sum fun i k => k • wt i) (2 ^ s.card * η * N)
                (G^[99 * s.card] g) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨n, ℋ, 0, hn, by simpa using h₀, fun b => by simp, by simpa using hng,
        by simpa using h_card_le_hyp_336, ?_⟩
    intro M J _ K S wt u j η _ _ h_step_hyp_45254 H hH β
    simpa using h_step_hyp_45254 H hH β
  | insert b s hb ih =>
    obtain ⟨N, h_step_hyp_15582, e, hN, h_step_hyp_20072, he, h_le_hyp_4398, hcb, hsize⟩ := ih
    obtain ⟨h_step_hyp_10704, h_step_hyp_39478, l, hl, h_step_hyp_118, sumDef_264⟩ := matrix_linear_eq_lem_192 L A _ N hN h_step_hyp_15582 (v b) h_step_hyp_20072
      (v.linearIndependent.notMem_span_image (by simpa using hb))
    have hgx : g ≤ G^[99 * s.card] g := core_arithmetic_le_lem_1612 hB hG (i := 0) (by simp) (Nat.zero_le _)
    have h_step_hyp_28920 : G^[99 * (insert b s).card] g = G^[99] (G^[99 * s.card] g) := by
      rw [Finset.card_insert_of_notMem hb, ← Function.iterate_add_apply]
      congr 1
      ring
    have core_arithmetic_exists_lem_630 := fun c (hc : c ≤ G^[99 * s.card] g) =>
      polynomial_rings_le_lem_1310 hB hG (lam := G^[99 * s.card] g) h_le_hyp_4398 (hl.trans hcb) le_rfl hc
    refine ⟨N ^ 2, h_step_hyp_10704, fun c => 2 * N * e c + if c = b then N ^ 2 else 0, by positivity, ?_, ?_,
        ?_, ?_, ?_⟩
    · have h_mem_hyp_2074 : Submodule.span L (v '' ↑(insert b s)) =
          Submodule.span L (v '' ↑s) ⊔ Submodule.span L {v b} := by
        rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
      rw [h_mem_hyp_2074]
      exact h_step_hyp_39478
    · intro c
      rw [Finset.card_insert_of_notMem hb, pow_succ 2 s.card]
      dsimp only
      have h2 := Nat.mul_le_mul_left (2 * N) (he c)
      split_ifs <;> nlinarith
    · rw [h_step_hyp_28920]
      exact (core_arithmetic_exists_lem_630 0 (Nat.zero_le _)).1
    · rw [h_step_hyp_28920]
      exact h_step_hyp_118.trans (core_arithmetic_exists_lem_630 0 (Nat.zero_le _)).2.1
    · intro M J _ K S wt u j η matrix_eq_zero_lem_168 hu h_step_hyp_45254 H hH β
      obtain ⟨H₁, IsDiffOnDiffNormMemPred, c, hH₁, h_eq_hyp_2402, hc, hrel⟩ := sumDef_264 H hH
      rw [hrel J u (j b) (hu b)]
      have h := combinatorics_graph_prop_of_mvpoly_poly_lem_60 hsum h_step_hyp_40776 S wt (j b) N (mvpolyPolyDerivDef_50 u H₁) (fun i => mvpolyPolyDerivDef_50 u (IsDiffOnDiffNormMemPred i)) c
        (∑ c, e c • wt (j c)) (2 ^ s.card * η * N) (G^[99 * s.card] g) hc
        (MatrixLinearNs2188.matrix_linear_prop_of_mvpoly_poly_lem_206 u (h_step_hyp_20072.homogeneous _ hH₁))
        (fun i => MatrixLinearNs2188.matrix_linear_prop_of_mvpoly_poly_lem_206 u (h_step_hyp_20072.homogeneous _ (h_eq_hyp_2402 i)))
        (hsize M J K S wt u j η matrix_eq_zero_lem_168 hu h_step_hyp_45254 _ hH₁)
            (fun i => hsize M J K S wt u j η matrix_eq_zero_lem_168 hu h_step_hyp_45254 _ (h_eq_hyp_2402 i)) β
      have hα : (2 * N) • ∑ c, e c • wt (j c) + N ^ 2 • wt (j b) =
          ∑ c, (2 * N * e c + if c = b then N ^ 2 else 0) • wt (j c) := by
        simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hρ : 2 * (N : ℝ) * (2 ^ s.card * η * N) = 2 ^ (insert b s).card * η *
          ((N ^ 2 : ℕ) : ℝ) := by
        rw [Finset.card_insert_of_notMem hb]
        push_cast
        ring
      rw [hα, hρ] at h
      refine S.mono _ _ _ _ _ le_rfl ?_ h
      rw [h_step_hyp_28920]
      exact (core_arithmetic_exists_lem_630 _ (matrix_eq_zero_lem_168.trans hgx)).2.2

end CombinatoricsGraphNs620

open CombinatoricsGraphNs620 MvPolynomial in
theorem combinatorics_graph_eq_lem_1218 : CombinatoricsGraphNs620 := by
  classical
  intro hB hsum h_step_hyp_40776 G G' h_step_hyp_21196 F A _ _ _ _ n g ℋ v a hn h₀ hg
  have hG := h_step_hyp_21196.1
  obtain ⟨m, h_step_hyp_15582, e, hm, h_step_hyp_20072, he, -, -, hsize⟩ := combinatorics_graph_eq_lem_1180 hB hsum h_step_hyp_40776 hG n g hn ℋ v h₀
      (by omega)
    (by omega) (Finset.univ.erase a)
  obtain ⟨R, hR, h_eq_hyp_5188⟩ := MatrixLinearNs2188.polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 v a h_step_hyp_20072
  have hcard : (Finset.univ.erase a).card ≤ Fintype.card A := Finset.card_erase_le
  refine ⟨eval (v a) R, m, e, h_eq_hyp_5188, hm, fun b => ?_, ?_⟩
  · calc e b ≤ 2 ^ (Finset.univ.erase a).card * m := by have := he b; omega
      _ ≤ 2 ^ Fintype.card A * m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hcard)
  · intro M J _ K S wt u j η hη h_le_hyp_9586 hu h_step_hyp_45254 i
    have h := hsize M J K S wt u j η h_le_hyp_9586 hu h_step_hyp_45254 R hR (Finsupp.single i m)
    rw [Finsupp.sum_single_index (zero_smul ℕ (wt i)),
      MatrixLinearNs2188.coeff_eq_of_mvpoly_poly_lem_208 (MatrixLinearNs2188.matrix_linear_prop_of_mvpoly_poly_lem_206 u (h_step_hyp_20072.homogeneous R hR)),
      MatrixLinearNs2188.matrix_linear_eq_of_mvpoly_poly_lem_162,
      MatrixLinearNs2188.matrix_linear_eq_of_mvpoly_poly_lem_70 v a (h_step_hyp_20072.homogeneous R hR) (h_step_hyp_20072.invariant R hR)] at h
    refine S.mono _ _ _ _ _ ?_ ?_ h
    · have h2 : (2 : ℝ) ^ (Finset.univ.erase a).card ≤ 2 ^ Fintype.card A :=
        pow_le_pow_right₀ (by norm_num) hcard
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hη hm0)
      nlinarith
    · obtain ⟨-, -, -, hmono, -, -, h_step_hyp_46212, -⟩ := hB G hG
      have h_step_hyp_52054 : Fintype.card A ≤ g := by omega
      have hk : (Finset.univ.erase a).card ≤ G^[97] g :=
        (hcard.trans h_step_hyp_52054).trans (hmono 0 97 g g (by norm_num) le_rfl)
      have hx := h_step_hyp_46212 g (Finset.univ.erase a).card (fun k => G^[99 * k] g) hk
        (hmono 0 99 g g (by norm_num) le_rfl) (fun k _ => by
          rw [← Function.iterate_add_apply]
          exact le_of_eq (by congr 1; ring))
      have hJ2 := h_step_hyp_21196.2 g
      rw [Function.iterate_one] at hJ2
      exact (hmono 0 99 _ _ (by norm_num) le_rfl).trans (hx.trans hJ2)

end Corollaries.Curves
