import Proofs.WittSubspace.WittSubspaceNs66DefsPrime202Part2
import Proofs.CoreArithmetic.WittSubspaceNs66CoreArithmeticLePart4
import Proofs.WittSubspace.WittSubspaceNs66CoreArithmetic3846
import Proofs.WittSubspace.WittSubspaceNs66BoundsWittMatrixEqPart2
import Proofs.WittSubspace.WittSubspaceNs66DegreeMvpolyPolyEq
import Proofs.WittSubspace.WittSubspaceNs66WeightMvpolyPolySuppPart2
import Proofs.WittSubspace.WittSubspaceNs66WeightsWittCoeffLtPart2
import Proofs.WittSubspace.WittSubspaceNs66WittWittSubspaceEqPart3
import Proofs.WittSubspace.WittSubspaceNs66PrimeLt24Part2
import Proofs.WittSubspace.WittSubspaceNs66WittSubspaceIffPart2
import Proofs.WittSubspace.WittSubspaceNs66WittSubspaceWittPart2
import Proofs.WittSubspace.WittSubspaceNs66SectionWittSubspace376Part2
import Proofs.WittSubspace.IsValidWittAuxiliaryPolyWittSubspaceNs514Part2
import Proofs.WittSubspace.CombinatoricsGraphNs430Sum186
import Proofs.WittSubspace.IsValidWittAuxiliaryPolyWeightCoreArithmeticEq
import Proofs.WittSubspace.WittSubspaceWeightsNs4WittSubspaceNs1086Part2
import Proofs.WittSubspace.WittSubspaceUniversalNs2UniversalWittMvpolyPolyPart2
import Proofs.WittSubspace.WittSubspaceNs558WittSubspace672Part2

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

section Weighted
variable {σ R M : Type} [CommRing R] [AddCommMonoid M] [LinearOrder M] (ω : σ → M)

private def Below (w : M) (P : MvPolynomial σ R) : Prop :=
  ∀ e ∈ P.support, Finsupp.weight ω e < w

private def PolynomialRingsWeightedNs (γ : R) (e : σ →₀ ℕ) (P : MvPolynomial σ R) : Prop :=
  Below ω (Finsupp.weight ω e) (P - monomial e γ)

private lemma sum_mem_of_mvpoly_poly_lem_24 {ι : Type} {w : M} (s : Finset ι) (f : ι → MvPolynomial σ R)
    (h : ∀ i ∈ s, Below ω w (f i)) : Below ω w (∑ i ∈ s, f i) := by
  classical
  intro e he
  obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.1 (support_sum he)
  exact h i hi e he

private lemma polynomial_rings_le_of_supp_lem_8 {γ : R} {e d : σ →₀ ℕ} (hd : d ∈ (monomial e γ).support) :
    Finsupp.weight ω d ≤ Finsupp.weight ω e := by
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]

private lemma polynomial_rings_eq_of_supp_lem {c : R} {s : σ} {e : σ →₀ ℕ}
    (he : e ∈ (C c * X s).support) : e = Finsupp.single s 1 := by
  classical
  rw [C_mul_X_eq_monomial] at he
  exact Finset.mem_singleton.1 (support_monomial_subset he)

private lemma PolynomialRingsWeightedNs.exp_le_lem_82 {γ : R} {e d : σ →₀ ℕ} {P : MvPolynomial σ R}
    (hP : PolynomialRingsWeightedNs ω γ e P) (hd : d ∈ P.support) : Finsupp.weight ω d ≤ Finsupp.weight ω e := by
  classical
  have hsum : P = (P - monomial e γ) + monomial e γ := by ring
  rw [hsum] at hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact (hP d h).le
  · exact polynomial_rings_le_of_supp_lem_8 ω h

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_534 [IsOrderedCancelAddMonoid M]
    {w w' : M} {P Q : MvPolynomial σ R} (hP : Below ω w P)
    (hQ : ∀ e ∈ Q.support, Finsupp.weight ω e ≤ w') : Below ω (w + w') (P * Q) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q he)
  rw [map_add]
  exact add_lt_add_of_lt_of_le (hP a ha) (hQ b hb)

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_1032 [IsOrderedCancelAddMonoid M]
    {w w' : M} {P Q : MvPolynomial σ R}
    (hP : ∀ e ∈ P.support, Finsupp.weight ω e ≤ w) (hQ : Below ω w' Q) :
    Below ω (w + w') (P * Q) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q he)
  rw [map_add]
  exact add_lt_add_of_le_of_lt (hP a ha) (hQ b hb)

private lemma PolynomialRingsWeightedNs.mul [IsOrderedCancelAddMonoid M]
    {γ δ : R} {e f : σ →₀ ℕ} {P Q : MvPolynomial σ R}
    (hP : PolynomialRingsWeightedNs ω γ e P) (hQ : PolynomialRingsWeightedNs ω δ f Q) : PolynomialRingsWeightedNs ω (γ * δ) (e + f) (P * Q) := by
  classical
  have key : P * Q - monomial (e + f) (γ * δ) =
      (P - monomial e γ) * Q + monomial e γ * (Q - monomial f δ) := by
    rw [← monomial_mul_monomial]; ring
  unfold PolynomialRingsWeightedNs
  rw [key, map_add]
  intro d hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact polynomial_rings_prop_of_mvpoly_poly_lem_534 ω hP (fun _ h' => hQ.exp_le_lem_82 ω h') d h
  · exact polynomial_rings_prop_of_mvpoly_poly_lem_1032 ω (fun _ h' => polynomial_rings_le_of_supp_lem_8 ω h') hQ d h

private lemma mvpoly_poly_sum_mem_lem_12 : PolynomialRingsWeightedNs ω (1 : R) 0 (1 : MvPolynomial σ R) := by
  intro e he
  simp at he

private lemma sum_prod_mem_of_mvpoly_poly_lem_38 [IsOrderedCancelAddMonoid M]
    {ι : Type} (s : Finset ι) (γ : ι → R) (e : ι → σ →₀ ℕ)
    (P : ι → MvPolynomial σ R) (h : ∀ i ∈ s, PolynomialRingsWeightedNs ω (γ i) (e i) (P i)) :
    PolynomialRingsWeightedNs ω (∏ i ∈ s, γ i) (∑ i ∈ s, e i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_sum_mem_lem_12 ω
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul ω
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma PolynomialRingsWeightedNs.pow [IsOrderedCancelAddMonoid M]
    {γ : R} {e : σ →₀ ℕ} {P : MvPolynomial σ R} (hP : PolynomialRingsWeightedNs ω γ e P)
    (k : ℕ) : PolynomialRingsWeightedNs ω (γ ^ k) (k • e) (P ^ k) := by
  induction k with
  | zero => simpa using mvpoly_poly_sum_mem_lem_12 ω
  | succ k ih => rw [pow_succ, pow_succ, succ_nsmul]; exact ih.mul ω hP

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_632 [IsOrderedCancelAddMonoid M]
    (φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) (c : σ → R)
    (h : ∀ v, PolynomialRingsWeightedNs ω (c v) (Finsupp.single v 1) (φ (X v))) (d : σ →₀ ℕ) :
    PolynomialRingsWeightedNs ω (d.prod fun v k => c v ^ k) d (φ (monomial d 1)) := by
  classical
  have hφ : φ (monomial d 1) = ∏ v ∈ d.support, φ (X v) ^ d v := by
    rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
    simp
  have hd : ∑ v ∈ d.support, d v • Finsupp.single v 1 = d := by
    simp_rw [Finsupp.smul_single_one]
    exact Finsupp.sum_single d
  have := sum_prod_mem_of_mvpoly_poly_lem_38 ω d.support (fun v => c v ^ d v) (fun v => d v • Finsupp.single v 1)
    (fun v => φ (X v) ^ d v) fun v _ => (h v).pow ω (d v)
  rw [hd] at this
  rw [hφ]
  exact this

private lemma PolynomialRingsWeightedNs.coeff_eq_of_mvpoly_poly_lem_10 [DecidableEq σ] {γ : R} {d e : σ →₀ ℕ} {P : MvPolynomial σ R}
    (hP : PolynomialRingsWeightedNs ω γ d P) (hde : Finsupp.weight ω d ≤ Finsupp.weight ω e) :
    P.coeff e = if d = e then γ else 0 := by
  have h0 : (P - monomial d γ).coeff e = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    exact absurd (hP e (mem_support_iff.2 coeff_ne_zero_of_val_lem)) (not_lt.2 hde)
  rw [coeff_sub, sub_eq_zero, coeff_monomial] at h0
  exact h0

end Weighted

private def IsSuppLePred2 (p n m : ℕ) (v : ConvexMeasureNs106 fun _ : Fin n => m + 1) : Lex (Fin n → ℕ) :=
  toLex fun l => if v.1.1 = l then p ^ v.1.2 else 0

private lemma polynomial_rings_eq_lem_1388 (p n m : ℕ) (I : CombinatoricsGraphNs4 fun _ : Fin n => m + 1) :
    Finsupp.weight (IsSuppLePred2 p n m) I = toLex (absDef_436 p I) := by
  rw [← toLex_ofLex (Finsupp.weight (IsSuppLePred2 p n m) I)]
  congr 1
  funext l
  simp only [absDef_436, Finsupp.weight_apply, Finsupp.sum]
  change (∑ x ∈ I.support, I x • (ofLex (IsSuppLePred2 p n m x) : Fin n → ℕ)) l = _
  simp [Finset.sum_apply, IsSuppLePred2]

private lemma prod_eq_lem_418 (p m : ℕ) {n : ℕ} {S : Type} [CommRing S]
    (I : CombinatoricsGraphNs4 fun _ : Fin n => m + 1) (a : Fin n → Fin n → S) :
    (I.prod fun v k => (a v.1.1 v.1.1 ^ p ^ v.1.2) ^ k) = ∏ i, a i i ^ absDef_436 p I i := by
  classical
  simp only [absDef_436, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm, Finsupp.prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1.1]
  · simp [← pow_mul, mul_comm]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem polynomial_rings_lt_lem_138 : CoreArithmeticNs3920 := by
  intro p _ m n S _ P I a hI ha
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hw : ∀ w, Finsupp.weight (IsSuppLePred2 p n m) (Finsupp.single w 1) = IsSuppLePred2 p n m w := by
    intro w; simp [Finsupp.weight_apply]
  have hX : ∀ v, PolynomialRingsWeightedNs (IsSuppLePred2 p n m) (a v.1.1 v.1.1 ^ p ^ v.1.2) (Finsupp.single v 1)
      (matrix_linear_prop_of_mvpoly_poly_lem_16 p m a (X v)) := by
    intro v
    have hsplit : matrix_linear_prop_of_mvpoly_poly_lem_16 p m a (X v) - monomial (Finsupp.single v 1) (a v.1.1 v.1.1 ^ p ^ v.1.2) =
        ∑ k ∈ Finset.univ.erase v.1.1, C (a v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ := by
      have hm : ∀ b : S, C b * X v = monomial (Finsupp.single v 1) b := fun b => C_mul_X_eq_monomial
      rw [matrix_linear_prop_of_mvpoly_poly_lem_16, aeval_X, ← Finset.add_sum_erase _ _ (Finset.mem_univ v.1.1), ← hm]
      exact add_sub_cancel_left _ _
    unfold PolynomialRingsWeightedNs
    rw [hsplit, hw]
    refine sum_mem_of_mvpoly_poly_lem_24 _ _ _ fun k hk => ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hlt | hgt
    · rw [ha _ _ hlt, zero_pow (pow_ne_zero _ hp.ne'), C_0, zero_mul]
      intro e he
      simp at he
    · intro e he
      rw [polynomial_rings_eq_of_supp_lem he]
      refine lt_of_eq_of_lt (hw _) ?_
      exact ⟨v.1.1, fun i hi => by simp [IsSuppLePred2, hi.ne', (hi.trans hgt).ne'],
        by simp [IsSuppLePred2, hgt.ne', hp]⟩
  have hle : ∀ d ∈ P.support,
      Finsupp.weight (IsSuppLePred2 p n m) d ≤ Finsupp.weight (IsSuppLePred2 p n m) I := by
    intro d hd
    rw [polynomial_rings_eq_lem_1388, polynomial_rings_eq_lem_1388]
    exact hI d hd
  have hC : ∀ b, matrix_linear_prop_of_mvpoly_poly_lem_16 p m a (C b) = C b := fun b => by simp [matrix_linear_prop_of_mvpoly_poly_lem_16]
  have h_abs_hyp_36 : ∀ d ∈ P.support, (matrix_linear_prop_of_mvpoly_poly_lem_16 p m a (monomial d (P.coeff d))).coeff I =
      if d = I then P.coeff d * d.prod fun v k => (a v.1.1 v.1.1 ^ p ^ v.1.2) ^ k else 0 := by
    intro d hd
    rw [← mul_one (P.coeff d), ← C_mul_monomial, map_mul, hC, coeff_C_mul,
      (polynomial_rings_eq_of_mvpoly_poly_lem_632 _ (matrix_linear_prop_of_mvpoly_poly_lem_16 p m a) _ hX d).coeff_eq_of_mvpoly_poly_lem_10 _ (hle d hd), mul_one, mul_ite, mul_zero]
  conv_lhs => rw [as_sum P]
  rw [map_sum, coeff_sum, Finset.sum_congr rfl h_abs_hyp_36, Finset.sum_ite_eq', prod_eq_lem_418]
  split_ifs with h
  · ring
  · simp only [mem_support_iff, not_not] at h
    rw [h, mul_zero]

end Arithmetic2.V.WittSubspaceNs66

end

end

section

namespace Arithmetic2.V.WittSubspaceNs66

theorem core_arithmetic_eq_lem_16344 : IsCoreArithmeticLePred296 := core_arithmetic_le_lem_5918

theorem core_arithmetic_eq_lem_14974 : IsPrimeLePred66 := abs_eq_lem_44

theorem IsPrimeSpectrumIdealNormIdealExistsPred18 : IsComputableCardExistsPred :=
  combinatorics_graph_eq_lem_5704
    (fun p _ => Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.core_arithmetic_eq_lem_16382 p (Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.prime_ne_zero_lem_16 p)
      (Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.prime_eq_lem_100 p) (Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.prime_eq_lem_168 p))
    core_arithmetic_eq_lem_14974

theorem core_arithmetic_eq_lem_9532 : IsWittMvpolyPolyExistsPred18 := abs_exists_lem_430

theorem core_arithmetic_eq_lem_2700 : IsWittMvpolyPolyExistsPred44 :=
  core_arithmetic_eq_lem_4166
    (fun p _ K _ _ => ⟨Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.prime_prop_lem_6 p K,
      Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.prime_prop_lem_24 p K Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.coeffNatDegSumDef_18,
      Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.prime_prop_lem_38 p K (Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.prime_lt_lem_12 p) Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.coeffNatDegSumDef_18,
      Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.prime_prop_lem_16 p K (Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.prime_lt_lem_12 p) Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.coeffNatDegSumDef_18⟩)
    IsPrimeSpectrumIdealNormIdealExistsPred18 core_arithmetic_eq_lem_9532

theorem core_arithmetic_eq_lem_6650 : IsPrimeEqPred86 := witt_subspace_eq_lem_1420

theorem core_arithmetic_eq_lem_12830 : IsWittTeichmullerMvpolyEqPred := sum_lt_lem_110

theorem core_arithmetic_eq_lem_25692 : IsWittMvpolyPolyExistsPred8 := witt_deriv_coeff_eq_lem core_arithmetic_eq_lem_12830

theorem core_arithmetic_eq_lem_23128 : WittSubspaceWeightNs4 := core_arithmetic_eq_lem_16986 core_arithmetic_eq_lem_25692

theorem core_arithmetic_eq_lem_2864 : PolynomialRingsNs112 := witt_subspace_eq_lem_1558 core_arithmetic_eq_lem_12830 core_arithmetic_eq_lem_6650

theorem core_arithmetic_eq_lem_2056 : IsWittMvpolyPolyNeZeroPred := witt_subspace_eq_lem_1914 core_arithmetic_eq_lem_12830 core_arithmetic_eq_lem_6650 core_arithmetic_eq_lem_25692

theorem IsPolynomialRingsLePred192 : CoreArithmeticNs3920 := polynomial_rings_lt_lem_138

theorem core_arithmetic_eq_lem_1348 : WittSubspaceWeightsNs6 := witt_subspace_eq_lem_3448 core_arithmetic_eq_lem_12830 core_arithmetic_eq_lem_6650

theorem core_arithmetic_eq_lem_1178 : WittSubspaceHelpersNs :=
  witt_subspace_eq_lem_172 core_arithmetic_eq_lem_2864 core_arithmetic_eq_lem_2056 IsPolynomialRingsLePred192 core_arithmetic_eq_lem_1348

end Arithmetic2.V.WittSubspaceNs66

end
