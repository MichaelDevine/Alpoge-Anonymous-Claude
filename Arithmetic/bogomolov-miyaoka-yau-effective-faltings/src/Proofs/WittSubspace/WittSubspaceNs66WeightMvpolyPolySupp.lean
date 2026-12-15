module
public import Proofs.WittSubspace.WittSubspaceNs66DefsPrime202

@[expose] public section

noncomputable section

namespace Arithmetic2.V.WittSubspaceNs66

open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)

section Weight

variable {σ τ S : Type} [CommRing S] (wt : σ → ℕ)

private def IsMvpolyPolySuppLePred26 (n : ℕ) (P : MvPolynomial σ S) : Prop :=
  ∀ a ∈ P.support, n ≤ Finsupp.weight wt a

private lemma mvpoly_poly_eq_lem_1398 (n : ℕ) : IsMvpolyPolySuppLePred26 wt n (0 : MvPolynomial σ S) := by
  simp [IsMvpolyPolySuppLePred26]

private lemma witt_subspace_prop_of_mvpoly_poly_lem_160 {n : ℕ} {P Q : MvPolynomial σ S} (hP : IsMvpolyPolySuppLePred26 wt n P)
    (hQ : IsMvpolyPolySuppLePred26 wt n Q) : IsMvpolyPolySuppLePred26 wt n (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (support_add ha) with h | h
  exacts [hP a h, hQ a h]

private lemma witt_subspace_prop_of_mvpoly_poly_lem_272 {n n' : ℕ} (h : n ≤ n') {P : MvPolynomial σ S}
    (hP : IsMvpolyPolySuppLePred26 wt n' P) : IsMvpolyPolySuppLePred26 wt n P :=
  fun a ha => h.trans (hP a ha)

private lemma witt_subspace_prop_of_mvpoly_poly_lem_354 {n n' : ℕ} {P Q : MvPolynomial σ S} (hP : IsMvpolyPolySuppLePred26 wt n P)
    (hQ : IsMvpolyPolySuppLePred26 wt n' Q) : IsMvpolyPolySuppLePred26 wt (n + n') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [map_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)

private lemma sum_mem_of_mvpoly_poly_lem_128 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ S) {n : ℕ}
    (h : ∀ i ∈ s, IsMvpolyPolySuppLePred26 wt n (f i)) : IsMvpolyPolySuppLePred26 wt n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_eq_lem_1398 wt n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact witt_subspace_prop_of_mvpoly_poly_lem_160 wt (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private lemma witt_subspace_prop_of_mvpoly_poly_lem_258 {n : ℕ} {P : MvPolynomial σ S}
    (h : IsWeightedHomogeneous wt P n) : IsMvpolyPolySuppLePred26 wt n P :=
  fun _ ha => (h (mem_support_iff.1 ha)).ge

private lemma witt_subspace_eq_zero_of_mvpoly_poly_lem_30 {n : ℕ} {P : MvPolynomial σ S} (h : IsMvpolyPolySuppLePred26 wt (n + 1) P) :
    weightedHomogeneousComponent wt n P = 0 := by
  classical
  ext d
  by_cases hd : Finsupp.weight wt d = n
  · have hP : P.coeff d = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      have := h d (mem_support_iff.2 coeff_ne_zero_of_val_lem)
      omega
    simp [coeff_weightedHomogeneousComponent, hd, hP]
  · simp [coeff_weightedHomogeneousComponent, hd]

private def CoreArithmeticNs3040 (n : ℕ) (P Q : MvPolynomial σ S) : Prop :=
  IsWeightedHomogeneous wt Q n ∧ IsMvpolyPolySuppLePred26 wt (n + 1) (P - Q)

private lemma CoreArithmeticNs3040.InjSurjStruct {n : ℕ} {P Q : MvPolynomial σ S} (h : CoreArithmeticNs3040 wt n P Q) :
    IsMvpolyPolySuppLePred26 wt n P := by
  have := witt_subspace_prop_of_mvpoly_poly_lem_160 wt (witt_subspace_prop_of_mvpoly_poly_lem_258 wt h.1) (witt_subspace_prop_of_mvpoly_poly_lem_272 wt n.le_succ h.2)
  simpa using this

private lemma CoreArithmeticNs3040.mul {n n' : ℕ} {P Q P' Q' : MvPolynomial σ S} (h : CoreArithmeticNs3040 wt n P Q)
    (h' : CoreArithmeticNs3040 wt n' P' Q') : CoreArithmeticNs3040 wt (n + n') (P * P') (Q * Q') := by
  refine ⟨h.1.mul h'.1, ?_⟩
  have e : P * P' - Q * Q' = (P - Q) * P' + Q * (P' - Q') := by ring
  rw [e]
  refine witt_subspace_prop_of_mvpoly_poly_lem_160 wt ?_ ?_
  · exact witt_subspace_prop_of_mvpoly_poly_lem_272 wt (by omega) (witt_subspace_prop_of_mvpoly_poly_lem_354 wt h.2 (h'.InjSurjStruct wt))
  · exact witt_subspace_prop_of_mvpoly_poly_lem_272 wt (by omega) (witt_subspace_prop_of_mvpoly_poly_lem_354 wt (witt_subspace_prop_of_mvpoly_poly_lem_258 wt h.1) h'.2)

private lemma CoreArithmeticNs3040.pow {n : ℕ} {P Q : MvPolynomial σ S} (h : CoreArithmeticNs3040 wt n P Q) (k : ℕ) :
    CoreArithmeticNs3040 wt (k * n) (P ^ k) (Q ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact ⟨isWeightedHomogeneous_one S wt, by rw [sub_self]; exact mvpoly_poly_eq_lem_1398 wt _⟩
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul wt h

variable (IsArtinGaloisLtPred98 : τ → ℕ)

private lemma witt_subspace_prop_of_mvpoly_poly_lem_128 (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, CoreArithmeticNs3040 IsArtinGaloisLtPred98 (wt v) (f (X v)) (g (X v))) (a : σ →₀ ℕ) (c : S) :
    CoreArithmeticNs3040 IsArtinGaloisLtPred98 (Finsupp.weight wt a) (f (monomial a c)) (g (monomial a c)) := by
  induction a using Finsupp.induction with
  | zero =>
    simp only [map_zero, monomial_zero', algHom_C, algebraMap_eq]
    exact ⟨isWeightedHomogeneous_C IsArtinGaloisLtPred98 c, by rw [sub_self]; exact mvpoly_poly_eq_lem_1398 IsArtinGaloisLtPred98 _⟩
  | single_add v k a _ _ ih =>
    rw [monomial_single_add, map_mul, map_mul, map_pow, map_pow, map_add, Finsupp.weight_single,
      smul_eq_mul]
    exact ((hX v).pow IsArtinGaloisLtPred98 k).mul IsArtinGaloisLtPred98 ih

private lemma witt_subspace_eq_of_mvpoly_poly_lem_294 (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, CoreArithmeticNs3040 IsArtinGaloisLtPred98 (wt v) (f (X v)) (g (X v))) {n : ℕ} (a : σ →₀ ℕ) (c : S)
    (ha : n ≤ Finsupp.weight wt a) :
    IsMvpolyPolySuppLePred26 IsArtinGaloisLtPred98 n (f (monomial a c)) ∧ weightedHomogeneousComponent IsArtinGaloisLtPred98 n (f (monomial a c)) =
      g (weightedHomogeneousComponent wt n (monomial a c)) := by
  classical
  have hc := witt_subspace_prop_of_mvpoly_poly_lem_128 wt IsArtinGaloisLtPred98 f g hX a c
  refine ⟨witt_subspace_prop_of_mvpoly_poly_lem_272 IsArtinGaloisLtPred98 ha (hc.InjSurjStruct IsArtinGaloisLtPred98), ?_⟩
  rcases ha.eq_or_lt with h | h
  · rw [weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_monomial wt a c h.symm)]
    rw [← h] at hc
    have e : f (monomial a c) = g (monomial a c) + (f (monomial a c) - g (monomial a c)) := by
      ring
    rw [e, map_add, weightedHomogeneousComponent_eq_self hc.1, witt_subspace_eq_zero_of_mvpoly_poly_lem_30 IsArtinGaloisLtPred98 hc.2,
      add_zero]
  · rw [weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial wt a c rfl)),
]
    simp only [h.ne, ↓reduceIte, map_zero]
    exact witt_subspace_eq_zero_of_mvpoly_poly_lem_30 IsArtinGaloisLtPred98 (witt_subspace_prop_of_mvpoly_poly_lem_272 IsArtinGaloisLtPred98 h (hc.InjSurjStruct IsArtinGaloisLtPred98))

private lemma witt_subspace_eq_of_mvpoly_poly_lem_160 (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, CoreArithmeticNs3040 IsArtinGaloisLtPred98 (wt v) (f (X v)) (g (X v))) {n : ℕ} {P : MvPolynomial σ S}
    (hP : IsMvpolyPolySuppLePred26 wt n P) :
    IsMvpolyPolySuppLePred26 IsArtinGaloisLtPred98 n (f P) ∧
      weightedHomogeneousComponent IsArtinGaloisLtPred98 n (f P) = g (weightedHomogeneousComponent wt n P) := by
  classical
  rw [P.as_sum]
  simp only [map_sum]
  exact ⟨sum_mem_of_mvpoly_poly_lem_128 IsArtinGaloisLtPred98 _ _ fun a ha => (witt_subspace_eq_of_mvpoly_poly_lem_294 wt IsArtinGaloisLtPred98 f g hX a _ (hP a ha)).1,
    Finset.sum_congr rfl fun a ha => (witt_subspace_eq_of_mvpoly_poly_lem_294 wt IsArtinGaloisLtPred98 f g hX a _ (hP a ha)).2⟩

end Weight

private lemma coeff_eq_of_witt_lem_52 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ)
    (A B B' : WittVector p R) (h : ∀ i < n, B.coeff i = B'.coeff i) (j : ℕ) (hj : j < n) :
    (A + B).coeff j = (A + B').coeff j := by
  have hB : WittVector.truncate n B = WittVector.truncate n B' := by
    ext i
    simp only [WittVector.coeff_truncate]
    exact h i i.2
  have e : WittVector.truncate n (A + B) = WittVector.truncate n (A + B') := by
    rw [map_add, map_add, hB]
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) e
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

private lemma witt_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {m : ℕ} {S ι κ : Type} [CommRing S]
    (x : ArtinGaloisNs1088 p ι S) (x' : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 S fun _ : κ => m + 1))
    (φ : CoreArithmeticNs16 S (fun _ : ι => m + 1) →+* CoreArithmeticNs16 S fun _ : κ => m + 1) (hC : ∀ s, φ (C s) = C s)
    (h_step_hyp_14060 : ∀ v : ConvexMeasureNs106 (fun _ : ι => m + 1),
      φ (X v) = (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2)
    (l : ι) (j : ℕ) (hj : j < m + 1) :
    (WittVector.map φ (WittVector.map C (x l) + threeSiteGhzOrWittVar p (fun _ : ι => m + 1) S l)).coeff j =
      (x' l).coeff j := by
  have hA : WittVector.map φ (WittVector.map C (x l)) = WittVector.map C (x l) :=
    WittVector.ext fun n => by simp [WittVector.map_coeff, hC]
  have e : x' l = WittVector.map C (x l) + (x' l - WittVector.map C (x l)) := by ring
  rw [map_add, hA, e]
  refine coeff_eq_of_witt_lem_52 (m + 1) _ _ _ (fun i hi => ?_) j hj
  simp only [WittVector.map_coeff, threeSiteGhzOrWittVar, WittVector.coeff_mk, hi, ↓reduceDIte]
  exact h_step_hyp_14060 ⟨(l, i), hi⟩

theorem witt_subspace_eq_lem_1420 : IsPrimeEqPred86 := by
  intro p _ m K S ι κ _ _ _ _ Q x J x' w hQ matrixLinearDef_1242
  let φ : CoreArithmeticNs16 S (fun _ : ι => m + 1) →ₐ[S] CoreArithmeticNs16 S fun _ : κ => m + 1 :=
    aeval fun v => (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ev K _ x' Q = φ (shift p m x Q) := by
    have h1 : φ (shift p m x Q) = (φ.restrictScalars K) (shift p m x Q) := rfl
    rw [h1, shift, witt_eq_lem_238]
    unfold ev
    congr 2
    funext v
    exact (witt_eq_of_prime_lem_2 x x' φ (fun s => by simp [φ]) (fun v => by simp [φ]) v.1.1 v.1.2
      v.2).symm
  have hX : ∀ v : ConvexMeasureNs106 (fun _ : ι => m + 1),
      CoreArithmeticNs3040 (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => primeDef_202 p m v.1.2) (primeDef_202 p m v.1.2)
        (φ (X v)) (matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (X v)) := by
    intro v
    refine ⟨?_, ?_⟩
    · simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, aeval_X]
      exact IsWeightedHomogeneous.sum _ _ _ fun k _ =>
        (isWeightedHomogeneous_X S (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => primeDef_202 p m v.1.2)
          _).C_mul _
    · change WittSubspaceWeightNs2 p m (primeDef_202 p m v.1.2 + 1) (φ (X v) - matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (X v))
      simpa [φ, aeval_X] using matrixLinearDef_1242 v
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
  exact witt_subspace_eq_of_mvpoly_poly_lem_160 (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => primeDef_202 p m v.1.2) _ φ (matrix_linear_prop_of_mvpoly_poly_lem_16 p m J)
    hX hQ

end Arithmetic2.V.WittSubspaceNs66
