import Proofs.WittSubspace.WittSubspaceNs66DefsPrime202Part2
import Proofs.WittSubspace.WittSubspaceNs66DefsPoly94
import Proofs.WittSubspace.WittSubspaceWeightNs4WeightWittSubspaceLePart3
import Proofs.ArtinGalois.WittSubspaceNs66KeyMvpolyPolyWittPart2

section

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

end

end

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

section SchemesCurvesNs798
variable {F Ω V : Type}

private def mvpolyPolyDef_1102 [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F) :
    MvPolynomial V Ω →+ MvPolynomial V F where
  toFun := AddMonoidAlgebra.map l.toAddMonoidHom
  map_zero' := AddMonoidAlgebra.map_zero _
  map_add' := AddMonoidAlgebra.map_add _

private theorem coeff_eq_of_mvpoly_poly_lem_368 [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (q : MvPolynomial V Ω) (n : V →₀ ℕ) : (mvpolyPolyDef_1102 l q).coeff n = l (q.coeff n) :=
  rfl

private theorem matrix_linear_eq_of_mvpoly_poly_lem_396 [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (c : MvPolynomial V Ω) (g : MvPolynomial V F) :
    mvpolyPolyDef_1102 l (c * map (algebraMap F Ω) g) = mvpolyPolyDef_1102 l c * g := by
  classical
  ext n
  rw [coeff_eq_of_mvpoly_poly_lem_368, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_map, coeff_eq_of_mvpoly_poly_lem_368, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul,
    mul_comm]

open Classical in
private theorem matrix_linear_prop_of_mvpoly_poly_lem_436 [Field F] [Field Ω] [Algebra F Ω] (q : MvPolynomial V Ω) :
    let b := Module.Basis.ofVectorSpace F Ω
    q = ∑ k ∈ q.support.biUnion fun n => (b.repr (q.coeff n)).support,
      C (b k) * map (algebraMap F Ω) (mvpolyPolyDef_1102 (b.coord k) q) := by
  intro b
  ext n
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_map, coeff_eq_of_mvpoly_poly_lem_368, Module.Basis.coord_apply]
  have hsub : (b.repr (q.coeff n)).support ⊆
      q.support.biUnion fun n => (b.repr (q.coeff n)).support := by
    by_cases hn : n ∈ q.support
    · exact Finset.subset_biUnion_of_mem (fun n => (b.repr (q.coeff n)).support) hn
    · rw [notMem_support_iff.mp hn, map_zero, Finsupp.support_zero]
      exact Finset.empty_subset _
  conv_lhs => rw [← b.linearCombination_repr (q.coeff n), Finsupp.linearCombination_apply]
  rw [Finsupp.sum_of_support_subset _ hsub (fun i a => a • b i) fun i _ => zero_smul F (b i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, mul_comm]

open Classical in
private theorem mvpoly_poly_ideal_ne_zero_lem_6 [Field F] [Field Ω] [Algebra F Ω]
    (S : Set (MvPolynomial V F)) (f₀ : MvPolynomial V F) (s : MvPolynomial V Ω) (a : V → Ω)
    (hs : eval a s ≠ 0)
    (hmem : s * map (algebraMap F Ω) f₀ ∈ Ideal.span (map (algebraMap F Ω) '' S)) :
    ∃ q : MvPolynomial V F, eval a (map (algebraMap F Ω) q) ≠ 0 ∧ q * f₀ ∈ Ideal.span S := by
  set b := Module.Basis.ofVectorSpace F Ω
  have hk : ∃ k, eval a (map (algebraMap F Ω) (mvpolyPolyDef_1102 (b.coord k) s)) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hs
    rw [matrix_linear_prop_of_mvpoly_poly_lem_436 (F := F) s, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_mul, h k, mul_zero]
  obtain ⟨k, hk⟩ := hk
  refine ⟨mvpolyPolyDef_1102 (b.coord k) s, hk, ?_⟩
  rw [← Ideal.submodule_span_eq] at hmem
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hmem
  rw [← matrix_linear_eq_of_mvpoly_poly_lem_396, ← hc, map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [smul_eq_mul, matrix_linear_eq_of_mvpoly_poly_lem_396]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (ht i.2))

end SchemesCurvesNs798

section InfPlaceFinPlaceFinrankStruct12
variable {R F Ω V : Type} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  [Field Ω] [Algebra F Ω]

omit [IsDomain R] [IsFractionRing R F] in
private theorem mvpoly_poly_exists_of_coeff_lem_2 (b : R) (q : MvPolynomial V F)
    (hq : ∀ y ∈ q.coeffs, IsLocalization.IsInteger R (b • y)) :
    ∃ q' : MvPolynomial V R, map (algebraMap R F) q' = C (algebraMap R F b) * q := by
  have hr : C (algebraMap R F b) * q ∈ Set.range (map (algebraMap R F)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hy
    rw [mem_support_iff, coeff_C_mul] at hn
    rw [coeff_C_mul]
    have matrix_linear_lt_lem_254 : q.coeff n ∈ q.coeffs :=
      coeff_mem_coeffs n (right_ne_zero_of_mul hn)
    obtain ⟨r, hr⟩ := hq _ matrix_linear_lt_lem_254
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  exact hr

open Classical in
private theorem mvpoly_poly_ideal_ne_zero_lem_2 (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
    (q : MvPolynomial V F) (a : V → Ω) (hq : eval a (map (algebraMap F Ω) q) ≠ 0)
    (hmem : q * map (algebraMap R F) f₀ ∈ Ideal.span (map (algebraMap R F) '' S)) :
    ∃ t : MvPolynomial V R, eval a (map ((algebraMap F Ω).comp (algebraMap R F)) t) ≠ 0 ∧
      t * f₀ ∈ Ideal.span S := by
  rw [← Ideal.submodule_span_eq] at hmem
  obtain ⟨u, hu, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hmem
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    ((insert q (Finset.univ.image c)).biUnion fun y => y.coeffs)
  have hint : ∀ y ∈ insert q (Finset.univ.image c), ∃ y' : MvPolynomial V R,
      map (algebraMap R F) y' = C (algebraMap R F b) * y := fun y hy =>
    mvpoly_poly_exists_of_coeff_lem_2 (b : R) y fun z hz => hb z (Finset.mem_biUnion.mpr ⟨y, hy, hz⟩)
  obtain ⟨t, ht⟩ := hint q (Finset.mem_insert_self _ _)
  choose c' hc' using fun i => hint (c i)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ i)))
  have polynomial_rings_eq_lem_496 : algebraMap R F b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (nonZeroDivisors.coe_ne_zero b)
  refine ⟨t, ?_, ?_⟩
  · rw [← map_map, ht, map_mul, map_C, map_mul, eval_C]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap F Ω).injective).mpr polynomial_rings_eq_lem_496) hq
  · have heq : t * f₀ = ∑ i, c' i * (i : MvPolynomial V R) := by
      apply map_injective _ (IsFractionRing.injective R F)
      rw [map_mul, ht, map_sum, mul_assoc, ← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hc' i, smul_eq_mul, mul_assoc]
    rw [heq]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (hu i.2))

end InfPlaceFinPlaceFinrankStruct12

open Classical in
private theorem mvpoly_poly_ideal_ne_zero_lem_8 {R Ω V : Type} [CommRing R] [IsDomain R] [Field Ω]
    (e : R →+* Ω) (he : Function.Injective e) (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
    (s : MvPolynomial V Ω) (a : V → Ω) (hs : eval a s ≠ 0)
    (hmem : s * map e f₀ ∈ Ideal.span (map e '' S)) :
    ∃ t : MvPolynomial V R, eval a (map e t) ≠ 0 ∧ t * f₀ ∈ Ideal.span S := by
  let _ : Algebra (FractionRing R) Ω := (IsFractionRing.lift he).toAlgebra
  have hcomp : (algebraMap (FractionRing R) Ω).comp (algebraMap R (FractionRing R)) = e :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap he r
  have mvpoly_poly_coeff_eq_lem_106 : ∀ q : MvPolynomial V R, map e q =
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := fun q => by
    rw [map_map, hcomp]
  have h_eq_hyp_9734 : ⇑(map e : MvPolynomial V R →+* MvPolynomial V Ω) = fun q =>
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := funext mvpoly_poly_coeff_eq_lem_106
  rw [mvpoly_poly_coeff_eq_lem_106, h_eq_hyp_9734] at hmem
  obtain ⟨q, hq, h_mem_hyp_2904⟩ := mvpoly_poly_ideal_ne_zero_lem_6
    (map (algebraMap R (FractionRing R)) '' S) _ s a hs (by simpa only [Set.image_image] using hmem)
  obtain ⟨t, ht, h_step_hyp_22414⟩ := mvpoly_poly_ideal_ne_zero_lem_2 S f₀ q a hq h_mem_hyp_2904
  exact ⟨t, by rwa [hcomp] at ht, h_step_hyp_22414⟩

section Variables
variable {m : ℕ} {K ι : Type} [Field K] (T : Finset ι)

private def matrixLinearDef_1420 (v : ConvexMeasureNs106 fun _ : ι => m + 1) (h : v.1.1 ∈ T) : ConvexMeasureNs106 fun _ : T => m + 1 :=
  ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩

private def mvpolyPolyDef_700 (w : ConvexMeasureNs106 fun _ : T => m + 1) : ConvexMeasureNs106 fun _ : ι => m + 1 :=
  ⟨(w.1.1.1, w.1.2), w.2⟩

private def mvpolyPolyDef_1170 [DecidableEq ι] :
    MvPolynomial (ConvexMeasureNs106 fun _ : ι => m + 1) K →ₐ[K]
      MvPolynomial (ConvexMeasureNs106 fun _ : ι => m + 1) (MvPolynomial (ConvexMeasureNs106 fun _ : T => m + 1) K) :=
  aeval fun v => if h : v.1.1 ∈ T then C (X (matrixLinearDef_1420 T v h)) else X v

private def mvpolyPolyDef_1322 :
    MvPolynomial (ConvexMeasureNs106 fun _ : ι => m + 1) (MvPolynomial (ConvexMeasureNs106 fun _ : T => m + 1) K) →+*
      MvPolynomial (ConvexMeasureNs106 fun _ : ι => m + 1) K :=
  eval₂Hom (rename (mvpolyPolyDef_700 T)).toRingHom X

private theorem matrix_linear_eq_of_mvpoly_poly_lem_570 [DecidableEq ι] (q : MvPolynomial (ConvexMeasureNs106 fun _ : ι => m + 1) K) :
    mvpolyPolyDef_1322 T (mvpolyPolyDef_1170 T q) = q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [mvpolyPolyDef_1170, mvpolyPolyDef_1322, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [mvpolyPolyDef_1170, mvpolyPolyDef_1322, aeval_X, h, dite_true, coe_eval₂Hom, eval₂_C]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
      rfl
    · simp [mvpolyPolyDef_1170, mvpolyPolyDef_1322, h]

end Variables

private theorem ideal_eq_lem_354 {p : ℕ} {ι : Type} (K : Type) [Field K] (d : ι → ℕ) {S : Type} [CommRing S]
    [Algebra K S] (z : ArtinGaloisNs1088 p ι S) (v : ConvexMeasureNs106 d) : ev K d z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

private theorem matrix_linear_eq_of_mvpoly_poly_lem_418 {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω]
    [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : ArtinGaloisNs1088 p ι Ω)
    (q : MvPolynomial (ConvexMeasureNs106 fun _ : ι => m + 1) K) :
    mvpolyPolyDef_1300 T x q =
      map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (mvpolyPolyDef_1170 T q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [mvpolyPolyDef_1300, mvpolyPolyDef_1170, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [mvpolyPolyDef_1300, mvpolyPolyCoeffDef_38, aeval_X, h, ↓reduceIte, AlgHom.toRingHom_eq_coe,
        mvpolyPolyDef_1170, matrixLinearDef_1420, ↓reduceDIte, map_C, RingHom.coe_coe, C_inj]
      exact (ideal_eq_lem_354 K (fun _ : T => m + 1) (fun l => x l) ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩).symm
    · simp [mvpolyPolyDef_1300, mvpolyPolyDef_1170, h]

private theorem matrix_linear_eq_of_mvpoly_poly_lem_374 {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (T : Finset ι) (x : ArtinGaloisNs1088 p ι Ω)
    (u : MvPolynomial (ConvexMeasureNs106 fun _ : ι => m + 1) (MvPolynomial (ConvexMeasureNs106 fun _ : T => m + 1) K)) :
    ev K (fun _ : ι => m + 1) x (mvpolyPolyDef_1322 T u) =
      eval (mvpolyPolyCoeffDef_38 x) (map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom u) := by
  induction u using MvPolynomial.induction_on with
  | C r =>
    have hr : (ev K (fun _ : ι => m + 1) x).comp (rename (mvpolyPolyDef_700 T)) =
        ev K (fun _ : T => m + 1) fun l => x l := by
      apply MvPolynomial.algHom_ext
      intro w
      simp only [AlgHom.comp_apply, rename_X, ideal_eq_lem_354]
      rfl
    simp only [mvpolyPolyDef_1322, coe_eval₂Hom, eval₂_C, map_C, eval_C]
    exact DFunLike.congr_fun hr r
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    simp [mvpolyPolyDef_1322, ev, mvpolyPolyCoeffDef_38]

theorem matrix_linear_eq_lem_8242 : IsMvpolyPolyIdealExistsPred68 := by
  intro p _ m K Ω ι _ _ _ _ T x hInj G f s hs hmem
  obtain ⟨t, ht, h_step_hyp_22414⟩ := mvpoly_poly_ideal_ne_zero_lem_8
    (ev K (fun _ : T => m + 1) fun l => x l).toRingHom hInj (mvpolyPolyDef_1170 T '' G) (mvpolyPolyDef_1170 T f) s
    (mvpolyPolyCoeffDef_38 x) hs (by
      have h_eq_hyp_9734 : ⇑(mvpolyPolyDef_1300 T x) = fun q =>
          map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (mvpolyPolyDef_1170 T q) :=
        funext (matrix_linear_eq_of_mvpoly_poly_lem_418 T x)
      rw [h_eq_hyp_9734] at hmem
      simpa only [Set.image_image] using hmem)
  refine ⟨mvpolyPolyDef_1322 T t, ?_, ?_⟩
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_374]
    exact ht
  · have h := Ideal.mem_map_of_mem (mvpolyPolyDef_1322 T) h_step_hyp_22414
    rw [Ideal.map_span, Set.image_image] at h
    simp only [matrix_linear_eq_of_mvpoly_poly_lem_570, Set.image_id'] at h
    rwa [map_mul, matrix_linear_eq_of_mvpoly_poly_lem_570] at h

end Arithmetic2.V.WittSubspaceNs66

end

end

section

namespace Arithmetic2.V.WittSubspaceNs66

theorem core_arithmetic_eq_lem_16986 : IsWittSubspaceEqPred846 :=
  artin_galois_eq_lem_5338 witt_subspace_eq_lem_506 matrix_linear_eq_lem_8242

end Arithmetic2.V.WittSubspaceNs66

end
