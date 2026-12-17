import Proofs.WittVector.WittMvpolyMatrix83
import Proofs.WittVector.WittMvpolyMatrix81
import Proofs.WittVector.WittDerivationMvpoly17
import Proofs.WittVector.WittDerivationMvpoly16

section

noncomputable section

namespace aux_sym_5167.V.AuxNs391

open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)

section Weight

variable {σ τ S : Type} [CommRing S] (wt : σ → ℕ)

private def mvpolyFinsuppDef_3 (n : ℕ) (P : MvPolynomial σ S) : Prop :=
  ∀ a ∈ P.support, n ≤ Finsupp.weight wt a

private lemma mvpoly_lem_162 (n : ℕ) : mvpolyFinsuppDef_3 wt n (0 : MvPolynomial σ S) := by
  simp [mvpolyFinsuppDef_3]

private lemma of_mvpoly_lem_211 {n : ℕ} {P Q : MvPolynomial σ S} (hP : mvpolyFinsuppDef_3 wt n P)
    (hQ : mvpolyFinsuppDef_3 wt n Q) : mvpolyFinsuppDef_3 wt n (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (support_add ha) with h | h
  exacts [hP a h, hQ a h]

private lemma of_mvpoly_lem_360 {n n' : ℕ} (h : n ≤ n') {P : MvPolynomial σ S}
    (hP : mvpolyFinsuppDef_3 wt n' P) : mvpolyFinsuppDef_3 wt n P :=
  fun a ha => h.trans (hP a ha)

private lemma of_mvpoly_lem_450 {n n' : ℕ} {P Q : MvPolynomial σ S} (hP : mvpolyFinsuppDef_3 wt n P)
    (hQ : mvpolyFinsuppDef_3 wt n' Q) : mvpolyFinsuppDef_3 wt (n + n') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [map_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)

private lemma sum_mem_of_mvpoly_finset_lem_17 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ S) {n : ℕ}
    (h : ∀ i ∈ s, mvpolyFinsuppDef_3 wt n (f i)) : mvpolyFinsuppDef_3 wt n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_lem_162 wt n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact of_mvpoly_lem_211 wt (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private lemma of_mvpoly_lem_343 {n : ℕ} {P : MvPolynomial σ S}
    (h : IsWeightedHomogeneous wt P n) : mvpolyFinsuppDef_3 wt n P :=
  fun _ ha => (h (mem_support_iff.1 ha)).ge

private lemma eq_zero_of_mvpoly_lem_16 {n : ℕ} {P : MvPolynomial σ S} (h : mvpolyFinsuppDef_3 wt (n + 1) P) :
    weightedHomogeneousComponent wt n P = 0 := by
  classical
  ext d
  by_cases hd : Finsupp.weight wt d = n
  · have hP : P.coeff d = 0 := by
      by_contra aux_sym_8036
      have := h d (mem_support_iff.2 aux_sym_8036)
      omega
    simp [coeff_weightedHomogeneousComponent, hd, hP]
  · simp [coeff_weightedHomogeneousComponent, hd]

private def AuxNs5183 (n : ℕ) (P Q : MvPolynomial σ S) : Prop :=
  IsWeightedHomogeneous wt Q n ∧ mvpolyFinsuppDef_3 wt (n + 1) (P - Q)

private lemma AuxNs5183.aux_sym_325 {n : ℕ} {P Q : MvPolynomial σ S} (h : AuxNs5183 wt n P Q) :
    mvpolyFinsuppDef_3 wt n P := by
  have := of_mvpoly_lem_211 wt (of_mvpoly_lem_343 wt h.1) (of_mvpoly_lem_360 wt n.le_succ h.2)
  simpa using this

private lemma AuxNs5183.mul {n n' : ℕ} {P Q P' Q' : MvPolynomial σ S} (h : AuxNs5183 wt n P Q)
    (h' : AuxNs5183 wt n' P' Q') : AuxNs5183 wt (n + n') (P * P') (Q * Q') := by
  refine ⟨h.1.mul h'.1, ?_⟩
  have e : P * P' - Q * Q' = (P - Q) * P' + Q * (P' - Q') := by ring
  rw [e]
  refine of_mvpoly_lem_211 wt ?_ ?_
  · exact of_mvpoly_lem_360 wt (by omega) (of_mvpoly_lem_450 wt h.2 (h'.aux_sym_325 wt))
  · exact of_mvpoly_lem_360 wt (by omega) (of_mvpoly_lem_450 wt (of_mvpoly_lem_343 wt h.1) h'.2)

private lemma AuxNs5183.pow {n : ℕ} {P Q : MvPolynomial σ S} (h : AuxNs5183 wt n P Q) (k : ℕ) :
    AuxNs5183 wt (k * n) (P ^ k) (Q ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact ⟨isWeightedHomogeneous_one S wt, by rw [sub_self]; exact mvpoly_lem_162 wt _⟩
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul wt h

variable (aux_sym_9956 : τ → ℕ)

private lemma finsupp_of_mvpoly_alg_hom_lem_2 (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, AuxNs5183 aux_sym_9956 (wt v) (f (X v)) (g (X v))) (a : σ →₀ ℕ) (c : S) :
    AuxNs5183 aux_sym_9956 (Finsupp.weight wt a) (f (monomial a c)) (g (monomial a c)) := by
  induction a using Finsupp.induction with
  | zero =>
    simp only [map_zero, monomial_zero', algHom_C, algebraMap_eq]
    exact ⟨isWeightedHomogeneous_C aux_sym_9956 c, by rw [sub_self]; exact mvpoly_lem_162 aux_sym_9956 _⟩
  | single_add v k a _ _ ih =>
    rw [monomial_single_add, map_mul, map_mul, map_pow, map_pow, map_add, Finsupp.weight_single,
      smul_eq_mul]
    exact ((hX v).pow aux_sym_9956 k).mul aux_sym_9956 ih

private lemma of_mvpoly_alg_hom_lem_17 (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, AuxNs5183 aux_sym_9956 (wt v) (f (X v)) (g (X v))) {n : ℕ} (a : σ →₀ ℕ) (c : S)
    (ha : n ≤ Finsupp.weight wt a) :
    mvpolyFinsuppDef_3 aux_sym_9956 n (f (monomial a c)) ∧ weightedHomogeneousComponent aux_sym_9956 n (f (monomial a c)) =
      g (weightedHomogeneousComponent wt n (monomial a c)) := by
  classical
  have hc := finsupp_of_mvpoly_alg_hom_lem_2 wt aux_sym_9956 f g hX a c
  refine ⟨of_mvpoly_lem_360 aux_sym_9956 ha (hc.aux_sym_325 aux_sym_9956), ?_⟩
  rcases ha.eq_or_lt with h | h
  · rw [weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_monomial wt a c h.symm)]
    rw [← h] at hc
    have e : f (monomial a c) = g (monomial a c) + (f (monomial a c) - g (monomial a c)) := by
      ring
    rw [e, map_add, weightedHomogeneousComponent_eq_self hc.1, eq_zero_of_mvpoly_lem_16 aux_sym_9956 hc.2,
      add_zero]
  · rw [weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial wt a c rfl)),
]
    simp only [h.ne, ↓reduceIte, map_zero]
    exact eq_zero_of_mvpoly_lem_16 aux_sym_9956 (of_mvpoly_lem_360 aux_sym_9956 h (hc.aux_sym_325 aux_sym_9956))

private lemma eq_of_mvpoly_alg_hom_lem_5 (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, AuxNs5183 aux_sym_9956 (wt v) (f (X v)) (g (X v))) {n : ℕ} {P : MvPolynomial σ S}
    (hP : mvpolyFinsuppDef_3 wt n P) :
    mvpolyFinsuppDef_3 aux_sym_9956 n (f P) ∧
      weightedHomogeneousComponent aux_sym_9956 n (f P) = g (weightedHomogeneousComponent wt n P) := by
  classical
  rw [P.as_sum]
  simp only [map_sum]
  exact ⟨sum_mem_of_mvpoly_finset_lem_17 aux_sym_9956 _ _ fun a ha => (of_mvpoly_alg_hom_lem_17 wt aux_sym_9956 f g hX a _ (hP a ha)).1,
    Finset.sum_congr rfl fun a ha => (of_mvpoly_alg_hom_lem_17 wt aux_sym_9956 f g hX a _ (hP a ha)).2⟩

end Weight

private lemma coeff_eq_of_witt_lem_23 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ)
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

private lemma witt_coeff_of_ring_hom_lem {p : ℕ} [Fact p.Prime] {m : ℕ} {S ι κ : Type} [CommRing S]
    (x : aux_sym_3628 p ι S) (x' : aux_sym_3628 p ι (AuxStruct4 S fun _ : κ => m + 1))
    (φ : AuxStruct4 S (fun _ : ι => m + 1) →+* AuxStruct4 S fun _ : κ => m + 1) (hC : ∀ s, φ (C s) = C s)
    (h_step_12402 : ∀ v : aux_sym_384 (fun _ : ι => m + 1),
      φ (X v) = (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2)
    (l : ι) (j : ℕ) (hj : j < m + 1) :
    (WittVector.map φ (WittVector.map C (x l) + aux_sym_3790 p (fun _ : ι => m + 1) S l)).coeff j =
      (x' l).coeff j := by
  have hA : WittVector.map φ (WittVector.map C (x l)) = WittVector.map C (x l) :=
    WittVector.ext fun n => by simp [WittVector.map_coeff, hC]
  have e : x' l = WittVector.map C (x l) + (x' l - WittVector.map C (x l)) := by ring
  rw [map_add, hA, e]
  refine coeff_eq_of_witt_lem_23 (m + 1) _ _ _ (fun i hi => ?_) j hj
  simp only [WittVector.map_coeff, aux_sym_3790, WittVector.coeff_mk, hi, ↓reduceDIte]
  exact h_step_12402 ⟨(l, i), hi⟩

theorem aux_lem_13316 : primeDef_129 := by
  intro p _ m K S ι κ _ _ _ _ Q x J x' w hQ aux_sym_8385
  let φ : AuxStruct4 S (fun _ : ι => m + 1) →ₐ[S] AuxStruct4 S fun _ : κ => m + 1 :=
    aeval fun v => (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2
  have aux_sym_398 : ev K _ x' Q = φ (shift p m x Q) := by
    have h1 : φ (shift p m x Q) = (φ.restrictScalars K) (shift p m x Q) := rfl
    rw [h1, shift, aux_eq_lem_16167]
    unfold ev
    congr 2
    funext v
    exact (witt_coeff_of_ring_hom_lem x x' φ (fun s => by simp [φ]) (fun v => by simp [φ]) v.1.1 v.1.2
      v.2).symm
  have hX : ∀ v : aux_sym_384 (fun _ : ι => m + 1),
      AuxNs5183 (fun v : aux_sym_384 (fun _ : κ => m + 1) => aux_sym_8158 p m v.1.2) (aux_sym_8158 p m v.1.2)
        (φ (X v)) (aux_sym_378 p m J (X v)) := by
    intro v
    refine ⟨?_, ?_⟩
    · simp only [aux_sym_378, aeval_X]
      exact IsWeightedHomogeneous.sum _ _ _ fun k _ =>
        (isWeightedHomogeneous_X S (fun v : aux_sym_384 (fun _ : κ => m + 1) => aux_sym_8158 p m v.1.2)
          _).C_mul _
    · change AuxNs4698 p m (aux_sym_8158 p m v.1.2 + 1) (φ (X v) - aux_sym_378 p m J (X v))
      simpa [φ, aeval_X] using aux_sym_8385 v
  rw [aux_sym_398]
  exact eq_of_mvpoly_alg_hom_lem_5 (fun v : aux_sym_384 (fun _ : ι => m + 1) => aux_sym_8158 p m v.1.2) _ φ (aux_sym_378 p m J)
    hX hQ

end aux_sym_5167.V.AuxNs391

end

end

section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450

section AuxNs5668
variable {F Ω V : Type}

private def mvpolyLinearMapDef_5 [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F) :
    MvPolynomial V Ω →+ MvPolynomial V F where
  toFun := AddMonoidAlgebra.map l.toAddMonoidHom
  map_zero' := AddMonoidAlgebra.map_zero _
  map_add' := AddMonoidAlgebra.map_add _

private theorem coeff_eq_of_mvpoly_linear_map_lem_9 [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (q : MvPolynomial V Ω) (n : V →₀ ℕ) : (mvpolyLinearMapDef_5 l q).coeff n = l (q.coeff n) :=
  rfl

private theorem alg_hom_eq_of_mvpoly_linear_map_lem_4 [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (c : MvPolynomial V Ω) (g : MvPolynomial V F) :
    mvpolyLinearMapDef_5 l (c * map (algebraMap F Ω) g) = mvpolyLinearMapDef_5 l c * g := by
  classical
  ext n
  rw [coeff_eq_of_mvpoly_linear_map_lem_9, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_map, coeff_eq_of_mvpoly_linear_map_lem_9, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul,
    mul_comm]

open Classical in
private theorem of_mvpoly_lem_348 [Field F] [Field Ω] [Algebra F Ω] (q : MvPolynomial V Ω) :
    let b := Module.Basis.ofVectorSpace F Ω
    q = ∑ k ∈ q.support.biUnion fun n => (b.repr (q.coeff n)).support,
      C (b k) * map (algebraMap F Ω) (mvpolyLinearMapDef_5 (b.coord k) q) := by
  intro b
  ext n
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_map, coeff_eq_of_mvpoly_linear_map_lem_9, Module.Basis.coord_apply]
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
private theorem mvpoly_ideal_ne_zero_lem_4 [Field F] [Field Ω] [Algebra F Ω]
    (S : Set (MvPolynomial V F)) (f₀ : MvPolynomial V F) (s : MvPolynomial V Ω) (a : V → Ω)
    (hs : eval a s ≠ 0)
    (hmem : s * map (algebraMap F Ω) f₀ ∈ Ideal.span (map (algebraMap F Ω) '' S)) :
    ∃ q : MvPolynomial V F, eval a (map (algebraMap F Ω) q) ≠ 0 ∧ q * f₀ ∈ Ideal.span S := by
  set b := Module.Basis.ofVectorSpace F Ω
  have hk : ∃ k, eval a (map (algebraMap F Ω) (mvpolyLinearMapDef_5 (b.coord k) s)) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hs
    rw [of_mvpoly_lem_348 (F := F) s, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_mul, h k, mul_zero]
  obtain ⟨k, hk⟩ := hk
  refine ⟨mvpolyLinearMapDef_5 (b.coord k) s, hk, ?_⟩
  rw [← Ideal.submodule_span_eq] at hmem
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hmem
  rw [← alg_hom_eq_of_mvpoly_linear_map_lem_4, ← hc, map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [smul_eq_mul, alg_hom_eq_of_mvpoly_linear_map_lem_4]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (ht i.2))

end AuxNs5668

section numberFieldPlaceFinrankDef_59
variable {R F Ω V : Type} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  [Field Ω] [Algebra F Ω]

omit [IsDomain R] [IsFractionRing R F] in
private theorem aux_lem_5597 (b : R) (q : MvPolynomial V F)
    (hq : ∀ y ∈ q.coeffs, IsLocalization.IsInteger R (b • y)) :
    ∃ q' : MvPolynomial V R, map (algebraMap R F) q' = C (algebraMap R F b) * q := by
  have hr : C (algebraMap R F b) * q ∈ Set.range (map (algebraMap R F)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hy
    rw [mem_support_iff, coeff_C_mul] at hn
    rw [coeff_C_mul]
    have aux_sym_5980 : q.coeff n ∈ q.coeffs :=
      coeff_mem_coeffs n (right_ne_zero_of_mul hn)
    obtain ⟨r, hr⟩ := hq _ aux_sym_5980
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  exact hr

open Classical in
private theorem mvpoly_ideal_ne_zero_lem (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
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
    aux_lem_5597 (b : R) y fun z hz => hb z (Finset.mem_biUnion.mpr ⟨y, hy, hz⟩)
  obtain ⟨t, ht⟩ := hint q (Finset.mem_insert_self _ _)
  choose c' hc' using fun i => hint (c i)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ i)))
  have aux_sym_989 : algebraMap R F b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (nonZeroDivisors.coe_ne_zero b)
  refine ⟨t, ?_, ?_⟩
  · rw [← map_map, ht, map_mul, map_C, map_mul, eval_C]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap F Ω).injective).mpr aux_sym_989) hq
  · have heq : t * f₀ = ∑ i, c' i * (i : MvPolynomial V R) := by
      apply map_injective _ (IsFractionRing.injective R F)
      rw [map_mul, ht, map_sum, mul_assoc, ← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hc' i, smul_eq_mul, mul_assoc]
    rw [heq]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (hu i.2))

end numberFieldPlaceFinrankDef_59

open Classical in
private theorem mvpoly_ideal_ne_zero_of_ring_hom_lem {R Ω V : Type} [CommRing R] [IsDomain R] [Field Ω]
    (e : R →+* Ω) (he : Function.Injective e) (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
    (s : MvPolynomial V Ω) (a : V → Ω) (hs : eval a s ≠ 0)
    (hmem : s * map e f₀ ∈ Ideal.span (map e '' S)) :
    ∃ t : MvPolynomial V R, eval a (map e t) ≠ 0 ∧ t * f₀ ∈ Ideal.span S := by
  let _ : Algebra (FractionRing R) Ω := (IsFractionRing.lift he).toAlgebra
  have hcomp : (algebraMap (FractionRing R) Ω).comp (algebraMap R (FractionRing R)) = e :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap he r
  have aux_sym_5060 : ∀ q : MvPolynomial V R, map e q =
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := fun q => by
    rw [map_map, hcomp]
  have h_step_55675 : ⇑(map e : MvPolynomial V R →+* MvPolynomial V Ω) = fun q =>
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := funext aux_sym_5060
  rw [aux_sym_5060, h_step_55675] at hmem
  obtain ⟨q, hq, h_step_37704⟩ := mvpoly_ideal_ne_zero_lem_4
    (map (algebraMap R (FractionRing R)) '' S) _ s a hs (by simpa only [Set.image_image] using hmem)
  obtain ⟨t, ht, h_step_19813⟩ := mvpoly_ideal_ne_zero_lem S f₀ q a hq h_step_37704
  exact ⟨t, by rwa [hcomp] at ht, h_step_19813⟩

section Variables
variable {m : ℕ} {K ι : Type} [Field K] (T : Finset ι)

private def auxDef_12333 (v : aux_sym_384 fun _ : ι => m + 1) (h : v.1.1 ∈ T) : aux_sym_384 fun _ : T => m + 1 :=
  ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩

private def auxDef_6602 (w : aux_sym_384 fun _ : T => m + 1) : aux_sym_384 fun _ : ι => m + 1 :=
  ⟨(w.1.1.1, w.1.2), w.2⟩

private def aux_sym_8958 [DecidableEq ι] :
    MvPolynomial (aux_sym_384 fun _ : ι => m + 1) K →ₐ[K]
      MvPolynomial (aux_sym_384 fun _ : ι => m + 1) (MvPolynomial (aux_sym_384 fun _ : T => m + 1) K) :=
  aeval fun v => if h : v.1.1 ∈ T then C (X (auxDef_12333 T v h)) else X v

private def mvpolyRingHomEvalDef_17 :
    MvPolynomial (aux_sym_384 fun _ : ι => m + 1) (MvPolynomial (aux_sym_384 fun _ : T => m + 1) K) →+*
      MvPolynomial (aux_sym_384 fun _ : ι => m + 1) K :=
  eval₂Hom (rename (auxDef_6602 T)).toRingHom X

private theorem eq_of_mvpoly_lem_276 [DecidableEq ι] (q : MvPolynomial (aux_sym_384 fun _ : ι => m + 1) K) :
    mvpolyRingHomEvalDef_17 T (aux_sym_8958 T q) = q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [aux_sym_8958, mvpolyRingHomEvalDef_17, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [aux_sym_8958, mvpolyRingHomEvalDef_17, aeval_X, h, dite_true, coe_eval₂Hom, eval₂_C]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
      rfl
    · simp [aux_sym_8958, mvpolyRingHomEvalDef_17, h]

end Variables

private theorem aux_lem_23598 {p : ℕ} {ι : Type} (K : Type) [Field K] (d : ι → ℕ) {S : Type} [CommRing S]
    [Algebra K S] (z : aux_sym_3628 p ι S) (v : aux_sym_384 d) : ev K d z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

private theorem of_mvpoly_finset_lem_18 {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω]
    [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : aux_sym_3628 p ι Ω)
    (q : MvPolynomial (aux_sym_384 fun _ : ι => m + 1) K) :
    mvpolyAlgHomFinsetDef_8 T x q =
      map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (aux_sym_8958 T q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [mvpolyAlgHomFinsetDef_8, aux_sym_8958, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [mvpolyAlgHomFinsetDef_8, coeffDef_29, aeval_X, h, ↓reduceIte, AlgHom.toRingHom_eq_coe,
        aux_sym_8958, auxDef_12333, ↓reduceDIte, map_C, RingHom.coe_coe, C_inj]
      exact (aux_lem_23598 K (fun _ : T => m + 1) (fun l => x l) ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩).symm
    · simp [mvpolyAlgHomFinsetDef_8, aux_sym_8958, h]

private theorem eval_of_mvpoly_finset_lem_2 {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (T : Finset ι) (x : aux_sym_3628 p ι Ω)
    (u : MvPolynomial (aux_sym_384 fun _ : ι => m + 1) (MvPolynomial (aux_sym_384 fun _ : T => m + 1) K)) :
    ev K (fun _ : ι => m + 1) x (mvpolyRingHomEvalDef_17 T u) =
      eval (coeffDef_29 x) (map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom u) := by
  induction u using MvPolynomial.induction_on with
  | C r =>
    have hr : (ev K (fun _ : ι => m + 1) x).comp (rename (auxDef_6602 T)) =
        ev K (fun _ : T => m + 1) fun l => x l := by
      apply MvPolynomial.algHom_ext
      intro w
      simp only [AlgHom.comp_apply, rename_X, aux_lem_23598]
      rfl
    simp only [mvpolyRingHomEvalDef_17, coe_eval₂Hom, eval₂_C, map_C, eval_C]
    exact DFunLike.congr_fun hr r
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    simp [mvpolyRingHomEvalDef_17, ev, coeffDef_29]

theorem aux_lem_19505 : mvpolyIdealPrimeDef_6 := by
  intro p _ m K Ω ι _ _ _ _ T x hInj G f s hs hmem
  obtain ⟨t, ht, h_step_19813⟩ := mvpoly_ideal_ne_zero_of_ring_hom_lem
    (ev K (fun _ : T => m + 1) fun l => x l).toRingHom hInj (aux_sym_8958 T '' G) (aux_sym_8958 T f) s
    (coeffDef_29 x) hs (by
      have h_step_55675 : ⇑(mvpolyAlgHomFinsetDef_8 T x) = fun q =>
          map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (aux_sym_8958 T q) :=
        funext (of_mvpoly_finset_lem_18 T x)
      rw [h_step_55675] at hmem
      simpa only [Set.image_image] using hmem)
  refine ⟨mvpolyRingHomEvalDef_17 T t, ?_, ?_⟩
  · rw [eval_of_mvpoly_finset_lem_2]
    exact ht
  · have h := Ideal.mem_map_of_mem (mvpolyRingHomEvalDef_17 T) h_step_19813
    rw [Ideal.map_span, Set.image_image] at h
    simp only [eq_of_mvpoly_lem_276, Set.image_id'] at h
    rwa [map_mul, eq_of_mvpoly_lem_276] at h

end aux_sym_5167.V.AuxNs391

end

end

section

namespace aux_sym_5167.V.AuxNs391

theorem aux_lem_22034 : auxDef_7407 :=
  aux_lem_17108 aux_lem_5072 aux_lem_19505

end aux_sym_5167.V.AuxNs391

end
