module
public import Proofs.WittVector.WittMvpolyMatrix23

@[expose] public section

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
