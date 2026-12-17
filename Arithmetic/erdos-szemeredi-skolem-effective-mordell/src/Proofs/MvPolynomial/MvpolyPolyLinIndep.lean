module
public import Proofs.Derivation.DerivationMvpolyLinIndepDefs

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656

open MvPolynomial AuxNs60

namespace AuxNs6150

private theorem aeval_of_mvpoly_lem_73 {σ R M : Type} [CommSemiring R] [AddCommMonoid M]
    {w : σ → M} {φ : MvPolynomial σ R} (hφ : φ.IsWeightedHomogeneous w 0) (F : Polynomial R) :
    (Polynomial.aeval φ F).IsWeightedHomogeneous w 0 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  rw [smul_eq_C_mul]
  simpa using (isWeightedHomogeneous_C w (F.coeff i)).mul (hφ.pow i)

private theorem poly_alg_hom_eq_zero_of_finset_lem {k A : Type} [Field k] [DecidableEq k] [CommRing A]
    [Algebra k A] {s : Finset k} {ω : k} (hω : ω ∈ s) {r : A}
    (hr : Polynomial.aeval r (Lagrange.nodal s id) = 0) :
    Polynomial.aeval r (Lagrange.basis s id ω) * (r - algebraMap k A ω) = 0 := by
  have h : Lagrange.basis s id ω * (Polynomial.X - Polynomial.C ω) =
      Polynomial.C (Lagrange.nodalWeight s id ω) * Lagrange.nodal s id := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hω, ← Lagrange.nodal_erase_eq_nodal_div hω,
      Lagrange.nodal_eq_mul_nodal_erase hω, id]
    ring
  simpa [hr] using congrArg (Polynomial.aeval r) h

private theorem ideal_aeval_eq_lem {σ S : Type} [CommRing S] (I : Ideal S) (x : σ → S)
    (G : MvPolynomial σ ℤ) :
    Ideal.Quotient.mk I (aeval x G) = aeval (fun l => Ideal.Quotient.mk I (x l)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all

private theorem ideal_aeval_eq_of_mvpoly_lem_9 {σ k S : Type} [Field k] [CommRing S] [Algebra k S] (I : Ideal S)
    (x : σ → S) (G : MvPolynomial σ k) :
    Ideal.Quotient.mk I (aeval x G) = aeval (fun l => Ideal.Quotient.mk I (x l)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all

variable {𝒞 : Cone} {g : ℕ} {𝓗 : aux_sym_3661 𝒞 g} {k : Type} [Field k]

private theorem ideal_of_mvpoly_lem_6 {p : ℕ} {S : Type} [CommRing S] (I : Ideal S) {x : 𝒞.θ ⊕ 𝒞.η → S}
    {δ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ → S} (hδ : mvpolyIdealAlgHomDef_11 p 𝒞.I x δ) :
    mvpolyIdealAlgHomDef_11 p 𝒞.I (fun l => Ideal.Quotient.mk I (x l)) fun G => Ideal.Quotient.mk I (δ G) := by
  refine ⟨⟨fun a b => ?_, fun a b => ?_⟩, fun G hG => by dsimp only; rw [hδ.2 G hG, map_zero]⟩
  · try dsimp only
    rw [hδ.1.map_add, map_sub, map_add, map_mul, map_one, aux_eq_lem_5860]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ideal_aeval_eq_lem]
    try rfl
  · try dsimp only
    rw [hδ.1.map_mul, map_add, map_mul, map_mul, map_pow, map_pow]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ideal_aeval_eq_lem]
    try rfl

private theorem ideal_lem_10 {S : Type} [CommRing S] (I : Ideal S) {x v : 𝒞.θ ⊕ 𝒞.η → S}
    (aux_sym_6589 : aux_sym_3661.AuxNs410 𝒞 x v) :
    aux_sym_3661.AuxNs410 𝒞 (fun l => Ideal.Quotient.mk I (x l)) fun l => Ideal.Quotient.mk I (v l) :=
  fun G hG => by
    have := congrArg (Ideal.Quotient.mk I) (aux_sym_6589 G hG)
    simp only [map_sum, map_mul, ideal_aeval_eq_lem, map_zero] at this
    exact this

private def mvpolyDef_296 {ι : Type} (E : ι → MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) (P : ι → 𝓗.AuxNs1227 k) :
    𝓗.AuxNs1227 k where
  Label := Σ ω, (P ω).Label
  const l f e := E l.1 * (P l.1).const l.2 f e
  lin l f e c := E l.1 * (P l.1).lin l.2 f e c

private theorem aeval_eq_of_mvpoly_lem_173 {ι : Type} (E : ι → MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)
    (P : ι → 𝓗.AuxNs1227 k) {S : Type} [CommRing S] [Algebra k S] (x : 𝒞.θ ⊕ 𝒞.η → S)
    (ξ : 𝒞.θ → S) (l : (mvpolyDef_296 E P).Label) (f : 𝒞.Φ) (e : 𝓗.E) :
    (mvpolyDef_296 E P).aux_sym_42 x ξ l f e = aeval x (E l.1) * (P l.1).aux_sym_42 x ξ l.2 f e := by
  simp only [aux_sym_3661.AuxNs1227.aux_sym_42, mvpolyDef_296, map_mul, mul_add, Finset.mul_sum, mul_assoc]

private theorem lin_indep_aeval_ne_zero_of_mvpoly_lem (𝓗 : aux_sym_3661 𝒞 g) (p : ℕ) [IsAlgClosed k] [DecidableEq k]
    {root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} {q : Polynomial ℤ} (b : ℕ)
    (aux_sym_5102 : root.IsWeightedHomogeneous 𝒞.aux_sym_257 0) (hq : q.Monic)
    (h_step_22709 : Polynomial.aeval root q ∈ 𝒞.I) (hsep : (q.map (Int.castRingHom k)).Separable)
    (aux_sym_11019 : ∀ ω : k, Polynomial.aeval ω q = 0 → ∃ P : 𝓗.AuxNs1227 k, MvpolyLinIndepAlgHomStruct 𝓗 root p b ω P) :
    ∃ P : 𝓗.AuxNs1227 k,
      (∀ l f e, (P.const l f e).IsWeightedHomogeneous 𝒞.aux_sym_257 (p * (𝒞.k₁ + 1) + b) ∧
        ∀ c, (P.lin l f e c).IsWeightedHomogeneous 𝒞.aux_sym_257 (p * 𝒞.k₁ + b)) ∧
      (∀ (S : Type) [CommRing S] [Algebra k S] (x : 𝒞.θ ⊕ 𝒞.η → S), 𝓗.aevalDef x → P.AevalSumStruct p x) ∧
      ∀ x : 𝒞.θ ⊕ 𝒞.η → k, 𝓗.aevalDef x → ∀ f E₀, aeval x (𝒞.W f * 𝓗.D E₀) ≠ 0 → ∀ ξ,
        LinearIndependent k fun j l => P.aux_sym_42 x ξ l f (E₀ j) := by
  have h_step_51432 : q.map (Int.castRingHom k) ≠ 0 := (hq.map _).ne_zero
  set s := (q.map (Int.castRingHom k)).roots.toFinset with hs
  have h_step_8216 : Lagrange.nodal s id = q.map (Int.castRingHom k) := by
    rw [Lagrange.nodal_eq, Finset.prod_eq_multiset_prod, hs, Multiset.toFinset_val,
      (Polynomial.nodup_roots hsep).dedup]
    exact Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hq.map _)
      IsAlgClosed.card_roots_eq_natDegree
  have hmem : ∀ z : k, z ∈ s ↔ Polynomial.aeval z q = 0 := by
    intro z
    rw [hs, Multiset.mem_toFinset, Polynomial.mem_roots h_step_51432, Polynomial.IsRoot.def,
      ← algebraMap_int_eq, Polynomial.eval_map_algebraMap]
  choose P hP using fun ω : s => aux_sym_11019 ω ((hmem ω).mp ω.2)
  set E : s → MvPolynomial (𝒞.θ ⊕ 𝒞.η) k := fun ω =>
    Polynomial.aeval (map (Int.castRingHom k) root) (Lagrange.basis s id ω) with h_step_50942
  have hE : ∀ {S : Type} [CommRing S] [Algebra k S] (x : 𝒞.θ ⊕ 𝒞.η → S) (ω : s),
      aeval x (E ω) = Polynomial.aeval (aeval x root) (Lagrange.basis s id ω) := by
    intro S _ _ x ω
    rw [h_step_50942, ← Polynomial.aeval_algHom_apply, ← algebraMap_int_eq, aeval_map_algebraMap]
  have h_step_53491 : ∀ ω, (E ω).IsWeightedHomogeneous 𝒞.aux_sym_257 0 := fun ω =>
    aeval_of_mvpoly_lem_73 (fun d hd => aux_sym_5102 fun h => hd (by rw [coeff_map, h, map_zero])) _
  have h_step_17199 : ∀ {S : Type} [CommRing S] (x : 𝒞.θ ⊕ 𝒞.η → S), (∀ G ∈ 𝒞.I, aeval x G = 0) →
      Polynomial.aeval (aeval x root) q = 0 := fun x hx => by
    rw [Polynomial.aeval_algHom_apply]; exact hx _ h_step_22709
  refine ⟨mvpolyDef_296 E P, fun l f e => ?_, fun S _ _ x hx => ?_, fun x hx f E₀ aux_sym_8036 ξ => ?_⟩
  · obtain ⟨h1, h2⟩ := (hP l.1).weight l.2 f e
    refine ⟨?_, fun c => ?_⟩ <;> dsimp only [mvpolyDef_296]
    · simpa only [zero_add] using (h_step_53491 l.1).mul h1
    · simpa only [zero_add] using (h_step_53491 l.1).mul (h2 c)
  · have hr : Polynomial.aeval (aeval x root) (Lagrange.nodal s id) = 0 := by
      rw [h_step_8216, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]; exact h_step_17199 x hx.1
    have h_step_12634 : ∀ (ω : s) (a : S),
        Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S ω}) a = 0 →
        aeval x (E ω) * a = 0 := by
      intro ω a ha
      obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
      rw [hE, mul_left_comm, poly_alg_hom_eq_zero_of_finset_lem ω.2 hr, mul_zero]
    have hL : ∀ ω : s, (P ω).AevalSumStruct p
        fun l => Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S ω}) (x l) := by
      intro ω
      refine (hP ω).aux_sym_8186 _ _ ⟨fun G hG => ?_, ?_⟩ ?_
      · exact (ideal_aeval_eq_lem _ x G).symm.trans (by rw [hx.1 G hG, map_zero])
      · obtain ⟨α, hα⟩ := hx.2
        exact ⟨α, (ideal_aeval_eq_lem _ x _) ▸ hα.map _⟩
      · exact (ideal_aeval_eq_lem _ x root).symm.trans ((Ideal.Quotient.eq.mpr
          (Ideal.mem_span_singleton_self _)).trans (Ideal.Quotient.mk_algebraMap _ _ _))
    have aux_sym_1515 : ∀ (ω : s) (ξ : 𝒞.θ → S) l f e,
        Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S ω}) ((P ω).aux_sym_42 x ξ l f e) =
          (P ω).aux_sym_42 (fun l => Ideal.Quotient.mk _ (x l)) (fun c => Ideal.Quotient.mk _ (ξ c))
            l f e := by
      intro ω ξ l f e
      simp only [aux_sym_3661.AuxNs1227.aux_sym_42, map_add, map_sum, map_mul, ideal_aeval_eq_of_mvpoly_lem_9]
    refine ⟨fun l f e => ?_, fun δ hδ l f f' e => ?_, fun ξ l f e E₀ => ?_,
      fun v aux_sym_6589 a f E₀ hu aux_sym_5578 h_step_45611 l => ?_⟩
    · have key : ∑ c, aeval x ((mvpolyDef_296 E P).lin l f e c) * x (.inl c) ^ p =
          aeval x (E l.1) * ∑ c, aeval x ((P l.1).lin l.2 f e c) * x (.inl c) ^ p := by
        simp only [mvpolyDef_296, map_mul, Finset.mul_sum, mul_assoc]
      rw [key]
      refine h_step_12634 l.1 _ ?_
      simp only [map_sum, map_mul, map_pow, ideal_aeval_eq_of_mvpoly_lem_9]
      exact (hL l.1).euler l.2 f e
    · have h := (hL l.1).cross _ (ideal_of_mvpoly_lem_6 _ hδ) l.2 f f' e
      rw [aeval_eq_of_mvpoly_lem_173, aeval_eq_of_mvpoly_lem_173]
      have h' : Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S l.1})
          (aeval x (𝒞.W f') ^ p * (P l.1).aux_sym_42 x (fun c => δ (X (.inl c))) l.2 f e -
            aeval x (𝒞.W f) ^ p * (P l.1).aux_sym_42 x (fun c => δ (X (.inl c))) l.2 f' e) = 0 := by
        rw [map_sub, map_mul, map_mul, map_pow, map_pow, ideal_aeval_eq_lem, ideal_aeval_eq_lem, aux_sym_1515, aux_sym_1515,
          sub_eq_zero]
        exact h
      linear_combination h_step_12634 l.1 _ h'
    · have h := (hL l.1).cramer (fun c => Ideal.Quotient.mk _ (ξ c)) l.2 f e E₀
      simp only [aeval_eq_of_mvpoly_lem_173]
      have h' : Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S l.1})
          (aeval x (𝓗.D E₀) ^ p * (P l.1).aux_sym_42 x ξ l.2 f e -
            ∑ j, 𝓗.aux_sym_167 x E₀ e j ^ p * (P l.1).aux_sym_42 x ξ l.2 f (E₀ j)) = 0 := by
        simp only [map_sub, map_mul, map_pow, map_sum, ideal_aeval_eq_lem, aux_sym_1515, aux_sym_3661.aux_sym_167]
        rw [sub_eq_zero]
        simp only [aux_sym_3661.aux_sym_167] at h
        exact h
      rw [show ∑ j, 𝓗.aux_sym_167 x E₀ e j ^ p * (aeval x (E l.1) * (P l.1).aux_sym_42 x ξ l.2 f (E₀ j)) =
          aeval x (E l.1) * ∑ j, 𝓗.aux_sym_167 x E₀ e j ^ p * (P l.1).aux_sym_42 x ξ l.2 f (E₀ j) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      linear_combination h_step_12634 l.1 _ h'
    · have h := (hL l.1).flat _ (ideal_lem_10 _ aux_sym_6589) a f E₀ (by
          have := hu.map (Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S l.1}))
          simp only [map_mul, ideal_aeval_eq_lem] at this ⊢
          exact this) (fun e => Ideal.Quotient.mk _ (aux_sym_5578 e)) (fun e' => by
          have := congrArg (Ideal.Quotient.mk (Ideal.span {aeval x root - algebraMap k S l.1}))
            (h_step_45611 e')
          simp only [aux_sym_3661.aux_sym_71, map_sum, map_mul, ideal_aeval_eq_lem, map_zero] at this ⊢
          exact this) l.2
      have key : ∑ e, ∑ c, aux_sym_5578 e ^ p * aeval x ((mvpolyDef_296 E P).lin l f e c) * v (.inl c) ^ p =
          aeval x (E l.1) *
            ∑ e, ∑ c, aux_sym_5578 e ^ p * aeval x ((P l.1).lin l.2 f e c) * v (.inl c) ^ p := by
        simp only [mvpolyDef_296, map_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [key]
      refine h_step_12634 l.1 _ ?_
      simp only [map_sum, map_mul, map_pow, ideal_aeval_eq_of_mvpoly_lem_9]
      exact h
  · have hj : aeval x root ∈ s := (hmem _).mpr (h_step_17199 x hx.1)
    have aux_sym_7051 := (hP ⟨_, hj⟩).rank x hx rfl f E₀ aux_sym_8036 ξ
    have h1 : Polynomial.aeval (aeval x root) (Lagrange.basis s id ((⟨_, hj⟩ : s) : k)) = 1 := by
      rw [Polynomial.coe_aeval_eq_eval]; exact Lagrange.eval_basis_self (Set.injOn_id _) hj
    have aux_sym_6589 : ∀ j l, (mvpolyDef_296 E P).aux_sym_42 x ξ ⟨⟨_, hj⟩, l⟩ f (E₀ j) =
        (P ⟨_, hj⟩).aux_sym_42 x ξ l f (E₀ j) := fun j l => by
      refine (aeval_eq_of_mvpoly_lem_173 E P x ξ ⟨⟨_, hj⟩, l⟩ f (E₀ j)).trans ?_
      show aeval x (E ⟨_, hj⟩) * (P ⟨_, hj⟩).aux_sym_42 x ξ l f (E₀ j) = _
      rw [hE, h1, one_mul]
    refine LinearIndependent.of_comp (LinearMap.funLeft k k
      (Sigma.mk (β := fun ω : s => (P ω).Label) ⟨_, hj⟩ :
        (P ⟨_, hj⟩).Label → (mvpolyDef_296 E P).Label)) ?_
    convert aux_sym_7051 using 1
    funext j l
    exact aux_sym_6589 j l

end AuxNs6150

public theorem aux_lem_2806 : AuxNs6150 := by
  classical
  intro 𝒞 g 𝓗 b p₀ hroots p _ hp
  obtain ⟨root, q, aux_sym_5102, hq, h_step_22709, aux_sym_3246⟩ := hroots
  obtain ⟨hΔ, hsep, h_step_21121⟩ := aux_sym_3246 p hp
  exact AuxNs6150.lin_indep_aeval_ne_zero_of_mvpoly_lem 𝓗 p b aux_sym_5102 hq h_step_22709 hsep fun ω hω => by
    obtain ⟨𝒮, 𝒜, π, h, ℒ, P₀, P, hk, hcol⟩ := h_step_21121 ω hω
    exact AuxNs6150.exists_of_mvpoly_prime_lem 𝓗 π h P₀ P hΔ hk hcol

end aux_sym_5167.aux_sym_6953.AuxNs6656
