import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal14

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3786.C

open MvPolynomial

noncomputable section

namespace AuxNs2752

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def aux_sym_1184 {σ ι : Type} (b : Module.Basis ι k K) (i : ι) (F : MvPolynomial σ K) : MvPolynomial σ k :=
  ∑ m ∈ F.support, monomial m (b.repr (F.coeff m) i)

theorem coeff_eq_of_mvpoly_lem_29 {σ ι : Type} (b : Module.Basis ι k K) (i : ι) (F : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (aux_sym_1184 b i F).coeff m = b.repr (F.coeff m) i := by
  classical
  unfold aux_sym_1184
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [mem_support_iff, not_not] at hm
    rw [hm]; simp

theorem eq_of_mvpoly_lem_151 {σ ι : Type} (b : Module.Basis ι k K) (i : ι) (F G : MvPolynomial σ K) :
    aux_sym_1184 b i (F + G) = aux_sym_1184 b i F + aux_sym_1184 b i G := by
  ext m; simp only [coeff_eq_of_mvpoly_lem_29, MvPolynomial.coeff_add, map_add, Finsupp.add_apply]

theorem aux_eq_lem_3085 {σ ι : Type} (b : Module.Basis ι k K) (i : ι) (m : σ →₀ ℕ) (c : K) :
    aux_sym_1184 b i (monomial m c) = monomial m (b.repr c i) := by
  classical
  ext m'; rw [coeff_eq_of_mvpoly_lem_29, coeff_monomial, coeff_monomial]; split_ifs <;> simp

theorem alg_hom_eval_eq_of_mvpoly_lem_4 {σ ι : Type} (b : Module.Basis ι k K) (i : ι) (F : MvPolynomial σ K) (a : σ → k) :
    eval a (aux_sym_1184 b i F) = b.repr (eval (algebraMap k K ∘ a) F) i := by
  induction F using MvPolynomial.induction_on'
  next m c =>
    rw [aux_eq_lem_3085, eval_monomial, eval_monomial]
    have h : (m.prod fun n e => (algebraMap k K ∘ a) n ^ e) =
        algebraMap k K (m.prod fun n e => a n ^ e) := by
      simp [Finsupp.prod, map_prod, map_pow]
    rw [h, ← Algebra.commutes, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul,
      mul_comm]
  next F G hF hG =>
    simp only [eq_of_mvpoly_lem_151, map_add, hF, hG, Finsupp.add_apply]

theorem alg_hom_eval_eq_of_mvpoly_lem_2 {σ : Type} (a : σ → k) (p : MvPolynomial σ k) :
    eval (algebraMap k K ∘ a) (map (algebraMap k K) p) = algebraMap k K (eval a p) := by
  rw [eval_map]
  exact (eval₂_comp_left (algebraMap k K) (RingHom.id k) a p).symm

theorem alg_hom_eval_eq_zero_of_mvpoly_lem {σ : Type} (P : Ideal (MvPolynomial σ k)) (F : MvPolynomial σ K)
    (hF : F ∈ Ideal.map (map (algebraMap k K)) P) (a : σ → k) (ha : a ∈ zeroLocus k P) :
    eval (algebraMap k K ∘ a) F = 0 := by
  have hle : Ideal.map (map (algebraMap k K)) P ≤ RingHom.ker (eval (algebraMap k K ∘ a)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    have h0 : eval a p = 0 := ha p hp
    rw [Ideal.mem_comap, RingHom.mem_ker, alg_hom_eval_eq_of_mvpoly_lem_2, h0, map_zero]
  exact hle hF

theorem alg_hom_finset_eq_of_mvpoly_lem_3 {σ ι : Type} (b : Module.Basis ι k K) (F : MvPolynomial σ K) :
    ∃ T : Finset ι, F = ∑ i ∈ T, C (b i) * map (algebraMap k K) (aux_sym_1184 b i F) := by
  classical
  refine ⟨F.support.biUnion (fun m => (b.repr (F.coeff m)).support), ?_⟩
  ext m
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_map, coeff_eq_of_mvpoly_lem_29]
  have hsub : (b.repr (F.coeff m)).support ⊆
      F.support.biUnion (fun m => (b.repr (F.coeff m)).support) := by
    by_cases hm : m ∈ F.support
    · exact Finset.subset_biUnion_of_mem (fun m => (b.repr (F.coeff m)).support) hm
    · rw [mem_support_iff, not_not] at hm
      rw [hm]; simp
  conv_lhs => rw [← b.linearCombination_repr (F.coeff m), Finsupp.linearCombination_apply]
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun i _ => zero_smul k (b i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, mul_comm]

theorem ideal_alg_hom_mem_of_mvpoly_lem_2 {σ ι : Type} (P : Ideal (MvPolynomial σ k)) (b : Module.Basis ι k K)
    (F : MvPolynomial σ K) (h : ∀ i, aux_sym_1184 b i F ∈ P) : F ∈ Ideal.map (map (algebraMap k K)) P := by
  obtain ⟨T, hT⟩ := alg_hom_finset_eq_of_mvpoly_lem_3 b F
  rw [hT]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h i))

variable [IsAlgClosed k]

theorem aux_mem_lem_775 {σ : Type} [Finite σ] (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (G : MvPolynomial σ k) (h : ∀ a ∈ zeroLocus k P, eval a G = 0) : G ∈ P := by
  have aux_sym_6589 : G ∈ vanishingIdeal k (zeroLocus k P) := by
    rw [mem_vanishingIdeal_iff]
    intro a ha
    exact h a ha
  rwa [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at aux_sym_6589

theorem ideal_alg_hom_of_mvpoly_lem {σ ι : Type} [Finite σ] (P : Ideal (MvPolynomial σ k)) [hP : P.IsPrime]
    (b : Module.Basis ι k K) : (Ideal.map (map (algebraMap k K)) P).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial σ K) ∈ Ideal.map (map (algebraMap k K)) P := by
      rw [htop]; trivial
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one]
    apply aux_mem_lem_775 P
    intro a ha
    have := alg_hom_eval_eq_zero_of_mvpoly_lem P 1 h1 a ha
    simp at this
  · intro F G hFG
    by_contra aux_sym_8036
    push_neg at aux_sym_8036
    obtain ⟨hF, hG⟩ := aux_sym_8036
    have hex : ∃ i, aux_sym_1184 b i F ∉ P := by
      by_contra hc; push_neg at hc; exact hF (ideal_alg_hom_mem_of_mvpoly_lem_2 P b F hc)
    obtain ⟨i0, aux_sym_8999⟩ := hex
    apply hG
    apply ideal_alg_hom_mem_of_mvpoly_lem_2 P b G
    intro j
    have aux_sym_8200 : aux_sym_1184 b i0 F * aux_sym_1184 b j G ∈ P := by
      apply aux_mem_lem_775 P
      intro a ha
      have h0 := alg_hom_eval_eq_zero_of_mvpoly_lem P _ hFG a ha
      rw [map_mul, mul_eq_zero] at h0
      rw [map_mul, mul_eq_zero]
      rcases h0 with h0 | h0
      · left; rw [alg_hom_eval_eq_of_mvpoly_lem_4, h0, map_zero, Finsupp.zero_apply]
      · right; rw [alg_hom_eval_eq_of_mvpoly_lem_4, h0, map_zero, Finsupp.zero_apply]
    exact (hP.mem_or_mem aux_sym_8200).resolve_left aux_sym_8999

theorem ideal_aeval_of_mvpoly_lem_3 {σ : Type} (Q : Ideal (MvPolynomial σ K)) (s : Set σ) (p : MvPolynomial s K) :
    aeval (fun i : s => Ideal.Quotient.mk Q (X (i : σ))) p =
      Ideal.Quotient.mk Q (rename Subtype.val p) := by
  have h : (aeval (fun i : s => Ideal.Quotient.mk Q (X (i : σ))) : MvPolynomial s K →ₐ[K] _) =
      (Ideal.Quotient.mkₐ K Q).comp (rename Subtype.val) := by
    apply MvPolynomial.algHom_ext; intro i; simp
  rw [h]; rfl

theorem ideal_alg_hom_of_mvpoly_lem_2 {σ ι : Type} [Finite σ] (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (b : Module.Basis ι k K) (ξ : σ → K) (hP : P = RingHom.ker (aeval ξ : MvPolynomial σ k →ₐ[k] K))
    (s : Set σ) (hs : AlgebraicIndepOn k ξ s) :
    AlgebraicIndepOn K (fun j => Ideal.Quotient.mk (Ideal.map (map (algebraMap k K)) P) (X j)) s := by
  refine algebraicIndependent_iff.mpr ?_
  intro p hp
  have hp' : Ideal.Quotient.mk (Ideal.map (map (algebraMap k K)) P) (rename Subtype.val p) = 0 :=
    (ideal_aeval_of_mvpoly_lem_3 _ s p).symm.trans hp
  rw [Ideal.Quotient.eq_zero_iff_mem] at hp'
  have aux_sym_6589 := alg_hom_eval_eq_zero_of_mvpoly_lem P _ hp'
  have hc : ∀ i, aux_sym_1184 b i p = 0 := by
    intro i
    have hmem : rename Subtype.val (aux_sym_1184 b i p) ∈ P := by
      apply aux_mem_lem_775 P
      intro a ha
      rw [eval_rename, alg_hom_eval_eq_of_mvpoly_lem_4]
      have h2 := aux_sym_6589 a ha
      rw [eval_rename] at h2
      rw [show algebraMap k K ∘ (a ∘ Subtype.val) = (algebraMap k K ∘ a) ∘ Subtype.val from rfl, h2]
      simp
    rw [hP, RingHom.mem_ker, aeval_rename] at hmem
    exact hs.eq_zero_of_aeval_eq_zero _ hmem
  ext m
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  apply b.repr.injective
  ext i
  have := congrArg (·.coeff m) (hc i)
  rw [coeff_eq_of_mvpoly_lem_29, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
  rw [this, map_zero, Finsupp.zero_apply]

theorem of_mvpoly_ideal_lem_38 {σ : Type} (P : Ideal (MvPolynomial σ k))
    (ξ : σ → K) (hP : P = RingHom.ker (aeval ξ : MvPolynomial σ k →ₐ[k] K))
    (s : Set σ)
    (hs : AlgebraicIndepOn K (fun j => Ideal.Quotient.mk (Ideal.map (map (algebraMap k K)) P) (X j)) s) :
    AlgebraicIndepOn k ξ s := by
  refine algebraicIndependent_iff.mpr ?_
  intro p hp
  have h1 : map (algebraMap k K) p = 0 := by
    apply hs.eq_zero_of_aeval_eq_zero
    refine (ideal_aeval_of_mvpoly_lem_3 _ s _).trans ?_
    rw [Ideal.Quotient.eq_zero_iff_mem, ← map_rename]
    apply Ideal.mem_map_of_mem
    rw [hP, RingHom.mem_ker, aeval_rename]
    exact hp
  exact map_injective _ (algebraMap k K).injective (h1.trans (map_zero _).symm)

theorem aux_lem_552 {n : ℕ} {ι : Type} (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime]
    (b : Module.Basis ι k K) (ξ : Fin n → K)
    (hP : P = RingHom.ker (aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K)) :
    (Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ Ideal.map (map (algebraMap k K)) P)).toNat =
      ((AlgebraicIndependent.matroid k K).eRk (Set.range ξ)).toNat := by
  classical
  haveI hQ : (Ideal.map (map (algebraMap k K)) P).IsPrime := ideal_alg_hom_of_mvpoly_lem P b
  let f : Fin n → MvPolynomial (Fin n) K ⧸ Ideal.map (map (algebraMap k K)) P :=
    fun j => Ideal.Quotient.mk _ (X j)
  obtain ⟨I, h_step_20378, h_step_36687⟩ := Finset.exists_max_image
    (Finset.univ.filter fun s : Finset (Fin n) => AlgebraicIndepOn k ξ (s : Set (Fin n)))
    Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Finset.coe_empty]
      first
        | exact algebraicIndependent_empty_type_iff.mpr (algebraMap k K).injective
        | exact algebraicIndependent_empty_type⟩⟩
  have h_step_21418 : AlgebraicIndepOn k ξ (I : Set (Fin n)) := (Finset.mem_filter.mp h_step_20378).2
  have hnot : ∀ j ∉ I, ¬ AlgebraicIndepOn k ξ (insert j (I : Set (Fin n))) := by
    intro j hj hind
    have hmem : insert j I ∈
        Finset.univ.filter fun s : Finset (Fin n) => AlgebraicIndepOn k ξ (s : Set (Fin n)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Finset.coe_insert]; exact hind⟩
    have h1 := h_step_36687 _ hmem
    have h2 := Finset.card_lt_card (Finset.ssubset_insert hj)
    omega
  have hIB : AlgebraicIndepOn K f (I : Set (Fin n)) := ideal_alg_hom_of_mvpoly_lem_2 P b ξ hP _ h_step_21418
  have h_step_45906 : ∀ j, IsAlgebraic (Algebra.adjoin K (f '' (I : Set (Fin n)))) (f j) := by
    intro j
    by_cases hj : j ∈ I
    · exact isAlgebraic_algebraMap
        (⟨f j, Algebra.subset_adjoin ⟨j, hj, rfl⟩⟩ : Algebra.adjoin K (f '' (I : Set (Fin n))))
    · by_contra aux_sym_6778
      exact hnot j hj (of_mvpoly_ideal_lem_38 P ξ hP _
        ((AlgebraicIndepOn.insert_iff (fun h => hj (Finset.mem_coe.mp h))).mpr ⟨hIB, aux_sym_6778⟩))
  have h_step_33645 : ∀ a : MvPolynomial (Fin n) K ⧸ Ideal.map (map (algebraMap k K)) P,
      a ∈ Algebra.adjoin K (Set.range f) := by
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    have h1 : (aeval f : MvPolynomial (Fin n) K →ₐ[K] _) =
        Ideal.Quotient.mkₐ K (Ideal.map (map (algebraMap k K)) P) := by
      apply MvPolynomial.algHom_ext; intro j; simp [f]
    rw [Algebra.adjoin_range_eq_range_aeval, h1]
    exact ⟨p, rfl⟩
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (f '' (I : Set (Fin n))))
      (MvPolynomial (Fin n) K ⧸ Ideal.map (map (algebraMap k K)) P) := by
    constructor
    intro a
    refine IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range f) ?_
      (isAlgebraic_algebraMap (⟨a, h_step_33645 a⟩ : Algebra.adjoin K (Set.range f)))
    rintro x ⟨⟨j, rfl⟩, -⟩
    exact h_step_45906 j
  have h_step_39657 : IsTranscendenceBasis K (fun i : (I : Set (Fin n)) => f i) := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨hIB, ?_⟩
    rw [← Set.image_eq_range]; exact halg
  have hB : Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ Ideal.map (map (algebraMap k K)) P) =
      I.card := by
    rw [← h_step_39657.cardinalMk_eq_trdeg]; simp
  have h_step_39219 : ∀ j, IsAlgebraic (Algebra.adjoin k (ξ '' (I : Set (Fin n)))) (ξ j) := by
    intro j
    by_cases hj : j ∈ I
    · exact isAlgebraic_algebraMap
        (⟨ξ j, Algebra.subset_adjoin ⟨j, hj, rfl⟩⟩ : Algebra.adjoin k (ξ '' (I : Set (Fin n))))
    · by_contra aux_sym_6778
      exact hnot j hj
        ((AlgebraicIndepOn.insert_iff (fun h => hj (Finset.mem_coe.mp h))).mpr ⟨h_step_21418, aux_sym_6778⟩)
  have hbasis : (AlgebraicIndependent.matroid k K).IsBasis (ξ '' (I : Set (Fin n))) (Set.range ξ) := by
    rw [AlgebraicIndependent.matroid_isBasis_iff]
    refine ⟨h_step_21418.image, Set.image_subset_range _ _, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact h_step_39219 j
  have hinj : Set.InjOn ξ (I : Set (Fin n)) := Set.injOn_iff_injective.mpr h_step_21418.injective
  rw [← hbasis.encard_eq_eRk, hinj.encard_image, Set.encard_coe_eq_coe_finsetCard, hB]
  simp

end AuxNs2752

open AuxNs2752 in
theorem of_intermediate_field_complex_lem_11 (aux_sym_5270 : IntermediateField ℚ ℂ) (h : ∀ z : ℂ, IsAlgebraic aux_sym_5270 z → z ∈ aux_sym_5270) :
    IsAlgClosed aux_sym_5270 := by
  refine IsAlgClosed.of_exists_root _ fun p h_step_16576 hirr => ?_
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p.map (algebraMap aux_sym_5270 ℂ)) (by
    rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hirr).ne')
  have halg : IsAlgebraic aux_sym_5270 z :=
    ⟨p, h_step_16576.ne_zero, by rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz⟩
  refine ⟨⟨z, h z halg⟩, ?_⟩
  have h1 : algebraMap aux_sym_5270 ℂ (p.eval ⟨z, h z halg⟩) = 0 := by
    rw [← Polynomial.eval₂_hom, show algebraMap aux_sym_5270 ℂ ⟨z, h z halg⟩ = z from rfl,
      ← Polynomial.eval_map]
    exact hz
  exact (map_eq_zero_iff _ (algebraMap aux_sym_5270 ℂ).injective).mp h1

theorem aux_lem_3075 : auxDef_6276 := by
  intro n aux_sym_5270 aux_sym_6142 ξ
  haveI : IsAlgClosed aux_sym_5270 := of_intermediate_field_complex_lem_11 aux_sym_5270 aux_sym_6142
  haveI hP : (RingHom.ker (aeval ξ : MvPolynomial (Fin n) aux_sym_5270 →ₐ[aux_sym_5270] ℂ)).IsPrime :=
    RingHom.ker_isPrime _
  refine ⟨AuxNs2752.ideal_alg_hom_of_mvpoly_lem _ (Module.Basis.ofVectorSpace aux_sym_5270 ℂ), ?_⟩
  unfold aux_sym_2662.mvpolyIdealComplexDef_34 AuxNs4326.aux_sym_7125 aux_sym_2662.aux_sym_332
  exact AuxNs2752.aux_lem_552 _ (Module.Basis.ofVectorSpace aux_sym_5270 ℂ) ξ rfl

end

end AuxNs3786.C
