module
public import Proofs.WittSubspace.LogCotangentIntegralAt

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace MatrixLinearNs418

variable {E : Type} [Field E]

lemma mvpoly_poly_prod_iff_lem_2 {α : Type} (S : Finset α) (q : MvPolynomial (α ⊕ α) E) :
    ∃ (n : ℕ) (q' : MvPolynomial α E), ∀ (L : Type) [Field L] [Algebra E L] (v : α → L),
      (∀ i, i ∈ S ↔ v i ≠ 0) →
        aeval (Sum.elim v fun i => (v i)⁻¹) q * (∏ i ∈ S, v i) ^ n = aeval v q' := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun L _ _ v _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨n₁, p', hp'⟩ := hp
    obtain ⟨n₂, q', hq'⟩ := hq
    refine ⟨n₁ + n₂, p' * (∏ i ∈ S, X i) ^ n₂ + q' * (∏ i ∈ S, X i) ^ n₁, fun L _ _ v core_arithmetic_eq_lem_15176 => ?_⟩
    simp only [map_add, map_mul, map_pow, map_prod, aeval_X, ← hp' L v core_arithmetic_eq_lem_15176, ← hq' L v core_arithmetic_eq_lem_15176]
    ring
  | mul_X p a hp =>
    obtain ⟨n, p', hp'⟩ := hp
    cases a with
    | inl i =>
      exact ⟨n, p' * X i, fun L _ _ v core_arithmetic_eq_lem_15176 => by
        simp only [map_mul, aeval_X, Sum.elim_inl, ← hp' L v core_arithmetic_eq_lem_15176]; ring⟩
    | inr i =>
      by_cases hi : i ∈ S
      · refine ⟨n + 1, p' * ∏ j ∈ S.erase i, X j, fun L _ _ v core_arithmetic_eq_lem_15176 => ?_⟩
        have h0 : v i ≠ 0 := (core_arithmetic_eq_lem_15176 i).1 hi
        simp only [map_mul, map_prod, aeval_X, Sum.elim_inr, ← hp' L v core_arithmetic_eq_lem_15176, ← Finset.mul_prod_erase S v hi]
        field_simp
        ring
      · refine ⟨0, 0, fun L _ _ v core_arithmetic_eq_lem_15176 => ?_⟩
        have h0 : v i = 0 := by
          by_contra h
          exact hi ((core_arithmetic_eq_lem_15176 i).2 h)
        simp [h0]

section ArtinGaloisNs1770
variable {α K L : Type} [Field K] [Field L] [Algebra E K] [Algebra E L] {ξ : α → K} {x : α → L}

lemma matrix_linear_iff_lem_20 (h : PolynomialRingsNs808 E ξ x) (hx : ∀ i, ξ i ≠ 0 → x i ≠ 0) (i : α) : ξ i ≠ 0 ↔ x i ≠ 0 :=
  ⟨hx i, fun hxi hξ => hxi (by simpa using h (X i) (by simpa using hξ))⟩

lemma matrix_linear_eq_lem_9192 [Finite α] (h : PolynomialRingsNs808 E ξ x) (hx : ∀ i, ξ i ≠ 0 → x i ≠ 0) :
    PolynomialRingsNs808 E (Sum.elim ξ fun i => (ξ i)⁻¹) (Sum.elim x fun i => (x i)⁻¹) := by
  classical
  have := Fintype.ofFinite α
  intro q hq
  obtain ⟨n, q', hq'⟩ := mvpoly_poly_prod_iff_lem_2 (Finset.univ.filter fun i => ξ i ≠ 0) q
  have h1 := hq' K ξ fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 := hq' L x fun i => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact matrix_linear_iff_lem_20 h hx i
  rw [hq, zero_mul] at h1
  have h3 := h q' h1.symm
  rw [← h2] at h3
  refine (mul_eq_zero.mp h3).resolve_right (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i hi => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact hx i hi

lemma matrix_linear_eq_zero_of_mvpoly_poly_lem_18 [Finite α] {β : Type} (h : PolynomialRingsNs808 E ξ x) (hx : ∀ i, ξ i ≠ 0 → x i ≠ 0)
    (a b : β → α) (p : MvPolynomial β E) (hp : aeval (fun c => ξ (a c) / ξ (b c)) p = 0) :
    aeval (fun c => x (a c) / x (b c)) p = 0 := by
  have key : ∀ (M : Type) [Field M] [Algebra E M] (v : α → M), aeval (fun c => v (a c) / v (b c)) p =
      aeval (Sum.elim v fun i => (v i)⁻¹) (bind₁ (fun c => X (Sum.inl (a c)) * X (Sum.inr (b c))) p) := by
    intro M _ _ v
    simp only [aeval_bind₁, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, div_eq_mul_inv]
  rw [key] at hp ⊢
  exact matrix_linear_eq_lem_9192 h hx _ hp

end ArtinGaloisNs1770

lemma artin_galois_mem_of_mvpoly_poly_lem_90 {β : Type} (O : ValuationSubring E) (p : MvPolynomial β E) (hp : ∀ c ∈ p.coeffs, c ∈ O)
    (v : β → E) (core_arithmetic_eq_lem_15176 : ∀ b, v b ∈ O) : aeval v p ∈ O := by
  have := eval₂_mem (s := O.toSubring) (f := algebraMap E E) (p := p) (v := v)
    (fun i hi => hp _ (coeff_mem_coeffs _ (mem_support_iff.mp hi))) core_arithmetic_eq_lem_15176
  exact this


variable {r N : ℕ}

def polynomial_rings_eq_lem_1288 {K : Type} [Field K] (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (ξ : Option (Fin N) × Fin (r + 1) → K) :
    Set (Fin N × Fin (r + 1)) :=
  {k | Λ k.2 = ∅ ∧ ξ (some k.1, k.2) ≠ 0}

open Classical in
def absAbsDef_22 (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1)) :
    Fin (r + 1) ⊕ (Fin N × Fin (r + 1)) → Option (Fin N) × Fin (r + 1)
  | .inl l => (none, l)
  | .inr k => if k ∈ S then (some k.1, k.2) else (none, o)

open Classical in
def mvpolyPolyAbsDef_74 (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1)) (ch : Fin N × Fin (r + 1) → Fin (r + 1)) :
    Fin (r + 1) ⊕ (Fin N × Fin (r + 1)) → Option (Fin N) × Fin (r + 1)
  | .inl _ => (none, o)
  | .inr k => if k ∈ S then (some k.1, ch k) else (none, o)

open Classical in
def wittSubspaceDef_14 (S : Set (Fin N × Fin (r + 1))) (k : Fin N × Fin (r + 1)) :
    MvPolynomial (Fin (r + 1) ⊕ (Fin N × Fin (r + 1))) E :=
  if k ∈ S then X (.inr k) else 0

lemma mvpoly_poly_prop_lem_114 {K : Type} [Field K] [Algebra E K] (Λ : Fin (r + 1) → Finset (Fin (r + 1)))
    (ξ : Option (Fin N) × Fin (r + 1) → K)
    (H : ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → IntegralAt Λ O (fun l => ξ (none, l)) →
      ∃ j, IntegralAt Λ O fun l => ξ (some j, l))
    (o : Fin (r + 1)) (ch : Fin N × Fin (r + 1) → Fin (r + 1)) (ho : Λ o = ∅) (h_step_hyp_59752 : ξ (none, o) ≠ 0)
    (hch : ∀ k ∈ polynomial_rings_eq_lem_1288 Λ ξ, ξ (some k.1, ch k) ≠ 0) :
    ∃ c : Fin N × Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ (Fin N × Fin (r + 1))) E,
      aeval (fun b => ξ (absAbsDef_22 (polynomial_rings_eq_lem_1288 Λ ξ) o b) / ξ (mvpolyPolyAbsDef_74 (polynomial_rings_eq_lem_1288 Λ ξ) o ch b))
        (1 - ∑ k, c k * wittSubspaceDef_14 (polynomial_rings_eq_lem_1288 Λ ξ) k) = 0 := by
  classical
  set S := polynomial_rings_eq_lem_1288 Λ ξ
  set z : Fin (r + 1) ⊕ (Fin N × Fin (r + 1)) → K := fun b => ξ (absAbsDef_22 S o b) / ξ (mvpolyPolyAbsDef_74 S o ch b)
  set A := (Algebra.adjoin E (Set.range z)).toSubring
  have h_mem_hyp_1534 : ∀ b, z b ∈ A := fun b => Algebra.subset_adjoin ⟨b, rfl⟩
  let f : Fin N × Fin (r + 1) → A := fun k => if k ∈ S then ⟨z (.inr k), h_mem_hyp_1534 _⟩ else 0
  have hf : ∀ k, (f k : K) = aeval z (wittSubspaceDef_14 (E := E) S k) := by
    intro k
    simp only [f, wittSubspaceDef_14]
    split_ifs <;> simp
  by_cases hI : Ideal.span (Set.range f) = ⊤
  · have h1 : (1 : A) ∈ Ideal.span (Set.range f) := hI ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
    have hc' : ∀ k, ∃ p : MvPolynomial (Fin (r + 1) ⊕ (Fin N × Fin (r + 1))) E, aeval z p = (c k : K) := by
      intro k
      have : (c k : K) ∈ Algebra.adjoin E (Set.range z) := (c k).2
      rw [Algebra.adjoin_range_eq_range_aeval] at this
      obtain ⟨p, hp⟩ := this
      exact ⟨p, hp⟩
    choose p hp using hc'
    refine ⟨p, ?_⟩
    have h2 := congrArg Subtype.val hc
    simp only [map_sub, map_one, map_sum, map_mul, hp, ← hf]
    rw [sub_eq_zero, eq_comm]
    simpa using h2
  · obtain ⟨V, h_step_hyp_1986, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
    have hE : ∀ c, algebraMap E K c ∈ V := fun c => h_step_hyp_1986 (Subalgebra.algebraMap_mem _ c)
    have hint : IntegralAt Λ V (fun l => ξ (none, l)) := by
      refine ⟨o, ho, h_step_hyp_59752, fun l => ?_⟩
      have := h_step_hyp_1986 (h_mem_hyp_1534 (.inl l))
      simpa [z, absAbsDef_22, mvpolyPolyAbsDef_74] using this
    obtain ⟨j, o', ho', coeff_ne_zero_of_val_lem, core_arithmetic_eq_lem_7230⟩ := H V hE hint
    have hk : (j, o') ∈ S := ⟨ho', coeff_ne_zero_of_val_lem⟩
    have hmem : f (j, o') ∈ Ideal.span (Set.range f) := Ideal.subset_span ⟨_, rfl⟩
    have hlt : V.valuation (A.subtype (f (j, o'))) < 1 :=
      (V.mem_nonunits_iff).1 (hV ⟨_, hmem, rfl⟩)
    have hle := (V.valuation_le_one_iff _).mpr (core_arithmetic_eq_lem_7230 (ch (j, o')))
    have hu : (A.subtype (f (j, o')) : K) = ξ (some j, o') / ξ (some j, ch (j, o')) := by
      simp [f, hk, z, absAbsDef_22, mvpolyPolyAbsDef_74]
    rw [hu] at hlt
    have hne' : ξ (some j, ch (j, o')) ≠ 0 := hch _ hk
    have h1 : ξ (some j, o') / ξ (some j, ch (j, o')) * (ξ (some j, ch (j, o')) / ξ (some j, o')) = 1 := by
      field_simp
    have h2 := congrArg V.valuation h1
    rw [map_mul, map_one] at h2
    exact (lt_irrefl _ (h2 ▸ (mul_le_of_le_one_right' hle).trans_lt hlt)).elim

lemma fin_place_abs_le_lem {K : Type} [Field K] [Algebra E K] (Λ : Fin (r + 1) → Finset (Fin (r + 1)))
    (ξ : Option (Fin N) × Fin (r + 1) → K)
    (H : ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → IntegralAt Λ O (fun l => ξ (none, l)) →
      ∃ j, IntegralAt Λ O fun l => ξ (some j, l))
    (o : Fin (r + 1)) (ch : Fin N × Fin (r + 1) → Fin (r + 1)) :
    ∃ T : Finset E, ∀ x : Option (Fin N) × Fin (r + 1) → E, PolynomialRingsNs808 E ξ x → (∀ i, ξ i ≠ 0 → x i ≠ 0) →
      ∀ O : ValuationSubring E, (∀ t ∈ T, t ∈ O) → Λ o = ∅ → x (none, o) ≠ 0 →
        (∀ l, x (none, l) / x (none, o) ∈ O) →
        ¬ ∀ k : Fin N × Fin (r + 1), Λ k.2 = ∅ → x (some k.1, k.2) ≠ 0 →
          x (some k.1, ch k) ≠ 0 ∧ O.valuation (x (some k.1, k.2) / x (some k.1, ch k)) < 1 := by
  classical
  by_cases core_arithmetic_eq_lem_15176 : Λ o = ∅ ∧ ξ (none, o) ≠ 0 ∧ ∀ k ∈ polynomial_rings_eq_lem_1288 Λ ξ, ξ (some k.1, ch k) ≠ 0
  · obtain ⟨ho, h_step_hyp_59752, hch⟩ := core_arithmetic_eq_lem_15176
    obtain ⟨c, hc⟩ := mvpoly_poly_prop_lem_114 Λ ξ H o ch ho h_step_hyp_59752 hch
    refine ⟨Finset.univ.biUnion fun k => (c k).coeffs, fun x hs hx O hO _ hxo hl core_arithmetic_eq_lem_7230 => ?_⟩
    have hrel := matrix_linear_eq_zero_of_mvpoly_poly_lem_18 hs hx _ _ _ hc
    set S := polynomial_rings_eq_lem_1288 Λ ξ
    set polynomial_rings_eq_lem_4492 : Fin (r + 1) ⊕ (Fin N × Fin (r + 1)) → E := fun b => x (absAbsDef_22 S o b) / x (mvpolyPolyAbsDef_74 S o ch b)
    have hS : ∀ k, k ∈ S → Λ k.2 = ∅ ∧ x (some k.1, k.2) ≠ 0 :=
      fun k hk => ⟨hk.1, (matrix_linear_iff_lem_20 hs hx _).1 hk.2⟩
    have h_mem_hyp_2126 : ∀ b, polynomial_rings_eq_lem_4492 b ∈ O := by
      rintro (l | k)
      · simpa [polynomial_rings_eq_lem_4492, absAbsDef_22, mvpolyPolyAbsDef_74] using hl l
      · by_cases hk : k ∈ S
        · have := (core_arithmetic_eq_lem_7230 k (hS k hk).1 (hS k hk).2).2.le
          rw [O.valuation_le_one_iff] at this
          simpa [polynomial_rings_eq_lem_4492, absAbsDef_22, mvpolyPolyAbsDef_74, hk] using this
        · simp [polynomial_rings_eq_lem_4492, absAbsDef_22, mvpolyPolyAbsDef_74, hk, div_self hxo]
    simp only [map_sub, map_one, map_sum, map_mul, sub_eq_zero] at hrel
    have hlt : O.valuation (∑ k, aeval polynomial_rings_eq_lem_4492 (c k) * aeval polynomial_rings_eq_lem_4492 (wittSubspaceDef_14 (E := E) S k)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun k _ => ?_
      rw [map_mul]
      by_cases hk : k ∈ S
      · have h1 : aeval polynomial_rings_eq_lem_4492 (wittSubspaceDef_14 (E := E) S k) = x (some k.1, k.2) / x (some k.1, ch k) := by
          simp [wittSubspaceDef_14, hk, polynomial_rings_eq_lem_4492, absAbsDef_22, mvpolyPolyAbsDef_74]
        rw [h1]
        refine (mul_le_of_le_one_left' ?_).trans_lt (core_arithmetic_eq_lem_7230 k (hS k hk).1 (hS k hk).2).2
        exact (O.valuation_le_one_iff _).mpr (artin_galois_mem_of_mvpoly_poly_lem_90 O _
          (fun t ht => hO t (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, ht⟩)) _ h_mem_hyp_2126)
      · simp [wittSubspaceDef_14, hk]
    rw [← hrel, map_one] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨∅, fun x hs hx O _ ho hxo _ core_arithmetic_eq_lem_7230 => ?_⟩
    have h_step_hyp_59752 : ξ (none, o) ≠ 0 := (matrix_linear_iff_lem_20 hs hx _).2 hxo
    obtain ⟨k, hk, core_arithmetic_exists_lem_758⟩ : ∃ k ∈ polynomial_rings_eq_lem_1288 Λ ξ, ξ (some k.1, ch k) = 0 := by
      by_contra h
      push_neg at h
      exact core_arithmetic_eq_lem_15176 ⟨ho, h_step_hyp_59752, h⟩
    refine (core_arithmetic_eq_lem_7230 k hk.1 ((matrix_linear_iff_lem_20 hs hx _).1 hk.2)).1 ?_
    by_contra h0
    exact (matrix_linear_iff_lem_20 hs hx _).2 h0 core_arithmetic_exists_lem_758

end MatrixLinearNs418

theorem matrix_linear_eq_lem_5972 : MatrixLinearNs418 := by
  classical
  intro r N Λ E K _ _ _ ξ H
  choose T hT using fun p : Fin (r + 1) × (Fin N × Fin (r + 1) → Fin (r + 1)) =>
    MatrixLinearNs418.fin_place_abs_le_lem Λ ξ H p.1 p.2
  refine ⟨Finset.univ.biUnion T, fun x hs hx O hO hint => ?_⟩
  by_contra hno
  push_neg at hno
  obtain ⟨o, ho, hxo, hl⟩ := hint
  have h_step_hyp_39952 : ∀ k : Fin N × Fin (r + 1), Λ k.2 = ∅ → x (some k.1, k.2) ≠ 0 →
      ∃ l, x (some k.1, l) / x (some k.1, k.2) ∉ O := by
    intro k hk coeff_ne_zero_of_val_lem
    by_contra h
    push_neg at h
    exact hno k.1 ⟨k.2, hk, coeff_ne_zero_of_val_lem, h⟩
  choose! ch hch using h_step_hyp_39952
  refine hT (o, ch) x hs hx O (fun t ht => hO t (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, ht⟩)) ho hxo hl ?_
  intro k hk coeff_ne_zero_of_val_lem
  have h1 := hch k hk coeff_ne_zero_of_val_lem
  have h0 : x (some k.1, ch k) ≠ 0 := by
    intro h
    apply h1
    rw [h, zero_div]
    exact O.zero_mem
  refine ⟨h0, ?_⟩
  rw [← O.valuation_le_one_iff, not_le] at h1
  rw [← inv_div]
  exact (O.valuation.one_lt_val_iff (div_ne_zero h0 coeff_ne_zero_of_val_lem)).1 h1

end Corollaries.LogCotangent
