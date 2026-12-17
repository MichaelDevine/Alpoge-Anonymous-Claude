module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace69

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

namespace AuxNs1174

variable {E : Type} [Field E]

lemma mvpoly_aeval_iff_of_finset_lem_2 {α : Type} (S : Finset α) (q : MvPolynomial (α ⊕ α) E) :
    ∃ (n : ℕ) (q' : MvPolynomial α E), ∀ (L : Type) [Field L] [Algebra E L] (v : α → L),
      (∀ i, i ∈ S ↔ v i ≠ 0) →
        aeval (Sum.elim v fun i => (v i)⁻¹) q * (∏ i ∈ S, v i) ^ n = aeval v q' := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun L _ _ v _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨n₁, p', hp'⟩ := hp
    obtain ⟨n₂, q', hq'⟩ := hq
    refine ⟨n₁ + n₂, p' * (∏ i ∈ S, X i) ^ n₂ + q' * (∏ i ∈ S, X i) ^ n₁, fun L _ _ v aux_sym_6589 => ?_⟩
    simp only [map_add, map_mul, map_pow, map_prod, aeval_X, ← hp' L v aux_sym_6589, ← hq' L v aux_sym_6589]
    ring
  | mul_X p a hp =>
    obtain ⟨n, p', hp'⟩ := hp
    cases a with
    | inl i =>
      exact ⟨n, p' * X i, fun L _ _ v aux_sym_6589 => by
        simp only [map_mul, aeval_X, Sum.elim_inl, ← hp' L v aux_sym_6589]; ring⟩
    | inr i =>
      by_cases hi : i ∈ S
      · refine ⟨n + 1, p' * ∏ j ∈ S.erase i, X j, fun L _ _ v aux_sym_6589 => ?_⟩
        have h0 : v i ≠ 0 := (aux_sym_6589 i).1 hi
        simp only [map_mul, map_prod, aeval_X, Sum.elim_inr, ← hp' L v aux_sym_6589, ← Finset.mul_prod_erase S v hi]
        field_simp
        ring
      · refine ⟨0, 0, fun L _ _ v aux_sym_6589 => ?_⟩
        have h0 : v i = 0 := by
          by_contra h
          exact hi ((aux_sym_6589 i).2 h)
        simp [h0]

section AuxNs3918
variable {α K L : Type} [Field K] [Field L] [Algebra E K] [Algebra E L] {ξ : α → K} {x : α → L}

lemma aux_iff_lem_55 (h : AuxNs2546 E ξ x) (hx : ∀ i, ξ i ≠ 0 → x i ≠ 0) (i : α) : ξ i ≠ 0 ↔ x i ≠ 0 :=
  ⟨hx i, fun hxi hξ => hxi (by simpa using h (X i) (by simpa using hξ))⟩

lemma aux_lem_21697 [Finite α] (h : AuxNs2546 E ξ x) (hx : ∀ i, ξ i ≠ 0 → x i ≠ 0) :
    AuxNs2546 E (Sum.elim ξ fun i => (ξ i)⁻¹) (Sum.elim x fun i => (x i)⁻¹) := by
  classical
  have := Fintype.ofFinite α
  intro q hq
  obtain ⟨n, q', hq'⟩ := mvpoly_aeval_iff_of_finset_lem_2 (Finset.univ.filter fun i => ξ i ≠ 0) q
  have h1 := hq' K ξ fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 := hq' L x fun i => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact aux_iff_lem_55 h hx i
  rw [hq, zero_mul] at h1
  have h3 := h q' h1.symm
  rw [← h2] at h3
  refine (mul_eq_zero.mp h3).resolve_right (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i hi => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact hx i hi

lemma aeval_eq_zero_of_mvpoly_lem_9 [Finite α] {β : Type} (h : AuxNs2546 E ξ x) (hx : ∀ i, ξ i ≠ 0 → x i ≠ 0)
    (a b : β → α) (p : MvPolynomial β E) (hp : aeval (fun c => ξ (a c) / ξ (b c)) p = 0) :
    aeval (fun c => x (a c) / x (b c)) p = 0 := by
  have key : ∀ (M : Type) [Field M] [Algebra E M] (v : α → M), aeval (fun c => v (a c) / v (b c)) p =
      aeval (Sum.elim v fun i => (v i)⁻¹) (bind₁ (fun c => X (Sum.inl (a c)) * X (Sum.inr (b c))) p) := by
    intro M _ _ v
    simp only [aeval_bind₁, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, div_eq_mul_inv]
  rw [key] at hp ⊢
  exact aux_lem_21697 h hx _ hp

end AuxNs3918

lemma aux_sym_8037 {β : Type} (O : ValuationSubring E) (p : MvPolynomial β E) (hp : ∀ c ∈ p.coeffs, c ∈ O)
    (v : β → E) (aux_sym_6589 : ∀ b, v b ∈ O) : aeval v p ∈ O := by
  have := eval₂_mem (s := O.toSubring) (f := algebraMap E E) (p := p) (v := v)
    (fun i hi => hp _ (coeff_mem_coeffs _ (mem_support_iff.mp hi))) aux_sym_6589
  exact this


variable {r N : ℕ}

def aux_sym_2194 {K : Type} [Field K] (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (ξ : Option (Fin N) × Fin (r + 1) → K) :
    Set (Fin N × Fin (r + 1)) :=
  {k | Λ k.2 = ∅ ∧ ξ (some k.1, k.2) ≠ 0}

open Classical in
def optionDef_122 (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1)) :
    Fin (r + 1) ⊕ (Fin N × Fin (r + 1)) → Option (Fin N) × Fin (r + 1)
  | .inl l => (none, l)
  | .inr k => if k ∈ S then (some k.1, k.2) else (none, o)

open Classical in
def optionDef_125 (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1)) (ch : Fin N × Fin (r + 1) → Fin (r + 1)) :
    Fin (r + 1) ⊕ (Fin N × Fin (r + 1)) → Option (Fin N) × Fin (r + 1)
  | .inl _ => (none, o)
  | .inr k => if k ∈ S then (some k.1, ch k) else (none, o)

open Classical in
def auxDef_116 (S : Set (Fin N × Fin (r + 1))) (k : Fin N × Fin (r + 1)) :
    MvPolynomial (Fin (r + 1) ⊕ (Fin N × Fin (r + 1))) E :=
  if k ∈ S then X (.inr k) else 0

lemma mvpoly_sum_lem_5 {K : Type} [Field K] [Algebra E K] (Λ : Fin (r + 1) → Finset (Fin (r + 1)))
    (ξ : Option (Fin N) × Fin (r + 1) → K)
    (H : ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → AuxNs5239 Λ O (fun l => ξ (none, l)) →
      ∃ j, AuxNs5239 Λ O fun l => ξ (some j, l))
    (o : Fin (r + 1)) (ch : Fin N × Fin (r + 1) → Fin (r + 1)) (ho : Λ o = ∅) (h_step_52872 : ξ (none, o) ≠ 0)
    (hch : ∀ k ∈ aux_sym_2194 Λ ξ, ξ (some k.1, ch k) ≠ 0) :
    ∃ c : Fin N × Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ (Fin N × Fin (r + 1))) E,
      aeval (fun b => ξ (optionDef_122 (aux_sym_2194 Λ ξ) o b) / ξ (optionDef_125 (aux_sym_2194 Λ ξ) o ch b))
        (1 - ∑ k, c k * auxDef_116 (aux_sym_2194 Λ ξ) k) = 0 := by
  classical
  set S := aux_sym_2194 Λ ξ
  set z : Fin (r + 1) ⊕ (Fin N × Fin (r + 1)) → K := fun b => ξ (optionDef_122 S o b) / ξ (optionDef_125 S o ch b)
  set A := (Algebra.adjoin E (Set.range z)).toSubring
  have h_step_19002 : ∀ b, z b ∈ A := fun b => Algebra.subset_adjoin ⟨b, rfl⟩
  let f : Fin N × Fin (r + 1) → A := fun k => if k ∈ S then ⟨z (.inr k), h_step_19002 _⟩ else 0
  have hf : ∀ k, (f k : K) = aeval z (auxDef_116 (E := E) S k) := by
    intro k
    simp only [f, auxDef_116]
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
  · obtain ⟨V, h_step_1720, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
    have hE : ∀ c, algebraMap E K c ∈ V := fun c => h_step_1720 (Subalgebra.algebraMap_mem _ c)
    have hint : AuxNs5239 Λ V (fun l => ξ (none, l)) := by
      refine ⟨o, ho, h_step_52872, fun l => ?_⟩
      have := h_step_1720 (h_step_19002 (.inl l))
      simpa [z, optionDef_122, optionDef_125] using this
    obtain ⟨j, o', ho', aux_sym_8036, aux_sym_3246⟩ := H V hE hint
    have hk : (j, o') ∈ S := ⟨ho', aux_sym_8036⟩
    have hmem : f (j, o') ∈ Ideal.span (Set.range f) := Ideal.subset_span ⟨_, rfl⟩
    have hlt : V.valuation (A.subtype (f (j, o'))) < 1 :=
      (V.mem_nonunits_iff).1 (hV ⟨_, hmem, rfl⟩)
    have hle := (V.valuation_le_one_iff _).mpr (aux_sym_3246 (ch (j, o')))
    have hu : (A.subtype (f (j, o')) : K) = ξ (some j, o') / ξ (some j, ch (j, o')) := by
      simp [f, hk, z, optionDef_122, optionDef_125]
    rw [hu] at hlt
    have hne' : ξ (some j, ch (j, o')) ≠ 0 := hch _ hk
    have h1 : ξ (some j, o') / ξ (some j, ch (j, o')) * (ξ (some j, ch (j, o')) / ξ (some j, o')) = 1 := by
      field_simp
    have h2 := congrArg V.valuation h1
    rw [map_mul, map_one] at h2
    exact (lt_irrefl _ (h2 ▸ (mul_le_of_le_one_right' hle).trans_lt hlt)).elim

lemma finset_lem_2 {K : Type} [Field K] [Algebra E K] (Λ : Fin (r + 1) → Finset (Fin (r + 1)))
    (ξ : Option (Fin N) × Fin (r + 1) → K)
    (H : ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → AuxNs5239 Λ O (fun l => ξ (none, l)) →
      ∃ j, AuxNs5239 Λ O fun l => ξ (some j, l))
    (o : Fin (r + 1)) (ch : Fin N × Fin (r + 1) → Fin (r + 1)) :
    ∃ T : Finset E, ∀ x : Option (Fin N) × Fin (r + 1) → E, AuxNs2546 E ξ x → (∀ i, ξ i ≠ 0 → x i ≠ 0) →
      ∀ O : ValuationSubring E, (∀ t ∈ T, t ∈ O) → Λ o = ∅ → x (none, o) ≠ 0 →
        (∀ l, x (none, l) / x (none, o) ∈ O) →
        ¬ ∀ k : Fin N × Fin (r + 1), Λ k.2 = ∅ → x (some k.1, k.2) ≠ 0 →
          x (some k.1, ch k) ≠ 0 ∧ O.valuation (x (some k.1, k.2) / x (some k.1, ch k)) < 1 := by
  classical
  by_cases aux_sym_6589 : Λ o = ∅ ∧ ξ (none, o) ≠ 0 ∧ ∀ k ∈ aux_sym_2194 Λ ξ, ξ (some k.1, ch k) ≠ 0
  · obtain ⟨ho, h_step_52872, hch⟩ := aux_sym_6589
    obtain ⟨c, hc⟩ := mvpoly_sum_lem_5 Λ ξ H o ch ho h_step_52872 hch
    refine ⟨Finset.univ.biUnion fun k => (c k).coeffs, fun x hs hx O hO _ hxo hl aux_sym_3246 => ?_⟩
    have hrel := aeval_eq_zero_of_mvpoly_lem_9 hs hx _ _ _ hc
    set S := aux_sym_2194 Λ ξ
    set aux_sym_6799 : Fin (r + 1) ⊕ (Fin N × Fin (r + 1)) → E := fun b => x (optionDef_122 S o b) / x (optionDef_125 S o ch b)
    have hS : ∀ k, k ∈ S → Λ k.2 = ∅ ∧ x (some k.1, k.2) ≠ 0 :=
      fun k hk => ⟨hk.1, (aux_iff_lem_55 hs hx _).1 hk.2⟩
    have h_step_27609 : ∀ b, aux_sym_6799 b ∈ O := by
      rintro (l | k)
      · simpa [aux_sym_6799, optionDef_122, optionDef_125] using hl l
      · by_cases hk : k ∈ S
        · have := (aux_sym_3246 k (hS k hk).1 (hS k hk).2).2.le
          rw [O.valuation_le_one_iff] at this
          simpa [aux_sym_6799, optionDef_122, optionDef_125, hk] using this
        · simp [aux_sym_6799, optionDef_122, optionDef_125, hk, div_self hxo]
    simp only [map_sub, map_one, map_sum, map_mul, sub_eq_zero] at hrel
    have hlt : O.valuation (∑ k, aeval aux_sym_6799 (c k) * aeval aux_sym_6799 (auxDef_116 (E := E) S k)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun k _ => ?_
      rw [map_mul]
      by_cases hk : k ∈ S
      · have h1 : aeval aux_sym_6799 (auxDef_116 (E := E) S k) = x (some k.1, k.2) / x (some k.1, ch k) := by
          simp [auxDef_116, hk, aux_sym_6799, optionDef_122, optionDef_125]
        rw [h1]
        refine (mul_le_of_le_one_left' ?_).trans_lt (aux_sym_3246 k (hS k hk).1 (hS k hk).2).2
        exact (O.valuation_le_one_iff _).mpr (aux_sym_8037 O _
          (fun t ht => hO t (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, ht⟩)) _ h_step_27609)
      · simp [auxDef_116, hk]
    rw [← hrel, map_one] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨∅, fun x hs hx O _ ho hxo _ aux_sym_3246 => ?_⟩
    have h_step_52872 : ξ (none, o) ≠ 0 := (aux_iff_lem_55 hs hx _).2 hxo
    obtain ⟨k, hk, aux_sym_6142⟩ : ∃ k ∈ aux_sym_2194 Λ ξ, ξ (some k.1, ch k) = 0 := by
      by_contra h
      push_neg at h
      exact aux_sym_6589 ⟨ho, h_step_52872, h⟩
    refine (aux_sym_3246 k hk.1 ((aux_iff_lem_55 hs hx _).1 hk.2)).1 ?_
    by_contra h0
    exact (aux_iff_lem_55 hs hx _).2 h0 aux_sym_6142

end AuxNs1174

theorem aux_lem_14095 : AuxNs1174 := by
  classical
  intro r N Λ E K _ _ _ ξ H
  choose T hT using fun p : Fin (r + 1) × (Fin N × Fin (r + 1) → Fin (r + 1)) =>
    AuxNs1174.finset_lem_2 Λ ξ H p.1 p.2
  refine ⟨Finset.univ.biUnion T, fun x hs hx O hO hint => ?_⟩
  by_contra hno
  push_neg at hno
  obtain ⟨o, ho, hxo, hl⟩ := hint
  have h_step_35259 : ∀ k : Fin N × Fin (r + 1), Λ k.2 = ∅ → x (some k.1, k.2) ≠ 0 →
      ∃ l, x (some k.1, l) / x (some k.1, k.2) ∉ O := by
    intro k hk aux_sym_8036
    by_contra h
    push_neg at h
    exact hno k.1 ⟨k.2, hk, aux_sym_8036, h⟩
  choose! ch hch using h_step_35259
  refine hT (o, ch) x hs hx O (fun t ht => hO t (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, ht⟩)) ho hxo hl ?_
  intro k hk aux_sym_8036
  have h1 := hch k hk aux_sym_8036
  have h0 : x (some k.1, ch k) ≠ 0 := by
    intro h
    apply h1
    rw [h, zero_div]
    exact O.zero_mem
  refine ⟨h0, ?_⟩
  rw [← O.valuation_le_one_iff, not_le] at h1
  rw [← inv_div]
  exact (O.valuation.one_lt_val_iff (div_ne_zero h0 aux_sym_8036)).1 h1

end AuxNs3019.AuxNs3294
