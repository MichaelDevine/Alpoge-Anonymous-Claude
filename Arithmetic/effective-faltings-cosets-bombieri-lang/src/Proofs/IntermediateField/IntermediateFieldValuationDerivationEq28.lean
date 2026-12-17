module
public import Proofs.IntermediateField.IntermediateFieldDerivationPoly10

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs289
open Polynomial aux_sym_5167.V.AuxNs5957

namespace AuxNs57

variable {M : Type} [Field M]

section auxDef_9075
variable [CharZero M] (D : Derivation ℚ M M)

theorem aux_eq_lem_6153 {a b : M} (ha : a ≠ 0) (hb : b ≠ 0) :
    D (a * b) / (a * b) = D a / a + D b / b := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem aux_lem_19209 {a b : M} (ha : a ≠ 0) (hb : b ≠ 0) :
    D (a / b) / (a / b) = D a / a - D b / b := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem sum_prod_eq_of_multiset_lem_3 (s : Multiset M) (hs : ∀ a ∈ s, a ≠ 0) :
    D s.prod / s.prod = (s.map fun a => D a / a).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hs' : ∀ c ∈ s, c ≠ 0 := fun c hc => hs c (Multiset.mem_cons_of_mem hc)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      aux_eq_lem_6153 D (hs a (Multiset.mem_cons_self a s)) (Multiset.prod_ne_zero fun h => hs' 0 h rfl), ih hs']

end auxDef_9075

section Valuation
variable {O : ValuationSubring M}

theorem aux_lt_lem_529 {y z : M} (h : O.valuation y < O.valuation z) : O.valuation (y / z) < 1 := by
  rw [map_div₀, div_lt_one₀ (lt_of_le_of_lt zero_le h)]
  exact h

theorem aux_le_lem_8695 {y z : M} (hz : z ≠ 0) (h : O.valuation y ≤ O.valuation z) :
    O.valuation (y / z) ≤ 1 := by
  rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz))]
  exact h

theorem sum_le_of_multiset_lem (s : Multiset M) (f : M → M) (h : ∀ a ∈ s, O.valuation (f a) ≤ 1) :
    O.valuation (s.map f).sum ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact Valuation.map_add_le _ (h a (Multiset.mem_cons_self a s))
      (ih fun c hc => h c (Multiset.mem_cons_of_mem hc))

theorem sum_lt_of_multiset_lem (s : Multiset M) (f : M → M) (h : ∀ a ∈ s, O.valuation (f a) < 1) :
    O.valuation (s.map f).sum < 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact Valuation.map_add_lt _ (h a (Multiset.mem_cons_self a s))
      (ih fun c hc => h c (Multiset.mem_cons_of_mem hc))

end Valuation

section Comparison
variable (O : ValuationSubring M) (x a₀ b : M)

def auxDef_13949 (a : M) : M :=
  if O.valuation (x - a₀) < O.valuation (a₀ - a) then a₀ - a else b

variable {O x a₀ b}

theorem aux_eq_lem_2477 {a : M} (h : O.valuation (x - a₀) < O.valuation (a₀ - a)) :
    auxDef_13949 O x a₀ b a = a₀ - a := by
  simp [auxDef_13949, h]

theorem aux_eq_lem_11745 {a : M} (h : ¬ O.valuation (x - a₀) < O.valuation (a₀ - a)) :
    auxDef_13949 O x a₀ b a = b := by
  simp [auxDef_13949, h]

theorem aux_ne_zero_lem_911 (hb : b ≠ 0) (a : M) : auxDef_13949 O x a₀ b a ≠ 0 := by
  unfold auxDef_13949
  split_ifs with h
  · intro h0
    rw [h0, map_zero] at h
    exact not_lt_zero h
  · exact hb

theorem aux_eq_lem_5559 {a : M} (h : O.valuation (x - a₀) < O.valuation (a₀ - a)) :
    O.valuation (x - a) = O.valuation (a₀ - a) := by
  have : x - a = (x - a₀) + (a₀ - a) := by ring
  rw [this, Valuation.map_add_eq_of_lt_right _ h]

theorem aux_eq_lem_3268 {a : M} (h_step_42453 : O.valuation (x - a₀) ≤ O.valuation (x - a))
    (h : ¬ O.valuation (x - a₀) < O.valuation (a₀ - a)) : O.valuation (x - a) = O.valuation (x - a₀) := by
  refine le_antisymm ?_ h_step_42453
  have : x - a = (x - a₀) + (a₀ - a) := by ring
  rw [this]
  exact Valuation.map_add_le _ le_rfl (not_lt.1 h)

theorem prod_eq_of_multiset_lem_2 (hvb : O.valuation b = O.valuation (x - a₀)) (s : Multiset M)
    (h_step_42453 : ∀ a ∈ s, O.valuation (x - a₀) ≤ O.valuation (x - a)) :
    O.valuation (s.map (x - ·)).prod = O.valuation (s.map (auxDef_13949 O x a₀ b)).prod := by
  rw [map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a ha => ?_
  simp only [Function.comp_apply]
  by_cases h : O.valuation (x - a₀) < O.valuation (a₀ - a)
  · rw [aux_eq_lem_2477 h, aux_eq_lem_5559 h]
  · rw [aux_eq_lem_11745 h, aux_eq_lem_3268 (h_step_42453 a ha) h, hvb]

theorem prod_exists_of_multiset_lem (hb1 : O.valuation b = 1) (s : Multiset M)
    (h_step_42453 : ∀ a ∈ s, O.valuation (x - a₀) ≤ O.valuation (x - a)) :
    ∃ n : ℕ, O.valuation (s.map (x - ·)).prod =
      O.valuation (s.map (auxDef_13949 O x a₀ b)).prod * O.valuation (x - a₀) ^ n := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    obtain ⟨n, hn⟩ := ih fun c hc => h_step_42453 c (Multiset.mem_cons_of_mem hc)
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, hn]
    by_cases h : O.valuation (x - a₀) < O.valuation (a₀ - a)
    · refine ⟨n, ?_⟩
      rw [aux_eq_lem_2477 h, aux_eq_lem_5559 h]
      ac_rfl
    · refine ⟨n + 1, ?_⟩
      rw [aux_eq_lem_11745 h, aux_eq_lem_3268 (h_step_42453 a (Multiset.mem_cons_self a s)) h, hb1, one_mul,
        pow_succ]
      ac_rfl

section AuxNs4363
variable [CharZero M]

theorem eq_of_derivation_lem_449 (D : Derivation ℚ M M) (hb : b ≠ 0) (hx : D x = D a₀ + (x - a₀) * (D b / b)) (a : M) :
    D (x - a) = (x - a) * (D b / b) + (a₀ - a) * (D ((a₀ - a) / b) / ((a₀ - a) / b)) := by
  by_cases hu : a₀ - a = 0
  · obtain rfl : a = a₀ := (sub_eq_zero.1 hu).symm
    rw [map_sub, hx]
    ring
  · have h1 : D ((a₀ - a) / b) = (b * D (a₀ - a) - (a₀ - a) * D b) / b ^ 2 := by
      rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [map_sub D x a, hx, h1, map_sub D a₀ a]
    field_simp
    ring

theorem le_of_derivation_lem_124 (strict : Prop) (D : Derivation ℚ M M) (hb : b ≠ 0)
    (hx : D x = D a₀ + (x - a₀) * (D b / b)) {a : M} (hxa : x - a ≠ 0)
    (h_step_42453 : O.valuation (x - a₀) ≤ O.valuation (x - a))
    (hbound : auxDef_5298 O strict D ((a₀ - a) / b))
    (h_step_44515 : O.valuation (a₀ - a) = O.valuation (x - a₀) → O.valuation ((a₀ - a) / b) = 1) :
    O.valuation (D (x - a) / (x - a) - D (auxDef_13949 O x a₀ b a) / auxDef_13949 O x a₀ b a) ≤ 1 ∧
      (strict → O.valuation
        (D (x - a) / (x - a) - D (auxDef_13949 O x a₀ b a) / auxDef_13949 O x a₀ b a) < 1) := by
  have key : D (x - a) / (x - a) =
      D b / b + (a₀ - a) / (x - a) * (D ((a₀ - a) / b) / ((a₀ - a) / b)) := by
    rw [eq_of_derivation_lem_449 D hb hx a, add_div, mul_div_cancel_left₀ _ hxa]
    ring
  have hr := hbound.1
  unfold auxDef_13949
  split_ifs with h_step_54295
  · have hu : a₀ - a ≠ 0 := by
      intro h
      rw [h, map_zero] at h_step_54295
      exact not_lt_zero h_step_54295
    have hw : D (a₀ - a) / (a₀ - a) = D b / b + D ((a₀ - a) / b) / ((a₀ - a) / b) := by
      rw [aux_lem_19209 D hu hb]
      ring
    have h1 : (a₀ - a) / (x - a) - 1 = -((x - a₀) / (x - a)) := by
      field_simp
      ring
    have he : D (x - a) / (x - a) - D (a₀ - a) / (a₀ - a) =
        -((x - a₀) / (x - a)) * (D ((a₀ - a) / b) / ((a₀ - a) / b)) := by
      rw [key, hw]
      linear_combination (D ((a₀ - a) / b) / ((a₀ - a) / b)) * h1
    have h_step_41736 : O.valuation ((x - a₀) / (x - a)) < 1 :=
      aux_lt_lem_529 (by rw [aux_eq_lem_5559 h_step_54295]; exact h_step_54295)
    have hlt : O.valuation (-((x - a₀) / (x - a)) * (D ((a₀ - a) / b) / ((a₀ - a) / b))) < 1 := by
      rw [map_mul, Valuation.map_neg]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hr) h_step_41736
    rw [he]
    exact ⟨hlt.le, fun _ => hlt⟩
  · have he : D (x - a) / (x - a) - D b / b =
        (a₀ - a) / (x - a) * (D ((a₀ - a) / b) / ((a₀ - a) / b)) := by
      rw [key]
      ring
    have hle : O.valuation (a₀ - a) ≤ O.valuation (x - a₀) := not_lt.1 h_step_54295
    have hint : O.valuation ((a₀ - a) / (x - a)) ≤ 1 := aux_le_lem_8695 hxa (hle.trans h_step_42453)
    rw [he, map_mul]
    refine ⟨mul_le_one' hint hr, fun hs => ?_⟩
    rcases hle.lt_or_eq with hlt | heq
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' hr) (aux_lt_lem_529 (hlt.trans_le h_step_42453))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' hint) (hbound.2 hs (h_step_44515 heq))

theorem prod_of_derivation_multiset_lem (strict : Prop) (D : Derivation ℚ M M) {c : M} {P Q : Multiset M}
    (hb : b ≠ 0) (hc : c ≠ 0) (hx : D x = D a₀ + (x - a₀) * (D b / b))
    (hxa : ∀ a ∈ P + Q, x - a ≠ 0) (h_step_42453 : ∀ a ∈ P + Q, O.valuation (x - a₀) ≤ O.valuation (x - a))
    (hbound : ∀ a ∈ P + Q, auxDef_5298 O strict D ((a₀ - a) / b))
    (h_step_44515 : ∀ a ∈ P + Q, O.valuation (a₀ - a) = O.valuation (x - a₀) → O.valuation ((a₀ - a) / b) = 1)
    (aux_sym_1515 : O.valuation (c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod) = 1 →
      O.valuation (c * (P.map (auxDef_13949 O x a₀ b)).prod / (Q.map (auxDef_13949 O x a₀ b)).prod) = 1)
    (hcomp : auxDef_5298 O strict D
      (c * (P.map (auxDef_13949 O x a₀ b)).prod / (Q.map (auxDef_13949 O x a₀ b)).prod)) :
    auxDef_5298 O strict D (c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod) := by
  have hP : ∀ a ∈ P, a ∈ P + Q := fun a ha => Multiset.mem_add.2 (Or.inl ha)
  have hQ : ∀ a ∈ Q, a ∈ P + Q := fun a ha => Multiset.mem_add.2 (Or.inr ha)
  have hw0 : ∀ a ∈ P + Q, auxDef_13949 O x a₀ b a ≠ 0 := fun a _ => aux_ne_zero_lem_911 hb a
  have aux_sym_8200 : ∀ (f : M → M) (s : Multiset M), (∀ a ∈ s, f a ≠ 0) → (s.map f).prod ≠ 0 := by
    intro f s hs h
    obtain ⟨a, ha, h0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
    exact hs a ha h0
  have hmem : ∀ (f : M → M) (s : Multiset M), (∀ a ∈ s, f a ≠ 0) → ∀ y ∈ s.map f, y ≠ 0 := by
    intro f s hs y hy
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
    exact hs a ha
  have hsplit : ∀ f : M → M, (∀ a ∈ P + Q, f a ≠ 0) →
      D (c * (P.map f).prod / (Q.map f).prod) / (c * (P.map f).prod / (Q.map f).prod) =
        D c / c + (P.map fun a => D (f a) / f a).sum - (Q.map fun a => D (f a) / f a).sum := by
    intro f hf
    have hfP : ∀ a ∈ P, f a ≠ 0 := fun a ha => hf a (hP a ha)
    have h_step_34161 : ∀ a ∈ Q, f a ≠ 0 := fun a ha => hf a (hQ a ha)
    rw [aux_lem_19209 D (mul_ne_zero hc (aux_sym_8200 f P hfP)) (aux_sym_8200 f Q h_step_34161), aux_eq_lem_6153 D hc (aux_sym_8200 f P hfP),
      sum_prod_eq_of_multiset_lem_3 D _ (hmem f P hfP), sum_prod_eq_of_multiset_lem_3 D _ (hmem f Q h_step_34161), Multiset.map_map, Multiset.map_map]
    rfl
  have hdiff : D (c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod) / (c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod) =
      D (c * (P.map (auxDef_13949 O x a₀ b)).prod / (Q.map (auxDef_13949 O x a₀ b)).prod) /
          (c * (P.map (auxDef_13949 O x a₀ b)).prod / (Q.map (auxDef_13949 O x a₀ b)).prod) +
        ((P.map fun a => D (x - a) / (x - a) - D (auxDef_13949 O x a₀ b a) / auxDef_13949 O x a₀ b a).sum -
          (Q.map fun a => D (x - a) / (x - a) - D (auxDef_13949 O x a₀ b a) / auxDef_13949 O x a₀ b a).sum) := by
    rw [hsplit (fun a => x - a) hxa, hsplit (auxDef_13949 O x a₀ b) hw0, Multiset.sum_map_sub, Multiset.sum_map_sub]
    ring
  have h_step_1806 := fun a (ha : a ∈ P + Q) =>
    le_of_derivation_lem_124 strict D hb hx (hxa a ha) (h_step_42453 a ha) (hbound a ha) (h_step_44515 a ha)
  refine ⟨?_, fun hs aux_sym_6589 => ?_⟩
  · rw [hdiff]
    exact Valuation.map_add_le _ hcomp.1 (Valuation.map_sub_le _
      (sum_le_of_multiset_lem P _ fun a ha => (h_step_1806 a (hP a ha)).1)
      (sum_le_of_multiset_lem Q _ fun a ha => (h_step_1806 a (hQ a ha)).1))
  · rw [hdiff]
    exact Valuation.map_add_lt _ (hcomp.2 hs (aux_sym_1515 aux_sym_6589)) (Valuation.map_sub_lt _
      (sum_lt_of_multiset_lem P _ fun a ha => (h_step_1806 a (hP a ha)).2 hs)
      (sum_lt_of_multiset_lem Q _ fun a ha => (h_step_1806 a (hQ a ha)).2 hs))

end AuxNs4363

end Comparison

variable [CharZero M]

theorem aux_eq_lem_3479 {Γ : Type*} [CommGroupWithZero Γ] {y δ : Γ} {n m : ℕ} (hδ : δ ≠ 0)
    (h : y * δ ^ n = δ ^ m) (aux_sym_8036 : ∀ k : ℕ, 0 < k → δ ^ k ≠ y ∧ δ ^ k ≠ y⁻¹) : y = 1 := by
  rcases le_or_gt n m with hnm | hnm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [pow_add, mul_comm (δ ^ n)] at h
    have hy : y = δ ^ k := mul_right_cancel₀ (pow_ne_zero n hδ) h
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hy, hk, pow_zero]
    · exact absurd hy.symm (aux_sym_8036 k hk).1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    have h' : y * δ ^ (k + 1) * δ ^ m = 1 * δ ^ m := by
      rw [one_mul, mul_assoc, ← pow_add]
      convert h using 3
      omega
    have h1 : y * δ ^ (k + 1) = 1 := mul_right_cancel₀ (pow_ne_zero m hδ) h'
    exact absurd (eq_inv_of_mul_eq_one_right h1) (aux_sym_8036 (k + 1) k.succ_pos).2

theorem eq_of_intermediate_field_lem_38 (O : ValuationSubring M) (K₀ : IntermediateField ℚ M) [IsAlgClosed K₀] {h : M}
    (hh : h ∈ K₀) {γ : O.ValueGroup} {k : ℕ} (hk : 0 < k) (aux_sym_6589 : O.valuation h = γ ^ k) :
    ∃ w ∈ K₀, O.valuation w = γ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (⟨h, hh⟩ : K₀) hk
  refine ⟨z, z.2, ?_⟩
  have hz' : (z : M) ^ k = h := by simpa using congrArg (fun t : K₀ => (t : M)) hz
  have : O.valuation (z : M) ^ k = γ ^ k := by rw [← map_pow, hz', aux_sym_6589]
  exact (pow_left_inj₀ zero_le zero_le hk.ne').1 this

theorem multiset_prod_eq_of_intermediate_field_lem (K₀ : IntermediateField ℚ M) [IsAlgClosed K₀] (x : M) {g : M}
    (hg : g ∈ K₀ ⊔ IntermediateField.adjoin ℚ {x}) :
    ∃ (c : M) (P Q : Multiset M), c ∈ K₀ ∧ (∀ a ∈ P + Q, a ∈ K₀) ∧
      g = c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod := by
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.mem_restrictScalars,
    IntermediateField.mem_adjoin_simple_iff] at hg
  obtain ⟨r, s, rfl⟩ := hg
  have key : ∀ p : K₀[X],
      aeval x p = (p.leadingCoeff : M) * ((p.roots.map fun a : K₀ => (a : M)).map (x - ·)).prod := by
    intro p
    conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
    simp [map_multiset_prod, Multiset.map_map]
  refine ⟨(r.leadingCoeff : M) / s.leadingCoeff, r.roots.map fun a : K₀ => (a : M),
    s.roots.map fun a : K₀ => (a : M), div_mem r.leadingCoeff.2 s.leadingCoeff.2, ?_, ?_⟩
  · intro a ha
    rcases Multiset.mem_add.1 ha with ha | ha <;>
    · obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 ha
      exact y.2
  · rw [key r, key s]
    ring

theorem aux_mem_lem_1779 (K₀ : IntermediateField ℚ M) [IsAlgClosed K₀] {x : M} (h : IsAlgebraic K₀ x) :
    x ∈ K₀ := by
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible K₀ (minpoly.irreducible h.isIntegral)
  obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 (natDegree_eq_of_degree_eq_some h1)
  rw [← hy]
  exact y.2

theorem derivation_lem (dual : intermediateFieldDerivationDef_9) (K₀ : IntermediateField ℚ M) {x : M}
    (hx : Transcendental K₀ x) : ∃ E : Derivation ℚ M M, (∀ y ∈ K₀, E y = 0) ∧ E x = 1 := by
  have hind : AlgebraicIndepOn K₀ id ({x} : Set M) :=
    (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set M))).2 hx
  obtain ⟨t, hxt, ht⟩ := exists_isTranscendenceBasis_superset hind
  classical
  obtain ⟨E, h_step_4308, aux_sym_4735⟩ := dual M K₀ t ((↑) : t → M) ht
  refine ⟨E ⟨x, hxt rfl⟩, h_step_4308 _, ?_⟩
  simpa using aux_sym_4735 ⟨x, hxt rfl⟩ ⟨x, hxt rfl⟩

end AuxNs57

open AuxNs57

theorem aux_lem_14731 : auxDef_2788 := by
  intro dual M _ _ O K₀ hK₀ x
  by_cases hxK : x ∈ K₀
  · have hsup : K₀ ⊔ IntermediateField.adjoin ℚ {x} = K₀ :=
      sup_eq_left.2 (IntermediateField.adjoin_simple_le_iff.2 hxK)
    intro Ξ h_step_53136
    exact ⟨Ξ, fun g hg => hsup ▸ h_step_53136 g hg, fun strict D hD => ⟨D, fun _ _ => rfl, hD⟩⟩
  classical
  have aux_sym_6778 : Transcendental K₀ x := fun h => hxK (aux_mem_lem_1779 K₀ h)
  obtain ⟨E, h_step_4308, aux_sym_4735⟩ := derivation_lem dual K₀ aux_sym_6778
  have hxa : ∀ a ∈ K₀, x - a ≠ 0 := fun a ha h => hxK (sub_eq_zero.1 h ▸ ha)
  intro Ξ h_step_53136
  choose c P Q h_step_55273 hPQ hfac using fun g : Ξ => multiset_prod_eq_of_intermediate_field_lem K₀ x (h_step_53136 g g.2)
  let A : Finset M := insert 0 (Ξ.attach.biUnion fun g => (P g + Q g).toFinset)
  have hA : ∀ a ∈ A, a ∈ K₀ := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact zero_mem _
    · obtain ⟨g, -, hg⟩ := Finset.mem_biUnion.1 ha
      exact hPQ g a (Multiset.mem_toFinset.1 hg)
  have h_step_2203 : ∀ (g : Ξ), ∀ a ∈ P g + Q g, a ∈ A := fun g a ha =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨g, Finset.mem_attach _ _, Multiset.mem_toFinset.2 ha⟩)
  obtain ⟨a₀, h_step_19421, ha₀⟩ := A.exists_min_image (fun a => O.valuation (x - a)) ⟨0, Finset.mem_insert_self _ _⟩
  have hδ : x - a₀ ≠ 0 := hxa a₀ (hA a₀ h_step_19421)
  have h_step_29792 : O.valuation (x - a₀) ≠ 0 := (Valuation.ne_zero_iff _).2 hδ
  obtain ⟨b, h_step_44602, aux_sym_989, h_step_47102⟩ : ∃ b ∈ K₀, b ≠ 0 ∧ (O.valuation b = O.valuation (x - a₀) ∨
      (b = 1 ∧ ∀ h ∈ K₀, O.valuation h ≠ O.valuation (x - a₀))) := by
    by_cases hex : ∃ h ∈ K₀, O.valuation h = O.valuation (x - a₀)
    · obtain ⟨h, hK, aux_sym_6589⟩ := hex
      refine ⟨h, hK, fun h0 => ?_, Or.inl aux_sym_6589⟩
      rw [h0, map_zero] at aux_sym_6589
      exact h_step_29792 aux_sym_6589.symm
    · simp only [not_exists, not_and] at hex
      exact ⟨1, one_mem _, one_ne_zero, Or.inr ⟨rfl, hex⟩⟩
  have hwK : ∀ a ∈ K₀, auxDef_13949 O x a₀ b a ∈ K₀ := by
    intro a ha
    unfold auxDef_13949
    split_ifs
    · exact sub_mem (hA a₀ h_step_19421) ha
    · exact h_step_44602
  have h_step_24715 : ∀ s : Multiset M, (∀ a ∈ s, a ∈ K₀) → (s.map (auxDef_13949 O x a₀ b)).prod ∈ K₀ := by
    intro s hs
    refine multiset_prod_mem _ fun y hy => ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
    exact hwK a (hs a ha)
  have h_step_15411 : ∀ g : Ξ, c g * ((P g).map (auxDef_13949 O x a₀ b)).prod /
      ((Q g).map (auxDef_13949 O x a₀ b)).prod ∈ K₀ := fun g =>
    div_mem (mul_mem (h_step_55273 g) (h_step_24715 _ fun a ha => hPQ g a (Multiset.mem_add.2 (Or.inl ha))))
      (h_step_24715 _ fun a ha => hPQ g a (Multiset.mem_add.2 (Or.inr ha)))
  let h_step_25781 : Finset M := A.image (fun a => (a₀ - a) / b) ∪ Ξ.attach.image fun g =>
    c g * ((P g).map (auxDef_13949 O x a₀ b)).prod / ((Q g).map (auxDef_13949 O x a₀ b)).prod
  have h_step_52352 : ∀ y ∈ h_step_25781, y ∈ K₀ := by
    intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      exact div_mem (sub_mem (hA a₀ h_step_19421) (hA a ha)) h_step_44602
    · obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hy
      exact h_step_15411 g
  refine ⟨h_step_25781, h_step_52352, fun strict D hD => ?_⟩
  obtain ⟨D', h_step_26867, h_step_12819⟩ : ∃ D' : Derivation ℚ M M, (∀ y ∈ K₀, D' y = D y) ∧
      D' x = D a₀ + (x - a₀) * (D b / b) :=
    ⟨D + (D a₀ + (x - a₀) * (D b / b) - D x) • E, fun y hy => by simp [h_step_4308 y hy], by simp [aux_sym_4735]⟩
  rw [← h_step_26867 a₀ (hA a₀ h_step_19421), ← h_step_26867 b h_step_44602] at h_step_12819
  have hbound : ∀ y ∈ h_step_25781, auxDef_5298 O strict D' y := by
    intro y hy
    unfold auxDef_5298
    rw [h_step_26867 y (h_step_52352 y hy)]
    exact hD y hy
  refine ⟨D', h_step_26867, fun g hg => ?_⟩
  by_cases hg0 : g = 0
  · subst hg0
    simp [auxDef_5298]
  have hfg : g = c ⟨g, hg⟩ * ((P ⟨g, hg⟩).map (x - ·)).prod / ((Q ⟨g, hg⟩).map (x - ·)).prod :=
    hfac ⟨g, hg⟩
  have hc0 : c ⟨g, hg⟩ ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_div] at hfg
    exact hg0 hfg
  have h_step_42453 : ∀ a ∈ P ⟨g, hg⟩ + Q ⟨g, hg⟩, O.valuation (x - a₀) ≤ O.valuation (x - a) :=
    fun a ha => ha₀ a (h_step_2203 _ a ha)
  have h_step_38524 : ∀ a ∈ P ⟨g, hg⟩, O.valuation (x - a₀) ≤ O.valuation (x - a) :=
    fun a ha => h_step_42453 a (Multiset.mem_add.2 (Or.inl ha))
  have h_step_16473 : ∀ a ∈ Q ⟨g, hg⟩, O.valuation (x - a₀) ≤ O.valuation (x - a) :=
    fun a ha => h_step_42453 a (Multiset.mem_add.2 (Or.inr ha))
  rw [hfg]
  refine prod_of_derivation_multiset_lem strict D' aux_sym_989 hc0 h_step_12819 (fun a ha => hxa a (hA a (h_step_2203 _ a ha))) h_step_42453
    (fun a ha => hbound _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (h_step_2203 _ a ha)))) ?_ ?_
    (hbound _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))))
  · intro a ha heq
    rcases h_step_47102 with hvb | ⟨-, hnone⟩
    · rw [map_div₀, heq, hvb, div_self h_step_29792]
    · exact absurd heq (hnone _ (sub_mem (hA a₀ h_step_19421) (hA a (h_step_2203 _ a ha))))
  · rcases h_step_47102 with hvb | ⟨rfl, hnone⟩
    · have aux_sym_6589 : O.valuation (c ⟨g, hg⟩ * ((P ⟨g, hg⟩).map (x - ·)).prod / ((Q ⟨g, hg⟩).map (x - ·)).prod) =
          O.valuation (c ⟨g, hg⟩ * ((P ⟨g, hg⟩).map (auxDef_13949 O x a₀ b)).prod /
            ((Q ⟨g, hg⟩).map (auxDef_13949 O x a₀ b)).prod) := by
        rw [map_div₀, map_mul, map_div₀, map_mul, prod_eq_of_multiset_lem_2 hvb _ h_step_38524, prod_eq_of_multiset_lem_2 hvb _ h_step_16473]
      exact fun h1 => aux_sym_6589 ▸ h1
    · intro h1
      obtain ⟨n, hn⟩ := prod_exists_of_multiset_lem (b := 1) (map_one _) (P ⟨g, hg⟩) h_step_38524
      obtain ⟨m, hm⟩ := prod_exists_of_multiset_lem (b := 1) (map_one _) (Q ⟨g, hg⟩) h_step_16473
      have h_step_25255 : O.valuation ((Q ⟨g, hg⟩).map (auxDef_13949 O x a₀ 1)).prod ≠ 0 := by
        refine (Valuation.ne_zero_iff _).2 fun h => ?_
        obtain ⟨a, -, h0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
        exact aux_ne_zero_lem_911 one_ne_zero a h0
      refine aux_eq_lem_3479 (n := n) (m := m) h_step_29792 ?_ fun k hk => ⟨fun heq => ?_, fun heq => ?_⟩
      · rw [map_div₀, map_mul, hn, hm, div_eq_one_iff_eq (mul_ne_zero h_step_25255 (pow_ne_zero _ h_step_29792))] at h1
        rw [map_div₀, map_mul, div_mul_eq_mul_div, div_eq_iff h_step_25255, mul_assoc, h1, mul_comm]
      · obtain ⟨w, hwK, hw⟩ := eq_of_intermediate_field_lem_38 O K₀ (h_step_15411 ⟨g, hg⟩) hk heq.symm
        exact hnone w hwK hw
      · obtain ⟨w, hwK, hw⟩ := eq_of_intermediate_field_lem_38 O K₀ (inv_mem (h_step_15411 ⟨g, hg⟩)) hk
          (by rw [map_inv₀]; exact heq.symm)
        exact hnone w hwK hw

end aux_sym_5167.V.AuxNs289
