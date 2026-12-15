module
public import Proofs.ArtinGalois.CoreArithmeticNs144DefsLePred10

@[expose] public section

noncomputable section
namespace Arithmetic2.V.CoreArithmeticNs144
open Polynomial Arithmetic2.V.MatrixLinearNs2526

namespace CoreArithmeticNs24

variable {M : Type} [Field M]

section ArtinGaloisStruct418
variable [CharZero M] (D : Derivation ℚ M M)

theorem artin_galois_eq_lem_3808 {a b : M} (ha : a ≠ 0) (hb : b ≠ 0) :
    D (a * b) / (a * b) = D a / a + D b / b := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem matrix_linear_eq_lem_8130 {a b : M} (ha : a ≠ 0) (hb : b ≠ 0) :
    D (a / b) / (a / b) = D a / a - D b / b := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem artin_galois_eq_lem_7348 (s : Multiset M) (hs : ∀ a ∈ s, a ≠ 0) :
    D s.prod / s.prod = (s.map fun a => D a / a).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hs' : ∀ c ∈ s, c ≠ 0 := fun c hc => hs c (Multiset.mem_cons_of_mem hc)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      artin_galois_eq_lem_3808 D (hs a (Multiset.mem_cons_self a s)) (Multiset.prod_ne_zero fun h => hs' 0 h rfl), ih hs']

end ArtinGaloisStruct418

section Valuation
variable {O : ValuationSubring M}

theorem val_ne_zero_lem_38 {y z : M} (h : O.valuation y < O.valuation z) : O.valuation (y / z) < 1 := by
  rw [map_div₀, div_lt_one₀ (lt_of_le_of_lt zero_le h)]
  exact h

theorem val_le_lem_250 {y z : M} (hz : z ≠ 0) (h : O.valuation y ≤ O.valuation z) :
    O.valuation (y / z) ≤ 1 := by
  rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz))]
  exact h

theorem val_le_lem_58 (s : Multiset M) (f : M → M) (h : ∀ a ∈ s, O.valuation (f a) ≤ 1) :
    O.valuation (s.map f).sum ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact Valuation.map_add_le _ (h a (Multiset.mem_cons_self a s))
      (ih fun c hc => h c (Multiset.mem_cons_of_mem hc))

theorem val_lt_lem_184 (s : Multiset M) (f : M → M) (h : ∀ a ∈ s, O.valuation (f a) < 1) :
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

def IsValLtPred10 (a : M) : M :=
  if O.valuation (x - a₀) < O.valuation (a₀ - a) then a₀ - a else b

variable {O x a₀ b}

theorem artin_galois_eq_of_val_lem_4 {a : M} (h : O.valuation (x - a₀) < O.valuation (a₀ - a)) :
    IsValLtPred10 O x a₀ b a = a₀ - a := by
  simp [IsValLtPred10, h]

theorem artin_galois_eq_of_val_lem_18 {a : M} (h : ¬ O.valuation (x - a₀) < O.valuation (a₀ - a)) :
    IsValLtPred10 O x a₀ b a = b := by
  simp [IsValLtPred10, h]

theorem val_ne_zero_lem_92 (hb : b ≠ 0) (a : M) : IsValLtPred10 O x a₀ b a ≠ 0 := by
  unfold IsValLtPred10
  split_ifs with h
  · intro h0
    rw [h0, map_zero] at h
    exact not_lt_zero h
  · exact hb

theorem val_eq_lem_178 {a : M} (h : O.valuation (x - a₀) < O.valuation (a₀ - a)) :
    O.valuation (x - a) = O.valuation (a₀ - a) := by
  have : x - a = (x - a₀) + (a₀ - a) := by ring
  rw [this, Valuation.map_add_eq_of_lt_right _ h]

theorem val_eq_lem_116 {a : M} (h_step_hyp_47996 : O.valuation (x - a₀) ≤ O.valuation (x - a))
    (h : ¬ O.valuation (x - a₀) < O.valuation (a₀ - a)) : O.valuation (x - a) = O.valuation (x - a₀) := by
  refine le_antisymm ?_ h_step_hyp_47996
  have : x - a = (x - a₀) + (a₀ - a) := by ring
  rw [this]
  exact Valuation.map_add_le _ le_rfl (not_lt.1 h)

theorem val_eq_lem_152 (hvb : O.valuation b = O.valuation (x - a₀)) (s : Multiset M)
    (h_step_hyp_47996 : ∀ a ∈ s, O.valuation (x - a₀) ≤ O.valuation (x - a)) :
    O.valuation (s.map (x - ·)).prod = O.valuation (s.map (IsValLtPred10 O x a₀ b)).prod := by
  rw [map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a ha => ?_
  simp only [Function.comp_apply]
  by_cases h : O.valuation (x - a₀) < O.valuation (a₀ - a)
  · rw [artin_galois_eq_of_val_lem_4 h, val_eq_lem_178 h]
  · rw [artin_galois_eq_of_val_lem_18 h, val_eq_lem_116 (h_step_hyp_47996 a ha) h, hvb]

theorem val_eq_lem_446 (hb1 : O.valuation b = 1) (s : Multiset M)
    (h_step_hyp_47996 : ∀ a ∈ s, O.valuation (x - a₀) ≤ O.valuation (x - a)) :
    ∃ n : ℕ, O.valuation (s.map (x - ·)).prod =
      O.valuation (s.map (IsValLtPred10 O x a₀ b)).prod * O.valuation (x - a₀) ^ n := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    obtain ⟨n, hn⟩ := ih fun c hc => h_step_hyp_47996 c (Multiset.mem_cons_of_mem hc)
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, hn]
    by_cases h : O.valuation (x - a₀) < O.valuation (a₀ - a)
    · refine ⟨n, ?_⟩
      rw [artin_galois_eq_of_val_lem_4 h, val_eq_lem_178 h]
      ac_rfl
    · refine ⟨n + 1, ?_⟩
      rw [artin_galois_eq_of_val_lem_18 h, val_eq_lem_116 (h_step_hyp_47996 a (Multiset.mem_cons_self a s)) h, hb1, one_mul,
        pow_succ]
      ac_rfl

section PolynomialRingsNs1502
variable [CharZero M]

theorem artin_galois_eq_lem_6130 (D : Derivation ℚ M M) (hb : b ≠ 0) (hx : D x = D a₀ + (x - a₀) * (D b / b)) (a : M) :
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

theorem val_le_lem_268 (strict : Prop) (D : Derivation ℚ M M) (hb : b ≠ 0)
    (hx : D x = D a₀ + (x - a₀) * (D b / b)) {a : M} (hxa : x - a ≠ 0)
    (h_step_hyp_47996 : O.valuation (x - a₀) ≤ O.valuation (x - a))
    (hbound : IsValLePred10 O strict D ((a₀ - a) / b))
    (h_step_hyp_50286 : O.valuation (a₀ - a) = O.valuation (x - a₀) → O.valuation ((a₀ - a) / b) = 1) :
    O.valuation (D (x - a) / (x - a) - D (IsValLtPred10 O x a₀ b a) / IsValLtPred10 O x a₀ b a) ≤ 1 ∧
      (strict → O.valuation
        (D (x - a) / (x - a) - D (IsValLtPred10 O x a₀ b a) / IsValLtPred10 O x a₀ b a) < 1) := by
  have key : D (x - a) / (x - a) =
      D b / b + (a₀ - a) / (x - a) * (D ((a₀ - a) / b) / ((a₀ - a) / b)) := by
    rw [artin_galois_eq_lem_6130 D hb hx a, add_div, mul_div_cancel_left₀ _ hxa]
    ring
  have hr := hbound.1
  unfold IsValLtPred10
  split_ifs with h_norm_le_hyp_172
  · have hu : a₀ - a ≠ 0 := by
      intro h
      rw [h, map_zero] at h_norm_le_hyp_172
      exact not_lt_zero h_norm_le_hyp_172
    have hw : D (a₀ - a) / (a₀ - a) = D b / b + D ((a₀ - a) / b) / ((a₀ - a) / b) := by
      rw [matrix_linear_eq_lem_8130 D hu hb]
      ring
    have h1 : (a₀ - a) / (x - a) - 1 = -((x - a₀) / (x - a)) := by
      field_simp
      ring
    have he : D (x - a) / (x - a) - D (a₀ - a) / (a₀ - a) =
        -((x - a₀) / (x - a)) * (D ((a₀ - a) / b) / ((a₀ - a) / b)) := by
      rw [key, hw]
      linear_combination (D ((a₀ - a) / b) / ((a₀ - a) / b)) * h1
    have h_step_hyp_47216 : O.valuation ((x - a₀) / (x - a)) < 1 :=
      val_ne_zero_lem_38 (by rw [val_eq_lem_178 h_norm_le_hyp_172]; exact h_norm_le_hyp_172)
    have hlt : O.valuation (-((x - a₀) / (x - a)) * (D ((a₀ - a) / b) / ((a₀ - a) / b))) < 1 := by
      rw [map_mul, Valuation.map_neg]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hr) h_step_hyp_47216
    rw [he]
    exact ⟨hlt.le, fun _ => hlt⟩
  · have he : D (x - a) / (x - a) - D b / b =
        (a₀ - a) / (x - a) * (D ((a₀ - a) / b) / ((a₀ - a) / b)) := by
      rw [key]
      ring
    have hle : O.valuation (a₀ - a) ≤ O.valuation (x - a₀) := not_lt.1 h_norm_le_hyp_172
    have hint : O.valuation ((a₀ - a) / (x - a)) ≤ 1 := val_le_lem_250 hxa (hle.trans h_step_hyp_47996)
    rw [he, map_mul]
    refine ⟨mul_le_one' hint hr, fun hs => ?_⟩
    rcases hle.lt_or_eq with hlt | heq
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' hr) (val_ne_zero_lem_38 (hlt.trans_le h_step_hyp_47996))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' hint) (hbound.2 hs (h_step_hyp_50286 heq))

theorem artin_galois_prop_of_val_lem_16 (strict : Prop) (D : Derivation ℚ M M) {c : M} {P Q : Multiset M}
    (hb : b ≠ 0) (hc : c ≠ 0) (hx : D x = D a₀ + (x - a₀) * (D b / b))
    (hxa : ∀ a ∈ P + Q, x - a ≠ 0) (h_step_hyp_47996 : ∀ a ∈ P + Q, O.valuation (x - a₀) ≤ O.valuation (x - a))
    (hbound : ∀ a ∈ P + Q, IsValLePred10 O strict D ((a₀ - a) / b))
    (h_step_hyp_50286 : ∀ a ∈ P + Q, O.valuation (a₀ - a) = O.valuation (x - a₀) → O.valuation ((a₀ - a) / b) = 1)
    (zmodDef_48 : O.valuation (c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod) = 1 →
      O.valuation (c * (P.map (IsValLtPred10 O x a₀ b)).prod / (Q.map (IsValLtPred10 O x a₀ b)).prod) = 1)
    (hcomp : IsValLePred10 O strict D
      (c * (P.map (IsValLtPred10 O x a₀ b)).prod / (Q.map (IsValLtPred10 O x a₀ b)).prod)) :
    IsValLePred10 O strict D (c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod) := by
  have hP : ∀ a ∈ P, a ∈ P + Q := fun a ha => Multiset.mem_add.2 (Or.inl ha)
  have hQ : ∀ a ∈ Q, a ∈ P + Q := fun a ha => Multiset.mem_add.2 (Or.inr ha)
  have hw0 : ∀ a ∈ P + Q, IsValLtPred10 O x a₀ b a ≠ 0 := fun a _ => val_ne_zero_lem_92 hb a
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ (f : M → M) (s : Multiset M), (∀ a ∈ s, f a ≠ 0) → (s.map f).prod ≠ 0 := by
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
    have h_mem_hyp_2654 : ∀ a ∈ Q, f a ≠ 0 := fun a ha => hf a (hQ a ha)
    rw [matrix_linear_eq_lem_8130 D (mul_ne_zero hc (mvpoly_poly_tot_deg_le_lem_206 f P hfP)) (mvpoly_poly_tot_deg_le_lem_206 f Q h_mem_hyp_2654), artin_galois_eq_lem_3808 D hc (mvpoly_poly_tot_deg_le_lem_206 f P hfP),
      artin_galois_eq_lem_7348 D _ (hmem f P hfP), artin_galois_eq_lem_7348 D _ (hmem f Q h_mem_hyp_2654), Multiset.map_map, Multiset.map_map]
    rfl
  have hdiff : D (c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod) / (c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod) =
      D (c * (P.map (IsValLtPred10 O x a₀ b)).prod / (Q.map (IsValLtPred10 O x a₀ b)).prod) /
          (c * (P.map (IsValLtPred10 O x a₀ b)).prod / (Q.map (IsValLtPred10 O x a₀ b)).prod) +
        ((P.map fun a => D (x - a) / (x - a) - D (IsValLtPred10 O x a₀ b a) / IsValLtPred10 O x a₀ b a).sum -
          (Q.map fun a => D (x - a) / (x - a) - D (IsValLtPred10 O x a₀ b a) / IsValLtPred10 O x a₀ b a).sum) := by
    rw [hsplit (fun a => x - a) hxa, hsplit (IsValLtPred10 O x a₀ b) hw0, Multiset.sum_map_sub, Multiset.sum_map_sub]
    ring
  have h_sum_hyp_8 := fun a (ha : a ∈ P + Q) =>
    val_le_lem_268 strict D hb hx (hxa a ha) (h_step_hyp_47996 a ha) (hbound a ha) (h_step_hyp_50286 a ha)
  refine ⟨?_, fun hs core_arithmetic_eq_lem_15176 => ?_⟩
  · rw [hdiff]
    exact Valuation.map_add_le _ hcomp.1 (Valuation.map_sub_le _
      (val_le_lem_58 P _ fun a ha => (h_sum_hyp_8 a (hP a ha)).1)
      (val_le_lem_58 Q _ fun a ha => (h_sum_hyp_8 a (hQ a ha)).1))
  · rw [hdiff]
    exact Valuation.map_add_lt _ (hcomp.2 hs (zmodDef_48 core_arithmetic_eq_lem_15176)) (Valuation.map_sub_lt _
      (val_lt_lem_184 P _ fun a ha => (h_sum_hyp_8 a (hP a ha)).2 hs)
      (val_lt_lem_184 Q _ fun a ha => (h_sum_hyp_8 a (hQ a ha)).2 hs))

end PolynomialRingsNs1502

end Comparison

variable [CharZero M]

theorem artin_galois_eq_lem_2114 {Γ : Type*} [CommGroupWithZero Γ] {y δ : Γ} {n m : ℕ} (hδ : δ ≠ 0)
    (h : y * δ ^ n = δ ^ m) (coeff_ne_zero_of_val_lem : ∀ k : ℕ, 0 < k → δ ^ k ≠ y ∧ δ ^ k ≠ y⁻¹) : y = 1 := by
  rcases le_or_gt n m with hnm | hnm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [pow_add, mul_comm (δ ^ n)] at h
    have hy : y = δ ^ k := mul_right_cancel₀ (pow_ne_zero n hδ) h
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hy, hk, pow_zero]
    · exact absurd hy.symm (coeff_ne_zero_of_val_lem k hk).1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    have h' : y * δ ^ (k + 1) * δ ^ m = 1 * δ ^ m := by
      rw [one_mul, mul_assoc, ← pow_add]
      convert h using 3
      omega
    have h1 : y * δ ^ (k + 1) = 1 := mul_right_cancel₀ (pow_ne_zero m hδ) h'
    exact absurd (eq_inv_of_mul_eq_one_right h1) (coeff_ne_zero_of_val_lem (k + 1) k.succ_pos).2

theorem val_exists_lem_170 (O : ValuationSubring M) (K₀ : IntermediateField ℚ M) [IsAlgClosed K₀] {h : M}
    (hh : h ∈ K₀) {γ : O.ValueGroup} {k : ℕ} (hk : 0 < k) (core_arithmetic_eq_lem_15176 : O.valuation h = γ ^ k) :
    ∃ w ∈ K₀, O.valuation w = γ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (⟨h, hh⟩ : K₀) hk
  refine ⟨z, z.2, ?_⟩
  have hz' : (z : M) ^ k = h := by simpa using congrArg (fun t : K₀ => (t : M)) hz
  have : O.valuation (z : M) ^ k = γ ^ k := by rw [← map_pow, hz', core_arithmetic_eq_lem_15176]
  exact (pow_left_inj₀ zero_le zero_le hk.ne').1 this

theorem artin_galois_exists_lem_334 (K₀ : IntermediateField ℚ M) [IsAlgClosed K₀] (x : M) {g : M}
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

theorem matrix_linear_mem_lem_1818 (K₀ : IntermediateField ℚ M) [IsAlgClosed K₀] {x : M} (h : IsAlgebraic K₀ x) :
    x ∈ K₀ := by
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible K₀ (minpoly.irreducible h.isIntegral)
  obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 (natDegree_eq_of_degree_eq_some h1)
  rw [← hy]
  exact y.2

theorem artin_galois_eq_zero_lem_12 (dual : PolynomialRingsStruct130) (K₀ : IntermediateField ℚ M) {x : M}
    (hx : Transcendental K₀ x) : ∃ E : Derivation ℚ M M, (∀ y ∈ K₀, E y = 0) ∧ E x = 1 := by
  have hind : AlgebraicIndepOn K₀ id ({x} : Set M) :=
    (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set M))).2 hx
  obtain ⟨t, hxt, ht⟩ := exists_isTranscendenceBasis_superset hind
  classical
  obtain ⟨E, h_step_hyp_4904, val_fld_2826⟩ := dual M K₀ t ((↑) : t → M) ht
  refine ⟨E ⟨x, hxt rfl⟩, h_step_hyp_4904 _, ?_⟩
  simpa using val_fld_2826 ⟨x, hxt rfl⟩ ⟨x, hxt rfl⟩

end CoreArithmeticNs24

open CoreArithmeticNs24

theorem artin_galois_mem_lem_602 : IsArtinGaloisEqPred430 := by
  intro dual M _ _ O K₀ hK₀ x
  by_cases hxK : x ∈ K₀
  · have hsup : K₀ ⊔ IntermediateField.adjoin ℚ {x} = K₀ :=
      sup_eq_left.2 (IntermediateField.adjoin_simple_le_iff.2 hxK)
    intro Ξ h_step_hyp_60028
    exact ⟨Ξ, fun g hg => hsup ▸ h_step_hyp_60028 g hg, fun strict D hD => ⟨D, fun _ _ => rfl, hD⟩⟩
  classical
  have matrix_linear_mem_lem_1702 : Transcendental K₀ x := fun h => hxK (matrix_linear_mem_lem_1818 K₀ h)
  obtain ⟨E, h_step_hyp_4904, val_fld_2826⟩ := artin_galois_eq_zero_lem_12 dual K₀ matrix_linear_mem_lem_1702
  have hxa : ∀ a ∈ K₀, x - a ≠ 0 := fun a ha h => hxK (sub_eq_zero.1 h ▸ ha)
  intro Ξ h_step_hyp_60028
  choose c P Q h_le_hyp_15204 hPQ hfac using fun g : Ξ => artin_galois_exists_lem_334 K₀ x (h_step_hyp_60028 g g.2)
  let A : Finset M := insert 0 (Ξ.attach.biUnion fun g => (P g + Q g).toFinset)
  have hA : ∀ a ∈ A, a ∈ K₀ := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact zero_mem _
    · obtain ⟨g, -, hg⟩ := Finset.mem_biUnion.1 ha
      exact hPQ g a (Multiset.mem_toFinset.1 hg)
  have h_step_hyp_2556 : ∀ (g : Ξ), ∀ a ∈ P g + Q g, a ∈ A := fun g a ha =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨g, Finset.mem_attach _ _, Multiset.mem_toFinset.2 ha⟩)
  obtain ⟨a₀, h_step_hyp_21962, ha₀⟩ := A.exists_min_image (fun a => O.valuation (x - a)) ⟨0, Finset.mem_insert_self _ _⟩
  have hδ : x - a₀ ≠ 0 := hxa a₀ (hA a₀ h_step_hyp_21962)
  have h_le_hyp_8316 : O.valuation (x - a₀) ≠ 0 := (Valuation.ne_zero_iff _).2 hδ
  obtain ⟨b, h_step_hyp_50392, polynomial_rings_eq_lem_496, h_step_hyp_53208⟩ : ∃ b ∈ K₀, b ≠ 0 ∧ (O.valuation b = O.valuation (x - a₀) ∨
      (b = 1 ∧ ∀ h ∈ K₀, O.valuation h ≠ O.valuation (x - a₀))) := by
    by_cases hex : ∃ h ∈ K₀, O.valuation h = O.valuation (x - a₀)
    · obtain ⟨h, hK, core_arithmetic_eq_lem_15176⟩ := hex
      refine ⟨h, hK, fun h0 => ?_, Or.inl core_arithmetic_eq_lem_15176⟩
      rw [h0, map_zero] at core_arithmetic_eq_lem_15176
      exact h_le_hyp_8316 core_arithmetic_eq_lem_15176.symm
    · simp only [not_exists, not_and] at hex
      exact ⟨1, one_mem _, one_ne_zero, Or.inr ⟨rfl, hex⟩⟩
  have hwK : ∀ a ∈ K₀, IsValLtPred10 O x a₀ b a ∈ K₀ := by
    intro a ha
    unfold IsValLtPred10
    split_ifs
    · exact sub_mem (hA a₀ h_step_hyp_21962) ha
    · exact h_step_hyp_50392
  have h_step_hyp_27970 : ∀ s : Multiset M, (∀ a ∈ s, a ∈ K₀) → (s.map (IsValLtPred10 O x a₀ b)).prod ∈ K₀ := by
    intro s hs
    refine multiset_prod_mem _ fun y hy => ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
    exact hwK a (hs a ha)
  have h_step_hyp_17472 : ∀ g : Ξ, c g * ((P g).map (IsValLtPred10 O x a₀ b)).prod /
      ((Q g).map (IsValLtPred10 O x a₀ b)).prod ∈ K₀ := fun g =>
    div_mem (mul_mem (h_le_hyp_15204 g) (h_step_hyp_27970 _ fun a ha => hPQ g a (Multiset.mem_add.2 (Or.inl ha))))
      (h_step_hyp_27970 _ fun a ha => hPQ g a (Multiset.mem_add.2 (Or.inr ha)))
  let h_step_hyp_29174 : Finset M := A.image (fun a => (a₀ - a) / b) ∪ Ξ.attach.image fun g =>
    c g * ((P g).map (IsValLtPred10 O x a₀ b)).prod / ((Q g).map (IsValLtPred10 O x a₀ b)).prod
  have h_mem_hyp_4072 : ∀ y ∈ h_step_hyp_29174, y ∈ K₀ := by
    intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      exact div_mem (sub_mem (hA a₀ h_step_hyp_21962) (hA a ha)) h_step_hyp_50392
    · obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hy
      exact h_step_hyp_17472 g
  refine ⟨h_step_hyp_29174, h_mem_hyp_4072, fun strict D hD => ?_⟩
  obtain ⟨D', h_eq_hyp_4630, h_le_hyp_3524⟩ : ∃ D' : Derivation ℚ M M, (∀ y ∈ K₀, D' y = D y) ∧
      D' x = D a₀ + (x - a₀) * (D b / b) :=
    ⟨D + (D a₀ + (x - a₀) * (D b / b) - D x) • E, fun y hy => by simp [h_step_hyp_4904 y hy], by simp [val_fld_2826]⟩
  rw [← h_eq_hyp_4630 a₀ (hA a₀ h_step_hyp_21962), ← h_eq_hyp_4630 b h_step_hyp_50392] at h_le_hyp_3524
  have hbound : ∀ y ∈ h_step_hyp_29174, IsValLePred10 O strict D' y := by
    intro y hy
    unfold IsValLePred10
    rw [h_eq_hyp_4630 y (h_mem_hyp_4072 y hy)]
    exact hD y hy
  refine ⟨D', h_eq_hyp_4630, fun g hg => ?_⟩
  by_cases hg0 : g = 0
  · subst hg0
    simp [IsValLePred10]
  have hfg : g = c ⟨g, hg⟩ * ((P ⟨g, hg⟩).map (x - ·)).prod / ((Q ⟨g, hg⟩).map (x - ·)).prod :=
    hfac ⟨g, hg⟩
  have hc0 : c ⟨g, hg⟩ ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_div] at hfg
    exact hg0 hfg
  have h_step_hyp_47996 : ∀ a ∈ P ⟨g, hg⟩ + Q ⟨g, hg⟩, O.valuation (x - a₀) ≤ O.valuation (x - a) :=
    fun a ha => ha₀ a (h_step_hyp_2556 _ a ha)
  have h_le_hyp_10786 : ∀ a ∈ P ⟨g, hg⟩, O.valuation (x - a₀) ≤ O.valuation (x - a) :=
    fun a ha => h_step_hyp_47996 a (Multiset.mem_add.2 (Or.inl ha))
  have h_le_hyp_4534 : ∀ a ∈ Q ⟨g, hg⟩, O.valuation (x - a₀) ≤ O.valuation (x - a) :=
    fun a ha => h_step_hyp_47996 a (Multiset.mem_add.2 (Or.inr ha))
  rw [hfg]
  refine artin_galois_prop_of_val_lem_16 strict D' polynomial_rings_eq_lem_496 hc0 h_le_hyp_3524 (fun a ha => hxa a (hA a (h_step_hyp_2556 _ a ha))) h_step_hyp_47996
    (fun a ha => hbound _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (h_step_hyp_2556 _ a ha)))) ?_ ?_
    (hbound _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))))
  · intro a ha heq
    rcases h_step_hyp_53208 with hvb | ⟨-, hnone⟩
    · rw [map_div₀, heq, hvb, div_self h_le_hyp_8316]
    · exact absurd heq (hnone _ (sub_mem (hA a₀ h_step_hyp_21962) (hA a (h_step_hyp_2556 _ a ha))))
  · rcases h_step_hyp_53208 with hvb | ⟨rfl, hnone⟩
    · have core_arithmetic_eq_lem_15176 : O.valuation (c ⟨g, hg⟩ * ((P ⟨g, hg⟩).map (x - ·)).prod / ((Q ⟨g, hg⟩).map (x - ·)).prod) =
          O.valuation (c ⟨g, hg⟩ * ((P ⟨g, hg⟩).map (IsValLtPred10 O x a₀ b)).prod /
            ((Q ⟨g, hg⟩).map (IsValLtPred10 O x a₀ b)).prod) := by
        rw [map_div₀, map_mul, map_div₀, map_mul, val_eq_lem_152 hvb _ h_le_hyp_10786, val_eq_lem_152 hvb _ h_le_hyp_4534]
      exact fun h1 => core_arithmetic_eq_lem_15176 ▸ h1
    · intro h1
      obtain ⟨n, hn⟩ := val_eq_lem_446 (b := 1) (map_one _) (P ⟨g, hg⟩) h_le_hyp_10786
      obtain ⟨m, hm⟩ := val_eq_lem_446 (b := 1) (map_one _) (Q ⟨g, hg⟩) h_le_hyp_4534
      have h_le_hyp_7042 : O.valuation ((Q ⟨g, hg⟩).map (IsValLtPred10 O x a₀ 1)).prod ≠ 0 := by
        refine (Valuation.ne_zero_iff _).2 fun h => ?_
        obtain ⟨a, -, h0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
        exact val_ne_zero_lem_92 one_ne_zero a h0
      refine artin_galois_eq_lem_2114 (n := n) (m := m) h_le_hyp_8316 ?_ fun k hk => ⟨fun heq => ?_, fun heq => ?_⟩
      · rw [map_div₀, map_mul, hn, hm, div_eq_one_iff_eq (mul_ne_zero h_le_hyp_7042 (pow_ne_zero _ h_le_hyp_8316))] at h1
        rw [map_div₀, map_mul, div_mul_eq_mul_div, div_eq_iff h_le_hyp_7042, mul_assoc, h1, mul_comm]
      · obtain ⟨w, hwK, hw⟩ := val_exists_lem_170 O K₀ (h_step_hyp_17472 ⟨g, hg⟩) hk heq.symm
        exact hnone w hwK hw
      · obtain ⟨w, hwK, hw⟩ := val_exists_lem_170 O K₀ (inv_mem (h_step_hyp_17472 ⟨g, hg⟩)) hk
          (by rw [map_inv₀]; exact heq.symm)
        exact hnone w hwK hw

end Arithmetic2.V.CoreArithmeticNs144
