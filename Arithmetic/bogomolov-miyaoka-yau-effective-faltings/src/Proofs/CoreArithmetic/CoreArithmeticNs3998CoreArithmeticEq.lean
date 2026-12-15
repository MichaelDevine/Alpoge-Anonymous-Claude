import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7
import Proofs.CoreArithmetic.OrderCoreArithmeticEqPart2
import Proofs.CombinatoricsGraph.OrderPrime48

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140.CoreArithmeticNs3998

open Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52 Equiv

variable {d : ℕ}

theorem core_arithmetic_eq_lem_4898 {π : Perm (Fin d)} {φ φ' : MulAut (CoreArithmeticNs212 d)} (h : ConvexMeasureNs256 π φ) (h' : ConvexMeasureNs256 π φ') :
    φ = φ' := by
  have : φ.toMonoidHom = φ'.toMonoidHom := PresentedGroup.ext fun i => (h i).trans (h' i).symm
  exact MulEquiv.ext fun g => DFunLike.congr_fun this g

theorem core_arithmetic_lt_lem_788 : ConvexMeasureNs256 (1 : Perm (Fin d)) 1 := by
  intro p
  have : (Finset.univ.filter fun q => (1 : Perm (Fin d)) p < q ∧ (1 : Perm (Fin d))⁻¹ q < p) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun q _ h => lt_asymm h.1 (by simpa using h.2)
  rw [this]
  simp [coreArithmeticDef_36, abs_sum_exists_of_deg_lem]

private theorem core_arithmetic_lt_lem_324 {a b x y : Fin d} (hab : (b : ℕ) = a + 1) (h : swap a b x < swap a b y)
    (coeff_ne_zero_of_val_lem : ¬(x = b ∧ y = a)) : x < y := by
  rw [swap_apply_def, swap_apply_def] at h
  split_ifs at h <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

private theorem core_arithmetic_lt_lem_36 (π : Perm (Fin d)) : ∃ φ : MulAut (CoreArithmeticNs212 d), ConvexMeasureNs256 π φ ∧
    ∀ P : Finset (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
      φ (coreArithmeticDef_36 P) = coreArithmeticDef_36 (P.map π.toEmbedding) := by
  refine abs_exists_lem_428 d (fun π => ∃ φ : MulAut (CoreArithmeticNs212 d), ConvexMeasureNs256 π φ ∧
    ∀ P : Finset (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
      φ (coreArithmeticDef_36 P) = coreArithmeticDef_36 (P.map π.toEmbedding)) ⟨1, core_arithmetic_lt_lem_788, fun P _ => ?_⟩ ?_ π
  · have hP : P.map (1 : Perm (Fin d)).toEmbedding = P := by
      ext x
      simp only [Finset.mem_map_equiv]
      exact Iff.rfl
    rw [hP]
    rfl
  · rintro π a b hab hlt ⟨ψ, hψ, h_step_hyp_39234⟩
    obtain ⟨φ, hφ⟩ := (core_arithmetic_eq_lem_9056 d a b).1 hab
    refine ⟨φ * ψ, ((core_arithmetic_eq_lem_9056 d a b).2 φ hφ).2 π ψ hlt hψ, fun P hP => ?_⟩
    have h_val_lt_hyp_6 : ∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p := fun p hp q hq hqp => by
      refine core_arithmetic_lt_lem_324 hab (hP p hp q hq hqp) ?_
      rintro ⟨h1, h2⟩
      have e1 : q = π⁻¹ b := by rw [← h1]; simp
      have e2 : p = π⁻¹ a := by rw [← h2]; simp
      rw [e1, e2] at hqp
      exact lt_asymm hqp hlt
    have hba : b ∈ P.map π.toEmbedding → a ∈ P.map π.toEmbedding := by
      intro hb
      rw [Finset.mem_map_equiv] at hb ⊢
      by_contra ha
      have := hP _ hb _ ha hlt
      simp [Perm.mul_apply] at this
      rw [Fin.lt_def] at this
      omega
    rw [MulAut.mul_apply, h_step_hyp_39234 P h_val_lt_hyp_6, ((core_arithmetic_eq_lem_9056 d a b).2 φ hφ).1 _ hba, Finset.map_map]
    rfl

theorem core_arithmetic_lt_lem_260 (π : Perm (Fin d)) : ∃ φ : MulAut (CoreArithmeticNs212 d), ConvexMeasureNs256 π φ :=
  (core_arithmetic_lt_lem_36 π).imp fun _ h => h.1

theorem core_arithmetic_eq_lem_14882 {π : Perm (Fin d)} {φ : MulAut (CoreArithmeticNs212 d)} (h : ConvexMeasureNs256 π φ) (P : Finset (Fin d))
    (hP : ∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) : φ (coreArithmeticDef_36 P) = coreArithmeticDef_36 (P.map π.toEmbedding) := by
  obtain ⟨ψ, hψ, hc⟩ := core_arithmetic_lt_lem_36 π
  rw [core_arithmetic_eq_lem_4898 h hψ]
  exact hc P hP

theorem core_arithmetic_prop_lem_692 {π π' : Perm (Fin d)} {φ φ' : MulAut (CoreArithmeticNs212 d)} (h : ConvexMeasureNs256 π φ) (h' : ConvexMeasureNs256 π' φ')
    (matrix_linear_le_lem_250 : IsCoreArithmeticLtPred52 π π') : ConvexMeasureNs256 (π' * π) (φ' * φ) := by
  choose lift hlift using core_arithmetic_lt_lem_260 (d := d)
  have key : ∀ π' : Perm (Fin d), ∀ π, IsCoreArithmeticLtPred52 π π' → ∀ ψ, ConvexMeasureNs256 π ψ → ConvexMeasureNs256 (π' * π) (lift π' * ψ) := by
    refine abs_exists_lem_428 d (fun π' => ∀ π, IsCoreArithmeticLtPred52 π π' → ∀ ψ, ConvexMeasureNs256 π ψ → ConvexMeasureNs256 (π' * π) (lift π' * ψ))
      ?_ ?_
    · intro π _ ψ hψ
      rw [core_arithmetic_eq_lem_4898 (hlift 1) core_arithmetic_lt_lem_788]
      simpa using hψ
    · rintro π' a b hab hlt IH π matrix_linear_le_lem_250 ψ hψ
      obtain ⟨φ, hφ⟩ := (core_arithmetic_eq_lem_9056 d a b).1 hab
      have h1 : lift (swap a b * π') = φ * lift π' :=
        core_arithmetic_eq_lem_4898 (hlift _) (((core_arithmetic_eq_lem_9056 d a b).2 φ hφ).2 π' _ hlt (hlift π'))
      have h_step_hyp_11686 : IsCoreArithmeticLtPred52 π π' := fun p q hpq hinv => by
        refine core_arithmetic_lt_lem_324 hab (by simpa [Perm.mul_apply] using matrix_linear_le_lem_250 p q hpq hinv) ?_
        rintro ⟨h1, h2⟩
        have e1 : π q = π'⁻¹ b := by rw [← h1]; simp
        have e2 : π p = π'⁻¹ a := by rw [← h2]; simp
        rw [e1, e2] at hinv
        exact lt_asymm hinv hlt
      have hlt' : (π' * π)⁻¹ a < (π' * π)⁻¹ b := by
        rcases lt_trichotomy ((π' * π)⁻¹ a) ((π' * π)⁻¹ b) with h | h | h
        · exact h
        · have := (π' * π)⁻¹.injective h
          rw [this] at hab
          omega
        · exfalso
          have := matrix_linear_le_lem_250 _ _ h (by simpa [mul_inv_rev, Perm.mul_apply] using hlt)
          simp [mul_inv_rev, Perm.mul_apply] at this
          rw [Fin.lt_def] at this
          omega
      rw [h1, mul_assoc, mul_assoc]
      exact ((core_arithmetic_eq_lem_9056 d a b).2 φ hφ).2 _ _ hlt' (IH π h_step_hyp_11686 ψ hψ)
  rw [core_arithmetic_eq_lem_4898 h' (hlift π')]
  exact key π' π matrix_linear_le_lem_250 φ h

private theorem core_arithmetic_eq_of_abs_lem_50 {P Q : Finset (Fin d)} (h : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
    ∀ l : List (Fin d), l.Pairwise (· < ·) →
      l.filter (· ∈ P ∪ Q) = l.filter (· ∈ P) ++ l.filter (· ∈ Q)
  | [], _ => rfl
  | a :: t, hl => by
    rw [List.pairwise_cons] at hl
    have ih := core_arithmetic_eq_of_abs_lem_50 h t hl.2
    by_cases ha : a ∈ P
    · have h_le_hyp_7376 : a ∉ Q := fun hq => lt_irrefl a (h a ha a hq)
      simp only [List.filter_cons, ha, h_le_hyp_7376, Finset.mem_union, true_or, decide_true, ite_true, decide_false,
        Bool.false_eq_true, ite_false, List.cons_append, List.cons.injEq, true_and]
      simpa using ih
    · by_cases hb : a ∈ Q
      · have hnil : t.filter (· ∈ P) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hxP
          have := h x (by simpa using hxP) a hb
          exact lt_asymm this (hl.1 x hx)
        simp only [List.filter_cons, ha, hb, Finset.mem_union, or_true, decide_true, ite_true,
          decide_false, Bool.false_eq_true, ite_false, hnil, List.nil_append, List.cons.injEq, true_and]
        simpa [hnil] using ih
      · simp only [List.filter_cons, ha, hb, Finset.mem_union, or_self, decide_false, Bool.false_eq_true,
          ite_false]
        simpa using ih

theorem linear_recurrence_eq_lem_38 {P Q : Finset (Fin d)} (h : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
    coreArithmeticDef_36 (P ∪ Q) = coreArithmeticDef_36 P * coreArithmeticDef_36 Q := by
  simp only [coreArithmeticDef_36, abs_sum_exists_of_deg_lem]
  rw [core_arithmetic_eq_of_abs_lem_50 h _ (List.pairwise_lt_finRange d), List.map_append, List.prod_append]

theorem linear_recurrence_eq_lem_696 (i : Fin d) : coreArithmeticDef_36 {i} = gen i := by
  have h : (List.finRange d).filter (· ∈ ({i} : Finset (Fin d))) = [i] := by
    simp only [Finset.mem_singleton]
    rw [List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange d) (List.mem_finRange i)]
    rfl
  simp only [coreArithmeticDef_36, abs_sum_exists_of_deg_lem, h, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem core_arithmetic_prop_of_mono_lem_2 {col : Fin d → ℕ} (hcol : Monotone col) {ρ : Perm (Fin d)}
    (h1 : ∀ i j, col i < col j → ρ i < ρ j) (h2 : ∀ i j, col i = col j → i < j → ρ j < ρ i)
    {φ φ' : MulAut (CoreArithmeticNs212 d)} (hφ : ConvexMeasureNs256 ρ φ) (hφ' : ConvexMeasureNs256 ρ⁻¹ φ') (n : ℕ) :
    IsCombinatoricsGraphEqPred20 col n ((φ' * φ) ^ n) := by
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ a k, col k ≠ col a → ρ k < ρ a → k < a := by
    intro a k coeff_ne_zero_of_val_lem hlt
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
    · by_contra hka
      exact absurd (hcol (not_lt.1 hka)) (not_le.2 h)
    · exact absurd (h1 a k h) (not_lt.2 hlt.le)
  have h_ne_hyp_70 : ∀ p q, col q ≠ col p → q < p → col q < col p := fun p q coeff_ne_zero_of_val_lem hqp =>
    lt_of_le_of_ne (hcol hqp.le) coeff_ne_zero_of_val_lem
  have hB : ∀ i j, j ∈ core_arithmetic_prop_of_matrix_lem col i ↔ col j = col i := fun i j => by simp [core_arithmetic_prop_of_matrix_lem]
  have h_step_hyp_43034 : ∀ P : Finset (Fin d), (P.map ρ.toEmbedding).map (ρ⁻¹ : Perm (Fin d)).toEmbedding = P := by
    intro P
    ext x
    simp [Finset.mem_map_equiv, Perm.inv_def]
  have key : ∀ i (J : Finset (Fin d)), J ⊆ core_arithmetic_prop_of_matrix_lem col i → (∀ a ∈ J, ∀ b ∈ core_arithmetic_prop_of_matrix_lem col i, b < a → b ∈ J) →
      (φ' * φ) (coreArithmeticDef_36 J) = (coreArithmeticDef_36 (core_arithmetic_prop_of_matrix_lem col i))⁻¹ * coreArithmeticDef_36 J * coreArithmeticDef_36 (core_arithmetic_prop_of_matrix_lem col i) ∧
        (φ' * φ) (coreArithmeticDef_36 (core_arithmetic_prop_of_matrix_lem col i)) = coreArithmeticDef_36 (core_arithmetic_prop_of_matrix_lem col i) := by
    intro i J hJB matrix_eq_zero_lem_168
    set B := core_arithmetic_prop_of_matrix_lem col i with h_step_hyp_21066
    set J' := B \ J with hJ'
    have h_step_hyp_38104 : ∀ j, j ∈ B ↔ col j = col i := hB i
    have h_step_hyp_62864 : ∀ a ∈ J, ∀ b ∈ J', a < b := by
      intro a ha b hb
      rw [Finset.mem_sdiff] at hb
      rcases lt_trichotomy a b with h | h | h
      · exact h
      · exact absurd (h ▸ ha) hb.2
      · exact absurd (matrix_eq_zero_lem_168 a ha b hb.1 h) hb.2
    have h_le_hyp_8136 : B = J ∪ J' := (Finset.union_sdiff_of_subset hJB).symm
    have hsplit : coreArithmeticDef_36 B = coreArithmeticDef_36 J * coreArithmeticDef_36 J' := by rw [h_le_hyp_8136]; exact linear_recurrence_eq_lem_38 h_step_hyp_62864
    have e1 : φ (coreArithmeticDef_36 J) = coreArithmeticDef_36 (J.map ρ.toEmbedding) := core_arithmetic_eq_lem_14882 hφ J fun p hp q hq hqp => by
      have h_step_hyp_24618 := (h_step_hyp_38104 p).1 (hJB hp)
      have h_step_hyp_45578 : ¬col q = col i := fun h => hq (matrix_eq_zero_lem_168 p hp q ((h_step_hyp_38104 q).2 h) hqp)
      exact h1 q p (h_ne_hyp_70 p q (fun h => h_step_hyp_45578 (h.trans h_step_hyp_24618)) hqp)
    have matrix_linear_eq_lem_662 : φ (coreArithmeticDef_36 B) = coreArithmeticDef_36 (B.map ρ.toEmbedding) := core_arithmetic_eq_lem_14882 hφ B fun p hp q hq hqp => by
      have h_step_hyp_24618 := (h_step_hyp_38104 p).1 hp
      have h_step_hyp_45578 : ¬col q = col i := fun h => hq ((h_step_hyp_38104 q).2 h)
      exact h1 q p (h_ne_hyp_70 p q (fun h => h_step_hyp_45578 (h.trans h_step_hyp_24618)) hqp)
    have e2 : coreArithmeticDef_36 (B.map ρ.toEmbedding) = coreArithmeticDef_36 (J'.map ρ.toEmbedding) * coreArithmeticDef_36 (J.map ρ.toEmbedding) := by
      rw [h_le_hyp_8136, Finset.map_union, Finset.union_comm]
      refine linear_recurrence_eq_lem_38 ?_
      rintro _ hx _ hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hy
      have hab := h_step_hyp_62864 b hb a ha
      have hca : col a = col i := (h_step_hyp_38104 a).1 (Finset.mem_sdiff.1 ha).1
      have hcb : col b = col i := (h_step_hyp_38104 b).1 (hJB hb)
      simpa using h2 b a (hcb.trans hca.symm) hab
    have matrix_linear_eq_lem_9940 : φ' (coreArithmeticDef_36 (J'.map ρ.toEmbedding)) = coreArithmeticDef_36 J' := by
      rw [core_arithmetic_eq_lem_14882 hφ' _ ?_, h_step_hyp_43034]
      rintro _ hp q hq hqp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hp
      obtain ⟨k, rfl⟩ := ρ.surjective q
      have hk : k ∉ J' := fun hk => hq (Finset.mem_map.2 ⟨k, hk, rfl⟩)
      simp only [Equiv.toEmbedding_apply] at hqp ⊢
      simp only [Perm.inv_def, Equiv.symm_apply_apply]
      by_cases h_zmod_hyp_30 : k ∈ B
      · have h_le_hyp_7752 : k ∈ J := by
          by_contra h
          exact hk (Finset.mem_sdiff.2 ⟨h_zmod_hyp_30, h⟩)
        exact h_step_hyp_62864 k h_le_hyp_7752 a ha
      · have hca : col a = col i := (h_step_hyp_38104 a).1 (Finset.mem_sdiff.1 ha).1
        exact polynomial_rings_le_of_mvpoly_poly_lem_152 a k (fun h => h_zmod_hyp_30 ((h_step_hyp_38104 k).2 (h.trans hca))) hqp
    have h_step_hyp_17986 : φ' (coreArithmeticDef_36 (B.map ρ.toEmbedding)) = coreArithmeticDef_36 B := by
      rw [core_arithmetic_eq_lem_14882 hφ' _ ?_, h_step_hyp_43034]
      rintro _ hp q hq hqp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hp
      obtain ⟨k, rfl⟩ := ρ.surjective q
      have h_zmod_hyp_30 : k ∉ B := fun hk => hq (Finset.mem_map.2 ⟨k, hk, rfl⟩)
      simp only [Equiv.toEmbedding_apply] at hqp ⊢
      simp only [Perm.inv_def, Equiv.symm_apply_apply]
      have hca : col a = col i := (h_step_hyp_38104 a).1 ha
      exact polynomial_rings_le_of_mvpoly_poly_lem_152 a k (fun h => h_zmod_hyp_30 ((h_step_hyp_38104 k).2 (h.trans hca))) hqp
    have h_step_hyp_43616 : coreArithmeticDef_36 (J.map ρ.toEmbedding) = (coreArithmeticDef_36 (J'.map ρ.toEmbedding))⁻¹ * coreArithmeticDef_36 (B.map ρ.toEmbedding) := by
      rw [e2]; group
    refine ⟨?_, ?_⟩
    · rw [MulAut.mul_apply, e1, h_step_hyp_43616, map_mul, map_inv, matrix_linear_eq_lem_9940, h_step_hyp_17986, hsplit]
      group
    · rw [MulAut.mul_apply, matrix_linear_eq_lem_662, h_step_hyp_17986]
  have hgen : ∀ i, (φ' * φ) (gen i) = (coreArithmeticDef_36 (core_arithmetic_prop_of_matrix_lem col i))⁻¹ * gen i * coreArithmeticDef_36 (core_arithmetic_prop_of_matrix_lem col i) ∧
      (φ' * φ) (coreArithmeticDef_36 (core_arithmetic_prop_of_matrix_lem col i)) = coreArithmeticDef_36 (core_arithmetic_prop_of_matrix_lem col i) := by
    intro i
    set ConvexMeasureNs1344 := (core_arithmetic_prop_of_matrix_lem col i).filter (· < i)
    set CoreArithmeticNs820 := (core_arithmetic_prop_of_matrix_lem col i).filter (· ≤ i)
    have hi : i ∈ core_arithmetic_prop_of_matrix_lem col i := (hB i i).2 rfl
    have hJ2 : CoreArithmeticNs820 = ConvexMeasureNs1344 ∪ {i} := by
      ext j
      simp only [ConvexMeasureNs1344, CoreArithmeticNs820, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hji⟩
        rcases lt_or_eq_of_le hji with h | h
        · exact Or.inl ⟨hj, h⟩
        · exact Or.inr h
      · rintro (⟨hj, h⟩ | rfl)
        · exact ⟨hj, h.le⟩
        · exact ⟨hi, le_rfl⟩
    have norm_le_lem_26 : coreArithmeticDef_36 CoreArithmeticNs820 = coreArithmeticDef_36 ConvexMeasureNs1344 * gen i := by
      rw [hJ2, linear_recurrence_eq_lem_38, linear_recurrence_eq_lem_696]
      intro p hp q hq
      rw [Finset.mem_singleton] at hq
      subst hq
      exact (Finset.mem_filter.1 hp).2
    have linear_recurrence_eq_lem_486 := key i ConvexMeasureNs1344 (Finset.filter_subset _ _) fun a ha b hb hba =>
      Finset.mem_filter.2 ⟨hb, hba.trans (Finset.mem_filter.1 ha).2⟩
    have linear_recurrence_eq_lem_500 := key i CoreArithmeticNs820 (Finset.filter_subset _ _) fun a ha b hb hba =>
      Finset.mem_filter.2 ⟨hb, hba.le.trans (Finset.mem_filter.1 ha).2⟩
    have hg : gen i = (coreArithmeticDef_36 ConvexMeasureNs1344)⁻¹ * coreArithmeticDef_36 CoreArithmeticNs820 := by rw [norm_le_lem_26]; group
    refine ⟨?_, linear_recurrence_eq_lem_486.2⟩
    rw [hg, map_mul, map_inv, linear_recurrence_eq_lem_486.1, linear_recurrence_eq_lem_500.1]
    group
  intro i
  obtain ⟨hg, hC⟩ := hgen i
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_mul, map_inv, map_pow, hC, hg]
    group

end Arithmetic2.MilnorWood.LinearRecurrenceNs140.CoreArithmeticNs3998
