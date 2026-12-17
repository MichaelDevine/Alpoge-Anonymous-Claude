module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly57
public import Proofs.NumberField.NumberFieldFinrankEq
public import Proofs.NumberField.NumberFieldFinrankLogLt3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open Polynomial

section h_step_48684

variable {K : Type} [Field K] [NumberField K]

private theorem aux_eq_zero_lem_1447 : numberFieldDef_78 (0 : K) = 0 := by
  rw [aux_lem_2895.1 K, Height.logHeight₁_zero, zero_div]

private theorem aux_eq_zero_lem_295 : numberFieldDef_78 (1 : K) = 0 := by
  rw [aux_lem_2895.1 K, Height.logHeight₁_one, zero_div]

private theorem aux_eq_lem_13594 (x : K) : numberFieldDef_78 (-x) = numberFieldDef_78 x := by
  rw [aux_lem_2895.1 K, aux_lem_2895.1 K, Height.logHeight₁_neg]

private theorem log_card_le_lem_74 (m : Multiset K) {η : ℝ}
    (h : ∀ x ∈ m, numberFieldDef_78 x ≤ η) :
    numberFieldDef_78 m.sum ≤ Multiset.card m * (η + Real.log 2) := by
  induction m using Multiset.induction_on with
  | empty => simp [aux_eq_zero_lem_1447]
  | cons a m ih =>
    have ha := h a (Multiset.mem_cons_self a m)
    have hm := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have aux_sym_1264 := (aux_lem_31187 aux_lem_2895 K a m.sum).2
    rw [Multiset.sum_cons, Multiset.card_cons]
    push_cast
    linarith

private def polyDef_42 (t : ℕ × ℕ × K) : K[X][X] := monomial t.1 (monomial t.2.1 t.2.2)

private def AuxNs6679 (c : ℕ) (η : ℝ) (D : ℕ) (P : K[X][X]) : Prop :=
  ∃ m : Multiset (ℕ × ℕ × K), Multiset.card m ≤ c ∧
    (∀ t ∈ m, numberFieldDef_78 t.2.2 ≤ η ∧ t.2.1 ≤ D) ∧ P = (m.map polyDef_42).sum

private theorem AuxNs6679.aux_sym_224 {c c' D D' : ℕ} {η η' : ℝ} {P : K[X][X]}
    (h : AuxNs6679 c η D P) (hc : c ≤ c') (hη : η ≤ η') (hD : D ≤ D') :
    AuxNs6679 c' η' D' P := by
  obtain ⟨m, hm, hh, rfl⟩ := h
  exact ⟨m, hm.trans hc, fun t ht => ⟨(hh t ht).1.trans hη, (hh t ht).2.trans hD⟩, rfl⟩

private theorem poly_lem_99 {η : ℝ} (hη : 0 ≤ η) (D : ℕ) :
    AuxNs6679 1 η D (1 : K[X][X]) := by
  refine ⟨{(0, 0, 1)}, by simp, ?_, ?_⟩
  · intro t ht
    rw [Multiset.mem_singleton] at ht
    subst ht
    exact ⟨by rw [aux_eq_zero_lem_295]; exact hη, Nat.zero_le D⟩
  · simp [polyDef_42]

private theorem AuxNs6679.add {c₁ c₂ D : ℕ} {η : ℝ} {P Q : K[X][X]}
    (hP : AuxNs6679 c₁ η D P) (hQ : AuxNs6679 c₂ η D Q) :
    AuxNs6679 (c₁ + c₂) η D (P + Q) := by
  obtain ⟨m₁, hc₁, hh₁, rfl⟩ := hP
  obtain ⟨m₂, hc₂, hh₂, rfl⟩ := hQ
  refine ⟨m₁ + m₂, by rw [Multiset.card_add]; omega, ?_, by rw [Multiset.map_add, Multiset.sum_add]⟩
  intro t ht
  rcases Multiset.mem_add.1 ht with ht | ht
  · exact hh₁ t ht
  · exact hh₂ t ht

private theorem AuxNs6679.aux_sym_191 {c D : ℕ} {η : ℝ} {P : K[X][X]}
    (hP : AuxNs6679 c η D P) : AuxNs6679 c η D (-P) := by
  obtain ⟨m, hc, hh, rfl⟩ := hP
  refine ⟨m.map fun t => (t.1, t.2.1, -t.2.2), by simpa using hc, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 ht
    exact ⟨by rw [aux_eq_lem_13594]; exact (hh s hs).1, (hh s hs).2⟩
  · rw [Multiset.map_map, ← Multiset.sum_map_neg]
    congr 1
    refine Multiset.map_congr rfl fun t _ => ?_
    simp [polyDef_42]

omit [NumberField K] in
private theorem sum_of_multiset_lem (m₁ m₂ : Multiset (ℕ × ℕ × K)) :
    (m₁.map polyDef_42).sum * (m₂.map polyDef_42).sum =
      ((m₁ ×ˢ m₂).map fun p => polyDef_42
        (p.1.1 + p.2.1, p.1.2.1 + p.2.2.1, p.1.2.2 * p.2.2.2)).sum := by
  induction m₁ using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    rw [Multiset.cons_product, Multiset.map_add, Multiset.sum_add, Multiset.map_cons,
      Multiset.sum_cons, add_mul, ih, Multiset.map_map, ← Multiset.sum_map_mul_left]
    congr 2
    refine Multiset.map_congr rfl fun s _ => ?_
    simp [polyDef_42, monomial_mul_monomial]

private theorem AuxNs6679.mul {c₁ c₂ D₁ D₂ : ℕ} {η₁ η₂ : ℝ} {P Q : K[X][X]}
    (hP : AuxNs6679 c₁ η₁ D₁ P) (hQ : AuxNs6679 c₂ η₂ D₂ Q) :
    AuxNs6679 (c₁ * c₂) (η₁ + η₂) (D₁ + D₂) (P * Q) := by
  obtain ⟨m₁, hc₁, hh₁, rfl⟩ := hP
  obtain ⟨m₂, hc₂, hh₂, rfl⟩ := hQ
  refine ⟨(m₁ ×ˢ m₂).map fun p => (p.1.1 + p.2.1, p.1.2.1 + p.2.2.1, p.1.2.2 * p.2.2.2), ?_, ?_,
    by rw [sum_of_multiset_lem, Multiset.map_map]; rfl⟩
  · rw [Multiset.card_map, Multiset.card_product]
    exact Nat.mul_le_mul hc₁ hc₂
  · intro t ht
    obtain ⟨⟨t₁, t₂⟩, hp, rfl⟩ := Multiset.mem_map.1 ht
    rw [Multiset.mem_product] at hp
    exact ⟨((aux_lem_31187 aux_lem_2895 K _ _).1).trans
      (add_le_add (hh₁ t₁ hp.1).1 (hh₂ t₂ hp.2).1), add_le_add (hh₁ t₁ hp.1).2 (hh₂ t₂ hp.2).2⟩

private theorem AuxNs6679.aux_lem_349 {c D : ℕ} {η : ℝ} {P : K[X][X]} (s : ℤˣ)
    (hP : AuxNs6679 c η D P) : AuxNs6679 c η D (s • P) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using hP
  · simpa using hP.aux_sym_191

private theorem card_sum_mem_of_poly_lem_3 {ι : Type} (s : Finset ι) (f : ι → K[X][X])
    {c D : ℕ} {η : ℝ} (h : ∀ i ∈ s, AuxNs6679 c η D (f i)) :
    AuxNs6679 (s.card * c) η D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine ((h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).aux_sym_224 ?_ le_rfl le_rfl
    rw [Finset.card_insert_of_notMem ha]
    nlinarith

private theorem card_prod_mem_of_poly_lem_2 {ι : Type} (s : Finset ι) (f : ι → K[X][X])
    {c D : ℕ} {η : ℝ} (h : ∀ i ∈ s, AuxNs6679 c η D (f i)) :
    AuxNs6679 (c ^ s.card) (s.card * η) (s.card * D) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using poly_lem_99 (K := K) le_rfl 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine (AuxNs6679.mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).aux_sym_224 ?_ ?_ ?_ <;>
      rw [Finset.card_insert_of_notMem ha]
    · rw [pow_succ, mul_comm]
    · push_cast
      linarith
    · nlinarith

omit [NumberField K] in
private theorem coeff_sum_eq_of_multiset_lem (m : Multiset (ℕ × ℕ × K)) (i l : ℕ) :
    (((m.map polyDef_42).sum).coeff i).coeff l =
      (m.map fun t => if t.1 = i ∧ t.2.1 = l then t.2.2 else 0).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, coeff_add, ih, polyDef_42]
    congr 1
    by_cases h₁ : t.1 = i <;> by_cases h₂ : t.2.1 = l <;> simp [h₁, h₂, coeff_monomial]

omit [NumberField K] in
private theorem poly_coeff_le_of_multiset_lem (m : Multiset (ℕ × ℕ × K)) {D : ℕ}
    (h : ∀ t ∈ m, t.2.1 ≤ D) (i : ℕ) : (((m.map polyDef_42).sum).coeff i).natDegree ≤ D := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, coeff_add]
    refine natDegree_add_le_of_degree_le ?_ (ih fun s hs => h s (Multiset.mem_cons_of_mem hs))
    rw [polyDef_42, coeff_monomial]
    split_ifs
    · exact (natDegree_monomial_le _).trans (h t (Multiset.mem_cons_self t m))
    · simp

private theorem eq_of_poly_matrix_lem_3 {ι : Type} [DecidableEq ι] (T : ℕ) (hA : ℝ)
    (hA₀ : 0 ≤ hA) (A : Matrix ι ι K[X]) (aux_sym_8921 : ∀ a b, (A a b).natDegree ≤ T)
    (h_step_43670 : ∀ a b l, numberFieldDef_78 ((A a b).coeff l) ≤ hA) (a b : ι) :
    AuxNs6679 (T + 2) hA 1
      ((if a = b then C X else 0) - (A a b).map C) := by
  refine ⟨(Multiset.range (T + 1)).map (fun l => (l, 0, -(A a b).coeff l)) +
    {(0, 1, if a = b then 1 else 0)}, by simp, ?_, ?_⟩
  · intro t ht
    rcases Multiset.mem_add.1 ht with ht | ht
    · obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 ht
      exact ⟨by rw [aux_eq_lem_13594]; exact h_step_43670 a b l, Nat.zero_le 1⟩
    · rw [Multiset.mem_singleton] at ht
      subst ht
      refine ⟨?_, le_rfl⟩
      split_ifs
      · rw [aux_eq_zero_lem_295]; exact hA₀
      · rw [aux_eq_zero_lem_1447]; exact hA₀
  · have aux_sym_5060 : (A a b).map C =
        ∑ l ∈ Finset.range (T + 1), monomial l (monomial 0 ((A a b).coeff l)) := by
      conv_lhs => rw [as_sum_range' ((A a b).map C) (T + 1)
        (Nat.lt_succ_of_le ((natDegree_map_le).trans (aux_sym_8921 a b)))]
      simp [coeff_map, monomial_zero_left]
    have hdiag : (if a = b then C X else 0 : K[X][X]) =
        monomial 0 (monomial 1 (if a = b then 1 else 0)) := by
      split_ifs <;> simp [monomial_zero_left, monomial_one_one_eq_X]
    rw [aux_sym_5060, hdiag, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_singleton,
      Multiset.sum_singleton, sub_eq_add_neg, add_comm, Finset.sum_eq_multiset_sum,
      ← Multiset.sum_map_neg, Finset.range_val]
    congr 1
    · congr 1
      refine Multiset.map_congr rfl fun l _ => ?_
      simp [polyDef_42]

end h_step_48684

theorem aux_lem_29321 : numberFieldPolyMatrixDef_4 := by
  intro K _ _ ι _ _ T hA A aux_sym_8921 h_step_43670
  have hrep : AuxNs6679 ((Fintype.card ι).factorial * (T + 2) ^ Fintype.card ι)
      (Fintype.card ι * (hA : ℝ)) (Fintype.card ι) (polyMatrixDetDef_5 A) := by
    rw [polyMatrixDetDef_5, Matrix.det_apply]
    have hsum := card_sum_mem_of_poly_lem_3 Finset.univ _ fun σ _ =>
      (card_prod_mem_of_poly_lem_2 (s := Finset.univ) (η := (hA : ℝ)) _
        fun i _ => eq_of_poly_matrix_lem_3 T hA (Nat.cast_nonneg hA) A aux_sym_8921 h_step_43670 (σ i) i
        ).aux_lem_349 (Equiv.Perm.sign σ)
    simpa [Finset.card_univ, Fintype.card_perm, Matrix.of_apply] using hsum
  obtain ⟨m, hc, hh, hP⟩ := hrep
  refine ⟨fun i l => ?_, fun i => ?_⟩
  · rw [hP, coeff_sum_eq_of_multiset_lem]
    have hη : (0 : ℝ) ≤ Fintype.card ι * (hA : ℝ) := by positivity
    have hle := log_card_le_lem_74
      (m.map fun t => if t.1 = i ∧ t.2.1 = l then t.2.2 else 0) (η := Fintype.card ι * (hA : ℝ))
      fun x hx => by
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
      split_ifs
      · exact (hh t ht).1
      · rw [aux_eq_zero_lem_1447]; exact hη
    rw [Multiset.card_map] at hle
    have hc' : (Multiset.card m : ℝ) ≤
        ((Fintype.card ι).factorial * (T + 2) ^ Fintype.card ι : ℕ) := by exact_mod_cast hc
    have aux_sym_5417 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    refine hle.trans ?_
    rw [auxDef_6472]
    push_cast at hc' ⊢
    have hpos : (0 : ℝ) ≤ Fintype.card ι * (hA : ℝ) + Real.log 2 := by
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      linarith
    calc (Multiset.card m : ℝ) * (Fintype.card ι * (hA : ℝ) + Real.log 2)
        ≤ (Fintype.card ι).factorial * (T + 2) ^ Fintype.card ι *
          (Fintype.card ι * (hA : ℝ) + Real.log 2) := mul_le_mul_of_nonneg_right hc' hpos
      _ ≤ (Fintype.card ι).factorial * (T + 2) ^ Fintype.card ι *
          (Fintype.card ι * (hA : ℝ) + 1) := by gcongr
  · rw [hP]
    exact poly_coeff_le_of_multiset_lem m (fun t ht => (hh t ht).2) i

end aux_sym_5167.AuxNs191.AuxNs380
