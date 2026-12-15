module
public import Proofs.ArtinGalois.Subspace2FinrankStruct34
public import Proofs.AbelianHeights.Subspace2LogHeightFinrank
public import Proofs.AbelianHeights.Subspace2FinrankLt16

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open Polynomial

section h_step_hyp_54996

variable {K : Type} [Field K] [NumberField K]

private theorem log_height_eq_zero_lem_32 : wittSubspaceDef_416 (0 : K) = 0 := by
  rw [abelian_heights_eq_lem_248.1 K, Height.logHeight₁_zero, zero_div]

private theorem log_height_eq_zero_lem_8 : wittSubspaceDef_416 (1 : K) = 0 := by
  rw [abelian_heights_eq_lem_248.1 K, Height.logHeight₁_one, zero_div]

private theorem log_height_log_card_le_lem_8 (x : K) : wittSubspaceDef_416 (-x) = wittSubspaceDef_416 x := by
  rw [abelian_heights_eq_lem_248.1 K, abelian_heights_eq_lem_248.1 K, Height.logHeight₁_neg]

private theorem log_card_le_lem_182 (m : Multiset K) {η : ℝ}
    (h : ∀ x ∈ m, wittSubspaceDef_416 x ≤ η) :
    wittSubspaceDef_416 m.sum ≤ Multiset.card m * (η + Real.log 2) := by
  induction m using Multiset.induction_on with
  | empty => simp [log_height_eq_zero_lem_32]
  | cons a m ih =>
    have ha := h a (Multiset.mem_cons_self a m)
    have hm := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have matrix_linear_le_lem_250 := (abelian_heights_eq_lem_3038 abelian_heights_eq_lem_248 K a m.sum).2
    rw [Multiset.sum_cons, Multiset.card_cons]
    push_cast
    linarith

private def combinatoricsGraphDef_176 (t : ℕ × ℕ × K) : K[X][X] := monomial t.1 (monomial t.2.1 t.2.2)

private def CombinatoricsGraphNs1062 (c : ℕ) (η : ℝ) (D : ℕ) (P : K[X][X]) : Prop :=
  ∃ m : Multiset (ℕ × ℕ × K), Multiset.card m ≤ c ∧
    (∀ t ∈ m, wittSubspaceDef_416 t.2.2 ≤ η ∧ t.2.1 ≤ D) ∧ P = (m.map combinatoricsGraphDef_176).sum

private theorem CombinatoricsGraphNs1062.core_arithmetic_le_lem_78 {c c' D D' : ℕ} {η η' : ℝ} {P : K[X][X]}
    (h : CombinatoricsGraphNs1062 c η D P) (hc : c ≤ c') (hη : η ≤ η') (hD : D ≤ D') :
    CombinatoricsGraphNs1062 c' η' D' P := by
  obtain ⟨m, hm, hh, rfl⟩ := h
  exact ⟨m, hm.trans hc, fun t ht => ⟨(hh t ht).1.trans hη, (hh t ht).2.trans hD⟩, rfl⟩

private theorem combinatorics_graph_prop_lem_886 {η : ℝ} (hη : 0 ≤ η) (D : ℕ) :
    CombinatoricsGraphNs1062 1 η D (1 : K[X][X]) := by
  refine ⟨{(0, 0, 1)}, by simp, ?_, ?_⟩
  · intro t ht
    rw [Multiset.mem_singleton] at ht
    subst ht
    exact ⟨by rw [log_height_eq_zero_lem_8]; exact hη, Nat.zero_le D⟩
  · simp [combinatoricsGraphDef_176]

private theorem CombinatoricsGraphNs1062.add {c₁ c₂ D : ℕ} {η : ℝ} {P Q : K[X][X]}
    (hP : CombinatoricsGraphNs1062 c₁ η D P) (hQ : CombinatoricsGraphNs1062 c₂ η D Q) :
    CombinatoricsGraphNs1062 (c₁ + c₂) η D (P + Q) := by
  obtain ⟨m₁, hc₁, hh₁, rfl⟩ := hP
  obtain ⟨m₂, hc₂, hh₂, rfl⟩ := hQ
  refine ⟨m₁ + m₂, by rw [Multiset.card_add]; omega, ?_, by rw [Multiset.map_add, Multiset.sum_add]⟩
  intro t ht
  rcases Multiset.mem_add.1 ht with ht | ht
  · exact hh₁ t ht
  · exact hh₂ t ht

private theorem CombinatoricsGraphNs1062.mvpoly_poly_eq_lem_14 {c D : ℕ} {η : ℝ} {P : K[X][X]}
    (hP : CombinatoricsGraphNs1062 c η D P) : CombinatoricsGraphNs1062 c η D (-P) := by
  obtain ⟨m, hc, hh, rfl⟩ := hP
  refine ⟨m.map fun t => (t.1, t.2.1, -t.2.2), by simpa using hc, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 ht
    exact ⟨by rw [log_height_log_card_le_lem_8]; exact (hh s hs).1, (hh s hs).2⟩
  · rw [Multiset.map_map, ← Multiset.sum_map_neg]
    congr 1
    refine Multiset.map_congr rfl fun t _ => ?_
    simp [combinatoricsGraphDef_176]

omit [NumberField K] in
private theorem combinatorics_graph_eq_lem_5282 (m₁ m₂ : Multiset (ℕ × ℕ × K)) :
    (m₁.map combinatoricsGraphDef_176).sum * (m₂.map combinatoricsGraphDef_176).sum =
      ((m₁ ×ˢ m₂).map fun p => combinatoricsGraphDef_176
        (p.1.1 + p.2.1, p.1.2.1 + p.2.2.1, p.1.2.2 * p.2.2.2)).sum := by
  induction m₁ using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    rw [Multiset.cons_product, Multiset.map_add, Multiset.sum_add, Multiset.map_cons,
      Multiset.sum_cons, add_mul, ih, Multiset.map_map, ← Multiset.sum_map_mul_left]
    congr 2
    refine Multiset.map_congr rfl fun s _ => ?_
    simp [combinatoricsGraphDef_176, monomial_mul_monomial]

private theorem CombinatoricsGraphNs1062.mul {c₁ c₂ D₁ D₂ : ℕ} {η₁ η₂ : ℝ} {P Q : K[X][X]}
    (hP : CombinatoricsGraphNs1062 c₁ η₁ D₁ P) (hQ : CombinatoricsGraphNs1062 c₂ η₂ D₂ Q) :
    CombinatoricsGraphNs1062 (c₁ * c₂) (η₁ + η₂) (D₁ + D₂) (P * Q) := by
  obtain ⟨m₁, hc₁, hh₁, rfl⟩ := hP
  obtain ⟨m₂, hc₂, hh₂, rfl⟩ := hQ
  refine ⟨(m₁ ×ˢ m₂).map fun p => (p.1.1 + p.2.1, p.1.2.1 + p.2.2.1, p.1.2.2 * p.2.2.2), ?_, ?_,
    by rw [combinatorics_graph_eq_lem_5282, Multiset.map_map]; rfl⟩
  · rw [Multiset.card_map, Multiset.card_product]
    exact Nat.mul_le_mul hc₁ hc₂
  · intro t ht
    obtain ⟨⟨t₁, t₂⟩, hp, rfl⟩ := Multiset.mem_map.1 ht
    rw [Multiset.mem_product] at hp
    exact ⟨((abelian_heights_eq_lem_3038 abelian_heights_eq_lem_248 K _ _).1).trans
      (add_le_add (hh₁ t₁ hp.1).1 (hh₂ t₂ hp.2).1), add_le_add (hh₁ t₁ hp.1).2 (hh₂ t₂ hp.2).2⟩

private theorem CombinatoricsGraphNs1062.tot_deg_eq_of_mvpoly_poly_lem {c D : ℕ} {η : ℝ} {P : K[X][X]} (s : ℤˣ)
    (hP : CombinatoricsGraphNs1062 c η D P) : CombinatoricsGraphNs1062 c η D (s • P) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using hP
  · simpa using hP.mvpoly_poly_eq_lem_14

private theorem card_sum_mem_lem_34 {ι : Type} (s : Finset ι) (f : ι → K[X][X])
    {c D : ℕ} {η : ℝ} (h : ∀ i ∈ s, CombinatoricsGraphNs1062 c η D (f i)) :
    CombinatoricsGraphNs1062 (s.card * c) η D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine ((h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).core_arithmetic_le_lem_78 ?_ le_rfl le_rfl
    rw [Finset.card_insert_of_notMem ha]
    nlinarith

private theorem card_prod_mem_lem_10 {ι : Type} (s : Finset ι) (f : ι → K[X][X])
    {c D : ℕ} {η : ℝ} (h : ∀ i ∈ s, CombinatoricsGraphNs1062 c η D (f i)) :
    CombinatoricsGraphNs1062 (c ^ s.card) (s.card * η) (s.card * D) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using combinatorics_graph_prop_lem_886 (K := K) le_rfl 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine (CombinatoricsGraphNs1062.mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).core_arithmetic_le_lem_78 ?_ ?_ ?_ <;>
      rw [Finset.card_insert_of_notMem ha]
    · rw [pow_succ, mul_comm]
    · push_cast
      linarith
    · nlinarith

omit [NumberField K] in
private theorem coeff_eq_lem_532 (m : Multiset (ℕ × ℕ × K)) (i l : ℕ) :
    (((m.map combinatoricsGraphDef_176).sum).coeff i).coeff l =
      (m.map fun t => if t.1 = i ∧ t.2.1 = l then t.2.2 else 0).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, coeff_add, ih, combinatoricsGraphDef_176]
    congr 1
    by_cases h₁ : t.1 = i <;> by_cases h₂ : t.2.1 = l <;> simp [h₁, h₂, coeff_monomial]

omit [NumberField K] in
private theorem coeff_nat_deg_le_lem_38 (m : Multiset (ℕ × ℕ × K)) {D : ℕ}
    (h : ∀ t ∈ m, t.2.1 ≤ D) (i : ℕ) : (((m.map combinatoricsGraphDef_176).sum).coeff i).natDegree ≤ D := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, coeff_add]
    refine natDegree_add_le_of_degree_le ?_ (ih fun s hs => h s (Multiset.mem_cons_of_mem hs))
    rw [combinatoricsGraphDef_176, coeff_monomial]
    split_ifs
    · exact (natDegree_monomial_le _).trans (h t (Multiset.mem_cons_self t m))
    · simp

private theorem combinatorics_graph_eq_of_matrix_coeff_lem {ι : Type} [DecidableEq ι] (T : ℕ) (hA : ℝ)
    (hA₀ : 0 ≤ hA) (A : Matrix ι ι K[X]) (IsPolyCoeffNatDegLePred6 : ∀ a b, (A a b).natDegree ≤ T)
    (h_eq_hyp_7622 : ∀ a b l, wittSubspaceDef_416 ((A a b).coeff l) ≤ hA) (a b : ι) :
    CombinatoricsGraphNs1062 (T + 2) hA 1
      ((if a = b then C X else 0) - (A a b).map C) := by
  refine ⟨(Multiset.range (T + 1)).map (fun l => (l, 0, -(A a b).coeff l)) +
    {(0, 1, if a = b then 1 else 0)}, by simp, ?_, ?_⟩
  · intro t ht
    rcases Multiset.mem_add.1 ht with ht | ht
    · obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 ht
      exact ⟨by rw [log_height_log_card_le_lem_8]; exact h_eq_hyp_7622 a b l, Nat.zero_le 1⟩
    · rw [Multiset.mem_singleton] at ht
      subst ht
      refine ⟨?_, le_rfl⟩
      split_ifs
      · rw [log_height_eq_zero_lem_8]; exact hA₀
      · rw [log_height_eq_zero_lem_32]; exact hA₀
  · have mvpoly_poly_coeff_eq_lem_106 : (A a b).map C =
        ∑ l ∈ Finset.range (T + 1), monomial l (monomial 0 ((A a b).coeff l)) := by
      conv_lhs => rw [as_sum_range' ((A a b).map C) (T + 1)
        (Nat.lt_succ_of_le ((natDegree_map_le).trans (IsPolyCoeffNatDegLePred6 a b)))]
      simp [coeff_map, monomial_zero_left]
    have hdiag : (if a = b then C X else 0 : K[X][X]) =
        monomial 0 (monomial 1 (if a = b then 1 else 0)) := by
      split_ifs <;> simp [monomial_zero_left, monomial_one_one_eq_X]
    rw [mvpoly_poly_coeff_eq_lem_106, hdiag, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_singleton,
      Multiset.sum_singleton, sub_eq_add_neg, add_comm, Finset.sum_eq_multiset_sum,
      ← Multiset.sum_map_neg, Finset.range_val]
    congr 1
    · congr 1
      refine Multiset.map_congr rfl fun l _ => ?_
      simp [combinatoricsGraphDef_176]

end h_step_hyp_54996

theorem card_eq_lem_588 : PolyMatrixCardStruct := by
  intro K _ _ ι _ _ T hA A IsPolyCoeffNatDegLePred6 h_eq_hyp_7622
  have hrep : CombinatoricsGraphNs1062 ((Fintype.card ι).factorial * (T + 2) ^ Fintype.card ι)
      (Fintype.card ι * (hA : ℝ)) (Fintype.card ι) (polyPolyMatrixDef A) := by
    rw [polyPolyMatrixDef, Matrix.det_apply]
    have hsum := card_sum_mem_lem_34 Finset.univ _ fun σ _ =>
      (card_prod_mem_lem_10 (s := Finset.univ) (η := (hA : ℝ)) _
        fun i _ => combinatorics_graph_eq_of_matrix_coeff_lem T hA (Nat.cast_nonneg hA) A IsPolyCoeffNatDegLePred6 h_eq_hyp_7622 (σ i) i
        ).tot_deg_eq_of_mvpoly_poly_lem (Equiv.Perm.sign σ)
    simpa [Finset.card_univ, Fintype.card_perm, Matrix.of_apply] using hsum
  obtain ⟨m, hc, hh, hP⟩ := hrep
  refine ⟨fun i l => ?_, fun i => ?_⟩
  · rw [hP, coeff_eq_lem_532]
    have hη : (0 : ℝ) ≤ Fintype.card ι * (hA : ℝ) := by positivity
    have hle := log_card_le_lem_182
      (m.map fun t => if t.1 = i ∧ t.2.1 = l then t.2.2 else 0) (η := Fintype.card ι * (hA : ℝ))
      fun x hx => by
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
      split_ifs
      · exact (hh t ht).1
      · rw [log_height_eq_zero_lem_32]; exact hη
    rw [Multiset.card_map] at hle
    have hc' : (Multiset.card m : ℝ) ≤
        ((Fintype.card ι).factorial * (T + 2) ^ Fintype.card ι : ℕ) := by exact_mod_cast hc
    have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    refine hle.trans ?_
    rw [linearRecurrenceDef_114]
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
    exact coeff_nat_deg_le_lem_38 m (fun t ht => (hh t ht).2) i

end Arithmetic2.Roth.Subspace2
