import Proofs.ArtinGalois.LinearRecurrenceNs8MatrixPred2

noncomputable section

open Filter
open scoped Classical Pointwise

namespace Arithmetic2.Parshin.LinearRecurrenceNs8.CoreArithmeticNs3980

variable (hS : ArtinGaloisStruct424) {K : Type} [Field K] (A : Subfield K)
include hS

theorem core_arithmetic_le_lem_4382 (τ : ConvexMeasureNs42 K) (S : Finset K) : 0 ≤ τ.abs_eq_lem_14 S := ((hS K S S).1 τ).1

theorem abs_eq_lem_30 (τ : ConvexMeasureNs42 K) (S T : Finset K) : τ.abs_eq_lem_14 (S ∪ T) = max (τ.abs_eq_lem_14 S) (τ.abs_eq_lem_14 T) :=
  ((hS K S T).1 τ).2.1

theorem core_arithmetic_mem_lem_18 (τ : ConvexMeasureNs42 K) (a : K) : τ.abs_eq_lem_14 {a} = τ.v (τ.φ a) :=
  ((hS K {a} {a}).1 τ).2.2.2.1 a

theorem core_arithmetic_eventually_lem_112 (S T : Finset K) : ∀ᶠ τ in gen K, τ.abs_eq_lem_14 (S * T) = τ.abs_eq_lem_14 S * τ.abs_eq_lem_14 T :=
  (hS K S T).2.mono fun _ h => h.1

theorem core_arithmetic_eventually_lem_62 {T : Finset K} (hT : ∃ t ∈ T, t ≠ 0) : ∀ᶠ τ in gen K, 0 < τ.abs_eq_lem_14 T :=
  (hS K T T).2.mono fun _ h => h.2.2 hT

theorem core_arithmetic_eventually_lem_126 {T : Finset K} (hT : ¬∃ t ∈ T, t ≠ 0) : ∀ᶠ τ in gen K, τ.abs_eq_lem_14 T = 0 :=
  (hS K T T).2.mono fun τ h => le_antisymm (not_lt.1 fun h' => hT (h.2.1 h')) (core_arithmetic_le_lem_4382 hS τ T)

omit hS in
theorem core_arithmetic_subset_lem {S T : Finset K} (hS' : (S : Set K) ⊆ A) (hT : (T : Set K) ⊆ A) :
    ((S * T : Finset K) : Set K) ⊆ A := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 (Finset.mem_coe.1 hx)
  exact A.mul_mem (hS' ha) (hT hb)

omit hS in
theorem core_arithmetic_subset_lem_16 {S T : Finset K} (hS' : (S : Set K) ⊆ A) (hT : (T : Set K) ⊆ A) :
    ((S ∪ T : Finset K) : Set K) ⊆ A := by
  rw [Finset.coe_union]
  exact Set.union_subset hS' hT

omit hS in
theorem core_arithmetic_exists_lem_1202 {T T' : Finset K} (hT : ∃ t ∈ T, t ≠ 0) (hT' : ∃ t ∈ T', t ≠ 0) :
    ∃ t ∈ T * T', t ≠ 0 := by
  obtain ⟨t, ht, h0⟩ := hT
  obtain ⟨t', ht', h_deriv_hyp_28⟩ := hT'
  exact ⟨t * t', Finset.mul_mem_mul ht ht', mul_ne_zero h0 h_deriv_hyp_28⟩

omit hS in
theorem core_arithmetic_eq_lem_12454 {f g : ConvexMeasureNs42 K → ℝ} (hf : CombinatoricsGraphNs4 A f) (h : ∀ᶠ τ in gen K, f τ = g τ) : CombinatoricsGraphNs4 A g := by
  obtain ⟨S, T, hS', hT, ht, hf⟩ := hf
  exact ⟨S, T, hS', hT, ht, (hf.and h).mono fun τ h => h.2 ▸ h.1⟩

theorem core_arithmetic_eventually_lem_68 {f : ConvexMeasureNs42 K → ℝ} (hf : CombinatoricsGraphNs4 A f) : ∀ᶠ τ in gen K, 0 ≤ f τ := by
  obtain ⟨S, T, -, -, -, hf⟩ := hf
  exact hf.mono fun τ h => h ▸ div_nonneg (core_arithmetic_le_lem_4382 hS τ S) (core_arithmetic_le_lem_4382 hS τ T)

theorem witt_subspace_eq_lem_1190 : ∀ᶠ τ in gen K, τ.abs_eq_lem_14 {1} = 1 :=
  core_arithmetic_eq_lem_4046.one.mono fun τ h => by rw [core_arithmetic_mem_lem_18 hS, h, map_one]

theorem core_arithmetic_eq_lem_15360 (f : ∀ τ : ConvexMeasureNs42 K, τ.k) (hf : WittSubspaceNs1056 A f) : CombinatoricsGraphNs4 A fun τ => τ.v (f τ) := by
  obtain ⟨a, ha, hf⟩ := hf
  refine ⟨{a}, {1}, by simp [ha], by simp, ⟨1, Finset.mem_singleton_self _, one_ne_zero⟩, ?_⟩
  filter_upwards [hf, witt_subspace_eq_lem_1190 hS] with τ h1 h2
  rw [h2, div_one, core_arithmetic_mem_lem_18 hS, h1]

theorem matrix_linear_eq_lem_4824 : CombinatoricsGraphNs4 A fun _ => (0 : ℝ) := by
  refine ⟨{0}, {1}, by simp, by simp,
    ⟨1, Finset.mem_singleton_self _, one_ne_zero⟩, ?_⟩
  filter_upwards [core_arithmetic_eventually_lem_126 hS (T := {0}) (by simp)] with τ h
  rw [h, zero_div]

theorem card_le_of_matrix_lem_18 : CombinatoricsGraphNs4 A fun _ => (1 : ℝ) := by
  refine ⟨{1}, {1}, by simp, by simp,
    ⟨1, Finset.mem_singleton_self _, one_ne_zero⟩, ?_⟩
  filter_upwards [witt_subspace_eq_lem_1190 hS] with τ h
  rw [h, div_one]

theorem core_arithmetic_eq_lem_12186 {f g : ConvexMeasureNs42 K → ℝ} (hf : CombinatoricsGraphNs4 A f) (hg : CombinatoricsGraphNs4 A g) : CombinatoricsGraphNs4 A fun τ => f τ * g τ := by
  obtain ⟨S, T, hSA, h_mem_hyp_672, ht, hf⟩ := hf
  obtain ⟨S', T', h_mem_hyp_1356, h_step_hyp_40358, ht', hg⟩ := hg
  refine ⟨S * S', T * T', core_arithmetic_subset_lem A hSA h_mem_hyp_1356, core_arithmetic_subset_lem A h_mem_hyp_672 h_step_hyp_40358, core_arithmetic_exists_lem_1202 ht ht', ?_⟩
  filter_upwards [hf, hg, core_arithmetic_eventually_lem_112 hS S S', core_arithmetic_eventually_lem_112 hS T T'] with τ h1 h2 h3 h4
  rw [h1, h2, h3, h4, div_mul_div_comm]

theorem core_arithmetic_eq_lem_20820 {f : ConvexMeasureNs42 K → ℝ} (hf : CombinatoricsGraphNs4 A f) : CombinatoricsGraphNs4 A fun τ => (f τ)⁻¹ := by
  obtain ⟨S, T, hSA, h_mem_hyp_672, ht, hf'⟩ := hf
  by_cases hs : ∃ s ∈ S, s ≠ 0
  · exact ⟨T, S, h_mem_hyp_672, hSA, hs, hf'.mono fun τ h => by show (f τ)⁻¹ = _; rw [h, inv_div]⟩
  · refine core_arithmetic_eq_lem_12454 A (matrix_linear_eq_lem_4824 hS A) ?_
    filter_upwards [hf', core_arithmetic_eventually_lem_126 hS hs] with τ h1 h2
    rw [h1, h2, zero_div, inv_zero]

theorem core_arithmetic_eq_lem_7570 {f g : ConvexMeasureNs42 K → ℝ} (hf : CombinatoricsGraphNs4 A f) (hg : CombinatoricsGraphNs4 A g) :
    CombinatoricsGraphNs4 A fun τ => max (f τ) (g τ) := by
  obtain ⟨S, T, hSA, h_mem_hyp_672, ht, hf⟩ := hf
  obtain ⟨S', T', h_mem_hyp_1356, h_step_hyp_40358, ht', hg⟩ := hg
  refine ⟨S * T' ∪ S' * T, T * T', core_arithmetic_subset_lem_16 A (core_arithmetic_subset_lem A hSA h_step_hyp_40358) (core_arithmetic_subset_lem A h_mem_hyp_1356 h_mem_hyp_672),
    core_arithmetic_subset_lem A h_mem_hyp_672 h_step_hyp_40358, core_arithmetic_exists_lem_1202 ht ht', ?_⟩
  filter_upwards [hf, hg, core_arithmetic_eventually_lem_112 hS S T', core_arithmetic_eventually_lem_112 hS S' T, core_arithmetic_eventually_lem_112 hS T T',
    core_arithmetic_eventually_lem_62 hS ht, core_arithmetic_eventually_lem_62 hS ht'] with τ h1 h2 h3 h4 h5 hb hd
  rw [h1, h2, abs_eq_lem_30 hS, h3, h4, h5, ← max_div_div_right (mul_pos hb hd).le,
    mul_div_mul_right _ _ hd.ne', mul_comm (τ.abs_eq_lem_14 T) (τ.abs_eq_lem_14 T'), mul_div_mul_right _ _ hb.ne']

omit hS in
theorem abs_eq_lem_1386 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : min a b = (max a⁻¹ b⁻¹)⁻¹ := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (inv_anti₀ ha h), inv_inv]
  · rw [min_eq_right h, max_eq_right (inv_anti₀ hb h), inv_inv]

theorem core_arithmetic_eq_lem_3672 {f g : ConvexMeasureNs42 K → ℝ} (hf : CombinatoricsGraphNs4 A f) (hg : CombinatoricsGraphNs4 A g) :
    CombinatoricsGraphNs4 A fun τ => min (f τ) (g τ) := by
  obtain ⟨S, T, hSA, h_mem_hyp_672, ht, hf'⟩ := id hf
  obtain ⟨S', T', h_mem_hyp_1356, h_step_hyp_40358, ht', hg'⟩ := id hg
  by_cases hs : ∃ s ∈ S, s ≠ 0
  · by_cases hs' : ∃ s ∈ S', s ≠ 0
    · refine core_arithmetic_eq_lem_12454 A (core_arithmetic_eq_lem_20820 hS A (core_arithmetic_eq_lem_7570 hS A (core_arithmetic_eq_lem_20820 hS A hf) (core_arithmetic_eq_lem_20820 hS A hg))) ?_
      filter_upwards [hf', hg', core_arithmetic_eventually_lem_62 hS hs, core_arithmetic_eventually_lem_62 hS hs', core_arithmetic_eventually_lem_62 hS ht,
        core_arithmetic_eventually_lem_62 hS ht'] with τ h1 h2 p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512
      rw [abs_eq_lem_1386 (h1 ▸ div_pos p1 core_arithmetic_ne_zero_lem_70) (h2 ▸ div_pos p2 matrix_linear_le_lem_512)]
    · refine core_arithmetic_eq_lem_12454 A (matrix_linear_eq_lem_4824 hS A) ?_
      filter_upwards [hg', core_arithmetic_eventually_lem_126 hS hs', core_arithmetic_eventually_lem_68 hS A hf] with τ h1 h2 h3
      rw [h1, h2, zero_div, min_eq_right h3]
  · refine core_arithmetic_eq_lem_12454 A (matrix_linear_eq_lem_4824 hS A) ?_
    filter_upwards [hf', core_arithmetic_eventually_lem_126 hS hs, core_arithmetic_eventually_lem_68 hS A hg] with τ h1 h2 h3
    rw [h1, h2, zero_div, min_eq_left h3]

theorem abs_prod_mem_lem_2 {f : ConvexMeasureNs42 K → ℝ} (hf : CombinatoricsGraphNs4 A f) (n : ℕ) : CombinatoricsGraphNs4 A fun τ => f τ ^ n := by
  induction n with
  | zero => exact core_arithmetic_eq_lem_12454 A (card_le_of_matrix_lem_18 hS A) (Eventually.of_forall fun τ => (pow_zero _).symm)
  | succ n ih => exact core_arithmetic_eq_lem_12454 A (core_arithmetic_eq_lem_12186 hS A ih hf) (Eventually.of_forall fun τ => (pow_succ _ _).symm)

theorem prod_mem_lem_20 (ι : Type) (s : Finset ι) (f : ι → ConvexMeasureNs42 K → ℝ) (hf : ∀ i ∈ s, CombinatoricsGraphNs4 A (f i)) :
    CombinatoricsGraphNs4 A fun τ => ∏ i ∈ s, f i τ := by
  induction s using Finset.induction_on with
  | empty => exact core_arithmetic_eq_lem_12454 A (card_le_of_matrix_lem_18 hS A) (Eventually.of_forall fun τ => Finset.prod_empty.symm)
  | insert a s ha ih =>
    refine core_arithmetic_eq_lem_12454 A (core_arithmetic_eq_lem_12186 hS A (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))) ?_
    exact Eventually.of_forall fun τ => by rw [Finset.prod_insert ha]

theorem combinatorics_graph_eq_lem_388 (ι : Type) [Finite ι] (f : ι → ConvexMeasureNs42 K → ℝ) (hf : ∀ i, CombinatoricsGraphNs4 A (f i)) :
    CombinatoricsGraphNs4 A fun τ => ⨆ i, f i τ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact core_arithmetic_eq_lem_12454 A (matrix_linear_eq_lem_4824 hS A) (Eventually.of_forall fun τ => (Real.iSup_of_isEmpty _).symm)
  · have : Fintype ι := Fintype.ofFinite ι
    have key : ∀ (s : Finset ι) (hs : s.Nonempty), CombinatoricsGraphNs4 A fun τ => s.sup' hs fun i => f i τ := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => exact core_arithmetic_eq_lem_12454 A (hf a) (Eventually.of_forall fun τ => (Finset.sup'_singleton _).symm)
      | cons a s ha hs ih =>
        refine core_arithmetic_eq_lem_12454 A (core_arithmetic_eq_lem_7570 hS A (hf a) ih) (Eventually.of_forall fun τ => ?_)
        rw [Finset.sup'_cons hs]
    exact core_arithmetic_eq_lem_12454 A (key Finset.univ Finset.univ_nonempty)
      (Eventually.of_forall fun τ => Finset.sup'_univ_eq_ciSup _)

theorem combinatorics_graph_eq_lem_1234 (ι : Type) [Finite ι] (f : ι → ConvexMeasureNs42 K → ℝ) (hf : ∀ i, CombinatoricsGraphNs4 A (f i)) :
    CombinatoricsGraphNs4 A fun τ => ⨅ i, f i τ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact core_arithmetic_eq_lem_12454 A (matrix_linear_eq_lem_4824 hS A) (Eventually.of_forall fun τ => (Real.iInf_of_isEmpty _).symm)
  · have : Fintype ι := Fintype.ofFinite ι
    have key : ∀ (s : Finset ι) (hs : s.Nonempty), CombinatoricsGraphNs4 A fun τ => s.inf' hs fun i => f i τ := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => exact core_arithmetic_eq_lem_12454 A (hf a) (Eventually.of_forall fun τ => (Finset.inf'_singleton _).symm)
      | cons a s ha hs ih =>
        refine core_arithmetic_eq_lem_12454 A (core_arithmetic_eq_lem_3672 hS A (hf a) ih) (Eventually.of_forall fun τ => ?_)
        rw [Finset.inf'_cons hs]
    exact core_arithmetic_eq_lem_12454 A (key Finset.univ Finset.univ_nonempty)
      (Eventually.of_forall fun τ => Finset.inf'_univ_eq_ciInf _)

end Arithmetic2.Parshin.LinearRecurrenceNs8.CoreArithmeticNs3980

namespace Arithmetic2.Parshin.LinearRecurrenceNs8

open CoreArithmeticNs3980 in
theorem combinatorics_graph_eq_lem_4854 : IsArtinGaloisEqPred914 := fun hS _ _ A =>
  { congr := fun _ _ hf h => core_arithmetic_eq_lem_12454 A hf h
    atom := core_arithmetic_eq_lem_15360 hS A
    zero := matrix_linear_eq_lem_4824 hS A
    one := card_le_of_matrix_lem_18 hS A
    mul := fun _ _ => core_arithmetic_eq_lem_12186 hS A
    inv := fun _ => core_arithmetic_eq_lem_20820 hS A
    pow := fun _ n hf => abs_prod_mem_lem_2 hS A hf n
    max := fun _ _ => core_arithmetic_eq_lem_7570 hS A
    min := fun _ _ => core_arithmetic_eq_lem_3672 hS A
    prod := prod_mem_lem_20 hS A
    sup := combinatorics_graph_eq_lem_388 hS A
    inf := combinatorics_graph_eq_lem_1234 hS A }

end Arithmetic2.Parshin.LinearRecurrenceNs8
