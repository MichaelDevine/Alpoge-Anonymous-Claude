import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



namespace SchemesCurvesNs912
open AlgebraicGeometry CategoryTheory

theorem schemes_curves_mem_lem_2 {L : Type} [Field L] {β : ℕ+ → Set L} (hβ : IsAbelianHeightsPropPred28 β) {M M' : ℕ+}
    (h : M ∣ M') {x : L} (hx : x ∈ β M) : x ∈ β M' := by
  obtain ⟨k, rfl⟩ := h
  exact hβ.mono M k hx

theorem submodule_matrix_sum_mem_lem {L : Type} [Field L] {β : ℕ+ → Set L} (hβ : IsAbelianHeightsPropPred28 β) (K : ℕ+) :
    ∀ (n : ℕ) (x : Fin n → L), (∀ l, x l ∈ β K) → ∑ l, x l ∈ β ((2 * K) ^ n)
  | 0, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero]
    rcases hβ.total 0 with h | h
    · exact h
    · simpa using h
  | n + 1, x, hx => by
    rw [Fin.sum_univ_succ, pow_succ']
    exact hβ.add K _ (x 0) (hx 0) _ (submodule_matrix_sum_mem_lem hβ K n (fun l => x l.succ) fun l => hx l.succ)

theorem sum_eq_lem_2572 {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L]
    (p : Spec (.of L) ⟶ X) {n : ℕ} (x y : Fin n → X.functionField) (polynomial_rings_eq_lem_4492 zy : Fin n → L)
    (hx : ∀ l, Value2 p (x l) (polynomial_rings_eq_lem_4492 l)) (hy : ∀ l, Value2 p (y l) (zy l)) :
    Value2 p (∑ l, x l * y l) (∑ l, polynomial_rings_eq_lem_4492 l * zy l) := by
  choose a ha ha' using hx
  choose b hb hb' using hy
  refine ⟨∑ l, a l * b l, ?_, ?_⟩
  · simp [map_sum, map_mul, ha, hb]
  · simp [map_sum, map_mul, ha', hb']

end SchemesCurvesNs912

open AlgebraicGeometry CategoryTheory SchemesCurvesNs912

theorem SchemesCurvesNs912 : IsCoreArithmeticEqPred452 := by
  intro _ h_step_hyp_20774 h_step_hyp_58250 h_eq_hyp_4030 _ h_step_hyp_19804 h_eq_hyp_7824 Φ ι κ _ _ W V U S S' h_step_hyp_41400 h_step_hyp_60448 h_integrable_hyp_114 h_eq_hyp_1366
  have h_exists_hyp_268 : ∀ i j f, ∃ (n : ℕ) (a g' : Fin n → Φ.X.functionField),
      (f ∈ S' i j ∧ genericPoint Φ.X ∈ U j ⊓ Φ.π ⁻¹ᵁ V i) →
      (∀ l, IsRegularOn (U j) (a l) ∧ ∃ g : Γ(Φ.T, V i), IsConvexMeasureMemPred8 Φ.π g (g' l)) ∧
        f = ∑ l, a l * g' l := by
    intro i j f
    by_cases h : f ∈ S' i j ∧ genericPoint Φ.X ∈ U j ⊓ Φ.π ⁻¹ᵁ V i
    · obtain ⟨n, a, g', g, hg, hf⟩ := h_eq_hyp_7824 Φ.X Φ.T Φ.π Φ.b (U j) (V i) f (h_eq_hyp_1366 i j).1
        (h_integrable_hyp_114 i).2.1 h.2 ((h_eq_hyp_1366 i j).2.2 f h.1)
      exact ⟨n, a, g', fun _ => ⟨fun l => ⟨(hg l).1, g l, (hg l).2⟩, hf⟩⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun h' => absurd h' h⟩
  choose len coef pull hP using h_exists_hyp_268
  let D : ι → κ → Set Φ.X.functionField := fun i j =>
    {f | f ∈ S' i j ∧ genericPoint Φ.X ∈ U j ⊓ Φ.π ⁻¹ᵁ V i}
  have hD : ∀ i j, (D i j).Finite := fun i j => (h_eq_hyp_1366 i j).2.1.subset fun _ hf => hf.1
  let A : κ → Set Φ.X.functionField := fun j => ⋃ i, ⋃ f ∈ D i j, Set.range (coef i j f)
  let G : ι → Set Φ.X.functionField := fun i => ⋃ j, ⋃ f ∈ D i j, Set.range (pull i j f)
  have hA : ∀ j, (A j).Finite ∧ ∀ a ∈ A j, IsRegularOn (U j) a := by
    refine fun j => ⟨Set.finite_iUnion fun i => (hD i j).biUnion fun f _ => Set.finite_range _,
      fun a ha => ?_⟩
    simp only [A, Set.mem_iUnion, Set.mem_range] at ha
    obtain ⟨i, f, hf, l, rfl⟩ := ha
    exact ((hP i j f hf).1 l).1
  have hG : ∀ i, (G i).Finite ∧ ∀ g ∈ G i, IsRegularOn (W i) g := by
    refine fun i => ⟨Set.finite_iUnion fun j => (hD i j).biUnion fun f _ => Set.finite_range _,
      fun a ha => ?_⟩
    simp only [G, Set.mem_iUnion, Set.mem_range] at ha
    obtain ⟨j, f, hf, l, rfl⟩ := ha
    obtain ⟨g, h, hh⟩ := ((hP i j f hf).1 l).2
    intro z hz
    rw [← hh]
    exact ((h_step_hyp_20774 Φ.X).2.2 _ h _ z ((h_integrable_hyp_114 i).1 hz)).1
  obtain ⟨h_step_hyp_50164, h_step_hyp_38254⟩ : BddAbove (⋃ i, ⋃ j, len i j '' D i j) :=
    (Set.finite_iUnion fun i => Set.finite_iUnion fun j => (hD i j).image _).bddAbove
  obtain ⟨WittSubspaceWeightNs10, hN1⟩ := h_step_hyp_19804 Φ.X (Φ.π ≫ Φ.b) ι W (fun i => S i ∪ G i) h_step_hyp_41400 fun i =>
    ⟨(h_integrable_hyp_114 i).2.2.1.union (hG i).1, fun f hf => hf.elim ((h_integrable_hyp_114 i).2.2.2 f) ((hG i).2 f)⟩
  obtain ⟨N2, hN2⟩ := h_step_hyp_19804 Φ.X (Φ.π ≫ Φ.b) κ U A h_step_hyp_60448 hA
  refine ⟨WittSubspaceWeightNs10 * N2 * (2 * (WittSubspaceWeightNs10 * N2 * (WittSubspaceWeightNs10 * N2))) ^ h_step_hyp_50164, fun E _ p β hβ => ?_⟩
  obtain ⟨i, hpi, hpS⟩ := hN1 E p β hβ
  have h_dvd_hyp_136 : WittSubspaceWeightNs10 ∣ WittSubspaceWeightNs10 * N2 * (2 * (WittSubspaceWeightNs10 * N2 * (WittSubspaceWeightNs10 * N2))) ^ h_step_hyp_50164 :=
    (dvd_mul_right WittSubspaceWeightNs10 N2).trans (dvd_mul_right _ _)
  refine ⟨i, ⟨hpi, fun f hf => ?_⟩, fun L _ σ q β' hβ' hmaps hq => ?_⟩
  · obtain ⟨z, hz, core_arithmetic_eq_lem_15176⟩ := hpS f (Or.inl hf)
    exact ⟨z, schemes_curves_mem_lem_2 hβ h_dvd_hyp_136 hz, core_arithmetic_eq_lem_15176⟩
  obtain ⟨j, h_ne_zero_hyp_424, h_mem_hyp_18⟩ := hN2 L q β' hβ'
  have hpV : sum_eq_lem_44 p ∈ Φ.π ⁻¹ᵁ V i := (h_integrable_hyp_114 i).1 hpi
  have hqV : sum_eq_lem_44 q ∈ Φ.π ⁻¹ᵁ V i := by
    have e1 : sum_eq_lem_44 (q ≫ Φ.π) = sum_eq_lem_44 (spec σ ≫ p ≫ Φ.π) := by rw [hq]
    have e2 : sum_eq_lem_44 (q ≫ Φ.π) = Φ.π (sum_eq_lem_44 q) := rfl
    have matrix_linear_eq_lem_9940 : sum_eq_lem_44 (spec σ ≫ p ≫ Φ.π) = Φ.π (sum_eq_lem_44 (spec σ ≫ p)) := rfl
    have matrix_linear_eq_lem_662 : sum_eq_lem_44 (spec σ ≫ p) = sum_eq_lem_44 p := ((h_step_hyp_58250 Φ.X E p).2.2 L σ).1
    show Φ.π (sum_eq_lem_44 q) ∈ V i
    rw [← e2, e1, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]
    exact hpV
  refine ⟨j, h_ne_zero_hyp_424, fun f hf => ?_⟩
  have h_nat_deg_hyp_6 : f ∈ D i j := ⟨hf, ((genericPoint_spec Φ.X).mem_open_set_iff
    (U j ⊓ Φ.π ⁻¹ᵁ V i).isOpen).2 ⟨sum_eq_lem_44 q, trivial, h_ne_zero_hyp_424, hqV⟩⟩
  obtain ⟨hreg, hfeq⟩ := hP i j f h_nat_deg_hyp_6
  have ha : ∀ l, ∃ z ∈ β' N2, Value2 q (coef i j f l) z := fun l =>
    h_mem_hyp_18 _ (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion₂.2 ⟨f, h_nat_deg_hyp_6, Set.mem_range_self l⟩⟩)
  have hg : ∀ l, ∃ z ∈ β' WittSubspaceWeightNs10, Value2 q (pull i j f l) z := by
    intro l
    obtain ⟨z, hz, core_arithmetic_eq_lem_15176⟩ := hpS _ (Or.inr
      (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion₂.2 ⟨f, h_nat_deg_hyp_6, Set.mem_range_self l⟩⟩))
    obtain ⟨g, h, hh⟩ := (hreg l).2
    refine ⟨σ z, hmaps WittSubspaceWeightNs10 hz, ?_⟩
    rw [← hh] at core_arithmetic_eq_lem_15176 ⊢
    have s1 := ((h_step_hyp_58250 Φ.X E p).2.1 _ h _ z hpV).1 core_arithmetic_eq_lem_15176
    rw [Scheme.Hom.app_eq_appLE] at s1
    have s2 := (((h_eq_hyp_4030 Φ.X _ E).1 p).2.2 Φ.T Φ.π (V i) le_rfl g z hpV).1 s1
    have witt_subspace_eq_lem_2272 := (((h_eq_hyp_4030 Φ.T (V i) E).1 (p ≫ Φ.π)).2.1 L σ g z s2)
    rw [← hq] at witt_subspace_eq_lem_2272
    have witt_subspace_eq_lem_3180 := (((h_eq_hyp_4030 Φ.X _ L).1 q).2.2 Φ.T Φ.π (V i) le_rfl g (σ z) hqV).2 witt_subspace_eq_lem_2272
    rw [← Scheme.Hom.app_eq_appLE] at witt_subspace_eq_lem_3180
    exact ((h_step_hyp_58250 Φ.X L q).2.1 _ h _ _ hqV).2 witt_subspace_eq_lem_3180
  choose norm_abs_le_lem_50 hza hva using ha
  choose convexMeasureDef_636 h_mem_hyp_4080 h_step_hyp_11082 using hg
  have core_arithmetic_eq_lem_15176 := sum_eq_lem_2572 q _ _ _ _ hva h_step_hyp_11082
  rw [← hfeq] at core_arithmetic_eq_lem_15176
  refine ⟨∑ l, norm_abs_le_lem_50 l * convexMeasureDef_636 l, ?_, core_arithmetic_eq_lem_15176⟩
  have hlen : len i j f ≤ h_step_hyp_50164 :=
    h_step_hyp_38254 (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, ⟨f, h_nat_deg_hyp_6, rfl⟩⟩⟩)
  refine schemes_curves_mem_lem_2 hβ' ((pow_dvd_pow _ hlen).trans (dvd_mul_left _ _))
    (submodule_matrix_sum_mem_lem hβ' _ _ _ fun l => hβ'.mul _ _ _ ?_ _ ?_)
  · exact schemes_curves_mem_lem_2 hβ' (dvd_mul_left N2 WittSubspaceWeightNs10) (hza l)
  · exact schemes_curves_mem_lem_2 hβ' (dvd_mul_right WittSubspaceWeightNs10 N2) (h_mem_hyp_4080 l)

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
