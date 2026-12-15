module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SchemesCurvesNs116
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart7
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart8
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MvpolyPoly60
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLe1002

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1234
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def convexMeasureDef_306 {σ₀ σ₁ : Type} [DecidableEq σ₀] [DecidableEq σ₁] {m : ℕ} (j : σ₁) (c : (L ≃ₐ[ℚ] L) → ZMod m)
    (artin_galois_le_lem_820 : List (L ≃ₐ[ℚ] L)) (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod m) :
    Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod m :=
  artin_galois_le_lem_820.foldr (fun t F => zmodZmodDef_24 F (none, t) (some (.inr j), t) (c t)) E

omit [IsGalois ℚ L] in
open Classical in
theorem artin_galois_mem_of_zmod_lem_2 {σ₀ σ₁ : Type} [DecidableEq σ₀] [DecidableEq σ₁] {m : ℕ} (j : σ₁)
    (c : (L ≃ₐ[ℚ] L) → ZMod m) (artin_galois_le_lem_820 : List (L ≃ₐ[ℚ] L)) (hls : artin_galois_le_lem_820.Nodup)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod m) (α : Option (σ₀ ⊕ σ₁)) (t : L ≃ₐ[ℚ] L) (o : towerBound) :
    convexMeasureDef_306 j c artin_galois_le_lem_820 E (α, t) o =
      if α = none ∧ t ∈ artin_galois_le_lem_820 then E (none, t) o + c t * E (some (.inr j), t) o else E (α, t) o := by
  induction artin_galois_le_lem_820 generalizing α t with
  | nil => simp [convexMeasureDef_306]
  | cons s artin_galois_le_lem_820 ih =>
    rw [List.nodup_cons] at hls
    obtain ⟨hs, hls⟩ := hls
    show zmodZmodDef_24 (convexMeasureDef_306 j c artin_galois_le_lem_820 E) (none, s) (some (.inr j), s) (c s) (α, t) o = _
    simp only [zmodZmodDef_24]
    by_cases hx : (α, t) = (none, s)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      rw [hx, Function.update_self, ih hls, ih hls]
      simp [hs]
    · rw [Function.update_of_ne hx, ih hls]
      by_cases hα : α = none
      · subst hα
        have primeSpectrumIdealPrimeDef : t ≠ s := fun h => hx (by rw [h])
        simp [primeSpectrumIdealPrimeDef]
      · simp [hα]

open Classical in
theorem artin_galois_prop_of_prime_zmod_lem_16 (w : CombinatoricsGraphNs232 L) (P : Nat.Primes) (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (convexMeasureDef_462 : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, ConvexMeasureNs1910 n (b i))
    (heq : ∀ τ', τ' ≠ convexMeasureDef_462 → b (none, τ') = b (some (.inr j), τ'))
    (V : Option (σ₀ ⊕ σ₁) → towerBound → 𝓞 L) {τ τ₀ τ' : ℝ}
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)) (hE : w.IsPrimeZmodPropPred2 P n τ E V)
    (u : 𝓞 L) {V₀ : towerBound → 𝓞 L} (h_step_hyp_2350 : card_abs_prod_le_lem (fun o => V₀ o ≠ V none o + u * V (some (.inr j)) o) ≤ τ₀)
    (hτ' : 2 * τ + τ₀ ≤ τ') (hτ : 0 ≤ τ) :
    ∃ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n),
      w.IsPrimeZmodPropPred2 P n τ' E' (fun α => Option.elim α V₀ fun γ => V (some γ)) ∧
      w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b E' =
        w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) (w.matrix_linear_exists_lem_470 P n (convexMeasureDef_462 • u))) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨hU, hpr⟩ := hE
  have h_step_hyp_15398 : 0 ≤ τ₀ := le_trans (CombinatoricsGraphNs104.convex_measure_le_lem_3616 _) h_step_hyp_2350
  let c : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n) := fun t => w.matrix_linear_exists_lem_470 P n (t • u)
  let IsCombinatoricsGraphLtPred14 : List (L ≃ₐ[ℚ] L) := (Finset.univ.filter (· ≠ convexMeasureDef_462)).toList
  have h_prod_mem_hyp_4 : IsCombinatoricsGraphLtPred14.Nodup := Finset.nodup_toList _
  have hmem : ∀ t, t ∈ IsCombinatoricsGraphLtPred14 ↔ t ≠ convexMeasureDef_462 := by intro t; simp [IsCombinatoricsGraphLtPred14]
  let E₁ := zmodZmodDef_24 E (none, convexMeasureDef_462) (some (.inr j), convexMeasureDef_462) (c convexMeasureDef_462)
  have hsplit : convexMeasureDef_306 j c (IsCombinatoricsGraphLtPred14 ++ [convexMeasureDef_462]) E = convexMeasureDef_306 j c IsCombinatoricsGraphLtPred14 E₁ := by
    simp only [convexMeasureDef_306, List.foldr_append]
    rfl
  have core_arithmetic_eq_lem_7230 : (IsCombinatoricsGraphLtPred14 ++ [convexMeasureDef_462]).Nodup := by
    rw [List.nodup_append]
    refine ⟨h_prod_mem_hyp_4, List.nodup_singleton _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    exact (hmem x).1 hx
  have h_exp_le_hyp_114 : ∀ α t o, convexMeasureDef_306 j c IsCombinatoricsGraphLtPred14 E₁ (α, t) o =
      if α = none then E (none, t) o + w.matrix_linear_exists_lem_470 P n (t • u) * E (some (.inr j), t) o else E (α, t) o := by
    intro α t o
    rw [← hsplit, artin_galois_mem_of_zmod_lem_2 j c _ core_arithmetic_eq_lem_7230]
    by_cases hα : α = none
    · have ht : t ∈ IsCombinatoricsGraphLtPred14 ++ [convexMeasureDef_462] := by
        by_cases h : t = convexMeasureDef_462
        · simp [h]
        · exact List.mem_append_left _ ((hmem t).2 h)
      simp [hα, ht, c]
    · simp [hα]
  let qs : List ((Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) × (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ×
      ZMod ((P : ℕ) ^ n)) := IsCombinatoricsGraphLtPred14.map fun t => ((none, t), (some (.inr j), t), c t)
  have hq : qs.foldr (fun q F => zmodZmodDef_24 F q.1 q.2.1 q.2.2) E₁ = convexMeasureDef_306 j c IsCombinatoricsGraphLtPred14 E₁ := by
    simp only [qs, List.foldr_map]
    rfl
  have hoff : ∀ q ∈ qs, q.1 ≠ (none, convexMeasureDef_462) ∧ q.1 ≠ (some (.inr j), convexMeasureDef_462) ∧ q.2.1 ≠ (none, convexMeasureDef_462) ∧
      q.2.1 ≠ (some (.inr j), convexMeasureDef_462) := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    have h := (hmem t).1 ht
    simp [h]
  have h_ne_zero_hyp_1932 : ∀ q ∈ qs, b q.1 = b q.2.1 := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    exact heq t ((hmem t).1 ht)
  have hdisj : (qs.flatMap fun q => [q.1, q.2.1]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun q hq => ?_, ?_⟩
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hq
      simp
    · rw [List.pairwise_map]
      refine h_prod_mem_hyp_4.imp fun {t t'} htt' => ?_
      simp only [Function.onFun]
      rw [List.disjoint_left]
      intro x hx hx'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h | h <;> simp_all
  have hU' : MatrixLinearNs1134 fun o (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => E i o := by convert hU
  have hU₁ : MatrixLinearNs1134 fun o i => E₁ i o := AnalyticZeroFree.core_arithmetic_eq_of_prime_zmod_lem_6 (by simp) hU' (c convexMeasureDef_462)
  have hR := core_arithmetic_prop_of_zmod_lem_90 (w.combinatoricsGraphDef_32.sys P h7) b hb (i := (none, convexMeasureDef_462)) (j := (some (.inr j), convexMeasureDef_462)) (by simp) qs
    hoff h_ne_zero_hyp_1932 hdisj E₁ hU₁
  dsimp only at hR
  rw [hq] at hR
  obtain ⟨h_step_hyp_53542, h_le_hyp_14146, -⟩ := hR
  refine ⟨convexMeasureDef_306 j c IsCombinatoricsGraphLtPred14 E₁, ⟨?_, fun α t => ?_⟩, ?_⟩
  · convert h_step_hyp_53542
  · cases α with
    | none =>
      have hsub : {o | convexMeasureDef_306 j c IsCombinatoricsGraphLtPred14 E₁ (none, t) o ≠ w.matrix_linear_exists_lem_470 P n (t • V₀ o)} ⊆
          ({o | E (none, t) o ≠ w.matrix_linear_exists_lem_470 P n (t • V none o)} ∪
            {o | E (some (.inr j), t) o ≠ w.matrix_linear_exists_lem_470 P n (t • V (some (.inr j)) o)}) ∪
            {o | V₀ o ≠ V none o + u * V (some (.inr j)) o} := by
        intro o ho
        simp only [Set.mem_ofPred_eq, Set.mem_union] at ho ⊢
        by_contra hc
        push Not at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        apply ho
        rw [h_exp_le_hyp_114 none t o, if_pos rfl, h1, h2, h3, smul_add, smul_mul', map_add, w.matrix_eq_lem_990 hP]
      calc card_abs_prod_le_lem (fun o => convexMeasureDef_306 j c IsCombinatoricsGraphLtPred14 E₁ (none, t) o ≠ w.matrix_linear_exists_lem_470 P n (t • (Option.elim none V₀ fun γ => V (some γ)) o))
          = card_abs_prod_le_lem (fun o => convexMeasureDef_306 j c IsCombinatoricsGraphLtPred14 E₁ (none, t) o ≠ w.matrix_linear_exists_lem_470 P n (t • V₀ o)) := rfl
        _ ≤ CoreArithmeticInjNs2.real (({o | E (none, t) o ≠ w.matrix_linear_exists_lem_470 P n (t • V none o)} ∪
            {o | E (some (.inr j), t) o ≠ w.matrix_linear_exists_lem_470 P n (t • V (some (.inr j)) o)}) ∪
            {o | V₀ o ≠ V none o + u * V (some (.inr j)) o}) := MeasureTheory.measureReal_mono hsub
        _ ≤ CoreArithmeticInjNs2.real ({o | E (none, t) o ≠ w.matrix_linear_exists_lem_470 P n (t • V none o)} ∪
            {o | E (some (.inr j), t) o ≠ w.matrix_linear_exists_lem_470 P n (t • V (some (.inr j)) o)}) +
            CoreArithmeticInjNs2.real {o | V₀ o ≠ V none o + u * V (some (.inr j)) o} := MeasureTheory.measureReal_union_le _ _
        _ ≤ (CoreArithmeticInjNs2.real {o | E (none, t) o ≠ w.matrix_linear_exists_lem_470 P n (t • V none o)} +
            CoreArithmeticInjNs2.real {o | E (some (.inr j), t) o ≠ w.matrix_linear_exists_lem_470 P n (t • V (some (.inr j)) o)}) +
            CoreArithmeticInjNs2.real {o | V₀ o ≠ V none o + u * V (some (.inr j)) o} := by
          gcongr; exact MeasureTheory.measureReal_union_le _ _
        _ ≤ (τ + τ) + τ₀ := by
          gcongr
          · exact hpr none t
          · exact hpr (some (.inr j)) t
          · exact h_step_hyp_2350
        _ ≤ τ' := by linarith
    | some γ =>
      have h1 : convexMeasureDef_306 j c IsCombinatoricsGraphLtPred14 E₁ (some γ, t) = E (some γ, t) := by
        funext o
        rw [h_exp_le_hyp_114 (some γ) t o]
        simp
      show card_abs_prod_le_lem (fun o => convexMeasureDef_306 j c IsCombinatoricsGraphLtPred14 E₁ (some γ, t) o ≠ w.matrix_linear_exists_lem_470 P n (t • V (some γ) o)) ≤ τ'
      rw [h1]
      exact (hpr (some γ) t).trans (by linarith)
  · rw [AnalyticZeroFree.CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_6 w.combinatoricsGraphDef_32 P h7 n b, AnalyticZeroFree.CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_6 w.combinatoricsGraphDef_32 P h7 n b, h_le_hyp_14146]

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1234
