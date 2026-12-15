import Proofs.CombinatoricsGraph.LevelSevenCombinatoricsGraphLePart3

namespace Arithmetic2.LevelSeven
open Arithmetic2.CoreArithmeticNs2070 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem convex_measure_eq_of_prime_lem_54 {w : Valuation F Γ} {a b : F} (h : w (a + b) < w a) : w b = w a := by
  rw [← w.map_neg a] at h ⊢; exact w.map_eq_of_sub_lt (by rwa [sub_neg_eq_add, add_comm])

theorem CoreArithmeticOneNs.card_prod_ne_zero_lem {u : Fin 4 → F} (s : CoreArithmeticOneNs D u) : u 0 + u 1 + u 2 + u 3 = 0 := by
  simpa [Fin.sum_univ_four] using s.eq

theorem combinatorics_graph_lt_lem_792 {u : Fin 4 → F} (s : CoreArithmeticOneNs D u) {w : Valuation F Γ} (h : w (u 0 + u 1) < norm_le_lem w u) :
    (w (u 0) = norm_le_lem w u ∧ w (u 1) = norm_le_lem w u) ∨
      (w (u 0) < norm_le_lem w u ∧ w (u 1) < norm_le_lem w u ∧ w (u 2) = norm_le_lem w u ∧ w (u 3) = norm_le_lem w u) := by
  obtain ⟨n, hn⟩ := core_arithmetic_exists_lem_818 w u
  have le := fun i => (core_arithmetic_iff_lem_402.1 hn i).trans_eq hn
  by_cases a : w (u 0) = norm_le_lem w u
  · exact .inl ⟨a, (convex_measure_eq_of_prime_lem_54 (a ▸ h)).trans a⟩
  by_cases b : w (u 1) = norm_le_lem w u
  · exact absurd ((convex_measure_eq_of_prime_lem_54 (by rwa [add_comm, b])).trans b) a
  rw [show u 0 + u 1 = -(u 2 + u 3) by linear_combination s.card_prod_ne_zero_lem, w.map_neg] at h
  refine .inr ⟨(le 0).lt_of_ne a, (le 1).lt_of_ne b, ?_⟩
  fin_cases n
  · exact absurd hn a
  · exact absurd hn b
  · exact ⟨hn, (convex_measure_eq_of_prime_lem_54 (h.trans_eq hn.symm)).trans hn⟩
  · exact ⟨(convex_measure_eq_of_prime_lem_54 (by rw [add_comm]; exact h.trans_eq hn.symm)).trans hn, hn⟩

def CoreArithmeticNs2670 (w : Valuation F Γ) (v : Fin 4 → F) : Prop := w (v 0) < w (v 3) ∧ w (v 1) < w (v 3)
theorem CoreArithmeticNs2670.tensor_liouville_prop_lem_2 {v : Fin 4 → F} (s : CoreArithmeticOneNs D v) {w : Valuation F Γ} (h : CoreArithmeticNs2670 w v) :
    w (v 2) = w (v 3) ∧ w (v 3) = norm_le_lem w v := by
  have e : w (v 2) = w (v 3) := convex_measure_eq_of_prime_lem_54 (by
    rw [show v 3 + v 2 = -(v 0 + v 1) by linear_combination s.card_prod_ne_zero_lem, w.map_neg]; exact w.map_add_lt h.1 h.2)
  refine ⟨e, core_arithmetic_iff_lem_402.2 fun j => ?_⟩
  fin_cases j
  exacts [h.1.le, h.2.le, e.le, le_rfl]

theorem combinatorics_graph_eq_lem_1468 [IsAlgClosed K] [CharZero K] (hA : IsCombinatoricsGraphLtPred28) (hB : IsCombinatoricsGraphLtPred30) (hC : IsCombinatoricsGraphLtPred32) (hD : IsCombinatoricsGraphLtPred4) (hL : Loc)
    {v : Fin 4 → F} (s : CoreArithmeticOneNs D v) {w : Valuation F Γ} {δ q : F → F} (h2 : w 2 < 1) (ap : ConvexMeasureNs14 2 w δ)
    (fr : CombinatoricsGraphStruct30 w δ q) (r : ∀ k, IsIdealSumIdealFrequentlyPred D w δ q v k ↔ k = 0 ∨ k = 1) :
    (CoreArithmeticNs2670 w v → (w (linearRecurrenceDef D v 0 1 3) * w (linearRecurrenceDef D v 1 3 3)) ^ 7 = PolynomialRingsNs1248 D w δ v ∧ w (linearRecurrenceDef D v 0 3 3) = w (linearRecurrenceDef D v 1 3 3)) ∧
    (¬ CoreArithmeticNs2670 w v → w (v 0) = norm_le_lem w v ∧ w (v 1) = norm_le_lem w v ∧
      (w (v 2) = norm_le_lem w v → w (v 3) = norm_le_lem w v → w (artinGaloisDef_26 D (v 0 / v 1)) < w (artinGaloisDef_26 D (v 0 / v 3)))) := by
  have IsMatrixSumEqPred2 := hL.2.1 K F D v s w δ q h2 ap fr
  refine ⟨fun o => ?_, fun o => ?_⟩
  · have convexMeasureDef_106 := (o.tensor_liouville_prop_lem_2 s).2
    have a := hA hL K F D v s w δ q h2 ap fr (convexMeasureDef_106 ▸ o.1) (convexMeasureDef_106 ▸ o.2) ((r 0).2 (.inl rfl))
    have b := hA hL K F D _ (s.combinatoricsGraphDef_24 (Equiv.swap 0 1)) w δ q h2 ap fr (by rw [combinatorics_graph_eq_lem_5604, ← convexMeasureDef_106]; exact o.2)
      (by rw [combinatorics_graph_eq_lem_5604, ← convexMeasureDef_106]; exact o.1) ((combinatorics_graph_iff_lem_116 _ (IsMatrixSumEqPred2.2.1 _) 0).2 ((r _).2 (by decide)))
    rw [combinatorics_graph_eq_lem_1326, combinatorics_graph_eq_lem_1326, IsMatrixSumEqPred2.2.1, ← a] at b
    change (pp D w v 1 0 * pp D w v 0 3) ^ 7 = _ at b
    rw [core_arithmetic_eq_lem_15674 w s.ne 1 0] at b
    simp only [core_arithmetic_eq_lem_14130 convexMeasureDef_106] at a b
    exact ⟨a, mul_left_cancel₀ (fun z => IsMatrixSumEqPred2.1 (by rw [← a, z]; simp)) ((pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 b)⟩
  have kill : ∀ a b c d : Fin 4, (∃ τ : Equiv.Perm (Fin 4), τ 0 = a ∧ τ 1 = b ∧ τ 2 = c ∧ τ 3 = d) →
      max (pp D w v a b) (pp D w v c d) < tensor_liouville_eq_lem D w v → (w (v a) = norm_le_lem w v → a = 0 ∨ a = 1 → b = 0 ∨ b = 1) ∧
        (w (v a) = norm_le_lem w v ∨ w (v c) = norm_le_lem w v ∧ w (v d) = norm_le_lem w v) := by
    rintro a b c d ⟨τ, rfl, rfl, rfl, rfl⟩ z
    have z' : polynomial_rings_eq_lem_2 D w (v ∘ τ) < tensor_liouville_eq_lem D w (v ∘ τ) := by rwa [core_arithmetic_eq_lem_16528, polynomial_rings_eq_lem_2, combinatorics_graph_eq_lem_1326, combinatorics_graph_eq_lem_1326]
    have p := combinatorics_graph_lt_lem_792 (s.combinatoricsGraphDef_24 τ) (hD K F D _ (s.combinatoricsGraphDef_24 τ) w z').1
    rw [combinatorics_graph_eq_lem_5604] at p
    exact ⟨fun n c => (r _).1 ((combinatorics_graph_iff_lem_116 τ (IsMatrixSumEqPred2.2.1 τ) 1).1 (hB hL K F D _ (s.combinatoricsGraphDef_24 τ) w δ q h2 ap fr z'
      (by rwa [combinatorics_graph_eq_lem_5604]) ((combinatorics_graph_iff_lem_116 τ (IsMatrixSumEqPred2.2.1 τ) 0).2 ((r _).2 c)))), p.imp (·.1) (·.2.2)⟩
  by_cases z : IsCombinatoricsGraphExistsPred20 D w v
  swap
  · exact hC hL K F D v s w δ q h2 ap fr z ((r 0).2 (.inl rfl)) ((r 1).2 (.inr rfl)) (by rw [r]; decide)
      (by rw [r]; decide)
  obtain ⟨i, z⟩ := z
  rw [coreArithmeticDef_2112, polynomial_rings_eq_lem_2, combinatorics_graph_eq_lem_1326, combinatorics_graph_eq_lem_1326] at z
  fin_cases i
  · obtain ⟨d1, d2⟩ := hD K F D v s w z
    rcases combinatorics_graph_lt_lem_792 s d1 with p | p
    · exact ⟨p.1, p.2, fun a b => d2 fun i => by fin_cases i; exacts [p.1, p.2, a, b]⟩
    · exact absurd ⟨p.2.2.2 ▸ p.1, p.2.2.2 ▸ p.2.1⟩ o
  · obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500 | linear_recurrence_eq_lem_500⟩ := kill 0 2 1 3 (by decide) z
    · exact absurd (linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 (.inl rfl)) (by decide)
    · exact absurd ((kill 1 3 0 2 (by decide) (by rw [max_comm]; exact z)).1 linear_recurrence_eq_lem_500.1 (.inr rfl)) (by decide)
  · obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500 | linear_recurrence_eq_lem_500⟩ := kill 0 3 2 1 (by decide) z
    · exact absurd (linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 (.inl rfl)) (by decide)
    · exact absurd ((kill 1 2 0 3 (by decide) (by rw [max_comm, core_arithmetic_eq_lem_15674 w s.ne 1 2]; exact z)).1 linear_recurrence_eq_lem_500.2 (.inr rfl))
        (by decide)

theorem CoreArithmeticNs212.val_eq_lem_290 (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) (c : K) : S.w d (algebraMap K F c) = S.polynomial_rings_lt_lem_158 (algebraMap K F c) := by
  rcases eq_or_ne (algebraMap K F c) 0 with z | n
  · simp [z]
  exact combinatorics_graph_iff_lem_46 (by simpa using n) (by simpa using n) (S.size _ _) (by rw [S.const, S.prop_fld_810])

theorem ArtinGaloisNs2444 [CharZero K] (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {η e : F} (he : ∀ d, S.w d e = 1) (h1 : S.w d η < 1)
    (h2 : ¬ S.polynomial_rings_lt_lem_158 η < 1) : S.polynomial_rings_lt_lem_158 η = 1 ∧ S.w d (1 - η) = 1 ∧ S.w d η ^ 2 ≤ S.w d (1 - e * (1 - η) ^ 6) ∧
      S.w d (1 - e * (1 - η) ^ 6) ≤ 1 := by
  have p1 := (S.w d).map_one_sub_of_lt h1
  have e0 : S.polynomial_rings_lt_lem_158 η = 1 := le_antisymm (by simpa using CoreArithmeticNs212.core_arithmetic_iff_lem_812 S d (h := 1) (by simpa using h1.le)) (not_lt.1 h2)
  refine ⟨e0, p1, ?_, (S.w d).map_sub_le (by simp) (by simp [he, p1])⟩
  obtain ⟨c, hc⟩ := S.regular e fun d => (he d).le
  have matrix_linear_le_lem_2338 : ∀ g, S.polynomial_rings_lt_lem_158 g < 1 → S.w d g < S.w d η ^ 2 := fun g hg => by
    rw [← map_pow]; exact CoreArithmeticNs212.combinatorics_graph_lt_lem_84 S d (by simpa [e0] using hg)
  have s1 : S.w d η ^ 2 < 1 := pow_lt_one₀ zero_le' h1 (by norm_num)
  have c1 : S.w d (algebraMap K F c) = 1 := by
    rw [← he d]; exact (S.w d).map_eq_of_sub_lt (by rw [he, Valuation.map_sub_swap]; exact (matrix_linear_le_lem_2338 _ hc).trans s1)
  have a2 : S.w d (η - 2) = S.w d η := (S.w d).map_eq_of_sub_lt (by
    simpa using CoreArithmeticNs212.combinatorics_graph_lt_lem_84 S d (g := 2) (h := η) (e0 ▸ (combinatorics_graph_lt_lem_788 S).1))
  have witt_subspace_eq_lem_336 : S.w d (1 + (1 - η) ^ 2 * (η * (η - 2) + 2)) = 1 := (S.w d).map_one_add_of_lt (by
    rw [map_mul, map_pow, p1, one_pow, one_mul]
    exact (S.w d).map_add_lt (by rw [map_mul, a2, ← sq]; exact s1) ((combinatorics_graph_lt_lem_788 S).2 d))
  set M := algebraMap K F c * (η * (η - 2) * (1 + (1 - η) ^ 2 * (η * (η - 2) + 2)))
  have m : S.w d M = S.w d η ^ 2 := by simp only [M, map_mul, c1, a2, witt_subspace_eq_lem_336, one_mul, mul_one]; rw [sq]
  have t : S.w d ((e - algebraMap K F c) * (1 - η) ^ 6) < S.w d η ^ 2 := by simpa [p1] using matrix_linear_le_lem_2338 _ hc
  have eq : 1 - e * (1 - η) ^ 6 = algebraMap K F (1 - c) - M - (e - algebraMap K F c) * (1 - η) ^ 6 := by
    simp only [M, map_sub, map_one]; ring
  by_cases k : S.polynomial_rings_lt_lem_158 (algebraMap K F (1 - c)) < 1
  · refine (m.symm.trans (((S.w d).map_neg M).symm.trans ((S.w d).map_eq_of_sub_lt ?_).symm)).le
    rw [Valuation.map_neg, m]
    convert (S.w d).map_sub_lt (matrix_linear_le_lem_2338 _ k) t using 2
    rw [eq]; ring
  · have linear_recurrence_eq_lem_486 : 1 ≤ S.w d (algebraMap K F (1 - c)) := CoreArithmeticNs212.val_eq_lem_290 S d _ ▸ not_lt.1 k
    refine (s1.le.trans linear_recurrence_eq_lem_486).trans ((S.w d).map_eq_of_sub_lt ?_).ge
    refine lt_of_lt_of_le ?_ linear_recurrence_eq_lem_486
    rw [Valuation.map_sub_swap]
    convert (S.w d).map_add_lt (m ▸ s1) (t.trans s1) using 2
    rw [eq]; ring

end Arithmetic2.LevelSeven
