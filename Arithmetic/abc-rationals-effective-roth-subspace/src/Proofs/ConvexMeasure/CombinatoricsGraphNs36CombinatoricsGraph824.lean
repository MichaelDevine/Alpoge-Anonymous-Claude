module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs36ChainCombinatoricsGraphNs422

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
open Flat (PolynomialRingsNs1990)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

private def combinatorics_graph_prop_lem_824 (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (s : ℝ) : ℝ := ⨆ e, if s ≤ ξ e then IsLogAbsExistsPred10 T (.inr e) else 0

theorem log_exp_exists_lem_4 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ IsLogAbsExistsPred10 T v := Real.log_natCast_nonneg _

private theorem convex_measure_le_lem_3606 (s : ℝ) : 0 ≤ combinatorics_graph_prop_lem_824 T ξ s :=
  Real.iSup_nonneg fun e => by split_ifs; exacts [log_exp_exists_lem_4 T _, le_rfl]

private theorem convex_measure_le_lem_3372 : Antitone (combinatorics_graph_prop_lem_824 T ξ) := fun s s' h =>
  ciSup_mono (Finite.bddAbove_range _) fun e => by
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h.trans h1) h2, log_exp_exists_lem_4 T _, le_rfl]

private theorem convex_measure_le_lem_2896 {s : ℝ} {e : E} (h : s ≤ ξ e) : IsLogAbsExistsPred10 T (.inr e) ≤ combinatorics_graph_prop_lem_824 T ξ s :=
  le_trans (ite_eq_left h).ge (le_ciSup (f := fun e => if s ≤ ξ e then IsLogAbsExistsPred10 T (.inr e) else 0)
    (Finite.bddAbove_range _) e)

private theorem integral_le_lem_74 {m : ℝ} {e : E} (h : m ≤ ξ e) :
    (∫ s in (0 : ℝ)..m, combinatorics_graph_prop_lem_824 T ξ s) + (ξ e - m) * IsLogAbsExistsPred10 T (.inr e) ≤ ∫ s in (0 : ℝ)..ξ e, combinatorics_graph_prop_lem_824 T ξ s := by
  have h1 := intervalIntegral.integral_mono_on h (intervalIntegrable_const (μ := MeasureTheory.volume))
    (convex_measure_le_lem_3372 (T := T) (ξ := ξ)).intervalIntegrable fun s hs => convex_measure_le_lem_2896 hs.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) (c := ξ e) convex_measure_le_lem_3372.intervalIntegrable
    convex_measure_le_lem_3372.intervalIntegrable]
  linarith

private theorem integral_le_lem_126 (hξ : ∀ e, ξ e ≤ Y) {m : ℝ} (h0 : 0 ≤ m) (hm : m ≤ Y) :
    (∫ s in (0 : ℝ)..m, combinatorics_graph_prop_lem_824 T ξ s) / 2 ≤ IsIntegralLePred8 T ξ := by
  have h1 : ∫ s in Set.Ioi (0 : ℝ), combinatorics_graph_prop_lem_824 T ξ s = ∫ s in (0 : ℝ)..Y, combinatorics_graph_prop_lem_824 T ξ s := by
    rw [intervalIntegral.integral_of_le (h0.trans hm)]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun s hs => ?_
    have hs' : Y < s := lt_of_not_ge fun h => hs.2 ⟨hs.1, h⟩
    simp [combinatorics_graph_prop_lem_824, fun e => ((hξ e).trans_lt hs').not_ge]
  have h2 : 0 ≤ ∫ s in m..Y, combinatorics_graph_prop_lem_824 T ξ s := intervalIntegral.integral_nonneg hm fun s _ => convex_measure_le_lem_3606 s
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) convex_measure_le_lem_3372.intervalIntegrable
    convex_measure_le_lem_3372.intervalIntegrable] at h1
  have h3 : IsIntegralLePred8 T ξ = (∫ s in Set.Ioi (0 : ℝ), combinatorics_graph_prop_lem_824 T ξ s) / 2 := rfl
  linarith

theorem abs_eq_lem_1046 {L : ℝ} (hL : 0 ≤ L) (m : ℝ) :
    PolynomialRingsNs1990 ![0, !₂[0, L], !₂[m, 0]] = (L + |m| + √(L ^ 2 + m ^ 2)) / 2 := by
  rw [integrable_abs_eq_lem_2]
  simp [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_of_nonneg hL, add_comm, add_left_comm,
    add_assoc]

private theorem convex_measure_mem_lem_178 {L m m' : ℝ} (h0 : 0 ≤ m) (h : m ≤ m') :
    (!₂[m, 0] : EuclideanPlaneR2) ∈ convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : EuclideanPlaneR2)]) := by
  have e : (!₂[m, 0] : EuclideanPlaneR2) = (m / m') • !₂[m', 0] := by
    have : m / m' * m' = m := div_mul_cancel_of_imp fun h' => le_antisymm (h' ▸ h) h0
    ext i
    fin_cases i <;> simp [this]
  rw [e]
  exact (convex_convexHull ℝ _).smul_mem_of_zero_mem (subset_convexHull ℝ _ (Set.mem_range_self (0 : Fin 3)))
    (subset_convexHull ℝ _ (Set.mem_range_self (2 : Fin 3)))
    ⟨div_nonneg h0 (h0.trans h), div_le_one_of_le₀ h (h0.trans h)⟩

private def IsAbsLePred8 (T : (∀ v, X v) → ℚ) (D : Finset E) : Bool ⊕ E → Setoid (CombinatoricsGraphNs422 T)
  | .inl false => convex_measure_eq_lem_6218 T (.inl false)
  | .inl true => ⊥
  | .inr e => if e ∈ D then convex_measure_eq_lem_6218 T (.inr e) else ⊤

private theorem convex_measure_le_lem_1522 (G : Flat) {L : ℝ} (hL : 0 ≤ L) :
    coreArithmeticDef_842 G (wittSubspaceDef_20 T) (absDef_522 ξ L) (IsAbsLePred8 T ∅) ≤ IsLogAbsExistsPred10 T (.inl false) * L := by
  let κ : Bool ⊕ E → Setoid (CombinatoricsGraphNs422 T) := fun v => if v = .inl true then ⊥ else ⊤
  have h0 := core_arithmetic_le_lem_2520 G (wittSubspaceDef_20 T) (absDef_522 ξ L) (κ := κ) (.inl true) fun p hp => ite_eq_right hp
  have tell := combinatorics_graph_le_lem_1806 G (wittSubspaceDef_20 T) (absDef_522 ξ L) (κ := κ) (σ := convex_measure_eq_lem_6218 T (.inl false))
    (singleton_nonempty (.inl true)) (by simp [κ]) {.inl false}
  have core_arithmetic_eq_lem_13762 := core_arithmetic_le_lem_5846 G (wittSubspaceDef_20 T) (absDef_522 ξ L) (κ := combinatorics_graph_le_lem_2692 κ {.inl false} (convex_measure_eq_lem_6218 T (.inl false)))
    (κ' := IsAbsLePred8 T ∅) (by rintro ((_ | _) | e) <;> simp [combinatorics_graph_le_lem_2692, κ, IsAbsLePred8])
  have h1 : convex_measure_eq_lem_7024 (absDef_522 ξ L) ({.inl false} ∪ {.inl true}) ≤ PolynomialRingsNs1990 ![0, !₂[0, L], !₂[0, 0]] :=
    core_arithmetic_le_lem_3580 fun p hp => subset_convexHull ℝ _ <| by
      rcases mem_union.1 hp with hp | hp <;> rw [mem_singleton.1 hp]
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have h2 : 0 ≤ convex_measure_eq_lem_7024 (absDef_522 ξ L) {.inl true} := core_arithmetic_le_lem_4262 _ _ ▸ convex_measure_le_lem_3032 _
  rw [abs_eq_lem_1046 hL, abs_zero, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq hL] at h1
  rw [← card_eq_lem_630] at tell
  nlinarith [log_exp_exists_lem_4 T (.inl false)]

private theorem convex_measure_le_lem_4280 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L) (D : Finset E) (e : E)
    {u : Bool ⊕ E} {m : ℝ} (hu : absDef_522 ξ L u = !₂[m, 0]) (h0 : 0 ≤ m) (hm : m ≤ ξ e)
    (h_step_hyp_2540 : IsAbsLePred8 T D u ≤ convex_measure_eq_lem_6218 T (.inr e)) :
    coreArithmeticDef_842 G (wittSubspaceDef_20 T) (absDef_522 ξ L) (IsAbsLePred8 T (insert e D)) ≤ coreArithmeticDef_842 G (wittSubspaceDef_20 T) (absDef_522 ξ L) (IsAbsLePred8 T D) +
      ((ξ e - m) + (√(L ^ 2 + ξ e ^ 2) - √(L ^ 2 + m ^ 2))) / 2 * IsLogAbsExistsPred10 T (.inr e) := by
  have tell := combinatorics_graph_le_lem_1806 G (wittSubspaceDef_20 T) (absDef_522 ξ L) (κ := IsAbsLePred8 T D) (σ := convex_measure_eq_lem_6218 T (.inr e))
    (S := {.inl false, .inl true, u}) (insert_nonempty ..) (fun p hp => by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      exacts [combinatorics_graph_le_lem_2330 h e, bot_le, h_step_hyp_2540]) {.inr e}
  have core_arithmetic_eq_lem_13762 := core_arithmetic_le_lem_5846 G (wittSubspaceDef_20 T) (absDef_522 ξ L) (κ := combinatorics_graph_le_lem_2692 (IsAbsLePred8 T D) {.inr e} (convex_measure_eq_lem_6218 T (.inr e)))
    (κ' := IsAbsLePred8 T (insert e D)) <| by
      rintro ((_ | _) | e')
      · simp [combinatorics_graph_le_lem_2692, IsAbsLePred8]
      · simp [combinatorics_graph_le_lem_2692, IsAbsLePred8]
      · by_cases he : e' = e <;> simp [combinatorics_graph_le_lem_2692, IsAbsLePred8, he]
  have h1 : convex_measure_eq_lem_7024 (absDef_522 ξ L) ({.inr e} ∪ {.inl false, .inl true, u}) ≤ PolynomialRingsNs1990 ![0, !₂[0, L], !₂[ξ e, 0]] :=
    core_arithmetic_le_lem_3580 fun p hp => by
      simp only [mem_union, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [subset_convexHull ℝ _ ⟨2, rfl⟩, subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩,
        hu ▸ convex_measure_mem_lem_178 h0 hm]
  have h2 : PolynomialRingsNs1990 ![0, !₂[0, L], !₂[m, 0]] ≤ convex_measure_eq_lem_7024 (absDef_522 ξ L) {.inl false, .inl true, u} :=
    core_arithmetic_le_lem_3902 fun i => by
      fin_cases i
      exacts [⟨.inl false, by simp, rfl⟩, ⟨.inl true, by simp, rfl⟩, ⟨u, by simp, hu⟩]
  rw [abs_eq_lem_1046 hL, abs_of_nonneg (h0.trans hm)] at h1
  rw [abs_eq_lem_1046 hL, abs_of_nonneg h0] at h2
  rw [← card_eq_lem_630] at tell
  nlinarith [log_exp_exists_lem_4 T (.inr e)]

theorem convex_measure_exists_lem_70 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (e : E) : IsLogAbsExistsPred10 T (.inr e) ≤ IsLogAbsExistsPred10 T (.inl false) := by
  rw [card_eq_lem_630, card_eq_lem_630]
  exact card_le_lem_1082 (combinatorics_graph_le_lem_2330 h e)

private theorem integral_exists_lem_2 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L) (D : Finset E) :
    ∃ (u : Bool ⊕ E) (m : ℝ), absDef_522 ξ L u = !₂[m, 0] ∧ 0 ≤ m ∧ m ≤ Y ∧
      (∀ e, (∀ e' ∈ D, ξ e' ≤ ξ e) → m ≤ ξ e ∧ IsAbsLePred8 T D u ≤ convex_measure_eq_lem_6218 T (.inr e)) ∧
      coreArithmeticDef_842 G (wittSubspaceDef_20 T) (absDef_522 ξ L) (IsAbsLePred8 T D) ≤
        IsLogAbsExistsPred10 T (.inl false) * (L + √(L ^ 2 + m ^ 2)) / 2 + (∫ s in (0 : ℝ)..m, combinatorics_graph_prop_lem_824 T ξ s) / 2 := by
  induction D using Finset.induction_on_max_value ξ with
  | empty =>
    refine ⟨.inl false, 0, by ext i; fin_cases i <;> rfl, le_rfl, h.artin_galois_le_lem_2418,
      fun e _ => ⟨(h.range e).1, combinatorics_graph_le_lem_2330 h e⟩, ?_⟩
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hL, intervalIntegral.integral_same]
    linarith [convex_measure_le_lem_1522 (T := T) (ξ := ξ) G hL]
  | insert e D _ hmax ih =>
    obtain ⟨u, m, hu, h0, -, hnext, ih⟩ := ih
    obtain ⟨hm, h_step_hyp_2540⟩ := hnext e hmax
    refine ⟨.inr e, ξ e, rfl, (h.range e).1, (h.range e).2, fun e' matrix_linear_eq_zero_lem_1192 => ?_, ?_⟩
    · have hee' := matrix_linear_eq_zero_lem_1192 e (mem_insert_self ..)
      exact ⟨hee', by simpa [IsAbsLePred8] using combinatorics_graph_le_lem_920 h hee'⟩
    · have hs : √(L ^ 2 + m ^ 2) ≤ √(L ^ 2 + ξ e ^ 2) := by gcongr
      nlinarith [convex_measure_le_lem_4280 h G hL D e hu h0 hm h_step_hyp_2540, integral_le_lem_74 (T := T) hm,
        mul_le_mul_of_nonneg_left (convex_measure_exists_lem_70 h e) (sub_nonneg.2 hs)]

theorem convex_measure_le_lem_1910 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 < L) :
    G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ L)) ≤
      L * IsLogAbsExistsPred10 T (.inl false) + IsIntegralLePred8 T ξ + IsLogAbsExistsPred10 T (.inl false) * Y ^ 2 / (4 * L) := by
  obtain ⟨u, m, -, h0, hY, -, hle⟩ := integral_exists_lem_2 h G hL.le univ
  have core_arithmetic_eq_lem_13762 := core_arithmetic_le_lem_5846 G (wittSubspaceDef_20 T) (absDef_522 ξ L) (κ := IsAbsLePred8 T univ) (κ' := convex_measure_eq_lem_6218 T)
    (by rintro ((_ | _) | e) <;> simp [IsAbsLePred8])
  have hs : √(L ^ 2 + m ^ 2) ≤ L + Y ^ 2 / (2 * L) := (convex_measure_le_lem_810 hL).2.trans (by gcongr)
  have hmul := mul_le_mul_of_nonneg_left hs (log_exp_exists_lem_4 T (.inl false))
  have e : IsLogAbsExistsPred10 T (.inl false) * Y ^ 2 / (4 * L) = IsLogAbsExistsPred10 T (.inl false) * (Y ^ 2 / (2 * L)) / 2 := by ring
  rw [combinatorics_graph_eq_lem_5184, e]
  linarith [integral_le_lem_126 (T := T) (fun e => (h.range e).2) h0 hY]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
