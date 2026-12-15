module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs36ChainCombinatoricsGraphNs422Part2

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
open Flat (PolynomialRingsNs1990)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

private def combinatorics_graph_prop_lem_824 (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (s : ℝ) : ℝ :=
  ⨆ e, if s ≤ ξ e then IsLogAbsExistsPred10 T (.inr e) else 0

theorem log_exp_exists_lem_4 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ IsLogAbsExistsPred10 T v :=
  Real.log_natCast_nonneg _

private theorem convex_measure_le_lem_3606 (s : ℝ) : 0 ≤ combinatorics_graph_prop_lem_824 T ξ s :=
  Real.iSup_nonneg fun _ => ite_nonneg (log_exp_exists_lem_4 _ _) le_rfl

private theorem convex_measure_le_lem_3372 : Antitone (combinatorics_graph_prop_lem_824 T ξ) := fun s s' h =>
  ciSup_mono (Set.finite_range _).bddAbove fun e => by
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h.trans h1) h2, log_exp_exists_lem_4 _ _, le_rfl]

private theorem convex_measure_le_lem_2896 {s : ℝ} {e : E} (h : s ≤ ξ e) : IsLogAbsExistsPred10 T (.inr e) ≤ combinatorics_graph_prop_lem_824 T ξ s :=
  le_ciSup_of_le (Set.finite_range _).bddAbove e (if_pos h).ge

private theorem integrable_integral_le_lem (a b : ℝ) : IntervalIntegrable (combinatorics_graph_prop_lem_824 T ξ) MeasureTheory.volume a b :=
  convex_measure_le_lem_3372.intervalIntegrable

private theorem integral_le_lem_74 {m : ℝ} {e : E} (h : m ≤ ξ e) :
    (∫ s in (0 : ℝ)..m, combinatorics_graph_prop_lem_824 T ξ s) + (ξ e - m) * IsLogAbsExistsPred10 T (.inr e) ≤
      ∫ s in (0 : ℝ)..ξ e, combinatorics_graph_prop_lem_824 T ξ s := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrable_integral_le_lem 0 m) (integrable_integral_le_lem m (ξ e))]
  gcongr
  simpa using intervalIntegral.integral_mono_on h intervalIntegrable_const (integrable_integral_le_lem m _)
    fun s hs => convex_measure_le_lem_2896 (T := T) hs.2

private theorem integral_le_lem_126 (hξ : ∀ e, ξ e ≤ Y) {m : ℝ} (h0 : 0 ≤ m) (hm : m ≤ Y) :
    (∫ s in (0 : ℝ)..m, combinatorics_graph_prop_lem_824 T ξ s) / 2 ≤ IsIntegralLePred8 T ξ := by
  have hY : ∫ s in Set.Ioi (0 : ℝ), combinatorics_graph_prop_lem_824 T ξ s = ∫ s in (0 : ℝ)..Y, combinatorics_graph_prop_lem_824 T ξ s := by
    rw [intervalIntegral.integral_of_le (h0.trans hm)]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Set.Ioc_subset_Ioi_self fun s hs => ?_
    have hs' : Y < s := lt_of_not_ge fun h => hs.2 ⟨hs.1, h⟩
    exact (congrArg iSup (funext fun e => if_neg (not_le.2 ((hξ e).trans_lt hs')))).trans
      Real.iSup_const_zero
  show _ ≤ (∫ s in Set.Ioi (0 : ℝ), combinatorics_graph_prop_lem_824 T ξ s) / 2
  rw [hY, ← intervalIntegral.integral_add_adjacent_intervals (integrable_integral_le_lem 0 m) (integrable_integral_le_lem m Y)]
  linarith [intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hm fun s _ =>
    convex_measure_le_lem_3606 (T := T) (ξ := ξ) s]

theorem abs_eq_lem_1046 {L : ℝ} (hL : 0 ≤ L) (m : ℝ) :
    PolynomialRingsNs1990 ![0, !₂[0, L], !₂[m, 0]] = (L + |m| + √(L ^ 2 + m ^ 2)) / 2 := by
  rw [integrable_abs_eq_lem_2]
  simp [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq, Real.sqrt_sq hL, Real.sqrt_sq_eq_abs,
    add_comm]
  ring

private theorem convex_measure_mem_lem_178 {L m m' : ℝ} (h0 : 0 ≤ m) (h : m ≤ m') :
    (!₂[m, 0] : EuclideanPlaneR2) ∈ convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : EuclideanPlaneR2)]) := by
  convert (convex_convexHull ℝ _).smul_mem_of_zero_mem
    (subset_convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : EuclideanPlaneR2)]) ⟨0, rfl⟩)
    (subset_convexHull ℝ _ ⟨2, rfl⟩) (t := m / m')
    ⟨div_nonneg h0 (h0.trans h), div_le_one_of_le₀ h (h0.trans h)⟩ using 1
  ext i; fin_cases i <;>
    simp [div_mul_cancel_of_imp fun h' : m' = 0 => le_antisymm (h.trans h'.le) h0]

private def IsAbsLePred8 (T : (∀ v, X v) → ℚ) (D : Finset E) : Bool ⊕ E → Setoid (CombinatoricsGraphNs422 T)
  | .inl false => convex_measure_eq_lem_6218 T (.inl false)
  | .inl true => ⊥
  | .inr e => if e ∈ D then convex_measure_eq_lem_6218 T (.inr e) else ⊤

private theorem convex_measure_le_lem_1522 (G : Flat) {L : ℝ} (hL : 0 ≤ L) :
    coreArithmeticDef_842 G (wittSubspaceDef_20 T) (absDef_522 ξ L) (IsAbsLePred8 T ∅) ≤ IsLogAbsExistsPred10 T (.inl false) * L := by
  set y := absDef_522 ξ L
  let κ : Bool ⊕ E → Setoid (CombinatoricsGraphNs422 T) := fun p => if p = .inl true then ⊥ else ⊤
  have ht := combinatorics_graph_le_lem_1806 G (wittSubspaceDef_20 T) y (S := {.inl true}) (κ := κ) (σ := convex_measure_eq_lem_6218 T (.inl false))
    (singleton_nonempty _) (fun u hu => by simp [mem_singleton.1 hu, κ]) {.inl false}
  have core_arithmetic_eq_lem_15176 : convex_measure_eq_lem_7024 y ({.inl false} ∪ {.inl true}) ≤ L := by
    refine (core_arithmetic_le_lem_3580 (y' := ![0, !₂[0, L], !₂[0, 0]]) fun p hp => ?_).trans
      (by rw [abs_eq_lem_1046 hL]; simp [Real.sqrt_sq hL])
    simp only [mem_union, mem_singleton] at hp
    rcases hp with rfl | rfl
    exacts [subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩]
  rw [show convex_measure_eq_lem_7024 y {.inl true} = 0 by simp [convex_measure_eq_lem_7024, convex_measure_eq_zero_lem_936], sub_zero, ← card_eq_lem_630] at ht
  refine (core_arithmetic_le_lem_5846 G _ y fun p => ?_).trans (ht.trans ?_)
  · rcases p with (_ | _) | e <;> simp [combinatorics_graph_le_lem_2692, IsAbsLePred8, κ]
  · linarith [core_arithmetic_le_lem_2520 G (wittSubspaceDef_20 T) y (κ := κ) (.inl true) fun p hp => if_neg hp,
      mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_15176 (log_exp_exists_lem_4 T (.inl false))]

private theorem convex_measure_le_lem_4280 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L)
    (D : Finset E) (e : E)
    {u : Bool ⊕ E} {m : ℝ} (hu : absDef_522 ξ L u = !₂[m, 0]) (h0 : 0 ≤ m) (hm : m ≤ ξ e)
    (h_step_hyp_2540 : IsAbsLePred8 T D u ≤ convex_measure_eq_lem_6218 T (.inr e)) :
    coreArithmeticDef_842 G (wittSubspaceDef_20 T) (absDef_522 ξ L) (IsAbsLePred8 T (insert e D)) ≤
      coreArithmeticDef_842 G (wittSubspaceDef_20 T) (absDef_522 ξ L) (IsAbsLePred8 T D) +
      ((ξ e - m) + (√(L ^ 2 + ξ e ^ 2) - √(L ^ 2 + m ^ 2))) / 2 * IsLogAbsExistsPred10 T (.inr e) := by
  set y := absDef_522 ξ L
  set S : Finset (Bool ⊕ E) := {.inl false, .inl true, u}
  have ht := combinatorics_graph_le_lem_1806 G (wittSubspaceDef_20 T) y (S := S) (κ := IsAbsLePred8 T D) (σ := convex_measure_eq_lem_6218 T (.inr e))
    (insert_nonempty _ _) (fun v core_arithmetic_eq_lem_15176 => by
      simp only [S, mem_insert, mem_singleton] at core_arithmetic_eq_lem_15176
      rcases core_arithmetic_eq_lem_15176 with rfl | rfl | rfl
      exacts [combinatorics_graph_le_lem_2330 h e, bot_le, h_step_hyp_2540]) {.inr e}
  have h1 : PolynomialRingsNs1990 ![0, !₂[0, L], !₂[m, 0]] ≤ convex_measure_eq_lem_7024 y S := core_arithmetic_le_lem_3902 fun i => by
    fin_cases i
    exacts [⟨.inl false, by simp [S], rfl⟩, ⟨.inl true, by simp [S], rfl⟩, ⟨u, by simp [S], hu⟩]
  have h2 : convex_measure_eq_lem_7024 y ({.inr e} ∪ S) ≤ PolynomialRingsNs1990 ![0, !₂[0, L], !₂[ξ e, 0]] := core_arithmetic_le_lem_3580 fun p hp => by
    simp only [S, mem_union, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [subset_convexHull ℝ _ ⟨2, rfl⟩, subset_convexHull ℝ _ ⟨0, rfl⟩,
      subset_convexHull ℝ _ ⟨1, rfl⟩, hu ▸ convex_measure_mem_lem_178 h0 hm]
  rw [abs_eq_lem_1046 hL, abs_of_nonneg h0] at h1
  rw [abs_eq_lem_1046 hL, abs_of_nonneg (h0.trans hm)] at h2
  rw [← card_eq_lem_630] at ht
  refine (core_arithmetic_le_lem_5846 G _ y fun p => ?_).trans (ht.trans ?_)
  · rcases p with (_ | _) | e' <;> simp [combinatorics_graph_le_lem_2692, IsAbsLePred8] <;> split_ifs <;> simp_all
  · nlinarith [log_exp_exists_lem_4 T (.inr e)]

private theorem integral_exists_lem_2 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L)
    (D : Finset E) :
    ∃ (u : Bool ⊕ E) (m : ℝ), absDef_522 ξ L u = !₂[m, 0] ∧ 0 ≤ m ∧ m ≤ Y ∧
      (∀ e, (∀ e' ∈ D, ξ e' ≤ ξ e) → m ≤ ξ e ∧ IsAbsLePred8 T D u ≤ convex_measure_eq_lem_6218 T (.inr e)) ∧
      coreArithmeticDef_842 G (wittSubspaceDef_20 T) (absDef_522 ξ L) (IsAbsLePred8 T D) ≤
        IsLogAbsExistsPred10 T (.inl false) * (L + √(L ^ 2 + m ^ 2)) / 2 +
          (∫ s in (0 : ℝ)..m, combinatorics_graph_prop_lem_824 T ξ s) / 2 := by
  induction D using Finset.induction_on_max_value ξ with
  | empty =>
    refine ⟨.inl false, 0, ?_, le_rfl, h.artin_galois_le_lem_2418, fun e _ => ⟨(h.range e).1, combinatorics_graph_le_lem_2330 h e⟩, ?_⟩
    · ext i; fin_cases i <;> simp [absDef_522]
    · have := convex_measure_le_lem_1522 (T := T) (ξ := ξ) G hL
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hL,
        intervalIntegral.integral_same]
      linarith
  | insert a s _ hmax ih =>
    obtain ⟨u, m, hu, h0, -, core_arithmetic_eq_lem_7230, hs⟩ := ih
    obtain ⟨matrix_linear_mem_lem_2736, hk⟩ := core_arithmetic_eq_lem_7230 a hmax
    refine ⟨.inr a, ξ a, rfl, (h.range a).1, (h.range a).2,
      fun e he => ⟨he a (mem_insert_self a s), ?_⟩, ?_⟩
    · simpa [IsAbsLePred8] using combinatorics_graph_le_lem_920 h (he a (mem_insert_self a s))
    · have h_mem_hyp_2722 := convex_measure_le_lem_4280 h G hL s a hu h0 matrix_linear_mem_lem_2736 hk
      have hint := integral_le_lem_74 (T := T) matrix_linear_mem_lem_2736
      have hla : IsLogAbsExistsPred10 T (.inr a) ≤ IsLogAbsExistsPred10 T (.inl false) := by
        rw [card_eq_lem_630, card_eq_lem_630]; exact card_le_lem_1082 (combinatorics_graph_le_lem_2330 h a)
      have hsq : √(L ^ 2 + m ^ 2) ≤ √(L ^ 2 + ξ a ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      linarith [mul_le_mul_of_nonneg_left hla (sub_nonneg.2 hsq)]

theorem convex_measure_le_lem_1910 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 < L) :
    G.val (core_arithmetic_eq_lem_4396 T (absDef_522 ξ L)) ≤
      L * IsLogAbsExistsPred10 T (.inl false) + IsIntegralLePred8 T ξ + IsLogAbsExistsPred10 T (.inl false) * Y ^ 2 / (4 * L) := by
  obtain ⟨u, m, -, h0, hm, -, hs⟩ := integral_exists_lem_2 h G hL.le univ
  have hq : √(L ^ 2 + m ^ 2) ≤ L + Y ^ 2 / (2 * L) :=
    (convex_measure_le_lem_810 hL).2.trans (by gcongr <;> assumption)
  have e : IsLogAbsExistsPred10 T (.inl false) * Y ^ 2 / (4 * L) =
      IsLogAbsExistsPred10 T (.inl false) * (Y ^ 2 / (2 * L)) / 2 := by field_simp; ring
  rw [combinatorics_graph_eq_lem_5184, e]
  refine (core_arithmetic_le_lem_5846 G _ _ fun p => ?_).trans (hs.trans ?_)
  · rcases p with (_ | _) | e <;> simp [IsAbsLePred8]
  · nlinarith [mul_le_mul_of_nonneg_left hq (log_exp_exists_lem_4 T (.inl false)),
      integral_le_lem_126 (T := T) (fun e => (h.range e).2) h0 hm]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
