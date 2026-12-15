module

public import Proofs.CoreArithmetic.CoreArithmeticNs3168CoreArithmeticMem

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3168
open Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {S U X Y : T.Sub ι} {A B : ℕ → T.Sub ι}

theorem core_arithmetic_le_of_tendsto_lem_10 (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (hX : ∀ n, X ≤ A n)
    (hY : ∀ n, B n ≤ Y) : X ≤ Y :=
  T.strict <| le_zero_iff.1 <| ge_of_tendsto' h fun n =>
    (T.toCoreArithmeticNs3730.convex_measure_le_lem_2076 (hX n) Y).trans (T.toCoreArithmeticNs3730.convex_measure_le_lem_3936 _ (hY n))

theorem tendsto_eq_lem_636 (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (X : T.Sub ι) :
    Tendsto (fun n => T.rel (A n ⊔ X) (B n ⊔ X)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => T.toCoreArithmeticNs3730.convex_measure_le_lem_2880 _ _ _

theorem tendsto_exists_lem_8 (hA : ∀ n, A n ∈ T.L ι) (anti : Antitone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A 0) (A n) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, B ≤ A n) ∧ Tendsto (fun n => T.rel (A n) B) atTop (𝓝 0) := by
  obtain ⟨B, h₀, hB⟩ := T.complete.down A anti (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h₀, add_zero] using hB), fun n => T.strict (h₀ n), hB⟩

theorem tendsto_exists_of_mono_lem_4 (hA : ∀ n, A n ∈ T.L ι) (mono : Monotone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A n) (A 0) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, A n ≤ B) ∧ Tendsto (fun n => T.rel B (A n)) atTop (𝓝 0) := by
  obtain ⟨B, h₀, hB⟩ := T.complete.up A mono (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h₀, zero_add] using hB), fun n => T.strict (h₀ n), hB⟩

theorem core_arithmetic_ne_lem_128 (φ : ℝ) (hS : S ∈ T.C ι) : T.rel (T.coreArithmeticDef_804 φ S) (T.tensorPower φ (T.o.pow ι)) ≠ ∞ :=
  ConvexMeasureNs1682.core_arithmetic_ne_of_matrix_lem (N := T.toConvexMeasureNs1682) ⟨_, core_arithmetic_le_lem_2632 φ hS⟩ ⟨_, core_arithmetic_mem_lem_100 φ⟩

theorem tendsto_exists_lem_66 (n : ℕ) (S : T.Sub ι) : T.coreArithmeticDef_804 (n + 1 : ℕ) S ⊔ T.tensorPower n (T.o.pow ι) = T.coreArithmeticDef_804 n S :=
  core_arithmetic_eq_lem_8356 (Nat.cast_le.2 n.le_succ) S

theorem tendsto_le_lem_46 (hA : ∀ k, A k ∈ T.C ι) (anti : Antitone A) : ∃ S ∈ T.C ι, ∀ n : ℕ,
    (∀ k, T.coreArithmeticDef_804 n S ≤ T.coreArithmeticDef_804 n (A k)) ∧ Tendsto (fun k => T.rel (T.coreArithmeticDef_804 n (A k)) (T.coreArithmeticDef_804 n S)) atTop (𝓝 0) := by
  choose B mem le lim using fun n : ℕ => tendsto_exists_lem_8 (A := fun k => T.coreArithmeticDef_804 n (A k))
    (fun k => core_arithmetic_le_lem_2632 n (hA k)) (fun k k' h => core_arithmetic_le_lem_600 n (anti h)) (core_arithmetic_ne_lem_128 n (hA 0))
    fun k => T.toCoreArithmeticNs3730.convex_measure_le_lem_3936 _ (core_arithmetic_le_lem_3896 n _)
  obtain ⟨S, hS, e⟩ := T.limit B mem fun n => le_antisymm
    (core_arithmetic_le_of_tendsto_lem_10 (tendsto_eq_lem_636 (lim (n + 1)) _) (fun k => (le n k).trans (tendsto_exists_lem_66 n _).ge) fun _ => le_rfl)
    (core_arithmetic_le_of_tendsto_lem_10 (lim n) (fun k => (sup_le_sup_right (le (n + 1) k) _).trans (tendsto_exists_lem_66 n _).le)
      fun _ => le_rfl)
  refine ⟨S, hS, fun n => ?_⟩
  rw [show T.coreArithmeticDef_804 n S = B n from e n]
  exact ⟨le n, lim n⟩

theorem tendsto_le_of_mono_lem_4 (hA : ∀ k, A k ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι) (hAU : ∀ k, A k ≤ U) :
    ∃ S ∈ T.C ι, ∀ n : ℕ,
      (∀ k, T.coreArithmeticDef_804 n (A k) ≤ T.coreArithmeticDef_804 n S) ∧ Tendsto (fun k => T.rel (T.coreArithmeticDef_804 n S) (T.coreArithmeticDef_804 n (A k))) atTop (𝓝 0) := by
  choose B mem le lim using fun n : ℕ => tendsto_exists_of_mono_lem_4 (A := fun k => T.coreArithmeticDef_804 n (A k))
    (fun k => core_arithmetic_le_lem_2632 n (hA k)) (fun k k' h => core_arithmetic_le_lem_600 n (mono h)) (core_arithmetic_ne_lem_128 n hU)
    fun k => (T.toCoreArithmeticNs3730.convex_measure_le_lem_2076 (core_arithmetic_le_lem_600 n (hAU k)) _).trans
      (T.toCoreArithmeticNs3730.convex_measure_le_lem_3936 _ (core_arithmetic_le_lem_3896 n _))
  obtain ⟨S, hS, e⟩ := T.limit B mem fun n => le_antisymm
    (core_arithmetic_le_of_tendsto_lem_10 (lim n) (fun _ => le_rfl)
      fun k => (tendsto_exists_lem_66 n _).ge.trans (sup_le_sup_right (le (n + 1) k) _))
    (core_arithmetic_le_of_tendsto_lem_10 (tendsto_eq_lem_636 (lim (n + 1)) _) (fun _ => le_rfl) fun k => (tendsto_exists_lem_66 n _).le.trans (le n k))
  refine ⟨S, hS, fun n => ?_⟩
  rw [show T.coreArithmeticDef_804 n S = B n from e n]
  exact ⟨le n, lim n⟩

theorem core_arithmetic_exists_lem_1348 {s : Set (T.Sub ι)} (h : T.CoreArithmeticNs2624 s S) : T.IsWittSubspaceExistsPred284 s = S := by
  have ex : ∃ S, T.CoreArithmeticNs2624 s S := ⟨S, h⟩
  have h' := ex.choose_spec
  rw [IsWittSubspaceExistsPred284, dite_eq_left ex]
  exact le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

theorem core_arithmetic_exists_lem_272 {s : Set (T.Sub ι)} (h : T.ConvexMeasureNs488 s S) : T.IsWittSubspaceExistsPred s = S := by
  have ex : ∃ S, T.ConvexMeasureNs488 s S := ⟨S, h⟩
  have h' := ex.choose_spec
  rw [IsWittSubspaceExistsPred, dite_eq_left ex]
  exact le_antisymm (h'.2.2 _ h.1 h.2.1) (h.2.2 _ h'.1 h'.2.1)

theorem tendsto_exists_lem_34 {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    ∃ S, T.CoreArithmeticNs2624 (Set.range A) S ∧ ∀ φ, Tendsto (fun t => T.rel (A t) (T.coreArithmeticDef_804 φ S)) atTop (𝓝 0) := by
  obtain ⟨S, hS, h⟩ := tendsto_le_lem_46 (A := fun k => A k) (fun k => hA k)
    fun k k' hk => anti (Nat.cast_le.2 hk)
  refine ⟨S, ⟨hS, Set.forall_mem_range.2 fun t => convex_measure_le_lem_3230 hS (hA t) fun n => ?_,
    fun B hB le => convex_measure_le_lem_3230 hB hS fun n => ?_⟩, fun φ => ?_⟩
  · exact (core_arithmetic_le_lem_3282 n S).trans (((h n).1 ⌈t⌉₊).trans (core_arithmetic_le_lem_600 n (anti (Nat.le_ceil t))))
  · exact core_arithmetic_le_of_tendsto_lem_10 (h n).2 (fun k => (le _ ⟨k, rfl⟩).trans (core_arithmetic_le_lem_3282 n _)) fun _ => le_rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((h ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (T.toCoreArithmeticNs3730.convex_measure_le_lem_2076 ((anti (Nat.floor_le ht)).trans (core_arithmetic_le_lem_3282 _ _)) _).trans
      (T.toCoreArithmeticNs3730.convex_measure_le_lem_3936 _ (core_arithmetic_le_lem_3730 (Nat.le_ceil φ) S))

theorem tendsto_exists_of_mono_lem_2 {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (hAU : ∀ t, A t ≤ U) :
    ∃ S, T.ConvexMeasureNs488 (Set.range A) S ∧ ∀ φ, Tendsto (fun t => T.rel S (T.coreArithmeticDef_804 φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, h⟩ := tendsto_le_of_mono_lem_4 (A := fun k => A k) (fun k => hA k)
    (fun k k' hk => mono (Nat.cast_le.2 hk)) hU fun k => hAU k
  refine ⟨S, ⟨hS, Set.forall_mem_range.2 fun t => convex_measure_le_lem_3230 (hA t) hS fun n => ?_,
    fun B hB le => convex_measure_le_lem_3230 hS hB fun n => ?_⟩, fun φ => ?_⟩
  · exact ((mono (Nat.le_ceil t)).trans (core_arithmetic_le_lem_3282 n _)).trans ((h n).1 ⌈t⌉₊)
  · exact core_arithmetic_le_of_tendsto_lem_10 (h n).2 (fun _ => core_arithmetic_le_lem_3282 n S) fun k => core_arithmetic_le_lem_600 n (le _ ⟨k, rfl⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((h ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (fun _ => zero_le) fun t => ?_
    exact (T.toCoreArithmeticNs3730.convex_measure_le_lem_2076 (core_arithmetic_le_lem_3282 _ S) _).trans (T.toCoreArithmeticNs3730.convex_measure_le_lem_3936 _
      ((core_arithmetic_le_lem_3730 (Nat.le_ceil φ) _).trans (core_arithmetic_le_lem_600 φ (mono (Nat.floor_le zero_le)))))

theorem tendsto_ne_lem_8 (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (core_arithmetic_le_lem_2632 0 hS)).1 (T.toCoreArithmeticNs3730.convex_measure_le_lem_2076 (core_arithmetic_le_lem_3282 0 S) _)

theorem core_arithmetic_mem_lem_132 (hS : S ∈ T.C ι) (h : T.rel (T.o.pow ι) S ≠ ∞) : S ∈ T.L ι := by
  obtain ⟨B, hB, le, lim⟩ := tendsto_exists_lem_8 (A := fun n => T.coreArithmeticDef_804 n S) (fun n => core_arithmetic_le_lem_2632 n hS)
    (fun n n' hn => core_arithmetic_le_lem_3730 (Nat.cast_le.2 hn) S) (ENNReal.add_ne_top.2 ⟨(T.fin _ (core_arithmetic_le_lem_2632 (0 : ℕ) hS)).1, h⟩)
    fun n => (T.convex_measure_le_lem_2974 _ (T.o.pow ι) _).trans
      (add_le_add_right (T.toCoreArithmeticNs3730.convex_measure_le_lem_3936 _ (core_arithmetic_le_lem_3282 n S)) _)
  rwa [le_antisymm (core_arithmetic_le_of_tendsto_lem_10 lim (fun n => core_arithmetic_le_lem_3282 n S) fun _ => le_rfl) (convex_measure_le_lem_3230 (T.prop_fld_1106 ι hB) hS le)]

end PlacedTensorLiouville.CoreArithmeticNs3168
