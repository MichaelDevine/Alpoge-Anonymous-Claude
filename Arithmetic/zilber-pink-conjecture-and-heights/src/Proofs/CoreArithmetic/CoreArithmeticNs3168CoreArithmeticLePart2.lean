module
public import Proofs.CoreArithmetic.CoreArithmeticNs3168CoreArithmeticMemPart2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3168
open Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {S U X Y : T.Sub ι} {A B : ℕ → T.Sub ι}

theorem core_arithmetic_le_of_tendsto_lem_10 (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0))
    (hX : ∀ n, X ≤ A n) (hY : ∀ n, B n ≤ Y) : X ≤ Y :=
  T.strict <| nonpos_iff_eq_zero.1 <| ge_of_tendsto' h fun n =>
    (T.convex_measure_le_lem_2076 (hX n) Y).trans (T.convex_measure_le_lem_3936 _ (hY n))

theorem tendsto_eq_lem_636 (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (X : T.Sub ι) :
    Tendsto (fun n => T.rel (A n ⊔ X) (B n ⊔ X)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => T.convex_measure_le_lem_2880 _ _ X

theorem tendsto_exists_lem_8 (hA : ∀ n, A n ∈ T.L ι) (anti : Antitone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A 0) (A n) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, B ≤ A n) ∧ Tendsto (fun n => T.rel (A n) B) atTop (𝓝 0) := by
  obtain ⟨B, h0, hB⟩ := T.complete.down A anti (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h0, add_zero] using hB), fun n => T.strict (h0 n), hB⟩

theorem tendsto_exists_of_mono_lem_4 (hA : ∀ n, A n ∈ T.L ι) (mono : Monotone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A n) (A 0) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, A n ≤ B) ∧ Tendsto (fun n => T.rel B (A n)) atTop (𝓝 0) := by
  obtain ⟨B, h0, hB⟩ := T.complete.up A mono (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h0, zero_add] using hB), fun n => T.strict (h0 n), hB⟩

theorem core_arithmetic_ne_lem_128 (φ : ℝ) (hS : S ∈ T.C ι) : T.rel (T.coreArithmeticDef_804 φ S) (T.tensorPower φ (T.o.pow ι)) ≠ ∞ :=
  T.core_arithmetic_ne_of_matrix_lem ⟨_, core_arithmetic_le_lem_2632 φ hS⟩ ⟨_, core_arithmetic_mem_lem_100 φ⟩

theorem tendsto_exists_lem_66 (n : ℕ) (S : T.Sub ι) : T.coreArithmeticDef_804 (n + 1 : ℕ) S ⊔ T.tensorPower n (T.o.pow ι) = T.coreArithmeticDef_804 n S :=
  core_arithmetic_eq_lem_8356 (by exact_mod_cast n.le_succ) S

theorem tendsto_le_lem_46 (hA : ∀ k, A k ∈ T.C ι) (anti : Antitone A) : ∃ S ∈ T.C ι, ∀ n : ℕ,
    (∀ k, T.coreArithmeticDef_804 n S ≤ T.coreArithmeticDef_804 n (A k)) ∧
      Tendsto (fun k => T.rel (T.coreArithmeticDef_804 n (A k)) (T.coreArithmeticDef_804 n S)) atTop (𝓝 0) := by
  have lim (n : ℕ) := tendsto_exists_lem_8 (A := fun k => T.coreArithmeticDef_804 n (A k)) (fun k => core_arithmetic_le_lem_2632 _ (hA k))
    (fun k l h => core_arithmetic_le_lem_600 _ (anti h)) (core_arithmetic_ne_lem_128 n (hA 0)) fun k =>
      T.convex_measure_le_lem_3936 _ (core_arithmetic_le_lem_3896 _ _)
  choose L hL hle hlim using lim
  have step (n : ℕ) : L n = L (n + 1) ⊔ T.tensorPower n (T.o.pow ι) := by
    have hs := by simpa only [tendsto_exists_lem_66] using tendsto_eq_lem_636 (hlim (n + 1)) (T.tensorPower n (T.o.pow ι))
    have le k : L (n + 1) ⊔ T.tensorPower n (T.o.pow ι) ≤ T.coreArithmeticDef_804 n (A k) :=
      tendsto_exists_lem_66 n (A k) ▸ sup_le_sup_right (hle _ k) _
    exact le_antisymm (core_arithmetic_le_of_tendsto_lem_10 (B := fun _ => _) hs (hle n) fun _ => le_rfl)
      (core_arithmetic_le_of_tendsto_lem_10 (B := fun _ => _) (hlim n) le fun _ => le_rfl)
  exact (T.limit L hL step).imp fun S ⟨hS, hw⟩ =>
    ⟨hS, fun n => (show T.coreArithmeticDef_804 n S = L n from hw n) ▸ ⟨hle n, hlim n⟩⟩

theorem tendsto_le_of_mono_lem_4 (hA : ∀ k, A k ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (hAU : ∀ k, A k ≤ U) :
    ∃ S ∈ T.C ι, ∀ n : ℕ,
      (∀ k, T.coreArithmeticDef_804 n (A k) ≤ T.coreArithmeticDef_804 n S) ∧
        Tendsto (fun k => T.rel (T.coreArithmeticDef_804 n S) (T.coreArithmeticDef_804 n (A k))) atTop (𝓝 0) := by
  have lim (n : ℕ) := tendsto_exists_of_mono_lem_4 (A := fun k => T.coreArithmeticDef_804 n (A k)) (fun k => core_arithmetic_le_lem_2632 _ (hA k))
    (fun k l h => core_arithmetic_le_lem_600 _ (mono h)) (core_arithmetic_ne_lem_128 n hU) fun k =>
      (T.convex_measure_le_lem_2076 (core_arithmetic_le_lem_600 _ (hAU k)) _).trans (T.convex_measure_le_lem_3936 _ (core_arithmetic_le_lem_3896 _ _))
  choose L hL hle hlim using lim
  have step (n : ℕ) : L n = L (n + 1) ⊔ T.tensorPower n (T.o.pow ι) := by
    have hs := by simpa only [tendsto_exists_lem_66] using tendsto_eq_lem_636 (hlim (n + 1)) (T.tensorPower n (T.o.pow ι))
    have le k : T.coreArithmeticDef_804 n (A k) ≤ L (n + 1) ⊔ T.tensorPower n (T.o.pow ι) :=
      tendsto_exists_lem_66 n (A k) ▸ sup_le_sup_right (hle _ k) _
    exact le_antisymm (core_arithmetic_le_of_tendsto_lem_10 (A := fun _ => _) (hlim n) (fun _ => le_rfl) le)
      (core_arithmetic_le_of_tendsto_lem_10 (A := fun _ => _) hs (fun _ => le_rfl) (hle n))
  exact (T.limit L hL step).imp fun S ⟨hS, hw⟩ =>
    ⟨hS, fun n => (show T.coreArithmeticDef_804 n S = L n from hw n) ▸ ⟨hle n, hlim n⟩⟩

theorem core_arithmetic_exists_lem_1348 {s : Set (T.Sub ι)} (h : T.CoreArithmeticNs2624 s S) : T.IsWittSubspaceExistsPred284 s = S := by
  have e : ∃ S, T.CoreArithmeticNs2624 s S := ⟨S, h⟩
  simp only [Closed2.IsWittSubspaceExistsPred284, e, ↓reduceDIte]
  exact le_antisymm (h.2.2 _ e.choose_spec.1 e.choose_spec.2.1) (e.choose_spec.2.2 _ h.1 h.2.1)

theorem core_arithmetic_exists_lem_272 {s : Set (T.Sub ι)} (h : T.ConvexMeasureNs488 s S) : T.IsWittSubspaceExistsPred s = S := by
  have e : ∃ S, T.ConvexMeasureNs488 s S := ⟨S, h⟩
  simp only [Closed2.IsWittSubspaceExistsPred, e, ↓reduceDIte]
  exact le_antisymm (e.choose_spec.2.2 _ h.1 h.2.1) (h.2.2 _ e.choose_spec.1 e.choose_spec.2.1)

theorem tendsto_exists_lem_34 {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    ∃ S, T.CoreArithmeticNs2624 (Set.range A) S ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.coreArithmeticDef_804 φ S)) atTop (𝓝 0) := by
  obtain ⟨S, hS, hle⟩ := tendsto_le_lem_46 (A := fun k : ℕ => A k) (fun k => hA k)
    fun k l h => anti (Nat.cast_le.2 h)
  refine ⟨S, ⟨hS, ?_, fun B hB hBA => convex_measure_le_lem_3230 hB hS fun n => ?_⟩, fun φ => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact convex_measure_le_lem_3230 hS (hA t) fun n =>
      ((core_arithmetic_le_lem_3282 _ S).trans ((hle n).1 ⌈t⌉₊)).trans (core_arithmetic_le_lem_600 _ (anti (Nat.le_ceil t)))
  · exact core_arithmetic_le_of_tendsto_lem_10 (B := fun _ => _) (hle n).2
      (fun k => (hBA _ ⟨k, rfl⟩).trans (core_arithmetic_le_lem_3282 _ _)) fun _ => le_rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((hle ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (T.convex_measure_le_lem_2076 ((anti (Nat.floor_le ht)).trans (core_arithmetic_le_lem_3282 _ _)) _).trans
      (T.convex_measure_le_lem_3936 _ (core_arithmetic_le_lem_3730 (Nat.le_ceil φ) S))

theorem tendsto_exists_of_mono_lem_2 {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A)
    (hU : U ∈ T.C ι) (hAU : ∀ t, A t ≤ U) :
    ∃ S, T.ConvexMeasureNs488 (Set.range A) S ∧
      ∀ φ, Tendsto (fun t => T.rel S (T.coreArithmeticDef_804 φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, hle⟩ := tendsto_le_of_mono_lem_4 (A := fun k : ℕ => A k) (fun k => hA k)
    (fun k l h => mono (Nat.cast_le.2 h)) hU fun k => hAU k
  refine ⟨S, ⟨hS, ?_, fun B hB hAB => convex_measure_le_lem_3230 hS hB fun n => ?_⟩, fun φ => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact convex_measure_le_lem_3230 (hA t) hS fun n =>
      ((mono (Nat.le_ceil t)).trans (core_arithmetic_le_lem_3282 _ _)).trans ((hle n).1 ⌈t⌉₊)
  · exact core_arithmetic_le_of_tendsto_lem_10 (A := fun _ => _) (hle n).2 (fun _ => core_arithmetic_le_lem_3282 _ _)
      fun k => core_arithmetic_le_lem_600 _ (hAB _ ⟨k, rfl⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((hle ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (fun _ => zero_le) fun t => ?_
    exact (T.convex_measure_le_lem_3936 _
      ((core_arithmetic_le_lem_600 _ (mono (Nat.floor_le t.2))).trans (core_arithmetic_le_lem_3730 (Nat.le_ceil φ) _))).trans
      (T.convex_measure_le_lem_2076 (core_arithmetic_le_lem_3282 _ S) _)

theorem tendsto_ne_lem_8 (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (core_arithmetic_le_lem_2632 0 hS)).1 (T.convex_measure_le_lem_2076 (core_arithmetic_le_lem_3282 0 S) _)

theorem core_arithmetic_mem_lem_132 (hS : S ∈ T.C ι) (h : T.rel (T.o.pow ι) S ≠ ∞) : S ∈ T.L ι := by
  obtain ⟨B, hB, hBS, hlim⟩ := tendsto_exists_lem_8 (A := fun n : ℕ => T.coreArithmeticDef_804 n S) (fun n => core_arithmetic_le_lem_2632 _ hS)
    (fun m n h => core_arithmetic_le_lem_3730 (Nat.cast_le.2 h) S) h fun n =>
      (T.convex_measure_le_lem_3936 _ (core_arithmetic_le_lem_3282 _ S)).trans <| (T.core_arithmetic_eq_lem_5254 _ S).le.trans <|
        T.convex_measure_le_lem_2076 (T.polynomial_rings_le_lem_388 _ (Nat.cast_nonneg 0) _ (T.prop_fld_1106 ι (T.matrix_mem_lem_52 ι))) S
  exact le_antisymm (convex_measure_le_lem_3230 (T.prop_fld_1106 ι hB) hS hBS)
    (core_arithmetic_le_of_tendsto_lem_10 (B := fun _ => B) hlim (fun _ => core_arithmetic_le_lem_3282 _ S) fun _ => le_rfl) ▸ hB

end PlacedTensorLiouville.CoreArithmeticNs3168
