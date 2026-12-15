module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart16

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs1322
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_le_lem_32 {ι : Type*} [LinearOrder ι] [Nonempty ι] {u v : ι → L} (hu : Antitone u)
    (core_arithmetic_eq_lem_15176 : Antitone v) : ⨅ c, u c ⊔ v c ≤ (⨅ c, u c) ⊔ ⨅ c, v c := by
  rw [CoreArithmeticExtendNs4.convex_measure_eq_lem_2212 core_arithmetic_eq_lem_15176.directed_ge]
  refine le_iInf fun c => ?_
  rw [sup_comm, CoreArithmeticExtendNs4.convex_measure_eq_lem_2212 hu.directed_ge]
  refine le_iInf fun d => iInf_le_of_le (max c d) ?_
  rw [sup_comm]
  exact sup_le_sup (core_arithmetic_eq_lem_15176 (le_max_left c d)) (hu (le_max_right c d))

theorem convex_measure_le_lem_1748 {ι κ : Type*} [LinearOrder ι] [Nonempty ι] {u : κ → ι → L}
    (hu : ∀ k, Antitone (u k)) (s : Finset κ) : ⨅ c, s.sup (u · c) ≤ s.sup fun k => ⨅ c, u k c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s _ ih =>
    simp only [Finset.sup_insert]
    refine (convex_measure_le_lem_32 (hu k) fun c d h => ?_).trans (sup_le_sup_left ih _)
    exact Finset.sup_mono_fun fun j _ => hu j h

structure WittSubspaceNs138 (x : FilteredRingGrading L) {n : ℕ} (β : Fin (n + 1) → ℝ) : Prop where
  strict : StrictMono β
  top : x.step (β 0) = ⊤
  next : ∀ a, x.step a = ⊥ ∨ ∃ i, a ≤ β i ∧ x.step a = x.step (β i)
  high : ∀ a, β (Fin.last n) < a → x.step a = ⊥

theorem tensor_liouville_exists_lem_56 {x : FilteredRingGrading L} (hx : (range x.step).Finite) : ∃ (n : ℕ) (β : Fin (n + 1) → ℝ), WittSubspaceNs138 x β := by
  obtain ⟨n, β, strict, top, step⟩ := convex_measure_le_lem_3354 hx
  have none : ∀ a, (∀ i, ¬ a ≤ β i) → x.step a = ⊥ := fun a h => by
    rw [step a]
    simp [h]
  refine ⟨n, β, strict, top, fun a => ?_, fun a ha => none a fun i hi => ?_⟩
  · by_cases h : ∃ i, a ≤ β i
    · obtain ⟨i, hi, least⟩ := exists_minimal_of_wellFoundedLT (fun i => a ≤ β i) h
      refine .inr ⟨i, hi, le_antisymm ?_ (x.anti hi)⟩
      rw [step a]
      refine iSup₂_le fun j hj => x.anti (strict.monotone ?_)
      rcases le_total i j with h | h
      exacts [h, least hj h]
    · exact .inl (none a (not_exists.1 h))
  · exact ((strict.monotone (Fin.le_last i)).trans_lt ha).not_ge hi

theorem WittSubspaceNs138.IsWittSubspaceLePred2 {x : FilteredRingGrading L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : WittSubspaceNs138 x β) : ∃ a, x.step a = ⊥ :=
  ⟨_, h.high _ (lt_add_one _)⟩

theorem WittSubspaceNs138.convex_measure_eq_lem_5872 {x : FilteredRingGrading L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : WittSubspaceNs138 x β) (y : FilteredRingGrading L) (c : ℝ) :
    ⨆ a, x.step a ⊓ y.step (c - a) = Finset.univ.sup fun i => x.step (β i) ⊓ y.step (c - β i) := by
  refine le_antisymm (iSup_le fun a => ?_) (Finset.sup_le fun i _ => le_iSup_of_le (β i) le_rfl)
  rcases h.next a with e | ⟨i, hi, e⟩
  · simp [e]
  · rw [e]
    exact (inf_le_inf_left _ (y.anti (sub_le_sub_left hi c))).trans
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ i))

theorem convex_measure_le_lem_1714 (y : FilteredRingGrading L) (c b : ℝ) : ⨅ c' : Iio c, y.step (c' - b) ≤ y.step (c - b) := by
  rw [y.left (c - b)]
  exact le_iInf₂ fun a ha => iInf_le_of_le ⟨a + b, lt_sub_iff_add_lt.1 ha⟩ (by simp)

theorem convex_measure_eq_lem_4260 {x : FilteredRingGrading L} (hx : (range x.step).Finite) (y : FilteredRingGrading L) (c : ℝ) :
    (core_arithmetic_prop_lem_8 x y).step c = ⨆ a, x.step a ⊓ y.step (c - a) := by
  obtain ⟨n, β, h⟩ := tensor_liouville_exists_lem_56 hx
  rw [core_arithmetic_eq_of_sum_lem_30]
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a =>
    inf_le_inf_left _ (y.anti (sub_le_sub_right (le_of_lt hc') a)))
  rw [iInf_subtype']
  simp only [h.convex_measure_eq_lem_5872]
  have : Nonempty (Iio c) := nonempty_Iio.to_subtype
  refine (convex_measure_le_lem_1748 (u := fun i (c' : Iio c) => x.step (β i) ⊓ y.step (c' - β i))
    (fun i c₁ c₂ l => inf_le_inf_left _ (y.anti (sub_le_sub_right (Subtype.coe_le_coe.2 l) _))) _).trans
    (Finset.sup_mono_fun fun i _ => ?_)
  rw [← inf_iInf]
  exact inf_le_inf_left _ (convex_measure_le_lem_1714 y c (β i))

theorem convex_measure_mem_lem_342 {S : Sublattice L} {x y : FilteredRingGrading L} (hx : (range x.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (core_arithmetic_prop_lem_8 x y).step c ∈ S := by
  obtain ⟨n, β, h⟩ := tensor_liouville_exists_lem_56 hx
  obtain ⟨a, ha⟩ := h.IsWittSubspaceLePred2
  rw [convex_measure_eq_lem_4260 hx, h.convex_measure_eq_lem_5872]
  exact Finset.sup_induction (ha ▸ hxS a) (fun _ h₁ _ h₂ => S.supClosed h₁ h₂)
    fun i _ => S.infClosed (hxS _) (hyS _)

theorem convex_measure_eq_zero_lem_14 (x y : FilteredRingGrading L) : core_arithmetic_prop_lem_8 x y = core_arithmetic_prop_lem_8 y x := by
  have det_eq_lem_278 : ∀ (x y : FilteredRingGrading L) (c : ℝ), ⨆ a, x.step a ⊓ y.step (c - a) ≤ ⨆ a, y.step a ⊓ x.step (c - a) :=
    fun x y c => iSup_le fun a => le_iSup_of_le (c - a) (by rw [sub_sub_cancel, inf_comm])
  ext c
  simp only [core_arithmetic_eq_of_sum_lem_30, (det_eq_lem_278 x y _).antisymm (det_eq_lem_278 y x _)]

end PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs1322
