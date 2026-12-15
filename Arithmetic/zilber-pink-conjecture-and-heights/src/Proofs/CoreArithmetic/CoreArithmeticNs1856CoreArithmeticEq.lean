import Proofs.CoreArithmetic.CoreArithmeticNs192MatrixMatrix34

set_option autoImplicit false
namespace CoreArithmeticNs192.CoreArithmeticNs1856
open CoreArithmeticNs192.ConvexMeasureNs1588 Set

theorem core_arithmetic_eq_lem_3794 (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) : CoreArithmeticNs1856 := by
  intro A X S D 𝓕 PolynomialRingsNs272 hN hS0 hS hD h
  obtain ⟨core_arithmetic_le_lem_4728, -, -, core_arithmetic_le_lem_3792, -⟩ := n1 A X 𝓕 hN
  have cS : Closed2 X 𝓕 S := (hS0.1 S hS).1
  have h_card_sum_subset_hyp : D ⊆ X := fun x hx => cS.elim fun T u => (u.2.subset (hD hx)).1
  have deriv_norm_integral_le_lem_2 : ∀ Z, Closed2 X 𝓕 Z → Closed2 D 𝓕 (Z ∩ D) := fun Z ⟨T, t, e⟩ =>
    ⟨T, t, Set.ext fun x => ⟨fun u => ⟨u.2, (e.subset u.1).2⟩, fun u => ⟨e.superset ⟨h_card_sum_subset_hyp u.1, u.2⟩, u.1⟩⟩⟩
  have up : ∀ Y, Closed2 D 𝓕 Y → ∃ Z, Closed2 X 𝓕 Z ∧ Z ⊆ S ∧ Z ∩ D = Y := fun Y ⟨T, t, e⟩ =>
    ⟨{p ∈ X | ∀ f ∈ T, f p = 0} ∩ S, core_arithmetic_le_lem_4728 _ _ ⟨T, t, rfl⟩ cS, inter_subset_right, Set.ext fun x =>
      ⟨fun u => e.superset ⟨u.2, u.1.1.2⟩, fun u => ⟨⟨⟨h_card_sum_subset_hyp (e.subset u).1, (e.subset u).2⟩, hD (e.subset u).1⟩, (e.subset u).1⟩⟩⟩
  have le : ∀ {Z Z'}, Closed2 X 𝓕 Z → Closed2 X 𝓕 Z' → Z ⊆ S → (Z ∩ D ⊆ Z' ∩ D ↔ Z ⊆ Z') := fun a b c =>
    ⟨fun u => h _ _ a b c (u.trans inter_subset_left), fun u => inter_subset_inter_left _ u⟩
  have lt : ∀ {Z Z'}, Closed2 X 𝓕 Z → Closed2 X 𝓕 Z' → Z ⊆ S → Z' ⊆ S → (Z ∩ D ⊂ Z' ∩ D ↔ Z ⊂ Z') := fun a b c d =>
    and_congr (le a b c) (not_congr (le b a d))
  have s1 : ∀ W, Subvariety X 𝓕 W → W ⊆ S → Subvariety D 𝓕 (W ∩ D) := fun W w c =>
    ⟨deriv_norm_integral_le_lem_2 W w.1, by_contra fun u => w.2.1.elim fun x hx => h W ∅ w.1 hN.empty c (not_nonempty_iff_eq_empty.1 u).subset hx,
      fun Y Z y z u => by
        obtain ⟨Y, core_arithmetic_le_lem_1694, -, rfl⟩ := up Y y
        obtain ⟨Z, matrix_linear_mem_lem_1776, -, rfl⟩ := up Z z
        exact (w.2.2 Y Z core_arithmetic_le_lem_1694 matrix_linear_mem_lem_1776 (h W _ w.1 (hN.union _ _ core_arithmetic_le_lem_1694 matrix_linear_mem_lem_1776) c
          (u.trans (union_subset_union inter_subset_left inter_subset_left)))).imp
            (inter_subset_inter_left _) (inter_subset_inter_left _)⟩
  have s2 : ∀ Y, Subvariety D 𝓕 Y → ∃ W, Subvariety X 𝓕 W ∧ W ⊆ S ∧ W ∩ D = Y := fun Y y => by
    obtain ⟨W, w, c, rfl⟩ := up Y y.1
    exact ⟨W, ⟨w, y.2.1.mono inter_subset_left, fun Y Z a b u => (y.2.2 _ _ (deriv_norm_integral_le_lem_2 Y a) (deriv_norm_integral_le_lem_2 Z b) fun x hx =>
      (u hx.1).imp (fun v => ⟨v, hx.2⟩) fun v => ⟨v, hx.2⟩).imp (le w a c).1 (le w b c).1⟩, c, rfl⟩
  have ch : ∀ Z, Closed2 X 𝓕 Z → Z ⊆ S → chains_2 D 𝓕 (Z ∩ D) = chains_2 X 𝓕 Z := fun Z z c => Set.ext fun n =>
    ⟨fun ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ => by
      choose W abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 using fun i => s2 _ (linear_recurrence_eq_lem_500 i).1
      exact ⟨W, fun i i' u => (lt (abelianHeightsDef_260 i).1 (abelianHeightsDef_260 i').1 (complexAnalyticDef_38 i) (complexAnalyticDef_38 i')).1 (by rw [complexAnalyticDef_128, complexAnalyticDef_128]; exact linear_recurrence_eq_lem_486 u),
        fun i => ⟨abelianHeightsDef_260 i, (le (abelianHeightsDef_260 i).1 z (complexAnalyticDef_38 i)).1 (by rw [complexAnalyticDef_128]; exact (linear_recurrence_eq_lem_500 i).2)⟩⟩,
    fun ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ => ⟨fun i => k i ∩ D, fun i i' u => (lt (linear_recurrence_eq_lem_500 i).1.1 (linear_recurrence_eq_lem_500 i').1.1 ((linear_recurrence_eq_lem_500 i).2.trans c)
      ((linear_recurrence_eq_lem_500 i').2.trans c)).2 (linear_recurrence_eq_lem_486 u), fun i => ⟨s1 _ (linear_recurrence_eq_lem_500 i).1 ((linear_recurrence_eq_lem_500 i).2.trans c), inter_subset_inter_left _ (linear_recurrence_eq_lem_500 i).2⟩⟩⟩
  have matrixLinearDef_510 : ∀ Z, Closed2 X 𝓕 Z → Z ⊆ S → dim D 𝓕 (Z ∩ D) = dim X 𝓕 Z := fun Z z c => congrArg sSup (ch Z z c)
  have polynomial_rings_prop_lem_664 : ∀ W, Subvariety X 𝓕 W → W ⊆ S →
      defect D 𝓕 (fun Y => ∃ T, PolynomialRingsNs272 T ∧ T ⊆ S ∧ Y = T ∩ D) (W ∩ D) = defect X 𝓕 PolynomialRingsNs272 W := fun W w c => by
    obtain ⟨T, ⟨t1, t2⟩, matrix_linear_le_lem_2088⟩ := hS0.2 W w
    have coeffSumDef_6 : T ⊆ S := matrix_linear_le_lem_2088 ⟨hS, c⟩
    have a : IsLeast {n | ∃ Y, (∃ T, PolynomialRingsNs272 T ∧ T ⊆ S ∧ Y = T ∩ D) ∧ W ∩ D ⊆ Y ∧ dim D 𝓕 Y = n} (dim X 𝓕 T) :=
      ⟨⟨_, ⟨T, t1, coeffSumDef_6, rfl⟩, inter_subset_inter_left _ t2, matrixLinearDef_510 T (hS0.1 T t1).1 coeffSumDef_6⟩, by
        rintro _ ⟨_, ⟨T', u1, core_arithmetic_eq_lem_20322, rfl⟩, wittMvpolyPolyDef_84, rfl⟩
        rw [matrixLinearDef_510 T' (hS0.1 T' u1).1 core_arithmetic_eq_lem_20322]
        exact core_arithmetic_le_lem_3792 _ _ (matrix_linear_le_lem_2088 ⟨u1, (le w.1 (hS0.1 T' u1).1 c).1 wittMvpolyPolyDef_84⟩)⟩
    have b : IsLeast {n | ∃ T, PolynomialRingsNs272 T ∧ W ⊆ T ∧ dim X 𝓕 T = n} (dim X 𝓕 T) :=
      ⟨⟨T, t1, t2, rfl⟩, by rintro _ ⟨T', u1, core_arithmetic_eq_lem_20322, rfl⟩; exact core_arithmetic_le_lem_3792 _ _ (matrix_linear_le_lem_2088 ⟨u1, core_arithmetic_eq_lem_20322⟩)⟩
    unfold defect
    rw [a.csInf_eq, b.csInf_eq, matrixLinearDef_510 W w.1 c]
  have cont_deriv_norm_eq_lem_4 : chains_2 D 𝓕 D = chains_2 X 𝓕 S := (congrArg _ (inter_eq_right.2 hD).symm).trans (ch S cS subset_rfl)
  refine ⟨⟨empty_inter D ▸ deriv_norm_integral_le_lem_2 ∅ hN.empty, fun Y Z y z => ?_, fun 𝒞 ⟨Y, hY⟩ c => ?_, ?_⟩, s1, cont_deriv_norm_eq_lem_4, ⟨?_, fun Y y => ?_⟩,
    fun o V v => ?_⟩
  · obtain ⟨Y, core_arithmetic_le_lem_1694, -, rfl⟩ := up Y y
    obtain ⟨Z, matrix_linear_mem_lem_1776, -, rfl⟩ := up Z z
    rw [← union_inter_distrib_right]
    exact deriv_norm_integral_le_lem_2 _ (hN.union _ _ core_arithmetic_le_lem_1694 matrix_linear_mem_lem_1776)
  · obtain ⟨Z, ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩, m⟩ := hN.wf {Z | Closed2 X 𝓕 Z ∧ Z ⊆ S ∧ Z ∩ D ∈ 𝒞}
      ((up Y (c Y hY)).elim fun Z u => ⟨Z, u.1, u.2.1, by rw [u.2.2]; exact hY⟩) fun _ u => u.1
    refine ⟨Z ∩ D, matrix_linear_mem_lem_616, fun Y' y u => ?_⟩
    obtain ⟨Z', a, b, rfl⟩ := up Y' (c Y' y)
    exact inter_subset_inter_left _ (m ⟨a, b, y⟩ ((le a matrix_linear_mem_lem_1776 b).1 u))
  · show BddAbove (chains_2 D 𝓕 D)
    rw [cont_deriv_norm_eq_lem_4]
    refine BddAbove.mono (t := chains_2 X 𝓕 X) ?_ hN.bdd
    rintro n ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩
    exact ⟨k, linear_recurrence_eq_lem_486, fun i => ⟨(linear_recurrence_eq_lem_500 i).1, (linear_recurrence_eq_lem_500 i).2.trans fun x hx => cS.elim fun T u => (u.2.subset hx).1⟩⟩
  · rintro _ ⟨T, t1, t2, rfl⟩
    exact s1 T (hS0.1 T t1) t2
  · obtain ⟨W, w, c, rfl⟩ := s2 Y y
    obtain ⟨T, ⟨t1, t2⟩, matrix_linear_le_lem_2088⟩ := hS0.2 W w
    refine ⟨T ∩ D, ⟨⟨T, t1, matrix_linear_le_lem_2088 ⟨hS, c⟩, rfl⟩, inter_subset_inter_left _ t2⟩, ?_⟩
    rintro _ ⟨⟨T', u1, core_arithmetic_eq_lem_20322, rfl⟩, wittMvpolyPolyDef_84⟩
    exact inter_subset_inter_left _ (matrix_linear_le_lem_2088 ⟨u1, (le w.1 (hS0.1 T' u1).1 c).1 wittMvpolyPolyDef_84⟩)
  · obtain ⟨V, v1, v2, rfl⟩ := s2 V v
    refine ((o V v1).image (· ∩ D)).subset fun Y y => ?_
    obtain ⟨W, w, c, rfl⟩ := s2 Y y.1
    refine ⟨W, ⟨w, (le w.1 v1.1 c).1 y.2.1, fun W' w' u u' => ?_⟩, rfl⟩
    rw [← polynomial_rings_prop_lem_664 W w c, ← polynomial_rings_prop_lem_664 W' w' (u'.trans v2)]
    exact y.2.2 _ (s1 W' w' (u'.trans v2)) ((lt w.1 w'.1 c (u'.trans v2)).2 u) (inter_subset_inter_left _ u')

end CoreArithmeticNs192.CoreArithmeticNs1856
