import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.PolynomialRingsNs632
open Set

theorem sum_exists_lem_4 {α : Type} {CoreArithmeticNs3552 : ℕ → α → Prop} {C : ℕ → ℕ} {O T : α → Set α} {P : α → Prop} {r : α → ℕ} {a : ℕ} (le : ∀ x, x ≤ C x)
    (mvpolyPolyDef_182 : ∀ {b b' Y}, b ≤ b' → CoreArithmeticNs3552 b Y → CoreArithmeticNs3552 b' Y) (abs_sum_le_of_matrix_det_lem : ∀ b Z, CoreArithmeticNs3552 b Z → (O Z).Finite ∧ (O Z).ncard ≤ C b ∧ ∀ W ∈ O Z, CoreArithmeticNs3552 (C b) W)
    (st : ∀ b Y, a ≤ b → P Y → CoreArithmeticNs3552 b Y → T Y ⊆ O Y ∨ ∃ Z, CoreArithmeticNs3552 b Z ∧ (∀ W ∈ O Z, P W ∧ r W < r Y) ∧ T Y ⊆ ⋃ W ∈ O Z, T W) (d : ℕ) :
    ∀ b Y, a ≤ b → P Y → CoreArithmeticNs3552 b Y → r Y < d → (T Y).Finite ∧ (T Y).ncard ≤ C^[d] b ^ d ∧ ∀ W ∈ T Y, CoreArithmeticNs3552 (C^[d] b) W := by
  induction d with
  | zero => exact fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ d ih =>
    intro b Y l p c h
    have k : C b ≤ C^[d + 1] b := Function.id_le_iterate_of_id_le le d (C b)
    rcases st b Y l p c with s | ⟨Z, z, u, s⟩
    · obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := abs_sum_le_of_matrix_det_lem b Y c
      exact ⟨f1.subset s, (ncard_le_ncard s f1).trans (f2.trans (k.trans (Nat.le_self_pow d.succ_ne_zero _))), fun W m => mvpolyPolyDef_182 k (linear_recurrence_eq_lem_228 W (s m))⟩
    obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := abs_sum_le_of_matrix_det_lem b Z z
    have i := fun W m => ih _ W (l.trans (le b)) (u W m).1 (linear_recurrence_eq_lem_228 W m) ((u W m).2.trans_le (Nat.le_of_lt_succ h))
    have f := f1.biUnion fun W m => (i W m).1
    refine ⟨f.subset s, (ncard_le_ncard s f).trans ?_, fun W m => let ⟨V, v, n⟩ := mem_iUnion₂.1 (s m); (i V v).2.2 W n⟩
    lift O Z to Finset α using f1 with t
    rw [ncard_coe_finset] at f2
    rw [pow_succ']
    exact (Finset.set_ncard_biUnion_le t T).trans ((Finset.sum_le_card_nsmul _ _ _ fun W m => (i W m).2.1).trans
      (Nat.mul_le_mul_right _ (f2.trans k)))

section
variable {A : Type} (ConvexMeasureGenNs IsMultiplicativeSpectrumPoint : Set A → Prop)
def LinearRecurrenceNs128 (W : Set A) : Prop := ConvexMeasureGenNs W ∧ W.Nonempty ∧ ∀ Y Z, ConvexMeasureGenNs Y → ConvexMeasureGenNs Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def IsHasSumEqPred (W : Set A) : ℕ := sSup {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, LinearRecurrenceNs128 ConvexMeasureGenNs (c i) ∧ c i ⊆ W}
def supp_coeff_eq_lem_16 (W : Set A) : ℤ := (sInf {n | ∃ S, IsMultiplicativeSpectrumPoint S ∧ W ⊆ S ∧ IsHasSumEqPred ConvexMeasureGenNs S = n} : ℕ) - (IsHasSumEqPred ConvexMeasureGenNs W : ℤ)
def CoreArithmeticNs112 (V W : Set A) : Prop := LinearRecurrenceNs128 ConvexMeasureGenNs W ∧ W ⊆ V ∧ ∀ W', LinearRecurrenceNs128 ConvexMeasureGenNs W' → W ⊂ W' → W' ⊆ V → supp_coeff_eq_lem_16 ConvexMeasureGenNs IsMultiplicativeSpectrumPoint W < supp_coeff_eq_lem_16 ConvexMeasureGenNs IsMultiplicativeSpectrumPoint W'
end
def polynomialRingsDef_2 {A B : Type} (X : Set A) (τ : A → B) (Z : Set B) : Set A := {x ∈ X | τ x ∈ Z}

theorem prime_spectrum_ideal_norm_ideal_le_lem_2 {A B : Type} {X : Set A} {τ : A → B} {ConvexMeasureGenNs IsMultiplicativeSpectrumPoint : Set A → Prop} {h_step_hyp_24814 h_step_hyp_682 : Set B → Prop} {S : Set B}
    (deriv_norm_integral_le_lem_2 : ∀ Z, h_step_hyp_24814 Z → ConvexMeasureGenNs (polynomialRingsDef_2 X τ Z)) (up : ∀ Y, ConvexMeasureGenNs Y → ∃ Z, h_step_hyp_24814 Z ∧ Z ⊆ S ∧ polynomialRingsDef_2 X τ Z = Y)
    (h : ∀ Z Z', h_step_hyp_24814 Z → h_step_hyp_24814 Z' → Z ⊆ S → polynomialRingsDef_2 X τ Z ⊆ polynomialRingsDef_2 X τ Z' → Z ⊆ Z') (e0 : h_step_hyp_24814 ∅) (un : ∀ Y Z, h_step_hyp_24814 Y → h_step_hyp_24814 Z → h_step_hyp_24814 (Y ∪ Z))
    (sp : ∀ Y, IsMultiplicativeSpectrumPoint Y ↔ ∃ T, h_step_hyp_682 T ∧ T ⊆ S ∧ Y = polynomialRingsDef_2 X τ T) (hS : h_step_hyp_682 S) (c0 : ∀ T, h_step_hyp_682 T → h_step_hyp_24814 T)
    (s0 : ∀ W, LinearRecurrenceNs128 h_step_hyp_24814 W → ∃ T, IsLeast {T | h_step_hyp_682 T ∧ W ⊆ T} T) (core_arithmetic_le_lem_3792 : ∀ W W', W ⊆ W' → IsHasSumEqPred h_step_hyp_24814 W ≤ IsHasSumEqPred h_step_hyp_24814 W')
    {V : Set B} (v1 : h_step_hyp_24814 V) (v2 : V ⊆ S) : {Y | CoreArithmeticNs112 ConvexMeasureGenNs IsMultiplicativeSpectrumPoint (polynomialRingsDef_2 X τ V) Y} ⊆ polynomialRingsDef_2 X τ '' {W | CoreArithmeticNs112 h_step_hyp_24814 h_step_hyp_682 V W} := by
  have mvpolyPolyDef_182 : ∀ {Z Z'}, Z ⊆ Z' → polynomialRingsDef_2 X τ Z ⊆ polynomialRingsDef_2 X τ Z' := fun u x m => ⟨m.1, u m.2⟩
  have lt : ∀ {Z Z'}, h_step_hyp_24814 Z → h_step_hyp_24814 Z' → Z ⊆ S → Z' ⊆ S → (polynomialRingsDef_2 X τ Z ⊂ polynomialRingsDef_2 X τ Z' ↔ Z ⊂ Z') := fun a b c d =>
    and_congr ⟨h _ _ a b c, mvpolyPolyDef_182⟩ (not_congr ⟨h _ _ b a d, mvpolyPolyDef_182⟩)
  have s1 : ∀ W, LinearRecurrenceNs128 h_step_hyp_24814 W → W ⊆ S → LinearRecurrenceNs128 ConvexMeasureGenNs (polynomialRingsDef_2 X τ W) := fun W w c =>
    ⟨deriv_norm_integral_le_lem_2 W w.1, by_contra fun u => w.2.1.elim fun x hx => h W ∅ w.1 e0 c (fun y m => (u ⟨y, m⟩).elim) hx, fun Y Z y z u => by
      obtain ⟨Y, core_arithmetic_le_lem_1694, -, rfl⟩ := up Y y
      obtain ⟨Z, matrix_linear_mem_lem_1776, -, rfl⟩ := up Z z
      exact (w.2.2 Y Z core_arithmetic_le_lem_1694 matrix_linear_mem_lem_1776 (h W _ w.1 (un _ _ core_arithmetic_le_lem_1694 matrix_linear_mem_lem_1776) c fun x m => ⟨m.1, (u m).imp (·.2) (·.2)⟩)).imp mvpolyPolyDef_182 mvpolyPolyDef_182⟩
  have s2 : ∀ Y, LinearRecurrenceNs128 ConvexMeasureGenNs Y → ∃ W, LinearRecurrenceNs128 h_step_hyp_24814 W ∧ W ⊆ S ∧ polynomialRingsDef_2 X τ W = Y := fun Y y => by
    obtain ⟨W, w, c, rfl⟩ := up Y y.1
    exact ⟨W, ⟨w, y.2.1.elim fun x m => ⟨_, m.2⟩, fun Y Z a b u => (y.2.2 _ _ (deriv_norm_integral_le_lem_2 Y a) (deriv_norm_integral_le_lem_2 Z b) fun x m =>
      (u m.2).imp (⟨m.1, ·⟩) (⟨m.1, ·⟩)).imp (h _ _ w a c) (h _ _ w b c)⟩, c, rfl⟩
  have matrixLinearDef_510 : ∀ Z, h_step_hyp_24814 Z → Z ⊆ S → IsHasSumEqPred ConvexMeasureGenNs (polynomialRingsDef_2 X τ Z) = IsHasSumEqPred h_step_hyp_24814 Z := fun Z z c => congrArg sSup (Set.ext fun n =>
    ⟨fun ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ => by
      choose W abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 using fun i => s2 _ (linear_recurrence_eq_lem_500 i).1
      exact ⟨W, fun i i' u => (lt (abelianHeightsDef_260 i).1 (abelianHeightsDef_260 i').1 (complexAnalyticDef_38 i) (complexAnalyticDef_38 i')).1 (by rw [complexAnalyticDef_128, complexAnalyticDef_128]; exact linear_recurrence_eq_lem_486 u),
        fun i => ⟨abelianHeightsDef_260 i, h _ _ (abelianHeightsDef_260 i).1 z (complexAnalyticDef_38 i) (by rw [complexAnalyticDef_128]; exact (linear_recurrence_eq_lem_500 i).2)⟩⟩,
    fun ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ => ⟨fun i => polynomialRingsDef_2 X τ (k i), fun i i' u => (lt (linear_recurrence_eq_lem_500 i).1.1 (linear_recurrence_eq_lem_500 i').1.1 ((linear_recurrence_eq_lem_500 i).2.trans c)
      ((linear_recurrence_eq_lem_500 i').2.trans c)).2 (linear_recurrence_eq_lem_486 u), fun i => ⟨s1 _ (linear_recurrence_eq_lem_500 i).1 ((linear_recurrence_eq_lem_500 i).2.trans c), mvpolyPolyDef_182 (linear_recurrence_eq_lem_500 i).2⟩⟩⟩)
  have polynomial_rings_prop_lem_664 : ∀ W, LinearRecurrenceNs128 h_step_hyp_24814 W → W ⊆ S → supp_coeff_eq_lem_16 ConvexMeasureGenNs IsMultiplicativeSpectrumPoint (polynomialRingsDef_2 X τ W) = supp_coeff_eq_lem_16 h_step_hyp_24814 h_step_hyp_682 W := fun W w c => by
    obtain ⟨T, ⟨t1, t2⟩, matrix_linear_le_lem_2088⟩ := s0 W w
    have coeffSumDef_6 : T ⊆ S := matrix_linear_le_lem_2088 ⟨hS, c⟩
    have a : IsLeast {n | ∃ Y, IsMultiplicativeSpectrumPoint Y ∧ polynomialRingsDef_2 X τ W ⊆ Y ∧ IsHasSumEqPred ConvexMeasureGenNs Y = n} (IsHasSumEqPred h_step_hyp_24814 T) :=
      ⟨⟨_, (sp _).2 ⟨T, t1, coeffSumDef_6, rfl⟩, mvpolyPolyDef_182 t2, matrixLinearDef_510 T (c0 T t1) coeffSumDef_6⟩, by
        rintro _ ⟨Y, y, wittMvpolyPolyDef_84, rfl⟩
        obtain ⟨T', u1, core_arithmetic_eq_lem_20322, rfl⟩ := (sp Y).1 y
        rw [matrixLinearDef_510 T' (c0 T' u1) core_arithmetic_eq_lem_20322]
        exact core_arithmetic_le_lem_3792 _ _ (matrix_linear_le_lem_2088 ⟨u1, h _ _ w.1 (c0 T' u1) c wittMvpolyPolyDef_84⟩)⟩
    have b : IsLeast {n | ∃ T, h_step_hyp_682 T ∧ W ⊆ T ∧ IsHasSumEqPred h_step_hyp_24814 T = n} (IsHasSumEqPred h_step_hyp_24814 T) :=
      ⟨⟨T, t1, t2, rfl⟩, by rintro _ ⟨T', u1, core_arithmetic_eq_lem_20322, rfl⟩; exact core_arithmetic_le_lem_3792 _ _ (matrix_linear_le_lem_2088 ⟨u1, core_arithmetic_eq_lem_20322⟩)⟩
    rw [supp_coeff_eq_lem_16, supp_coeff_eq_lem_16, a.csInf_eq, b.csInf_eq, matrixLinearDef_510 W w.1 c]
  intro Y y
  obtain ⟨W, w, c, rfl⟩ := s2 Y y.1
  refine ⟨W, ⟨w, h _ _ w.1 v1 c y.2.1, fun W' w' u u' => ?_⟩, rfl⟩
  rw [← polynomial_rings_prop_lem_664 W w c, ← polynomial_rings_prop_lem_664 W' w' (u'.trans v2)]
  exact y.2.2 _ (s1 W' w' (u'.trans v2)) ((lt w.1 w'.1 c (u'.trans v2)).2 u) (mvpolyPolyDef_182 u')

end PureShimuraBounds.B.PolynomialRingsNs632
