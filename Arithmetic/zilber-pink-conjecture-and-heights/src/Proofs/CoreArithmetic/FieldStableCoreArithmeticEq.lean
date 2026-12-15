module
public import Proofs.CoreArithmetic.FieldCoreArithmeticStable
public import Proofs.WittSubspace.FieldWittSubspaceExists

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

section h_step_hyp_40676
variable {R : Type} [CommRing R] {M : CoreArithmeticNs3730.{0} R} {ι : Type} [Fintype ι]

theorem core_arithmetic_eq_lem_2972 (A B : M.toCoreArithmeticNs170.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  have h := M.rel_map (1 : Matrix ι ι R) A B
  simpa only [CoreArithmeticNs170.Sub.matrix_eq_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_2506] using h

theorem core_arithmetic_le_lem_4302 {A A' : M.toCoreArithmeticNs170.Sub ι} (h : A ≤ A') (B : M.toCoreArithmeticNs170.Sub ι) : M.rel A B ≤ M.rel A' B := by
  calc M.rel A B ≤ M.rel A A' + M.rel A' B := M.convex_measure_le_lem_2974 A A' B
    _ = M.rel A' B := by rw [M.convex_measure_eq_zero_lem_766 h, zero_add]

theorem core_arithmetic_le_lem_2124 (A : M.toCoreArithmeticNs170.Sub ι) {B B' : M.toCoreArithmeticNs170.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  calc M.rel A B' ≤ M.rel A B + M.rel B B' := M.convex_measure_le_lem_2974 A B B'
    _ = M.rel A B := by rw [M.convex_measure_eq_zero_lem_766 h, add_zero]

theorem core_arithmetic_le_lem_2424 (A A' B : M.toCoreArithmeticNs170.Sub ι) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B := by
  rw [← core_arithmetic_eq_lem_2972 (A ⊔ A') B, sup_assoc, M.rel_add (le_sup_right : B ≤ A' ⊔ B) le_sup_right,
    core_arithmetic_eq_lem_2972, core_arithmetic_eq_lem_2972]
  exact add_le_add (core_arithmetic_le_lem_2124 A le_sup_right) le_rfl

theorem core_arithmetic_le_lem_4462 (A B B' : M.toCoreArithmeticNs170.Sub ι) : M.rel A (B ⊓ B') ≤ M.rel A B + M.rel A B' := by
  rw [← M.prop_fld_2318 A (B ⊓ B')]
  calc M.rel A (A ⊓ (B ⊓ B')) ≤ M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ (B ⊓ B')) := M.convex_measure_le_lem_2974 _ _ _
    _ = M.rel A B + M.rel (A ⊓ B) B' := by rw [M.prop_fld_2318, ← inf_assoc, M.prop_fld_2318]
    _ ≤ M.rel A B + M.rel A B' := add_le_add le_rfl (core_arithmetic_le_lem_4302 inf_le_left B')

theorem core_arithmetic_le_lem_5056 (A : M.toCoreArithmeticNs170.Sub ι) {B C : M.toCoreArithmeticNs170.Sub ι} (h : B ≤ C) : M.rel (A ⊔ B) C = M.rel A C := by
  rw [← core_arithmetic_eq_lem_2972 (A ⊔ B) C, sup_assoc, sup_eq_right.2 h, core_arithmetic_eq_lem_2972]

end h_step_hyp_40676

theorem core_arithmetic_eq_lem_20150 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {ι : Type} [Fintype ι] {a c : M.Sub ι} (b : M.Sub ι)
    (h : a ≤ c) : (a ⊔ b) ⊓ c = a ⊔ b ⊓ c := by
  apply Subtype.ext
  simp only [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_200]
  exact sup_inf_assoc_of_le _ (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 h)

section Stable
variable (T : Closed2) (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ]

theorem core_arithmetic_prop_lem_3068 {S S' : T.Sub (κ × D)} (h : IsMatrixLePred38 T ω S) (h' : IsMatrixLePred38 T ω S') :
    IsMatrixLePred38 T ω (S ⊔ S') := fun a => by
  unfold matrixDef_708 matrixMatrixDef_244 at *
  rw [CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2]
  exact sup_le_sup (h a) (h' a)

theorem core_arithmetic_prop_lem_2604 {S S' : T.Sub (κ × D)} (h : IsMatrixLePred38 T ω S) (h' : IsMatrixLePred38 T ω S') :
    IsMatrixLePred38 T ω (S ⊓ S') := fun a => by
  unfold matrixDef_708 matrixMatrixDef_244 at *
  exact le_inf ((CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_left).trans (h a)) ((CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_right).trans (h' a))

theorem core_arithmetic_eq_lem_18780 : IsMatrixLePred38 T ω (⊥ : T.Sub (κ × D)) := fun a => by
  unfold matrixDef_708 matrixMatrixDef_244; rw [CoreArithmeticNs170.Sub.matrix_eq_lem_58]

end Stable

namespace CoreArithmeticStableNs
variable {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ} (h_ne_hyp_174 : CoreArithmeticStableNs T ω f) {κ : Type} [Fintype κ]

theorem core_arithmetic_exists_lem_1260 [DecidableEq κ] (A : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ) : IsMatrixLePred38 T ω (h_ne_hyp_174.J κ A) :=
  (h_ne_hyp_174.prop_fld_1138 (h_ne_hyp_174.J κ A)).1 ⟨A, rfl⟩

theorem core_arithmetic_exists_lem_1090 [DecidableEq κ] {S : T.Sub (κ × D)} (h : IsMatrixLePred38 T ω S) : ∃ A, h_ne_hyp_174.J κ A = S :=
  (h_ne_hyp_174.prop_fld_1138 S).2 h

theorem core_arithmetic_eq_lem_650 (A B : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ) : h_ne_hyp_174.J κ (A ⊔ B) = h_ne_hyp_174.J κ A ⊔ h_ne_hyp_174.J κ B := by
  classical
  obtain ⟨X, hX⟩ := h_ne_hyp_174.core_arithmetic_exists_lem_1090 (core_arithmetic_prop_lem_3068 T ω (h_ne_hyp_174.core_arithmetic_exists_lem_1260 A) (h_ne_hyp_174.core_arithmetic_exists_lem_1260 B))
  apply le_antisymm
  · rw [← hX]
    refine (h_ne_hyp_174.J κ).le_iff_le.2 (sup_le ((h_ne_hyp_174.J κ).le_iff_le.1 ?_) ((h_ne_hyp_174.J κ).le_iff_le.1 ?_)) <;> rw [hX]
    exacts [le_sup_left, le_sup_right]
  · exact sup_le ((h_ne_hyp_174.J κ).monotone le_sup_left) ((h_ne_hyp_174.J κ).monotone le_sup_right)

theorem core_arithmetic_eq_lem_17202 (A B : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ) : h_ne_hyp_174.J κ (A ⊓ B) = h_ne_hyp_174.J κ A ⊓ h_ne_hyp_174.J κ B := by
  classical
  obtain ⟨X, hX⟩ := h_ne_hyp_174.core_arithmetic_exists_lem_1090 (core_arithmetic_prop_lem_2604 T ω (h_ne_hyp_174.core_arithmetic_exists_lem_1260 A) (h_ne_hyp_174.core_arithmetic_exists_lem_1260 B))
  apply le_antisymm
  · exact le_inf ((h_ne_hyp_174.J κ).monotone inf_le_left) ((h_ne_hyp_174.J κ).monotone inf_le_right)
  · rw [← hX]
    refine (h_ne_hyp_174.J κ).le_iff_le.2 (le_inf ((h_ne_hyp_174.J κ).le_iff_le.1 ?_) ((h_ne_hyp_174.J κ).le_iff_le.1 ?_)) <;> rw [hX]
    exacts [inf_le_left, inf_le_right]

theorem core_arithmetic_eq_lem_368 : h_ne_hyp_174.J κ ⊥ = ⊥ := by
  classical
  obtain ⟨X, hX⟩ := h_ne_hyp_174.core_arithmetic_exists_lem_1090 (core_arithmetic_eq_lem_18780 T ω (κ := κ))
  exact le_antisymm (((h_ne_hyp_174.J κ).monotone bot_le).trans hX.le) bot_le

open Classical in
def IsIdealPrimeIffPred4 (S : T.Sub (κ × D)) : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ := if h : ∃ A, h_ne_hyp_174.J κ A = S then h.choose else ⊥

theorem core_arithmetic_eq_lem_3298 [DecidableEq κ] {S : T.Sub (κ × D)} (h : IsMatrixLePred38 T ω S) : h_ne_hyp_174.J κ (h_ne_hyp_174.IsIdealPrimeIffPred4 S) = S := by
  have h' := h_ne_hyp_174.core_arithmetic_exists_lem_1090 h
  unfold IsIdealPrimeIffPred4
  rw [dif_pos h']
  exact h'.choose_spec

theorem tensor_liouville_eq_of_matrix_lem_4 (hf : 0 < f) (A B : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ) :
    h_ne_hyp_174.Q.rel A B = (f : ℝ≥0∞)⁻¹ * T.rel (h_ne_hyp_174.J κ A) (h_ne_hyp_174.J κ B) := by
  have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
  rw [h_ne_hyp_174.prop_fld_1316, ← mul_assoc, ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top f), one_mul]

theorem core_arithmetic_iff_lem_208 (hf : 0 < f) (A B : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ) :
    h_ne_hyp_174.Q.rel A B ≠ ∞ ↔ T.rel (h_ne_hyp_174.J κ A) (h_ne_hyp_174.J κ B) ≠ ∞ := by
  have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
  rw [h_ne_hyp_174.prop_fld_1316]
  constructor
  · intro h
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) h
  · intro h h'
    exact h (by rw [h', ENNReal.mul_top h0])

theorem tendsto_eq_lem_432 {α : Type} {l : Filter α} (hf : 0 < f) (A B : α → h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ)
    (h : Tendsto (fun a => T.rel (h_ne_hyp_174.J κ (A a)) (h_ne_hyp_174.J κ (B a))) l (𝓝 0)) :
    Tendsto (fun a => h_ne_hyp_174.Q.rel (A a) (B a)) l (𝓝 0) := by
  simp_rw [h_ne_hyp_174.tensor_liouville_eq_of_matrix_lem_4 hf]
  have := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.inv_ne_top.2 (show (f : ℝ≥0∞) ≠ 0 by exact_mod_cast hf.ne')))
  simpa using this

end CoreArithmeticStableNs

end AnalyticZeroFree.Field
