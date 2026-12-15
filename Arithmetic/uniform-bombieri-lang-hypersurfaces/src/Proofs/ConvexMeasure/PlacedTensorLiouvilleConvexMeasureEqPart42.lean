module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleLinIndepDet
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureExistsPart5
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExtendCoreArithmeticLePart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs170 CoreArithmeticNs170.Sub
namespace ConvexMeasureNs2026.ConvexMeasureNs2024
variable {K : Type} [Field K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

theorem convex_measure_eq_lem_6022 (c : ConvexMeasureNs20 M) (a b : ℕ) : ((c.smul a).smul b).z = (c.smul (b * a)).z := by
  rw [matrix_linear_eq_lem_13718, matrix_linear_eq_lem_13718, matrix_linear_eq_lem_13718, ← mul_smul, Nat.cast_mul]
theorem convex_measure_eq_lem_1818 (c : ConvexMeasureNs20 M) (a b : ℕ) : ((c.smul a).smul b).z' = (c.smul (b * a)).z' := by
  rw [matrix_linear_ne_zero_lem_238, matrix_linear_ne_zero_lem_238, matrix_linear_ne_zero_lem_238, ← mul_smul, Nat.cast_mul]

def convexMeasureDef_212 (Λ : ConvexMeasureNs412 K) (f : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) (𝔟 : MatrixLinearNs1896 M) : M.Sub Unit :=
  𝔟.convexMeasureDef_436 (matrixDef_26 (Λ.matrix_linear_exists_of_poly_lem f s)) c

theorem convex_measure_eq_lem_2452 {f : ℕ} {s : OnePoint K} {c c' : ConvexMeasureNs20 M} (𝔟 : MatrixLinearNs1896 M) (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    convexMeasureDef_212 Λ f s c' 𝔟 = convexMeasureDef_212 Λ f s c 𝔟 := matrix_linear_eq_lem_7520 (lin_indep_det_exists_of_matrix_lem _) 𝔟 hz hz'

theorem convex_measure_eq_lem_1190 (f : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) (𝔟 : MatrixLinearNs1896 M) :
    convexMeasureDef_212 Λ f s (c.smul (Λ.q ^ 0)) 𝔟 = convexMeasureDef_212 Λ f s c 𝔟 :=
  convex_measure_eq_lem_2452 𝔟 (by simp [matrix_linear_eq_lem_13718]) (by simp [matrix_linear_ne_zero_lem_238])

theorem convex_measure_eq_lem_3724 (f : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) (𝔟 : MatrixLinearNs1896 M) :
    convexMeasureDef_212 Λ (f + 1) s (c.smul Λ.q) (𝔟.pull Λ) = convexMeasureDef_212 Λ f s c 𝔟 := by
  rw [convexMeasureDef_212, MatrixLinearNs1896.matrix_linear_eq_lem_8500, Λ.abs_eq_lem_1388, convexMeasureDef_212]

variable [Infinite K]

theorem convex_measure_prop_lem_20 (f k : ℕ) (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) : ∃ h_step_hyp_22880 h', ConvexMeasureNs1758.gen Λ (f + k) h_step_hyp_22880 h' = ConvexMeasureNs1758.gen Λ f 𝔟 h ∧
    ∀ s c, convexMeasureDef_212 Λ (f + k) s (c.smul (Λ.q ^ k)) h_step_hyp_22880 = convexMeasureDef_212 Λ f s c 𝔟 := by
  induction k with
  | zero => exact ⟨𝔟, h, rfl, fun s c => convex_measure_eq_lem_1190 f s c 𝔟⟩
  | succ k ih =>
    obtain ⟨h_step_hyp_22880, h', e, e'⟩ := ih
    rw [← Nat.add_assoc]
    refine ⟨h_step_hyp_22880.pull Λ, (h_step_hyp_22880.combinatorics_graph_eq_lem_660 Λ).2.1.2 h', by rw [ConvexMeasureNs1758.inj_eq_lem_528 _ h', e], fun s c => ?_⟩
    rw [← e', ← convex_measure_eq_lem_3724 (f + k) s]
    exact convex_measure_eq_lem_2452 _ (by rw [convex_measure_eq_lem_6022, pow_succ']) (by rw [convex_measure_eq_lem_1818, pow_succ'])

def InjSurjStruct (Λ : ConvexMeasureNs412 K) (M : ConvexMeasureNs826.{0} K) (j : ℕ) : Set (ConvexMeasureNs1758 Λ M) := {x | ∃ i 𝔟 h, x = ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h}

theorem convex_measure_mem_lem_114 (j : ℕ) (x : ConvexMeasureNs1758 Λ M) : x ∈ ConvexMeasureNs2062.core_arithmetic_eq_lem_154 (InjSurjStruct Λ M j) := fun ε hε => by
  obtain ⟨f, 𝔟, h, sum_ne_zero_of_abs_lem⟩ := x.2 _ (half_pos hε)
  obtain ⟨h_step_hyp_22880, h', e, -⟩ := convex_measure_prop_lem_20 (Λ := Λ) f j 𝔟 h
  rw [Nat.add_comm] at e
  exact ⟨ConvexMeasureNs1758.gen Λ f 𝔟 h, ⟨f, h_step_hyp_22880, h', e.symm⟩,
    ((ConvexMeasureNs1758.convex_measure_iff_lem_326 x (ConvexMeasureNs1758.gen Λ f 𝔟 h) _).2 sum_ne_zero_of_abs_lem).trans_lt (half_lt_self hε)⟩

private theorem convex_measure_le_lem_2310 (f : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) (h' : h_step_hyp_22880.ConvexMeasureNs128) :
    ConvexMeasureNs2062.rel (convexMeasureDef_212 Λ f s c 𝔟) (convexMeasureDef_212 Λ f s c h_step_hyp_22880) ≤ ConvexMeasureNs2062.rel (ConvexMeasureNs1758.gen Λ f 𝔟 h) (ConvexMeasureNs1758.gen Λ f h_step_hyp_22880 h') := by
  have le : convexMeasureDef_212 Λ f s c (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880) ≤ convexMeasureDef_212 Λ f s c 𝔟 ⊓ convexMeasureDef_212 Λ f s c h_step_hyp_22880 :=
    le_inf (MatrixLinearNs1896.matrix_linear_le_of_matrix_lem_82 c (MatrixLinearNs1896.convex_measure_iff_lem.2 fun _ => inf_le_left)) (MatrixLinearNs1896.matrix_linear_le_of_matrix_lem_82 c (MatrixLinearNs1896.convex_measure_iff_lem.2 fun _ => inf_le_right))
  have := ConvexMeasureNs826.core_arithmetic_le_lem_1328 le
  rw [convexMeasureDef_212, MatrixLinearNs1896.matrix_eq_of_det_lem_4 (lin_indep_det_exists_of_matrix_lem _)] at this
  rw [ConvexMeasureNs2062.rel, ConvexMeasureNs2062.rel, ← ConvexMeasureNs1758.convex_measure_eq_lem_492, ConvexMeasureNs1758.convex_measure_eq_lem_2384, ConvexMeasureNs1758.convex_measure_eq_lem_2384, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920]
  rw [convexMeasureDef_212, MatrixLinearNs1896.matrix_eq_of_det_lem_4 (lin_indep_det_exists_of_matrix_lem _), ← convexMeasureDef_212]
  linarith

structure ConvexMeasureNs1700 (j : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) (F : ConvexMeasureNs1758 Λ M →o M.Sub Unit) : Prop where
  val : ∀ x, val (F x) = val x
  gen : ∀ i 𝔟 h, F (ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h) = convexMeasureDef_212 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟

theorem convex_measure_eq_lem_7318 (j : ℕ) (s : OnePoint K) (c : ConvexMeasureNs20 M) : ∃ F : ConvexMeasureNs1758 Λ M →o M.Sub Unit, ConvexMeasureNs1700 j s c F := by
  let P : ConvexMeasureNs1758 Λ M → M.Sub Unit → Prop := fun x S =>
    ∃ i 𝔟 h, x = ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h ∧ S = convexMeasureDef_212 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟
  have lift : ∀ {i 𝔟 h} (k : ℕ), ∃ h_step_hyp_22880 h', ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h = ConvexMeasureNs1758.gen Λ (j + (i + k)) h_step_hyp_22880 h' ∧
      convexMeasureDef_212 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟 = convexMeasureDef_212 Λ (j + (i + k)) s (c.smul (Λ.q ^ (i + k))) h_step_hyp_22880 := by
    intro i 𝔟 h k
    obtain ⟨h_step_hyp_22880, h', e, e'⟩ := convex_measure_prop_lem_20 (Λ := Λ) (j + i) k 𝔟 h
    refine ⟨h_step_hyp_22880, h', by rw [← e, Nat.add_assoc], ?_⟩
    rw [← e', Nat.add_assoc]
    exact convex_measure_eq_lem_2452 _ (by rw [convex_measure_eq_lem_6022, pow_add, mul_comm]) (by rw [convex_measure_eq_lem_1818, pow_add, mul_comm])
  refine (ConvexMeasureNs2062.core_arithmetic_eq_lem_14648 (P := P) ?_ ?_ ?_).imp fun F hF =>
    ⟨hF.2, fun i 𝔟 h => hF.1 _ _ ⟨i, 𝔟, h, rfl, rfl⟩⟩
  · rintro _ _ _ _ ⟨i, 𝔟, h, rfl, rfl⟩ ⟨k, h_step_hyp_22880, h', rfl, rfl⟩
    obtain ⟨𝔠, _, e₁, e₂⟩ := lift (i := i) (h := h) k
    obtain ⟨h_step_hyp_32358, _, e₁', e₂'⟩ := lift (i := k) (h := h') i
    rw [e₁, e₂, e₁', e₂', Nat.add_comm k i]
    exact convex_measure_le_lem_2310 _ _ _ _ _
  · intro x ε hε
    obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, sum_ne_zero_of_abs_lem⟩ := convex_measure_mem_lem_114 j x ε hε
    exact ⟨_, ⟨_, i, 𝔟, h, rfl, rfl⟩, sum_ne_zero_of_abs_lem⟩
  · rintro _ _ ⟨i, 𝔟, h, rfl, rfl⟩
    rw [ConvexMeasureNs1758.convex_measure_eq_lem_2384, ConvexMeasureNs826.convex_measure_eq_lem_1920, convexMeasureDef_212, MatrixLinearNs1896.matrix_eq_of_det_lem_4 (lin_indep_det_exists_of_matrix_lem _)]

theorem convex_measure_eq_of_mono_lem_12 (j : ℕ) {L : Type*} [CoreArithmeticExtendNs4 L] {F G : ConvexMeasureNs1758 Λ M → L} (hF : Monotone F) (hG : Monotone G)
    (zmodDef_286 : ∀ x, val (F x) = val x) (h_step_hyp_33472 : ∀ x, val (G x) = val x)
    (h : ∀ i 𝔟 h, F (ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h) = G (ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h)) (x : ConvexMeasureNs1758 Λ M) : F x = G x :=
  ConvexMeasureNs2062.core_arithmetic_eq_lem_12112 (convex_measure_mem_lem_114 j) (ConvexMeasureNs2062.core_arithmetic_le_of_matrix_lem_52 hF zmodDef_286) (ConvexMeasureNs2062.core_arithmetic_le_of_matrix_lem_52 hG h_step_hyp_33472)
    (by rintro _ ⟨i, 𝔟, h', rfl⟩; exact h i 𝔟 h') x

theorem core_arithmetic_eq_lem_2462 (f : ℕ) (S : M.Sub Unit) : ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ S = ConvexMeasureNs1758.gen Λ f (MatrixLinearNs1896.const S) (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 S).1 :=
  ConvexMeasureNs1758.ext fun _ => (MatrixLinearNs1896.convex_measure_eq_lem_1444 S _).symm

namespace ConvexMeasureNs1700
variable {j : ℕ} {s : OnePoint K} {c : ConvexMeasureNs20 M} {F : ConvexMeasureNs1758 Λ M →o M.Sub Unit} (hF : ConvexMeasureNs1700 j s c F)
include hF

theorem cont_le_lem_22 (x y : ConvexMeasureNs1758 Λ M) : ConvexMeasureNs2062.convexMeasureDef_34 (F x) (F y) ≤ ConvexMeasureNs2062.convexMeasureDef_34 x y := ConvexMeasureNs2062.core_arithmetic_le_of_matrix_lem_52 F.mono hF.val x y

theorem top : F ⊤ = ⊤ := CoreArithmeticExtendNs4.convex_measure_le_lem_2720 ((hF.val ⊤).trans ConvexMeasureNs1758.sum_mem_lem_2074).ge

theorem IsWittSubspaceLePred2 : F ⊥ = ⊥ := FilteredRingGrading.convex_measure_eq_lem_2476 F hF.val

theorem convex_measure_eq_lem_7670 (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) : F (ConvexMeasureNs1758.gen Λ j 𝔟 h) = convexMeasureDef_212 Λ j s c 𝔟 :=
  (hF.gen 0 𝔟 h).trans (convex_measure_eq_lem_1190 j s c 𝔟)

theorem IsAbelianHeightsLePred24 (S : M.Sub Unit) : F (ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ S) = c.convexMeasureDef_810 Unit S := by
  rw [core_arithmetic_eq_lem_2462 j, hF.convex_measure_eq_lem_7670, convexMeasureDef_212, MatrixLinearNs1896.matrix_linear_eq_of_det_lem_38 (lin_indep_det_exists_of_matrix_lem _)]

theorem convex_measure_le_lem_2618 (i : ℕ) (S : M.Sub Unit) : (c.smul (Λ.q ^ i)).convexMeasureDef_810 Unit S = c.convexMeasureDef_810 Unit S := by
  rw [← hF.IsAbelianHeightsLePred24, core_arithmetic_eq_lem_2462 (j + i), hF.gen, convexMeasureDef_212, MatrixLinearNs1896.matrix_linear_eq_of_det_lem_38 (lin_indep_det_exists_of_matrix_lem _)]

theorem convex_measure_le_lem_2848 {A : M.Sub Unit} (hA : FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' A) {x : ConvexMeasureNs1758 Λ M} (hx : x ≤ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A) : F x ≤ A :=
  (F.mono hx).trans_eq ((hF.IsAbelianHeightsLePred24 A).trans (c.convex_measure_eq_lem_7164 hA))
end ConvexMeasureNs1700

end ConvexMeasureNs2026.ConvexMeasureNs2024
end PlacedTensorLiouville
