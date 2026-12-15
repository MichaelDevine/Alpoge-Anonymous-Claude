import Proofs.CoreArithmetic.CoreArithmeticNs2430WittSubspaceWeights

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

namespace CoreArithmeticNs2086

variable {n : ℕ} {σ B : Type}

theorem witt_subspace_le_lem_904 (a : Fin n → ℝ≥0) (i : Fin n) : core_arithmetic_eq_of_matrix_lem_476 a i = a i + core_arithmetic_eq_of_matrix_lem_476 a ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then a j else 0) =
      (if i = j then a j else 0) + if (i : ℕ) + 1 ≤ j then a j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have core_arithmetic_eq_lem_15176 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [core_arithmetic_eq_of_matrix_lem_476, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem convex_measure_eq_zero_lem_812 (a : Fin n → ℝ≥0) {l : ℕ} (h : n ≤ l) : core_arithmetic_eq_of_matrix_lem_476 a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

def coreArithmeticDef_972 (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (β : B) (l : ℕ) : ℝ≥0 :=
  core_arithmetic_eq_of_matrix_lem_476 (fun j => a (top β, j)) l - core_arithmetic_eq_of_matrix_lem_476 (fun j => a (bot β, j)) l

def polynomialRingsDef_610 [DecidableEq σ] [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  ∑ x : B × Fin n, coreArithmeticDef_972 top bot a x.1 x.2 • coreArithmeticDef_1952 (top x.1) (bot x.1) x.2

variable [DecidableEq σ] [Fintype B]

theorem core_arithmetic_eq_of_inj_lem_50 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : polynomialRingsDef_610 top bot a (top β, i) = coreArithmeticDef_972 top bot a β i := by
  simp only [polynomialRingsDef_610, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (β, i)]
  · simp [coreArithmeticDef_1952]
  · rintro ⟨β', j⟩ _ coeff_ne_zero_of_val_lem
    simp only [coreArithmeticDef_1952]
    rw [ite_eq_right, ite_eq_right, mul_zero]
    · rintro ⟨h, _⟩
      exact Sum.inl_ne_inr (@hinj (.inl β) (.inr β') h)
    · rintro ⟨h, hj⟩
      have hb : β = β' := Sum.inl_injective (@hinj (.inl β) (.inl β') h)
      exact coeff_ne_zero_of_val_lem (by rw [← hb, ← hj])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem core_arithmetic_eq_of_inj_lem_70 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : polynomialRingsDef_610 top bot a (bot β, i) = coreArithmeticDef_972 top bot a β ((i : ℕ) + 1) := by
  classical
  simp only [polynomialRingsDef_610, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h_abs_hyp_36 : ∀ x : B × Fin n, coreArithmeticDef_972 top bot a x.1 x.2 * coreArithmeticDef_1952 (top x.1) (bot x.1) x.2 (bot β, i) =
      if x.1 = β ∧ (i : ℕ) + 1 = x.2 then coreArithmeticDef_972 top bot a β ((i : ℕ) + 1) else 0 := by
    rintro ⟨β', j⟩
    simp only [coreArithmeticDef_1952]
    rw [ite_eq_right (fun h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h.1.symm))]
    by_cases h : β' = β ∧ (i : ℕ) + 1 = j
    · obtain ⟨rfl, hj⟩ := h
      simp [hj]
    · rw [ite_eq_right h, ite_eq_right, mul_zero]
      rintro ⟨hb, hj⟩
      exact h ⟨Sum.inr_injective (@hinj (.inr β') (.inr β) hb.symm), hj⟩
  simp only [h_abs_hyp_36]
  by_cases hn : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (β, ⟨(i : ℕ) + 1, hn⟩)]
    · simp
    · rintro ⟨β', j⟩ _ coeff_ne_zero_of_val_lem
      rw [ite_eq_right]
      rintro ⟨rfl, hj⟩
      exact coeff_ne_zero_of_val_lem (by rw [Prod.mk.injEq]; exact ⟨rfl, Fin.ext hj.symm⟩)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, coreArithmeticDef_972, convex_measure_eq_zero_lem_812 _ (by omega), convex_measure_eq_zero_lem_812 _ (by omega), tsub_zero]
    rintro ⟨β', j⟩ _
    rw [ite_eq_right]
    rintro ⟨_, hj⟩
    have := j.isLt
    omega

theorem core_arithmetic_eq_zero_lem_850 (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (r : σ) (hr : ∀ β, r ≠ top β ∧ r ≠ bot β)
    (i : Fin n) : polynomialRingsDef_610 top bot a (r, i) = 0 := by
  simp only [polynomialRingsDef_610, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [coreArithmeticDef_1952]
  rw [ite_eq_right (fun h => (hr x.1).1 h.1), ite_eq_right (fun h => (hr x.1).2 h.1), mul_zero]

theorem polynomial_rings_le_lem_502 {x y : Fin n → ℝ≥0} (hI : IsConvexMeasureLePred8 x y) (i : Fin n) :
    core_arithmetic_eq_of_matrix_lem_476 x i - core_arithmetic_eq_of_matrix_lem_476 y i ≤ x i ∧ x i - (core_arithmetic_eq_of_matrix_lem_476 x i - core_arithmetic_eq_of_matrix_lem_476 y i) = core_arithmetic_eq_of_matrix_lem_476 y i - core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) ∧
    core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) - core_arithmetic_eq_of_matrix_lem_476 y ((i : ℕ) + 1) ≤ y i ∧
    y i - (core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) - core_arithmetic_eq_of_matrix_lem_476 y ((i : ℕ) + 1)) = core_arithmetic_eq_of_matrix_lem_476 y i - core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) := by
  obtain ⟨h1, -, h3⟩ := hI i
  obtain ⟨h_eq_hyp_8490, -, -⟩ := hI ((i : ℕ) + 1)
  have hx := witt_subspace_le_lem_904 x i
  have hy := witt_subspace_le_lem_904 y i
  have r1 : ((core_arithmetic_eq_of_matrix_lem_476 x i - core_arithmetic_eq_of_matrix_lem_476 y i : ℝ≥0) : ℝ) = core_arithmetic_eq_of_matrix_lem_476 x i - core_arithmetic_eq_of_matrix_lem_476 y i := NNReal.coe_sub h1
  have r2 : ((core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) - core_arithmetic_eq_of_matrix_lem_476 y ((i : ℕ) + 1) : ℝ≥0) : ℝ) = core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) - core_arithmetic_eq_of_matrix_lem_476 y ((i : ℕ) + 1) :=
    NNReal.coe_sub h_eq_hyp_8490
  have matrix_linear_le_lem_238 : ((core_arithmetic_eq_of_matrix_lem_476 y i - core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) : ℝ≥0) : ℝ) = core_arithmetic_eq_of_matrix_lem_476 y i - core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) := NNReal.coe_sub h3
  have hx' : (core_arithmetic_eq_of_matrix_lem_476 x i : ℝ) = x i + core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) := by rw [hx, NNReal.coe_add]
  have hy' : (core_arithmetic_eq_of_matrix_lem_476 y i : ℝ) = y i + core_arithmetic_eq_of_matrix_lem_476 y ((i : ℕ) + 1) := by rw [hy, NNReal.coe_add]
  have h_eq_hyp_9622 : (core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) : ℝ) ≤ core_arithmetic_eq_of_matrix_lem_476 y i := NNReal.coe_le_coe.mpr h3
  have h_step_hyp_18510 : (core_arithmetic_eq_of_matrix_lem_476 y ((i : ℕ) + 1) : ℝ) ≤ core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) := NNReal.coe_le_coe.mpr h_eq_hyp_8490
  have l1 : core_arithmetic_eq_of_matrix_lem_476 x i - core_arithmetic_eq_of_matrix_lem_476 y i ≤ x i := by
    rw [← NNReal.coe_le_coe, r1]; linarith
  have core_arithmetic_le_lem_1308 : core_arithmetic_eq_of_matrix_lem_476 x ((i : ℕ) + 1) - core_arithmetic_eq_of_matrix_lem_476 y ((i : ℕ) + 1) ≤ y i := by
    rw [← NNReal.coe_le_coe, r2]; linarith
  refine ⟨l1, ?_, core_arithmetic_le_lem_1308, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_sub l1, r1, matrix_linear_le_lem_238]; linarith
  · apply NNReal.eq
    rw [NNReal.coe_sub core_arithmetic_le_lem_1308, r2, matrix_linear_le_lem_238]; linarith

theorem core_arithmetic_le_of_inj_lem_2 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, IsConvexMeasureLePred8 (fun i => a (top β, i)) fun i => a (bot β, i)) : polynomialRingsDef_610 top bot a ≤ a := by
  rintro ⟨r, i⟩
  by_cases h : ∃ β, r = top β ∨ r = bot β
  · obtain ⟨β, rfl | rfl⟩ := h
    · rw [core_arithmetic_eq_of_inj_lem_50 top bot hinj]
      exact (polynomial_rings_le_lem_502 (hI β) i).1
    · rw [core_arithmetic_eq_of_inj_lem_70 top bot hinj]
      exact (polynomial_rings_le_lem_502 (hI β) i).2.2.1
  · push Not at h
    rw [core_arithmetic_eq_zero_lem_850 top bot a r h]
    simp

theorem core_arithmetic_eq_of_inj_lem_52 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, IsConvexMeasureLePred8 (fun i => a (top β, i)) fun i => a (bot β, i)) (β : B) (i : Fin n) :
    (a - polynomialRingsDef_610 top bot a) (top β, i) = (a - polynomialRingsDef_610 top bot a) (bot β, i) := by
  rw [Pi.sub_apply, Pi.sub_apply, core_arithmetic_eq_of_inj_lem_50 top bot hinj, core_arithmetic_eq_of_inj_lem_70 top bot hinj]
  exact (polynomial_rings_le_lem_502 (hI β) i).2.1.trans (polynomial_rings_le_lem_502 (hI β) i).2.2.2.symm

end CoreArithmeticNs2086

open CoreArithmeticNs2086

theorem core_arithmetic_exists_lem_1326 : CoreArithmeticNs2086 := by
  intro h_step_hyp_45620 h_le_hyp_1532 h_step_hyp_29370 h_step_hyp_42394 h_step_hyp_18454 h_step_hyp_3012 h_step_hyp_54214 h_step_hyp_30600 h_ne_zero_hyp_354 p _ _ W n ζ ξ κ hn hp2 h_step_hyp_10822 h_step_hyp_61142 h_le_hyp_5486 h_step_hyp_46990 h_step_hyp_45492
  refine h_step_hyp_45620 p W n ξ κ ζ h_step_hyp_46990 (h_le_hyp_1532 p W n ξ κ ζ h_step_hyp_46990 ?_)
  intro A σ B _ _ _ _ _ Z w a top bot k N s hU hF hinj hI hN hs
  classical
  have matrix_linear_le_lem_796 : ∀ x : B × Fin n, ∃ c, MatrixZmodStruct2 ξ κ Z w top bot N s a
      (coreArithmeticDef_972 top bot a x.1 x.2 • coreArithmeticDef_1952 (top x.1) (bot x.1) x.2) c := by
    rintro ⟨β, j⟩
    have coeff_ne_zero_of_val_lem : top β ≠ bot β := fun h => Sum.inl_ne_inr (@hinj (.inl β) (.inr β) h)
    obtain ⟨c, hc⟩ := h_step_hyp_54214 h_ne_zero_hyp_354 p W n ζ ξ κ hn hp2 h_step_hyp_10822 h_step_hyp_61142 h_le_hyp_5486 h_step_hyp_46990
      (h_step_hyp_3012 h_ne_zero_hyp_354 h_step_hyp_30600 p W n ζ ξ κ hn hp2 h_step_hyp_10822 h_step_hyp_61142 h_le_hyp_5486 h_step_hyp_46990 h_step_hyp_45492) Z w (top β) (bot β) j
      (insert ((s.coeff 0 : MatrixLinearNs370.AlgClosureLoc6 p)) (Finset.univ.image fun v => ((N v : WittSubspaceNs46 p).coeff 0 : MatrixLinearNs370.AlgClosureLoc6 p)))
      coeff_ne_zero_of_val_lem hU hF
    exact ⟨_, h_step_hyp_18454 p W n ξ κ ζ h_step_hyp_46990 Z w top bot k N s a β j _ c hU hF hinj hI hc⟩
  choose c hc using matrix_linear_le_lem_796
  have hsum : ∀ S : Finset (B × Fin n), ∃ d, MatrixZmodStruct2 ξ κ Z w top bot N s a
      (∑ x ∈ S, coreArithmeticDef_972 top bot a x.1 x.2 • coreArithmeticDef_1952 (top x.1) (bot x.1) x.2 + (a - polynomialRingsDef_610 top bot a)) d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, zero_add]
      exact ⟨_, h_step_hyp_42394 p W n ξ κ ζ h_step_hyp_46990 Z w top bot k N s a _ hU hF hinj (core_arithmetic_eq_of_inj_lem_52 top bot hinj a hI)⟩
    | insert x S hx ih =>
      obtain ⟨d, hd⟩ := ih
      rw [Finset.sum_insert hx, add_assoc]
      exact ⟨_, h_step_hyp_29370 p W n ξ κ ζ h_step_hyp_46990 Z w top bot k N s a _ _ _ _ hU hF hinj hN (hc x) hd⟩
  obtain ⟨d, hd⟩ := hsum Finset.univ
  rw [← polynomialRingsDef_610, add_tsub_cancel_of_le (core_arithmetic_le_of_inj_lem_2 top bot hinj a hI)] at hd
  exact ⟨d, hd⟩

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
