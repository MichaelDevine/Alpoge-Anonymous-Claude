module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticNs3730

@[expose] public section

open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1682

variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R}

structure PolynomialRingsNs34 (l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ) : Prop where
  mono : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → l A ≤ l B
  matrix_fld_30 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    l A = l (A ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) + l (A.map t)

namespace PolynomialRingsNs34
variable {l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ} (h : PolynomialRingsNs34 l) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem IsWittSubspaceLePred2 : l (⊥ : M.Sub ι) = 0 := by
  have := h.matrix_fld_30 (0 : Matrix ι ι R) ⊥
  rw [bot_inf_eq, CoreArithmeticNs170.Sub.matrix_eq_lem_58] at this
  linarith

theorem matrix_linear_eq_of_matrix_lem_448 (t : Matrix κ ι R) (A : M.Sub ι) (hA : ∀ x ∈ A.1, arithmeticAction M.W t x = 0 → x = 0) :
    l (A.map t) = l A := by
  have : A ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥ = ⊥ := bot_unique fun x hx => hA x hx.1 hx.2
  rw [h.matrix_fld_30 t A, this, h.IsWittSubspaceLePred2, zero_add]

theorem matrix_linear_eq_lem_3868 (X : M.Sub (ι ⊕ κ)) (A : M.Sub ι) (hX : ∀ x ∈ X.1, x ∘ Sum.inl = 0 → x ∘ Sum.inr = 0)
    (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ Sum.inl = y) : l X = l A := by
  rw [← h.matrix_linear_eq_of_matrix_lem_448 (IsCoreArithmeticExistsPred526 R Sum.inl) X fun x hx e => ?_]
  · exact congrArg l (CoreArithmeticNs170.Sub.ext fun y => CoreArithmeticNs170.Sub.matrix_linear_iff_lem_948.trans (hA y).symm)
  · rw [matrix_linear_eq_lem_7196] at e
    funext k
    cases k with
    | inl i => exact congrFun e i
    | inr k => exact congrFun (hX x hx e) k

theorem convex_measure_eq_lem_4092 (A : M.Sub ι) (B : M.Sub κ) : l (A.convex_measure_eq_lem_4092 B) = l A + l B := by
  have det_exists_lem_30 : ∀ x : ι ⊕ κ → M.W, x ∈ (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inr) (⊥ : M.Sub κ)).1 ↔ x ∘ Sum.inr = 0 :=
    fun x => CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450
  rw [h.matrix_fld_30 (IsCoreArithmeticExistsPred526 R Sum.inr) (A.convex_measure_eq_lem_4092 B)]
  congr 1
  · refine h.matrix_linear_eq_lem_3868 _ A (fun x hx _ => (det_exists_lem_30 x).1 hx.2) fun y => ⟨fun hy => ?_, ?_⟩
    · exact ⟨Sum.elim y 0, ⟨⟨hy, B.1.zero_mem⟩, (det_exists_lem_30 _).2 rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx.1.1
  · refine congrArg l (CoreArithmeticNs170.Sub.ext fun y => CoreArithmeticNs170.Sub.matrix_linear_iff_lem_948.trans ⟨?_, fun hy => ?_⟩)
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · exact ⟨Sum.elim 0 y, ⟨A.1.zero_mem, hy⟩, rfl⟩

theorem core_arithmetic_prop_of_matrix_lem_2 (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    l (A.map t ⊔ B) + l (A ⊓ B.tensorLiouvilleDef_10 t) = l A + l B := by
  classical
  have hact : ∀ x : ι ⊕ κ → M.W, arithmeticAction M.W (Matrix.fromCols t 1) x = arithmeticAction M.W t (x ∘ Sum.inl) + x ∘ Sum.inr :=
    fun x => by rw [matrix_eq_lem_122, core_arithmetic_eq_lem_248]; rfl
  rw [← h.convex_measure_eq_lem_4092 A B, h.matrix_fld_30 (Matrix.fromCols t 1) (A.convex_measure_eq_lem_4092 B), add_comm]
  congr 1
  · refine (h.matrix_linear_eq_lem_3868 _ _ (fun x hx e => ?_) fun y => ⟨fun hy => ?_, ?_⟩).symm
    · have : arithmeticAction M.W (Matrix.fromCols t 1) x = 0 := hx.2
      rwa [hact, e, map_zero, zero_add] at this
    · exact ⟨Sum.elim y (-arithmeticAction M.W t y), ⟨⟨hy.1, B.1.neg_mem hy.2⟩, (hact _).trans (add_neg_cancel _)⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have e : arithmeticAction M.W t (x ∘ Sum.inl) + x ∘ Sum.inr = 0 := (hact x).symm.trans hx.2
      refine ⟨hx.1.1, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.2 ?_⟩
      rw [eq_neg_of_add_eq_zero_left e]
      exact B.1.neg_mem hx.1.2
  · refine congrArg l (CoreArithmeticNs170.Sub.ext fun y => Submodule.mem_sup.trans ⟨?_, ?_⟩)
    · rintro ⟨_, ⟨u, hu, rfl⟩, v, core_arithmetic_eq_lem_15176, rfl⟩
      exact ⟨Sum.elim u v, ⟨hu, core_arithmetic_eq_lem_15176⟩, hact _⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨_, hx.1, rfl⟩, _, hx.2, (hact x).symm⟩

theorem core_arithmetic_eq_lem_2044 : ConvexMeasureStruct74 M fun A B => ENNReal.ofReal (l A - l (A ⊓ B)) where
  convex_measure_eq_zero_lem_766 e := by simp only [inf_eq_left.2 e, sub_self, ENNReal.ofReal_zero]
  prop_fld_2318 A B := by simp only [inf_left_idem]
  rel_add hCB hBA := by
    simp only [inf_eq_right.2 hCB, inf_eq_right.2 hBA, inf_eq_right.2 (hCB.trans hBA)]
    rw [← ENNReal.ofReal_add (sub_nonneg.2 (h.mono hBA)) (sub_nonneg.2 (h.mono hCB)), sub_add_sub_cancel]
  rel_map t A B := by
    simp only [inf_eq_right.2 (le_sup_right : B ≤ A.map t ⊔ B)]
    congr 1
    linarith [h.core_arithmetic_prop_of_matrix_lem_2 t A B]

end PolynomialRingsNs34
end PlacedTensorLiouville.MatrixLinearNs1682
