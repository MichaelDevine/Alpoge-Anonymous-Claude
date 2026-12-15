module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticNs3730Part2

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
variable {l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ} (h : PolynomialRingsNs34 l)
  {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem IsWittSubspaceLePred2 : l (⊥ : M.Sub ι) = 0 := by
  simpa using h.matrix_fld_30 (0 : Matrix ι ι R) (⊥ : M.Sub ι)

theorem matrix_linear_eq_of_matrix_lem_448 (t : Matrix κ ι R) (A : M.Sub ι) (hA : ∀ x ∈ A.1, arithmeticAction M.W t x = 0 → x = 0) :
    l (A.map t) = l A := by
  have e : A ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥ = ⊥ := le_bot_iff.1 <| CoreArithmeticNs170.Sub.convex_measure_iff_lem.2 fun x hx => by
    simp at hx ⊢
    exact hA x hx.1 hx.2
  rw [h.matrix_fld_30 t A, e, h.IsWittSubspaceLePred2, zero_add]

private theorem matrix_exists_lem_312 {ι' : Type} [Fintype ι'] (f : ι → ι') (X : M.Sub ι') (A : M.Sub ι)
    (hX : ∀ x ∈ X.1, x ∘ f = 0 → x = 0) (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ f = y) :
    l X = l A := by
  rw [show A = X.map (IsCoreArithmeticExistsPred526 R f) from CoreArithmeticNs170.Sub.ext fun y => by rw [hA, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_948]]
  exact (h.matrix_linear_eq_of_matrix_lem_448 _ X fun x hx h0 => hX x hx (by rwa [matrix_linear_eq_lem_7196] at h0)).symm

theorem matrix_linear_eq_lem_3868 (X : M.Sub (ι ⊕ κ)) (A : M.Sub ι)
    (hX : ∀ x ∈ X.1, x ∘ Sum.inl = 0 → x ∘ Sum.inr = 0)
    (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ Sum.inl = y) : l X = l A :=
  h.matrix_exists_lem_312 _ X A (fun x hx h0 => by
    ext (i | k)
    exacts [congrFun h0 i, congrFun (hX x hx h0) k]) hA

theorem convex_measure_eq_lem_4092 (A : M.Sub ι) (B : M.Sub κ) : l (A.convex_measure_eq_lem_4092 B) = l A + l B := by
  rw [h.matrix_fld_30 (IsCoreArithmeticExistsPred526 R Sum.inl), add_comm, show (A.convex_measure_eq_lem_4092 B).map (IsCoreArithmeticExistsPred526 R Sum.inl) = A from
    CoreArithmeticNs170.Sub.ext fun y => CoreArithmeticNs170.Sub.matrix_linear_iff_lem_948.trans ⟨fun ⟨x, hx, hy⟩ => hy ▸ (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678.1 hx).1,
      fun hy => ⟨Sum.elim y 0, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678.2 ⟨hy, B.1.zero_mem⟩, rfl⟩⟩]
  congr 1
  refine h.matrix_exists_lem_312 Sum.inr _ B (fun x hx h0 => ?_) fun y => ?_ <;>
    simp [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678] at *
  · ext (i | k)
    exacts [congrFun hx.2 i, congrFun h0 k]
  · exact ⟨fun hy => ⟨Sum.elim 0 y, ⟨⟨A.1.zero_mem, hy⟩, rfl⟩, rfl⟩,
      fun ⟨x, hx, hy⟩ => hy ▸ hx.1.2⟩

theorem core_arithmetic_prop_of_matrix_lem_2 (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    l (A.map t ⊔ B) + l (A ⊓ B.tensorLiouvilleDef_10 t) = l A + l B := by
  classical
  have hI : (A.convex_measure_eq_lem_4092 B).map (Matrix.fromCols t 1) = A.map t ⊔ B := by
    ext y
    simp [Submodule.mem_sup, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, matrix_eq_lem_122]
    exact ⟨fun ⟨x, ⟨ha, hb⟩, e⟩ => ⟨_, ha, _, hb, e⟩,
      fun ⟨a, ha, b, hb, e⟩ => ⟨Sum.elim a b, ⟨ha, hb⟩, e⟩⟩
  have hK : l (A.convex_measure_eq_lem_4092 B ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (Matrix.fromCols t 1) ⊥) = l (A ⊓ B.tensorLiouvilleDef_10 t) := by
    refine h.matrix_linear_eq_lem_3868 _ _ (fun x hx h0 => ?_) fun y => ?_ <;>
      simp [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, matrix_eq_lem_122, Function.comp_def] at *
    · simpa [h0] using hx.2
    · refine ⟨fun ⟨ha, hb⟩ => ⟨Sum.elim y (-arithmeticAction M.W t y), ⟨⟨ha, B.1.neg_mem hb⟩,
        add_neg_cancel _⟩, rfl⟩, fun ⟨x, ⟨⟨ha, hb⟩, hx⟩, e⟩ =>
          e ▸ ⟨ha, eq_neg_of_add_eq_zero_left hx ▸ B.1.neg_mem hb⟩⟩
  linarith [hI ▸ hK ▸ h.matrix_fld_30 (Matrix.fromCols t 1) (A.convex_measure_eq_lem_4092 B), h.convex_measure_eq_lem_4092 A B]

theorem core_arithmetic_eq_lem_2044 : ConvexMeasureStruct74 M fun A B => ENNReal.ofReal (l A - l (A ⊓ B)) where
  convex_measure_eq_zero_lem_766 hAB := by simp [inf_eq_left.2 hAB]
  prop_fld_2318 A B := by rw [inf_left_idem]
  rel_add hCB hBA := by
    rw [inf_eq_right.2 (hCB.trans hBA), inf_eq_right.2 hBA, inf_eq_right.2 hCB,
      ← ENNReal.ofReal_add (sub_nonneg.2 (h.mono hBA)) (sub_nonneg.2 (h.mono hCB)),
      sub_add_sub_cancel]
  rel_map t A B := by
    rw [inf_eq_right.2 le_sup_right]
    congr 1
    linarith [h.core_arithmetic_prop_of_matrix_lem_2 t A B]

end PolynomialRingsNs34
end PlacedTensorLiouville.MatrixLinearNs1682
