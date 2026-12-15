import Proofs.MatrixLinear.CoreArithmeticNs3662Ground
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Local2

open Module
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] {S : MatrixLinearNs2202 L}

theorem sum_exists_lem_112 (hC : LinearRecurrenceNs64) {b : Valuation Ω ℝ≥0} {M : ComplexAnalyticNs64 Ω F S} (hM : CoreArithmeticNs2878 b M) (β : S.CoreArithmeticNs3758) (n : ℕ)
    {c c' : ℕ → Ω} (h : ∀ k, b (c k) ≤ 1 ∧ b (c' k) ≤ 1) (A : Subring F) (h1 : M.par β ∈ A)
    (h2 : M.par (S.matrix_linear_eq_lem_3368 β) ∈ A) (h3 : ∀ e, b e ≤ 1 → algebraMap Ω F e ∈ A) : ∃ p ∈ A, ∃ q ∈ A,
      ∑ k ∈ Finset.range n, (c k • M.par β ^ (k + 1) + c' k • M.par (S.matrix_linear_eq_lem_3368 β) ^ (k + 1)) =
        M.par β * p + M.par (S.matrix_linear_eq_lem_3368 β) * q :=
  ⟨_, A.sum_mem fun k _ => A.mul_mem (h3 _ (h k).1) (A.pow_mem h1 k), _,
    A.sum_mem fun k _ => A.mul_mem (h3 _ (h k).2) (A.pow_mem h2 k), by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Algebra.smul_def]
    ring⟩

theorem core_arithmetic_eq_lem_12 : IsMatrixLinearEqPred816 := by
  intro G h_eq_hyp_8192 h_le_hyp_5712 L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hV := hM.toCoreArithmeticNs1792
  obtain ⟨coeff_eq_zero_lem_232, linear_recurrence_le_lem_88, x1, core_arithmetic_le_lem_5742⟩ := h_eq_hyp_8192 L Ω F t hB X b S M hM β
  obtain ⟨h_step_hyp_10004, -, core_arithmetic_le_lem_1694, y2⟩ := h_eq_hyp_8192 L Ω F t hB X b S M hM (S.matrix_linear_eq_lem_3368 β)
  refine ⟨?_, fun a ha => ?_⟩
  · by_cases hβ : β ∈ S.convexMeasureDef_14
    · obtain ⟨c, -, h1, h2⟩ := ArtinGaloisDefsNs6.cont_abs_le_of_closed_lem hB b
        ((log_iff_lem_10 ((map_ne_zero (M.v (S.matrix_linear_eq_lem_3368 β).1)).mpr fun h => by simp [h] at x1)).mp (core_arithmetic_le_lem_5742 hβ).1)
      exact (linear_recurrence_le_lem_88 c ⟨h2, fun _ => h1⟩).exists.imp fun _ h => h.1
    · exact (linear_recurrence_le_lem_88 0 ⟨by simp, fun h => (hβ h).elim⟩).exists.imp fun _ h => h.1
  let T : F → L → Prop := fun f l => (M.v β.1 f ≤ 1 ∧ β.2.suppSumProdDef 0 (M.red β.1 f) ∧ β.2.val (M.red β.1 f) = l) ∧
    ∀ x, M.Over x β → x.suppSumProdDef 0 f ∧ b.1 (x.val f - algebraMap L Ω l) < 1
  have add : ∀ {f g l r}, T f l → T g r → T (f + g) (l + r) := by
    rintro f g _ _ ⟨⟨h1, h2, rfl⟩, h3⟩ ⟨⟨h4, h5, rfl⟩, core_arithmetic_eq_lem_23628⟩
    refine ⟨⟨hV.core_arithmetic_le_lem_6336 h1 h4, ?_⟩, fun x hx => ⟨hC.artinGaloisDef_482 _ _ _ _ _ _ (h3 x hx).1 (core_arithmetic_eq_lem_23628 x hx).1, ?_⟩⟩
    · rw [hV.zmod_le_lem_42 _ _ _ h1 h4]
      exact ⟨hC.artinGaloisDef_482 _ _ _ _ _ _ h2 h5, β.2.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 h2 h5⟩
    · rw [x.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (h3 x hx).1 (core_arithmetic_eq_lem_23628 x hx).1, map_add, add_sub_add_comm]
      exact b.1.map_add_lt (h3 x hx).2 (core_arithmetic_eq_lem_23628 x hx).2
  have mul : ∀ {f g l r}, T f l → T g r → T (f * g) (l * r) := by
    rintro f g l r ⟨⟨h1, h2, e1⟩, h3⟩ ⟨⟨h4, h5, e2⟩, core_arithmetic_eq_lem_23628⟩
    refine ⟨⟨hV.core_arithmetic_le_lem_4136 h1 h4, ?_⟩, fun x hx => ⟨x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (h3 x hx).1 (core_arithmetic_eq_lem_23628 x hx).1, ?_⟩⟩
    · rw [hV.zmod_le_lem_74 _ _ _ h1 h4, ← e1, ← e2]
      exact ⟨β.2.matrix_linear_le_lem_176 hC.val_eq_lem_308 h2 h5, β.2.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 h2 h5⟩
    · have g1 := b.1.map_add_le (core_arithmetic_eq_lem_23628 x hx).2.le (b.artin_galois_exists_lem_4 r)
      rw [sub_add_cancel] at g1
      rw [x.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (h3 x hx).1 (core_arithmetic_eq_lem_23628 x hx).1, map_mul,
        show x.val f * x.val g - algebraMap L Ω l * algebraMap L Ω r =
          (x.val f - algebraMap L Ω l) * x.val g + (x.val g - algebraMap L Ω r) * algebraMap L Ω l by ring]
      exact b.1.map_add_lt (map_mul b.1 _ _ ▸ mul_lt_one_of_lt_of_le (h3 x hx).2 g1)
        (map_mul b.1 _ _ ▸ mul_lt_one_of_lt_of_le (core_arithmetic_eq_lem_23628 x hx).2 (b.artin_galois_exists_lem_4 l))
  have mk : ∀ f (l : L), M.v β.1 f ≤ 1 → β.2.suppSumProdDef 1 (M.red β.1 f - algebraMap L _ l) →
      (∀ x, M.Over x β → x.suppSumProdDef 0 f ∧ b.1 (x.val f - algebraMap L Ω l) < 1) → T f l := fun f l h1 h2 h3 =>
    ⟨⟨h1, by simpa using hC.artinGaloisDef_482 _ _ _ 0 _ _ (β.2.sum_mem_lem_1812 zero_le_one h2) (β.2.artin_galois_eq_lem_1500 hC.val_fld_270 l),
      β.2.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 h2⟩, h3⟩
  have IsAbelianHeightsLePred24 : ∀ e, b.1 e ≤ 1 → ∃ l, T (algebraMap Ω F e) l := fun e he => by
    obtain ⟨l, hl⟩ := (G.val_fld_1726.mean L Ω t hB).residue b e he
    exact ⟨l, mk _ l ((hV.ext _ e).le.trans he) (.inl (sub_eq_zero.mpr (hV.core_arithmetic_eq_lem_18132 (b.artin_galois_exists_lem_4 l) hl)))
      fun x _ => ⟨x.artin_galois_eq_lem_1500 hC.val_fld_270 e, by rwa [x.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]⟩⟩
  let A : Subring F :=
    { carrier := {f | ∃ l, T f l}
      mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, mul h h'⟩
      add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, add h h'⟩
      one_mem' := by simpa using IsAbelianHeightsLePred24 1 (by simp)
      zero_mem' := by simpa using IsAbelianHeightsLePred24 0 (by simp)
      neg_mem' := fun ⟨_, h⟩ => by
        obtain ⟨_, h'⟩ := IsAbelianHeightsLePred24 (-1) (by simp)
        exact ⟨_, by simpa using mul h' h⟩ }
  have hx : M.par β ∈ A := ⟨0, mk _ 0 x1.le (.inr (by simp [(hM.par β).2.1])) fun x hx =>
    ⟨(hM.par β).1.1 x hx, by simpa using (coeff_eq_zero_lem_232 x hx).1.1⟩⟩
  have hy : M.par (S.matrix_linear_eq_lem_3368 β) ∈ A := by
    by_cases hβ : β ∈ S.convexMeasureDef_14
    swap
    · rwa [S.core_arithmetic_iff_lem_156.mp hβ]
    have h := (log_iff_lem_10 ((map_ne_zero (M.v (S.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 β)).1)).mpr fun h => by simp [h] at core_arithmetic_le_lem_1694)).mp
      (y2 (S.artin_galois_ne_zero_lem_92.mpr hβ)).1
    rw [S.prop_fld_1118] at h
    exact ⟨0, mk _ 0 h.le (.inl (by simpa using (hV.core_arithmetic_eq_zero_lem_196 _ _ h.le).mpr h)) fun x hx =>
      ⟨(hM.par _).1.1 x (M.core_arithmetic_iff_lem_572.mpr hx), by simpa using (h_step_hyp_10004 x (M.core_arithmetic_iff_lem_572.mpr hx)).1.1⟩⟩
  obtain ⟨n, e, c, c', u, he, hc, hu, rfl⟩ := h_le_hyp_5712 L Ω F t hB X b S M hM β a ha
  obtain ⟨p, hp, q, hq, h⟩ := sum_exists_lem_112 hC hM β n hc A hx hy IsAbelianHeightsLePred24
  obtain ⟨_, ⟨-, h1, rfl⟩, h2⟩ := A.mul_mem (A.add_mem (IsAbelianHeightsLePred24 e he) (A.add_mem (A.mul_mem hx hp) (A.mul_mem hy hq)))
    ⟨1, mk u 1 hu.core_arithmetic_iff_lem_306.2.1 (by simpa using (hu.2 β (.inl rfl)).2) fun x hx =>
      ⟨hu.core_arithmetic_iff_lem_306.1 x hx, by simpa using (hu.1 x hx).2⟩⟩
  rw [h, ← Algebra.algebraMap_eq_smul_one]
  exact ⟨h1, fun x hx => (h2 x hx).2⟩

end Arithmetic2.CoreArithmeticNs3662.Local2
