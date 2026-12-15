import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem artin_galois_eq_lem_9884 : IsPolynomialRingsEqPred952 := by
  intro T hb hI h1 h2 h3 L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM E μ hE f hf matrix_eq_zero_lem_168
  obtain ⟨s, hs, t, ht, hP⟩ := h1 L Ω F t₀ hB hg X b S M hM hE.val_fld_652 E hE.det_eq_lem_278.1
  have matrix_linear_le_lem_1054 := h2 L Ω F t₀ hB X b S M hM.pre E μ 15 s t hE hP
  have nd : ∀ β ∈ E, β ∈ S.convexMeasureDef_14 := fun β h => (Finset.mem_filter.mp (hE.det_eq_lem_278.1 h)).1
  obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, e⟩ := h3 L Ω F t₀ hB X b S M hM.pre hE.val_fld_652 15 17 le_rfl s hP.mem.1 t hP.mem.2.1 hP.mem.2.2 μ
    hE.small.2.le (fun γ h => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact matrix_linear_le_lem_1054 γ 1 (M.ring T.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem γ).one_mem fun h' =>
        (h (h'.elim (nd γ) fun h' => S.artin_galois_ne_zero_lem_92.mp (nd _ h'))).elim) (μ • f) fun γ => by
      rw [smul_mul_assoc]
      refine matrix_linear_le_lem_1054 γ _ (((hb L Ω F t₀ hB X b S M hM.pre 32).1 f).mp hf γ) fun h => h.elim (matrix_eq_zero_lem_168 γ) fun h => ?_
      have := matrix_eq_zero_lem_168 _ h
      rwa [(hI L Ω F t₀ hB X b S M hM.pre γ).1, (T.loc.val_fld_974 L Ω F t₀ hB X b S M hM.pre γ
        (S.artin_galois_ne_zero_lem_92.mp (nd _ h))).1, Even.neg_pow (by decide)] at this
  rw [sq, mul_smul, e]
  exact combinatorics_graph_eq_lem_6112 (matrix_linear_mem_lem_68 (.mulRight Ω u) (fun a h => submodule_mem_lem_82 (by exact ⟨a, h, u, hu, rfl⟩)) hs)
    (matrix_linear_mem_lem_68 (.mulRight Ω v) (fun a h => submodule_mem_lem_82 (by exact ⟨a, h, v, core_arithmetic_eq_lem_15176, rfl⟩)) ht)

end Arithmetic2.Parshin.Loc
