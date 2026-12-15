import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_16984 : IsMatrixLinearEqPred1228 := by
  intro T h1 h2 h3 L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM hS n
  have hC := T.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  have sk := T.loc.skel L S
  have key : 2 ≤ n → ∀ y ∈ S.CoreArithmeticStepNs2 n 0, ∃ s ∈ core_arithmetic_mem_lem_4 X b.1 n, ∀ β : S.CoreArithmeticNs3758, β.2.suppSumProdDef 0 (y β.1 * S.gen β ^ (n : ℤ)) ∧
      ∃ u, u ≠ 0 ∧ β.2.nat_deg_exists_lem u = 0 ∧ (β ∈ S.convexMeasureDef_14 → β.2.val u = 1) ∧ convex_measure_eq_lem_128 X M n β s = y β.1 * S.gen β ^ (n : ℤ) * u :=
    fun hn y hy => by
    obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, rfl⟩ := T.matrix_linear_eq_lem_7804.form.combinatorics_graph_eq_lem_462 L Ω F t₀ hB hg X b S M hM hS n (by omega) y hy
    refine ⟨q, ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩, fun β => ⟨?_, ?_⟩⟩
    · have := β.2.matrix_linear_le_lem_176 hC.val_eq_lem_308 ((hC.val_fld_2362 _ _ _ _).mp (((sk.2.2.2.2.2.1 n 0 _ fun _ _ => rfl).mp hy).1 β.1) β.2)
        (.inr (β.2.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 (sk.2.2.1 β).1 n).ge)
      refine β.2.sum_mem_lem_1812 (le_of_eq ?_) this
      simp [(sk.2.2.1 β).2, mul_add]
    · obtain ⟨u, u0, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := (T.matrix_linear_eq_lem_7804.form.val_fld_4822 L Ω F t₀ hB X b S M hM.pre β n q).2.2.2
      rw [(T.matrix_linear_eq_lem_7804.form.IsAbsExistsPred188 L Ω F t₀ hB X b S M hM.pre n (by omega) q witt_subspace_eq_lem_336).2, Finset.sup_le_iff] at core_arithmetic_exists_lem_182
      exact ⟨u, u0, u1, core_arithmetic_eq_lem_20322, by rw [convex_measure_eq_lem_128, ← zpow_natCast, wittMvpolyPolyDef_84 (core_arithmetic_exists_lem_182 _ (Finset.mem_univ _))]⟩
  have polynomial_rings_eq_lem_7108 := fun (β : S.CoreArithmeticNs3758) {a a'} => β.2.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (a := a) (b := a')
  refine ⟨fun hn γ => ?_, fun hn E e1 e2 l => ?_, fun hn γ hγ => ?_⟩
  · obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := h3 L S γ n hS (by omega)
    obtain ⟨s, s1, s2⟩ := key (by omega) y core_arithmetic_le_lem_1694
    obtain ⟨g, u, u0, u1, -, e⟩ := s2 γ
    refine ⟨s, s1, ?_⟩
    rw [e, polynomial_rings_eq_lem_7108 γ g (.inr u1.ge)]
    exact mul_ne_zero y2 ((γ.2.core_arithmetic_iff_lem_16 hC u0 (.inr u1.ge)).mpr u1)
  · obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := h1 L S E n l hS e1 e2 (by omega)
    obtain ⟨s, s1, s2⟩ := key hn y core_arithmetic_le_lem_1694
    refine ⟨s, s1, fun β h => ?_⟩
    obtain ⟨g, u, -, u1, core_arithmetic_eq_lem_20322, e⟩ := s2 β
    rw [e, polynomial_rings_eq_lem_7108 β g (.inr u1.ge), core_arithmetic_eq_lem_20322 (Finset.mem_filter.mp (e1 h)).1, mul_one, y2 β h]
  · obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := (h2 L S γ n hγ).2 (by omega)
    obtain ⟨s, s1, s2⟩ := key (by omega) y core_arithmetic_le_lem_1694
    refine ⟨s, s1, ?_, fun β h h' => ?_⟩
    · obtain ⟨-, u, u0, u1, -, e⟩ := s2 γ
      rw [e, hC.val_eq_lem_308 _ _ _ _ _ (fun h => by simp only [h, Place.artin_galois_eq_zero_lem_4, zero_ne_one] at y2) u0, y2, u1, add_zero]
    · obtain ⟨-, u, -, u1, -, e⟩ := s2 β
      rw [e]
      exact β.2.sum_mem_lem_1812 (by omega) (β.2.matrix_linear_le_lem_176 hC.val_eq_lem_308 (h_val_hyp_172 β h h') (.inr u1.ge))

end Arithmetic2.Parshin.Loc
