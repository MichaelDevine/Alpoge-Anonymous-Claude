import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_1854 : IsMatrixLinearEqPred1188 := by
  intro T hb hI _ h1 L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM hS E hE A hA φ hφ ha g hg'
  have hC := T.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  have matrixLinearDef_486 := hb L Ω F t₀ hB X b S M hM.pre
  choose! a a1 a2 using ha
  choose! d d1 d2 using h1 L Ω F t₀ hB hg X b S M hM hS 30 (by norm_num) E hE
  choose ρ r1 u u1 v v1 r2 using fun β => (T.loc.split L Ω F t₀ hB X b S M hM.pre β).2 _ (((matrixLinearDef_486 30).1 g).mp hg' β)
  have a3 : ∀ β ∈ E, a β ∈ core_arithmetic_mem_lem_4 X b.1 2 := fun β h => (matrixLinearDef_486 2).2.2.1 (matrix_linear_subset_lem_68 (fun _ h => submodule_mem_lem_82 (hA h)) (a1 β h))
  have m1 : ∑ β ∈ E, ρ β • (a β * d β) ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b.1) (prods_2 A (core_arithmetic_mem_lem_4 X b.1 30)) := sum_mem_lem_1400 _ _ fun β h =>
    convex_measure_eq_of_zmod_lem_578 (r1 β) (matrix_linear_mem_lem_68 (.mulRight Ω (d β)) (fun a h' => submodule_mem_lem_82 (by exact ⟨a, h', _, d1 β h, rfl⟩)) (a1 β h))
  refine ⟨φ * g - ∑ β ∈ E, ρ β • (a β * d β), (matrixLinearDef_486 32).2.2.1 ?_, fun β hβ => ?_, by simpa using m1⟩
  · rw [sub_eq_add_neg, ← neg_one_smul Ω (_ : F)]
    refine combinatorics_graph_eq_lem_6112 (submodule_mem_lem_82 ((matrixLinearDef_486 2).2.2.2 30 ⟨φ, hφ, g, hg', rfl⟩)) (convex_measure_eq_of_zmod_lem_578 (by simp) (matrix_linear_subset_lem_68 ?_ m1))
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact submodule_mem_lem_82 ((matrixLinearDef_486 2).2.2.2 30 ⟨x, hA hx, y, hy, rfl⟩)
  obtain ⟨-, ideal_zmod_eventually_lem, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, -, prop_fld_68, -⟩ := hI L Ω F t₀ hB X b S M hM.pre β
  have linear_recurrence_eq_lem_486 := Finset.sum_induction _ (IsMatrixLinearExistsPred226 M β) mvpolyPolyDef_950 ideal_zmod_eventually_lem fun γ (h : γ ∈ E) =>
    core_arithmetic_eq_lem_9840 _ (prop_fld_68 (-ρ γ) (by simpa using r1 γ) _ (((matrixLinearDef_486 2).1 _).mp (a3 γ h) β)) _ (d2 γ h β hβ)
  convert mvpolyPolyDef_950 _ _ (mvpolyPolyDef_950 _ _ (core_arithmetic_eq_lem_9840 _ (((matrixLinearDef_486 30).1 g).mp hg' β) _ (a2 β hβ))
    (core_arithmetic_eq_lem_9840 _ (((matrixLinearDef_486 2).1 _).mp (a3 β hβ) β) _ ⟨_, u1 β, _, v1 β, rfl⟩)) linear_recurrence_eq_lem_486 using 1
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, if_pos hβ, sub_mul,
    Finset.sum_mul, map_neg, neg_mul, Finset.sum_neg_distrib, Algebra.smul_def]
  rw [Finset.sum_congr rfl fun γ _ => show algebraMap Ω F (ρ γ) * (a γ * d γ) * M.gen X β ^ 32 =
    algebraMap Ω F (ρ γ) * (a γ * M.gen X β ^ 2) * (d γ * M.gen X β ^ 30) by ring]
  linear_combination a β * M.gen X β ^ 2 * r2 β

end Arithmetic2.Parshin.Loc
