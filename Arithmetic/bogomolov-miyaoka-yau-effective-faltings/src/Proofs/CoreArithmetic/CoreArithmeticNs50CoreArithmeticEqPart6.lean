import Proofs.CoreArithmetic.CoreArithmeticNs806MvpolyPolyStruct6

namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1868.V IsLocalRing CoreArithmeticNs806

theorem core_arithmetic_eq_lem_23636 (h : DerivStruct26) : IsValIffPred6 := by
  intro K L _ _ _ _ _ _ W hW f hf U hU
  obtain ⟨_, _, hV, hb, -⟩ := h.basic K L W hW
  obtain ⟨-, -, ci, -, -, -, -, cl, -⟩ := h.closure K L W hW f hf
  refine ⟨?_, core_arithmetic_iff_lem_874, log_height_finrank_log_le_lem hU, fun _ => core_arithmetic_mem_of_val_lem_8, fun _ => core_arithmetic_mem_lem_608, fun m => ?_, fun m x hx => ?_,
    fun U' hU' => val_iff_lem_410 hU hU', fun f' _ h' => ?_⟩
  · rintro φ (rfl | rfl) hφ x
    · exact (val_iff_lem_444 hφ).trans (exists_congr fun _ => and_assoc)
    · rw [← core_arithmetic_iff_lem_874]
      exact (val_iff_lem_444 hφ).trans (exists_congr fun _ => and_assoc)
  · refine le_antisymm (log_height_finrank_log_le_lem hU) fun x hx => (val_iff_lem_444 m.1).2 ?_
    exact (cl ⟨U, hU, f, m⟩ m x hx).imp fun _ => and_assoc.2
  · refine polynomial_rings_prop_of_mvpoly_poly_lem_470 hU (log_height_finrank_log_le_lem hU hx) fun IsMatrixLinearLePred76 => ?_
    obtain ⟨V, rfl⟩ : ∃ V : Comp2 L W, V.V = U := ⟨⟨U, hU, x, IsMatrixLinearLePred76⟩, rfl⟩
    obtain ⟨_, -, mt, -⟩ := hV V
    obtain ⟨φ, hφ, e', e⟩ := IsCoreArithmeticExistsPred22 W V.V f
    have h_measurable_hyp_24 : ¬ ConvexMeasureNs1152 K V.V φ := by
      rcases e' with rfl | rfl
      · exact m
      · exact fun c => m (show V ∈ tot_deg_sum_prod_exists_lem W f from ci ▸ c)
    obtain ⟨a, ha⟩ := not_not.1 (artin_galois_iff_lem_116.not.1 ((mt φ).not.1 h_measurable_hyp_24))
    have alg : ∀ y ∈ tendsto_eq_lem_112 W.toSubring φ, IsAlgebraic (ResidueField W) (V.zmodZmodDef y) := fun y hy => by
      by_contra c
      obtain ⟨P, hP⟩ := matrix_linear_exists_lem_1142 c
      obtain ⟨matrixLinearDef_184, hr⟩ := hb ⟨V, P⟩
      exact hP ((hr y).2.1.1 (artin_galois_le_lem_1992 matrixLinearDef_184 ((hr φ).2.1.2 ⟨hφ, ha ▸ abs_le_lem_1042 P a⟩) hy)).2
    obtain ⟨s, hs, hs'⟩ := (val_iff_lem_444 hφ).1 (e _ ▸ hx)
    have s0 : s ≠ 0 := fun z => by simpa [z] using hs.2
    refine (mt x).1 IsMatrixLinearLePred76 ?_
    rw [← mul_div_cancel_left₀ x s0, V.core_arithmetic_eq_lem_23342 (artin_galois_le_lem_1992 hU hφ hs') hs.2, div_eq_mul_inv]
    exact (alg _ hs').mul (alg _ hs.1).inv
  · have le : core_arithmetic_eq_lem_236 W f' U ≤ core_arithmetic_eq_lem_236 W f U := h'.elim (core_arithmetic_le_lem_4384 hU) fun c => core_arithmetic_iff_lem_874.ge.trans (core_arithmetic_le_lem_4384 hU c)
    exact ⟨le, fun U' hU' e => (val_iff_lem_410 hU hU').2 fun x hx => (val_iff_lem_410 hU hU').1 e x (le hx)⟩

end Arithmetic2.CoreArithmeticNs50
