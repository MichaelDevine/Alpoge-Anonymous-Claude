import Proofs.MatrixLinear.CoreArithmeticNs3662CoreArithmeticNs3992
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe
import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart5

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608

open Module MatrixLinearNs86
open scoped Classical NNReal

theorem matrix_linear_eq_lem_2076 : IsMatrixLinearEqPred1902 := by
  intro PolynomialRingsNs712 polynomial_rings_iff_lem_218 de matrixLinearDef_216 ga L Ω F _ _ _ _ _ _ t ht hg C b n hn
  have fin : Module.Finite Ω (C.X.R n 0) := PolynomialRingsNs712.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_3990 _ _ _
  have mv := fun γ : Ω ≃ₐ[C.N.1] Ω => polynomial_rings_iff_lem_218 Ω F C.X ⟨C.ρ γ, γ.toRingEquiv, C.mvpoly_poly_eq_lem_416 γ⟩ (C.fix γ)
  obtain ⟨r, e, he, li, inv, rat⟩ := de L Ω F t ht hg C _ fin fun γ => (mv γ).2.1 n
  have mvpoly_poly_fld_6 : ∀ γ (a : Ω) f, C.ρ γ (a • f) = γ a • C.ρ γ f := fun γ a f => by
    rw [Algebra.smul_def, map_mul, C.mvpoly_poly_eq_lem_416, Algebra.smul_def]
  obtain ⟨g, c, abelianHeightsDef_598, hon⟩ := (PolynomialRingsNs712.val_fld_1726.degree L Ω t ht F F F).core_arithmetic_eq_lem_18102 C.N (C.ν n) r e b li (fun γ b b' h a => by
    rw [AbelianHeightsStateNs.ν, (mv γ).2.2 n b.1 b'.1 h]
    simp [mvpoly_poly_fld_6, inv, AbelianHeightsStateNs.ν]) (he ▸ (matrixLinearDef_216 L Ω F t ht hg C b n hn).1)
  have polynomial_rings_eventually_lem_74 := fun γ i => (rat (g i)).2 (abelianHeightsDef_598 i) γ
  have pm : ∀ i, ∑ j, g i j • e j ∈ C.X.R n 0 := fun i =>
    he ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have fx : ∀ i : Fin r, ∀ a : Ω, (∀ γ : Ω ≃ₐ[C.N.1] Ω, γ a = a) → a ∈ C.N.1 := fun i a h =>
    (rat fun _ => a).1 (fun γ => by simp [mvpoly_poly_fld_6, inv, h]) i
  generalize hp : (fun i => ∑ j, g i j • e j) = p at *
  replace hp := fun i => congrFun hp i
  simp only [hp] at hon polynomial_rings_eventually_lem_74 pm
  have h_lt_hyp_206 : C.ν n b 0 = 0 := by simpa using (hon 0).trans_le (Finset.sup_le fun _ _ => (map_zero b.1).le)
  have c0 : ∀ j, c j ≠ 0 := fun j h => by simpa [h, h_lt_hyp_206] using (sum_le_lem_1456 hon).1 j
  obtain ⟨u0, ⟨w, h_mem_hyp_2182, hw⟩, matrix_linear_eq_lem_10600⟩ := (PolynomialRingsNs712.val_fld_1726.mean L Ω t ht).deriv_norm_eventually_lem C.N b
  have polynomial_rings_lt_lem_158 : w ≠ 0 := fun h => by simp [← hw, h, matrixLinearDef_900] at u0
  have ex : ∀ j, ∃ a ∈ C.N.1, a ≠ 0 ∧ b.1 a ≤ b.1 (c j) ∧ ∀ x ∈ C.N.1, b.1 x ≤ b.1 (c j) → b.1 x ≤ b.1 a := fun j => by
    have a0 := zpow_ne_zero ⌈matrixLinearDef_900 (b.1 (c j)) / b.tensor_liouville_prop_lem_2 C.N⌉ polynomial_rings_lt_lem_158
    refine ⟨_, zpow_mem h_mem_hyp_2182 _, a0, ?_, fun x hx h => (eq_or_ne x 0).elim (fun h => by simp [h]) fun x0 => ?_⟩
    · rw [← log_iff_lem_6 ((map_ne_zero _).2 (c0 j)) ((map_ne_zero _).2 a0), map_zpow₀, log_iff_lem_4, hw, ← div_le_iff₀ u0]
      exact Int.le_ceil _
    · obtain ⟨m, hm⟩ := matrix_linear_eq_lem_10600 x hx
      rw [← log_iff_lem_6 ((map_ne_zero _).2 (c0 j)) ((map_ne_zero _).2 x0), hm, ← div_le_iff₀ u0, ← Int.ceil_le] at h
      rw [← log_iff_lem_6 ((map_ne_zero _).2 a0) ((map_ne_zero _).2 x0), map_zpow₀, log_iff_lem_4, hw, hm]
      exact mul_le_mul_of_nonneg_right (Int.cast_le.2 h) u0.le
  choose a coreArithmeticDef_1432 a0 a1 a2 using ex
  have cp : ∀ j, 0 < b.1 (c j) := fun j => pos_iff_ne_zero.2 ((map_ne_zero _).2 (c0 j))
  have nu : ∀ (x : Fin r → Ω) s, C.ν n b (∑ j, x j • a j • p j) ≤ s ↔ ∀ j, b.1 (x j * a j) ≤ s * b.1 (c j) := by
    intro x s
    have := hon fun j => x j * a j / c j
    simp only [smul_smul, div_mul_cancel₀ _ (c0 _)] at this ⊢
    simp only [this, Finset.sup_le_iff, map_div₀, div_le_iff₀ (cp _), Finset.mem_univ, true_imp_iff]
  have h_eq_hyp_3382 : LinearIndependent Ω fun j => a j • p j := Fintype.linearIndependent_iff.2 fun x hx j => by
    simpa [a0] using (nu x 0).1 (by rw [hx, h_lt_hyp_206]) j
  have sp : Submodule.span Ω (Set.range fun j => a j • p j) = C.X.R n 0 :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact Submodule.smul_mem _ _ (pm j)))
      (by rw [← he, finrank_span_eq_card li, finrank_span_eq_card h_eq_hyp_3382])
  have inv' : ∀ γ j, C.ρ γ (a j • p j) = a j • p j := fun γ j => by
    rw [mvpoly_poly_fld_6, polynomial_rings_eventually_lem_74, show γ (a j) = a j from γ.commutes ⟨_, coreArithmeticDef_1432 j⟩]
  have witt_subspace_le_of_fin_place_ideal_lem_2 : ∀ j, C.ν n b (a j • p j) ≤ 1 := fun j => by
    simpa [Pi.single_apply] using (nu (Pi.single j 1) 1).2 fun l => by
      rw [Pi.single_apply]
      split_ifs <;> simp [a1]
  have linear_recurrence_eq_lem_644 : ∀ x : Fin r → Ω, (∀ γ, C.ρ γ (∑ j, x j • a j • p j) = ∑ j, x j • a j • p j) → ∀ j, x j ∈ C.N.1 :=
    fun x h j => fx j _ fun γ => Fintype.linearIndependent_iffₛ.1 h_eq_hyp_3382 (fun j => γ (x j)) x (by
      simpa only [map_sum, mvpoly_poly_fld_6 γ (x _), inv'] using h γ) j
  refine ⟨r, _, sp, inv', witt_subspace_le_of_fin_place_ideal_lem_2, ga Ω F b.1 _ r _ h_eq_hyp_3382 (fun j => ⟨Submodule.smul_mem _ _ (pm j), fun γ => inv' γ j, witt_subspace_le_of_fin_place_ideal_lem_2 j⟩)
    fun q hq => ?_, linear_recurrence_eq_lem_644⟩
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (sp.ge hq.1)
  refine ⟨x, fun j => ?_, rfl⟩
  have := a2 j _ (mul_mem (linear_recurrence_eq_lem_644 x hq.2.1 j) (coreArithmeticDef_1432 j)) (by simpa using (nu x 1).1 hq.2.2 j)
  rwa [map_mul, mul_le_iff_le_one_left (pos_iff_ne_zero.2 ((map_ne_zero _).2 (a0 j)))] at this

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608
