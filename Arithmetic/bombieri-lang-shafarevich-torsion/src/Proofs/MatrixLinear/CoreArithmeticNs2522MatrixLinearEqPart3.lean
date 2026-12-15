import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGalois112
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart22

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : CombinatoricsGraphNs30 g k C Γ}

theorem CombinatoricsGraphNs30.matrix_linear_eq_lem_13630 {l : V (Fin g)} (hl : X.map l = 0) (t : V (Fin g)) :
    mvpoly_poly_eq_lem_4 1 (16 • l) (mvpoly_poly_eq_lem_4 1 t (CoreArithmeticNs1748 X.Ω)) = ex (2 * sym ((16 : ℝ) • t) l) • mvpoly_poly_eq_lem_4 1 t (CoreArithmeticNs1748 X.Ω) := by
  conv_rhs => rw [← (CombinatoricsGraphNs30.core_arithmetic_eq_lem_20076 (X := X)).2 l hl]
  rw [core_arithmetic_eq_of_matrix_lem_796, core_arithmetic_eq_of_matrix_lem_796, add_comm, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_214 _ t, core_arithmetic_ne_zero_lem_90, PolynomialRingsNs1402.matrix_linear_eq_lem_5380, smul_smul, ← PolynomialRingsNs1402.artin_galois_eq_lem_10166]
  congr 2
  push_cast
  ring

theorem submodule_sum_ne_zero_lem : IsSubmoduleMemPred6 := by
  classical
  intro g k C _ Γ X F hF
  have key (s : Finset (MatrixLinearNs1568 (Fin g) (16 * k))) : ∀ c : _ → ℂ, F = ∑ b, c b • mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 X.Ω) →
      (∀ b ∉ s, c b ≠ 0 → TorusFourierNs6 X.map.ker ((16 : ℝ) • IsConvexMeasureExistsPred2 b)) → F ∈ Submodule.span ℂ (Set.range X.matrix_linear_prop_lem_16) := by
    induction s using Finset.induction with
    | empty =>
      refine fun c e hc => e ▸ sum_mem fun b _ => ?_
      rcases eq_or_ne (c b) 0 with h | h
      · simp [h]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, ite_eq_left (hc b (by simp) h)⟩)
    | insert a s _ ih =>
      intro c e hc
      by_cases ha : TorusFourierNs6 X.map.ker ((16 : ℝ) • IsConvexMeasureExistsPred2 a)
      · exact ih c e fun b hb h => (eq_or_ne b a).elim (· ▸ ha) fun n => hc b (by simp [n, hb]) h
      obtain ⟨l, hl, ne⟩ : ∃ l, X.map l = 0 ∧ 1 - ex (2 * sym ((16 : ℝ) • IsConvexMeasureExistsPred2 a) l) ≠ 0 := by
        by_contra! h
        refine ha fun l hl => (Complex.exp_eq_one_iff.1 (sub_eq_zero.1 (h l hl)).symm).imp fun n hn => ?_
        exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
          (show _ * (sym ((16 : ℝ) • IsConvexMeasureExistsPred2 a) l : ℂ) = _ * (n : ℂ) by linear_combination hn)
      refine ih (fun b => (1 - ex (2 * sym ((16 : ℝ) • IsConvexMeasureExistsPred2 a) l))⁻¹ * (c b *
        (ex (2 * sym ((16 : ℝ) • IsConvexMeasureExistsPred2 b) l) - ex (2 * sym ((16 : ℝ) • IsConvexMeasureExistsPred2 a) l)))) ?_ fun b hb h => hc b ?_ ?_
      · have e' := hF.2 l hl
        conv_lhs at e' => rw [e, PolynomialRingsNs1402.sum_mem_lem_1646]
        simp only [PolynomialRingsNs1402.sum_mem_lem_46, CombinatoricsGraphNs30.matrix_linear_eq_lem_13630 hl] at e'
        simp only [mul_smul, ← Finset.smul_sum, sub_smul, smul_sub, Finset.sum_sub_distrib, e',
          smul_comm (c _) (ex (2 * sym ((16 : ℝ) • IsConvexMeasureExistsPred2 a) l)), ← e]
        rw [← smul_sub, eq_inv_smul_iff₀ ne, sub_smul, one_smul]
      · exact fun m => (Finset.mem_insert.1 m).elim (fun n => h (by simp [n])) hb
      · exact fun z => h (by simp [z])
  obtain ⟨c, e⟩ := X.absDef_314.submodule_abs_le_of_matrix_lem (m := 16 * k) ⟨8 * k, by ring⟩ (mul_ne_zero (by norm_num) X.ne_zero) hF.1
    (by simpa using hF.matrix_linear_iff_lem_10.period)
  exact key Finset.univ c e fun b hb => absurd (Finset.mem_univ b) hb

end CoreArithmeticNs2522
