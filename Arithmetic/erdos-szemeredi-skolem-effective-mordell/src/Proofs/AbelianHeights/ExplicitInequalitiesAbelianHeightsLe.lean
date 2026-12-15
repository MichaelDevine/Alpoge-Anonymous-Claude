module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticLe
public import Proofs.AbelianHeights.Bounded2AbelianHeights172
public import Proofs.AbelianHeights.Bounded2ProdEq206
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

namespace Arithmetic2.V.Bounded2.ExplicitInequalities

open AbcStatement NumberField Height Module Arithmetic2.V.EffectiveForm

namespace AbelianHeightsNs174

theorem abelian_heights_le_lem_1112 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : (g + 1) * G g + 1 ≤ G' g := by
  obtain ⟨hlt, -, -, hmono, h_eq_hyp_3802, -⟩ := core_arithmetic_eq_lem_4820 G hG.1
  have h1 : g + 1 ≤ G^[1] g := by simpa using hlt g
  have h2 : G g ≤ G^[1] g := by simp
  have h3 : (g + 1) * G g ≤ G^[2] g := (h_eq_hyp_3802 1 g _ _ h1 h2).2.1
  have h4 : 1 ≤ G^[2] g := by
    show 1 ≤ G (G g)
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hlt _)
  exact (h_eq_hyp_3802 2 g _ _ h3 h4).1.trans ((hmono 3 99 g g (by norm_num) le_rfl).trans (hG.2 g))

theorem log_height_coeff_prop_of_poly_lem {F : Type} [Field F] [NumberField F] (p : Polynomial F) (hp : p ≠ 0) :
    logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) ≤
      ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff) := by
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have supp_deg_mem_lem : logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) =
      logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) := by
    rw [← logHeight_smul_eq_logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) (inv_ne_zero hl)]
    congr 1
    funext e
    simp [div_eq_inv_mul]
  rw [supp_deg_mem_lem, ← logHeight_comp_equiv Fin.revPerm]
  have matrix_linear_le_lem_796 : ((fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) ∘ Fin.revPerm) 0 = 1 := by
    simp [Polynomial.coeff_natDegree, hl]
  refine (Arithmetic2.V.Bounded2.abelian_heights_eq_lem_3080 F _ matrix_linear_le_lem_796).trans (le_of_eq ?_)
  exact Equiv.sum_comp Fin.revPerm (fun e : Fin (p.natDegree + 1) => logHeight₁ (p.coeff e / p.leadingCoeff))

end AbelianHeightsNs174

open AbelianHeightsNs174 in
theorem mvpoly_poly_exists_lem_202 : AbelianHeightsNs174 := by
  intro G G' hlift hquot g F τ _ _ _ w x R hR ⟨k, hk⟩ hx
  obtain ⟨p, h_step_hyp_13888⟩ : ∃ p : Polynomial F, p = R.map (MvPolynomial.aeval w).toRingHom := ⟨_, rfl⟩
  have hcoeff : ∀ j, p.coeff j = MvPolynomial.aeval w (R.coeff j) := fun j => by
    rw [h_step_hyp_13888, Polynomial.coeff_map]
    rfl
  have hp : p ≠ 0 := fun h => hk (by rw [← hcoeff, h, Polynomial.coeff_zero])
  have hpx : p.eval x = 0 := by
    rw [h_step_hyp_13888, Polynomial.eval_map]
    exact hx
  have IsPolyCoeffNatDegLePred6 : p.natDegree ≤ g := by
    rw [h_step_hyp_13888]
    exact Polynomial.natDegree_map_le.trans hR.1
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hS : 0 ≤ ∑ l, ht (w l) := Finset.sum_nonneg fun l _ => div_nonneg (zero_le_logHeight₁ _) hd.le
  have h_step_hyp_40776 : ∀ j, logHeight₁ (p.coeff j / p.leadingCoeff) ≤
      finrank ℚ F * (G g * (1 + ∑ l, ht (w l))) := by
    intro j
    have hlead : p.coeff p.natDegree = p.leadingCoeff := rfl
    have hQ : QuotOfSize g w (p.coeff j / p.leadingCoeff) := by
      refine ⟨R.coeff j, R.coeff p.natDegree, hR.2 j, hR.2 _, ?_, ?_⟩
      · rw [← hcoeff, hlead]
        exact hl
      · rw [← hcoeff, ← hcoeff, hlead]
        field_simp
    have h := hquot g F τ w _ hQ
    have h' : logHeight₁ (p.coeff j / p.leadingCoeff) / (finrank ℚ F : ℝ) ≤ G g * (1 + ∑ l, ht (w l)) := h
    rw [div_le_iff₀ hd] at h'
    exact h'.trans (le_of_eq (by ring))
  have hsum : ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff) ≤
      (g + 1) * (finrank ℚ F * (G g * (1 + ∑ l, ht (w l)))) := by
    have hnn : (0 : ℝ) ≤ finrank ℚ F * (G g * (1 + ∑ l, ht (w l))) := by positivity
    calc ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff)
        ≤ ∑ _e : Fin (p.natDegree + 1), (finrank ℚ F : ℝ) * (G g * (1 + ∑ l, ht (w l))) :=
          Finset.sum_le_sum fun e _ => h_step_hyp_40776 e
      _ = (p.natDegree + 1) * (finrank ℚ F * (G g * (1 + ∑ l, ht (w l)))) := by simp
      _ ≤ (g + 1) * (finrank ℚ F * (G g * (1 + ∑ l, ht (w l)))) := by
          gcongr
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := Arithmetic2.V.Bounded2.abelian_heights_ne_zero_lem_236 F p x hp hpx
  have h_eq_hyp_4968 := log_height_coeff_prop_of_poly_lem p hp
  have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hc : ((g : ℝ) + 1) * G g + 1 ≤ G' g := by exact_mod_cast abelian_heights_le_lem_1112 hlift g
  show logHeight₁ x / (finrank ℚ F : ℝ) ≤ _
  rw [div_le_iff₀ hd]
  have h_log_hyp_218 : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F * (1 + ∑ l, ht (w l)) :=
    mul_le_mul_of_nonneg_left (by linarith) hd.le
  calc logHeight₁ x
      ≤ (g + 1) * (finrank ℚ F * (G g * (1 + ∑ l, ht (w l)))) + finrank ℚ F * (1 + ∑ l, ht (w l)) := by
        linarith
    _ = (((g : ℝ) + 1) * G g + 1) * (1 + ∑ l, ht (w l)) * finrank ℚ F := by ring
    _ ≤ G' g * (1 + ∑ l, ht (w l)) * finrank ℚ F :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by linarith)) hd.le

end Arithmetic2.V.Bounded2.ExplicitInequalities
