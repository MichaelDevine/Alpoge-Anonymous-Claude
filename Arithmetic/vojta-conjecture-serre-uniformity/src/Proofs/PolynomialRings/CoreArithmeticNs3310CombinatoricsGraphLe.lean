module
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
open WittSubspaceNs424 NumberField Height MvPolynomial Module Arithmetic2.V.EffectiveForm Arithmetic2.V.PolynomialRingsNs106

namespace PolynomialRingsNs780

private theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

private theorem polynomial_rings_le_lem_1000 {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G b ≤ G' b := by
  refine le_trans ?_ (h.2 b)
  rw [Function.iterate_succ_apply']
  exact h.1.1 (Function.id_le_iterate_of_id_le (combinatorics_graph_le_lem_1332 h.1) 98 b)

private theorem core_arithmetic_le_lem_6308 {ι B : Type} [DecidableEq B] {β : ι → B} {m n : ℕ} {H : MvPolynomial ι ℤ}
    (h : ConvexMeasurePermNs β m H) (hmn : m ≤ n) : ConvexMeasurePermNs β n H :=
  ⟨h.1, h.2.1.trans hmn, fun α => (h.2.2 α).trans hmn⟩

private theorem discr_log_abs_le_lem_16 (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

end PolynomialRingsNs780

open PolynomialRingsNs780 in
theorem abelian_heights_eq_lem_2538 : AbelianHeightsNs478 := by
  intro h_step_hyp_18150 G G' hL hN n σ ν B _ _ _ _ _ _ β ρ hn hρ F _ _ x v h0 diff_det_eq_of_matrix_lem_6 core_arithmetic_eq_lem_15176 h_val_lt_hyp_10
  let S : System := { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (hρ i).1 }
  have hB : S.ConvexMeasureNs48 (1 / (n + 1)) (G n) fun d => (G (n + d) : ℝ) :=
    h_step_hyp_18150 S _ _ _ (by positivity) ((Nat.one_le_pow _ _ (by omega)).trans (hL.1.2 n)) (fun d => by positivity)
      fun lead hlead => hN S lead n hlead hn hρ
  rcases hB F x v ⟨h0, diff_det_eq_of_matrix_lem_6, core_arithmetic_eq_lem_15176, h_val_lt_hyp_10⟩ with ⟨H, hH, hs, hx⟩ | hle
  · exact Or.inl ⟨H, hH, core_arithmetic_le_lem_6308 hs (polynomial_rings_le_lem_1000 hL n), hx⟩
  · refine Or.inr (hle.trans ?_)
    simp only [System.rhs, wittSubspaceDef_390]
    gcongr
    · exact discr_log_abs_le_lem_16 F
    · exact_mod_cast polynomial_rings_le_lem_1000 hL _

end Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
