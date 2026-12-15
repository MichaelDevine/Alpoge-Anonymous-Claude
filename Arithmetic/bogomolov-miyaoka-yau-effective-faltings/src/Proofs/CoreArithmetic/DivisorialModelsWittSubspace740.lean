module
public import Proofs.WittSubspace.DivisorialModelsExistsPred56
public import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open AbcStatement NumberField Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.CompleteVarieties Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390 Real

namespace WittSubspaceNs1040

theorem witt_subspace_prop_lem_740 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {u : Fin P.n → P.K} (h : g ≤ g')
    (hu : IsFrame g P T u) : IsFrame g' P T u :=
  ⟨fun l => artin_galois_prop_lem_3028 h (hu.1 l), hu.2⟩

theorem core_arithmetic_prop_lem_2676 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {e s : ℕ} {t : Fin s → P.K}
    {b : P.K} (h : g ≤ g') (hr : IsValExistsPred56 g P T e t b) : IsValExistsPred56 g' P T e t b := by
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩ := hr
  exact ⟨abelian_heights_prop_lem_648 h h1, h2, h3.trans h, h4.trans h, fun j => artin_galois_prop_lem_3028 h (h5 j),
    artin_galois_prop_lem_3028 h core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩

theorem core_arithmetic_prop_lem_2374 {e e' : ℕ} {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : CoreArithmeticNs62 K F} (h : e ≤ e')
    (hz : IsWittSubspaceMemPred14 e' y z) : IsWittSubspaceMemPred14 e y z :=
  fun f hf => hz f (artin_galois_prop_lem_3028 h hf)

theorem core_arithmetic_eq_lem_340 (hP : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F) {a b : ℕ}
    (hab : a ≤ b) (hb : w.bound (factorial_2 b) = 1) : w.bound (factorial_2 a) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hab
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, mul_zero] at hc
      exact absurd hc (Nat.factorial_pos b).ne'
    · exact h0
  have hfac : factorial_2 b = factorial_2 a * ⟨c, hcpos⟩ := PNat.eq (by simp only [factorial_2, PNat.mul_coe, PNat.mk_coe]; exact hc)
  obtain ⟨h1, hmul, -, -⟩ := (hP F).2.1 w (factorial_2 a) ⟨c, hcpos⟩
  have h2 := ((hP F).2.1 w ⟨c, hcpos⟩ 1).1
  rw [hfac, hmul] at hb
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

end WittSubspaceNs1040

open WittSubspaceNs1040 in
theorem witt_subspace_eq_lem_1180 : WittSubspaceNs1040 := by
  intro hP G G' matrix_eq_zero_lem_168 hR g L P T e s t b u _ hL hreg hu F _ _ z w hz hw ht hu1
  have hG := matrix_eq_zero_lem_168.1
  have h_step_hyp_46212 : ∀ j ≤ g, G^[j] g ≤ G' g := fun j hj =>
    (hG.core_arithmetic_le_lem_3712 (hj.trans (hG.core_arithmetic_le_lem_262 99 g))).trans (by simpa using matrix_eq_zero_lem_168.2 g)
  have key : ∀ j ≤ L, ∃ u', IsFrame (G^[j] g) P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧
      (1 ≤ w (z.val b) * w (z.val (P.matrixDetDef_90 u')) ^ e ∨
        exp (j * Place.logNorm (.inr w)) * w (z.val (P.matrixDetDef_90 u)) ≤ w (z.val (P.matrixDetDef_90 u'))) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨u, hu, hu1, Or.inr (by simp)⟩
    | succ j ih =>
      intro hj
      obtain ⟨v, core_arithmetic_eq_lem_15176, hv1, matrix_eq_of_mvpoly_poly_lem_14⟩ := ih (by omega)
      have h_mem_hyp_4124 : j + 1 ≤ g := hj.trans hL
      have hmono : G^[j] g ≤ G^[j + 1] g := hG.core_arithmetic_le_lem_2330 (by omega) le_rfl
      rcases matrix_eq_of_mvpoly_poly_lem_14 with hstop | h_finrank_le_hyp_142
      · exact ⟨v, witt_subspace_prop_lem_740 hmono core_arithmetic_eq_lem_15176, hv1, Or.inl hstop⟩
      · have h_sum_le_hyp_66 : G (G^[j] g) = G^[j + 1] g := (Function.iterate_succ_apply' G j g).symm
        have hle : G (G^[j] g) ≤ G' g := h_sum_le_hyp_66 ▸ h_step_hyp_46212 (j + 1) h_mem_hyp_4124
        have h_ne_zero_hyp_298 : g ≤ G^[j] g := hG.core_arithmetic_le_lem_262 j g
        obtain ⟨v', hv', h_step_hyp_55756, artin_galois_eq_of_mvpoly_poly_lem_392⟩ := hR (G^[j] g) 1 P T e s t b v rfl (by omega)
          (core_arithmetic_prop_lem_2676 h_ne_zero_hyp_298 hreg) core_arithmetic_eq_lem_15176 F z w (core_arithmetic_prop_lem_2374 hle hz)
          (core_arithmetic_eq_lem_340 hP _ hle hw) ht hv1
        refine ⟨v', h_sum_le_hyp_66 ▸ hv', h_step_hyp_55756, ?_⟩
        rcases artin_galois_eq_of_mvpoly_poly_lem_392 with h | h
        · exact Or.inl h
        · right
          calc exp (((j + 1 : ℕ) : ℝ) * Place.logNorm (.inr w)) * w (z.val (P.matrixDetDef_90 u))
              = exp (((1 : ℕ) : ℝ) * Place.logNorm (.inr w)) *
                  (exp ((j : ℝ) * Place.logNorm (.inr w)) * w (z.val (P.matrixDetDef_90 u))) := by
                rw [← mul_assoc, ← Real.exp_add]
                congr 2
                push_cast
                ring
            _ ≤ exp (((1 : ℕ) : ℝ) * Place.logNorm (.inr w)) * w (z.val (P.matrixDetDef_90 v)) :=
                mul_le_mul_of_nonneg_left h_finrank_le_hyp_142 (exp_pos _).le
            _ ≤ w (z.val (P.matrixDetDef_90 v')) := h
  obtain ⟨u', hu', h_step_hyp_16400, matrix_eq_of_mvpoly_poly_lem_14⟩ := key L le_rfl
  exact ⟨u', witt_subspace_prop_lem_740 (h_step_hyp_46212 L hL) hu', h_step_hyp_16400, matrix_eq_of_mvpoly_poly_lem_14⟩

end Arithmetic2.DivisorialModels
