import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPolyPred164
import Proofs.WittSubspace.PolynomialRingsNs52WittSubspaceLe

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceNs70
open Arithmetic2.V.WittSubspaceNs60 (specialize WittSubspaceNs468 AbelianHeightsStateNs CoreArithmeticNs596)
open Arithmetic2.V.EffectiveForm (Bounded2)
open Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.WittSubspaceNs168 (witt_subspace_prop_of_witt_mvpoly_lem_92 witt_subspace_prop_of_mvpoly_poly_lem_190)
open Fintype (card)

namespace PolynomialRingsNs270

theorem polynomial_rings_prop_of_mvpoly_poly_lem_778 (hL : WittSubspaceStruct50) {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' B B' : ℕ} {ρ J : ℝ} {c : γ → 𝓞 F}
    {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F} (h : MvpolyPolyStruct200 den num k B ρ J c z τ M) (hk : k ≤ k')
    (hB : B' ≤ B) (matrix_eq_zero_lem_168 : 0 ≤ J) : MvpolyPolyStruct200 den num k' B' ρ J c z τ M where
  IsLogPrimeEqPred := ((hL F).2 B').2.2 B hB |>.trans h.IsLogPrimeEqPred
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  artin_galois_ne_zero_of_matrix_det_lem := h.artin_galois_ne_zero_of_matrix_det_lem
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) matrix_eq_zero_lem_168)⟩

end PolynomialRingsNs270

open PolynomialRingsNs270 in
theorem tot_deg_le_lem_24 : PolynomialRingsNs270 := by
  intro hL G G' hG witt_mvpoly_poly_le_lem_6 bound core_arithmetic_prop_lem_2590 γ α β σ _ _ _ _ den num e u n k κ g r hn hk hg hden hnum hr
  classical
  have IsPolyCoeffNatDegLePred6 : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have h_finrank_le_hyp_42 : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, abs_exists_of_submodule_lem_2⟩ := witt_mvpoly_poly_le_lem_6 n g hn
  set a : ℕ := k * (k * t + 1) with ha
  obtain ⟨E, k', h_exp_eq_hyp_8, hk'⟩ := abs_exists_of_submodule_lem_2 k κ a
  set g' : ℕ := g + 2 * a + G (n + g + k + κ + a) with hg'
  have hgg : g ≤ g' := by omega
  have hsize : n + max k k' + a + a + κ + E + card γ + card α + card β + card σ ≤ g' := by
    have : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega
  have hr' : 1 ≤ (g' : ℝ) * r := by
    have hr0 : 0 ≤ r := by
      by_contra hneg
      have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.1 hneg).le
      linarith
    exact hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hgg) hr0)
  obtain ⟨ρ, hρ, h_eq_hyp_1326⟩ := core_arithmetic_prop_lem_2590 γ α β σ den num e u n (max k k') a a κ E g' r hn hsize
    (witt_subspace_prop_of_mvpoly_poly_lem_190 hden hgg) (fun l => witt_subspace_prop_of_mvpoly_poly_lem_190 (hnum l) hgg) hr'
  have h_lt_hyp_894 : 0 < ρ := by
    by_contra hneg
    have : (G g' : ℝ) * ρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.1 hneg)
    linarith
  have h_le_hyp_724 : G g' ≤ G' g := by
    have h0 : g ≤ G^[0] g := le_rfl
    have hn1 : n ≤ G^[0] g := by simp; omega
    have schemes_curves_mem_lem_272 : k ≤ G^[0] g := by simp; omega
    have h_le_hyp_2576 : κ ≤ G^[0] g := by simp; omega
    have hng : n + g ≤ G^[1] g := hG.1.log_le_lem_14 hn1 h0
    have polynomial_rings_eq_lem_2624 : t ≤ G^[2] g := ht.trans (hG.1.abelian_heights_le_lem_2 hng)
    have core_arithmetic_eq_lem_17526 : k * t ≤ G^[3] g := hG.1.tensor_liouville_le_lem_8 (hG.1.up schemes_curves_mem_lem_272 (by norm_num)) polynomial_rings_eq_lem_2624
    have matrix_linear_le_lem_796 : 1 ≤ G^[3] g := hG.1.up (i := 0) (show 1 ≤ g by omega) (by norm_num)
    have h_le_hyp_3708 : k * t + 1 ≤ G^[4] g := hG.1.log_le_lem_14 core_arithmetic_eq_lem_17526 matrix_linear_le_lem_796
    have h_le_hyp_13106 : a ≤ G^[5] g := hG.1.tensor_liouville_le_lem_8 (hG.1.up schemes_curves_mem_lem_272 (by norm_num)) h_le_hyp_3708
    have h_step_hyp_44948 : n + g + k ≤ G^[2] g := hG.1.log_le_lem_14 (hG.1.up hng (by norm_num)) (hG.1.up schemes_curves_mem_lem_272 (by norm_num))
    have h_eq_hyp_1790 : n + g + k + κ ≤ G^[3] g := hG.1.log_le_lem_14 h_step_hyp_44948 (hG.1.up h_le_hyp_2576 (by norm_num))
    have h_le_hyp_1400 : n + g + k + κ + a ≤ G^[6] g := hG.1.log_le_lem_14 (hG.1.up h_eq_hyp_1790 (by norm_num)) h_le_hyp_13106
    have h_le_hyp_6126 : G (n + g + k + κ + a) ≤ G^[7] g := hG.1.abelian_heights_le_lem_2 h_le_hyp_1400
    have htwo : 2 ≤ G^[5] g :=
      hG.1.up (i := 1) (show 2 ≤ G g by have := hG.1.witt_subspace_le_lem_236 g; omega) (by norm_num)
    have h_step_hyp_34306 : 2 * a ≤ G^[6] g := hG.1.tensor_liouville_le_lem_8 htwo h_le_hyp_13106
    have h_le_hyp_9834 : g + 2 * a ≤ G^[7] g := hG.1.log_le_lem_14 (hG.1.up h0 (by norm_num)) h_step_hyp_34306
    have h_le_hyp_9156 : g' ≤ G^[8] g := hG.1.log_le_lem_14 h_le_hyp_9834 h_le_hyp_6126
    exact hG.le (hG.1.abelian_heights_le_lem_2 h_le_hyp_9156) (by norm_num)
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_le_hyp_724) h_lt_hyp_894.le),
    fun F _ _ J γ' c z τ M hP hγ hnorm sumDef_588 => ?_⟩
  have matrix_eq_zero_lem_168 : 0 < J := pos_of_mul_pos_right
    (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.IsLogPrimeEqPred)) h_lt_hyp_894.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (log_height_ne_zero_lem_4 (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have core_arithmetic_exists_lem_758 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine h_eq_hyp_1326 F J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (polynomial_rings_prop_of_mvpoly_poly_lem_778 hL hP (le_max_left _ _) h_le_hyp_724 matrix_eq_zero_lem_168.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (a : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp h_not_hyp_164 h_le_hyp_9414
    exact witt_subspace_prop_of_witt_mvpoly_lem_92 (hk' p (MatrixLinearNs370.AlgClosureLoc6 p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (IsPolyCoeffNatDegLePred6 _ _) (fun l => h_finrank_le_hyp_42 l _ _) h_le_hyp_9414 hτ
      (sumDef_588 p s (lt_of_le_of_lt (le_max_left _ _) hp) h_not_hyp_164)) (le_max_right _ _)

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
