import Proofs.WittSubspace.RelativeFormWittSubspaceStruct94
import Proofs.PolynomialRings.ExplicitInequalitiesPolynomialRingsMvpolyPart2

noncomputable section
namespace Arithmetic2.RelativeForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Arithmetic2.V.WittSubspaceNs60 (specialize WittSubspaceNs468 AbelianHeightsStateNs CoreArithmeticNs596)
open Arithmetic2.V.EffectiveForm (Bounded2)
open Fintype (card)

namespace PolynomialRingsNs1112

theorem polynomial_rings_le_lem_1446 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))

theorem polynomial_rings_le_lem_406 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := polynomial_rings_le_lem_1446 hG x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega

theorem polynomial_rings_le_lem_918 {k t y : ℕ} (hk : k ≤ y) (ht : t ≤ y) : k * (k * t + 1) ≤ (y + 2) ^ 4 := by
  have h1 : k * t ≤ y * y := Nat.mul_le_mul hk ht
  have h2 : k * (k * t + 1) ≤ y * (y * y + 1) := Nat.mul_le_mul hk (by omega)
  refine h2.trans ?_
  nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]

end PolynomialRingsNs1112

open PolynomialRingsNs1112 Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.WittSubspaceNs168 in
theorem polynomial_rings_eq_lem_1400 : PolynomialRingsNs1112 := by
  intro hL a G G' core_arithmetic_exists_lem_630 witt_mvpoly_poly_le_lem_6 bound core_arithmetic_prop_lem_2590 γ α β σ _ _ _ _ den num e u n k κ g Q r hσ hn hk hg hden hnum hr
  classical
  have hG := core_arithmetic_exists_lem_630.1
  have hmono := hG.1
  have IsPolyCoeffNatDegLePred6 : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have h_finrank_le_hyp_42 : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, h_step_hyp_14332⟩ := witt_mvpoly_poly_le_lem_6 n g hn
  set A : ℕ := k * (k * t + 1) with hA
  obtain ⟨E, k', h_exp_eq_hyp_8, hk'⟩ := h_step_hyp_14332 k κ A
  set subsetLogPrice : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + A + A + κ + E + card γ + card α + card β + card σ ≤ subsetLogPrice := by omega
  obtain ⟨ρ, hρ, h_eq_hyp_1326⟩ := core_arithmetic_prop_lem_2590 γ α β σ den num e u n (max k k') A A κ E subsetLogPrice Q r hσ hn hsize
    (witt_subspace_prop_of_mvpoly_poly_lem_190 hden (by omega)) (fun l => witt_subspace_prop_of_mvpoly_poly_lem_190 (hnum l) (by omega)) hr
  have h1 := polynomial_rings_le_lem_406 hG g
  have h2 := polynomial_rings_le_lem_406 hG (G g)
  have h3 := polynomial_rings_le_lem_406 hG (G (G g))
  have h4 := polynomial_rings_le_lem_406 hG (G (G (G g)))
  have h5 := polynomial_rings_le_lem_406 hG (G (G (G (G g))))
  have core_arithmetic_eq_lem_23628 := polynomial_rings_le_lem_406 hG (G (G (G (G (G g)))))
  have h7 := polynomial_rings_le_lem_406 hG (G (G (G (G (G (G g))))))
  have h_dvd_hyp_98 := polynomial_rings_le_lem_406 hG (G (G (G (G (G (G (G g)))))))
  have h_eq_hyp_32 := polynomial_rings_le_lem_406 hG (G (G (G (G (G (G (G (G g))))))))
  have polynomial_rings_eq_lem_2624 : t ≤ G (G g) := ht.trans (hmono (by omega))
  have val_fld_2980 : A ≤ G (G (G g)) := (polynomial_rings_le_lem_918 (by omega) polynomial_rings_eq_lem_2624).trans (polynomial_rings_le_lem_1446 hG _)
  have hsum : n + g + k + κ + A ≤ G (G (G (G g))) := by omega
  have h_le_hyp_2660 : E + k' ≤ G (G (G (G (G g)))) := h_exp_eq_hyp_8.trans (hmono hsum)
  have h_le_hyp_3882 : subsetLogPrice ≤ G (G (G (G (G (G g))))) := by omega
  have val_fld_4214 : G subsetLogPrice ≤ G' g := by
    refine (hmono h_le_hyp_3882).trans (le_trans ?_ (core_arithmetic_exists_lem_630.2 g))
    have core_arithmetic_eq_lem_2660 : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [core_arithmetic_eq_lem_2660]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G subsetLogPrice := by positivity
  have h_lt_hyp_894 : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) val_fld_4214) h_lt_hyp_894.le), ?_⟩
  intro F _ _ J γ' c z τ M hP hγ hnorm sumDef_588
  have matrix_eq_zero_lem_168 : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.IsLogPrimeEqPred)) h_lt_hyp_894.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (WittSubspaceNs70.log_height_ne_zero_lem_4 (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have core_arithmetic_exists_lem_758 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine h_eq_hyp_1326 F J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (AllDegreesForm.WittSubspaceNs612.ExplicitInequalities.PolynomialRingsNs270.polynomial_rings_prop_of_mvpoly_poly_lem_778 hL hP (le_max_left _ _) val_fld_4214 matrix_eq_zero_lem_168.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (A : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp h_not_hyp_164 h_le_hyp_9414
    exact witt_subspace_prop_of_witt_mvpoly_lem_92 (hk' p (MatrixLinearNs370.AlgClosureLoc6 p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (IsPolyCoeffNatDegLePred6 _ _) (fun l => h_finrank_le_hyp_42 l _ _) h_le_hyp_9414 hτ
      (sumDef_588 p s (lt_of_le_of_lt (le_max_left _ _) hp) h_not_hyp_164)) (le_max_right _ _)

end Arithmetic2.RelativeForm
