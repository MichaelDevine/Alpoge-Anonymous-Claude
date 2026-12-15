import Proofs.WittSubspace.PolynomialRingsNs52WittSubspaceAbs
import Proofs.WittSubspace.WittSubspaceNs60WittSubspaceLePart2

namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open Arithmetic2.V.WittSubspaceNs60
open Fintype (card)

theorem witt_subspace_eq_lem_392 : WittSubspaceNs678 := by
  intro hP hCD G G' hGG' hSR ζ φ _ _ d A g C hg h_mem_hyp_1704
  obtain ⟨⟨hmono, deriv_coeff_nat_deg_le_lem_6⟩, core_arithmetic_le_of_exp_norm_lem⟩ := hGG'
  have ideal_mem_lem_130 : ∀ b, b + 2 ≤ G b := fun b =>
    (Nat.le_self_pow (by omega) (b + 2)).trans (deriv_coeff_nat_deg_le_lem_6 b)
  have coreArithmeticDef_2274 : id ≤ G := fun b => (Nat.le_add_right b 2).trans (ideal_mem_lem_130 b)
  have h_le_hyp_13138 : g + 2 ≤ G g := ideal_mem_lem_130 g
  have h5 : 5 * G g ≤ G (G g) := by
    have h1 : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := deriv_coeff_nat_deg_le_lem_6 (G g)
    nlinarith
  have h_dvd_hyp_186 : (5 * G g) ^ 5 ≤ G' g :=
    calc (5 * G g) ^ 5 ≤ (5 * G g + 2) ^ (5 * G g + 2) :=
          (Nat.pow_le_pow_left (by omega) 5).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (5 * G g) := deriv_coeff_nat_deg_le_lem_6 _
      _ ≤ G^[3] g := hmono h5
      _ ≤ G^[3] (G^[96] g) := hmono.iterate 3 (Function.id_le_iterate_of_id_le coreArithmeticDef_2274 96 g)
      _ = G^[99] g := (Function.iterate_add_apply G 3 96 g).symm
      _ ≤ G' g := core_arithmetic_le_of_exp_norm_lem g
  have matrix_linear_eq_lem_5466 : d ≤ g := by omega
  have h_le_hyp_6738 : (g : ℝ) + 2 ≤ G g := by exact_mod_cast h_le_hyp_13138
  refine ⟨(5 * G g) ^ 5, h_dvd_hyp_186, witt_subspace_prop_of_finrank_abs_lem finrank_lt_lem_84 hP hCD d A _ C (G d) (G g)
    (fun F _ _ hd x m hm => hd ▸ hSR F x m hm) (by linarith) ?_ ?_ ?_ ?_ (by linarith) ?_ ?_⟩
  · have : (d : ℝ) ≤ g := by exact_mod_cast matrix_linear_eq_lem_5466
    linarith
  · have : (card ζ : ℝ) ≤ g := by exact_mod_cast (by omega : card ζ ≤ g)
    linarith
  · have : (card φ : ℝ) ≤ g := by exact_mod_cast (by omega : card φ ≤ g)
    linarith
  · have : (A : ℝ) ≤ g := by exact_mod_cast (by omega : A ≤ g)
    linarith
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hmono matrix_linear_eq_lem_5466
  · push_cast
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (G g)) 5]

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
