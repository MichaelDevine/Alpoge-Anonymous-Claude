import Proofs.MvPolynomial.MvpolyMatrixDet222
import Proofs.MvPolynomial.MvpolyMatrixDetLe42
import Proofs.Matrix.MatrixFinsetCardIff2
import Proofs.Polynomial.PolyCoprimeComplexLe
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly159
import Proofs.General.AuxLemmas1497
import Proofs.MvPolynomial.MvpolyMatrixDet236
import Proofs.Matrix.MatrixSubmoduleLinearMap124
import Proofs.General.AuxDefs62

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs399
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S MvPolynomial
open AuxNs1671 hiding aux_sym_6119
open aux_sym_9078 (aux_sym_3628 aux_sym_6119 aux_sym_6975 aux_sym_5808 aux_sym_9136 AuxNs5727 aux_sym_1465)
open aux_sym_2832 (co aux_sym_10858 aux_sym_9323 aux_sym_358 aux_sym_3063 aux_sym_6554)
open aux_sym_3620 (E Le aux_sym_6058 aux_sym_302 aux_sym_10407 aux_sym_8093)
open aux_sym_4729.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}

theorem aux_sym_722 (l : AuxNs5727 g M 𝒯) {U} (hU : U ∈ 𝒯) (m : ℕ) : ∃ K : ℝ, ∀ τ ∈ aux_sym_5808 g,
    (‖∏ c ∈ U, aux_sym_9136 M τ c‖ * ‖aux_sym_9136 M τ‖ ^ m) ^ 4 * (τ.map im).det ^ (4 ^ g + m) ≤ K := by
  choose K h using fun i => norm_le_lem_292 l hU (isHomogeneous_X_pow (R := ℂ) i m)
  refine ⟨∑ i, |K i|, fun τ t => ?_⟩
  have : Nonempty (aux_sym_6119 g M) := ⟨fun _ => ⟨0, l.1⟩⟩
  obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖aux_sym_9136 M τ i‖
  rw [le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) (norm_le_pi_norm _ i)]
  simpa only [map_mul, map_prod, map_pow, eval_X, norm_mul, norm_pow] using (h i τ t).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
theorem aux_sym_2622 (h : g ≤ R) (m : M ≤ R) : Le 20 R (8 * M ^ 2 * (Fintype.card (aux_sym_6119 g M)).factorial) := by
  rw [show Fintype.card (aux_sym_6119 g M) = M ^ (g + g) by simp]
  exact .mul (.mul .aux_sym_373 (.pow (.aux_decl_256 m) .aux_sym_373)) (.aux_lem_357 (.pow (.aux_decl_256 m) (.add (.aux_decl_256 h) (.aux_decl_256 h))))
theorem aux_ne_zero_lem_41 {b : ℕ} (h : g ≤ R) (m : b ≤ R) : aux_sym_2832.aux_sym_1874.aux_sym_3824 g b ≠ 0 ∧ Le 30 R (aux_sym_2832.aux_sym_1874.aux_sym_3824 g b) :=
  have c : ∀ {j}, Le j R b := .aux_decl_256 m
  have f : Le 10 R ((1 + 2 * (b + 4 ^ g * b)) * b) := .mul (.add .aux_sym_373 (.mul .aux_sym_373 (.add c (.mul (.pow .aux_sym_373 (.aux_decl_256 h)) c)))) c
  ⟨by unfold aux_sym_2832.aux_sym_1874.aux_sym_3824; positivity,
    .add f.mono (.mul .aux_sym_373 (.add (.add (.add .aux_sym_373 (.mul .aux_sym_373 (.add c c))) (.add .aux_sym_373 (.mul .aux_sym_373 c))) (.mul c (.add .aux_sym_373 f.mono))))⟩
theorem prod_le_of_finset_lem_13 {ι : Type} (s : Finset ι) {f : ι → ℝ} (h : ∀ i, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun i _ => h i

end AuxNs5875.AuxNs399
