import Proofs.WittSubspace.WittSubspaceNs682Submodule274
import Proofs.WittSubspace.WittSubspaceNs682FrameSubmoduleCoeffIff
import Proofs.WittSubspace.WittSubspaceNs682SpanDerivTotDeg

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)
open WittSubspaceNs682

private theorem sum_eq_lem_1752 {p : ℕ} {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : CombinatoricsGraphNs4 fun _ : ι => m + 1) :
    ∑ l, absDef_436 p I l = Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : ι => m + 1 => p ^ v.1.2) I := by
  simp only [absDef_436, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem sum_le_lem_290 {p : ℕ} {m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (hΓ : 2 * m + 2 ≤ Γ) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) : 2 * ∑ k, absDef_436 p I k ≤ index p m Γ I := by
  rw [sum_eq_lem_1752, index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  simp only [smul_eq_mul]
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

theorem polynomial_rings_eq_lem_6544 : IsWittSubspaceEqPred434 := by
  intro val_fld_5846 hSub p _ m Γ θ c k K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ x v A w I' I hΓ hk hρ hx hI
  rw [coeff_eq_of_mvpoly_poly_lem_176 ρ x v A I' I]
  refine witt_subspace_mem_of_witt_mvpoly_lem ρ x v A _ _ _ fun d hd => ⟨⟨sum_prop_of_witt_mvpoly_lem hSub hΓ ρ x v A I' I d hd,
    witt_subspace_prop_of_witt_mvpoly_lem_36 hSub ρ x v A I' I d hd⟩, witt_subspace_prop_of_witt_mvpoly_lem_86 val_fld_5846 hSub w ρ x v A I' I d
      (by omega) hρ hx ?_⟩
  have h1 := sum_prop_of_witt_mvpoly_lem hSub hΓ ρ x v A I' I d hd
  have h2 := witt_subspace_prop_of_witt_mvpoly_lem_36 hSub ρ x v A I' I d hd
  have h3 := sum_le_lem_290 (p := p) hΓ I
  have h4 := sum_le_lem_290 (p := p) hΓ I'
  rw [sum_eq_lem_1752] at h4
  have h5 := Finset.sum_compl_add_sum A (fun a => absDef_436 p I a)
  have core_arithmetic_eq_lem_23628 : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  generalize (θ + 1) * p ^ m = B at hI core_arithmetic_eq_lem_23628
  generalize k * p ^ m = C at core_arithmetic_eq_lem_23628 ⊢
  omega

end Arithmetic2.FixedDegree
