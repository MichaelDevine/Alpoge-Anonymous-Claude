module

public import Proofs.WittSubspace.Frames2WittSubspaceNs1136Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

namespace WittSubspaceNs646

variable {p : ℕ} [Fact p.Prime]

theorem witt_eq_lem_150 {n : ℕ} (hn : 0 < n) {x y : WittSubspaceNs46 p} (hxy : (p : WittSubspaceNs46 p) ^ n ∣ x - y) :
    WittVector.constantCoeff x = WittVector.constantCoeff y := by
  obtain ⟨c, hc⟩ := hxy
  have hp : WittVector.constantCoeff (p : WittSubspaceNs46 p) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero _ p
  have h := congrArg (WittVector.constantCoeff (p := p) (R := MatrixLinearNs370.AlgClosureLoc6 p)) hc
  rw [map_sub, map_mul, map_pow, hp, zero_pow hn.ne', zero_mul] at h
  exact sub_eq_zero.mp h

theorem witt_eq_of_matrix_lem_8 {B : Type} {n : ℕ} (hn : 0 < n) {g h : Matrix B B (WittSubspaceNs46 p)}
    (hgh : ∀ a b, (p : WittSubspaceNs46 p) ^ n ∣ g a b - h a b) :
    g.map WittVector.constantCoeff = h.map WittVector.constantCoeff :=
  Matrix.ext fun a b => witt_eq_lem_150 hn (hgh a b)

theorem witt_det_eq_of_matrix_lem {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (WittSubspaceNs46 p)) :
    WittVector.constantCoeff g.det = (g.map WittVector.constantCoeff).det := by
  rw [RingHom.map_det]; rfl

theorem witt_subspace_prop_of_matrix_det_lem_4 {B σ : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (WittSubspaceNs46 p)} {g : Matrix B B (WittSubspaceNs46 p)}
    (hL : IsFrame L) (hg : IsUnit g.det) : IsFrame (L * g) := by
  set g' := g.map (WittVector.constantCoeff (p := p) (R := MatrixLinearNs370.AlgClosureLoc6 p))
  have hg' : IsUnit g' := by
    rw [Matrix.isUnit_iff_isUnit_det, ← witt_det_eq_of_matrix_lem]; exact hg.map _
  have hrows : (fun α l => ((L * g) α l).coeff 0) =
      fun α => Matrix.vecMulLinear g' (fun l => (L α l).coeff 0) := by
    funext α l
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply, g', Matrix.map_apply,
      ← WittVector.constantCoeff_apply, map_sum, map_mul]
  unfold IsFrame
  rw [hrows]
  refine LinearIndependent.map' hL _ (LinearMap.ker_eq_bot.mpr ?_)
  exact Matrix.vecMul_injective_iff_isUnit.mpr hg'

theorem witt_subspace_dvd_of_matrix_lem {B σ : Type} [Fintype B] {n : ℕ} (L : Matrix σ B (WittSubspaceNs46 p)) {g h : Matrix B B (WittSubspaceNs46 p)}
    (hgh : ∀ a b, (p : WittSubspaceNs46 p) ^ n ∣ g a b - h a b) (α : σ) (l : B) :
    (p : WittSubspaceNs46 p) ^ n ∣ (L * g) α l - (L * h) α l := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (hgh k l) _

end WittSubspaceNs646

open WittSubspaceNs646 in
theorem witt_subspace_eq_lem_926 : WittSubspaceNs646 := by
  intro p _ _ W n ζ ξ κ hn _ _ hξ B _ _ g h hgh hg
  obtain ⟨diff_det_eq_of_matrix_lem_6, matrix_linear_mem_of_ideal_lem_42⟩ := hg
  refine ⟨?_, fun Z I τ _ _ L a IsConvexMeasureExistsPred82 hL => ?_⟩
  · refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, witt_det_eq_of_matrix_lem, ← witt_eq_of_matrix_lem_8 hn hgh, ← witt_det_eq_of_matrix_lem]
    exact (diff_det_eq_of_matrix_lem_6.map WittVector.constantCoeff).ne_zero
  · obtain ⟨E, hE, h_step_hyp_47996⟩ := matrix_linear_mem_of_ideal_lem_42 Z L a IsConvexMeasureExistsPred82 hL
    refine ⟨E, hE, fun ε hε => ?_⟩
    obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h_mem_hyp_2430⟩ := h_step_hyp_47996 ε hε
    refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun i => ?_⟩
    have hc := hξ.congr Z (L i * g) (L i * h) (a i) IsConvexMeasureExistsPred82 (witt_subspace_prop_of_matrix_det_lem_4 (hL i) diff_det_eq_of_matrix_lem_6) (witt_subspace_dvd_of_matrix_lem (L i) hgh)
    have hi : MatrixLinearExpansionNs (artin_galois_eq_lem_1890 hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε := h_mem_hyp_2430 i
    rw [hc] at hi
    exact hi

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
