module
public import Proofs.PolynomialRings.SharpFormMvpolyPolySum

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm

namespace PolynomialRingsNs652

private theorem polynomial_rings_le_lem_1226 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' := by
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem log_le_lem_1384 {X : ℕ} (hX : 2 ≤ X) : 0 ≤ Real.log X :=
  Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))

private theorem polynomial_rings_le_lem_1100 {n N : ℕ} {t : ℝ} (h : n ≤ N) (ht : 0 ≤ t) :
    (n : ℝ) * t ≤ (N : ℝ) * t :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) ht

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_168 {ι : Type} {k k' Q : ℕ} {J : ℝ} {H : MvPolynomial ι ℤ} (hk : k ≤ k')
    (h : Arithmetic2.ArtinGaloisNs60 k Q J H) : Arithmetic2.ArtinGaloisNs60 k' Q J H :=
  ⟨h.1.trans hk, h.2⟩

end PolynomialRingsNs652

open PolynomialRingsNs652 in
theorem polynomial_rings_eq_lem_6498 : PolynomialRingsNs652 := by
  intro F _ 𝒢 a X L L' J hD
  obtain ⟨_, _, _, hX, m, hm, hH⟩ := hD
  have diff_on_diff_exists_lem_8 := log_le_lem_1384 hX
  refine ⟨?_, fun a₁ L₁ L₁' hs ha hL hL' ↦ ⟨hs, ha, hL, hX, m, ?_, ?_⟩⟩
  · exact (polynomial_rings_le_lem_1100 (Nat.pow_le_pow_left (by omega) _) diff_on_diff_exists_lem_8).trans hm
  · exact (polynomial_rings_le_lem_1100 (Nat.pow_le_pow_right (by omega) (polynomial_rings_le_lem_1226 hL')) diff_on_diff_exists_lem_8).trans hm
  · exact fun H coeff_ne_zero_of_val_lem h_step_hyp_30148 ↦ hH H coeff_ne_zero_of_val_lem (polynomial_rings_prop_of_mvpoly_poly_lem_168 (polynomial_rings_le_lem_1226 hL') h_step_hyp_30148)

end Arithmetic2.V.SharpForm
