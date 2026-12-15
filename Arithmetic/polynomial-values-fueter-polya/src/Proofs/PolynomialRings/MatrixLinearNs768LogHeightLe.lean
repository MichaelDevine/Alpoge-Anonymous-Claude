module
public import Proofs.WittSubspace.MatrixLinearNs768MatrixLinearNs82
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768
open AbcStatement NumberField MvPolynomial Module Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field

private theorem log_height_le_lem_50 (x : ℚ) : 0 ≤ ht x := by
  unfold ht; positivity

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : Bounded2 e P) :
    Bounded2 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  abelian_heights_prop_lem_178 h hx

private theorem abelian_heights_prop_lem_492 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (he : e ≤ e') (hr : r ≤ r') (h : Arithmetic2.V.IsMvpolyPolyExistsPred246 e r t) : Arithmetic2.V.IsMvpolyPolyExistsPred246 e' r' t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, fun α => (hc α).trans hr, hz⟩

namespace ComplexAnalyticNs64
variable (X : ComplexAnalyticNs64)

private theorem polynomial_rings_le_lem_1326 {g g₁ : ℕ} (h : g ≤ g₁) (hX : X.PolynomialRingsNs10 g) : X.PolynomialRingsNs10 g₁ := by
  obtain ⟨hi, hb, ht, hc, ⟨h1, h2, h3⟩⟩ := hX
  exact ⟨hi, hb, ht, hc.trans h, fun j => artin_galois_prop_lem_3028 h (h1 j), fun l => artin_galois_prop_lem_3028 h (h2 l),
    fun i => artin_galois_prop_lem_3028 h (h3 i)⟩

private theorem abelian_heights_prop_lem_436 {g g₁ : ℕ} {J : ℝ} (h : g ≤ g₁) (matrix_eq_zero_lem_168 : 0 ≤ J) (hX : X.IsWittSubspaceLePred144 g J) : X.IsWittSubspaceLePred144 g₁ J := by
  have hm : (g : ℝ) * J ≤ g₁ * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) matrix_eq_zero_lem_168
  exact ⟨fun l => (hX.1 l).trans hm, fun i => (hX.2 i).trans hm⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_168 {N N₁ : ℕ} {J : ℝ} (h : N₁ ≤ N) (hX : X.ArtinGaloisNs60 N J) : X.ArtinGaloisNs60 N₁ J := by
  refine ⟨(Nat.cast_le.mpr h).trans hX.1, fun k => ?_⟩
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (log_height_le_lem_50 _)).trans (hX.2 k)

private theorem abelian_heights_prop_lem_332 {e e' : ℕ} {r r' : ℝ} (he : e ≤ e') (hr : r ≤ r') (hX : X.ArtinGaloisNs346 e r) : X.ArtinGaloisNs346 e' r' :=
  hX.imp (abelian_heights_prop_lem_178 he) (abelian_heights_prop_lem_492 he hr)

end ComplexAnalyticNs64

theorem polynomial_rings_le_lem_592 : IsWittSubspaceLePred140 := by
  intro G G' X g g₁ k J hG hg hg₁ hG' ⟨hsize, h_log_le_hyp_74, g', hg', h_step_hyp_30148, h_eq_hyp_3552⟩
  have matrix_eq_zero_lem_168 : 0 ≤ J := (Nat.cast_nonneg _).trans h_step_hyp_30148.1
  have h₁ : g₁ ≤ G^[k] g' := hg₁.trans (hG.core_arithmetic_le_lem_2330 le_rfl hg')
  have h₂ : G (g' + g₁) ≤ G' g' := by
    have hs : g' + g₁ ≤ G^[k + 1] g' := hG.log_le_lem_14 (hG.core_arithmetic_le_lem_262 k g') h₁
    exact ((hG.abelian_heights_le_lem_2 hs).trans (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl)).trans (hG' g' hg')
  have h₃ : G g₁ ≤ G' g :=
    ((hG.abelian_heights_le_lem_2 hg₁).trans (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl)).trans (hG' g le_rfl)
  have h₄ : J / ((g' + g₁ : ℕ) + 1 : ℝ) ≤ J / (g' + 1 : ℝ) :=
    div_le_div_of_nonneg_left matrix_eq_zero_lem_168 (by positivity) (by push_cast; linarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)])
  refine ⟨X.polynomial_rings_le_lem_1326 hg hsize, X.abelian_heights_prop_lem_436 hg matrix_eq_zero_lem_168 h_log_le_hyp_74, g' + g₁, by omega, X.polynomial_rings_prop_of_mvpoly_poly_lem_168 h₂ h_step_hyp_30148,
    fun hx => h_eq_hyp_3552 (X.abelian_heights_prop_lem_332 h₃ h₄ hx)⟩
