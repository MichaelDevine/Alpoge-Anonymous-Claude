module
public import Proofs.PolynomialRings.PolynomialRingsNs1842LogLe14
public import Proofs.PolynomialRings.PolynomialRingsNs1842MatrixDetSum
public import Proofs.PolynomialRings.DivisorialModelsMvpolyPolyNe

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390

namespace PolynomialRingsNs720

theorem artin_galois_prop_lem_30 {K : Type} [Field K] [CharZero K] {n : ℕ} {z z' : Fin n → K} (hz : IsTranscendenceBasis ℚ z)
    (hz' : AlgebraicIndependent ℚ z') : IsTranscendenceBasis ℚ z' :=
  hz'.isTranscendenceBasis_of_trdeg_le_of_finite hz.cardinalMk_eq_trdeg.symm.le

theorem polynomial_rings_prop_lem_1408 {a : ℕ} {G : ℕ → ℕ} (hG : ArtinGaloisNs2378 a G) {K : Type} [Field K] [CharZero K] {n : ℕ}
    {z y : Fin n → K} (hz : IsTranscendenceBasis ℚ z) (hn : n ≤ a) (hy : IsTranscendenceBasis ℚ y) {g : ℕ}
    (hyg : ∀ l, AlgOfSize g z (y l)) {x : K} (hx : AlgOfSize g z x) : AlgOfSize (G g) y x := by
  haveI := hy.isAlgebraic
  exact (hG.field K n z hz hn).base g (Fin n) y x hy.1 hyg hx (Algebra.IsAlgebraic.isAlgebraic x)

end PolynomialRingsNs720

theorem polynomial_rings_eq_lem_4464 : PolynomialRingsNs720 := by
  intro a G G' h_step_hyp_55878 g K _ _ n z z' h_mem_hyp_2074 hz' h_step_hyp_37254
  have hG : ArtinGaloisNs2378 a G := h_step_hyp_55878.1
  obtain ⟨hz, hn, s, hs, w, hw, hgen⟩ := h_mem_hyp_2074
  have hb : IsTranscendenceBasis ℚ z' := PolynomialRingsNs720.artin_galois_prop_lem_30 hz hz'
  have hb' : IsTranscendenceBasis ℚ z := hz
  have fwd : ∀ h, g ≤ h → ∀ x, AlgOfSize h z x → AlgOfSize (G h) z' x := fun h hgh x hx =>
    PolynomialRingsNs720.polynomial_rings_prop_lem_1408 hG hz hn hb (fun l => artin_galois_prop_lem_3028 hgh (h_step_hyp_37254 l)) hx
  have h_eq_hyp_7932 : ∀ l, AlgOfSize (G (g + 1)) z' (z l) := fun l =>
    fwd (g + 1) (by omega) (z l) (artin_galois_prop_lem_3028 (by omega) (DivisorialModels.PolynomialRingsNs720.mvpoly_poly_ne_lem_8 z l))
  have one : ∀ h, G h ≤ G' h := fun h => show G^[1] h ≤ G' h from h_step_hyp_55878.le (by norm_num) le_rfl
  refine ⟨⟨hb, hn, s, hs, w, fun l => artin_galois_prop_lem_3028 (one g) (fwd g le_rfl (w l) (hw l)), hgen⟩,
    fun h hh x => ⟨fun hx => artin_galois_prop_lem_3028 (one h) (fwd h hh x hx), fun hx => ?_⟩⟩
  have h_step_hyp_26740 : h + 1 ≤ G (h + 1) := hG.core_arithmetic_le_lem_262 1 (h + 1)
  have h_step_hyp_16948 : AlgOfSize (G (G (h + 1))) z x :=
    PolynomialRingsNs720.polynomial_rings_prop_lem_1408 hG hb hn hb' (g := G (h + 1))
      (fun l => artin_galois_prop_lem_3028 (hG.mono (by omega)) (h_eq_hyp_7932 l)) (artin_galois_prop_lem_3028 (by omega) hx)
  have mvpoly_poly_ideal_exists_lem_42 : h + 1 ≤ G h := by have := hG.log_le_lem_14 h; omega
  exact artin_galois_prop_lem_3028 ((hG.mono (hG.mono mvpoly_poly_ideal_exists_lem_42)).trans (show G^[3] h ≤ G' h from h_step_hyp_55878.le (by norm_num) le_rfl))
    h_step_hyp_16948

end Arithmetic2.PolynomialRingsNs1842
