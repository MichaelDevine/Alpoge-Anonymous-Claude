module
public import Proofs.MvPolynomial.MvpolyDetDerivLe
public import Proofs.Derivation.DerivationMvpolyMatrixDefs
public import Proofs.MvPolynomial.MvpolyFinsetCard16

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs5494
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs890.aux_sym_7242

namespace AuxNs2262

theorem aux_lem_519 {K : Type} [Field K] [CharZero K] {n : ℕ} {z z' : Fin n → K} (hz : IsTranscendenceBasis ℚ z)
    (hz' : AlgebraicIndependent ℚ z') : IsTranscendenceBasis ℚ z' :=
  hz'.isTranscendenceBasis_of_trdeg_le_of_finite hz.cardinalMk_eq_trdeg.symm.le

theorem aux_lem_22956 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs5212 a G) {K : Type} [Field K] [CharZero K] {n : ℕ}
    {z y : Fin n → K} (hz : IsTranscendenceBasis ℚ z) (hn : n ≤ a) (hy : IsTranscendenceBasis ℚ y) {g : ℕ}
    (hyg : ∀ l, aux_sym_9536 g z (y l)) {x : K} (hx : aux_sym_9536 g z x) : aux_sym_9536 (G g) y x := by
  haveI := hy.isAlgebraic
  exact (hG.field K n z hz hn).base g (Fin n) y x hy.1 hyg hx (Algebra.IsAlgebraic.isAlgebraic x)

end AuxNs2262

theorem aux_lem_20137 : AuxNs2262 := by
  intro a G G' h_step_49494 g K _ _ n z z' h_step_26873 hz' h_step_32892
  have hG : AuxNs5212 a G := h_step_49494.1
  obtain ⟨hz, hn, s, hs, w, hw, hgen⟩ := h_step_26873
  have hb : IsTranscendenceBasis ℚ z' := AuxNs2262.aux_lem_519 hz hz'
  have hb' : IsTranscendenceBasis ℚ z := hz
  have fwd : ∀ h, g ≤ h → ∀ x, aux_sym_9536 h z x → aux_sym_9536 (G h) z' x := fun h hgh x hx =>
    AuxNs2262.aux_lem_22956 hG hz hn hb (fun l => aux_sym_10705 hgh (h_step_32892 l)) hx
  have h_step_45611 : ∀ l, aux_sym_9536 (G (g + 1)) z' (z l) := fun l =>
    fwd (g + 1) (by omega) (z l) (aux_sym_10705 (by omega) (aux_sym_6159.AuxNs2262.aux_lem_13324 z l))
  have one : ∀ h, G h ≤ G' h := fun h => show G^[1] h ≤ G' h from h_step_49494.le (by norm_num) le_rfl
  refine ⟨⟨hb, hn, s, hs, w, fun l => aux_sym_10705 (one g) (fwd g le_rfl (w l) (hw l)), hgen⟩,
    fun h hh x => ⟨fun hx => aux_sym_10705 (one h) (fwd h hh x hx), fun hx => ?_⟩⟩
  have h_step_23650 : h + 1 ≤ G (h + 1) := hG.aux_sym_582 1 (h + 1)
  have h_step_14939 : aux_sym_9536 (G (G (h + 1))) z x :=
    AuxNs2262.aux_lem_22956 hG hb hn hb' (g := G (h + 1))
      (fun l => aux_sym_10705 (hG.mono (by omega)) (h_step_45611 l)) (aux_sym_10705 (by omega) hx)
  have aux_sym_10764 : h + 1 ≤ G h := by have := hG.aux_sym_266 h; omega
  exact aux_sym_10705 ((hG.mono (hG.mono aux_sym_10764)).trans (show G^[3] h ≤ G' h from h_step_49494.le (by norm_num) le_rfl))
    h_step_14939

end aux_sym_5167.AuxNs5494
