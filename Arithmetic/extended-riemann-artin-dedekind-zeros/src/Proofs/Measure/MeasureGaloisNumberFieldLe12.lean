module

public import Proofs.Measure.MeasureGaloisNumberFieldLe295
public import Proofs.Galois.GaloisNumberFieldFinrankLt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3919.MeasureGaloisNs17
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs205

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ}
  (R : AuxNs205 w sc c B)

theorem dist_finset_le_of_alg_hom_lem_2 {m q n : ℕ} [NeZero q] {a : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a)
    (hq : aux_sym_7570 w sc m q) (hn : n ≤ m) {aux_sym_6930 aux_sym_9057 e₁ τ₁ ε₁ : ℝ}
    (J : ∀ τ : L ≃ₐ[ℚ] L, w.AuxStruct96 sc.ω τ q n (a τ) aux_sym_6930 aux_sym_9057 e₁ τ₁ ε₁)
    (hst : ∀ τ, AuxNs5949 n (a τ)) (he₁ : e₁ ≤ 1) {G' : ℝ} (hG : sc.G ≤ G') (hΛ : (G' / sc.e) ^ 20 ≤ sc.ω.Λ)
    (hR : aux_sym_6930 ≤ G') (h_step_16121 : aux_sym_9057 ≤ G') (hε : ε₁ ≤ 1 / (20 * Fintype.card w.D)) {X : aux_sym_1797 → aux_sym_8728 w.D q}
    (hX : AuxNs2909 X)
    (h_step_24901 : ∀ P ∈ sc.ω.S, ∀ τ : L ≃ₐ[ℚ] L, ∃ E : aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.AuxNs4512 P n τ₁ E (w.algHomDef_175 τ X)) :
    dist (aux_sym_4518 Finset.univ fun τ => (J τ).Y X) (R.aux_sym_3555 a q X) ≤
      Fintype.card w.D * (1000 * e₁ + 1000 * aux_sym_2300 (2 * τ₁) sc.T) + sc.e * sc.T ^ 2 := by
  have hmono : ∀ {x : w.W.M.F} {e : ℝ}, w.aux_sym_49 x sc.G sc.G e → w.aux_sym_49 x G' G' e := fun h =>
    aux_sym_9833.Field.AuxNs305.AuxNs1686.aux_sym_49.mono (h := h) (hR := hG) (hB := hG) (he := le_rfl)
  let sc' : AuxStruct286 := { sc with G := G', aux_sym_10381 := sc.aux_sym_10381.trans hG, fld_1990 := hΛ }
  let R' : AuxNs205 w sc' c B :=
    { aux_sym_3555 := R.aux_sym_3555
      eqv := fun ha hq => R.eqv ha hq
      aux_sym_3123 := fun X ha hq hX => R.aux_sym_3123 X ha hq hX
      fix := fun X ha hq hX => R.fix X ha hq hX
      approx := fun X ha hq hX => hmono (R.approx X ha hq hX)
      zero := R.zero
      fld_2934 := fun m a q _ X κ hν ha hq hX hκ => by
        have h := R.fld_2934 m a q X κ hν ha hq hX hκ
        unfold aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs6522 at h ⊢
        exact ⟨h.1, hmono h.2.1, h.2.2⟩ }
  exact R'.dist_finset_le_of_alg_hom_lem_3 hc ha hq hn J hst he₁ hR h_step_16121 hε hX h_step_24901

end aux_sym_10207.AuxNs3919.MeasureGaloisNs17

end
