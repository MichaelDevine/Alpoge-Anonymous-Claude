import Proofs.Finset.FinsetSum2
import Proofs.General.AuxLemmas117
import Proofs.MvPolynomial.MvpolyMatrixFinset
import Proofs.NumberField.NumberFieldMvpolyFinrankLe16
import Proofs.NumberField.NumberFieldPlaceMatrixNeZero3
import Proofs.MvPolynomial.MvpolyFinsetCard12
import Proofs.NumberField.NumberFieldMvpolyMatrix5
import Proofs.General.AuxLemmas70
import Proofs.MvPolynomial.Mvpoly25

namespace aux_sym_5167.AuxNs2305.AuxNs4577
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.AuxNs2305.AuxNs6858

theorem aux_lem_30166 {e e' : ℕ → ℕ} (h : numberFieldPlaceMvpolyDef_14 e e) (le : ∀ g, e g ≤ e' g) : numberFieldPlaceMvpolyDef_14 e' e' :=
  fun g σ ν _ _ _ _ ρ h₁ h₂ F _ _ h₃ x v h₄ => (h g σ ν ρ h₁ h₂ F h₃ x v h₄).imp
    (fun ⟨H, h₀, hB, hH⟩ => ⟨H, h₀, ⟨hB.1.trans (le g), hB.2.trans (Nat.pow_le_pow_right two_pos (le g))⟩, hH⟩)
    fun k a b ha hb => (k a b ha hb).trans (add_le_add le_rfl (Nat.cast_le.2 (le g)))

theorem aux_le_lem_9721 {K : ℕ → ℕ} (h : aux_sym_8606 K) (g : ℕ) : V.AuxNs1303.auxDef_9291 g ≤ K^[99 ^ 1] g :=
  have a : 10 ^ 8 * (g + 1) ^ 3 ≤ K^[5] g := h.aux_sym_351 (h.up ((by norm_num : 10 ^ 8 ≤ 10 ^ 9).trans (h.aux_le_lem_152 g))
    (by omega)) (h.aux_sym_32 (h.aux_sym_266 (h.aux_sym_582 2 g) (aux_le_lem_6237 h (by omega) le_rfl))
      (aux_le_lem_6237 h (by omega) (by omega)))
  h.up (h.aux_sym_1341 (h.aux_sym_1341 (h.aux_sym_1341 (h.aux_sym_1341 (h.aux_sym_1341 a))))) (by omega)

theorem aux_sym_8315 {K : ℕ → ℕ} (h : aux_sym_8606 K) : aux_sym_340.numberFieldPlaceMvpolyDef_2 K^[99 ^ 2] :=
  aux_sym_340.aux_lem_23333 _ _ (h.aux_sym_1034 1 fun _ => le_rfl) (aux_lem_5177 _ _ (h.aux_sym_1034 0 fun _ => le_rfl))
    (aux_lem_30166 V.AuxNs1303.aux_lem_10243.1 (aux_le_lem_9721 h))

theorem aux_sym_3533 {K : ℕ → ℕ} (h : aux_sym_8606 K) : auxDef_1798 (aux_sym_1727 K) :=
  AuxNs105.AuxNs2938.AuxNs3168.aux_lem_7040 AuxNs105.AuxNs2938.AuxNs3168.aux_lem_15769 V.AuxNs417.aux_lem_15452 _ _
    (h.aux_sym_1034 2 fun b => h.aux_sym_1554 (by norm_num) b) (aux_sym_8315 h)
    (aux_sym_8946.aux_lem_15168 _ _ (h.aux_sym_1034 1 fun _ => le_rfl))
    (aux_sym_8946.aux_lem_2020 _ _ (h.aux_sym_1034 1 fun _ => le_rfl))

end aux_sym_5167.AuxNs2305.AuxNs4577
