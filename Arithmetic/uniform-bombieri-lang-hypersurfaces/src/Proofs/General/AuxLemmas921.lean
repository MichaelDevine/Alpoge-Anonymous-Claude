import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly72
import Proofs.General.AuxLemmas835
import Proofs.General.AuxLemmas844
import Proofs.General.AuxLemmas880
import Proofs.NumberField.NumberFieldMvpolyFinrankLe16
import Proofs.NumberField.NumberFieldMvpolyFinset14
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly101
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly70
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation26
import Proofs.General.AuxLemmas60
import Proofs.NumberField.NumberFieldEq3
import Proofs.NumberField.NumberFieldFinrankLog17
import Proofs.Valuation.ValuationDerivationMatrixEq6
import Proofs.NumberField.NumberFieldMatrixNorm
import Proofs.NumberField.NumberFieldValuationDerivationEq2
import Proofs.NumberField.NumberFieldMvpolyCardEq
import Proofs.NumberField.NumberFieldPlaceMvpolyEq24
import Proofs.NumberField.NumberFieldExp
import Proofs.NumberField.NumberFieldMvpolyMatrixEqZero6

namespace aux_sym_5167.aux_sym_7962.Cone
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.AuxNs416 aux_sym_5167.aux_sym_6159 AuxNs2938

theorem aux_lem_1126 {G₀ G : ℕ → ℕ} (t : AuxNs210 G) (le : ∀ b, G₀ b ≤ G b) (frames : numberFieldPlaceMvpolyDef_14 G₀ G₀) :
    AuxStruct79 (aux_sym_1727 (aux_sym_1727 (aux_sym_1727 (aux_sym_1727 G)))) := by
  have h₀ := t.good
  have h₁ := h₀.aux_sym_1727
  have h₂ := h₁.aux_sym_1727
  have h₃ := h₂.aux_sym_1727
  have pl := aux_lem_18416
  have fr : AuxNs5983 G^[99 ^ 0] fun H => numberFieldPlaceMvpolyDef_14 H H := fun H h g σ ν _ _ _ _ ρ hc hρ F _ _ hF x v hx =>
    (frames g σ ν ρ hc hρ F hF x v hx).imp (AuxNs890.aux_sym_7242.aux_lem_7501 ((le g).trans (h g)))
      fun b a a' ha ha' => (b a a' ha ha').trans (add_le_add le_rfl (Nat.cast_le.2 ((le g).trans (h g))))
  have aux_sym_7115 := h₀.aux_lem_28837 0 fun _ h => aux_lem_5177 _ _ h
  have aux_sym_8370 := h₀.aux_lem_28837 0 fun _ h => Field.aux_lem_31731 _ _ h (t.aux_sym_8186.at h₀ 0)
  have aux_sym_783 := h₀.aux_lem_28837 0 fun _ h =>
    aux_lem_23689 t.fld_2448 _ _ h (t.aux_sym_8186.at h₀ 0) (t.aux_sym_4025.at h₀ 0) (t.aux_sym_940.at h₀ 0)
  have aux_sym_2058 := h₀.aux_lem_28837 1 fun _ h => Field.aux_lem_5308 _ _ h (t.aux_sym_8186.at h₀ 1) (aux_sym_7115.at h₀ 1)
  have aux_sym_3879 := h₀.aux_lem_28837 1 fun _ h => AuxNs228.aux_lem_16204 _ _ h (t.aux_sym_8186.at h₀ 1) (aux_sym_8370.at h₀ 1)
  have aux_sym_5926 := h₀.aux_lem_28837 2 fun _ h => aux_sym_340.aux_lem_31466 _ _ h (t.aux_sym_8186.at h₀ 2) (aux_sym_2058.at h₀ 2) (fr.at h₀ 2)
  have pt := h₀.aux_lem_28837 2 fun _ h => aux_lem_24771 pl _ _ h (t.aux_sym_8186.at h₀ 2) (aux_sym_3879.at h₀ 2)
  have fs := h₀.aux_lem_28837 3 fun _ h => (aux_lem_32083 pl _ _ h (t.aux_sym_8186.at h₀ 3) (t.aux_sym_9085.at h₀ 3)).1 (aux_sym_5926.at h₀ 3)
  have sh := h₀.aux_lem_28837 3 fun _ h => aux_lem_25825 _ _ h (t.aux_sym_8186.at h₀ 3) (t.aux_sym_9085.at h₀ 3) (pt.at h₀ 3)
  have aux_sym_8154 := h₀.aux_lem_28837 (P := fun H => auxDef_1158 H (· = 1)) 4 fun _ h =>
    aux_lem_9219 _ _ h (t.aux_sym_8186.at h₀ 4) (sh.at h₀ 4) (aux_sym_783.at h₀ 4)
  have l₁ := t.aux_sym_8186.next h₀
  have c₁ := t.aux_sym_9085.next h₀
  have aux_sym_3724 := h₁.aux_lem_28837 0 fun _ h => AuxNs4368.aux_lem_4013 t.dual t.ext t.aux_sym_10751 _ _ h (l₁.at h₁ 0)
    (c₁.at h₁ 0) (t.aux_sym_4310.at h₁ 0) (t.model.at h₁ 0)
  have pa := h₁.aux_lem_28837 1 fun _ h => AuxNs4368.aux_lem_5709 pl _ _ h (l₁.at h₁ 1) (c₁.at h₁ 1)
    ((pt.next h₀).at h₁ 1) (aux_sym_3724.at h₁ 1)
  have aux_sym_4713 := h₁.aux_lem_2203 (P := fun H => auxDef_1158 H fun _ => True) fun _ h => aux_lem_11395 pl _ _ h ((aux_sym_8154.next h₀).at h₁ 0)
  have aux_sym_5026 := h₂.aux_lem_28837 0 fun _ h => aux_lem_13240 pl _ _ h ((l₁.next h₁).at h₂ 0) ((pa.next h₁).at h₂ 0)
    (aux_sym_4713.at h₂ 0)
  exact ⟨aux_lem_26247 pl, aux_sym_279.aux_lem_16388,
    aux_sym_279.AuxNs1369 aux_sym_279.aux_sym_654 aux_sym_279.aux_lem_16388, AuxNs6255.aux_sym_7389.fld_346,
    ((pa.next h₁).next h₂).next h₃, (aux_sym_5026.next h₂).next h₃, (((fs.next h₀).next h₁).next h₂).next h₃⟩

theorem aux_lem_21376 (e : AuxNs2938.AuxNs5867) (p : Cone.AuxNs5867) {G₀ G : ℕ → ℕ} (h₀ : aux_sym_8606 G) (h_step_44909 : ∀ b, G₀ b ≤ G b)
    (frames : numberFieldPlaceMvpolyDef_14 G₀ G₀) : AuxNs5983 (aux_sym_1727^[10] G) auxDef_14184 := by
  have t := aux_lem_27563 (h₀.aux_sym_9103 3) fun _ h => aux_lem_22941 _ _ ⟨h₀, h⟩
  have le := fun b => ((h_step_44909 b).trans (h₀.aux_sym_4452 0 3 b)).trans ((h₀.aux_sym_9103 3).aux_sym_5424 b)
  have aux_sym_4751 : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[10] G = f (f (f (f (f (f (f (f^[3] G))))))) := fun _ => rfl
  rw [aux_sym_4751]
  generalize aux_sym_1727 (aux_sym_1727^[3] G) = H at t le
  have h₄ := t.good
  exact aux_lem_849 t p h₄.aux_sym_1727.aux_sym_1727.aux_sym_1727.aux_sym_1727 (fun b => (((h₄.aux_sym_5424 b).trans (h₄.aux_sym_1727.aux_sym_5424 b)).trans
    (h₄.aux_sym_1727.aux_sym_1727.aux_sym_5424 b)).trans (h₄.aux_sym_1727.aux_sym_1727.aux_sym_1727.aux_sym_5424 b)) (aux_lem_1126 t le frames) (aux_lem_1679 t e p)

end aux_sym_5167.aux_sym_7962.Cone
