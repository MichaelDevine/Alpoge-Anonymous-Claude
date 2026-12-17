import Proofs.NumberField.NumberFieldMatrixDet19

namespace AuxNs4304.AuxNs3983

open AuxNs2092.K aux_sym_1701 Matrix

variable {g k g' k' g'' k'' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ} {Y : AuxNs3983 g' k' Γ}
  {W : AuxNs3983 g'' k'' Γ}

theorem aux_iff_lem_123 {x : V (Fin g)} : x ∈ X.auxDef_170 ↔ ∃ a ∈ X.lattice, aux_sym_152 a = x := Iff.rfl

theorem Hom.aux_mem_lem_2211 (φ : Hom Y X) {x : V (Fin g')} (h : x ∈ Y.auxDef_170) : φ.real x ∈ X.auxDef_170 := by
  obtain ⟨a, ha, rfl⟩ := aux_iff_lem_123.1 h
  exact ⟨_, φ.lattice a ha, (φ.fld_2614 a).symm⟩

def Hom.comp (χ : Hom X W) (φ : Hom Y X) : Hom Y W where
  aux_sym_1762 := χ.aux_sym_1762 ∘ₗ φ.aux_sym_1762
  real := χ.real ∘ₗ φ.real
  fld_2614 a := by simp [φ.fld_2614, χ.fld_2614]
  linear := by
    obtain ⟨M, hM⟩ := χ.linear
    obtain ⟨N, hN⟩ := φ.linear
    exact ⟨M * N, fun a => by rw [LinearMap.comp_apply, hM, hN, mulVec_mulVec]⟩
  lattice a h := χ.lattice _ (φ.lattice a h)
  action σ a a' h := χ.action σ _ _ (φ.action σ a a' h)

theorem Hom.AuxNs437.comp {χ : Hom X W} {φ : Hom Y X} (h : χ.AuxNs437) (h' : φ.AuxNs437) :
    (χ.comp φ).AuxNs437 :=
  ⟨fun a b => (h.isometry _ _).trans (h'.isometry a b), fun a o => h'.reflects a (h.reflects _ o)⟩

variable (X) in
def Hom.aux_decl_6 : Hom X X := ⟨.id, .id, fun _ => rfl, ⟨1, fun _ => (one_mulVec _).symm⟩, fun _ h => h, fun _ _ _ h => h⟩

theorem Hom.aux_lem_18461 : (Hom.aux_decl_6 X).AuxNs437 := ⟨fun _ _ => rfl, fun _ h => h⟩

end AuxNs4304.AuxNs3983
