import Proofs.IntermediateField.IntermediateFieldMatrixComplex
import Proofs.Matrix.MatrixFinrankPrime
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly151
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix60
import Proofs.Matrix.MatrixDetTrace36

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs4685
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix AuxNs4961
open AuxNs5415 (finsetCardDef_20 auxDef_5478 auxDef_4536 auxDef_6750)
open aux_sym_6671.Top (aux_sym_10258)
open aux_sym_6671.W (auxDef_194)
open Module (finrank)
section
variable (S : aux_sym_10109) (D D' : AuxStruct54) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : aux_sym_3583 D'.n ℝ)
def auxDef_8928 (P P' : aux_sym_5527 D.n) (c : ℝ) := aux_sym_2926 fun h : aux_sym_2902.aux_sym_6445 ∧ 0 < c => h.1 D P P' c h.2
def auxDef_9022 := aux_sym_2926 fun h : aux_sym_2902.aux_sym_9099 => h D
def auxDef_1657 := aux_sym_2926 fun h : Top.auxDef_12990 ∧ aux_sym_10258 D D' α z => h.1 D D' α z h.2
def auxDef_11463 := aux_sym_2926 fun h : E.finrankDef_56 S ∧ D.Hom D' α => h.1 D D' α h.2
def auxDef_7109 (O : Set (aux_sym_3583 D.n ℝ)) := aux_sym_2926 fun h : Top.finrankDef_42 S D O => h
variable {D D'}
def auxDef_7417 (C : D.AuxNs171) (C' : D'.AuxNs171) := aux_sym_2926 fun h : Top.finrankDef_59 ∧ aux_sym_10258 D D' α z => h.1 D D' C C' α z h.2
end

def auxDef_5249 : Prop := ∀ D R, aux_sym_6058 R → AuxNs4961.aux_sym_1601 D R → ∃ c ≤ A 30 R, auxDef_11365 D c
def auxDef_2683 : Prop := ∀ (D : AuxStruct54) R z, aux_sym_6058 R → D.n ≤ R → auxDef_6426 ℝ R z → D.aux_sym_1508 (D.aux_decl_364 z) = ⊥ → aux_sym_2902.AuxNs4273 (D.aux_decl_364 z) (A 9 R)
def auxDef_566 : Prop := ∀ D D' R, aux_sym_2788 D R → aux_sym_2788 D' R → aux_sym_2788 (aux_sym_4804.aux_sym_2382 D D') (A 1 R)
def auxDef_12415 : Prop := ∀ (D : AuxStruct54) b B Γ, subgroupDef_26 D 3 b → aux_sym_10278.AuxNs5727 D Γ B → ∀ γ ∈ D.aux_sym_5807 3, ∃ t ∈ D.aux_sym_5807 3, aux_sym_4990 ((D.n * b + 1) ^ B) t ∧ γ * t⁻¹ ∈ Γ
def auxDef_1151 : Prop := ∀ F, AuxStruct114 F → aux_sym_4729.auxDef_12687 F → auxDef_4536 (aux_sym_8270 F)
def auxDef_10015 : Prop := ∀ F, AuxStruct114 F → aux_sym_3388.auxDef_11151 F → auxDef_6750 (aux_sym_8270 F)
def auxDef_3807 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) R, aux_sym_6058 R → AuxNs4961.aux_sym_1601 D R → finsetCardDef_20 D R → auxDef_5478 D R → AuxNs1367 C (A 99 R)
def auxDef_1058 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) b, aux_sym_6058 b → D.n ≤ b → aux_sym_1701 b (C.ζ 3) → AuxNs6837 C b → AuxNs4246 C b → AuxNs1367 C b → auxDef_4024 C (A 9 b)
def auxDef_1608 : Prop := ∀ D D' α z R, aux_sym_2788 D R → aux_sym_2788 D' R → AuxNs4330 R α → auxDef_6426 ℝ R z → aux_sym_10258 D D' α z → finsetCardDef_20 (aux_sym_4804.aux_sym_2382 D D') R →
  ∃ c ≤ A 99 R, auxDef_1657 D D' α z c

def finrankComplexCardDef_2 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] R (G : (κ → ℂ) × (κ' → ℂ) → Prop) p q k η, aux_sym_6058 R → Fintype.card κ ≤ R →
  Fintype.card κ' ≤ R → aux_sym_7604 R G → G (p, q) → {q' | G (p, q')}.Countable → aux_sym_4240 k η p →
    ∃ k', k ≤ k' ∧ finrank ℚ k' ≤ A 3 R * finrank ℚ k ∧ aux_sym_4240 k' (A 3 R * (η + 1)) q
def auxDef_4532 : Prop := ∀ (D D' : AuxStruct54) (C : D.AuxNs171) (C' : D'.AuxNs171) α z R, aux_sym_6058 R → C.r 3 ≤ R → C'.r 3 ≤ R → aux_sym_1701 R (C'.ζ 3) →
  (∀ y ∈ D.X, aux_sym_4062 α *ᵥ y + z ∈ D'.X) → aux_sym_7604 R (complexDef_366 D.X (C.θ 3) fun y => C'.θ 3 (aux_sym_4062 α *ᵥ y + z)) → auxDef_7417 α z C C' (A 20 R)
def auxDef_11457 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) R, aux_sym_6058 R → C.r 3 ≤ R → aux_sym_7604 R (complexDef_366 D.X (C.θ 3) (C.θ 3)) → AuxNs2420.mvpolyComplexEvalDef_33 C (A 20 R)
variable (F : ℕ → ℕ) (S : aux_sym_10109)
def AuxNs643 : Prop := ∀ D D' α R, aux_sym_2788 D R → aux_sym_2788 D' R → AuxNs4330 R α → D.Hom D' α → ∃ c ≤ F R, auxDef_11463 S D D' α c
def aux_sym_5538 : Prop := ∀ D R, aux_sym_2788 D R → AuxNs2420.mvpolyComplexEvalDef_33 (S.C D) (F R)
def auxDef_6147 : Prop := ∀ D U₀ R, aux_sym_5021.AuxNs3660 R D U₀ → ∃ c ≤ F R, auxDef_7109 S D (aux_sym_4713 U₀) c
def auxDef_1613 : Prop := auxDef_4532 → ∀ F S, AuxStruct114 F → AuxNs3439 F S → AuxNs643 (aux_sym_8270 F) S
def auxDef_5578 : Prop := auxDef_11457 → ∀ F S, AuxStruct114 F → AuxNs3439 F S → aux_sym_5538 (aux_sym_8270 F) S
def auxDef_12343 : Prop := auxDef_566 → auxDef_1608 → auxDef_4532 → ∀ F S, AuxStruct114 F → AuxNs3439 F S → aux_sym_5021.auxDef_407 F → auxDef_4536 F → auxDef_6147 F S → auxDef_37 (aux_sym_8270 F) S
def auxDef_4158 : Prop := auxDef_3807 → ∀ F S, AuxStruct114 F → auxDef_4536 F → auxDef_6750 F → auxDef_13293 (aux_sym_8270 F) S
theorem aux_sym_4329 {F S} (n : ∀ D, AuxStruct65 (S.C D)) (a : auxDef_37 F S) (b : aux_sym_6091 F S) (c : auxDef_13293 F S) : auxDef_12049 F := fun D C _ R s h _ => by
  obtain rfl : C = S.C D := h.choose_spec.trans (n D).choose_spec.symm
  exact ⟨a D R s, b D R s, c D R s⟩

def auxDef_1854 : Prop := ∀ D R, aux_sym_2788 D R → auxDef_194 D → ∃ c ≤ F R, aux_sym_2926 (fun h : aux_sym_10278.auxDef_10271 ∧ auxDef_194 D => h.1 D h.2 D.n) c
def auxDef_10588 : Prop := ∀ n R, aux_sym_6058 R → n ≤ R → ∃ c ≤ F R, aux_sym_2926 (fun h : aux_sym_10278.auxDef_1968 => h n) c
def auxDef_1618 : Prop := ∀ F, AuxStruct114 F → aux_sym_4729.auxDef_12687 F → aux_sym_5021.aux_sym_8373 F → aux_sym_6445.AuxNs1962 (aux_sym_8270 F)
def auxDef_3386 : Prop := auxDef_12415 → ∀ F, AuxStruct114 F → aux_sym_4729.auxDef_12687 F → aux_sym_6445.AuxNs1962 F → auxDef_1854 F → auxDef_10588 F → aux_sym_6445.auxDef_14081 (aux_sym_8270 F)
end aux_sym_4729.AuxNs4685
