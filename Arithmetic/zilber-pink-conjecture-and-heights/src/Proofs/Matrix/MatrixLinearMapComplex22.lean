import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix30
import Proofs.Scheme.SchemeNumberFieldMvpoly10
import Proofs.MvPolynomial.MvpolyMatrixTrace17
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank15
import Proofs.MvPolynomial.MvpolyMatrixComplex96
import Proofs.MvPolynomial.MvpolyMatrixFinrank28

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.H
open Matrix aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218
open aux_sym_4729 (aux_sym_6058 A AuxStruct114 aux_sym_8270 aux_sym_7604 aux_sym_2788 AuxNs4330 AuxNs3439)
open aux_sym_9078 (aux_sym_5591 aux_sym_9136 aux_sym_5808)
open aux_sym_9078.F (aux_sym_4243)
def matrixLinearMapDef_13 : Prop := ∀ (D : AuxStruct54) U y, D.aux_sym_7570 U y → ∃ (H : AuxStruct54) (φ : Matrix (Fin D.n) (Fin H.n) ℚ), φ.rank = H.n ∧
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) ∧ LinearMap.range φ.mulVecLin = D.aux_sym_1508 U ∧ y - aux_sym_4062 φ *ᵥ H.y₀ ∈ aux_sym_4713 (U ⊓ D.aux_sym_5619 U) ∧
  (fun x => aux_sym_4062 φ *ᵥ x + (y - aux_sym_4062 φ *ᵥ H.y₀)) '' H.X = D.aux_sym_179 U y
def complexProdDef_14 : Prop := aux_sym_2902.auxDef_2564 fun g D _ π => ∀ M 𝒯 R, aux_sym_9078.AuxNs5727 g M 𝒯 → 3 ∣ M → aux_sym_6058 R → g ≤ R → M ≤ R → D.n ≤ R →
  ∃ (Λ : _) (k m : ℕ) (H : _ → ℂ) (t : _ → aux_sym_9078.aux_sym_3628 g), aux_sym_10278.AuxNs5727 D Λ (A 3 R) ∧ k + m ≤ A 3 R ∧ (∀ τ ∈ aux_sym_5808 g, t (π τ) = τ) ∧
    (∀ y ∈ D.X, H y ≠ 0) ∧ aux_sym_2902.MvpolySubgroupComplexStruct4 D M Λ k fun y (I : Fin m → aux_sym_9078.aux_sym_6119 g M) => H y * ∏ l, aux_sym_9136 M (t y) (I l)
def auxDef_10406 : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 R Y Z, aux_sym_9078.F.AuxNs400 X θ 𝒯 → aux_sym_6058 R → Fintype.card κ ≤ R → aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 θ) Y →
  Maximal (fun W => aux_sym_9078.F.auxDef_14139 X (aux_sym_4243 θ) W ∧ W ⊆ Y) Z → (aux_sym_7604 R fun z => ∃ p ∈ Y, aux_sym_5591 (θ p) z) → aux_sym_7604 (A 9 R) fun z => ∃ p ∈ Z, aux_sym_5591 (θ p) z
def auxDef_7877 : Prop := ∀ g M, AuxNs893.AuxNs34 8 g M → ∀ r R, AuxNs893.aux_sym_9622 g r M R → ∀ (𝔥 : aux_sym_9078.Lie (g + r)) T, aux_sym_2832.aux_sym_7570 𝔥 T → aux_sym_2832.aux_sym_1601 𝔥 R →
  aux_sym_7604 (A 30 R) fun z => ∃ T' ∈ aux_sym_9078.aux_sym_1032 (aux_sym_2832.aux_sym_5353 g r M) (aux_sym_2832.aux_sym_179 𝔥 T), aux_sym_5591 (aux_sym_2832.co M T') z
variable (F : ℕ → ℕ) (S : aux_sym_10109)
def auxDef_10502 : Prop := ∀ D R, aux_sym_2788 D R → ∀ U y, D.aux_sym_7570 U y → (∃ n ≤ R, D.AuxNs313 U n) →
  aux_sym_7604 (F R) fun z => ∃ x ∈ aux_sym_6671.aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 U y), aux_sym_5591 ((S.C D).θ 3 x) z
def auxDef_10669 : Prop := matrixLinearMapDef_13 → ∀ F S, AuxStruct114 F → AuxNs3439 F S → aux_sym_4729.auxDef_12687 F → aux_sym_4729.aux_sym_5021.matrixLinearMapDef_8 F → aux_sym_4729.aux_sym_3388.auxDef_11151 F → auxDef_10502 (aux_sym_8270 F) S
def auxDef_5048 : Prop := aux_sym_2902.auxDef_2564 fun g D ρ π => ∀ M R, AuxNs893.AuxNs34 8 g M → aux_sym_3620.E 95 M ≤ R → g ≤ R → aux_sym_2788 D R → (∀ i, AuxNs4330 R (ρ (Pi.single i 1))) →
  ∃ G, aux_sym_7604 (F R) G ∧ ∀ τ ∈ aux_sym_5808 g, ∀ y ∈ D.X, ∀ a b, aux_sym_5591 (aux_sym_9136 M τ) a → aux_sym_5591 ((S.C D).θ M y) b → (G (a, b) ↔ y ∈ aux_sym_6671.aux_sym_1032 (D.aux_sym_5807 M) {π τ})
def auxDef_11784 : Prop := complexProdDef_14 → aux_sym_4729.aux_sym_6445.matrixComplexCompactDef → aux_sym_4729.aux_sym_6445.matrixComplexCardDef → aux_sym_4729.AuxNs4685.auxDef_2683 → aux_sym_4729.AuxNs4685.aux_sym_3618 → aux_sym_4729.AuxNs4685.finrankDef_46 → aux_sym_4729.AuxNs4685.intermediateFieldFinrankComplexDef_5 →
  ∀ F S, AuxStruct114 F → AuxNs3439 F S → aux_sym_4729.AuxNs3530.auxDef_8850 F → aux_sym_4729.AuxNs3530.auxDef_663 F S → auxDef_5048 (aux_sym_8270 F) S
def auxDef_13865 : Prop := auxDef_8165 fun g r B => ∀ R (l : B.L r) x, aux_sym_8460 B R → g + r ≤ R → aux_sym_7570 l x → aux_sym_1601 l R → ∃ U, aux_sym_7570 (l.1, U) x ∧ aux_sym_179 (l.1, U) x = aux_sym_179 l x ∧
  (∃ n ≤ F R, B.E.AuxNs313 U n) ∧ ∀ γ, aux_sym_2832.AuxNs3229 γ → ∀ η ∈ B.E.aux_sym_5807 3, ∀ z ∈ B.X r, z.1 ∈ aux_sym_9078.aux_sym_47 γ.1 '' aux_sym_2832.aux_sym_179 l.1 x.1 →
    B.aux_decl_311 z ∈ aux_sym_47 η '' B.E.aux_sym_179 U (B.aux_decl_311 x) → ∃ k, aux_sym_5787 k z ∧ aux_sym_5355 k z ≤ aux_sym_5355 l x ∧
      aux_sym_179 k z = {w ∈ B.X r | w.1 ∈ aux_sym_9078.aux_sym_47 γ.1 '' aux_sym_2832.aux_sym_179 l.1 x.1 ∧ B.aux_decl_311 w ∈ aux_sym_47 η '' B.E.aux_sym_179 U (B.aux_decl_311 x)}
def auxDef_7374 : Prop := ∀ F, AuxStruct114 F → aux_sym_4729.auxDef_12687 F → auxDef_13865 (aux_sym_8270 F)
def auxDef_11307 : Prop := auxDef_10406 → auxDef_7877 → complexDef_563 → AuxNs5269.auxDef_7684 8 → AuxNs5269.finrankSubfieldComplexDef 8 → ∀ F S, AuxStruct114 F → AuxNs3439 F S → auxDef_10502 F S → auxDef_5048 F S → auxDef_13865 F → complexDef_620 (aux_sym_8270 F) S
end AuxNs5875.H
