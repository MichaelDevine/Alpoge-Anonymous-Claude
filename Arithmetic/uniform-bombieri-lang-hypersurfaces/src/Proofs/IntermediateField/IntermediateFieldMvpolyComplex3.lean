import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly59
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation12
import Proofs.Measure.MeasurableMeasureIntegral9

set_option autoImplicit false
noncomputable section
namespace AuxNs2186
open MvPolynomial IntermediateField Set GT
open aux_sym_9017 (auxDef_8161 auxDef_8165)
open aux_sym_9017.AuxStruct27 (AuxNs200 aux_decl_252)
open aux_sym_4033.aux_sym_7037 (aux_sym_7783)
def aux_sym_8252 (k : Type) [Field k] (σ C : ℕ) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (α : Type) (π : κ → ι) (q : α → MvPolynomial ι k) w, Fintype.card ι + Fintype.card κ ≤ σ →
  (∀ a, (q a).totalDegree ≤ σ) → w.totalDegree ≤ σ → AuxNs891.MeasurableMeasureNs61.aux_sym_5701 C ((· ∘ π) '' AuxNs891.MeasurableMeasureNs61.aux_sym_4529 q w)
def auxDef_9742 : Prop := aux_sym_7783 (aux_sym_8252 ℂ)
def auxDef_14088 : Prop := aux_sym_7783 fun σ C => auxDef_8165 fun k _ => aux_sym_8252 k σ C
def auxDef_10413 : Prop := auxDef_9742 → auxDef_14088
def auxDef_7005 : Prop := auxDef_14088 → auxDef_10406
def computableIUnionDef : Prop := ∀ μ : ℕ → ℕ, Computable μ → intermediateFieldDef_9 fun σ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ aux_decl_252 K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, AuxNs5946.auxDef_7465 X Z ∧ ∃ e ≤ B, σ ≤ e ∧ AuxNs200 e Z ∧ ¬ AuxNs4911 (μ e) Z
def auxDef_5321 : Prop := auxDef_10406 → auxDef_122 → computableIUnionDef
def auxDef_4428 : Prop := auxDef_8161 fun k K σ _ _ _ _ _ _ D => aux_sym_9017.AuxNs360 k K → ∀ m > 0, aux_sym_9017.AuxNs34 k K m → ∀ w ≥ (Fintype.card σ + 2) * (m + 1) ^ 2, aux_sym_9017.auxDef_3098 k (aux_sym_9017.aux_sym_4644 D w : Set K)
def auxDef_1820 : Prop := aux_sym_7783 fun σ C => auxDef_8165 fun k _ => ∀ N ≤ σ, ∀ X : Set (Fin N → k), AuxNs200 σ X → AuxNs3403 σ X → AuxNs4911 C X
def auxDef_11075 : Prop := auxDef_1820 → auxDef_122 → computableIUnionDef → auxDef_115 ∧ AuxNs35
def auxDef_10873 : Prop := aux_sym_9017.AuxStruct27.aux_sym_388 → AuxNs896
def auxDef_12649 : Prop := auxDef_122 → numberFieldDerivationMvpolyDef
theorem aux_sym_1678 (u : auxDef_122) (cmp : auxDef_10406) (aux_sym_10061 : auxDef_5321) (bne : auxDef_1820) (aux_sym_8229 : auxDef_11075) (aux_sym_6471 : auxDef_10873) (b : aux_sym_9017.AuxStruct27.aux_sym_388) (aux_sym_8025 : auxDef_12649) : auxDef_8430 :=
  have l := aux_sym_8229 bne u (aux_sym_10061 cmp u)
  ⟨l.1, l.2, aux_sym_6471 b, aux_sym_8025 u⟩
end AuxNs2186
