import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix22

noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def toC (A : AuxNs196 g ℝ) : AuxNs196 g ℂ := A.map ofReal
def aux_sym_13 (𝔩 : Lie g) : Submodule ℂ (AuxNs196 g ℂ) := Submodule.span ℂ ((fun A => toC (toR A)) '' (𝔩 : Set (AuxNs196 g ℚ)))
def aux_sym_9137 (τ : aux_sym_3628 g) : AuxNs196 g ℝ := -(J (Fin g) ℝ * aux_sym_822 τ)
def aux_sym_2528 (τ : aux_sym_3628 g) : aux_sym_3628 g := τ.map (starRingEnd ℂ)
def co (τ₀ τ : aux_sym_3628 g) : aux_sym_3628 g := (τ - aux_sym_2528 τ₀)⁻¹ - (τ₀ - aux_sym_2528 τ₀)⁻¹
def auxDef_12087 (τ₀ s : aux_sym_3628 g) : aux_sym_3628 g := aux_sym_2528 τ₀ + ((τ₀ - aux_sym_2528 τ₀)⁻¹ + s)⁻¹
def aux_sym_6817 (τ₀ s : aux_sym_3628 g) : AuxNs196 g ℂ := aux_sym_1179 (aux_sym_2528 τ₀) * s * aux_sym_9036 (aux_sym_2528 τ₀)
def auxDef_3694 (τ₀ s : aux_sym_3628 g) : AuxNs196 g ℝ := (aux_sym_6817 τ₀ s).map fun z => 2 * z.re
open scoped ComplexOrder in
def aux_sym_8326 (τ₀ : aux_sym_3628 g) : Set (aux_sym_3628 g) := {s | s.IsSymm ∧
  ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s).PosDef}
def slice (𝔩 : Lie g) (τ₀ : aux_sym_3628 g) : Submodule ℂ (aux_sym_3628 g) := Submodule.span ℂ {s | s.IsSymm ∧ aux_sym_6817 τ₀ s ∈ aux_sym_13 𝔩}
def AuxNs244 (𝔩 : Lie g) (N : ℕ) (v : aux_decl_822 g ℤ) : Prop := 0 < N ∧
  ∀ A : AuxNs196 g ℤ, aux_sym_345 (aux_sym_387 v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • aux_sym_345 A - aux_sym_345 (aux_sym_387 v A)) * Y).trace = 0
def aux_sym_8668 (α : AuxNs196 g ℚ) (𝔩 h_step_24355 : Lie g) : Prop := ∀ A, A ∈ 𝔩 ↔ α * A * α⁻¹ ∈ h_step_24355
def aux_sym_209 (S : Matrix (Fin g) (Fin g) ℝ) : AuxNs196 g ℝ := fromBlocks 0 S 0 0

def AuxNs382 : Prop := ∀ g, (∀ τ ∈ aux_sym_5808 g, aux_sym_822 τ * aux_sym_822 τ = -1 ∧ aux_sym_2941 (aux_sym_822 τ) ∧ (aux_sym_9137 τ).PosDef ∧ (aux_sym_9137 τ).det = 1 ∧
  ∀ A, auxDef_6068 τ A ↔ A = aux_sym_822 τ) ∧ Set.InjOn aux_sym_822 (aux_sym_5808 g) ∧ ContinuousOn aux_sym_822 (aux_sym_5808 g) ∧ (aux_sym_5808 g).Nonempty
def AuxNs459 : Prop := ∀ g, (∀ (γ : AuxNs196 g ℤ) τ, aux_sym_47 γ τ = complexDef_601 (aux_sym_345 γ) τ) ∧
  (∀ γ : aux_sym_5458 g, aux_sym_345 γ.1 ∈ symplecticGroup (Fin g) ℚ ∧ ∀ τ ∈ aux_sym_5808 g, (den γ.1 τ).det ≠ 0 ∧
    ∀ δ : aux_sym_5458 g, den (δ * γ).1 τ = den δ.1 (aux_sym_47 γ.1 τ) * den γ.1 τ) ∧
  (∀ τ : aux_sym_3628 g, complexDef_601 1 τ = τ ∧ complexDef_601 (-1) τ = τ) ∧
  ∀ α ∈ symplecticGroup (Fin g) ℚ, ContinuousOn (complexDef_601 α) (aux_sym_5808 g) ∧ ∀ τ ∈ aux_sym_5808 g, complexDef_601 α τ ∈ aux_sym_5808 g ∧
    aux_sym_822 (complexDef_601 α τ) = toR α * aux_sym_822 τ * (toR α)⁻¹ ∧
    ∀ β ∈ symplecticGroup (Fin g) ℚ, complexDef_601 (β * α) τ = complexDef_601 β (complexDef_601 α τ)
def aux_sym_6390 : Prop := ∀ g, (∀ U : Submodule ℚ (AuxNs196 g ℚ), Module.finrank ℝ (submoduleDef_92 (U : Set (AuxNs196 g ℚ))) = Module.finrank ℚ U ∧
    ∃ T : Finset (AuxNs196 g ℚ), ∀ A, A ∈ U ↔ ∀ B ∈ T, (B * A).trace = 0) ∧
  (∀ (T : Set (AuxNs196 g ℚ)) (Y : AuxNs196 g ℝ), Y ∈ submoduleDef_92 {A | ∀ B ∈ T, (B * A).trace = 0} ↔
    ∀ B ∈ T, (toR B * Y).trace = 0) ∧
  ∀ (𝔩 : Lie g), (∀ Y Z : AuxNs196 g ℝ, toC Y + I • toC Z ∈ aux_sym_13 𝔩 ↔ Y ∈ aux_sym_4713 𝔩 ∧ Z ∈ aux_sym_4713 𝔩) ∧
    (∀ A, toR A ∈ aux_sym_4713 𝔩 ↔ A ∈ 𝔩) ∧ (∀ Y ∈ aux_sym_4713 𝔩, ∀ Z ∈ aux_sym_4713 𝔩, Y * Z - Z * Y ∈ aux_sym_4713 𝔩) ∧
    aux_sym_4713 𝔩 ≤ (aux_sym_4713 𝔩).topologicalClosure ∧ (aux_sym_4713 𝔩 : Set (AuxNs196 g ℝ)) ⊆ closure (toR '' (𝔩 : Set (AuxNs196 g ℚ)))
def aux_sym_1764 : Prop := ∀ g, (∀ 𝒮 : Set (Lie g), aux_sym_4713 (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, aux_sym_4713 𝔥) ∧
  (∃ 𝔰 : Lie g, (∀ A, A ∈ 𝔰 ↔ aux_sym_2941 A) ∧ ∀ Y, Y ∈ aux_sym_4713 𝔰 ↔ aux_sym_2941 Y) ∧
  (∀ (𝔩 : Lie g) Y, Y ∈ aux_sym_4713 𝔩.normalizer ↔ ∀ A ∈ 𝔩, Y * toR A - toR A * Y ∈ aux_sym_4713 𝔩) ∧
  (∀ T : Set (AuxNs196 g ℚ), ∃ 𝔷 : Lie g, (∀ A, A ∈ 𝔷 ↔ ∀ B ∈ T, A * B = B * A) ∧
    ∀ Y, Y ∈ aux_sym_4713 𝔷 ↔ ∀ B ∈ T, Y * toR B = toR B * Y) ∧
  ∀ τ ∈ aux_sym_5808 g, aux_sym_7570 (aux_decl_364 τ) τ ∧ ∀ 𝔥, aux_sym_822 τ ∈ aux_sym_4713 𝔥 → aux_decl_364 τ ≤ 𝔥
def aux_sym_3740 : Prop := ∀ g (𝔩 : Lie g) τ, aux_sym_5787 𝔩 τ → (∀ Y ∈ aux_sym_4713 𝔩, aux_sym_822 τ * Y * aux_sym_822 τ ∈ aux_sym_4713 𝔩) ∧
  (∀ Y ∈ aux_sym_4713 𝔩, (∀ Z ∈ aux_sym_4713 𝔩, (Y * Z).trace = 0) → Y = 0) ∧ (∃ N, AuxNs313 (𝔩 : Set (AuxNs196 g ℚ)) N) ∧
  (∀ N, AuxNs313 (𝔩 : Set (AuxNs196 g ℚ)) N ↔ ∃ v, AuxNs244 𝔩 N v) ∧
  (∃ A ∈ aux_sym_4713 𝔩, ∀ Y ∈ aux_sym_4713 𝔩, (aux_sym_822 τ - A) * Y = Y * (aux_sym_822 τ - A) ∧ ((aux_sym_822 τ - A) * Y).trace = 0) ∧
  ∀ N v, AuxNs244 𝔩 N v → let e := aux_sym_387 (v.map (Int.cast : ℤ → ℝ))
    (∀ Y, e Y ∈ aux_sym_4713 𝔩) ∧ (∀ Y ∈ aux_sym_4713 𝔩, e Y = (N : ℝ) • Y) ∧ (∀ Y Z, (e Y * Z).trace = (Y * e Z).trace) ∧
    ∀ Y, e (aux_sym_822 τ * Y - Y * aux_sym_822 τ) = aux_sym_822 τ * e Y - e Y * aux_sym_822 τ
def aux_sym_10416 : Prop := ∀ g, ∀ τ₀ ∈ aux_sym_5808 g, (∀ τ ∈ aux_sym_5808 g, co τ₀ τ ∈ aux_sym_8326 τ₀ ∧ auxDef_12087 τ₀ (co τ₀ τ) = τ) ∧
  (∀ s ∈ aux_sym_8326 τ₀, auxDef_12087 τ₀ s ∈ aux_sym_5808 g ∧ co τ₀ (auxDef_12087 τ₀ s) = s ∧ ((τ₀ - aux_sym_2528 τ₀)⁻¹ + s).det ≠ 0) ∧
  co τ₀ τ₀ = 0 ∧ Convex ℝ (aux_sym_8326 τ₀) ∧ (∃ O, IsOpen O ∧ aux_sym_8326 τ₀ = O ∩ {s | s.IsSymm}) ∧
  ContinuousOn (co τ₀) (aux_sym_5808 g) ∧ ContinuousOn (auxDef_12087 τ₀) (aux_sym_8326 τ₀)
def aux_sym_5162 : Prop := ∀ g, ∀ τ₀ ∈ aux_sym_5808 g, (∀ s : aux_sym_3628 g, s.IsSymm → aux_sym_2941 (auxDef_3694 τ₀ s) ∧ auxDef_3694 τ₀ s ∈ aux_sym_19 τ₀) ∧
  (∀ Y ∈ aux_sym_19 τ₀, aux_sym_2941 Y → ∃! s : aux_sym_3628 g, s.IsSymm ∧ auxDef_3694 τ₀ s = Y) ∧
  (∀ s ∈ aux_sym_8326 τ₀, aux_sym_822 (auxDef_12087 τ₀ s) * (1 + auxDef_3694 τ₀ s) = (1 + auxDef_3694 τ₀ s) * aux_sym_822 τ₀ ∧
    (aux_sym_9137 τ₀ * (1 - auxDef_3694 τ₀ s * auxDef_3694 τ₀ s)).PosDef) ∧
  ∀ 𝔩 : Lie g, aux_sym_5787 𝔩 τ₀ → (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ auxDef_3694 τ₀ s ∈ aux_sym_4713 𝔩) ∧
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ aux_sym_6817 τ₀ s ∈ aux_sym_13 𝔩) ∧
    Module.finrank ℂ (slice 𝔩 τ₀) = aux_sym_5355 𝔩 τ₀ ∧ Module.finrank ℝ ↥(aux_sym_4713 𝔩 ⊓ aux_sym_19 τ₀) = 2 * aux_sym_5355 𝔩 τ₀
def polyMatrixAevalDef_2 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (Q Y : Matrix κ κ ℝ), Q.PosDef → (Q * Y).IsSymm →
  (Q * (1 - Y * Y)).PosDef → ∃ q : Polynomial ℝ,
    Y = ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) * Polynomial.aeval ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) q
def AuxNs1054 : Prop := ∀ g (𝔩 : Lie g) τ₀, aux_sym_5787 𝔩 τ₀ → ∀ τ ∈ aux_sym_5808 g, τ ∈ aux_sym_179 𝔩 τ₀ ↔ co τ₀ τ ∈ slice 𝔩 τ₀
def aux_sym_10759 : Prop := ∀ g (𝔩 : Lie g) τ₀, aux_sym_5787 𝔩 τ₀ → τ₀ ∈ aux_sym_179 𝔩 τ₀ ∧
  (∀ τ ∈ aux_sym_179 𝔩 τ₀, aux_sym_5787 𝔩 τ ∧ aux_sym_179 𝔩 τ = aux_sym_179 𝔩 τ₀ ∧ aux_sym_5355 𝔩 τ = aux_sym_5355 𝔩 τ₀) ∧
  (∀ τ ∈ aux_sym_5808 g, τ ∈ closure (aux_sym_179 𝔩 τ₀) → τ ∈ aux_sym_179 𝔩 τ₀) ∧
  (∀ h_step_24355, aux_sym_5787 h_step_24355 τ₀ → (aux_sym_179 𝔩 τ₀ ⊆ aux_sym_179 h_step_24355 τ₀ ↔ aux_sym_4713 𝔩 ⊓ aux_sym_19 τ₀ ≤ aux_sym_4713 h_step_24355) ∧
    (aux_sym_179 𝔩 τ₀ ⊆ aux_sym_179 h_step_24355 τ₀ → aux_sym_5355 𝔩 τ₀ ≤ aux_sym_5355 h_step_24355 τ₀ ∧ (aux_sym_5355 h_step_24355 τ₀ ≤ aux_sym_5355 𝔩 τ₀ → aux_sym_179 𝔩 τ₀ = aux_sym_179 h_step_24355 τ₀))) ∧
  ∀ (O : Set (aux_sym_3628 g)) (𝒳 : Set (Set (aux_sym_3628 g))), IsOpen O → τ₀ ∈ O → 𝒳.Finite →
    (∀ X ∈ 𝒳, ∃ h_step_24355 τ', aux_sym_5787 h_step_24355 τ' ∧ X = aux_sym_179 h_step_24355 τ') → O ∩ aux_sym_179 𝔩 τ₀ ⊆ ⋃₀ 𝒳 → ∃ X ∈ 𝒳, aux_sym_179 𝔩 τ₀ ⊆ X
def AuxNs5713 : Prop := ∀ g (𝔩 : Lie g) τ, (aux_sym_5787 𝔩 τ → ∃ h_step_20775 ≤ 𝔩, AuxNs458 h_step_20775 τ ∧ aux_sym_179 h_step_20775 τ = aux_sym_179 𝔩 τ ∧ 𝔩 ≤ h_step_20775.normalizer) ∧
  (AuxNs458 𝔩 τ → (∀ τ₁ ∈ aux_sym_179 𝔩 τ, AuxNs458 𝔩 τ₁) ∧
    (∀ A ∈ 𝔩, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A}) ∧
    ∀ h_step_24355 τ', aux_sym_5787 h_step_24355 τ' → aux_sym_179 𝔩 τ ⊆ aux_sym_179 h_step_24355 τ' → 𝔩 ≤ h_step_24355)
def AuxNs5361 : Prop := ∀ g (τ : aux_sym_3628 g), (∀ 𝔥 : Lie g, τ ∈ aux_sym_108 𝔥 → ∃ h_step_36266, aux_sym_7570 h_step_36266 τ ∧ aux_sym_108 h_step_36266 = aux_sym_108 𝔥) ∧
  (∀ 𝔥 : Lie g, aux_sym_7570 𝔥 τ → aux_sym_5787 𝔥 τ ∧ aux_sym_108 𝔥 = aux_sym_179 𝔥 τ ∧ (∀ τ', τ' ∈ aux_sym_108 𝔥 ↔ aux_sym_5787 𝔥 τ') ∧
    (∀ τ', τ' ∈ aux_sym_108 𝔥 ↔ aux_sym_7570 𝔥 τ') ∧ sd τ ≤ aux_sym_5355 𝔥 τ ∧ (aux_sym_5355 𝔥 τ ≤ sd τ → slice 𝔥 τ = slice (aux_decl_364 τ) τ)) ∧
  (∀ 𝔩 : Lie g, aux_sym_5787 𝔩 τ → ∃ 𝔥, aux_sym_7570 𝔥 τ ∧ aux_sym_179 𝔩 τ ⊆ aux_sym_108 𝔥 ∧ aux_decl_364 τ ≤ 𝔥 ∧
    aux_sym_5355 𝔥 τ + Module.finrank ℂ ↥(slice 𝔩 τ ⊓ slice (aux_decl_364 τ) τ) = sd τ + aux_sym_5355 𝔩 τ) ∧
  (τ ∈ aux_sym_5808 g → aux_sym_5787 ⊥ τ ∧ aux_sym_179 ⊥ τ = {τ} ∧ ∃ 𝔰, aux_sym_7570 𝔰 τ ∧ aux_sym_108 𝔰 = aux_sym_5808 g ∧ aux_sym_5355 𝔰 τ = g * (g + 1) / 2)
def aux_sym_11004 : Prop := ∀ g, ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ 𝔩, ∃ h_step_24355, aux_sym_8668 α 𝔩 h_step_24355) ∧
  (∀ τ ∈ aux_sym_5808 g, aux_sym_8668 α (aux_decl_364 τ) (aux_decl_364 (complexDef_601 α τ)) ∧ sd (complexDef_601 α τ) = sd τ ∧ (aux_sym_3590 τ → aux_sym_3590 (complexDef_601 α τ))) ∧
  ∀ 𝔩 h_step_24355, aux_sym_8668 α 𝔩 h_step_24355 → Module.finrank ℚ h_step_24355 = Module.finrank ℚ 𝔩 ∧
    (∀ γ : aux_sym_5458 g, α = aux_sym_345 γ.1 → ∀ N, AuxNs313 (𝔩 : Set (AuxNs196 g ℚ)) N → AuxNs313 (h_step_24355 : Set (AuxNs196 g ℚ)) N) ∧
    ∀ τ ∈ aux_sym_5808 g, (aux_sym_5787 𝔩 τ → aux_sym_5787 h_step_24355 (complexDef_601 α τ)) ∧ (AuxNs458 𝔩 τ → AuxNs458 h_step_24355 (complexDef_601 α τ)) ∧
      (aux_sym_7570 𝔩 τ → aux_sym_7570 h_step_24355 (complexDef_601 α τ)) ∧ complexDef_601 α '' aux_sym_179 𝔩 τ = aux_sym_179 h_step_24355 (complexDef_601 α τ) ∧ aux_sym_5355 h_step_24355 (complexDef_601 α τ) = aux_sym_5355 𝔩 τ
def aux_sym_5844 : Prop := ∀ g (𝔩 : Lie g) N v τ₀, aux_sym_5787 𝔩 τ₀ → AuxNs244 𝔩 N v → ∀ τ ∈ aux_sym_5808 g,
  (AuxNs5301 (v.map (Int.cast : ℤ → ℂ)) τ ↔ aux_sym_5787 𝔩 τ)
def AuxNs3133 : Prop := ∀ g (𝔩 : Lie g) τ (S : Matrix (Fin g) (Fin g) ℝ), aux_sym_5787 𝔩 τ → aux_sym_209 S ∈ aux_sym_4713 𝔩 →
  ∀ z : ℂ, τ + z • S.map ofReal ∈ aux_sym_5808 g → τ + z • S.map ofReal ∈ aux_sym_179 𝔩 τ
def auxDef_6035 : Prop := ∀ g (𝔥 : Lie g) τ, aux_sym_7570 𝔥 τ → τ ∈ closure {x ∈ aux_sym_108 𝔥 | aux_sym_3590 x}
def auxDef_6878 : Prop := ∀ g, {τ : aux_sym_3628 g | aux_sym_3590 τ}.Countable ∧ ∀ τ : aux_sym_3628 g, aux_sym_3590 τ → sd τ = 0

end aux_sym_9078
