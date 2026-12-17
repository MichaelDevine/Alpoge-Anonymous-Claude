import Proofs.IntermediateField.IntermediateFieldPolyMatrixDefs2
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Derivation.DerivationMatrixIdeal3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix IsLocalRing
open aux_sym_7836 (AuxNs4060)
variable {p : ℕ} (e : Loc p)
def ringHomSubringDef_6 : Prop := aux_sym_5566.AuxNs3516 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 2)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun H c Λ => ∀ (K F : Type) [Field K] [Field F] (ι : K →+* F), aux_sym_5566.AuxNs149 c (⊤ : Subring K) →
  ∀ g : aux_sym_5046 _ K, g.map ι ∈ aux_sym_5566.G H Λ ⊤ → g ∈ aux_sym_5566.G H Λ ⊤
def ringHomSubringSubfieldDef : Prop := ∀ s : AuxStruct242, aux_sym_4729.Y.aux_sym_2678 (aux_sym_4729.Y.aux_sym_10453 s) (aux_sym_4729.Y.aux_sym_326 2) aux_sym_4729.Y.aux_sym_10453 fun ε => aux_sym_4729.Y.aux_sym_2678 (aux_sym_4729.Y.aux_sym_10453 s) (aux_sym_4729.Y.aux_sym_326 2) aux_sym_4729.Y.aux_sym_10453 fun c => 0 < ε ∧ ∀ p (e : Loc p), e.toAuxStruct242 = s → c < p → ∀ (F : Subfield ℂ) (T : aux_sym_2464 p ε e.K F), e.AuxNs346 T →
  ∀ Λ ϱ (B : ℕ), e.AuxNs104 Λ ϱ → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ t ∈ aux_sym_5566.T e.H ⊤, ∃ h_step_25787 ∈ aux_sym_5566.G e.H Λ (⊤ : Subring F),
    h_step_25787.map F.subtype = ϱ * t ∧ (∀ i j, (p : F) ^ (c * B) * h_step_25787 i j ∈ T.O) ∧
      ∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), h_step_25787⁻¹ * h_step_25787.map g ∈ aux_sym_5566.N e.H Λ T.O.toSubring
def auxDef_736 : Prop := aux_sym_5566.AuxNs3516 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 2)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun H c Λ => ∀ μ, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → ∀ (F : Type) [Field F] (O : ValuationSubring F) (v : Fˣ),
  aux_sym_5566.idealDef O v → aux_sym_5566.AuxNs149 c O.toSubring → ∀ k ∈ aux_sym_5566.G H Λ O.toSubring, (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → k i j / v ∈ O) →
    ∃ Z : aux_sym_3583 _ F, AuxNs1402 H μ Λ Z ∧ (∀ i, Z i / v ∈ O) ∧ AuxNs6441 H μ (k * ex H Z)
def ringHomSubringDef_8 : Prop := aux_sym_5566.AuxNs3516 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 2)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {n _} H c Λ => ∀ p ε (K F : Type) [Field K] [Field F] (T : aux_sym_2464 p ε K F) μ b ϱ, c + 2 * ε < p →
  (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → AuxNs2424.AuxNs6111 H Λ T.W.toSubring T.ϖ μ b → b.map T.σ = b → ϱ ∈ aux_sym_5566.G H Λ ⊤ →
  ϱ⁻¹ * b.map T.ι * ϱ ∈ aux_sym_5566.T H ⊤ → (∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), ϱ⁻¹ * ϱ.map g ∈ aux_sym_5566.N H Λ T.O.toSubring) →
  ∃ h ∈ aux_sym_5566.G H Λ (⊤ : Subring K), (∃ k ∈ aux_sym_5566.G H Λ T.W.toSubring, h⁻¹ * b * h.map T.σ = k * H.aux_sym_9569 μ T.ϖ) ∧
    (∀ i j, (p : F) * (ϱ⁻¹ * h.map T.ι) i j ∈ T.O) ∧
    (∀ j ∈ aux_sym_5566.G H Λ (⊤ : Subring K), aux_sym_918 T.O T.v (ϱ⁻¹ * j.map T.ι * ϱ) → h⁻¹ * j * h ∈ aux_sym_5566.G H Λ T.W.toSubring) ∧
    h⁻¹ * h.map (T.σ ^ (n.factorial * ε.factorial * (p ^ (n.factorial * ε.factorial) - 1)) : K ≃+* K) ∈ aux_sym_5566.G H Λ T.W.toSubring ∧
    ∃ w ∈ aux_sym_5566.N H Λ (⊤ : Subring F), ∃ k ∈ aux_sym_5566.G H Λ T.O.toSubring, aux_sym_918 T.O T.v k ∧ AuxNs6441 H μ ((ϱ * w)⁻¹ * h.map T.ι * k)
def auxDef_1491 : Prop := aux_sym_5566.localRingRingHomSubringDef → aux_sym_5566.localRingRingHomSubringDef_2 → ringHomSubringDef_8
def auxDef_4599 : Prop := subfieldComplexDef_5 → ringHomSubringDef_6 → ringHomSubringSubfieldDef → auxDef_736 → ringHomSubringDef_8 → ringHomSubringComplexDef_3
end aux_sym_6671.aux_sym_4504
