import Proofs.MatrixLinear.MatrixLinearNs2372DiffOnDiff

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372
open Matrix

def IsAbsLtPred14 {g M : ℕ} (T : Finset (MatrixLinearNs1568 g M)) : Prop :=
  (∀ c ∈ T, ∀ i, M ∣ 4 * (c i : ℕ)) ∧
    Set.BijOn (fun (c : MatrixLinearNs1568 g M) i => 4 * (c i : ℕ) / M % 2) (T : Set (MatrixLinearNs1568 g M)) {e | ∀ i, e i < 2}

open Classical in
def IsCoreArithmeticIffPred24 (g M : ℕ) : Finset (Finset (MatrixLinearNs1568 g M)) := Finset.univ.filter IsAbsLtPred14

theorem core_arithmetic_iff_lem_96 {g M : ℕ} {T : Finset (MatrixLinearNs1568 g M)} : T ∈ IsCoreArithmeticIffPred24 g M ↔ IsAbsLtPred14 T := by simp [IsCoreArithmeticIffPred24]

def IsCoreArithmeticLtPred34 : Prop := ∀ g (c : ℝ), 0 < c → ConvexMeasureNs412 fun M => 4 ∣ M ∧ Base g M c (IsCoreArithmeticIffPred24 g M)

def IsCoreArithmeticEqPred428 : Prop := ∀ g, ConvexMeasureNs412 fun M => ConvexMeasureCellNs8 g M (IsCoreArithmeticIffPred24 g M)

def IsCoreArithmeticExistsPred100 : Prop := ∀ g, ConvexMeasureNs412 fun L => ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ absDef_314 g, ∃ τ' ∈ absDef_314 g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : artinGaloisDef_1040 g → ℤ, σ (mvpolyPolyDef_720 τ fun i => (y i : ℚ) / L) =
      κ * mvpolyPolyDef_720 τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : AbelianHeightsNs14 g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

theorem core_arithmetic_eq_lem_25786 (h : IsCoreArithmeticLtPred34) : IsConvexMeasureEqPred2 := fun g c hc =>
  let ⟨M₀, h0, hM⟩ := h g c hc
  ⟨M₀, h0, fun M m d => ⟨(hM M m d).1, _, (hM M m d).2⟩⟩

theorem core_arithmetic_eq_lem_21452 (hB : IsCoreArithmeticLtPred34) (hR : IsArtinGaloisExistsPred504) (hA : CombinatoricsGraphNs6) : IsCoreArithmeticEqPred428 := by
  intro g
  obtain ⟨c, hc, h_step_hyp_26672⟩ := hR g
  obtain ⟨c', η, h1, h2, h3, h_mem_hyp_3566⟩ := hA g c hc
  obtain ⟨M₀, h0, hM⟩ := hB g c' h1
  exact ⟨M₀, h0, fun M m d => ⟨m, (hM M m d).1, c, c', η, h1, h2, h3, h_step_hyp_26672, h_mem_hyp_3566, (hM M m d).2⟩⟩

end MatrixLinearNs2372
