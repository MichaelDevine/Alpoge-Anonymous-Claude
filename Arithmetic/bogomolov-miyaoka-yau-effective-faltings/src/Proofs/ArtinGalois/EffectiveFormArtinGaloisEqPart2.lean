import Proofs.WittSubspace.ParshinMvpolyPolyFinrank
import Proofs.MatrixLinear.ExplicitConstantsFormMatrixLinearLe

noncomputable section

namespace Arithmetic2.EffectiveForm

open Parshin Parshin.Data2 Parshin.Data2.ArtinGaloisNs1314
open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem artin_galois_eq_lem_1944 : IsWittSubspaceEqPred1288 := by
  intro T
  refine ⟨fun g => ⌈(2 * g - 2 : ℝ) * (4 * ((2 * 2 - 1) * (g - 1)) + 5 : ℕ)⌉₊, by fun_prop, fun g => ?_⟩
  have hA := Loc.ExplicitConstantsForm.matrix_linear_eq_lem_9308 T g
  obtain ⟨A, eA⟩ : ∃ A, A = (2 * g - 2 : ℝ) * (4 * dim g 2 + 5 : ℕ) := ⟨_, rfl⟩
  dsimp only
  rw [← eA] at hA ⊢
  intro L Ω F _ _ _ _ _ _ t ht X β hg2 s b hb hg r J κ u ξ G q δ θ hδ hθ hξ hc hc' ε hε
  obtain ⟨S, M, P, w, h3, h_eq_hyp_9622, h4⟩ := hA L Ω F t ht X β hg2 s b hb hg r κ.ν κ.m u ξ G q κ.α δ θ κ.core_arithmetic_le_lem_3252 κ.matrix_linear_lt_lem_4
    κ.witt_subspace_le_lem_100 κ.witt_subspace_le_lem_304 hδ hθ hξ hc hc' ε hε
  refine ⟨S, M, P, w, h3, h_eq_hyp_9622, h4.trans ?_⟩
  rw [WittSubspaceNs18.z]
  have : A * δ ≤ (⌈A⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.le_ceil A) hδ
  linarith

end Arithmetic2.EffectiveForm
