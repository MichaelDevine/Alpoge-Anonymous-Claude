module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart5

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs3206
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
  {N : ℕ} [NeZero N] {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers)

private theorem convex_measure_le_lem_1600 (A : towerBound → Prop) : 0 ≤ card_abs_prod_le_lem A := measureReal_nonneg

theorem zmod_eq_of_prime_lem_98 (P : Nat.Primes) (n : ℕ) {ε δ : ℝ} (v : ℤ)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)) (hE : w.IsPrimeZmodPropPred2 P n ε E MatrixLinearNs2022.V)
    (hδ : card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (zmodDef_102 MatrixLinearNs2022 v) o ≠ w.artinGaloisDef_1058 1 MatrixLinearNs2022.X o + (v : 𝓞 L) * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o) ≤ δ) :
    w.IsPrimeZmodPropPred2 P n (2 * ε + δ) (zmodZmodDef_12 MatrixLinearNs2022 E (v : ZMod ((P : ℕ) ^ n))) fun α => w.artinGaloisDef_1058 1 (IsMvpolyPolyEqPred104 MatrixLinearNs2022 v α) := by
  set s : ZMod ((P : ℕ) ^ n) := (v : ZMod ((P : ℕ) ^ n)) with hs
  let e : (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f i => Option.elim i.1 (f i + s * f (some (.inr MatrixLinearNs2022.j), i.2)) fun _ => f i
      invFun := fun f i => Option.elim i.1 (f i - s * f (some (.inr MatrixLinearNs2022.j), i.2)) fun _ => f i
      left_inv := by
        intro f
        funext i
        rcases i with ⟨_ | γ, τ'⟩ <;> simp
      right_inv := by
        intro f
        funext i
        rcases i with ⟨_ | γ, τ'⟩ <;> simp }
  refine ⟨?_, ?_⟩
  · convert CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE.1 e
    all_goals first | rfl | (classical exact inferInstance)
  · rintro (_ | γ) τ'
    · have hA := hE.2 none τ'
      have hB := hE.2 (some (.inr MatrixLinearNs2022.j)) τ'
      have hsub : ∀ o, zmodZmodDef_12 MatrixLinearNs2022 E s (none, τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 (IsMvpolyPolyEqPred104 MatrixLinearNs2022 v none) o) →
          (E (none, τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • MatrixLinearNs2022.V none o) ∨
            E (some (.inr MatrixLinearNs2022.j), τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • MatrixLinearNs2022.V (some (.inr MatrixLinearNs2022.j)) o)) ∨
          w.artinGaloisDef_1058 1 (zmodDef_102 MatrixLinearNs2022 v) o ≠ w.artinGaloisDef_1058 1 MatrixLinearNs2022.X o + (v : 𝓞 L) * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o := by
        intro o h
        by_contra hc
        push_neg at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        apply h
        show E (none, τ') o + s * E (some (.inr MatrixLinearNs2022.j), τ') o = w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 (zmodDef_102 MatrixLinearNs2022 v) o)
        have core_arithmetic_eq_lem_15176 : τ' • ((v : 𝓞 L)) = (v : 𝓞 L) := by
          first
            | (rw [← zsmul_one, smul_comm, smul_one])
            | simp
        rw [h3, h1, h2, smul_add, smul_mul', map_add, core_arithmetic_eq_lem_15176]
        congr 1
        rw [hs, ← zsmul_eq_mul, ← map_zsmul, zsmul_eq_mul]
        rfl
      have h_step_hyp_4904 : 0 ≤ ε := le_trans (convex_measure_le_lem_1600 _) hA
      calc card_abs_prod_le_lem (fun o => zmodZmodDef_12 MatrixLinearNs2022 E s (none, τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 (IsMvpolyPolyEqPred104 MatrixLinearNs2022 v none) o))
          ≤ card_abs_prod_le_lem (fun o => (E (none, τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • MatrixLinearNs2022.V none o) ∨
              E (some (.inr MatrixLinearNs2022.j), τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • MatrixLinearNs2022.V (some (.inr MatrixLinearNs2022.j)) o)) ∨
              w.artinGaloisDef_1058 1 (zmodDef_102 MatrixLinearNs2022 v) o ≠ w.artinGaloisDef_1058 1 MatrixLinearNs2022.X o + (v : 𝓞 L) * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o) :=
            measureReal_mono (fun o h => hsub o h)
        _ ≤ card_abs_prod_le_lem (fun o => E (none, τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • MatrixLinearNs2022.V none o)) +
              card_abs_prod_le_lem (fun o => E (some (.inr MatrixLinearNs2022.j), τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • MatrixLinearNs2022.V (some (.inr MatrixLinearNs2022.j)) o)) +
              card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (zmodDef_102 MatrixLinearNs2022 v) o ≠ w.artinGaloisDef_1058 1 MatrixLinearNs2022.X o + (v : 𝓞 L) * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o) := by
            refine le_trans (measureReal_union_le _ _) ?_
            exact add_le_add (measureReal_union_le _ _) le_rfl
        _ ≤ 2 * ε + δ := by linarith
    · have hA := hE.2 (some γ) τ'
      have prop_fld_1244 : 0 ≤ δ := le_trans (convex_measure_le_lem_1600 _) hδ
      have h_step_hyp_4904 : 0 ≤ ε := le_trans (convex_measure_le_lem_1600 _) hA
      have heq : (fun o => zmodZmodDef_12 MatrixLinearNs2022 E s (some γ, τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 (IsMvpolyPolyEqPred104 MatrixLinearNs2022 v (some γ)) o)) =
          fun o => E (some γ, τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • MatrixLinearNs2022.V (some γ) o) := rfl
      rw [heq]
      linarith

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs3206
