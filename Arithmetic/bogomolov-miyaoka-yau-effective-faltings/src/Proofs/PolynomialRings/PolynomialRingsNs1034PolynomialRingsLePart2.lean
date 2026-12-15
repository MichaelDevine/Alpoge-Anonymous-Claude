module
public import Proofs.PolynomialRings.PolynomialRingsNs1034PolynomialRingsEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.ExplicitInequalities.PolynomialRingsNs1034
open WittSubspaceNs424 NumberField Height MvPolynomial Module Arithmetic2.V.PolynomialRingsNs106 Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs386

private theorem polynomial_rings_le_lem_330 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : 1 ≤ G b :=
  (Nat.one_le_pow _ _ (by omega)).trans (hG.2 b)

end PolynomialRingsNs386

open PolynomialRingsNs386 in
theorem polynomial_rings_eq_lem_4914 : IsPolynomialRingsEqPred514 := by
  intro h_step_hyp_18150 G d hG hN n σ ν B _ _ _ _ _ _ β ρ hn hρ F _ _ hd x v h0 diff_det_eq_of_matrix_lem_6 core_arithmetic_eq_lem_15176 h_val_lt_hyp_10
  let S : System := { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (hρ i).1 }
  have hB : Arithmetic2.V.PolynomialRingsNs1034.ConvexMeasureNs48 S d (1 / (n + 1)) (G (n + d)) (G (n + d)) :=
    h_step_hyp_18150 S d _ _ _ (by positivity) (polynomial_rings_le_lem_330 hG _) (Nat.cast_nonneg _)
      fun lead hlead => hN S lead n d hlead hn hρ
  exact hB F hd x v ⟨h0, diff_det_eq_of_matrix_lem_6, core_arithmetic_eq_lem_15176, h_val_lt_hyp_10⟩

end Arithmetic2.Variants.ExplicitInequalities.PolynomialRingsNs1034
