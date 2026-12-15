module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart51
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs718
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1586
public import Proofs.CoreArithmetic.FieldCoreArithmeticNs3528

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.CoreArithmeticNs3528
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) {G₀ e₀ ε₀ : ℝ}
  (a : ℕ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)

def matrixLinearDef_1008 (J : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc.ω τ' (G.CoreArithmeticNs3984 k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  core_arithmetic_prop_lem_1546 (Finset.range G.n ×ˢ Finset.univ) fun h_step_hyp_13470 => (J (G.n - h_step_hyp_13470.1) h_step_hyp_13470.1 h_step_hyp_13470.2).Y (G.X h_step_hyp_13470.1)

def coreArithmeticDef_534 (J : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc.ω τ' (G.M k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  core_arithmetic_prop_lem_1546 (Finset.range G.n ×ˢ Finset.univ) fun h_step_hyp_13470 =>
    (J (G.n - h_step_hyp_13470.1) h_step_hyp_13470.1 h_step_hyp_13470.2).Y fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M h_step_hyp_13470.1) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 h_step_hyp_13470.1 o)

structure MatrixLinearNs364 (c : ℕ) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (p₀ : CoreArithmeticNs226 L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G₀ e₀ ε₀ : ℝ) : Prop where
  exp_eventually_lem_18 : w.ArtinGaloisNs1530 c sc g
  prop_fld_8 : p₀.1.P = G.q₀
  prop_fld_1742 : ∀ k < G.n, p₀.1.ι (artinGaloisDef_1586 G.n τ₀ τ₁ (G.n - 1 - k) • G.π k) = 0
  prop_fld_2394 : ((G.q₀ : ℕ) : ℝ) ≤ sc.T
  inj_le_lem_42 : G.n ≤ sc.n + 1
  card_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) ≤ sc.T
  card_le_fld_26 : sc.T ^ c ≤ (G.u : ℝ)
  card_le_fld_20 : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) / G.u ≤ sc.τ
  artin_galois_ne_lem_14 : ∀ P ∈ sc.ω.S,
    4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.PolynomialRingsNs134 : ℝ) ≤ sc.τ / 8
  prop_fld_1504 : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (G.PolynomialRingsNs134 : ℝ)
  size_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.PolynomialRingsNs134 : ℕ) : ℝ) ≤ sc.T
  val_fld_4774 : 0 < e₀
  share : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10
  card_le_fld_24 : 60 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e
  prop_fld_4 : 1 ≤ G₀
  log_le_fld_8 : Real.log (G₀ / e₀) ≤ sc.T
  card_le_fld_4 : 50 * w.artinGaloisDef_1328 * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ)) ^ 2 * sc.T * G₀ ≤ sc.G
  card_le_fld_16 : 3600 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e
  card_le_fld_6 : (50 * w.artinGaloisDef_1328 * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G

end AnalyticZeroFree.Field.CoreArithmeticNs3528
