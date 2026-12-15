module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticNs884

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

def TowerConstants.trunc {g : CoreArithmeticNs2422} {L : ℕ} (t : TowerConstants g L) (r : ℕ) : WittSubspaceNs8 g where
  φ := fun _ => 1
  f := fun i => min (t.scheme_eq_lem_284 i) r - min (t.scheme_eq_lem_284 (i + L)) r
  prop_fld_1072 := fun _ => le_rfl
  φ_one := fun _ _ => rfl

namespace CoreArithmeticNs884
variable (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364} (L : CoreArithmeticNs884) {G₀ e₀ ε₀ : ℝ} (a : ℕ → ℕ → ℝ → ℝ≥0)

def matrixLinearDef_1008 (J : ∀ r k, w.ArtinGaloisNs814 sc.ω (L.CoreArithmeticNs3984 k) sc.n (a r) G₀ G₀ e₀ sc.τ ε₀) : w.A.M.F :=
  core_arithmetic_prop_lem_1546 (Finset.range L.n) fun k => (J (L.n - k) k).Y (L.X k)

def coreArithmeticDef_534 (J : ∀ r k, w.ArtinGaloisNs814 sc.ω (L.M k) sc.n (a r) G₀ G₀ e₀ sc.τ ε₀) : w.A.M.F :=
  core_arithmetic_prop_lem_1546 (Finset.range L.n) fun k => (J (L.n - k) k).Y (matrixLinearDef_666 (L.M k) (L.matrix_linear_mem_of_mvpoly_poly_lem_134 k))

structure MatrixLinearNs364 (L : CoreArithmeticNs884) (c : ℕ) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) {Lp : ℕ} (t : TowerConstants g Lp) (G₀ e₀ ε₀ : ℝ) :
    Prop where
  exp_eventually_lem_18 : ConvexMeasureNs326 c sc g
  prop_fld_2394 : ((L.q₀ : ℕ) : ℝ) ≤ sc.T
  n_eq : t.n = L.n
  inj_le_lem_42 : L.n ≤ sc.n
  card_le : (L.n : ℝ) + 2 ≤ sc.T
  contNormDef : Real.exp (Lp * g.η) ≤ ((L.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T)
  card_le_fld_26 : sc.T ^ c ≤ (L.u : ℝ)
  card_le_fld_20 : 8 * ((L.n : ℝ) + 1) / L.u ≤ sc.τ
  artin_galois_ne_lem_14 : ∀ P ∈ sc.ω.S, 4 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ sc.τ / 8
  prop_fld_1504 : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁
  size_le : ((L.n : ℝ) + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁) * Real.log (L.q₀ : ℕ) ≤ sc.T
  val_fld_4774 : 0 < e₀
  share : ((L.n : ℝ) + 1) * ε₀ + sc.e / 2 ≤ 1 / 10
  card_le_fld_24 : 60 * ((L.n : ℝ) + 1) * e₀ ≤ sc.e
  prop_fld_4 : 1 ≤ G₀
  log_le_fld_8 : Real.log (G₀ / e₀) ≤ sc.T
  card_le_fld_4 : 10 ^ 5 * ((L.n : ℝ) + 1) ^ 2 * sc.T * G₀ ≤ sc.G

end CoreArithmeticNs884
end AnalyticZeroFree
