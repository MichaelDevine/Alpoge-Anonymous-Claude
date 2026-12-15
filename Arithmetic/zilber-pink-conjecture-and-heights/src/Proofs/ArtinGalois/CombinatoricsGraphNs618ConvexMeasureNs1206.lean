module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphNs232
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

structure ConvexMeasureNs1206 (sc : CoreArithmeticNs3364) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (a : ℕ → ℝ → ℝ≥0) extends
    w.ArtinGaloisNs814 sc.ω β q sc.n a sc.G sc.G sc.e sc.τ sc.e where
  artin_galois_le_lem_506 : w.ArtinGaloisNs846 sc.ω
  convex_measure_eq_lem_2594 : ConvexMeasureNs1910 sc.n a
  le_one : ∀ m μ, a m μ ≤ 1
  supp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo
  hat : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q
  log_le_fld_12 : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T

theorem ConvexMeasureNs1206.mvpolyPolyDegDef {sc sc' : CoreArithmeticNs3364} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc β q a) (hω : sc'.ω = sc.ω) (hn : sc'.n = sc.n) (hlo : sc'.lo = sc.lo) (hY : sc'.Y = sc.Y)
    (hT : sc.T ≤ sc'.T) (he : sc.e ≤ sc'.e) (hG : sc.G ≤ sc'.G) (hτ : sc'.τ ≤ sc.τ)
    (prod_prop_lem : 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * q) :
    ∃ J' : w.ConvexMeasureNs1206 sc' β q a, J'.Y = J.Y := by
  obtain ⟨ω', n', T', e', τ', G', lo', Y', h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32, h_step_hyp_48100⟩ := sc'
  dsimp only at hω hn hlo hY hT he hG hτ prod_prop_lem ⊢
  subst hω hn hlo hY
  refine ⟨⟨⟨J.Y, J.eqv, J.coreArithmeticDef_824, J.fix, fun X hX => ?_, fun X hX => ?_⟩, J.artin_galois_le_lem_506, J.convex_measure_eq_lem_2594, J.le_one, J.supp,
    prod_prop_lem, J.log_le_fld_12.trans hT⟩, rfl⟩
  · obtain ⟨y, hy, hd⟩ := J.approx X hX
    exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hG, hy.ht.trans hG⟩, hd.trans he⟩
  · have h := J.names X hX
    unfold WittSubspaceNs1054 ConvexMeasureNs10.ConvexMeasureNs2124 at h ⊢
    classical
    refine le_trans ?_ (h.trans he)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro P hP
      simp only [Finset.mem_filter] at hP ⊢
      exact ⟨hP.1, fun hQ => hP.2 fun E hE => (hQ E ⟨hE.1, hE.2.trans hτ⟩).trans he⟩
    · intro P _ _
      exact sc.ω.nonneg P

variable {sc : CoreArithmeticNs3364} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)]

def IsZmodEqPred2 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc β (q α) (a α)) (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) :
    w.W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun α => (J α).Y (X α)

def CoreArithmeticNs3442 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc β (q α) (a α)) (R D ε : ℝ) : Prop :=
  ∀ X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α), MatrixLinearNs1134 (fun o α => X α o) →
    w.ConvexMeasureNs14 (w.IsZmodEqPred2 J X) R D (ε * Real.sqrt (Fintype.card σ))

open Classical in
def IsPrimeZmodPropPred2 {ν : Type} [Fintype ν] (P : Nat.Primes) (n : ℕ) (ε : ℝ)
    (E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)) (V : ν → towerBound → 𝓞 L) : Prop :=
  MatrixLinearNs1134 (fun o i => E i o) ∧ ∀ α τ', card_abs_prod_le_lem (fun o => E (α, τ') o ≠ w.matrix_linear_exists_lem_470 P n (τ' • V α o)) ≤ ε

open Classical in
def ArtinGaloisNs2986 {ν : Type} [Fintype ν] (sc : CoreArithmeticNs3364) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (V : ν → towerBound → 𝓞 L) (x : w.W.M.F) : Prop :=
  x.integrable_integral_eq_of_tendsto_lem = 0 ∧ w.ConvexMeasureNs14 x sc.G sc.G sc.e ∧ sc.ω.ConvexMeasureNs2124 (1 / 10) fun P =>
    ∀ E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n), w.IsPrimeZmodPropPred2 P sc.n sc.τ E V →
      dist (w.zmodZmodDef P x) (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a i) (E i)) ≤ sc.e

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
