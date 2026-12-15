module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

structure CoreArithmeticNs2422 where
  β : ℝ
  η : ℝ
  K : ℕ
  val_fld_5168 : 0 < β
  val_fld_6058 : 0 < η
  prop_fld_1322 : η ≤ 1 / 50

namespace CoreArithmeticNs2422

def absDef_114 (g : CoreArithmeticNs2422) (i : ℕ) : Set ℝ := Set.Ioc (g.β * Real.exp (i * g.η)) (g.β * Real.exp ((i + 1) * g.η))

end CoreArithmeticNs2422

structure WittSubspaceNs8 (g : CoreArithmeticNs2422) where
  φ : ℕ → ℝ≥0
  f : ℕ → ℕ
  prop_fld_1072 : ∀ i, φ i ≤ 1
  φ_one : ∀ i, 2 ≤ f i → φ i = 1

namespace WittSubspaceNs8
variable {g : CoreArithmeticNs2422} (s : WittSubspaceNs8 g)

def convex_measure_eq_lem_2594 : ℕ → ℝ → ℝ≥0 := fun m μ =>
  ∑ i ∈ Finset.range g.K, if m < s.f i then s.φ i * (g.absDef_114 i).indicator 1 μ else 0

def sumDef_578 (μ : ℝ) : ℝ := ∑ i ∈ Finset.range g.K, (s.φ i : ℝ) * (g.absDef_114 i).indicator 1 μ

def convexMeasureDef_420 (μ : ℝ) : ℝ := ∑ i ∈ Finset.range g.K, (s.f i : ℝ) * (g.absDef_114 i).indicator 1 μ

def Below (hi : ℝ) : Prop := ∀ i < g.K, s.φ i ≠ 0 → s.f i ≠ 0 → g.β * Real.exp ((i + 1) * g.η) ≤ hi

end WittSubspaceNs8

structure CoreArithmeticNs3364 where
  ω : ConvexMeasureNs10
  n : ℕ
  T : ℝ
  e : ℝ
  τ : ℝ
  G : ℝ
  lo : ℝ
  Y : ℝ
  computable_exists_lem_38 : ω.ConvexMeasureNs78 lo Y
  core_arithmetic_le_lem_838 : 1 ≤ n
  log_le_fld_60 : n * Real.log Y ≤ T
  artin_galois_le_lem_1846 : 100 ≤ T
  polynomial_rings_le_lem_1844 : T ≤ G
  polynomial_rings_lt_lem_40 : 0 < e
  tot_deg_le_lem_36 : e ≤ 1 / T
  core_arithmetic_lt_lem_244 : 0 < τ
  prop_fld_2020 : τ ≤ (e / T) ^ 4
  prop_fld_1558 : (G / e) ^ 20 ≤ ω.Λ

def ArtinGaloisNs1314 (c : ℕ) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (T' : ℝ) : Prop :=
  (g.K : ℝ) ≤ T' ∧ Real.exp (g.K * g.η) ≤ T' ∧ T' ^ c ≤ g.β ∧ (g.β * T') ^ c ≤ sc.lo ∧
    (g.β * T') ^ c ≤ sc.ω.Λ ∧ sc.lo = (⌊sc.lo⌋₊ : ℝ) ∧ sc.ω.CoreArithmeticNs198 ⌊sc.lo⌋₊ (T' ^ c)⁻¹ ∧ sc.Y ≤ 2 * sc.lo

def ConvexMeasureNs326 (c : ℕ) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) : Prop := (sc.e ≤ (sc.T ^ c)⁻¹ ∧ g.β⁻¹ ≤ sc.τ) ∧ ArtinGaloisNs1314 c sc g sc.T

structure TowerConstants (g : CoreArithmeticNs2422) (L : ℕ) where
  scheme_eq_lem_284 : ℕ → ℕ
  anti : Antitone scheme_eq_lem_284
  flat : ∀ i < L, scheme_eq_lem_284 i = scheme_eq_lem_284 0
  zero : ∀ i, g.K ≤ i → scheme_eq_lem_284 i = 0

namespace TowerConstants
variable {g : CoreArithmeticNs2422} {L : ℕ} (t : TowerConstants g L)

def n : ℕ := t.scheme_eq_lem_284 0

def card_le_lem_910 (i : ℕ) : ℕ := t.scheme_eq_lem_284 i - t.scheme_eq_lem_284 (i + L)

def IsSumLePred6 (μ : ℝ) : ℝ :=
  if μ ≤ g.β then (t.scheme_eq_lem_284 0 : ℝ) else ∑ i ∈ Finset.range g.K, (t.scheme_eq_lem_284 i : ℝ) * (g.absDef_114 i).indicator 1 μ

def IsSumLtPred4 (iA : ℕ) : ℕ → ℝ → ℝ≥0 := fun m μ =>
  ∑ i ∈ Finset.range iA, if m < t.card_le_lem_910 i then (g.absDef_114 i).indicator 1 μ else 0

end TowerConstants

def CoreArithmeticNs2422.sumDef_520 (g : CoreArithmeticNs2422) (i₀ i₁ : ℕ) : ℕ → ℝ → ℝ≥0 := fun m μ =>
  if m = 0 then ∑ i ∈ Finset.Ico i₀ i₁, (g.absDef_114 i).indicator 1 μ else 0

namespace CombinatoricsGraphNs232
variable (w : CombinatoricsGraphNs232)

structure ConvexMeasureNs1206 (sc : CoreArithmeticNs3364) (q : ℕ) [NeZero q] (a : ℕ → ℝ → ℝ≥0) extends
    w.ArtinGaloisNs814 sc.ω q sc.n a sc.G sc.G sc.e sc.τ sc.e where
  convex_measure_eq_lem_2594 : ConvexMeasureNs1910 sc.n a
  le_one : ∀ m μ, a m μ ≤ 1
  supp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo
  hat : 10 * sc.Y ^ sc.n ≤ sc.τ * q
  log_le_fld_12 : Real.log q ≤ sc.T

theorem ConvexMeasureNs1206.mvpolyPolyDegDef {sc sc' : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q a)
    (hω : sc'.ω = sc.ω) (hn : sc'.n = sc.n) (hlo : sc'.lo = sc.lo) (hY : sc'.Y = sc.Y) (hT : sc.T ≤ sc'.T)
    (he : sc.e ≤ sc'.e) (hG : sc.G ≤ sc'.G) (hτ : sc'.τ ≤ sc.τ) (prod_prop_lem : 10 * sc'.Y ^ sc'.n ≤ sc'.τ * q) :
    ∃ J' : w.ConvexMeasureNs1206 sc' q a, J'.Y = J.Y := by
  obtain ⟨ω', n', T', e', τ', G', lo', Y', h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32, h_step_hyp_48100⟩ := sc'
  dsimp only at hω hn hlo hY hT he hG hτ prod_prop_lem ⊢
  subst hω hn hlo hY
  refine ⟨⟨⟨J.Y, J.eqv, J.mean, J.fix, fun X hX => ?_, fun X hX => ?_⟩, J.convex_measure_eq_lem_2594, J.le_one, J.supp, prod_prop_lem,
    J.log_le_fld_12.trans hT⟩, rfl⟩
  · obtain ⟨y, hy, hd⟩ := J.approx X hX
    exact ⟨y, hy.mono hG hG, hd.trans he⟩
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

variable {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

def IsZmodEqPred2 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (X : ∀ α, towerBound → ZMod (q α)) : w.A.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun α => (J α).Y (X α)

def CoreArithmeticNs3442 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (R D ε : ℝ) : Prop :=
  ∀ X : ∀ α, towerBound → ZMod (q α), MatrixLinearNs1134 (fun ω α => X α ω) →
    w.ConvexMeasureNs14 (w.IsZmodEqPred2 J X) R D (ε * Real.sqrt (Fintype.card σ))

def ArtinGaloisNs2986 (sc : CoreArithmeticNs3364) (a : σ → ℕ → ℝ → ℝ≥0) (V : σ → towerBound → ℤ) (x : w.A.M.F) : Prop :=
  x.integrable_integral_eq_of_tendsto_lem = 0 ∧ w.ConvexMeasureNs14 x sc.G sc.G sc.e ∧ sc.ω.ConvexMeasureNs2124 (1 / 10) fun P =>
    ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 (fun ω α => E α ω) →
      (∀ α, card_abs_prod_le_lem (fun ω => E α ω ≠ matrixLinearDef_666 _ (V α) ω) ≤ sc.τ) →
      dist (w.A.primeDef_126 P x) (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (a α) (E α)) ≤ sc.e

end CombinatoricsGraphNs232

end AnalyticZeroFree
