module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure168

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

def CoreArithmeticNs2422.CoreArithmeticNs2604 (g : CoreArithmeticNs2422) (a : ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ m, ∀ i < g.K, ∀ μ ∈ g.absDef_114 i, ∀ μ' ∈ g.absDef_114 i, a m μ = a m μ') ∧
    ∀ m μ, (∀ i < g.K, μ ∉ g.absDef_114 i) → a m μ = 0

def WittSubspaceNs8.wittSubspaceDef_534 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) (hi s : ℝ) (P : ℕ) : ℝ :=
  ∑ i ∈ (Finset.range g.K).filter (fun i : ℕ => 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η)),
    g.η * S.φ i * min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s

def IsLogExpGaloisExistsPred : Prop :=
  ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (T : ℝ), 2 ≤ T → ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ) (ω : ConvexMeasureNs10) (q : ℕ) [NeZero q],
    (n : ℝ) ≤ T → j ≤ n → T ^ c ≤ lam → 0.96 * lam < lo → lo < hi → hi < 1.09 * lam →
    ω.ConvexMeasureNs78 (lam ^ c) Y → ω.CoreArithmeticNs198 Y₀ (T ^ c)⁻¹ → Real.log Y ≤ T → lam ^ c ≤ ω.Λ → Y ^ n * lam ^ c ≤ q →
    (q : ℝ) ≤ Real.exp T →
    Nonempty (w.ArtinGaloisNs814 ω q n (core_arithmetic_prop_of_matrix_lem j (Set.Ioc lo hi)) (T ^ c) (lam * T ^ c) T⁻¹ (T ^ 4)⁻¹ T⁻¹)

def IsExpGaloisExistsPred : Prop :=
  ∀ c₁ : ℕ, ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ArtinGaloisNs1314 c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], ConvexMeasureNs1910 sc.n a → g.CoreArithmeticNs2604 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.ArtinGaloisNs814 sc.ω q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

def IsLogCardExistsPred4 : Prop :=
  ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → WittSubspaceNs8 g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).Below (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (S α).convex_measure_eq_lem_2594) (R D ε : ℝ), w.CoreArithmeticNs3442 J R D ε → 1 ≤ R → R ≤ sc.G → D ≤ sc.G → 0 ≤ ε → ε ≤ 1 →
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, sc.T ^ c ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (Ps : Finset Nat.Primes), (∀ P ∈ Ps, (P : ℝ) ≤ sc.T) →
    ∀ (s : σ → Nat.Primes → ℝ) (val_fld_2002 : Nat.Primes → ℝ),
      (∀ α P, s α P = 0 ∨ g.β / sc.T ≤ s α P ∧ s α P ≤ g.β * sc.T) → (∀ α P, s α P ≤ val_fld_2002 P) → (∀ P, 0 ≤ val_fld_2002 P) →
    ∀ (N : ℕ), sc.T ^ c ≤ N → (N : ℝ) ≤ g.β →
    ∀ (v : σ → ℕ) [∀ α, NeZero (v α)], (∀ α, Real.log (v α) ≤ z) →
    ∀ (X : ∀ k : σ × Fin N, towerBound → ZMod (q k.1)) (Rx : ∀ k : σ × Fin N, towerBound → Fin (v k.1)),
      MatrixLinearNs1134 (fun ω k => (X k ω, Rx k ω)) →
    ∀ ν : MatrixLinearNs110.ConvexMeasureNs w.A, ν.supp = Ps →
      (∀ P ∈ Ps, ν.n P = (w.A.pl P).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ fun k : σ × Fin N =>
        (s k.1 P).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
          (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1, Rx k ω)))) →
    ∃ y : w.A.M.F, IsRat w.d y ((N * R * sc.T) ^ c) (N * D + (N * R * sc.T) ^ c) ∧
      dist y (w.IsZmodEqPred2 (fun k : σ × Fin N => J k.1) X) ≤ 2 * (ε + 1 / sc.T) * Real.sqrt (Fintype.card σ * N) ∧
      w.d.logSumDef_14 ν y ≤ N * (D - ∑ P ∈ Ps, Real.log P * ∑ α, ((S α).wittSubspaceDef_534 (hi α) (s α P) P - g.β / sc.T -
          100 * ε * val_fld_2002 P * Real.sqrt z)) + (N * R * sc.T * Real.log (g.β * sc.G)) ^ c

def IsPrimeCardExistsPred2 : Prop :=
  ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T →
    ∀ (S : Option (σ₀ ⊕ σ₁) → WittSubspaceNs8 g), (∀ α i, (S α).φ i = 1) → (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (l L : ℕ), (∀ i, l ≤ i → i < l + L → (S none).f i = (S (some (.inr j))).f i + 1) →
      (∀ i, (i < l ∨ l + L ≤ i) → (S none).f i = (S (some (.inr j))).f i) →
      Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (N : ℕ) [NeZero N] (h_step_hyp_47426 h_step_hyp_44734 : Type) [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
      (X : towerBound → ZMod N) (T₀ : towerBound → h_step_hyp_47426) (T₁ : towerBound → h_step_hyp_44734),
      (Fintype.card h_step_hyp_47426 : ℝ) ≤ Real.exp sc.T → (Fintype.card h_step_hyp_44734 : ℝ) ≤ Real.exp sc.T →
      MatrixLinearNs1134 (fun ω => (X ω, T₀ ω, T₁ ω)) →
    ∀ (AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ) [∀ β, NeZero (AlgebraicNumbers β)] (U : ∀ β, towerBound → ZMod (AlgebraicNumbers β)),
      (∀ β, MatrixLinearNs1134 (U β)) → (∀ a, IsConvexMeasureEqPred184 (U (.inl a)) T₀) → (∀ b, IsConvexMeasureEqPred184 (U (.inr b)) T₁) →
      (∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ AlgebraicNumbers β ∧ (AlgebraicNumbers β : ℝ) ≤ Real.exp sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → towerBound → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 (fun ω β => E β ω) ∧
        ∀ β, card_abs_prod_le_lem (fun ω => E β ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 (U β)) ω) ≤ sc.τ / 4) →
      (AlgebraicNumbers (.inr j) : ℝ) * sc.T ^ c ≤ N → (N : ℝ) ≤ Real.exp sc.T →
    ∀ (u u' : ℤ), u ≡ u' [ZMOD (q₀ : ℕ)] → Real.log (1 + |u|) ≤ sc.T → Real.log (1 + |u'|) ≤ sc.T →
    ∀ (V₀ V₀' : towerBound → ℤ), Loc V₀ → Loc V₀' →
      card_abs_prod_le_lem (fun ω => V₀ ω ≠ core_arithmetic_iff_lem_206 X ω + u * core_arithmetic_iff_lem_206 (U (.inr j)) ω) ≤ sc.τ / 4 →
      card_abs_prod_le_lem (fun ω => V₀' ω ≠ core_arithmetic_iff_lem_206 X ω + u' * core_arithmetic_iff_lem_206 (U (.inr j)) ω) ≤ sc.τ / 4 →
    ∀ x x' : w.A.M.F,
      w.ArtinGaloisNs2986 sc (fun α => (S α).convex_measure_eq_lem_2594) (fun α => α.elim V₀ fun β => core_arithmetic_iff_lem_206 (U β)) x →
      w.ArtinGaloisNs2986 sc (fun α => (S α).convex_measure_eq_lem_2594) (fun α => α.elim V₀' fun β => core_arithmetic_iff_lem_206 (U β)) x' →
      dist ((w.A.pl q₀).nu_2 (g.β.toNNReal • x)) ((w.A.pl q₀).nu_2 (g.β.toNNReal • x')) ≤ g.β / sc.T

def IsLogGaloisExistsPred : Prop :=
  ∃ c c' : ℕ, 1 ≤ c ∧ ∀ (w : CombinatoricsGraphNs232) (m : ℕ) (ℓ : ℝ) (sc sc₁ : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (L : ℕ),
    c' ≤ m → 2 ≤ ℓ → sc.n = 2 * m → sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ →
    sc₁.G = sc.G → sc₁.lo = sc.lo → sc₁.Y = sc.Y → sc.Y ≤ 4 * sc.lo → ConvexMeasureNs326 c' sc g →
    Real.log sc.Y ≤ ℓ → ℓ ≤ m → ℓ ^ c ≤ m → g.η ≤ ((m : ℝ) ^ c')⁻¹ →
    let vr := Real.exp (L * g.η)
    let j₀ := g.β * vr
    let wd := j₀ * (m : ℝ) ^ c
    let M := m * wd
    let a := (m : ℝ) ^ 2 * wd
    (m : ℝ) ^ c' ≤ vr → 4 * a ≤ g.β * Real.exp (g.K * g.η) → (m : ℝ) ^ c' ≤ sc.T →
    ∃ (k : ℕ) (r : Fin k → ℝ) (scheme_eq_lem_284 : Fin k → TowerConstants g L) (iA artinGaloisDef_970 : Fin k → ℕ) (F : Fin k → ℝ → ℝ) (inf_place_fld_8 : ℝ),
      0 < k ∧ (k : ℝ) ≤ (m : ℝ) ^ c' ∧ (m : ℝ) / ℓ ^ c ≤ inf_place_fld_8 ∧ inf_place_fld_8 ≤ m ∧
      (∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2 ∧ (scheme_eq_lem_284 α).n ≤ 2 * m ∧ L ≤ iA α ∧ iA α ≤ artinGaloisDef_970 α ∧ artinGaloisDef_970 α ≤ g.K) ∧
      (∀ α, r α * a = g.β * Real.exp (artinGaloisDef_970 α * g.η)) ∧
      (∀ α i, iA α ≤ i → i < artinGaloisDef_970 α → (scheme_eq_lem_284 α).scheme_eq_lem_284 i = 1) ∧ (∀ α i, artinGaloisDef_970 α ≤ i → (scheme_eq_lem_284 α).scheme_eq_lem_284 i = 0) ∧
      (∀ α, M / c ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) ≤ c * M) ∧
      (∀ α, Measurable (F α)) ∧
      (∀ α μ, j₀ ≤ μ → 0 ≤ F α μ ∧ F α μ ≤ min (m : ℝ) (c * M / μ)) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → F α μ' ≤ F α μ + 10) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → μ * F α μ ≤ μ' * F α μ') ∧
      (∀ α μ, j₀ ≤ μ → μ ≤ r α * a → F α μ ≤ (scheme_eq_lem_284 α).IsSumLePred6 μ) ∧
      (∀ μ, 2 * j₀ ≤ μ →
        (∑ α, r α) * inf_place_fld_8 * convexMeasureDef_168 (μ / wd) - k * ℓ ^ c ≤ ∑ α, r α * F α (r α * μ) ∧
        ∑ α, r α * (scheme_eq_lem_284 α).IsSumLePred6 (r α * μ) ≤ (∑ α, r α) * inf_place_fld_8 * convexMeasureDef_168 (μ / wd) + k * ℓ ^ c) ∧
      ∑ α, r α * (scheme_eq_lem_284 α).n ≤ 4 * (∑ α, r α) * inf_place_fld_8 + k * ℓ ^ c ∧
      ∀ (matrix_linear_exists_lem_1364 : ℕ) [NeZero matrix_linear_exists_lem_1364] (submoduleDef_162 : ℕ → ℕ),
        sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ matrix_linear_exists_lem_1364 → Real.log matrix_linear_exists_lem_1364 ≤ m * ℓ ^ 2 →
        (∀ α, sc.Y * (g.β * sc.T) ^ c' ≤ submoduleDef_162 (scheme_eq_lem_284 α).n + 1 ∧ submoduleDef_162 (scheme_eq_lem_284 α).n + 1 ≤ matrix_linear_exists_lem_1364 ∧
          Real.exp (ℓ ^ c) ≤ submoduleDef_162 (scheme_eq_lem_284 α).n + 1) →
        ∀ (prop_fld_1008 : ∀ α, w.ConvexMeasureNs1206 sc₁ (submoduleDef_162 (scheme_eq_lem_284 α).n + 1) (g.sumDef_520 (iA α) (artinGaloisDef_970 α)))
          (JB : ∀ α, w.ConvexMeasureNs1206 sc matrix_linear_exists_lem_1364 ((scheme_eq_lem_284 α).IsSumLtPred4 (iA α))),
          w.CoreArithmeticNs3442 prop_fld_1008 ((m : ℝ) ^ c') (∑ α, r α * a * Real.log (submoduleDef_162 (scheme_eq_lem_284 α).n + 1) + k * a * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹ ∧
          w.CoreArithmeticNs3442 JB ((m : ℝ) ^ c') (k * m * M * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹

def IsConvexMeasureLtPred54 : Prop :=
  Nonempty CombinatoricsGraphNs232 → IsExpGaloisExistsPred → IsLogGaloisExistsPred → IsLogCardExistsPred4 → IsPrimeCardExistsPred2 →
    ∀ δ : ℝ, δ < 1 / 2 → IsLogPrimeSumEventuallyPred2 δ

end AnalyticZeroFree
