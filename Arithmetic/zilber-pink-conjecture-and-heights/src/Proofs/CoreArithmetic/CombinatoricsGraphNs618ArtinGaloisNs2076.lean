module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2604
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MatrixDetNe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618ConvexMeasureEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEqPart5
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618MonoPart2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart11
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CoreArithmeticLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

structure ArtinGaloisNs2076 (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) {σ : Type} [Fintype σ] [DecidableEq σ]
    (S : σ → WittSubspaceNs8 g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)] (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (S α).convex_measure_eq_lem_2594)
    (P : Nat.Primes) (s : σ → ℝ) (cS : ℕ) where
  sc' : CoreArithmeticNs3364
  val_fld_3164 : CoreArithmeticNs3364
  val_fld_5470 : sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ 3
  prop_fld_1942 : ConvexMeasureNs326 cS sc' g
  val_fld_3396 : val_fld_3164.ω = sc.ω ∧ val_fld_3164.n = sc.n ∧ val_fld_3164.lo = sc.lo ∧ val_fld_3164.Y = sc.Y ∧ val_fld_3164.T = 2 * sc.T
  e'' : val_fld_3164.e = (sc.T ^ 30)⁻¹
  τ'' : val_fld_3164.τ ≤ sc.τ ∧ val_fld_3164.τ ≤ sc'.τ ∧ val_fld_3164.τ ≤ (sc.T ^ 40)⁻¹ ∧ sc'.τ ≤ (sc.T ^ 40)⁻¹
  G'' : sc.G ≤ val_fld_3164.G ∧ sc'.G ≤ val_fld_3164.G
  h : ℕ
  D : σ → ℕ
  val_fld_1148 : σ → ℕ
  val_fld_5622 : NeZero h
  val_fld_120 : ∀ α, NeZero (D α)
  prop_fld_1192 : ∀ α, NeZero (val_fld_1148 α)
  prop_fld_1924 : ∀ α, NeZero (D α * h ^ 2)
  prop_fld_1688 : sc.T ^ 40 ≤ h
  h_le : (h : ℝ) ≤ 2 * sc.T ^ 40
  prop_fld_2316 : ∀ α, (val_fld_1148 α : ℝ) * sc.T ^ 40 ≤ q α
  prop_fld_2144 : ∀ α, (q α : ℝ) ≤ 2 * D α * sc.T ^ (12 * cS + 262)
  prop_fld_600 : ∀ α, (P : ℝ) * h * D α * sc.T ^ 41 ≤ q α
  log_le_fld_22 : ∀ α, sc.n * g.K * g.η ≤ Real.log (q α)
  prop_fld_1830 : ∀ α, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cS ≤ ((D α * h ^ 2 : ℕ) : ℝ)
  prop_fld_680 : ∀ α, ((D α * h ^ 2 : ℕ) : ℝ) * sc'.T ^ cS ≤ val_fld_1148 α
  prop_fld_392 : ∀ α, 4 * (P : ℝ) * ((D α * h ^ 2 : ℕ) : ℝ) ≤ sc'.τ * val_fld_1148 α
  sum_fld_2 : ∑ α, (Real.log (val_fld_1148 α) + Real.log ((D α * h ^ 2 : ℕ) : ℝ)) ≤ sc'.T
  prop_fld_2018 : ∀ α, 4 * sc'.Y ^ sc'.n ≤ sc'.τ * ((D α * h ^ 2 : ℕ) : ℝ)
  CoreArithmeticNs896 : ∀ α, @CombinatoricsGraphNs232.ConvexMeasureNs1206 w val_fld_3164 (val_fld_1148 α) (prop_fld_1192 α) (sumDef_524 g (S α) (hi α) (s α) P (s α) 0)
  CoreArithmeticNs684 : ∀ α, @CombinatoricsGraphNs232.ConvexMeasureNs1206 w val_fld_3164 (D α * h ^ 2) (prop_fld_1924 α)
    (sumDef_524 g (S α) (hi α) (s α) P (s α) 1)
  prop_fld_2346 : ∀ (U' : ∀ α, towerBound → ZMod (val_fld_1148 α)) (Y' : ∀ α, towerBound → ZMod (D α * h ^ 2)),
    (∀ α, @MatrixLinearNs1134 _ (@ZMod.fintype _ (prop_fld_1192 α)) (U' α)) →
    (∀ α, @MatrixLinearNs1134 _ (@ZMod.fintype _ (prop_fld_1924 α)) (Y' α)) →
    w.ArtinGaloisNs2986 sc' (fun k : σ ⊕ σ => k.elim
        (fun α => sumDef_524 g (S α) (hi α) (s α) P (g.β * sc'.T) 0)
        (fun α => sumDef_524 g (S α) (hi α) (s α) P (g.β * sc'.T) 1))
      (fun k : σ ⊕ σ => k.elim (fun α => core_arithmetic_iff_lem_206 (U' α)) (fun α => core_arithmetic_iff_lem_206 (Y' α)))
      (core_arithmetic_prop_lem_1546 Finset.univ fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (CoreArithmeticNs896 α).Y (U' α))
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (CoreArithmeticNs684 α).Y (Y' α)))
  val_fld_1388 : ∀ α, w.ConvexMeasureNs1206 val_fld_3164 (q α) (S α).convex_measure_eq_lem_2594
  sum_eq_lem_1426 : ∀ α, (val_fld_1388 α).Y = (J α).Y

attribute [instance] ArtinGaloisNs2076.val_fld_5622 ArtinGaloisNs2076.val_fld_120 ArtinGaloisNs2076.prop_fld_1192 ArtinGaloisNs2076.prop_fld_1924

abbrev ArtinGaloisNs2076.CoreArithmeticNs2822 {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {σ : Type} [Fintype σ] [DecidableEq σ]
    {S : σ → WittSubspaceNs8 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (S α).convex_measure_eq_lem_2594}
    {P : Nat.Primes} {s : σ → ℝ} {cS : ℕ} (ST : ArtinGaloisNs2076 w sc g S hi q J P s cS) : Type :=
  (∀ α : σ, ZMod (ST.val_fld_1148 α)) × (∀ _ : σ, ZMod (ST.h ^ 2)) × (∀ _ : σ, ZMod ST.h) × (∀ α : σ, ZMod (ST.D α))


open CombinatoricsGraphNs556

private theorem core_arithmetic_eq_of_log_lem (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.ArtinGaloisNs814 sc.ω q sc.n a R B e τ ε) (hR : R ≤ sc.G) (hB : B ≤ sc.G) (he : e ≤ sc.e) (hτ : sc.τ ≤ τ)
    (hε : ε ≤ sc.e) (hs : ConvexMeasureNs1910 sc.n a) (hl : ∀ m μ, a m μ ≤ 1)
    (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo) (h_eq_hyp_4374 : 10 * sc.Y ^ sc.n ≤ sc.τ * q)
    (diff_on_diff_exists_lem_8 : Real.log q ≤ sc.T) : ∃ J : w.ConvexMeasureNs1206 sc q a, J.Y = ζ.Y := by
  obtain ⟨ζ', h⟩ := ζ.mono w hR hB he hτ hε
  exact ⟨⟨ζ', hs, hl, hsupp, h_eq_hyp_4374, diff_on_diff_exists_lem_8⟩, h⟩

private def coreArithmeticDef_2154 (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ) : CoreArithmeticNs3364 where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ 3
  e := (sc.T ^ (3 * cS + 3))⁻¹
  τ := (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹
  G := (g.β * sc.T) ^ (2 * ch + 3 * cS + 40)
  lo := sc.lo
  Y := sc.Y
  computable_exists_lem_38 := sc.computable_exists_lem_38
  core_arithmetic_le_lem_838 := sc.core_arithmetic_le_lem_838
  log_le_fld_60 := sc.log_le_fld_60.trans (core_arithmetic_le_lem_5402 sc.artin_galois_le_lem_1846)
  artin_galois_le_lem_1846 := (sc.artin_galois_le_lem_1846).trans (core_arithmetic_le_lem_5402 sc.artin_galois_le_lem_1846)
  polynomial_rings_le_lem_1844 := by
    have := (combinatorics_graph_le_lem_150 sc.artin_galois_le_lem_1846 hβ (2 * ch + 3 * cS + 37)).2
    rwa [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
  polynomial_rings_lt_lem_40 := inv_pos.2 (pow_pos (by linarith [sc.artin_galois_le_lem_1846]) _)
  tot_deg_le_lem_36 := combinatorics_graph_le_lem_922 sc.artin_galois_le_lem_1846 cS
  core_arithmetic_lt_lem_244 := inv_pos.2 (pow_pos (by linarith [sc.artin_galois_le_lem_1846]) _)
  prop_fld_2020 := combinatorics_graph_le_lem_1776 sc.artin_galois_le_lem_1846 cS
  prop_fld_1558 := hΛ

private def coreArithmeticDef_1800 (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : (max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ) : CoreArithmeticNs3364 where
  ω := sc.ω
  n := sc.n
  T := 2 * sc.T
  e := (sc.T ^ 30)⁻¹
  τ := min sc.τ (sc.T ^ (12 * cS + 130))⁻¹
  G := max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40))
  lo := sc.lo
  Y := sc.Y
  computable_exists_lem_38 := sc.computable_exists_lem_38
  core_arithmetic_le_lem_838 := sc.core_arithmetic_le_lem_838
  log_le_fld_60 := sc.log_le_fld_60.trans (by linarith [sc.artin_galois_le_lem_1846])
  artin_galois_le_lem_1846 := by linarith [sc.artin_galois_le_lem_1846]
  polynomial_rings_le_lem_1844 := by
    have := (combinatorics_graph_le_lem_150 sc.artin_galois_le_lem_1846 hβ (2 * ch + 3 * cS + 37)).1
    rw [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
    exact this.trans (le_max_right _ _)
  polynomial_rings_lt_lem_40 := inv_pos.2 (pow_pos (by linarith [sc.artin_galois_le_lem_1846]) _)
  tot_deg_le_lem_36 := (combinatorics_graph_le_lem_2344 sc.artin_galois_le_lem_1846 cS).1
  core_arithmetic_lt_lem_244 := lt_min sc.core_arithmetic_lt_lem_244 (inv_pos.2 (pow_pos (by linarith [sc.artin_galois_le_lem_1846]) _))
  prop_fld_2020 := (min_le_right _ _).trans (combinatorics_graph_le_lem_2344 sc.artin_galois_le_lem_1846 cS).2
  prop_fld_1558 := hΛ




theorem log_card_le_of_galois_lem_4 (hH : IsExpGaloisExistsPred) (cS : ℕ) : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → WittSubspaceNs8 g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).Below (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ sc.T) →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (S α).convex_measure_eq_lem_2594) (P : Nat.Primes), (P : ℝ) ≤ sc.T →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
      Nonempty (ArtinGaloisNs2076 w sc g S hi q J P s cS) := by
  obtain ⟨ch, hch⟩ := hH (3 * cS + 30)
  refine ⟨20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000, ?_⟩
  intro w sc g h_card_lt_hyp σ _ _ hcard S h_finite_hyp_88 hi h_nat_deg_hyp_62 q _ hq h_log_hyp_70 J P hP s hs
  obtain ⟨⟨he, h_mem_hyp_2884⟩, hW⟩ := h_card_lt_hyp
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h1 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ h1).trans hW.2.2.1
  have h_le_hyp_7142 : ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ := combinatorics_graph_le_lem_72 hT hβ hW.2.2.2.2.1
  have h_step_hyp_6306 : (max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ :=
    combinatorics_graph_le_lem_758 hT hβ hW.2.2.2.2.1 sc.prop_fld_1558 sc.polynomial_rings_lt_lem_40 he (by linarith [sc.polynomial_rings_le_lem_1844])
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | h
    · exact h.ge
    · exact (div_pos g.val_fld_5168 (by linarith)).le.trans h.1
  have h_supp_hyp_2 : ∀ α, s α ≤ g.β * sc.T ^ 3 := fun α => by
    rcases hs α with h | h
    · rw [h]; positivity
    · exact h.2.trans (mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_5402 hT) g.val_fld_5168.le)
  have h_step_hyp_24238 : ArtinGaloisNs1314 ch sc g sc.T := combinatorics_graph_prop_lem_716 hW (by omega)
  obtain ⟨h, h_step_hyp_26740, h_log_height_hyp⟩ : ∃ h : ℕ, sc.T ^ 40 ≤ h ∧ (h : ℝ) ≤ 2 * sc.T ^ 40 :=
    ⟨⌈sc.T ^ 40⌉₊, Nat.le_ceil _, by
      have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ sc.T ^ 40 by positivity)
      have := one_le_pow₀ (n := 40) h1
      linarith⟩
  obtain ⟨polyDef_4, h_mem_hyp_376, h_eq_hyp_594⟩ : ∃ polyDef_4 h_mem_hyp_376 : σ → ℕ, ∀ α, 1 ≤ polyDef_4 α ∧ 1 ≤ h_mem_hyp_376 α ∧
      (h_mem_hyp_376 α : ℝ) * sc.T ^ 40 ≤ q α ∧ (q α : ℝ) ≤ 2 * polyDef_4 α * sc.T ^ (12 * cS + 262) ∧
      (P : ℝ) * h * polyDef_4 α * sc.T ^ 41 ≤ q α ∧ sc.n * g.K * g.η ≤ Real.log (q α) ∧
      sc.Y ^ sc.n * (g.β * sc.T ^ 3) ^ cS ≤ ((polyDef_4 α * h ^ 2 : ℕ) : ℝ) ∧
      ((polyDef_4 α * h ^ 2 : ℕ) : ℝ) * (sc.T ^ 3) ^ cS ≤ h_mem_hyp_376 α ∧
      4 * (P : ℝ) * ((polyDef_4 α * h ^ 2 : ℕ) : ℝ) ≤ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ * h_mem_hyp_376 α ∧
      4 * sc.Y ^ sc.n ≤ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ * ((polyDef_4 α * h ^ 2 : ℕ) : ℝ) ∧
      sc.Y ^ sc.n * (g.β * sc.T) ^ ch ≤ (h_mem_hyp_376 α : ℝ) ∧ (h_mem_hyp_376 α : ℝ) ≤ Real.exp sc.T ∧
      sc.Y ^ sc.n * (g.β * sc.T) ^ ch ≤ ((polyDef_4 α * h ^ 2 : ℕ) : ℝ) ∧
      ((polyDef_4 α * h ^ 2 : ℕ) : ℝ) ≤ Real.exp sc.T ∧
      10 * sc.Y ^ sc.n ≤ min sc.τ (sc.T ^ (12 * cS + 130))⁻¹ * h_mem_hyp_376 α ∧
      10 * sc.Y ^ sc.n ≤ min sc.τ (sc.T ^ (12 * cS + 130))⁻¹ * ((polyDef_4 α * h ^ 2 : ℕ) : ℝ) ∧
      10 * sc.Y ^ sc.n ≤ min sc.τ (sc.T ^ (12 * cS + 130))⁻¹ * q α ∧
      Real.log (h_mem_hyp_376 α) ≤ sc.T ∧ Real.log ((polyDef_4 α * h ^ 2 : ℕ) : ℝ) ≤ sc.T := by
    have h_step_hyp_32994 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (h1.trans (combinatorics_graph_le_lem_1464 hW (by omega)))
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.one_lt.le
    have log_height_finrank_log_le_lem_8 := fun α => core_arithmetic_le_of_log_lem_4 (ch := ch) (cS := cS) hT hW.2.2.1 h_step_hyp_32994 (hq α) (h_log_hyp_70 α) hP1 hP h_mem_hyp_2884 h_step_hyp_26740 h_log_height_hyp
    choose polyDef_4 h_mem_hyp_376 h_eq_hyp_594 using log_height_finrank_log_le_lem_8
    refine ⟨polyDef_4, h_mem_hyp_376, fun α => ?_⟩
    obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, IsCombinatoricsGraphLtPred14⟩ := h_eq_hyp_594 α
    exact ⟨a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, log_le_lem_912 hW (by omega) (hq α), IsCombinatoricsGraphLtPred14⟩
  have h_step_hyp_59286 : ∑ α, (Real.log (h_mem_hyp_376 α) + Real.log ((polyDef_4 α * h ^ 2 : ℕ) : ℝ)) ≤ sc.T ^ 3 :=
    sum_le_of_card_lem_30 hT hcard _ _ (fun α => (h_eq_hyp_594 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun α => (h_eq_hyp_594 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have val_fld_5622 : NeZero h := ⟨by have : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ (by linarith)) h_step_hyp_26740; exact_mod_cast (show (h:ℝ) ≠ 0 by linarith)⟩
  have val_fld_120 : ∀ α, NeZero (polyDef_4 α) := fun α => ⟨by have := (h_eq_hyp_594 α).1; omega⟩
  have prop_fld_1192 : ∀ α, NeZero (h_mem_hyp_376 α) := fun α => ⟨by have := (h_eq_hyp_594 α).2.1; omega⟩
  have prop_fld_1924 : ∀ α, NeZero (polyDef_4 α * h ^ 2) := fun α => ⟨Nat.mul_ne_zero (val_fld_120 α).out (pow_ne_zero _ val_fld_5622.out)⟩
  have hst : ∀ α (k : ℕ), ConvexMeasureNs1910 sc.n (sumDef_524 g (S α) (hi α) (s α) P (s α) k) ∧
      g.CoreArithmeticNs2604 (sumDef_524 g (S α) (hi α) (s α) P (s α) k) ∧
      ∀ m μ, sumDef_524 g (S α) (hi α) (s α) P (s α) k m μ ≤ 1 :=
    fun α k => convex_measure_le_of_prime_lem_16 sc.n g P (S α) (hi α) (h_finite_hyp_88 α) (hs0 α) le_rfl k
  have hsupp : ∀ α (k : ℕ) m μ, sumDef_524 g (S α) (hi α) (s α) P (s α) k m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    have h_step_hyp_6868 : 1 < g.β * sc.T := by nlinarith
    have hlo : g.β * sc.T < sc.lo := by
      have h2 : g.β * sc.T < (g.β * sc.T) ^ 2 := by nlinarith
      exact h2.trans_le ((pow_le_pow_right₀ h_step_hyp_6868.le (by omega)).trans hW.2.2.2.1)
    exact fun α k => combinatorics_graph_ne_zero_of_exp_lem (hst α k).2.1 hβ hW.2.1 hlo
  have h_step_hyp_43810 : ∀ α, w.ArtinGaloisNs814 sc.ω (h_mem_hyp_376 α) sc.n (sumDef_524 g (S α) (hi α) (s α) P (s α) 0) (sc.T ^ ch)
      (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ :=
    fun α => (hch w sc g h_step_hyp_24238 _ (h_mem_hyp_376 α) (hst α 0).1 (hst α 0).2.1 (hst α 0).2.2 (h_eq_hyp_594 α).2.2.2.2.2.2.2.2.2.2.1
      (h_eq_hyp_594 α).2.2.2.2.2.2.2.2.2.2.2.1).some
  have h_step_hyp_14152 : ∀ α, w.ArtinGaloisNs814 sc.ω (polyDef_4 α * h ^ 2) sc.n (sumDef_524 g (S α) (hi α) (s α) P (s α) 1) (sc.T ^ ch)
      (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ :=
    fun α => (hch w sc g h_step_hyp_24238 _ (polyDef_4 α * h ^ 2) (hst α 1).1 (hst α 1).2.1 (hst α 1).2.2
      (h_eq_hyp_594 α).2.2.2.2.2.2.2.2.2.2.2.2.1 (h_eq_hyp_594 α).2.2.2.2.2.2.2.2.2.2.2.2.2.1).some
  set core_arithmetic_eq_lem_10570 := coreArithmeticDef_2154 sc g cS ch hβ h_le_hyp_7142 with h_step_hyp_51922
  set core_arithmetic_eq_lem_23130 := coreArithmeticDef_1800 sc g cS ch hβ h_step_hyp_6306 with h_le_hyp_5540
  have val_fld_4718 : sc.T ^ ch ≤ core_arithmetic_eq_lem_23130.G ∧ g.β * sc.T ^ ch ≤ core_arithmetic_eq_lem_23130.G := by
    have h_step_hyp_6868 : sc.T ≤ g.β * sc.T := by nlinarith
    have hb1 : 1 ≤ g.β * sc.T := h1.trans h_step_hyp_6868
    have hA : g.β * sc.T ^ ch ≤ (g.β * sc.T) ^ (ch + 1) := by
      rw [pow_succ, mul_comm _ (g.β * sc.T)]
      exact mul_le_mul (le_mul_of_one_le_right (by linarith) h1) (pow_le_pow_left₀ (by linarith) h_step_hyp_6868 ch)
        (by positivity) (by positivity)
    have hB : (g.β * sc.T) ^ (ch + 1) ≤ (g.β * sc.T) ^ (2 * ch + 3 * cS + 40) := pow_le_pow_right₀ hb1 (by omega)
    refine ⟨le_max_of_le_right ?_, le_max_of_le_right (hA.trans hB)⟩
    exact (pow_le_pow_left₀ (by linarith) h_step_hyp_6868 ch).trans ((pow_le_pow_right₀ hb1 (by omega)).trans hB)
  have matrix_linear_eq_lem_6442 : (sc.T ^ (3 * cS + 30))⁻¹ ≤ core_arithmetic_eq_lem_23130.e :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
  have hτ2 : core_arithmetic_eq_lem_23130.τ ≤ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ :=
    (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))
  have h_eq_hyp_1068 : ∀ α, ∃ CoreArithmeticNs896 : w.ConvexMeasureNs1206 core_arithmetic_eq_lem_23130 (h_mem_hyp_376 α) (sumDef_524 g (S α) (hi α) (s α) P (s α) 0), CoreArithmeticNs896.Y = (h_step_hyp_43810 α).Y :=
    fun α => core_arithmetic_eq_of_log_lem w core_arithmetic_eq_lem_23130 (h_step_hyp_43810 α) val_fld_4718.1 val_fld_4718.2 matrix_linear_eq_lem_6442 hτ2 matrix_linear_eq_lem_6442 (hst α 0).1 (hst α 0).2.2 (hsupp α 0)
      (h_eq_hyp_594 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (((h_eq_hyp_594 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans (by
        show sc.T ≤ 2 * sc.T; linarith))
  have h_mem_hyp_1720 : ∀ α, ∃ CoreArithmeticNs684 : w.ConvexMeasureNs1206 core_arithmetic_eq_lem_23130 (polyDef_4 α * h ^ 2) (sumDef_524 g (S α) (hi α) (s α) P (s α) 1),
      CoreArithmeticNs684.Y = (h_step_hyp_14152 α).Y :=
    fun α => core_arithmetic_eq_of_log_lem w core_arithmetic_eq_lem_23130 (h_step_hyp_14152 α) val_fld_4718.1 val_fld_4718.2 matrix_linear_eq_lem_6442 hτ2 matrix_linear_eq_lem_6442 (hst α 1).1 (hst α 1).2.2 (hsupp α 1)
      (h_eq_hyp_594 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (((h_eq_hyp_594 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans (by
        show sc.T ≤ 2 * sc.T; linarith))
  have h_step_hyp_40812 : ∀ α, ∃ J' : w.ConvexMeasureNs1206 core_arithmetic_eq_lem_23130 (q α) (S α).convex_measure_eq_lem_2594, J'.Y = (J α).Y := fun α =>
    (J α).mvpolyPolyDegDef w rfl rfl rfl rfl (by show sc.T ≤ 2 * sc.T; linarith)
      (he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))) (le_max_left _ _) (min_le_left _ _)
      (h_eq_hyp_594 α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  choose CoreArithmeticNs896 h_step_hyp_11208 using h_eq_hyp_1068
  choose CoreArithmeticNs684 h_step_hyp_8632 using h_mem_hyp_1720
  choose val_fld_1388 h_step_hyp_39552 using h_step_hyp_40812
  refine ⟨{
    sc' := core_arithmetic_eq_lem_10570
    val_fld_3164 := core_arithmetic_eq_lem_23130
    val_fld_5470 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    prop_fld_1942 := ?_
    val_fld_3396 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    e'' := rfl
    τ'' := ?_
    G'' := ⟨le_max_left _ _, le_max_right _ _⟩
    h := h
    D := polyDef_4
    val_fld_1148 := h_mem_hyp_376
    val_fld_5622 := val_fld_5622
    val_fld_120 := val_fld_120
    prop_fld_1192 := prop_fld_1192
    prop_fld_1924 := prop_fld_1924
    prop_fld_1688 := h_step_hyp_26740
    h_le := h_log_height_hyp
    prop_fld_2316 := fun α => (h_eq_hyp_594 α).2.2.1
    prop_fld_2144 := fun α => (h_eq_hyp_594 α).2.2.2.1
    prop_fld_600 := fun α => (h_eq_hyp_594 α).2.2.2.2.1
    log_le_fld_22 := fun α => (h_eq_hyp_594 α).2.2.2.2.2.1
    prop_fld_1830 := fun α => (h_eq_hyp_594 α).2.2.2.2.2.2.1
    prop_fld_680 := fun α => (h_eq_hyp_594 α).2.2.2.2.2.2.2.1
    prop_fld_392 := fun α => (h_eq_hyp_594 α).2.2.2.2.2.2.2.2.1
    sum_fld_2 := h_step_hyp_59286
    prop_fld_2018 := fun α => (h_eq_hyp_594 α).2.2.2.2.2.2.2.2.2.1
    CoreArithmeticNs896 := CoreArithmeticNs896
    CoreArithmeticNs684 := CoreArithmeticNs684
    prop_fld_2346 := ?_
    val_fld_1388 := val_fld_1388
    sum_eq_lem_1426 := h_step_hyp_39552 }⟩
  · refine ⟨⟨?_, ?_⟩, combinatorics_graph_prop_lem_1646 hW (by omega)⟩
    · show (sc.T ^ (3 * cS + 3))⁻¹ ≤ ((sc.T ^ 3) ^ cS)⁻¹
      rw [← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
    · exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ h1 (by omega)).trans hW.2.2.1)
  · refine ⟨min_le_left _ _, (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))),
      (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))),
      inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))⟩
  · intro U' Y' hU' hY'
    let qq : σ ⊕ σ → ℕ := Sum.elim h_mem_hyp_376 (fun α => polyDef_4 α * h ^ 2)
    let matrix_linear_eq_lem_2192 : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := Sum.elim (fun α => sumDef_524 g (S α) (hi α) (s α) P (s α) 0)
      (fun α => sumDef_524 g (S α) (hi α) (s α) P (s α) 1)
    have hq' : ∀ k, NeZero (qq k) := fun k => Sum.rec (motive := fun k => NeZero (qq k)) prop_fld_1192 prop_fld_1924 k
    let CombinatoricsGraphNs80 : ∀ k, w.ArtinGaloisNs814 core_arithmetic_eq_lem_10570.ω (qq k) core_arithmetic_eq_lem_10570.n (matrix_linear_eq_lem_2192 k) (sc.T ^ ch) (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹
        (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ := fun k =>
      Sum.rec (motive := fun k => w.ArtinGaloisNs814 core_arithmetic_eq_lem_10570.ω (qq k) core_arithmetic_eq_lem_10570.n (matrix_linear_eq_lem_2192 k) (sc.T ^ ch) (g.β * sc.T ^ ch)
        (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹) h_step_hyp_43810 h_step_hyp_14152 k
    let MatrixLinearNs192 : ∀ k, towerBound → ZMod (qq k) := fun k => Sum.rec (motive := fun k => towerBound → ZMod (qq k)) U' Y' k
    have h_step_hyp_31472 : ∀ k, MatrixLinearNs1134 (MatrixLinearNs192 k) := fun k => Sum.rec (motive := fun k => MatrixLinearNs1134 (MatrixLinearNs192 k)) hU' hY' k
    let cc : σ ⊕ σ → ℝ≥0 := Sum.elim (fun α => (s α / (g.β * sc.T ^ 3)).toNNReal)
      (fun α => (s α / (g.β * sc.T ^ 3)).toNNReal)
    have h_measurable_hyp_14 : 0 < g.β * sc.T ^ 3 := by positivity
    have hcc : ∀ k, cc k ≤ 1 := by
      intro k
      have : ∀ α, (s α / (g.β * sc.T ^ 3)).toNNReal ≤ 1 := fun α => by
        rw [Real.toNNReal_le_one]; exact (div_le_one h_measurable_hyp_14).2 (h_supp_hyp_2 α)
      cases k <;> exact this _
    have hN : Fintype.card (σ ⊕ σ) ≤ 2 * Fintype.card σ + 1 := by rw [Fintype.card_sum]; omega
    have h_le_hyp_10528 := log_le_lem_1398 (ch := ch) (cS := cS) (N := 2 * Fintype.card σ + 1) hT hβ hW.2.2.2.2.1 (by omega)
      (by push_cast; linarith)
    have key := w.combinatorics_graph_prop_of_card_zmod_lem_4 core_arithmetic_eq_lem_10570 CombinatoricsGraphNs80 (fun k => Sum.rec (motive := fun k => ConvexMeasureNs1910 sc.n (matrix_linear_eq_lem_2192 k))
      (fun α => (hst α 0).1) (fun α => (hst α 1).1) k) MatrixLinearNs192 h_step_hyp_31472 cc hcc hN (by omega) (one_le_pow₀ (by linarith))
      (by positivity) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ h1)) (by positivity)
      (δ := (sc.T ^ (3 * cS + 3))⁻¹ / 2) (by positivity) h_le_hyp_10528.1 le_rfl h_le_hyp_10528.2.1 h_le_hyp_10528.2.2.1 h_le_hyp_10528.2.2.2.1 h_le_hyp_10528.2.2.2.2
    have e1 : (fun k : σ ⊕ σ => k.elim (fun α => sumDef_524 g (S α) (hi α) (s α) P (g.β * core_arithmetic_eq_lem_10570.T) 0)
        (fun α => sumDef_524 g (S α) (hi α) (s α) P (g.β * core_arithmetic_eq_lem_10570.T) 1)) = (fun k m μ => cc k * matrix_linear_eq_lem_2192 k m μ) := by
      funext k m μ
      cases k with
      | inl α => exact (convex_measure_eq_lem_6128 g _ _ _ (hs0 α) h_measurable_hyp_14 0 m μ).symm
      | inr α => exact (convex_measure_eq_lem_6128 g _ _ _ (hs0 α) h_measurable_hyp_14 1 m μ).symm
    have e2 : (fun k : σ ⊕ σ => k.elim (fun α => core_arithmetic_iff_lem_206 (U' α)) (fun α => core_arithmetic_iff_lem_206 (Y' α))) = (fun k => core_arithmetic_iff_lem_206 (MatrixLinearNs192 k)) := by
      funext k; cases k <;> rfl
    have matrix_linear_eq_lem_9940 : (fun k : σ ⊕ σ => k.elim (fun α => (s α / (g.β * core_arithmetic_eq_lem_10570.T)).toNNReal • (CoreArithmeticNs896 α).Y (U' α))
        (fun α => (s α / (g.β * core_arithmetic_eq_lem_10570.T)).toNNReal • (CoreArithmeticNs684 α).Y (Y' α))) = (fun k => cc k • (CombinatoricsGraphNs80 k).Y (MatrixLinearNs192 k)) := by
      funext k
      cases k with
      | inl α =>
        show (s α / (g.β * sc.T ^ 3)).toNNReal • (CoreArithmeticNs896 α).Y (U' α) = (s α / (g.β * sc.T ^ 3)).toNNReal • (h_step_hyp_43810 α).Y (U' α)
        rw [h_step_hyp_11208]
      | inr α =>
        show (s α / (g.β * sc.T ^ 3)).toNNReal • (CoreArithmeticNs684 α).Y (Y' α) = (s α / (g.β * sc.T ^ 3)).toNNReal • (h_step_hyp_14152 α).Y (Y' α)
        rw [h_step_hyp_8632]
    rw [e1, e2, matrix_linear_eq_lem_9940]
    exact key

end AnalyticZeroFree
