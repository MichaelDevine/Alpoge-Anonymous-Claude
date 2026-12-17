module
public import Proofs.Prime.PrimeNnrealLe

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833.Field.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem swap (s w : OnePoint K) (ε : ℝ≥0) {g o₁ o₂ β β' : ℝ} {z₀ n' y y' : M.F} {ζ ω : aux_sym_3096 p M}
    (h_step_19063 : aux_sym_6440.aux_sym_9799 z₀ n') (hk : aux_sym_6440.AuxNs5301 z₀ n' y)
    (h_step_9445 : ε * aux_sym_2804 y ^ 2 - g ≤ AuxNs4528.aux_sym_281 s (z₀ ⊞₂ ε • y) ζ - AuxNs4528.aux_sym_281 s z₀ ζ)
    (hζ : aux_sym_2804 ζ ^ 2 ≤ aux_sym_2804 y ^ 2 + o₁) (hω : ω.AuxNs1207) (hβ : β ≤ AuxNs4528.aux_sym_281 s z₀ ω - ω.aux_sym_92)
    (h_step_23817 : dist (ω.aux_sym_347 w) y' ≤ o₂) (hβ' : -β' ≤ aux_sym_6129 y' n') :
    ε * aux_sym_6129 ζ ω ≤ ε * aux_sym_6129 y' y + β' - β + o₂ * (aux_sym_2804 z₀ + ε * aux_sym_2804 y) +
      aux_sym_2804 ω * √(ε ^ 2 * o₁ + 2 * ε * g) := by
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : M.F, z₁ = z₀ ⊞₂ ε • y := ⟨_, rfl⟩
  rw [← hz₁] at h_step_9445
  have hε : (0 : ℝ) ≤ ε := ε.2
  have hdist : dist z₀ z₁ = ε * aux_sym_2804 y := by rw [hz₁, dist_eq_lem_127, aux_eq_lem_14871]
  have h_step_45986 := AuxNs4528.dist_le_lem_173 (ξ := ε • ζ) (η := ω) (s := s) (z := z₀) (z' := z₁)
  rw [AuxNs4528.eq_of_nnreal_lem_86, AuxNs4528.eq_of_nnreal_lem_86, aux_eq_lem_14871, aux_sym_1725, hdist] at h_step_45986
  have hsq : (ε * aux_sym_2804 y) ^ 2 + (ε * aux_sym_2804 ζ) ^ 2 - 2 * (ε * AuxNs4528.aux_sym_281 s z₁ ζ - ε * AuxNs4528.aux_sym_281 s z₀ ζ) ≤
      ε ^ 2 * o₁ + 2 * ε * g := by
    have h1 := mul_le_mul_of_nonneg_left hζ (sq_nonneg (ε : ℝ))
    have h2 := mul_le_mul_of_nonneg_left h_step_9445 hε
    nlinarith
  have aux_sym_5102 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq) (aux_sym_6881 ω)
  have aux_sym_10268 := aux_le_lem_9159 p s w z₁ hω
  have ho₂ : 0 ≤ o₂ := dist_nonneg.trans h_step_23817
  have hfy : aux_sym_6129 (ω.aux_sym_347 w) z₁ - aux_sym_6129 y' z₁ ≤ aux_sym_2804 z₁ * o₂ := by
    have h := dist_le_lem_5 z₁ (ω.aux_sym_347 w) y'
    rw [aux_sym_876 z₁, aux_sym_876 z₁] at h
    exact h.trans (mul_le_mul_of_nonneg_left h_step_23817 (aux_sym_6881 _))
  have hnz : aux_sym_2804 z₁ ≤ aux_sym_2804 z₀ + ε * aux_sym_2804 y := by
    have hs := aux_eq_lem_15214 z₀ (ε • y)
    have hcs := (abs_le.mp (aux_le_lem_2748 z₀ (ε • y))).2
    rw [← hz₁] at hs
    rw [aux_eq_lem_14871] at hs hcs
    nlinarith [aux_sym_6881 z₀, aux_sym_6881 y, aux_sym_6881 z₁, mul_nonneg hε (aux_sym_6881 y)]
  have hfo : aux_sym_2804 z₁ * o₂ ≤ o₂ * (aux_sym_2804 z₀ + ε * aux_sym_2804 y) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hnz ho₂
  have aux_sym_8526 : z₁ ⊞₂ n' = ε • y := by
    rw [hz₁, aux_sym_7494 z₀, aux_sym_6440.aux_sym_9799.aux_eq_lem_8972 h_step_19063 (aux_sym_6440.aux_sym_9799.aux_sym_5039 h_step_19063 hk ε)]
  have aux_sym_903 := aux_lem_27896 y' z₁ n'
  rw [aux_sym_8526, eq_of_nnreal_lem_359] at aux_sym_903
  have hc : √(ε ^ 2 * o₁ + 2 * ε * g) * aux_sym_2804 ω = aux_sym_2804 ω * √(ε ^ 2 * o₁ + 2 * ε * g) := mul_comm _ _
  linarith

end aux_sym_9833.Field.AuxNs6869
