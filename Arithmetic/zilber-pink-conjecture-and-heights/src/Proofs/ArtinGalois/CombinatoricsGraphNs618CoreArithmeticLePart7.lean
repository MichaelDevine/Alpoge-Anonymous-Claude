module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct158
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart91
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs988
theorem core_arithmetic_le_lem_356 {B u : ℝ} (hB : 2 ≤ B) (hu : 1 ≤ u) {a b e : ℕ} (ha : a < e) (hb : b < e) :
    u * B ^ a + B ^ b ≤ u * B ^ e := by
  have hB1 : 1 ≤ B := by linarith
  have h1 : B ^ a ≤ B ^ (e - 1) := pow_le_pow_right₀ hB1 (by omega)
  have h2 : B ^ b ≤ B ^ (e - 1) := pow_le_pow_right₀ hB1 (by omega)
  have he : B ^ e = B ^ (e - 1) * B := by rw [← pow_succ]; congr 1; omega
  have h0 : 0 ≤ B ^ (e - 1) := by positivity
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ u), mul_nonneg (sub_nonneg.2 hu) h0,
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ u) h0) (by linarith : (0 : ℝ) ≤ B - 2)]

theorem combinatorics_graph_le_lem_30 {Y β T Γ q : ℝ} {n e cF k m : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T) (h_le_hyp_12266 : 0 ≤ Γ)
    (hΓ : Γ ≤ (β * T) ^ 4) (hk : 4 * k + 30 * cF < e) (hm : 4 * m < e) (hq : Y ^ n * (β * T) ^ e ≤ q) :
    Y ^ n * (β * T ^ 30) ^ cF * Γ ^ k + Γ ^ m ≤ q := by
  have hB : 2 ≤ β * T := by nlinarith
  have hB0 : 0 ≤ β * T := by linarith
  have hu : 1 ≤ Y ^ n := one_le_pow₀ hY
  have h_ne_zero_hyp_1696 : 0 ≤ β * T ^ 30 := mul_nonneg (by linarith) (by positivity)
  have h_mem_hyp_3552 : β * T ^ 30 ≤ (β * T) ^ 30 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by norm_num)) (by positivity)
  have hF : (β * T ^ 30) ^ cF ≤ (β * T) ^ (30 * cF) := by
    rw [pow_mul]; exact pow_le_pow_left₀ h_ne_zero_hyp_1696 h_mem_hyp_3552 cF
  have h_step_hyp_49778 : ∀ i : ℕ, Γ ^ i ≤ (β * T) ^ (4 * i) := fun i => by
    rw [pow_mul]; exact pow_le_pow_left₀ h_le_hyp_12266 hΓ i
  have h1 : Y ^ n * (β * T ^ 30) ^ cF * Γ ^ k ≤ Y ^ n * (β * T) ^ (30 * cF + 4 * k) := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hF (by linarith)) (h_step_hyp_49778 k) (pow_nonneg h_le_hyp_12266 _)
      (mul_nonneg (by linarith) (pow_nonneg hB0 _))
  have h3 := core_arithmetic_le_lem_356 hB hu (a := 30 * cF + 4 * k) (b := 4 * m) (e := e) (by omega) hm
  linarith [h_step_hyp_49778 m]
theorem artin_galois_le_lem_2956 {w : CombinatoricsGraphNs232 L} {c₂ cF : ℕ} {sc₂ : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {T : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c₂ cF sc₂ (coreArithmeticDef_1476 g T) T σ p κ) (hβ : 1 ≤ g.β)
    (h_step_hyp_22266 : K.Γ = coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g T)) :
    2 ≤ artinGaloisDef_310 p ∧ 1 < artinGaloisDef_1158 g T ∧ 100 ≤ T ∧ (coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g T) : ℝ) ≤ (g.β * T) ^ 4 ∧
      1 ≤ coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g T) := by
  have hT : 100 ≤ T := K.prop_fld_1224
  have hB : 100 ≤ g.β * T := by nlinarith
  have hle : (K.Γ : ℝ) ≤ (g.β * T) ^ 4 := K.val_fld_2364
  have IsSumExistsPred28 : (g.β * T) ^ 3 ≤ (K.Γ : ℝ) := K.val_fld_6442
  rw [h_step_hyp_22266] at hle IsSumExistsPred28
  have val_fld_5392 : g.β * T ≤ (g.β * T) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hx : 1 < artinGaloisDef_1158 g T := by unfold artinGaloisDef_1158; linarith
  have val_fld_4718 : (2 : ℝ) ≤ (coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g T) : ℝ) := by linarith
  have h_le_hyp_1966 : 2 ≤ coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g T) := by exact_mod_cast val_fld_4718
  obtain ⟨k, hk⟩ := K.prop_fld_772
  rw [h_step_hyp_22266] at hk
  have hP2 : 2 ≤ artinGaloisDef_310 p := by
    by_contra h
    have h1 := Nat.pow_le_pow_left (show artinGaloisDef_310 p ≤ 1 by omega) k
    rw [one_pow, ← hk] at h1
    omega
  exact ⟨hP2, hx, hT, hle, by omega⟩
theorem artin_galois_prop_lem_2134 {κ : Type} {Ps : Finset (CoreArithmeticNs226 L)} (g : CoreArithmeticNs2422) (T : ℝ) (n : ℕ) (q : κ → ℕ) (p : Ps)
    (α : κ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2 * n + 1) :
    absDef_88 (Ps := Ps) g T n q (artinGaloisDef_1122 p j α) = coreArithmeticDef_1414 (artinGaloisDef_310 p.1) (artinGaloisDef_1158 g T) n (q α) j := by
  have h0 : j ≠ 0 := by omega
  simp only [artinGaloisDef_1122, if_neg h0, absDef_88, Sum.elim_inr]
  rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel h1]

theorem artin_galois_prop_lem_176 {κ : Type} {Ps : Finset (CoreArithmeticNs226 L)} (g : CoreArithmeticNs2422) (T : ℝ) (n : ℕ) (q : κ → ℕ) (p : Ps)
    (α : κ) : absDef_88 (Ps := Ps) g T n q (artinGaloisDef_1122 p 0 α) = q α := by
  simp only [artinGaloisDef_1122, ↓reduceIte, absDef_88, Sum.elim_inl]

theorem artin_galois_prop_lem_1000 {κ : Type} {Ps : Finset (CoreArithmeticNs226 L)} (g : CoreArithmeticNs2422) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n : ℕ)
    (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (p : Ps) (α : κ) {j : ℕ} (h2 : j ≤ 2 * n + 1) (τ' : L ≃ₐ[ℚ] L) :
    absDef_386 (Ps := Ps) g σ n iA artinGaloisDef_970 S (artinGaloisDef_1122 p j α, τ') =
      (IsConvexMeasureLePred18 g σ n (iA α) (artinGaloisDef_970 α) (logDef_60 g (iA α) (artinGaloisDef_310 p.1)) (S α) j τ').convex_measure_eq_lem_2594 := by
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · simp only [artinGaloisDef_1122, ↓reduceIte, absDef_386]
    rw [artin_galois_eq_lem_8754]
  · simp only [artinGaloisDef_1122, if_neg (show j ≠ 0 by omega), absDef_386, if_neg hσ]
    rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel h1]

def artinGaloisDef_1364 (g : CoreArithmeticNs2422) (T : ℝ) (A : WittSubspaceNs8 g) : WittSubspaceNs8 (coreArithmeticDef_1476 g T) where
  φ := A.φ
  f := fun i => if i < g.K then A.f i else 0
  prop_fld_1072 := A.prop_fld_1072
  φ_one := fun i h => A.φ_one i (by split_ifs at h <;> omega)

theorem log_eq_lem_60 (g : CoreArithmeticNs2422) (T : ℝ) (A : WittSubspaceNs8 g) : (artinGaloisDef_1364 g T A).convex_measure_eq_lem_2594 = A.convex_measure_eq_lem_2594 := by
  funext m μ
  have hK : (coreArithmeticDef_1476 g T).K = g.K + ⌈Real.log T / g.η⌉₊ := rfl
  show ∑ i ∈ Finset.range (coreArithmeticDef_1476 g T).K,
      (if m < (if i < g.K then A.f i else 0) then A.φ i * (g.absDef_114 i).indicator 1 μ else 0) =
    ∑ i ∈ Finset.range g.K, (if m < A.f i then A.φ i * (g.absDef_114 i).indicator 1 μ else 0)
  rw [hK, Finset.sum_range_add]
  have h0 : ∑ x ∈ Finset.range ⌈Real.log T / g.η⌉₊,
      (if m < (if g.K + x < g.K then A.f (g.K + x) else 0) then A.φ (g.K + x) * (g.absDef_114 (g.K + x)).indicator 1 μ
        else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi)]

theorem artin_galois_prop_lem_72 (g : CoreArithmeticNs2422) (T : ℝ) {A B : WittSubspaceNs8 g} {lo hi : ℝ} (h : IsArtinGaloisNePred A B lo hi) :
    IsArtinGaloisNePred (artinGaloisDef_1364 g T A) (artinGaloisDef_1364 g T B) lo hi := by
  intro i
  obtain ⟨h1, h2, h3, h4⟩ := h i
  by_cases hi : i < g.K
  · simp only [artinGaloisDef_1364, if_pos hi]
    exact ⟨h1, h2, h3, h4⟩
  · simp only [artinGaloisDef_1364, if_neg hi]
    exact ⟨h1, le_rfl, by omega, fun h => absurd rfl h⟩

theorem artin_galois_prop_lem_716 {κ : Type} {Ps : Finset (CoreArithmeticNs226 L)} (g : CoreArithmeticNs2422) (T : ℝ) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1)
    (n : ℕ) (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (p : Ps) (α : κ) {j₁ j₂ : ℕ} (h₁ : j₁ ≤ 2 * n + 1)
    (h₂ : j₂ ≤ 2 * n + 1) (τ : L ≃ₐ[ℚ] L) (lo hi : ℝ)
    (hoff : ∀ τ', τ' ≠ τ → IsConvexMeasureLePred18 g σ n (iA α) (artinGaloisDef_970 α) (logDef_60 g (iA α) (artinGaloisDef_310 p.1)) (S α) j₂ τ' =
      IsConvexMeasureLePred18 g σ n (iA α) (artinGaloisDef_970 α) (logDef_60 g (iA α) (artinGaloisDef_310 p.1)) (S α) j₁ τ')
    (matrix_linear_mem_of_ideal_lem_42 : IsArtinGaloisNePred (IsConvexMeasureLePred18 g σ n (iA α) (artinGaloisDef_970 α) (logDef_60 g (iA α) (artinGaloisDef_310 p.1)) (S α) j₁ τ)
      (IsConvexMeasureLePred18 g σ n (iA α) (artinGaloisDef_970 α) (logDef_60 g (iA α) (artinGaloisDef_310 p.1)) (S α) j₂ τ) lo hi) :
    IsArtinGaloisEqPred1026 (g := coreArithmeticDef_1476 g T) (absDef_386 (Ps := Ps) g σ n iA artinGaloisDef_970 S) (artinGaloisDef_1122 p j₁ α) (artinGaloisDef_1122 p j₂ α) τ
      lo hi := by
  refine ⟨fun τ' => artinGaloisDef_1364 g T (IsConvexMeasureLePred18 g σ n (iA α) (artinGaloisDef_970 α) (logDef_60 g (iA α) (artinGaloisDef_310 p.1)) (S α) j₁ τ'),
    fun τ' => artinGaloisDef_1364 g T (IsConvexMeasureLePred18 g σ n (iA α) (artinGaloisDef_970 α) (logDef_60 g (iA α) (artinGaloisDef_310 p.1)) (S α) j₂ τ'),
    fun τ' => ?_, fun τ' => ?_, fun τ' h => ?_, fun i => rfl, artin_galois_prop_lem_72 g T matrix_linear_mem_of_ideal_lem_42⟩
  · rw [artin_galois_prop_lem_1000 g hσ n iA artinGaloisDef_970 S p α h₁, log_eq_lem_60]
  · rw [artin_galois_prop_lem_1000 g hσ n iA artinGaloisDef_970 S p α h₂, log_eq_lem_60]
  · simp only [hoff τ' h]

theorem artin_galois_le_lem_156 {P : ℕ} {x Y β T : ℝ} {n c cF qα j : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T)
    (hG : (coreArithmeticDef_870 P x : ℝ) ≤ (β * T) ^ 4) (val_fld_2938 : 1 ≤ coreArithmeticDef_870 P x) (hn : 1 ≤ n) (hc : 30 * cF + 60 ≤ c)
    (hj : j ≤ 2 * n + 1) (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ (qα : ℝ)) :
    Y ^ n * (β * T ^ 30) ^ cF * (coreArithmeticDef_870 P x : ℝ) ^ 4 ≤ (coreArithmeticDef_1414 P x n qα j : ℝ) := by
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ coreArithmeticDef_870 P x := Nat.cast_nonneg _
  have h_lt_hyp_2122 : (0 : ℝ) < coreArithmeticDef_870 P x := by exact_mod_cast val_fld_2938
  have core_arithmetic_mem_lem_832 : 60 * n ≤ c * n := Nat.mul_le_mul_right n (by omega)
  have he : c * (n + 1) = c * n + c := by ring
  have hnum := combinatorics_graph_le_lem_30 (cF := cF) (e := c * (n + 1)) (k := 4 + j) (m := n + 3 + j) hY hβ hT h_ne_zero_hyp_1506 hG (by omega) (by omega) hq
  have hb := (core_arithmetic_le_lem_444 P x n qα j).2
  have hs : (coreArithmeticDef_696 P x n : ℝ) = (coreArithmeticDef_870 P x : ℝ) ^ (n + 3) := by rw [coreArithmeticDef_696, Nat.cast_pow]
  rw [hs] at hb
  have e1 : Y ^ n * (β * T ^ 30) ^ cF * (coreArithmeticDef_870 P x : ℝ) ^ 4 * (coreArithmeticDef_870 P x : ℝ) ^ j =
      Y ^ n * (β * T ^ 30) ^ cF * (coreArithmeticDef_870 P x : ℝ) ^ (4 + j) := by ring
  have e2 : (coreArithmeticDef_870 P x : ℝ) ^ (n + 3) * (coreArithmeticDef_870 P x : ℝ) ^ j = (coreArithmeticDef_870 P x : ℝ) ^ (n + 3 + j) := by ring
  rw [e2] at hb
  refine le_of_mul_le_mul_right ?_ (pow_pos h_lt_hyp_2122 j)
  rw [e1]
  linarith

theorem artin_galois_le_lem_774 {P : ℕ} {x Y β T : ℝ} {n c cF qα : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T)
    (hG : (coreArithmeticDef_870 P x : ℝ) ≤ (β * T) ^ 4) (val_fld_2938 : 1 ≤ coreArithmeticDef_870 P x) (hn : 1 ≤ n) (hc : 30 * cF + 60 ≤ c)
    (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ (qα : ℝ)) :
    Y ^ n * (β * T ^ 30) ^ cF < ((qα / (coreArithmeticDef_696 P x n * coreArithmeticDef_870 P x ^ n) : ℕ) : ℝ) ∧
      coreArithmeticDef_696 P x n * coreArithmeticDef_870 P x ^ (2 * n + 1) ≤ qα := by
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ coreArithmeticDef_870 P x := Nat.cast_nonneg _
  have h_lt_hyp_2122 : (0 : ℝ) < coreArithmeticDef_870 P x := by exact_mod_cast val_fld_2938
  have core_arithmetic_mem_lem_832 : 60 * n ≤ c * n := Nat.mul_le_mul_right n (by omega)
  have he : c * (n + 1) = c * n + c := by ring
  have hD : ((coreArithmeticDef_696 P x n * coreArithmeticDef_870 P x ^ n : ℕ) : ℝ) = (coreArithmeticDef_870 P x : ℝ) ^ (2 * n + 3) := by
    rw [coreArithmeticDef_696]; push_cast; ring
  have h_lt_hyp_780 : 0 < coreArithmeticDef_696 P x n * coreArithmeticDef_870 P x ^ n := by
    unfold coreArithmeticDef_696; positivity
  have hlt := Nat.lt_mul_div_succ qα h_lt_hyp_780
  have hlt' : (qα : ℝ) < ((coreArithmeticDef_696 P x n * coreArithmeticDef_870 P x ^ n : ℕ) : ℝ) *
      (((qα / (coreArithmeticDef_696 P x n * coreArithmeticDef_870 P x ^ n) : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
  rw [hD] at hlt'
  have hnum := combinatorics_graph_le_lem_30 (cF := cF) (e := c * (n + 1)) (k := 2 * n + 3) (m := 2 * n + 3) hY hβ hT h_ne_zero_hyp_1506 hG (by omega) (by omega) hq
  have prop_fld_1538 : 0 ≤ Y ^ n * (β * T ^ 30) ^ cF :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (mul_nonneg (by linarith) (by positivity)) _)
  have h_eq_hyp_2620 : 0 < (coreArithmeticDef_870 P x : ℝ) ^ (2 * n + 3) := pow_pos h_lt_hyp_2122 _
  refine ⟨lt_of_mul_lt_mul_right (a := (coreArithmeticDef_870 P x : ℝ) ^ (2 * n + 3)) ?_ h_eq_hyp_2620.le, ?_⟩
  · nlinarith
  · have h_card_le_hyp_78 := combinatorics_graph_le_lem_30 (cF := cF) (e := c * (n + 1)) (k := 0) (m := 3 * n + 4) hY hβ hT h_ne_zero_hyp_1506 hG (by omega) (by omega) hq
    have hr : ((coreArithmeticDef_696 P x n * coreArithmeticDef_870 P x ^ (2 * n + 1) : ℕ) : ℝ) ≤ (qα : ℝ) := by
      rw [coreArithmeticDef_696]; push_cast
      have matrix_linear_eq_lem_9940 : (coreArithmeticDef_870 P x : ℝ) ^ (n + 3) * (coreArithmeticDef_870 P x : ℝ) ^ (2 * n + 1) =
          (coreArithmeticDef_870 P x : ℝ) ^ (3 * n + 4) := by ring
      rw [matrix_linear_eq_lem_9940]; simp only [pow_zero, mul_one] at h_card_le_hyp_78; linarith
    exact_mod_cast hr

end ArtinGaloisNs988

theorem artin_galois_le_lem_2542 : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ),
      ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s →
    ∀ U : ArtinGaloisStruct158 w c c₂ cF sc g σ iA artinGaloisDef_970 S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ (α : κ) (j : Fin (2 * sc.n + 1)), (U.ctx p hp).SchemesCurvesNs40 (absDef_88 (Ps := Ps) g sc.T sc.n q (Sum.inr (⟨p, hp⟩, α, j))) := by
  intro c₂ cF
  refine ⟨30 * cF + 60, ?_⟩
  intro c hc w sc g σ κ _ _ iA artinGaloisDef_970 S q _ J Θ _ _ _ X V Ps s hC U p hp α j
  have hj := j.isLt
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ (by linarith [sc.artin_galois_le_lem_1846] : (1 : ℝ) ≤ sc.T)).trans hC.exp_eventually_lem_18.1.2.2.2.1
  obtain ⟨hP2, hx, hT, h_le_hyp_14222, val_fld_2938⟩ := ArtinGaloisNs988.artin_galois_le_lem_2956 (U.ctx p hp) h_le_hyp_2972 (U.prop_fld_1346 p hp)
  have hY : (1 : ℝ) ≤ sc.Y := by linarith [sc.combinatorics_graph_le_lem_1878]
  have hN : absDef_88 (Ps := Ps) g sc.T sc.n q (Sum.inr (⟨p, hp⟩, α, j)) =
      coreArithmeticDef_1414 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n (q α) (j.1 + 1) := rfl
  obtain ⟨coeff_ne_zero_of_val_lem, -, diff_on_diff_exists_lem_8⟩ := (U.prop_fld_76 p hp).2 (Sum.inr (⟨p, hp⟩, α, j))
  obtain ⟨-, core_arithmetic_le_lem_1142, h_mem_hyp_2608, val_fld_2864, -⟩ := (U.ctx p hp).val_fld_6466
  obtain ⟨⟨-, hn2, -, h_mem_hyp_2592, val_fld_6406⟩, -⟩ := U.inner
  refine ⟨coeff_ne_zero_of_val_lem, ?_, ?_, diff_on_diff_exists_lem_8⟩
  · rw [U.prop_fld_1346 p hp, hN]
    unfold coreArithmeticDef_1414 coreArithmeticDef_696
    exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
  · rw [core_arithmetic_le_lem_1142, h_mem_hyp_2608, val_fld_2864, hn2, h_mem_hyp_2592, val_fld_6406, U.prop_fld_1346 p hp, hN, Real.rpow_natCast]
    exact ArtinGaloisNs988.artin_galois_le_lem_156 hY h_le_hyp_2972 hT h_le_hyp_14222 val_fld_2938 sc.core_arithmetic_le_lem_838 hc (by omega) (hC.side α)

theorem artin_galois_le_lem_2582 : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ),
      ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s →
    ∀ U : ArtinGaloisStruct158 w c c₂ cF sc g σ iA artinGaloisDef_970 S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ (α : κ) (j : ℕ), j ≤ 2 * sc.n →
        absDef_88 (Ps := Ps) g sc.T sc.n q (artinGaloisDef_1122 ⟨p, hp⟩ (j + 1) α) * (U.ctx p hp).Γ ≤ absDef_88 (Ps := Ps) g sc.T sc.n q (artinGaloisDef_1122 ⟨p, hp⟩ j α) := by
  intro c₂ cF
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA artinGaloisDef_970 S q _ J Θ _ _ _ X V Ps s hC U p hp α j hj
  have hA : absDef_88 (Ps := Ps) g sc.T sc.n q (artinGaloisDef_1122 ⟨p, hp⟩ (j + 1) α) =
      coreArithmeticDef_1414 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n (q α) (j + 1) :=
    ArtinGaloisNs988.artin_galois_prop_lem_2134 g sc.T sc.n q ⟨p, hp⟩ α (by omega) (by omega)
  rw [U.prop_fld_1346 p hp, hA]
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · rw [ArtinGaloisNs988.artin_galois_prop_lem_176]
    have h := (core_arithmetic_le_lem_444 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n (q α) (0 + 1)).1
    simpa using h
  · have hB : absDef_88 (Ps := Ps) g sc.T sc.n q (artinGaloisDef_1122 ⟨p, hp⟩ j α) =
        coreArithmeticDef_1414 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n (q α) j :=
      ArtinGaloisNs988.artin_galois_prop_lem_2134 g sc.T sc.n q ⟨p, hp⟩ α h1 (by omega)
    rw [hB]
    exact core_arithmetic_le_lem_798 _ _ _ _ _

theorem artin_galois_le_lem_3356 : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ),
      ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s →
    ∀ U : ArtinGaloisStruct158 w c c₂ cF sc g σ iA artinGaloisDef_970 S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ α : κ,
        let s₀ := coreArithmeticDef_696 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n
        let ω := IsCoreArithmeticLePred362 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n
        let MatrixLinearNs1202 := absDef_88 (Ps := Ps) g sc.T sc.n q (artinGaloisDef_1122 ⟨p, hp⟩ sc.n α)
        let Nf := absDef_88 (Ps := Ps) g sc.T sc.n q (artinGaloisDef_1122 ⟨p, hp⟩ (2 * sc.n + 1) α)
        artinGaloisDef_310 p ∣ s₀ ∧ s₀ ∣ ω ∧ s₀ ∣ MatrixLinearNs1202 ∧ s₀ ∣ Nf ∧ (U.ctx p hp).IsLogCardNeZeroPred2 MatrixLinearNs1202 ∧ (U.ctx p hp).IsLogCardNeZeroPred2 Nf ∧
          (U.ctx p hp).IsLogCardNeZeroPred2 (MatrixLinearNs1202 / s₀) ∧ MatrixLinearNs1202 / s₀ * (U.ctx p hp).Γ ≤ 2 * Nf ∧ Nf * (U.ctx p hp).Γ ≤ MatrixLinearNs1202 := by
  intro c₂ cF
  refine ⟨30 * cF + 60, ?_⟩
  intro c hc w sc g σ κ _ _ iA artinGaloisDef_970 S q _ J Θ _ _ _ X V Ps s hC U p hp α
  dsimp only
  have hn1 := sc.core_arithmetic_le_lem_838
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ (by linarith [sc.artin_galois_le_lem_1846] : (1 : ℝ) ≤ sc.T)).trans hC.exp_eventually_lem_18.1.2.2.2.1
  obtain ⟨hP2, hx, hT, h_le_hyp_14222, val_fld_2938⟩ := ArtinGaloisNs988.artin_galois_le_lem_2956 (U.ctx p hp) h_le_hyp_2972 (U.prop_fld_1346 p hp)
  have hY : (1 : ℝ) ≤ sc.Y := by linarith [sc.combinatorics_graph_le_lem_1878]
  have h_lt_hyp_628 : absDef_88 (Ps := Ps) g sc.T sc.n q (artinGaloisDef_1122 ⟨p, hp⟩ sc.n α) =
      coreArithmeticDef_1414 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n (q α) sc.n :=
    ArtinGaloisNs988.artin_galois_prop_lem_2134 g sc.T sc.n q ⟨p, hp⟩ α hn1 (by omega)
  have h_step_hyp_60142 : absDef_88 (Ps := Ps) g sc.T sc.n q (artinGaloisDef_1122 ⟨p, hp⟩ (2 * sc.n + 1) α) =
      coreArithmeticDef_1414 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n (q α) (2 * sc.n + 1) :=
    ArtinGaloisNs988.artin_galois_prop_lem_2134 g sc.T sc.n q ⟨p, hp⟩ α (by omega) le_rfl
  have hSp := (U.prop_fld_76 p hp).2 (artinGaloisDef_1122 ⟨p, hp⟩ sc.n α)
  have h_finite_hyp_88 := (U.prop_fld_76 p hp).2 (artinGaloisDef_1122 ⟨p, hp⟩ (2 * sc.n + 1) α)
  rw [h_lt_hyp_628] at hSp
  rw [h_step_hyp_60142] at h_finite_hyp_88
  rw [h_lt_hyp_628, h_step_hyp_60142, U.prop_fld_1346 p hp]
  obtain ⟨h_sum_le_hyp_20, -, h_mvpoly_poly_hyp_58⟩ := core_arithmetic_dvd_lem_68 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n (q α) sc.n
  have h_eq_hyp_4166 := (core_arithmetic_dvd_lem_68 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n (q α) (2 * sc.n + 1)).1
  have h_lt_hyp_2122 : 0 < coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) := by omega
  have h_lt_hyp_956 : 0 < coreArithmeticDef_696 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n := by unfold coreArithmeticDef_696; exact pow_pos h_lt_hyp_2122 _
  have log_height_le_lem_26 : coreArithmeticDef_1414 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n (q α) sc.n / coreArithmeticDef_696 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n =
      q α / (coreArithmeticDef_696 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n * coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) ^ sc.n) := by
    unfold coreArithmeticDef_1414; exact Nat.mul_div_cancel_left _ h_lt_hyp_956
  obtain ⟨h_eq_hyp_6070, val_fld_5152⟩ := ArtinGaloisNs988.artin_galois_le_lem_774 hY h_le_hyp_2972 hT h_le_hyp_14222 val_fld_2938 hn1 hc (hC.side α)
  have prop_fld_1538 : 0 ≤ sc.Y ^ sc.n * (g.β * sc.T ^ 30) ^ cF :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (mul_nonneg (by linarith) (by positivity)) _)
  obtain ⟨-, core_arithmetic_le_lem_1142, h_mem_hyp_2608, val_fld_2864, -⟩ := (U.ctx p hp).val_fld_6466
  obtain ⟨⟨-, hn2, -, h_mem_hyp_2592, val_fld_6406⟩, -⟩ := U.inner
  refine ⟨(core_arithmetic_le_lem_6390 hP2 hx).2.2.trans h_mvpoly_poly_hyp_58, (core_arithmetic_dvd_lem_68 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n 0 0).2.1, h_sum_le_hyp_20, h_eq_hyp_4166,
    hSp, h_finite_hyp_88, ?_, ?_, ?_⟩
  · rw [log_height_le_lem_26]
    have ha0 := lt_of_le_of_lt prop_fld_1538 h_eq_hyp_6070
    refine ⟨Nat.cast_ne_zero.mp ha0.ne', ?_, ?_⟩
    · rw [core_arithmetic_le_lem_1142, h_mem_hyp_2608, val_fld_2864, hn2, h_mem_hyp_2592, val_fld_6406, Real.rpow_natCast]
      exact h_eq_hyp_6070.le
    · have hle : ((q α / (coreArithmeticDef_696 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n * coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) ^ sc.n) : ℕ) : ℝ) ≤
          (coreArithmeticDef_1414 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n (q α) sc.n : ℝ) := by
        exact_mod_cast (by unfold coreArithmeticDef_1414; exact Nat.le_mul_of_pos_left _ h_lt_hyp_956)
      exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log ha0 hle) (Nat.cast_nonneg _)) hSp.2.2
  · rw [log_height_le_lem_26]
    have hb1 : 0 < q α / (coreArithmeticDef_696 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n * coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) ^ (2 * sc.n + 1)) :=
      Nat.div_pos val_fld_5152 (Nat.mul_pos h_lt_hyp_956 (pow_pos h_lt_hyp_2122 _))
    have hab : q α / (coreArithmeticDef_696 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n * coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) ^ sc.n) /
        coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) ^ (sc.n + 1) =
        q α / (coreArithmeticDef_696 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n * coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) ^ (2 * sc.n + 1)) := by
      rw [Nat.div_div_eq_div_mul]; congr 1; ring
    have hlt := Nat.lt_mul_div_succ
      (q α / (coreArithmeticDef_696 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n * coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) ^ sc.n))
      (pow_pos h_lt_hyp_2122 (sc.n + 1))
    rw [hab] at hlt
    calc q α / (coreArithmeticDef_696 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n * coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) ^ sc.n) *
          coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T)
        ≤ coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) ^ (sc.n + 1) *
          (q α / (coreArithmeticDef_696 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n * coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) ^ (2 * sc.n + 1)) + 1) *
          coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) := Nat.mul_le_mul_right _ hlt.le
      _ = coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) ^ (sc.n + 2) *
          (q α / (coreArithmeticDef_696 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n * coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) ^ (2 * sc.n + 1)) + 1) := by
        ring
      _ ≤ coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) ^ (sc.n + 3) *
          (2 * (q α / (coreArithmeticDef_696 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n * coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) ^ (2 * sc.n + 1)))) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right h_lt_hyp_2122 (by omega)) (by omega)
      _ = 2 * coreArithmeticDef_1414 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n (q α) (2 * sc.n + 1) := by
        simp only [coreArithmeticDef_1414, coreArithmeticDef_696]; ring
  · calc coreArithmeticDef_1414 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n (q α) (2 * sc.n + 1) * coreArithmeticDef_870 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T)
        ≤ coreArithmeticDef_1414 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n (q α) (2 * sc.n) := core_arithmetic_le_lem_798 _ _ _ _ _
      _ ≤ coreArithmeticDef_1414 (artinGaloisDef_310 p) (artinGaloisDef_1158 g sc.T) sc.n (q α) sc.n := by
        unfold coreArithmeticDef_1414
        exact Nat.mul_le_mul_left _ (Nat.div_le_div_left
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_lt_hyp_2122 (by omega)))
          (Nat.mul_pos h_lt_hyp_956 (pow_pos h_lt_hyp_2122 _)))

theorem artin_galois_le_lem_2462 : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ),
      ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s →
    ∀ U : ArtinGaloisStruct158 w c c₂ cF sc g σ iA artinGaloisDef_970 S q J X V Ps, ∀ p (hp : p ∈ Ps),
      σ ≠ 1 → ∀ α : κ,
        (∀ j < sc.n, IsArtinGaloisEqPred1026 (g := coreArithmeticDef_1476 g sc.T) (absDef_386 g σ sc.n iA artinGaloisDef_970 S)
          (artinGaloisDef_1122 ⟨p, hp⟩ j α) (artinGaloisDef_1122 ⟨p, hp⟩ (j + 1) α) σ g.β (expDef_36 g (logDef_60 g (iA α) (artinGaloisDef_310 p)))) ∧
        IsArtinGaloisEqPred1026 (g := coreArithmeticDef_1476 g sc.T) (absDef_386 g σ sc.n iA artinGaloisDef_970 S)
          (artinGaloisDef_1122 ⟨p, hp⟩ sc.n α) (artinGaloisDef_1122 ⟨p, hp⟩ (sc.n + 1) α) 1 (expDef_36 g (iA α)) (expDef_36 g (artinGaloisDef_970 α)) ∧
        ∀ r < sc.n, IsArtinGaloisEqPred1026 (g := coreArithmeticDef_1476 g sc.T) (absDef_386 g σ sc.n iA artinGaloisDef_970 S)
          (artinGaloisDef_1122 ⟨p, hp⟩ (sc.n + 1 + r) α) (artinGaloisDef_1122 ⟨p, hp⟩ (sc.n + 2 + r) α) σ
          (expDef_36 g (logDef_60 g (iA α) (artinGaloisDef_310 p))) (expDef_36 g (iA α)) := by
  intro c₂ cF
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA artinGaloisDef_970 S q _ J Θ _ _ _ X V Ps s hC U p hp hσ α
  have hS := hC.depth α
  have hS0 := hC.below α
  refine ⟨fun j hj => ?_, ?_, fun r hr => ?_⟩
  · obtain ⟨h1, h2⟩ := artin_galois_ne_lem_12 g hσ sc.n (iA α) (artinGaloisDef_970 α) (logDef_60 g (iA α) (artinGaloisDef_310 p)) (S α) hj
    exact ArtinGaloisNs988.artin_galois_prop_lem_716 g sc.T hσ sc.n iA artinGaloisDef_970 S ⟨p, hp⟩ α (by omega) (by omega) σ _ _ h1 h2
  · obtain ⟨h1, h2⟩ := artin_galois_ne_lem_20 g hσ sc.n (iA α) (artinGaloisDef_970 α) (logDef_60 g (iA α) (artinGaloisDef_310 p)) (S α) hS
    exact ArtinGaloisNs988.artin_galois_prop_lem_716 g sc.T hσ sc.n iA artinGaloisDef_970 S ⟨p, hp⟩ α (by omega) (by omega) 1 _ _ h1 h2
  · obtain ⟨h1, h2⟩ := artin_galois_ne_lem_62 g hσ sc.n (iA α) (artinGaloisDef_970 α) (logDef_60 g (iA α) (artinGaloisDef_310 p)) (S α) hS0 hr
    exact ArtinGaloisNs988.artin_galois_prop_lem_716 g sc.T hσ sc.n iA artinGaloisDef_970 S ⟨p, hp⟩ α (by omega) (by omega) σ _ _ h1 h2

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

