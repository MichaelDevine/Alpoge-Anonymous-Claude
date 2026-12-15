import Mathlib
import Proofs.PolynomialRings.BProd94

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.B.CombinatoricsGraphNs600

open scoped NNReal ENNReal Topology
open Filter TensorLiouvilleNs66.B

noncomputable section

theorem coeff_norm_ne_lem {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) : wt ρ α ≠ ⊤ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

theorem core_arithmetic_ne_zero_lem_762 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (hρ : IsPolynomialRingsLtPred8 ρ) (α : σ →₀ ℕ) :
    wt ρ α ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ENNReal.coe_ne_zero.mpr (hρ i).ne')

theorem mvpoly_poly_eq_zero_lem_176 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) : wt ρ 0 = 1 := by
  simp [wt]

theorem polynomial_rings_eq_lem_3104 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (a b : σ →₀ ℕ) :
    wt ρ (a + b) = wt ρ a * wt ρ b := by
  simp [wt, pow_add, Finset.prod_mul_distrib]

theorem combinatorics_graph_le_lem_994 {σ : Type} [Fintype σ] (ρ ρ' : σ → ℝ≥0) (h : ∀ i, ρ i ≤ ρ' i) (α : σ →₀ ℕ) :
    wt ρ α ≤ wt ρ' α :=
  Finset.prod_le_prod' fun i _ => pow_le_pow_left' (ENNReal.coe_le_coe.mpr (h i)) _

theorem norm_sum_le_lem_134 {ι : Type} (g : ι → ℂ) :
    (‖∑' i, g i‖₊ : ℝ≥0∞) ≤ ∑' i, (‖g i‖₊ : ℝ≥0∞) := by
  by_cases h : Summable (fun i => ‖g i‖₊)
  · rw [← ENNReal.coe_tsum h]
    exact ENNReal.coe_le_coe.mpr (nnnorm_tsum_le h)
  · have h2 : ∑' i, (‖g i‖₊ : ℝ≥0∞) = ⊤ := by
      by_contra h'
      exact h (ENNReal.tsum_coe_ne_top_iff_summable.mp h')
    rw [h2]
    exact le_top

theorem sum_mem_lem_1162 {A : Type} [AddCommMonoid A] [Finset.HasAntidiagonal A] (F G : A → ℝ≥0∞) :
    (∑' a, F a) * (∑' b, G b) = ∑' n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, F p.1 * G p.2 := by
  calc (∑' a, F a) * (∑' b, G b) = ∑' a, ∑' b, F a * G b := by
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun a => ENNReal.tsum_mul_left.symm
    _ = ∑' p : A × A, F p.1 * G p.2 := (ENNReal.tsum_prod (f := fun a b => F a * G b)).symm
    _ = ∑' x : (Σ n : A, Finset.HasAntidiagonal.antidiagonal n), F (x.2 : A × A).1 * G (x.2 : A × A).2 :=
        (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
          (fun p : A × A => F p.1 * G p.2)).symm
    _ = ∑' n, ∑' p : Finset.HasAntidiagonal.antidiagonal n, F (p : A × A).1 * G (p : A × A).2 :=
        ENNReal.tsum_sigma'
          (fun x : (Σ n : A, Finset.HasAntidiagonal.antidiagonal n) => F (x.2 : A × A).1 * G (x.2 : A × A).2)
    _ = _ := tsum_congr fun n =>
        Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal n) (fun p : A × A => F p.1 * G p.2)

theorem coeff_eq_lem_892 : TensorLiouvilleNs66.B.NormStruct24 := by
  intro σ _ ρ f g c
  refine ⟨?_, ?_, ?_⟩
  · unfold coeffNormSumDef_2
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun α => ?_
    rw [← add_mul, map_add]
    gcongr
    rw [← ENNReal.coe_add]
    exact ENNReal.coe_le_coe.mpr (nnnorm_add_le _ _)
  · unfold coeffNormSumDef_2
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun α => ?_
    rw [MvPowerSeries.coeff_smul, nnnorm_mul, ENNReal.coe_mul, mul_assoc]
  · classical
    unfold coeffNormSumDef_2
    rw [tsum_eq_single 0]
    · simp [MvPowerSeries.coeff_one, mvpoly_poly_eq_zero_lem_176]
    · intro α hα
      simp [MvPowerSeries.coeff_one, hα]

theorem coeff_norm_sum_le_lem : TensorLiouvilleNs66.B.PolynomialRingsStruct182 := by
  intro σ _ ρ f g
  classical
  unfold coeffNormSumDef_2
  rw [sum_mem_lem_1162]
  refine ENNReal.tsum_le_tsum fun α => ?_
  rw [MvPowerSeries.coeff_mul]
  calc (‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g‖₊ :
          ℝ≥0∞) * wt ρ α
      ≤ (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
          (‖MvPowerSeries.coeff p.1 f‖₊ : ℝ≥0∞) * ‖MvPowerSeries.coeff p.2 g‖₊) * wt ρ α := by
        gcongr
        refine le_trans (ENNReal.coe_le_coe.mpr (nnnorm_sum_le _ _)) ?_
        rw [ENNReal.ofNNReal_finsetSum]
        refine Finset.sum_le_sum fun p _ => ?_
        rw [nnnorm_mul, ENNReal.coe_mul]
    _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [← hp, polynomial_rings_eq_lem_3104]
        ring

theorem combinatorics_graph_eq_lem_1136 : TensorLiouvilleNs66.B.PolynomialRingsStruct418 := by
  intro σ _ ρ ρ' h f
  refine ENNReal.tsum_le_tsum fun α => ?_
  gcongr
  exact combinatorics_graph_le_lem_994 ρ ρ' h α

theorem coeff_norm_eq_lem_10 : TensorLiouvilleNs66.B.HasSumCoeffSumStruct := by
  intro σ _ ρ hρ F hF
  have hα : ∀ α, Summable (fun k => ‖MvPowerSeries.coeff α (F k)‖₊) := by
    intro α
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    intro htop
    have h1 : ∑' k, (‖MvPowerSeries.coeff α (F k)‖₊ : ℝ≥0∞) * wt ρ α ≤ ∑' k, coeffNormSumDef_2 ρ (F k) :=
      ENNReal.tsum_le_tsum fun k =>
        ENNReal.le_tsum (f := fun β => (‖MvPowerSeries.coeff β (F k)‖₊ : ℝ≥0∞) * wt ρ β) α
    rw [ENNReal.tsum_mul_right, htop, ENNReal.top_mul (core_arithmetic_ne_zero_lem_762 ρ hρ α)] at h1
    exact absurd (lt_of_le_of_lt h1 hF) (lt_irrefl _)
  refine ⟨fun α => ∑' k, MvPowerSeries.coeff α (F k), fun α => ?_, ?_⟩
  · exact (Summable.of_nnnorm (hα α)).hasSum
  · unfold coeffNormSumDef_2
    calc _ ≤ ∑' α, ∑' k, (‖MvPowerSeries.coeff α (F k)‖₊ : ℝ≥0∞) * wt ρ α := by
          refine ENNReal.tsum_le_tsum fun α => ?_
          rw [ENNReal.tsum_mul_right]
          gcongr
          exact norm_sum_le_lem_134 (fun k => MvPowerSeries.coeff α (F k))
      _ = _ := ENNReal.tsum_comm

theorem norm_le_lem_1104 {A : Type} [NormedRing A] (h1 : ‖(1 : A)‖ ≤ 1) (a : A) (n : ℕ) :
    ‖a ^ n‖ ≤ ‖a‖ ^ n := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

theorem norm_prod_le_lem_18 {A : Type} [NormedCommRing A] (h1 : ‖(1 : A)‖ ≤ 1) {ι : Type}
    (s : Finset ι) (a : ι → A) : ‖∏ i ∈ s, a i‖ ≤ ∏ i ∈ s, ‖a i‖ := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simpa using h1
  · intro i s hi ih
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

theorem combinatorics_graph_eq_lem_852 {σ : Type} [Fintype σ] {A : Type} [CommMonoid A] (x : σ → A) (a b : σ →₀ ℕ) :
    prodDef_94 x (a + b) = prodDef_94 x a * prodDef_94 x b := by
  simp [prodDef_94, pow_add, Finset.prod_mul_distrib]

theorem norm_le_lem_1030 {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A] (h1 : ‖(1 : A)‖ ≤ 1)
    (ρ : σ → ℝ≥0) (y : σ → A) (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) (α : σ →₀ ℕ) :
    ‖prodDef_94 y α‖ ≤ (wt ρ α).toReal := by
  unfold prodDef_94 wt
  rw [ENNReal.toReal_prod]
  refine le_trans (norm_prod_le_lem_18 h1 _ _)
    (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_)
  rw [ENNReal.toReal_pow, ENNReal.coe_toReal]
  exact le_trans (norm_le_lem_1104 h1 _ _) (pow_le_pow_left₀ (norm_nonneg _) (hy i) _)

theorem supp_coeff_le_of_mvpoly_poly_lem_22 {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A]
    (h1 : ‖(1 : A)‖ ≤ 1) (ρ : σ → ℝ≥0) (y : σ → A) (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ))
    (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    ‖MvPowerSeries.coeff α f • prodDef_94 y α‖ ≤
      ((‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α).toReal := by
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm]
  exact le_trans (norm_smul_le _ _)
    (mul_le_mul_of_nonneg_left (norm_le_lem_1030 h1 ρ y hy α) (norm_nonneg _))

theorem coeff_norm_eq_lem_2 {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A]
    [NormedAlgebra ℂ A] (h1 : ‖(1 : A)‖ ≤ 1) (ρ : σ → ℝ≥0) (y : σ → A)
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) (f : MvPowerSeries σ ℂ) (hf : f ∈ IsAbsLtPred30 ρ) :
    Summable (fun α => ‖MvPowerSeries.coeff α f • prodDef_94 y α‖) := by
  have hf' : coeffNormSumDef_2 ρ f < ⊤ := hf
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (supp_coeff_le_of_mvpoly_poly_lem_22 h1 ρ y hy f)
    (ENNReal.summable_toReal (ne_of_lt hf'))

theorem combinatorics_graph_lt_lem_244 : TensorLiouvilleNs66.B.HasSumCoeffNormStruct := by
  intro σ _ A _ _ _ h1 ρ y hy f hf g hg
  classical
  have hf' : coeffNormSumDef_2 ρ f < ⊤ := hf
  have submodule_le_lem_172 := coeff_norm_eq_lem_2 h1 ρ y hy f hf
  have hng := coeff_norm_eq_lem_2 h1 ρ y hy g hg
  have polynomial_rings_eq_of_mvpoly_poly_lem_1140 := submodule_le_lem_172.of_norm
  have hsg := hng.of_norm
  refine ⟨polynomial_rings_eq_of_mvpoly_poly_lem_1140.hasSum, ?_, ?_, ?_, ?_, ?_⟩
  · refine tsum_of_norm_bounded ?_ (supp_coeff_le_of_mvpoly_poly_lem_22 h1 ρ y hy f)
    unfold coeffNormSumDef_2
    rw [ENNReal.tsum_toReal_eq (fun α => ENNReal.mul_ne_top ENNReal.coe_ne_top (coeff_norm_ne_lem ρ α))]
    exact (ENNReal.summable_toReal (ne_of_lt hf')).hasSum
  · unfold polynomialRingsDef_784
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1140.tsum_add hsg]
    exact tsum_congr fun α => by rw [map_add, add_smul]
  · have hfg := summable_mul_of_summable_norm submodule_le_lem_172 hng
    unfold polynomialRingsDef_784
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1140.tsum_mul_tsum_eq_tsum_sum_antidiagonal hsg hfg]
    refine tsum_congr fun α => ?_
    rw [MvPowerSeries.coeff_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [smul_mul_smul_comm, ← combinatorics_graph_eq_lem_852, hp]
  · unfold polynomialRingsDef_784
    rw [tsum_eq_single 0]
    · simp [MvPowerSeries.coeff_one, prodDef_94]
    · intro α hα
      simp [MvPowerSeries.coeff_one, hα]
  · intro c
    unfold polynomialRingsDef_784
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1140.tsum_const_smul c]
    exact tsum_congr fun α => by rw [MvPowerSeries.coeff_smul, mul_smul]


def card_le_of_mvpoly_poly_lem_20 {σ : Type} (z : Σ n : ℕ, (Fin n → σ)) : σ →₀ ℕ := ∑ k, Finsupp.single (z.2 k) 1

theorem prod_eq_lem_144 {σ : Type} [Fintype σ] {A : Type} [CommMonoid A] (x : σ → A)
    (z : Σ n : ℕ, (Fin n → σ)) : prodDef_94 x (card_le_of_mvpoly_poly_lem_20 z) = ∏ k, x (z.2 k) := by
  classical
  unfold prodDef_94 card_le_of_mvpoly_poly_lem_20
  have h : ∀ i, x i ^ (∑ k, Finsupp.single (z.2 k) 1) i =
      ∏ k, x i ^ (Finsupp.single (z.2 k) 1 i) := by
    intro i
    rw [Finsupp.finsetSum_apply, Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp [Finsupp.single_apply, pow_ite]

theorem combinatorics_graph_eq_lem_2872 {σ : Type} [Fintype σ] (s : ℝ≥0) (z : Σ n : ℕ, (Fin n → σ)) :
    wt (fun _ => s) (card_le_of_mvpoly_poly_lem_20 z) = (s : ℝ≥0∞) ^ z.1 := by
  have h : wt (fun _ => s) (card_le_of_mvpoly_poly_lem_20 z) = prodDef_94 (fun _ : σ => (s : ℝ≥0∞)) (card_le_of_mvpoly_poly_lem_20 z) := rfl
  rw [h, prod_eq_lem_144, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem combinatorics_graph_eq_lem_66 {σ : Type} {n m : ℕ} (u : Fin n → σ) (v : Fin m → σ) :
    card_le_of_mvpoly_poly_lem_20 ⟨n + m, Fin.append u v⟩ = card_le_of_mvpoly_poly_lem_20 ⟨n, u⟩ + card_le_of_mvpoly_poly_lem_20 ⟨m, v⟩ := by
  simp [card_le_of_mvpoly_poly_lem_20, Fin.sum_univ_add]

theorem core_arithmetic_le_of_prime_lem_10 {σ : Type} (α : σ →₀ ℕ) : ∃ z : (Σ n : ℕ, (Fin n → σ)), card_le_of_mvpoly_poly_lem_20 z = α := by
  refine Finsupp.induction α ⟨⟨0, Fin.elim0⟩, by simp [card_le_of_mvpoly_poly_lem_20]⟩ ?_
  intro a b f _ _ ih
  obtain ⟨⟨m, v⟩, core_arithmetic_eq_lem_15176⟩ := ih
  refine ⟨⟨b + m, Fin.append (fun _ : Fin b => a) v⟩, ?_⟩
  rw [combinatorics_graph_eq_lem_66, core_arithmetic_eq_lem_15176]
  congr 1
  simp [card_le_of_mvpoly_poly_lem_20]

def combinatoricsGraphDef_270 {σ : Type} (α : σ →₀ ℕ) : Σ n : ℕ, (Fin n → σ) := Classical.choose (core_arithmetic_le_of_prime_lem_10 α)

theorem combinatorics_graph_eq_lem_3404 {σ : Type} (α : σ →₀ ℕ) : card_le_of_mvpoly_poly_lem_20 (combinatoricsGraphDef_270 α) = α :=
  Classical.choose_spec (core_arithmetic_le_of_prime_lem_10 α)

open Classical in
def coeffDef_76 {σ : Type} (f : MvPowerSeries σ ℂ) (z : Σ n : ℕ, (Fin n → σ)) : ℂ :=
  if z = combinatoricsGraphDef_270 (card_le_of_mvpoly_poly_lem_20 z) then MvPowerSeries.coeff (card_le_of_mvpoly_poly_lem_20 z) f else 0

theorem combinatorics_graph_eq_zero_lem_498 {σ : Type} (f : MvPowerSeries σ ℂ) (z : Σ n : ℕ, (Fin n → σ))
    (hz : z ≠ combinatoricsGraphDef_270 (card_le_of_mvpoly_poly_lem_20 z)) : coeffDef_76 f z = 0 := by
  unfold coeffDef_76
  exact if_neg hz

theorem coeff_eq_lem_170 {σ : Type} (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    coeffDef_76 f (combinatoricsGraphDef_270 α) = MvPowerSeries.coeff α f := by
  unfold coeffDef_76
  rw [combinatorics_graph_eq_lem_3404, if_pos rfl]

theorem combinatorics_graph_eq_of_sum_lem_44 {σ : Type} {M : Type} [AddCommMonoid M] [TopologicalSpace M]
    (G : (Σ n : ℕ, (Fin n → σ)) → M) (r : (σ →₀ ℕ) → (Σ n : ℕ, (Fin n → σ)))
    (hr : ∀ α, card_le_of_mvpoly_poly_lem_20 (r α) = α) (hG : ∀ z, z ≠ r (card_le_of_mvpoly_poly_lem_20 z) → G z = 0) (α : σ →₀ ℕ) :
    ∑' b : ↥(card_le_of_mvpoly_poly_lem_20 ⁻¹' ({α} : Set (σ →₀ ℕ))), G b = G (r α) := by
  rw [tsum_eq_single (⟨r α, hr α⟩ : ↥(card_le_of_mvpoly_poly_lem_20 ⁻¹' ({α} : Set (σ →₀ ℕ))))]
  intro b hb
  apply hG
  intro h
  apply hb
  have hb' : card_le_of_mvpoly_poly_lem_20 (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
  apply Subtype.ext
  rw [h, hb']

theorem combinatorics_graph_prop_of_sum_lem_20 {σ : Type} (G : (Σ n : ℕ, (Fin n → σ)) → ℝ≥0∞) :
    ∑' z, G z = ∑' α : σ →₀ ℕ, ∑' b : ↥(card_le_of_mvpoly_poly_lem_20 ⁻¹' ({α} : Set (σ →₀ ℕ))), G b := by
  calc ∑' z, G z = ∑' y : (Σ α : σ →₀ ℕ, ↥(card_le_of_mvpoly_poly_lem_20 ⁻¹' ({α} : Set (σ →₀ ℕ)))),
        G (Equiv.sigmaPreimageEquiv card_le_of_mvpoly_poly_lem_20 y) := ((Equiv.sigmaPreimageEquiv card_le_of_mvpoly_poly_lem_20).tsum_eq G).symm
    _ = _ := ENNReal.tsum_sigma' _

theorem norm_sum_iff_lem {ι : Type} (g : ι → ℂ) (s : ℝ≥0) (d : ι → ℕ) :
    ∑' i, (‖g i‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ d i ≠ ⊤ ↔ Summable (fun i => ‖g i‖ * (s : ℝ) ^ d i) := by
  have h1 : (fun i => (‖g i‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ d i) =
      fun i => ((‖g i‖₊ * s ^ d i : ℝ≥0) : ℝ≥0∞) := by
    funext i
    simp
  have h2 : (fun i => ‖g i‖ * (s : ℝ) ^ d i) = fun i => ((‖g i‖₊ * s ^ d i : ℝ≥0) : ℝ) := by
    funext i
    simp
  rw [h1, h2, ENNReal.tsum_coe_ne_top_iff_summable, NNReal.summable_coe]

theorem log_card_sum_le_lem {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (s : ℝ≥0)
    (hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖c z‖ * (s : ℝ) ^ z.1))
    (x : σ → ℂ) (hx : ∀ i, ‖x i‖ ≤ (s : ℝ)) :
    ∑' α : σ →₀ ℕ, (∑' b : ↥(card_le_of_mvpoly_poly_lem_20 ⁻¹' ({α} : Set (σ →₀ ℕ))), c b) • prodDef_94 x α
      = ∑' n : ℕ, ∑ w : Fin n → σ, c ⟨n, w⟩ * ∏ k, x (w k) := by
  have hF : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => c z * ∏ k, x (z.2 k)) := by
    refine Summable.of_norm_bounded hc fun z => ?_
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ∏ k, ‖x (z.2 k)‖ ≤ ∏ _k : Fin z.1, (s : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => hx _
      _ = (s : ℝ) ^ z.1 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : ∑' α : σ →₀ ℕ, (∑' b : ↥(card_le_of_mvpoly_poly_lem_20 ⁻¹' ({α} : Set (σ →₀ ℕ))), c b) • prodDef_94 x α
      = ∑' α : σ →₀ ℕ, ∑' b : ↥(card_le_of_mvpoly_poly_lem_20 ⁻¹' ({α} : Set (σ →₀ ℕ))),
          c b * ∏ k, x ((b : Σ n : ℕ, (Fin n → σ)).2 k) := by
    refine tsum_congr fun α => ?_
    rw [smul_eq_mul, ← tsum_mul_right]
    refine tsum_congr fun b => ?_
    have hb : card_le_of_mvpoly_poly_lem_20 (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
    rw [← prod_eq_lem_144 x (b : Σ n : ℕ, (Fin n → σ)), hb]
  rw [h1]
  calc _ = ∑' z : (Σ n : ℕ, (Fin n → σ)), c z * ∏ k, x (z.2 k) :=
        (hF.hasSum.tsum_fiberwise card_le_of_mvpoly_poly_lem_20).tsum_eq
    _ = _ := by
        rw [hF.tsum_sigma]
        exact tsum_congr fun n => tsum_fintype _

theorem sum_exists_lem_8 {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ}
    (q : ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ) (x : σ → ℂ) :
    q (fun _ => x) = ∑ w : Fin n → σ, q (fun k => Pi.single (w k) 1) * ∏ k, x (w k) := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : σ → ℂ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  rw [ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]

def CoreArithmeticNs1466 {σ : Type} [Fintype σ] {n : ℕ} (w : Fin n → σ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    (fun k => ContinuousLinearMap.proj (w k))

theorem prod_eq_lem_520 {σ : Type} [Fintype σ] {n : ℕ} (w : Fin n → σ) (m : Fin n → σ → ℂ) :
    CoreArithmeticNs1466 w m = ∏ k, m k (w k) := by
  simp [CoreArithmeticNs1466, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]

theorem cont_norm_le_lem_14 {σ : Type} [Fintype σ] {n : ℕ} (w : Fin n → σ) : ‖CoreArithmeticNs1466 w‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m => ?_
  rw [prod_eq_lem_520, norm_prod, one_mul]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => norm_le_pi_norm (m k) (w k)

def combinatoricsGraphDef_568 {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) :
    FormalMultilinearSeries ℂ (σ → ℂ) ℂ :=
  fun n => ∑ w : Fin n → σ, c ⟨n, w⟩ • CoreArithmeticNs1466 w

theorem prod_prop_of_sum_lem_38 {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (n : ℕ)
    (x : σ → ℂ) : combinatoricsGraphDef_568 c n (fun _ => x) = ∑ w : Fin n → σ, c ⟨n, w⟩ * ∏ k, x (w k) := by
  simp [combinatoricsGraphDef_568, prod_eq_lem_520]

theorem norm_prop_of_sum_lem_16 {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (n : ℕ) :
    ‖combinatoricsGraphDef_568 c n‖ ≤ ∑ w : Fin n → σ, ‖c ⟨n, w⟩‖ := by
  unfold combinatoricsGraphDef_568
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun w _ => ?_)
  refine le_trans (norm_smul_le _ _) ?_
  simpa using mul_le_mul_of_nonneg_left (cont_norm_le_lem_14 w) (norm_nonneg (c ⟨n, w⟩))

theorem combinatorics_graph_le_of_norm_lem_2 {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (s : ℝ≥0)
    (hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖c z‖ * (s : ℝ) ^ z.1)) :
    (s : ℝ≥0∞) ≤ (combinatoricsGraphDef_568 c).radius := by
  refine (combinatoricsGraphDef_568 c).le_radius_of_summable ?_
  have h2 : Summable (fun n : ℕ => ∑ w : Fin n → σ, ‖c ⟨n, w⟩‖ * (s : ℝ) ^ n) :=
    hc.sigma.congr fun n => tsum_fintype _
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg (NNReal.coe_nonneg s) _)) (fun n => ?_) h2
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (norm_prop_of_sum_lem_16 c n) (pow_nonneg (NNReal.coe_nonneg s) _)

theorem norm_le_lem_1046 {σ : Type} [Fintype σ] [DecidableEq σ]
    (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (z : Σ n : ℕ, (Fin n → σ)) :
    ‖p z.1 (fun k => Pi.single (z.2 k) 1)‖ ≤ ‖p z.1‖ := by
  refine le_trans ((p z.1).le_opNorm _) ?_
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => ?_) (norm_nonneg _)) (mul_one _)
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  by_cases h : j = z.2 k <;> simp [h]

theorem norm_le_lem_12 {r : ℝ≥0∞} (hr : 0 < r) (N : ℕ) :
    ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ≥0∞) < r ∧ (((N : ℝ≥0) * s : ℝ≥0) : ℝ≥0∞) < r := by
  have hpos : 0 < r / ((N : ℝ≥0∞) + 1) := ENNReal.div_pos_iff.mpr ⟨hr.ne', by simp⟩
  obtain ⟨s, hs0, hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  have hs' : (s : ℝ≥0∞) * ((N : ℝ≥0∞) + 1) < r := by
    rwa [ENNReal.lt_div_iff_mul_lt (by simp) (by simp)] at hs
  refine ⟨s, by exact_mod_cast hs0, lt_of_le_of_lt ?_ hs', lt_of_le_of_lt ?_ hs'⟩
  · exact le_mul_of_one_le_right zero_le le_add_self
  · push_cast
    rw [mul_comm]
    gcongr
    exact le_self_add

theorem combinatorics_graph_eq_lem_4834 : TensorLiouvilleNs66.B.PolynomialRingsStruct56 := by
  intro σ _ Φ
  classical
  constructor
  · rintro ⟨p, r, hp⟩
    obtain ⟨s, hs0, hsr, h_supp_mem_hyp_60⟩ := norm_le_lem_12 hp.r_pos (Fintype.card σ)
    let c : (Σ n : ℕ, (Fin n → σ)) → ℂ := fun z => p z.1 (fun k => Pi.single (z.2 k) 1)
    have h_eq_hyp_4528 := p.summable_norm_mul_pow (lt_of_lt_of_le h_supp_mem_hyp_60 hp.r_le)
    have hP : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖p z.1‖ * (s : ℝ) ^ z.1) := by
      refine (summable_sigma_of_nonneg
        (fun z => mul_nonneg (norm_nonneg _) (pow_nonneg (NNReal.coe_nonneg s) _))).2
        ⟨fun n => Summable.of_finite, ?_⟩
      refine h_eq_hyp_4528.congr fun n => ?_
      rw [tsum_fintype]
      show ‖p n‖ * (((Fintype.card σ : ℝ≥0) * s : ℝ≥0) : ℝ) ^ n =
        ∑ _w : Fin n → σ, ‖p n‖ * (s : ℝ) ^ n
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖c z‖ * (s : ℝ) ^ z.1) :=
      Summable.of_nonneg_of_le
        (fun z => mul_nonneg (norm_nonneg _) (pow_nonneg (NNReal.coe_nonneg s) _))
        (fun z => mul_le_mul_of_nonneg_right (norm_le_lem_1046 p z)
          (pow_nonneg (NNReal.coe_nonneg s) _)) hP
    refine ⟨fun α => ∑' b : ↥(card_le_of_mvpoly_poly_lem_20 ⁻¹' ({α} : Set (σ →₀ ℕ))), c b,
      ⟨fun _ => s, fun _ => hs0, ?_⟩, ?_⟩
    · refine lt_of_le_of_lt ?_
        (lt_top_iff_ne_top.2 ((norm_sum_iff_lem c s (fun z => z.1)).2 hc))
      rw [combinatorics_graph_prop_of_sum_lem_20]
      unfold coeffNormSumDef_2
      refine ENNReal.tsum_le_tsum fun α => ?_
      calc (‖MvPowerSeries.coeff α
              (fun α => ∑' b : ↥(card_le_of_mvpoly_poly_lem_20 ⁻¹' ({α} : Set (σ →₀ ℕ))), c b : MvPowerSeries σ ℂ)‖₊ :
              ℝ≥0∞) * wt (fun _ => s) α
          ≤ (∑' b : ↥(card_le_of_mvpoly_poly_lem_20 ⁻¹' ({α} : Set (σ →₀ ℕ))), (‖c b‖₊ : ℝ≥0∞)) * wt (fun _ => s) α := by
            gcongr
            exact norm_sum_le_lem_134 (fun b : ↥(card_le_of_mvpoly_poly_lem_20 ⁻¹' ({α} : Set (σ →₀ ℕ))) => c b)
        _ = _ := by
            rw [← ENNReal.tsum_mul_right]
            refine tsum_congr fun b => ?_
            have hb : card_le_of_mvpoly_poly_lem_20 (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
            have h2 := combinatorics_graph_eq_lem_2872 (σ := σ) s (b : Σ n : ℕ, (Fin n → σ))
            rw [hb] at h2
            rw [h2]
    · filter_upwards [Metric.ball_mem_nhds (0 : σ → ℂ) (NNReal.coe_pos.2 hs0)] with x hx
      have hx' : ‖x‖ < (s : ℝ) := mem_ball_zero_iff.mp hx
      have hxi : ∀ i, ‖x i‖ ≤ (s : ℝ) := fun i => le_trans (norm_le_pi_norm x i) hx'.le
      have hxn : (‖x‖₊ : ℝ≥0∞) < r := by
        refine lt_of_le_of_lt (ENNReal.coe_le_coe.2 ?_) hsr
        rw [← NNReal.coe_le_coe, coe_nnnorm]
        exact hx'.le
      have hxr := (mem_eball_zero_iff (a := x) (r := r)).2 hxn
      have h := (hp.hasSum hxr).tsum_eq
      rw [zero_add] at h
      rw [← h]
      symm
      refine (log_card_sum_le_lem c s hc x hxi).trans ?_
      exact tsum_congr fun n => (sum_exists_lem_8 (p n) x).symm
  · rintro ⟨f, ⟨ρ, hρ, hfin⟩, hΦ⟩
    obtain ⟨s, hs0, h_lt_hyp_108⟩ : ∃ s : ℝ≥0, 0 < s ∧ ∀ i, s ≤ ρ i := by
      rcases isEmpty_or_nonempty σ with hσ | hσ
      · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
      · exact ⟨Finset.univ.inf' Finset.univ_nonempty ρ,
          (Finset.lt_inf'_iff _).2 fun i _ => hρ i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    have hE : ∑' z, (‖coeffDef_76 f z‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ z.1 ≤ coeffNormSumDef_2 ρ f := by
      rw [combinatorics_graph_prop_of_sum_lem_20]
      unfold coeffNormSumDef_2
      refine ENNReal.tsum_le_tsum fun α => ?_
      calc ∑' b : ↥(card_le_of_mvpoly_poly_lem_20 ⁻¹' ({α} : Set (σ →₀ ℕ))),
            (‖coeffDef_76 f b‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ (b : Σ n : ℕ, (Fin n → σ)).1
          = ∑' b : ↥(card_le_of_mvpoly_poly_lem_20 ⁻¹' ({α} : Set (σ →₀ ℕ))),
              (‖coeffDef_76 f b‖₊ : ℝ≥0∞) * wt (fun _ => s) α := by
            refine tsum_congr fun b => ?_
            have hb : card_le_of_mvpoly_poly_lem_20 (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
            have h2 := combinatorics_graph_eq_lem_2872 (σ := σ) s (b : Σ n : ℕ, (Fin n → σ))
            rw [hb] at h2
            rw [h2]
        _ = (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt (fun _ => s) α := by
            rw [ENNReal.tsum_mul_right,
              combinatorics_graph_eq_of_sum_lem_44 (fun z => (‖coeffDef_76 f z‖₊ : ℝ≥0∞)) combinatoricsGraphDef_270 combinatorics_graph_eq_lem_3404
                (fun z hz => by simp [combinatorics_graph_eq_zero_lem_498 f z hz]) α]
            simp only [coeff_eq_lem_170]
        _ ≤ _ := by
            gcongr
            exact combinatorics_graph_le_lem_994 _ _ h_lt_hyp_108 α
    have hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖coeffDef_76 f z‖ * (s : ℝ) ^ z.1) :=
      (norm_sum_iff_lem (coeffDef_76 f) s (fun z => z.1)).1 (ne_top_of_le_ne_top hfin.ne hE)
    have hpos : 0 < (combinatoricsGraphDef_568 (coeffDef_76 f)).radius :=
      lt_of_lt_of_le (ENNReal.coe_pos.2 hs0) (combinatorics_graph_le_of_norm_lem_2 (coeffDef_76 f) s hc)
    have han := ((combinatoricsGraphDef_568 (coeffDef_76 f)).hasFPowerSeriesOnBall hpos).analyticAt
    refine han.congr ?_
    refine EventuallyEq.trans ?_ hΦ.symm
    filter_upwards [Metric.ball_mem_nhds (0 : σ → ℂ) (NNReal.coe_pos.2 hs0)] with x hx
    have hxi : ∀ i, ‖x i‖ ≤ (s : ℝ) := fun i =>
      le_trans (norm_le_pi_norm x i) (mem_ball_zero_iff.mp hx).le
    symm
    have h_step_hyp_40776 : ∀ α, MvPowerSeries.coeff α f =
        ∑' b : ↥(card_le_of_mvpoly_poly_lem_20 ⁻¹' ({α} : Set (σ →₀ ℕ))), coeffDef_76 f b := fun α => by
      rw [combinatorics_graph_eq_of_sum_lem_44 (coeffDef_76 f) combinatoricsGraphDef_270 combinatorics_graph_eq_lem_3404 (combinatorics_graph_eq_zero_lem_498 f) α, coeff_eq_lem_170]
    calc ev f x = ∑' α : σ →₀ ℕ,
          (∑' b : ↥(card_le_of_mvpoly_poly_lem_20 ⁻¹' ({α} : Set (σ →₀ ℕ))), coeffDef_76 f b) • prodDef_94 x α := by
          unfold ev polynomialRingsDef_784
          exact tsum_congr fun α => by rw [h_step_hyp_40776 α]
      _ = _ := log_card_sum_le_lem (coeffDef_76 f) s hc x hxi
      _ = (combinatoricsGraphDef_568 (coeffDef_76 f)).sum x := tsum_congr fun n => (prod_prop_of_sum_lem_38 (coeffDef_76 f) n x).symm

def combinatoricsGraphDef_120 : ℕ ≃ (Unit →₀ ℕ) where
  toFun n := Finsupp.single () n
  invFun α := α ()
  left_inv n := by simp
  right_inv α := Finsupp.ext fun u => by
    cases u
    simp

theorem coeff_prop_of_sum_lem_6 (f : MvPowerSeries Unit ℂ) (t : ℂ) :
    ev f (fun _ => t) = ∑' n : ℕ, MvPowerSeries.coeff (Finsupp.single () n) f * t ^ n := by
  unfold ev polynomialRingsDef_784
  rw [← combinatoricsGraphDef_120.tsum_eq]
  refine tsum_congr fun n => ?_
  show MvPowerSeries.coeff (Finsupp.single () n) f • prodDef_94 (fun _ => t) (Finsupp.single () n) = _
  simp [prodDef_94]

theorem coeff_eq_lem_750 (f : MvPowerSeries Unit ℂ) (hf : f ∈ IsAbsExistsPred254 Unit) :
    HasFPowerSeriesAt (fun t : ℂ => ev f (fun _ => t))
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)) 0 := by
  obtain ⟨ρ, hρ, hfin⟩ := hf
  have hsum : Summable (fun n : ℕ =>
      ‖MvPowerSeries.coeff (Finsupp.single () n) f‖ * ((ρ ()) : ℝ) ^ n) := by
    refine (norm_sum_iff_lem (fun n : ℕ => MvPowerSeries.coeff (Finsupp.single () n) f) (ρ ())
      (fun n => n)).mp ?_
    refine ne_of_eq_of_ne ?_ hfin.ne
    unfold coeffNormSumDef_2
    rw [← combinatoricsGraphDef_120.tsum_eq]
    refine tsum_congr fun n => ?_
    show _ = (‖MvPowerSeries.coeff (Finsupp.single () n) f‖₊ : ℝ≥0∞) * wt ρ (Finsupp.single () n)
    simp [wt]
  have h_integral_hyp_2 : ((ρ ()) : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ
      (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).radius := by
    refine FormalMultilinearSeries.le_radius_of_summable _ ?_
    simpa [FormalMultilinearSeries.ofScalars_norm] using hsum
  have hpos : 0 < (FormalMultilinearSeries.ofScalars ℂ
      (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).radius :=
    lt_of_lt_of_le (ENNReal.coe_pos.2 (hρ ())) h_integral_hyp_2
  have h := ((FormalMultilinearSeries.ofScalars ℂ
    (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).hasFPowerSeriesOnBall
      hpos).hasFPowerSeriesAt
  refine h.congr (Eventually.of_forall fun t => ?_)
  show (FormalMultilinearSeries.ofScalars ℂ
    (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).sum t = ev f (fun _ => t)
  rw [coeff_prop_of_sum_lem_6]
  unfold FormalMultilinearSeries.sum
  refine tsum_congr fun n => ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

theorem tendsto_eq_lem_338 : TensorLiouvilleNs66.B.IsPolynomialRingsMemPred2 := by
  intro f hf g hg hfg
  have hL : Tendsto (fun t : ℂ => (fun _ : Unit => t)) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℂ => (fun _ : Unit => t)) :=
      continuous_pi fun _ => continuous_id
    exact hcont.tendsto 0
  have h1 := coeff_eq_lem_750 f hf
  have h2 := coeff_eq_lem_750 g hg
  have h_eq_hyp_8490 := h1.congr (hfg.comp_tendsto hL)
  have heq := h_eq_hyp_8490.eq_formalMultilinearSeries h2
  refine MvPowerSeries.ext fun α => ?_
  have hα : α = Finsupp.single () (α ()) := Finsupp.ext fun u => by
    cases u
    simp
  have h3 := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p (α ()) (fun _ => 1)) heq
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at h3
  rw [hα]
  exact h3

end

end TensorLiouvilleNs66.B.CombinatoricsGraphNs600
