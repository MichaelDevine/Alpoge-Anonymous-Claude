import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet14

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.B.ComplexTendstoNs

open scoped NNReal ENNReal Topology
open Filter aux_sym_2662.B

noncomputable section

theorem ne_of_nnreal_lem_2 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) : wt ρ α ≠ ⊤ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

theorem ne_zero_of_nnreal_lem_8 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (hρ : nnrealDef_6 ρ) (α : σ →₀ ℕ) :
    wt ρ α ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ENNReal.coe_ne_zero.mpr (hρ i).ne')

theorem aux_lem_17237 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) : wt ρ 0 = 1 := by
  simp [wt]

theorem aux_lem_14003 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (a b : σ →₀ ℕ) :
    wt ρ (a + b) = wt ρ a * wt ρ b := by
  simp [wt, pow_add, Finset.prod_mul_distrib]

theorem aux_lem_11278 {σ : Type} [Fintype σ] (ρ ρ' : σ → ℝ≥0) (h : ∀ i, ρ i ≤ ρ' i) (α : σ →₀ ℕ) :
    wt ρ α ≤ wt ρ' α :=
  Finset.prod_le_prod' fun i _ => pow_le_pow_left' (ENNReal.coe_le_coe.mpr (h i)) _

theorem norm_ennreal_le_of_complex_lem_6 {ι : Type} (g : ι → ℂ) :
    (‖∑' i, g i‖₊ : ℝ≥0∞) ≤ ∑' i, (‖g i‖₊ : ℝ≥0∞) := by
  by_cases h : Summable (fun i => ‖g i‖₊)
  · rw [← ENNReal.coe_tsum h]
    exact ENNReal.coe_le_coe.mpr (nnnorm_tsum_le h)
  · have h2 : ∑' i, (‖g i‖₊ : ℝ≥0∞) = ⊤ := by
      by_contra h'
      exact h (ENNReal.tsum_coe_ne_top_iff_summable.mp h')
    rw [h2]
    exact le_top

theorem finset_sum_eq_of_ennreal_lem {A : Type} [AddCommMonoid A] [Finset.HasAntidiagonal A] (F G : A → ℝ≥0∞) :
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

theorem aux_lem_29408 : aux_sym_2662.B.complexDef_319 := by
  intro σ _ ρ f g c
  refine ⟨?_, ?_, ?_⟩
  · unfold coeffSumDef_14
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun α => ?_
    rw [← add_mul, map_add]
    gcongr
    rw [← ENNReal.coe_add]
    exact ENNReal.coe_le_coe.mpr (nnnorm_add_le _ _)
  · unfold coeffSumDef_14
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun α => ?_
    rw [MvPowerSeries.coeff_smul, nnnorm_mul, ENNReal.coe_mul, mul_assoc]
  · classical
    unfold coeffSumDef_14
    rw [tsum_eq_single 0]
    · simp [MvPowerSeries.coeff_one, aux_lem_17237]
    · intro α hα
      simp [MvPowerSeries.coeff_one, hα]

theorem aux_lem_6677 : aux_sym_2662.B.complexDef_247 := by
  intro σ _ ρ f g
  classical
  unfold coeffSumDef_14
  rw [finset_sum_eq_of_ennreal_lem]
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
        rw [← hp, aux_lem_14003]
        ring

theorem aux_lem_6759 : aux_sym_2662.B.complexDef_580 := by
  intro σ _ ρ ρ' h f
  refine ENNReal.tsum_le_tsum fun α => ?_
  gcongr
  exact aux_lem_11278 ρ ρ' h α

theorem aux_lem_33060 : aux_sym_2662.B.complexDef_407 := by
  intro σ _ ρ hρ F hF
  have hα : ∀ α, Summable (fun k => ‖MvPowerSeries.coeff α (F k)‖₊) := by
    intro α
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    intro htop
    have h1 : ∑' k, (‖MvPowerSeries.coeff α (F k)‖₊ : ℝ≥0∞) * wt ρ α ≤ ∑' k, coeffSumDef_14 ρ (F k) :=
      ENNReal.tsum_le_tsum fun k =>
        ENNReal.le_tsum (f := fun β => (‖MvPowerSeries.coeff β (F k)‖₊ : ℝ≥0∞) * wt ρ β) α
    rw [ENNReal.tsum_mul_right, htop, ENNReal.top_mul (ne_zero_of_nnreal_lem_8 ρ hρ α)] at h1
    exact absurd (lt_of_le_of_lt h1 hF) (lt_irrefl _)
  refine ⟨fun α => ∑' k, MvPowerSeries.coeff α (F k), fun α => ?_, ?_⟩
  · exact (Summable.of_nnnorm (hα α)).hasSum
  · unfold coeffSumDef_14
    calc _ ≤ ∑' α, ∑' k, (‖MvPowerSeries.coeff α (F k)‖₊ : ℝ≥0∞) * wt ρ α := by
          refine ENNReal.tsum_le_tsum fun α => ?_
          rw [ENNReal.tsum_mul_right]
          gcongr
          exact norm_ennreal_le_of_complex_lem_6 (fun k => MvPowerSeries.coeff α (F k))
      _ = _ := ENNReal.tsum_comm

theorem norm_le_lem_294 {A : Type} [NormedRing A] (h1 : ‖(1 : A)‖ ≤ 1) (a : A) (n : ℕ) :
    ‖a ^ n‖ ≤ ‖a‖ ^ n := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

theorem norm_prod_le_of_finset_lem {A : Type} [NormedCommRing A] (h1 : ‖(1 : A)‖ ≤ 1) {ι : Type}
    (s : Finset ι) (a : ι → A) : ‖∏ i ∈ s, a i‖ ≤ ∏ i ∈ s, ‖a i‖ := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simpa using h1
  · intro i s hi ih
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

theorem aux_eq_lem_2634 {σ : Type} [Fintype σ] {A : Type} [CommMonoid A] (x : σ → A) (a b : σ →₀ ℕ) :
    aux_decl_790 x (a + b) = aux_decl_790 x a * aux_decl_790 x b := by
  simp [aux_decl_790, pow_add, Finset.prod_mul_distrib]

theorem norm_le_of_nnreal_lem_3 {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A] (h1 : ‖(1 : A)‖ ≤ 1)
    (ρ : σ → ℝ≥0) (y : σ → A) (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) (α : σ →₀ ℕ) :
    ‖aux_decl_790 y α‖ ≤ (wt ρ α).toReal := by
  unfold aux_decl_790 wt
  rw [ENNReal.toReal_prod]
  refine le_trans (norm_prod_le_of_finset_lem h1 _ _)
    (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_)
  rw [ENNReal.toReal_pow, ENNReal.coe_toReal]
  exact le_trans (norm_le_lem_294 h1 _ _) (pow_le_pow_left₀ (norm_nonneg _) (hy i) _)

theorem aux_lem_8007 {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A]
    (h1 : ‖(1 : A)‖ ≤ 1) (ρ : σ → ℝ≥0) (y : σ → A) (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ))
    (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    ‖MvPowerSeries.coeff α f • aux_decl_790 y α‖ ≤
      ((‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α).toReal := by
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm]
  exact le_trans (norm_smul_le _ _)
    (mul_le_mul_of_nonneg_left (norm_le_of_nnreal_lem_3 h1 ρ y hy α) (norm_nonneg _))

theorem norm_coeff_of_complex_lem {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A]
    [NormedAlgebra ℂ A] (h1 : ‖(1 : A)‖ ≤ 1) (ρ : σ → ℝ≥0) (y : σ → A)
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) (f : MvPowerSeries σ ℂ) (hf : f ∈ aux_sym_7891 ρ) :
    Summable (fun α => ‖MvPowerSeries.coeff α f • aux_decl_790 y α‖) := by
  have hf' : coeffSumDef_14 ρ f < ⊤ := hf
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (aux_lem_8007 h1 ρ y hy f)
    (ENNReal.summable_toReal (ne_of_lt hf'))

theorem aux_lem_9963 : aux_sym_2662.B.complexNormNnrealDef_3 := by
  intro σ _ A _ _ _ h1 ρ y hy f hf g hg
  classical
  have hf' : coeffSumDef_14 ρ f < ⊤ := hf
  have aux_sym_6672 := norm_coeff_of_complex_lem h1 ρ y hy f hf
  have hng := norm_coeff_of_complex_lem h1 ρ y hy g hg
  have aux_sym_9274 := aux_sym_6672.of_norm
  have hsg := hng.of_norm
  refine ⟨aux_sym_9274.hasSum, ?_, ?_, ?_, ?_, ?_⟩
  · refine tsum_of_norm_bounded ?_ (aux_lem_8007 h1 ρ y hy f)
    unfold coeffSumDef_14
    rw [ENNReal.tsum_toReal_eq (fun α => ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_of_nnreal_lem_2 ρ α))]
    exact (ENNReal.summable_toReal (ne_of_lt hf')).hasSum
  · unfold aux_sym_6737
    rw [← aux_sym_9274.tsum_add hsg]
    exact tsum_congr fun α => by rw [map_add, add_smul]
  · have hfg := summable_mul_of_summable_norm aux_sym_6672 hng
    unfold aux_sym_6737
    rw [aux_sym_9274.tsum_mul_tsum_eq_tsum_sum_antidiagonal hsg hfg]
    refine tsum_congr fun α => ?_
    rw [MvPowerSeries.coeff_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [smul_mul_smul_comm, ← aux_eq_lem_2634, hp]
  · unfold aux_sym_6737
    rw [tsum_eq_single 0]
    · simp [MvPowerSeries.coeff_one, aux_decl_790]
    · intro α hα
      simp [MvPowerSeries.coeff_one, hα]
  · intro c
    unfold aux_sym_6737
    rw [← aux_sym_9274.tsum_const_smul c]
    exact tsum_congr fun α => by rw [MvPowerSeries.coeff_smul, mul_smul]


def aux_sym_4293 {σ : Type} (z : Σ n : ℕ, (Fin n → σ)) : σ →₀ ℕ := ∑ k, Finsupp.single (z.2 k) 1

theorem prod_eq_lem_42 {σ : Type} [Fintype σ] {A : Type} [CommMonoid A] (x : σ → A)
    (z : Σ n : ℕ, (Fin n → σ)) : aux_decl_790 x (aux_sym_4293 z) = ∏ k, x (z.2 k) := by
  classical
  unfold aux_decl_790 aux_sym_4293
  have h : ∀ i, x i ^ (∑ k, Finsupp.single (z.2 k) 1) i =
      ∏ k, x i ^ (Finsupp.single (z.2 k) 1 i) := by
    intro i
    rw [Finsupp.finsetSum_apply, Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp [Finsupp.single_apply, pow_ite]

theorem ennreal_nnreal_eq_lem_4 {σ : Type} [Fintype σ] (s : ℝ≥0) (z : Σ n : ℕ, (Fin n → σ)) :
    wt (fun _ => s) (aux_sym_4293 z) = (s : ℝ≥0∞) ^ z.1 := by
  have h : wt (fun _ => s) (aux_sym_4293 z) = aux_decl_790 (fun _ : σ => (s : ℝ≥0∞)) (aux_sym_4293 z) := rfl
  rw [h, prod_eq_lem_42, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem aux_eq_lem_316 {σ : Type} {n m : ℕ} (u : Fin n → σ) (v : Fin m → σ) :
    aux_sym_4293 ⟨n + m, Fin.append u v⟩ = aux_sym_4293 ⟨n, u⟩ + aux_sym_4293 ⟨m, v⟩ := by
  simp [aux_sym_4293, Fin.sum_univ_add]

theorem aux_lem_5379 {σ : Type} (α : σ →₀ ℕ) : ∃ z : (Σ n : ℕ, (Fin n → σ)), aux_sym_4293 z = α := by
  refine Finsupp.induction α ⟨⟨0, Fin.elim0⟩, by simp [aux_sym_4293]⟩ ?_
  intro a b f _ _ ih
  obtain ⟨⟨m, v⟩, aux_sym_6589⟩ := ih
  refine ⟨⟨b + m, Fin.append (fun _ : Fin b => a) v⟩, ?_⟩
  rw [aux_eq_lem_316, aux_sym_6589]
  congr 1
  simp [aux_sym_4293]

def auxDef_5399 {σ : Type} (α : σ →₀ ℕ) : Σ n : ℕ, (Fin n → σ) := Classical.choose (aux_lem_5379 α)

theorem aux_eq_lem_9221 {σ : Type} (α : σ →₀ ℕ) : aux_sym_4293 (auxDef_5399 α) = α :=
  Classical.choose_spec (aux_lem_5379 α)

open Classical in
def complexCoeffDef_7 {σ : Type} (f : MvPowerSeries σ ℂ) (z : Σ n : ℕ, (Fin n → σ)) : ℂ :=
  if z = auxDef_5399 (aux_sym_4293 z) then MvPowerSeries.coeff (aux_sym_4293 z) f else 0

theorem eq_zero_of_complex_lem_141 {σ : Type} (f : MvPowerSeries σ ℂ) (z : Σ n : ℕ, (Fin n → σ))
    (hz : z ≠ auxDef_5399 (aux_sym_4293 z)) : complexCoeffDef_7 f z = 0 := by
  unfold complexCoeffDef_7
  exact if_neg hz

theorem coeff_eq_of_complex_lem_4 {σ : Type} (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    complexCoeffDef_7 f (auxDef_5399 α) = MvPowerSeries.coeff α f := by
  unfold complexCoeffDef_7
  rw [aux_eq_lem_9221, if_pos rfl]

theorem sum_eq_lem_478 {σ : Type} {M : Type} [AddCommMonoid M] [TopologicalSpace M]
    (G : (Σ n : ℕ, (Fin n → σ)) → M) (r : (σ →₀ ℕ) → (Σ n : ℕ, (Fin n → σ)))
    (hr : ∀ α, aux_sym_4293 (r α) = α) (hG : ∀ z, z ≠ r (aux_sym_4293 z) → G z = 0) (α : σ →₀ ℕ) :
    ∑' b : ↥(aux_sym_4293 ⁻¹' ({α} : Set (σ →₀ ℕ))), G b = G (r α) := by
  rw [tsum_eq_single (⟨r α, hr α⟩ : ↥(aux_sym_4293 ⁻¹' ({α} : Set (σ →₀ ℕ))))]
  intro b hb
  apply hG
  intro h
  apply hb
  have hb' : aux_sym_4293 (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
  apply Subtype.ext
  rw [h, hb']

theorem sum_eq_of_ennreal_nnreal_lem_7 {σ : Type} (G : (Σ n : ℕ, (Fin n → σ)) → ℝ≥0∞) :
    ∑' z, G z = ∑' α : σ →₀ ℕ, ∑' b : ↥(aux_sym_4293 ⁻¹' ({α} : Set (σ →₀ ℕ))), G b := by
  calc ∑' z, G z = ∑' y : (Σ α : σ →₀ ℕ, ↥(aux_sym_4293 ⁻¹' ({α} : Set (σ →₀ ℕ)))),
        G (Equiv.sigmaPreimageEquiv aux_sym_4293 y) := ((Equiv.sigmaPreimageEquiv aux_sym_4293).tsum_eq G).symm
    _ = _ := ENNReal.tsum_sigma' _

theorem norm_ennreal_iff_of_complex_lem {ι : Type} (g : ι → ℂ) (s : ℝ≥0) (d : ι → ℕ) :
    ∑' i, (‖g i‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ d i ≠ ⊤ ↔ Summable (fun i => ‖g i‖ * (s : ℝ) ^ d i) := by
  have h1 : (fun i => (‖g i‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ d i) =
      fun i => ((‖g i‖₊ * s ^ d i : ℝ≥0) : ℝ≥0∞) := by
    funext i
    simp
  have h2 : (fun i => ‖g i‖ * (s : ℝ) ^ d i) = fun i => ((‖g i‖₊ * s ^ d i : ℝ≥0) : ℝ) := by
    funext i
    simp
  rw [h1, h2, ENNReal.tsum_coe_ne_top_iff_summable, NNReal.summable_coe]

theorem aux_decl_49 {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (s : ℝ≥0)
    (hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖c z‖ * (s : ℝ) ^ z.1))
    (x : σ → ℂ) (hx : ∀ i, ‖x i‖ ≤ (s : ℝ)) :
    ∑' α : σ →₀ ℕ, (∑' b : ↥(aux_sym_4293 ⁻¹' ({α} : Set (σ →₀ ℕ))), c b) • aux_decl_790 x α
      = ∑' n : ℕ, ∑ w : Fin n → σ, c ⟨n, w⟩ * ∏ k, x (w k) := by
  have hF : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => c z * ∏ k, x (z.2 k)) := by
    refine Summable.of_norm_bounded hc fun z => ?_
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ∏ k, ‖x (z.2 k)‖ ≤ ∏ _k : Fin z.1, (s : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => hx _
      _ = (s : ℝ) ^ z.1 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : ∑' α : σ →₀ ℕ, (∑' b : ↥(aux_sym_4293 ⁻¹' ({α} : Set (σ →₀ ℕ))), c b) • aux_decl_790 x α
      = ∑' α : σ →₀ ℕ, ∑' b : ↥(aux_sym_4293 ⁻¹' ({α} : Set (σ →₀ ℕ))),
          c b * ∏ k, x ((b : Σ n : ℕ, (Fin n → σ)).2 k) := by
    refine tsum_congr fun α => ?_
    rw [smul_eq_mul, ← tsum_mul_right]
    refine tsum_congr fun b => ?_
    have hb : aux_sym_4293 (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
    rw [← prod_eq_lem_42 x (b : Σ n : ℕ, (Fin n → σ)), hb]
  rw [h1]
  calc _ = ∑' z : (Σ n : ℕ, (Fin n → σ)), c z * ∏ k, x (z.2 k) :=
        (hF.hasSum.tsum_fiberwise aux_sym_4293).tsum_eq
    _ = _ := by
        rw [hF.tsum_sigma]
        exact tsum_congr fun n => tsum_fintype _

theorem aux_decl_412 {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ}
    (q : ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ) (x : σ → ℂ) :
    q (fun _ => x) = ∑ w : Fin n → σ, q (fun k => Pi.single (w k) 1) * ∏ k, x (w k) := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : σ → ℂ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  rw [ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]

def aux_sym_3725 {σ : Type} [Fintype σ] {n : ℕ} (w : Fin n → σ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    (fun k => ContinuousLinearMap.proj (w k))

theorem eq_of_complex_lem_1043 {σ : Type} [Fintype σ] {n : ℕ} (w : Fin n → σ) (m : Fin n → σ → ℂ) :
    aux_sym_3725 w m = ∏ k, m k (w k) := by
  simp [aux_sym_3725, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]

theorem norm_le_lem_285 {σ : Type} [Fintype σ] {n : ℕ} (w : Fin n → σ) : ‖aux_sym_3725 w‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m => ?_
  rw [eq_of_complex_lem_1043, norm_prod, one_mul]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => norm_le_pi_norm (m k) (w k)

def complexSumDef_56 {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) :
    FormalMultilinearSeries ℂ (σ → ℂ) ℂ :=
  fun n => ∑ w : Fin n → σ, c ⟨n, w⟩ • aux_sym_3725 w

theorem sum_prod_eq_of_complex_lem_11 {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (n : ℕ)
    (x : σ → ℂ) : complexSumDef_56 c n (fun _ => x) = ∑ w : Fin n → σ, c ⟨n, w⟩ * ∏ k, x (w k) := by
  simp [complexSumDef_56, eq_of_complex_lem_1043]

theorem norm_sum_le_of_complex_lem_35 {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (n : ℕ) :
    ‖complexSumDef_56 c n‖ ≤ ∑ w : Fin n → σ, ‖c ⟨n, w⟩‖ := by
  unfold complexSumDef_56
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun w _ => ?_)
  refine le_trans (norm_smul_le _ _) ?_
  simpa using mul_le_mul_of_nonneg_left (norm_le_lem_285 w) (norm_nonneg (c ⟨n, w⟩))

theorem ennreal_nnreal_le_of_complex_lem {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (s : ℝ≥0)
    (hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖c z‖ * (s : ℝ) ^ z.1)) :
    (s : ℝ≥0∞) ≤ (complexSumDef_56 c).radius := by
  refine (complexSumDef_56 c).le_radius_of_summable ?_
  have h2 : Summable (fun n : ℕ => ∑ w : Fin n → σ, ‖c ⟨n, w⟩‖ * (s : ℝ) ^ n) :=
    hc.sigma.congr fun n => tsum_fintype _
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg (NNReal.coe_nonneg s) _)) (fun n => ?_) h2
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (norm_sum_le_of_complex_lem_35 c n) (pow_nonneg (NNReal.coe_nonneg s) _)

theorem norm_le_of_complex_lem_160 {σ : Type} [Fintype σ] [DecidableEq σ]
    (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (z : Σ n : ℕ, (Fin n → σ)) :
    ‖p z.1 (fun k => Pi.single (z.2 k) 1)‖ ≤ ‖p z.1‖ := by
  refine le_trans ((p z.1).le_opNorm _) ?_
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => ?_) (norm_nonneg _)) (mul_one _)
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  by_cases h : j = z.2 k <;> simp [h]

theorem aux_lem_443 {r : ℝ≥0∞} (hr : 0 < r) (N : ℕ) :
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

theorem aux_lem_25715 : aux_sym_2662.B.aux_sym_1229 := by
  intro σ _ Φ
  classical
  constructor
  · rintro ⟨p, r, hp⟩
    obtain ⟨s, hs0, hsr, h_step_38299⟩ := aux_lem_443 hp.r_pos (Fintype.card σ)
    let c : (Σ n : ℕ, (Fin n → σ)) → ℂ := fun z => p z.1 (fun k => Pi.single (z.2 k) 1)
    have h_step_26222 := p.summable_norm_mul_pow (lt_of_lt_of_le h_step_38299 hp.r_le)
    have hP : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖p z.1‖ * (s : ℝ) ^ z.1) := by
      refine (summable_sigma_of_nonneg
        (fun z => mul_nonneg (norm_nonneg _) (pow_nonneg (NNReal.coe_nonneg s) _))).2
        ⟨fun n => Summable.of_finite, ?_⟩
      refine h_step_26222.congr fun n => ?_
      rw [tsum_fintype]
      show ‖p n‖ * (((Fintype.card σ : ℝ≥0) * s : ℝ≥0) : ℝ) ^ n =
        ∑ _w : Fin n → σ, ‖p n‖ * (s : ℝ) ^ n
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖c z‖ * (s : ℝ) ^ z.1) :=
      Summable.of_nonneg_of_le
        (fun z => mul_nonneg (norm_nonneg _) (pow_nonneg (NNReal.coe_nonneg s) _))
        (fun z => mul_le_mul_of_nonneg_right (norm_le_of_complex_lem_160 p z)
          (pow_nonneg (NNReal.coe_nonneg s) _)) hP
    refine ⟨fun α => ∑' b : ↥(aux_sym_4293 ⁻¹' ({α} : Set (σ →₀ ℕ))), c b,
      ⟨fun _ => s, fun _ => hs0, ?_⟩, ?_⟩
    · refine lt_of_le_of_lt ?_
        (lt_top_iff_ne_top.2 ((norm_ennreal_iff_of_complex_lem c s (fun z => z.1)).2 hc))
      rw [sum_eq_of_ennreal_nnreal_lem_7]
      unfold coeffSumDef_14
      refine ENNReal.tsum_le_tsum fun α => ?_
      calc (‖MvPowerSeries.coeff α
              (fun α => ∑' b : ↥(aux_sym_4293 ⁻¹' ({α} : Set (σ →₀ ℕ))), c b : MvPowerSeries σ ℂ)‖₊ :
              ℝ≥0∞) * wt (fun _ => s) α
          ≤ (∑' b : ↥(aux_sym_4293 ⁻¹' ({α} : Set (σ →₀ ℕ))), (‖c b‖₊ : ℝ≥0∞)) * wt (fun _ => s) α := by
            gcongr
            exact norm_ennreal_le_of_complex_lem_6 (fun b : ↥(aux_sym_4293 ⁻¹' ({α} : Set (σ →₀ ℕ))) => c b)
        _ = _ := by
            rw [← ENNReal.tsum_mul_right]
            refine tsum_congr fun b => ?_
            have hb : aux_sym_4293 (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
            have h2 := ennreal_nnreal_eq_lem_4 (σ := σ) s (b : Σ n : ℕ, (Fin n → σ))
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
      refine (aux_decl_49 c s hc x hxi).trans ?_
      exact tsum_congr fun n => (aux_decl_412 (p n) x).symm
  · rintro ⟨f, ⟨ρ, hρ, hfin⟩, hΦ⟩
    obtain ⟨s, hs0, h_step_3054⟩ : ∃ s : ℝ≥0, 0 < s ∧ ∀ i, s ≤ ρ i := by
      rcases isEmpty_or_nonempty σ with hσ | hσ
      · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
      · exact ⟨Finset.univ.inf' Finset.univ_nonempty ρ,
          (Finset.lt_inf'_iff _).2 fun i _ => hρ i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    have hE : ∑' z, (‖complexCoeffDef_7 f z‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ z.1 ≤ coeffSumDef_14 ρ f := by
      rw [sum_eq_of_ennreal_nnreal_lem_7]
      unfold coeffSumDef_14
      refine ENNReal.tsum_le_tsum fun α => ?_
      calc ∑' b : ↥(aux_sym_4293 ⁻¹' ({α} : Set (σ →₀ ℕ))),
            (‖complexCoeffDef_7 f b‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ (b : Σ n : ℕ, (Fin n → σ)).1
          = ∑' b : ↥(aux_sym_4293 ⁻¹' ({α} : Set (σ →₀ ℕ))),
              (‖complexCoeffDef_7 f b‖₊ : ℝ≥0∞) * wt (fun _ => s) α := by
            refine tsum_congr fun b => ?_
            have hb : aux_sym_4293 (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
            have h2 := ennreal_nnreal_eq_lem_4 (σ := σ) s (b : Σ n : ℕ, (Fin n → σ))
            rw [hb] at h2
            rw [h2]
        _ = (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt (fun _ => s) α := by
            rw [ENNReal.tsum_mul_right,
              sum_eq_lem_478 (fun z => (‖complexCoeffDef_7 f z‖₊ : ℝ≥0∞)) auxDef_5399 aux_eq_lem_9221
                (fun z hz => by simp [eq_zero_of_complex_lem_141 f z hz]) α]
            simp only [coeff_eq_of_complex_lem_4]
        _ ≤ _ := by
            gcongr
            exact aux_lem_11278 _ _ h_step_3054 α
    have hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖complexCoeffDef_7 f z‖ * (s : ℝ) ^ z.1) :=
      (norm_ennreal_iff_of_complex_lem (complexCoeffDef_7 f) s (fun z => z.1)).1 (ne_top_of_le_ne_top hfin.ne hE)
    have hpos : 0 < (complexSumDef_56 (complexCoeffDef_7 f)).radius :=
      lt_of_lt_of_le (ENNReal.coe_pos.2 hs0) (ennreal_nnreal_le_of_complex_lem (complexCoeffDef_7 f) s hc)
    have han := ((complexSumDef_56 (complexCoeffDef_7 f)).hasFPowerSeriesOnBall hpos).analyticAt
    refine han.congr ?_
    refine EventuallyEq.trans ?_ hΦ.symm
    filter_upwards [Metric.ball_mem_nhds (0 : σ → ℂ) (NNReal.coe_pos.2 hs0)] with x hx
    have hxi : ∀ i, ‖x i‖ ≤ (s : ℝ) := fun i =>
      le_trans (norm_le_pi_norm x i) (mem_ball_zero_iff.mp hx).le
    symm
    have h_step_36023 : ∀ α, MvPowerSeries.coeff α f =
        ∑' b : ↥(aux_sym_4293 ⁻¹' ({α} : Set (σ →₀ ℕ))), complexCoeffDef_7 f b := fun α => by
      rw [sum_eq_lem_478 (complexCoeffDef_7 f) auxDef_5399 aux_eq_lem_9221 (eq_zero_of_complex_lem_141 f) α, coeff_eq_of_complex_lem_4]
    calc ev f x = ∑' α : σ →₀ ℕ,
          (∑' b : ↥(aux_sym_4293 ⁻¹' ({α} : Set (σ →₀ ℕ))), complexCoeffDef_7 f b) • aux_decl_790 x α := by
          unfold ev aux_sym_6737
          exact tsum_congr fun α => by rw [h_step_36023 α]
      _ = _ := aux_decl_49 (complexCoeffDef_7 f) s hc x hxi
      _ = (complexSumDef_56 (complexCoeffDef_7 f)).sum x := tsum_congr fun n => (sum_prod_eq_of_complex_lem_11 (complexCoeffDef_7 f) n x).symm

def aux_sym_1384 : ℕ ≃ (Unit →₀ ℕ) where
  toFun n := Finsupp.single () n
  invFun α := α ()
  left_inv n := by simp
  right_inv α := Finsupp.ext fun u => by
    cases u
    simp

theorem coeff_finsupp_eq_of_complex_lem_2 (f : MvPowerSeries Unit ℂ) (t : ℂ) :
    ev f (fun _ => t) = ∑' n : ℕ, MvPowerSeries.coeff (Finsupp.single () n) f * t ^ n := by
  unfold ev aux_sym_6737
  rw [← aux_sym_1384.tsum_eq]
  refine tsum_congr fun n => ?_
  show MvPowerSeries.coeff (Finsupp.single () n) f • aux_decl_790 (fun _ => t) (Finsupp.single () n) = _
  simp [aux_decl_790]

theorem complex_coeff_lem_3 (f : MvPowerSeries Unit ℂ) (hf : f ∈ complexNnrealDef Unit) :
    HasFPowerSeriesAt (fun t : ℂ => ev f (fun _ => t))
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)) 0 := by
  obtain ⟨ρ, hρ, hfin⟩ := hf
  have hsum : Summable (fun n : ℕ =>
      ‖MvPowerSeries.coeff (Finsupp.single () n) f‖ * ((ρ ()) : ℝ) ^ n) := by
    refine (norm_ennreal_iff_of_complex_lem (fun n : ℕ => MvPowerSeries.coeff (Finsupp.single () n) f) (ρ ())
      (fun n => n)).mp ?_
    refine ne_of_eq_of_ne ?_ hfin.ne
    unfold coeffSumDef_14
    rw [← aux_sym_1384.tsum_eq]
    refine tsum_congr fun n => ?_
    show _ = (‖MvPowerSeries.coeff (Finsupp.single () n) f‖₊ : ℝ≥0∞) * wt ρ (Finsupp.single () n)
    simp [wt]
  have h_step_3470 : ((ρ ()) : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ
      (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).radius := by
    refine FormalMultilinearSeries.le_radius_of_summable _ ?_
    simpa [FormalMultilinearSeries.ofScalars_norm] using hsum
  have hpos : 0 < (FormalMultilinearSeries.ofScalars ℂ
      (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).radius :=
    lt_of_lt_of_le (ENNReal.coe_pos.2 (hρ ())) h_step_3470
  have h := ((FormalMultilinearSeries.ofScalars ℂ
    (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).hasFPowerSeriesOnBall
      hpos).hasFPowerSeriesAt
  refine h.congr (Eventually.of_forall fun t => ?_)
  show (FormalMultilinearSeries.ofScalars ℂ
    (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).sum t = ev f (fun _ => t)
  rw [coeff_finsupp_eq_of_complex_lem_2]
  unfold FormalMultilinearSeries.sum
  refine tsum_congr fun n => ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

theorem aux_lem_18094 : aux_sym_2662.B.nhdsDef := by
  intro f hf g hg hfg
  have hL : Tendsto (fun t : ℂ => (fun _ : Unit => t)) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℂ => (fun _ : Unit => t)) :=
      continuous_pi fun _ => continuous_id
    exact hcont.tendsto 0
  have h1 := complex_coeff_lem_3 f hf
  have h2 := complex_coeff_lem_3 g hg
  have h_step_48525 := h1.congr (hfg.comp_tendsto hL)
  have heq := h_step_48525.eq_formalMultilinearSeries h2
  refine MvPowerSeries.ext fun α => ?_
  have hα : α = Finsupp.single () (α ()) := Finsupp.ext fun u => by
    cases u
    simp
  have h3 := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p (α ()) (fun _ => 1)) heq
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at h3
  rw [hα]
  exact h3

end

end aux_sym_2662.B.ComplexTendstoNs
