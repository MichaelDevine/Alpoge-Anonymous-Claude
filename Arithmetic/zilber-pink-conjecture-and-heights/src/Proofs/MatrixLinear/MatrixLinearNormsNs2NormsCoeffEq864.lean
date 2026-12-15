import Mathlib
import Proofs.PolynomialRings.BProd94

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.B.MatrixLinearNormsNs2

open scoped NNReal ENNReal Topology
open Filter TensorLiouvilleNs66.B

noncomputable section

section Norms

variable {σ : Type} [Fintype σ]

theorem coeff_eq_lem_864 (F : (σ →₀ ℕ) → ℂ) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (F : MvPowerSeries σ ℂ) = F n := rfl

theorem matrix_linear_eq_lem_10114 (ρ : σ → ℝ≥0) : wt ρ 0 = 1 := by simp [wt]

theorem matrix_linear_ne_zero_lem_758 (ρ : σ → ℝ≥0) (a b : σ →₀ ℕ) : wt ρ (a + b) = wt ρ a * wt ρ b := by
  simp [wt, pow_add, Finset.prod_mul_distrib]

theorem matrix_linear_ne_zero_lem_796 {ρ : σ → ℝ≥0} (hρ : IsPolynomialRingsLtPred8 ρ) (a : σ →₀ ℕ) : wt ρ a ≠ 0 := by
  unfold wt
  refine Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ?_
  exact_mod_cast (hρ i).ne'

theorem prod_ne_lem_2 (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) : wt ρ a ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

theorem prod_eq_lem_290 (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) :
    wt ρ a = ((∏ i, ρ i ^ a i : ℝ≥0) : ℝ≥0∞) := by
  simp [wt]

theorem coeff_norm_le_lem_14 (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α ≤ coeffNormSumDef_2 ρ f :=
  ENNReal.le_tsum (f := fun α => (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α) α

theorem matrix_linear_lt_lem_328 {x w y : ℝ≥0∞} (hw : w ≠ 0) (h : x * w ≤ y) (hy : y < ⊤) : x < ⊤ := by
  by_contra hx
  rw [not_lt, top_le_iff] at hx
  rw [hx, ENNReal.top_mul hw] at h
  exact hy.ne (top_le_iff.1 h)

theorem matrix_linear_eq_lem_7812 (ha : NormStruct24) (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) :
    coeffNormSumDef_2 ρ (-f) = coeffNormSumDef_2 ρ f := by
  have := (ha σ ρ f 0 (-1)).2.1
  rw [neg_one_smul] at this
  simpa using this

theorem matrix_linear_le_lem_2258 (ha : NormStruct24) (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ) :
    coeffNormSumDef_2 ρ (f - g) ≤ coeffNormSumDef_2 ρ f + coeffNormSumDef_2 ρ g := by
  rw [sub_eq_add_neg, ← matrix_linear_eq_lem_7812 ha ρ g]
  exact (ha σ ρ f (-g) 0).1

theorem sum_le_lem_1340 (ha : NormStruct24) {ι : Type} (ρ : σ → ℝ≥0) (s : Finset ι)
    (F : ι → MvPowerSeries σ ℂ) : coeffNormSumDef_2 ρ (∑ i ∈ s, F i) ≤ ∑ i ∈ s, coeffNormSumDef_2 ρ (F i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [TensorLiouvilleNs66.B.mvpoly_poly_supp_ne_zero_lem_2]
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    calc coeffNormSumDef_2 ρ (F i + ∑ j ∈ s, F j) ≤ coeffNormSumDef_2 ρ (F i) + coeffNormSumDef_2 ρ (∑ j ∈ s, F j) :=
          (ha σ ρ _ _ 0).1
      _ ≤ _ := by gcongr

theorem norm_eq_lem_300 (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) (c : ℂ) :
    coeffNormSumDef_2 ρ (MvPowerSeries.monomial α c) = (‖c‖₊ : ℝ≥0∞) * wt ρ α := by
  classical
  unfold coeffNormSumDef_2
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro β hβ
    simp [MvPowerSeries.coeff_monomial, hβ]

theorem matrix_linear_mem_lem_1820 {ρ : σ → ℝ≥0} (hρ : IsPolynomialRingsLtPred8 ρ) {f : MvPowerSeries σ ℂ} (hf : coeffNormSumDef_2 ρ f < ⊤) :
    f ∈ IsAbsExistsPred254 σ := ⟨ρ, hρ, hf⟩

theorem matrix_linear_mem_lem_2524 : IsPolynomialRingsLtPred8 (fun _ : σ => (1 : ℝ≥0)) := fun _ => one_pos

theorem matrix_linear_mem_lem_2256 (α : σ →₀ ℕ) (c : ℂ) : MvPowerSeries.monomial α c ∈ IsAbsExistsPred254 σ :=
  matrix_linear_mem_lem_1820 matrix_linear_mem_lem_2524 (by
    rw [norm_eq_lem_300]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.2 (prod_ne_lem_2 _ _)))

theorem matrix_linear_mem_lem_1330 : (0 : MvPowerSeries σ ℂ) ∈ IsAbsExistsPred254 σ :=
  matrix_linear_mem_lem_1820 matrix_linear_mem_lem_2524 (by simp [TensorLiouvilleNs66.B.mvpoly_poly_supp_ne_zero_lem_2])

theorem matrix_linear_mem_lem_1036 : (1 : MvPowerSeries σ ℂ) ∈ IsAbsExistsPred254 σ := by
  rw [← MvPowerSeries.monomial_zero_one]
  exact matrix_linear_mem_lem_2256 0 1

theorem matrix_linear_eq_lem_6766 {ρ ρ' : σ → ℝ≥0} (h : IsPolynomialRingsLtPred8 ρ) (h' : IsPolynomialRingsLtPred8 ρ') :
    IsPolynomialRingsLtPred8 (fun i => min (ρ i) (ρ' i)) := fun i => lt_min (h i) (h' i)

theorem matrix_linear_mem_lem_442 (ha : NormStruct24) (hc : PolynomialRingsStruct418) {f g : MvPowerSeries σ ℂ} (hf : f ∈ IsAbsExistsPred254 σ)
    (hg : g ∈ IsAbsExistsPred254 σ) : f + g ∈ IsAbsExistsPred254 σ := by
  obtain ⟨ρ, hρ, h_step_hyp_30334⟩ := hf
  obtain ⟨ρ', h_le_hyp_10960, h_le_hyp_3138⟩ := hg
  refine matrix_linear_mem_lem_1820 (matrix_linear_eq_lem_6766 hρ h_le_hyp_10960)
    (lt_of_le_of_lt (ha σ _ f g 0).1 (ENNReal.add_lt_top.2 ⟨?_, ?_⟩))
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ (fun i => min_le_left _ _) f) h_step_hyp_30334
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ' (fun i => min_le_right _ _) g) h_le_hyp_3138

theorem matrix_linear_mem_lem_1290 (hb : PolynomialRingsStruct182) (hc : PolynomialRingsStruct418) {f g : MvPowerSeries σ ℂ} (hf : f ∈ IsAbsExistsPred254 σ)
    (hg : g ∈ IsAbsExistsPred254 σ) : f * g ∈ IsAbsExistsPred254 σ := by
  obtain ⟨ρ, hρ, h_step_hyp_30334⟩ := hf
  obtain ⟨ρ', h_le_hyp_10960, h_le_hyp_3138⟩ := hg
  refine matrix_linear_mem_lem_1820 (matrix_linear_eq_lem_6766 hρ h_le_hyp_10960)
    (lt_of_le_of_lt (hb σ _ f g) (ENNReal.mul_lt_top ?_ ?_))
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ (fun i => min_le_left _ _) f) h_step_hyp_30334
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ' (fun i => min_le_right _ _) g) h_le_hyp_3138

theorem matrix_linear_mem_lem_960 (ha : NormStruct24) {f : MvPowerSeries σ ℂ} (hf : f ∈ IsAbsExistsPred254 σ) : -f ∈ IsAbsExistsPred254 σ := by
  obtain ⟨ρ, hρ, h_step_hyp_30334⟩ := hf
  exact matrix_linear_mem_lem_1820 hρ (by rwa [matrix_linear_eq_lem_7812 ha])

theorem matrix_linear_mem_lem_2236 (ha : NormStruct24) (hc : PolynomialRingsStruct418) {f g : MvPowerSeries σ ℂ} (hf : f ∈ IsAbsExistsPred254 σ)
    (hg : g ∈ IsAbsExistsPred254 σ) : f - g ∈ IsAbsExistsPred254 σ := by
  rw [sub_eq_add_neg]
  exact matrix_linear_mem_lem_442 ha hc hf (matrix_linear_mem_lem_960 ha hg)

def matrixLinearDef_1202 (ha : NormStruct24) (hb : PolynomialRingsStruct182) (hc : PolynomialRingsStruct418) (σ : Type) [Fintype σ] :
    Subring (MvPowerSeries σ ℂ) where
  carrier := IsAbsExistsPred254 σ
  mul_mem' := matrix_linear_mem_lem_1290 hb hc
  one_mem' := matrix_linear_mem_lem_1036
  add_mem' := matrix_linear_mem_lem_442 ha hc
  zero_mem' := matrix_linear_mem_lem_1330
  neg_mem' := matrix_linear_mem_lem_960 ha

theorem matrix_linear_iff_lem_118 (ha : NormStruct24) (hb : PolynomialRingsStruct182) (hc : PolynomialRingsStruct418) {x : MvPowerSeries σ ℂ} :
    x ∈ matrixLinearDef_1202 ha hb hc σ ↔ x ∈ IsAbsExistsPred254 σ := Iff.rfl

end Norms

section Order

variable {σ : Type} [Fintype σ]

def CoreArithmeticInjNs2 (σ : Type) [Fintype σ] (i : σ) : ℕ := Nat.nth Nat.Prime (Fintype.equivFin σ i)

theorem prime_inj_eq_lem (i : σ) : (CoreArithmeticInjNs2 σ i).Prime := Nat.prime_nth_prime _

theorem inj_eq_lem_80 : Function.Injective (CoreArithmeticInjNs2 σ) := by
  intro i j h
  have := Nat.nth_injective (by exact Nat.infinite_setOfPred_prime) h
  exact (Fintype.equivFin σ).injective (Fin.ext this)

def CoreArithmeticNs3504 (α : σ →₀ ℕ) : ℕ := ∏ i, CoreArithmeticInjNs2 σ i ^ α i

theorem matrix_linear_lt_lem_468 (α : σ →₀ ℕ) : 0 < CoreArithmeticNs3504 α :=
  Finset.prod_pos fun i _ => pow_pos (prime_inj_eq_lem i).pos _

theorem matrix_linear_eq_lem_9226 (α : σ →₀ ℕ) (i : σ) : (CoreArithmeticNs3504 α).factorization (CoreArithmeticInjNs2 σ i) = α i := by
  classical
  unfold CoreArithmeticNs3504
  rw [Nat.factorization_prod fun j _ => pow_ne_zero _ (prime_inj_eq_lem j).ne_zero,
    Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [Nat.factorization_pow, (prime_inj_eq_lem i).factorization]
    simp
  · intro j _ hj
    rw [Nat.factorization_pow, (prime_inj_eq_lem j).factorization]
    simp [Finsupp.single_apply, inj_eq_lem_80.ne hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem inj_eq_lem_72 : Function.Injective (CoreArithmeticNs3504 (σ := σ)) := fun a b h =>
  Finsupp.ext fun i => by rw [← matrix_linear_eq_lem_9226 a i, ← matrix_linear_eq_lem_9226 b i, h]

open Classical in
def IsCoeffAbsExistsPred4 (f : MvPowerSeries σ ℂ) : σ →₀ ℕ :=
  if h : ∃ α, MvPowerSeries.coeff α f ≠ 0 then
    Function.argminOn CoreArithmeticNs3504 {α | MvPowerSeries.coeff α f ≠ 0} h else 0

theorem coeff_exists_lem_36 {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) :
    ∃ α, MvPowerSeries.coeff α f ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (MvPowerSeries.ext fun n => by simp [h n])

theorem coeff_ne_zero_lem_40 {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) : MvPowerSeries.coeff (IsCoeffAbsExistsPred4 f) f ≠ 0 := by
  have h := coeff_exists_lem_36 hf
  unfold IsCoeffAbsExistsPred4
  rw [dif_pos h]
  exact Function.argminOn_mem CoreArithmeticNs3504 {α | MvPowerSeries.coeff α f ≠ 0} h

theorem matrix_linear_lt_of_coeff_lem_2 {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) {α : σ →₀ ℕ}
    (hα : MvPowerSeries.coeff α f ≠ 0) (coeff_ne_zero_of_val_lem : α ≠ IsCoeffAbsExistsPred4 f) : CoreArithmeticNs3504 (IsCoeffAbsExistsPred4 f) < CoreArithmeticNs3504 α := by
  have h := coeff_exists_lem_36 hf
  have hle : CoreArithmeticNs3504 (IsCoeffAbsExistsPred4 f) ≤ CoreArithmeticNs3504 α := by
    unfold IsCoeffAbsExistsPred4
    rw [dif_pos h]
    exact not_lt.1 (Function.not_lt_argminOn CoreArithmeticNs3504 {α | MvPowerSeries.coeff α f ≠ 0} hα)
  exact lt_of_le_of_ne hle fun e => coeff_ne_zero_of_val_lem (inj_eq_lem_72 e).symm

end Order

section Weights

variable {σ : Type} [Fintype σ]

def matrixLinearDef_666 (σ : Type) [Fintype σ] (s : ℕ) : σ → ℝ≥0 := fun i => ((CoreArithmeticInjNs2 σ i : ℝ≥0) ^ s)⁻¹

theorem matrix_linear_lt_lem_340 (s : ℕ) : IsPolynomialRingsLtPred8 (matrixLinearDef_666 σ s) := fun i => by
  unfold matrixLinearDef_666
  have : (0 : ℝ≥0) < (CoreArithmeticInjNs2 σ i : ℝ≥0) := by exact_mod_cast (prime_inj_eq_lem i).pos
  positivity

theorem matrix_linear_eq_lem_7962 (s : ℕ) (α : σ →₀ ℕ) :
    wt (matrixLinearDef_666 σ s) α = ((((CoreArithmeticNs3504 α : ℕ) : ℝ≥0) ^ s)⁻¹ : ℝ≥0) := by
  rw [prod_eq_lem_290]
  congr 1
  unfold matrixLinearDef_666 CoreArithmeticNs3504
  rw [Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.cast_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]

theorem matrix_linear_le_lem_698 (s : ℕ) (i : σ) : matrixLinearDef_666 σ s i ≤ (2⁻¹ : ℝ≥0) ^ s := by
  unfold matrixLinearDef_666
  rw [inv_pow]
  have h2 : (2 : ℝ≥0) ≤ (CoreArithmeticInjNs2 σ i : ℝ≥0) := by exact_mod_cast (prime_inj_eq_lem i).two_le
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h2 s)

theorem tendsto_eventually_lem_4 (ε : ℝ≥0) (hε : 0 < ε) : ∀ᶠ s in atTop, ∀ i, matrixLinearDef_666 σ s i < ε := by
  have ht : Tendsto (fun s : ℕ => (2⁻¹ : ℝ≥0) ^ s) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with s hs i
  exact lt_of_le_of_lt (matrix_linear_le_lem_698 s i) hs

theorem matrix_linear_eventually_lem_36 (hc : PolynomialRingsStruct418) (t : MvPowerSeries σ ℂ) (ht : t ∈ IsAbsExistsPred254 σ) :
    ∀ᶠ s in atTop, coeffNormSumDef_2 (matrixLinearDef_666 σ s) t < ⊤ := by
  obtain ⟨ρ, hρ, hfin⟩ := ht
  have : ∀ᶠ s in atTop, ∀ i, matrixLinearDef_666 σ s i ≤ ρ i :=
    Filter.eventually_all.2 fun i => (tendsto_eventually_lem_4 (ρ i) (hρ i)).mono fun s hs => (hs i).le
  filter_upwards [this] with s hs
  exact lt_of_le_of_lt (hc σ _ _ hs t) hfin

end Weights

section CombinatoricsGraphNs888

variable {σ : Type} [Fintype σ]

theorem matrix_linear_eventually_of_coeff_lem (ha : NormStruct24) (hc : PolynomialRingsStruct418) (g : MvPowerSeries σ ℂ) (hg : g ∈ IsAbsExistsPred254 σ)
    (a : σ →₀ ℕ) (h1 : MvPowerSeries.coeff a g = 1)
    (hlt : ∀ α, α ≠ a → MvPowerSeries.coeff α g ≠ 0 → CoreArithmeticNs3504 a < CoreArithmeticNs3504 α) :
    ∀ᶠ s in atTop, coeffNormSumDef_2 (matrixLinearDef_666 σ s) (g - MvPowerSeries.monomial a 1) ≤ wt (matrixLinearDef_666 σ s) a / 2 := by
  classical
  set u := g - MvPowerSeries.monomial a (1 : ℂ) with h_step_hyp_27284
  have hu : ∀ α, MvPowerSeries.coeff α u ≠ 0 → CoreArithmeticNs3504 a + 1 ≤ CoreArithmeticNs3504 α := by
    intro α hα
    by_cases hαa : α = a
    · subst hαa
      simp [u, h1, MvPowerSeries.coeff_monomial] at hα
    · have : MvPowerSeries.coeff α g ≠ 0 := by
        simpa [u, MvPowerSeries.coeff_monomial, hαa] using hα
      exact hlt α hαa this
  obtain ⟨s₀, hs₀⟩ := (matrix_linear_eventually_lem_36 hc u (matrix_linear_mem_lem_2236 ha hc hg (matrix_linear_mem_lem_2256 a 1))).exists
  set M : ℝ≥0 := (coeffNormSumDef_2 (matrixLinearDef_666 σ s₀) u).toNNReal with hM
  have h_step_hyp_49394 : coeffNormSumDef_2 (matrixLinearDef_666 σ s₀) u = (M : ℝ≥0∞) := (ENNReal.coe_toNNReal hs₀.ne).symm
  set c : ℝ≥0 := ((CoreArithmeticNs3504 a : ℕ) : ℝ≥0) with h_step_hyp_13634
  have hc0 : 0 < c := by
    simp only [c]
    exact_mod_cast matrix_linear_lt_lem_468 a
  set d : ℝ≥0 := c + 1 with h_abs_hyp_130
  have hbound : ∀ t : ℕ, coeffNormSumDef_2 (matrixLinearDef_666 σ (s₀ + t)) u ≤
      (M : ℝ≥0∞) * (((d ^ t)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    intro t
    rw [← h_step_hyp_49394]
    unfold coeffNormSumDef_2
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun α => ?_
    by_cases hα : MvPowerSeries.coeff α u = 0
    · simp [hα]
    · rw [mul_assoc]
      gcongr
      rw [matrix_linear_eq_lem_7962, matrix_linear_eq_lem_7962, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
      have hN : d ≤ ((CoreArithmeticNs3504 α : ℕ) : ℝ≥0) := by
        have := hu α hα
        simp only [d, c]
        exact_mod_cast this
      rw [pow_add, mul_inv]
      gcongr
  have hr : 1 < d / c := by
    rw [one_lt_div hc0]
    exact lt_add_one c
  have hT : ∀ᶠ t in atTop, 2 * M * c ^ s₀ ≤ (d / c) ^ t :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).eventually_ge_atTop _
  have hT' : ∀ᶠ s in atTop, 2 * M * c ^ s₀ ≤ (d / c) ^ (s - s₀) :=
    (tendsto_sub_atTop_nat s₀).eventually hT
  filter_upwards [hT', eventually_ge_atTop s₀] with s hs1 det_eq_lem_132
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le det_eq_lem_132
  rw [Nat.add_sub_cancel_left] at hs1
  refine (hbound t).trans ?_
  rw [matrix_linear_eq_lem_7962, ← ENNReal.coe_mul, show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl,
    ← ENNReal.coe_div two_ne_zero, ENNReal.coe_le_coe]
  rw [div_pow, le_div_iff₀ (pow_pos hc0 t)] at hs1
  have hdt : 0 < d ^ t := by positivity
  have hc' : c ≠ 0 := hc0.ne'
  rw [← div_eq_mul_inv, div_le_iff₀ hdt]
  calc M = 2 * M * c ^ (s₀ + t) * ((c ^ (s₀ + t))⁻¹ / 2) := by field_simp
    _ ≤ d ^ t * ((c ^ (s₀ + t))⁻¹ / 2) := by
        gcongr
        rw [pow_add, ← mul_assoc]
        exact hs1
    _ = (c ^ (s₀ + t))⁻¹ / 2 * d ^ t := mul_comm _ _

end CombinatoricsGraphNs888

section Basis

variable {σ : Type} [Fintype σ]

theorem coeff_eq_lem_652 (c : ℂ) (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    MvPowerSeries.coeff α (MvPowerSeries.monomial 0 c * f) = c * MvPowerSeries.coeff α f := by
  rw [MvPowerSeries.coeff_monomial_mul]
  simp

theorem coeff_exists_of_ideal_lem (ha : NormStruct24) (hb : PolynomialRingsStruct182) (hc : PolynomialRingsStruct418) (I : Ideal (matrixLinearDef_1202 ha hb hc σ)) :
    ∃ (A : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → MvPowerSeries σ ℂ),
      (∀ a ∈ A, ∃ hg : g a ∈ IsAbsExistsPred254 σ, (⟨g a, hg⟩ : matrixLinearDef_1202 ha hb hc σ) ∈ I) ∧
      (∀ a ∈ A, MvPowerSeries.coeff a (g a) = 1 ∧
        ∀ α, α ≠ a → MvPowerSeries.coeff α (g a) ≠ 0 → CoreArithmeticNs3504 a < CoreArithmeticNs3504 α) ∧
      ∀ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 → ∃ a ∈ A, a ≤ IsCoeffAbsExistsPred4 (f : MvPowerSeries σ ℂ) := by
  classical
  let E : Set (σ →₀ ℕ) :=
    {e | ∃ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 ∧ IsCoeffAbsExistsPred4 (f : MvPowerSeries σ ℂ) = e}
  let Mi : Set (σ →₀ ℕ) := {e | Minimal (· ∈ E) e}
  have h_step_hyp_8742 : E.IsPWO := Set.isPWO_of_wellQuasiOrderedLE E
  have h_finite_hyp_34 : Mi.Finite := by
    have hanti : IsAntichain (· ≤ ·) Mi := by
      intro x hx y hy coeff_ne_zero_of_val_lem hle
      exact coeff_ne_zero_of_val_lem (le_antisymm hle (hy.2 hx.1 hle))
    exact WellQuasiOrderedLE.finite_of_isAntichain hanti
  let pick : (σ →₀ ℕ) → matrixLinearDef_1202 ha hb hc σ := fun e => if he : e ∈ E then Classical.choose he else 0
  have h_mem_hyp_3572 : ∀ e ∈ E, pick e ∈ I ∧ (pick e : MvPowerSeries σ ℂ) ≠ 0 ∧
      IsCoeffAbsExistsPred4 (pick e : MvPowerSeries σ ℂ) = e := by
    intro e he
    simp only [pick, dif_pos he]
    exact Classical.choose_spec he
  let g : (σ →₀ ℕ) → MvPowerSeries σ ℂ := fun e =>
    MvPowerSeries.monomial 0 ((MvPowerSeries.coeff e (pick e : MvPowerSeries σ ℂ))⁻¹) *
      (pick e : MvPowerSeries σ ℂ)
  refine ⟨h_finite_hyp_34.toFinset, g, ?_, ?_, ?_⟩
  · intro a h_le_hyp_12114
    have h_mem_hyp_4078 : a ∈ E := ((Set.Finite.mem_toFinset h_finite_hyp_34).1 h_le_hyp_12114).1
    refine ⟨matrix_linear_mem_lem_1290 hb hc (matrix_linear_mem_lem_2256 _ _) (pick a).2, ?_⟩
    have : (⟨g a, matrix_linear_mem_lem_1290 hb hc (matrix_linear_mem_lem_2256 _ _) (pick a).2⟩ : matrixLinearDef_1202 ha hb hc σ) =
        ⟨MvPowerSeries.monomial 0 ((MvPowerSeries.coeff a (pick a : MvPowerSeries σ ℂ))⁻¹),
          matrix_linear_mem_lem_2256 _ _⟩ * pick a := rfl
    rw [this]
    exact I.mul_mem_left _ (h_mem_hyp_3572 a h_mem_hyp_4078).1
  · intro a h_le_hyp_12114
    have h_mem_hyp_4078 : a ∈ E := ((Set.Finite.mem_toFinset h_finite_hyp_34).1 h_le_hyp_12114).1
    obtain ⟨-, coeff_ne_zero_of_val_lem, h_step_hyp_39866⟩ := h_mem_hyp_3572 a h_mem_hyp_4078
    have hmem := coeff_ne_zero_lem_40 coeff_ne_zero_of_val_lem
    rw [h_step_hyp_39866] at hmem
    refine ⟨?_, ?_⟩
    · simp only [g]
      rw [coeff_eq_lem_652, inv_mul_cancel₀ hmem]
    · intro α hαa hα
      simp only [g] at hα
      rw [coeff_eq_lem_652] at hα
      have hα' : MvPowerSeries.coeff α (pick a : MvPowerSeries σ ℂ) ≠ 0 := right_ne_zero_of_mul hα
      have := matrix_linear_lt_of_coeff_lem_2 coeff_ne_zero_of_val_lem hα' (by rw [h_step_hyp_39866]; exact hαa)
      rwa [h_step_hyp_39866] at this
  · intro f hf core_arithmetic_eq_zero_lem_46
    have hE : IsCoeffAbsExistsPred4 (f : MvPowerSeries σ ℂ) ∈ E := ⟨f, hf, core_arithmetic_eq_zero_lem_46, rfl⟩
    obtain ⟨m, hm, artin_galois_exists_of_submodule_matrix_lem⟩ := h_step_hyp_8742.exists_le_minimal hE
    exact ⟨m, (Set.Finite.mem_toFinset h_finite_hyp_34).2 artin_galois_exists_of_submodule_matrix_lem, hm⟩

theorem ideal_coeff_exists_lem {x : ℝ≥0∞} (hx : x < ⊤) : 2 * x < ⊤ :=
  ENNReal.mul_lt_top (by simp) hx

theorem matrix_linear_eventually_of_ideal_coeff_lem (ha : NormStruct24) (hb : PolynomialRingsStruct182) (hc : PolynomialRingsStruct418) (h4 : ArtinGaloisNs1758) (I : Ideal (matrixLinearDef_1202 ha hb hc σ))
    (A : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → MvPowerSeries σ ℂ)
    (h_exists_hyp_126 : ∀ a ∈ A, ∃ hg : g a ∈ IsAbsExistsPred254 σ, (⟨g a, hg⟩ : matrixLinearDef_1202 ha hb hc σ) ∈ I)
    (hlead : ∀ a ∈ A, MvPowerSeries.coeff a (g a) = 1 ∧
      ∀ α, α ≠ a → MvPowerSeries.coeff α (g a) ≠ 0 → CoreArithmeticNs3504 a < CoreArithmeticNs3504 α)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 → ∃ a ∈ A, a ≤ IsCoeffAbsExistsPred4 (f : MvPowerSeries σ ℂ)) :
    ∀ᶠ s in atTop, ∀ f ∈ I, coeffNormSumDef_2 (matrixLinearDef_666 σ s) (f : MvPowerSeries σ ℂ) < ⊤ →
      ∃ q : A → MvPowerSeries σ ℂ, (∀ a, q a ∈ IsAbsExistsPred254 σ) ∧
        (f : MvPowerSeries σ ℂ) = ∑ a, q a * g a ∧
        ∑ a, coeffNormSumDef_2 (matrixLinearDef_666 σ s) (q a) * wt (matrixLinearDef_666 σ s) (a : σ →₀ ℕ) ≤
          2 * coeffNormSumDef_2 (matrixLinearDef_666 σ s) (f : MvPowerSeries σ ℂ) := by
  classical
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ s in atTop, ∀ a : A,
      coeffNormSumDef_2 (matrixLinearDef_666 σ s) (g a - MvPowerSeries.monomial (a : σ →₀ ℕ) 1) ≤
        wt (matrixLinearDef_666 σ s) (a : σ →₀ ℕ) / 2 :=
    Filter.eventually_all.2 fun a =>
      matrix_linear_eventually_of_coeff_lem ha hc (g a) (h_exists_hyp_126 a a.2).1 a (hlead a a.2).1 (hlead a a.2).2
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with s hs
  intro f hfI hfin
  obtain ⟨h, r, hfr, hbound, h_eq_hyp_310⟩ := h4 σ A (matrixLinearDef_666 σ s) (matrix_linear_lt_lem_340 s) (fun a => (a : σ →₀ ℕ))
    (fun a => g a - MvPowerSeries.monomial (a : σ →₀ ℕ) 1) hs (f : MvPowerSeries σ ℂ) hfin
  have h_sum_eq_hyp_18 : (f : MvPowerSeries σ ℂ) = ∑ a, h a * g a + r := by
    simpa only [add_sub_cancel] using hfr
  have h_mem_hyp_128 : ∀ a, h a ∈ IsAbsExistsPred254 σ := by
    intro a
    refine matrix_linear_mem_lem_1820 (matrix_linear_lt_lem_340 s) (matrix_linear_lt_lem_328 (matrix_linear_ne_zero_lem_796 (matrix_linear_lt_lem_340 s) (a : σ →₀ ℕ)) ?_
      (ideal_coeff_exists_lem hfin))
    exact le_trans (Finset.single_le_sum (f := fun a => coeffNormSumDef_2 (matrixLinearDef_666 σ s) (h a) *
      wt (matrixLinearDef_666 σ s) (a : σ →₀ ℕ)) (fun _ _ => zero_le) (Finset.mem_univ a)) hbound
  let rr : matrixLinearDef_1202 ha hb hc σ := f - ∑ a, (⟨h a, (matrix_linear_iff_lem_118 ha hb hc).2 (h_mem_hyp_128 a)⟩ : matrixLinearDef_1202 ha hb hc σ) *
    ⟨g a, (matrix_linear_iff_lem_118 ha hb hc).2 (h_exists_hyp_126 a a.2).1⟩
  have h_mem_hyp_4044 : rr ∈ I :=
    I.sub_mem hfI (I.sum_mem fun a _ => I.mul_mem_left _ (h_exists_hyp_126 a a.2).2)
  have h_eq_hyp_2206 : (rr : MvPowerSeries σ ℂ) = r := by
    simp only [rr]
    push_cast
    rw [h_sum_eq_hyp_18]
    ring
  have hr0 : r = 0 := by
    by_contra hr
    obtain ⟨a, h_le_hyp_12114, hle⟩ := artin_galois_exists_of_submodule_matrix_lem rr h_mem_hyp_4044 (by rw [h_eq_hyp_2206]; exact hr)
    rw [h_eq_hyp_2206] at hle
    exact h_eq_hyp_310 (IsCoeffAbsExistsPred4 r) (coeff_ne_zero_lem_40 hr) ⟨a, h_le_hyp_12114⟩ hle
  exact ⟨h, h_mem_hyp_128, by rw [h_sum_eq_hyp_18, hr0, add_zero], hbound⟩

end Basis

section MatrixLinearNs1214

theorem matrix_linear_eq_lem_8612 (ha : NormStruct24) (hb : PolynomialRingsStruct182) (hc : PolynomialRingsStruct418) (h4 : ArtinGaloisNs1758) : SumStruct74 := by
  intro σ K _ _ J _ a h_mem_hyp_1278 ε hε
  classical
  let a' : ∀ k, J k → matrixLinearDef_1202 ha hb hc σ := fun k j => ⟨a k j, (matrix_linear_iff_lem_118 ha hb hc).2 (h_mem_hyp_1278 k j)⟩
  let I : K → Ideal (matrixLinearDef_1202 ha hb hc σ) := fun k => Ideal.span (Set.range (a' k))
  choose A g h_exists_hyp_126 hlead artin_galois_exists_of_submodule_matrix_lem using fun k => coeff_exists_of_ideal_lem ha hb hc (I k)
  have hcx : ∀ k (e : A k), ∃ c : J k → matrixLinearDef_1202 ha hb hc σ,
      ∑ j, c j * a' k j = ⟨g k e, (matrix_linear_iff_lem_118 ha hb hc).2 (h_exists_hyp_126 k e e.2).1⟩ :=
    fun k e => (Ideal.mem_span_range_iff_exists_fun).1 (h_exists_hyp_126 k e e.2).2
  choose c h_step_hyp_54984 using hcx
  have E2 := Filter.eventually_all.2 fun k =>
    matrix_linear_eventually_of_ideal_coeff_lem ha hb hc h4 (I k) (A k) (g k) (h_exists_hyp_126 k) (hlead k) (artin_galois_exists_of_submodule_matrix_lem k)
  have PolynomialRingsNs606 : ∀ᶠ s in atTop, ∀ k (e : A k) (j : J k),
      coeffNormSumDef_2 (matrixLinearDef_666 σ s) (c k e j : MvPowerSeries σ ℂ) < ⊤ :=
    Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun e =>
      Filter.eventually_all.2 fun j => matrix_linear_eventually_lem_36 hc _ (c k e j).2
  obtain ⟨s, hs1, det_eq_lem_132, h_le_hyp_13608⟩ := ((tendsto_eventually_lem_4 (σ := σ) ε hε).and (E2.and PolynomialRingsNs606)).exists
  set ρ := matrixLinearDef_666 σ s with hρ
  let d : ∀ k, A k → J k → ℝ≥0 := fun k e j =>
    (2 * coeffNormSumDef_2 ρ (c k e j : MvPowerSeries σ ℂ) / wt ρ (e : σ →₀ ℕ)).toNNReal
  have hd : ∀ k e j, ((d k e j : ℝ≥0) : ℝ≥0∞) =
      2 * coeffNormSumDef_2 ρ (c k e j : MvPowerSeries σ ℂ) / wt ρ (e : σ →₀ ℕ) := by
    intro k e j
    exact ENNReal.coe_toNNReal
      (ENNReal.div_lt_top (ideal_coeff_exists_lem (h_le_hyp_13608 k e j)).ne (matrix_linear_ne_zero_lem_796 (matrix_linear_lt_lem_340 s) _)).ne
  refine ⟨ρ, matrix_linear_lt_lem_340 s, hs1, ∑ k, ∑ e : A k, ∑ j, d k e j, ?_⟩
  intro k f hf h_diff_hyp_22
  have h_mem_hyp_1946 : f ∈ IsAbsExistsPred254 σ := matrix_linear_mem_lem_1820 (matrix_linear_lt_lem_340 s) hf
  have hfI : (⟨f, (matrix_linear_iff_lem_118 ha hb hc).2 h_mem_hyp_1946⟩ : matrixLinearDef_1202 ha hb hc σ) ∈ I k := by
    obtain ⟨h, h_mem_hyp_128, hfh⟩ := h_diff_hyp_22
    rw [Ideal.mem_span_range_iff_exists_fun]
    refine ⟨fun j => ⟨h j, (matrix_linear_iff_lem_118 ha hb hc).2 (h_mem_hyp_128 j)⟩, Subtype.ext ?_⟩
    simp only [a']
    push_cast
    exact hfh.symm
  obtain ⟨q, h_poly_hyp_98, hfq, hqb⟩ := det_eq_lem_132 k _ hfI hf
  have hg : ∀ e : A k, g k e = ∑ j, (c k e j : MvPowerSeries σ ℂ) * a k j := by
    intro e
    have := congrArg Subtype.val (h_step_hyp_54984 k e)
    simp only [a'] at this
    push_cast at this
    exact this.symm
  refine ⟨fun j => ∑ e : A k, q e * (c k e j : MvPowerSeries σ ℂ), ?_, ?_⟩
  · change f = _ at hfq
    rw [hfq]
    simp_rw [hg, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · intro j
    have hq : ∀ e : A k, coeffNormSumDef_2 ρ (q e) ≤ 2 * coeffNormSumDef_2 ρ f / wt ρ (e : σ →₀ ℕ) := by
      intro e
      rw [ENNReal.le_div_iff_mul_le (Or.inl (matrix_linear_ne_zero_lem_796 (matrix_linear_lt_lem_340 s) _))
        (Or.inl (prod_ne_lem_2 _ _))]
      exact le_trans (Finset.single_le_sum (f := fun e : A k => coeffNormSumDef_2 ρ (q e) *
        wt ρ (e : σ →₀ ℕ)) (fun _ _ => zero_le) (Finset.mem_univ e)) hqb
    have hsum : ∑ e : A k, d k e j ≤ ∑ k', ∑ e : A k', ∑ j', d k' e j' :=
      calc ∑ e : A k, d k e j ≤ ∑ e : A k, ∑ j', d k e j' :=
            Finset.sum_le_sum fun e _ =>
              Finset.single_le_sum (f := fun j' => d k e j') (fun _ _ => zero_le)
                (Finset.mem_univ j)
        _ ≤ ∑ k', ∑ e : A k', ∑ j', d k' e j' :=
            Finset.single_le_sum (f := fun k' => ∑ e : A k', ∑ j', d k' e j')
              (fun _ _ => zero_le) (Finset.mem_univ k)
    calc coeffNormSumDef_2 ρ (∑ e : A k, q e * (c k e j : MvPowerSeries σ ℂ))
        ≤ ∑ e : A k, coeffNormSumDef_2 ρ (q e * (c k e j : MvPowerSeries σ ℂ)) := sum_le_lem_1340 ha ρ _ _
      _ ≤ ∑ e : A k, coeffNormSumDef_2 ρ (q e) * coeffNormSumDef_2 ρ (c k e j : MvPowerSeries σ ℂ) :=
          Finset.sum_le_sum fun e _ => hb σ ρ _ _
      _ ≤ ∑ e : A k, (2 * coeffNormSumDef_2 ρ f / wt ρ (e : σ →₀ ℕ)) *
            coeffNormSumDef_2 ρ (c k e j : MvPowerSeries σ ℂ) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hq e) zero_le
      _ = ∑ e : A k, ((d k e j : ℝ≥0) : ℝ≥0∞) * coeffNormSumDef_2 ρ f := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hd]
          simp only [div_eq_mul_inv]
          ring
      _ = ((∑ e : A k, d k e j : ℝ≥0) : ℝ≥0∞) * coeffNormSumDef_2 ρ f := by
          push_cast
          rw [Finset.sum_mul]
      _ ≤ ((∑ k, ∑ e : A k, ∑ j, d k e j : ℝ≥0) : ℝ≥0∞) * coeffNormSumDef_2 ρ f :=
          mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 hsum) zero_le

theorem matrix_linear_eq_lem_4264 (ha : NormStruct24) (hb : PolynomialRingsStruct182) (hc : PolynomialRingsStruct418) (h4 : ArtinGaloisNs1758) : PolynomialRingsStruct152 := by
  intro σ _ S hS
  classical
  let S' : Set (matrixLinearDef_1202 ha hb hc σ) := {x | (x : MvPowerSeries σ ℂ) ∈ S}
  let I : Ideal (matrixLinearDef_1202 ha hb hc σ) := Ideal.span S'
  obtain ⟨A, g, h_exists_hyp_126, hlead, artin_galois_exists_of_submodule_matrix_lem⟩ := coeff_exists_of_ideal_lem ha hb hc I
  have hT : ∀ e : A, ∃ T : Finset (matrixLinearDef_1202 ha hb hc σ), (↑T : Set (matrixLinearDef_1202 ha hb hc σ)) ⊆ S' ∧
      (⟨g e, (matrix_linear_iff_lem_118 ha hb hc).2 (h_exists_hyp_126 e e.2).1⟩ : matrixLinearDef_1202 ha hb hc σ) ∈
        Submodule.span (matrixLinearDef_1202 ha hb hc σ) (↑T : Set (matrixLinearDef_1202 ha hb hc σ)) :=
    fun e => Submodule.mem_span_finite_of_mem_span (h_exists_hyp_126 e e.2).2
  choose T hTS h_step_hyp_29812 using hT
  let IsWittSubspaceLePred144 : Finset (matrixLinearDef_1202 ha hb hc σ) := Finset.univ.biUnion T
  refine ⟨IsWittSubspaceLePred144.image Subtype.val, ?_, ?_⟩
  · intro x hx
    rw [Finset.coe_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨e, -, he⟩ := Finset.mem_biUnion.1 hy
    exact hTS e he
  · intro f hf
    have h_mem_hyp_1946 : f ∈ IsAbsExistsPred254 σ := hS hf
    have hfI : (⟨f, (matrix_linear_iff_lem_118 ha hb hc).2 h_mem_hyp_1946⟩ : matrixLinearDef_1202 ha hb hc σ) ∈ I := Ideal.subset_span hf
    obtain ⟨s, hs1, det_eq_lem_132⟩ :=
      ((matrix_linear_eventually_of_ideal_coeff_lem ha hb hc h4 I A g h_exists_hyp_126 hlead artin_galois_exists_of_submodule_matrix_lem).and (matrix_linear_eventually_lem_36 hc f h_mem_hyp_1946)).exists
    obtain ⟨q, h_poly_hyp_98, hfq, -⟩ := hs1 _ hfI det_eq_lem_132
    have h_mem_hyp_2074 : (⟨f, (matrix_linear_iff_lem_118 ha hb hc).2 h_mem_hyp_1946⟩ : matrixLinearDef_1202 ha hb hc σ) ∈
        Submodule.span (matrixLinearDef_1202 ha hb hc σ) (↑IsWittSubspaceLePred144 : Set (matrixLinearDef_1202 ha hb hc σ)) := by
      have : (⟨f, (matrix_linear_iff_lem_118 ha hb hc).2 h_mem_hyp_1946⟩ : matrixLinearDef_1202 ha hb hc σ) =
          ∑ e : A, (⟨q e, (matrix_linear_iff_lem_118 ha hb hc).2 (h_poly_hyp_98 e)⟩ : matrixLinearDef_1202 ha hb hc σ) *
            ⟨g e, (matrix_linear_iff_lem_118 ha hb hc).2 (h_exists_hyp_126 e e.2).1⟩ := by
        apply Subtype.ext
        push_cast
        exact hfq
      rw [this]
      refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_
      exact Submodule.span_mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem T (Finset.mem_univ e))) (h_step_hyp_29812 e)
    obtain ⟨cf, -, hcf⟩ := Submodule.mem_span_finset.1 h_mem_hyp_2074
    refine ⟨fun x => if hx : (x : MvPowerSeries σ ℂ) ∈ IsAbsExistsPred254 σ then
      ((cf ⟨x, (matrix_linear_iff_lem_118 ha hb hc).2 hx⟩ : matrixLinearDef_1202 ha hb hc σ) : MvPowerSeries σ ℂ) else 0, ?_, ?_⟩
    · intro x
      dsimp only
      split_ifs with hx
      · exact (cf _).2
      · exact matrix_linear_mem_lem_1330
    · have h1 := congrArg Subtype.val hcf
      simp only [smul_eq_mul] at h1
      push_cast at h1
      rw [Finset.sum_coe_sort (IsWittSubspaceLePred144.image Subtype.val) (fun x => (if hx : x ∈ IsAbsExistsPred254 σ then
        ((cf ⟨x, (matrix_linear_iff_lem_118 ha hb hc).2 hx⟩ : matrixLinearDef_1202 ha hb hc σ) : MvPowerSeries σ ℂ) else 0) * x),
        Finset.sum_image (fun x _ y _ h => Subtype.ext h), ← h1]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hy : (y : MvPowerSeries σ ℂ) ∈ IsAbsExistsPred254 σ := y.2
      rw [dif_pos hy]

end MatrixLinearNs1214

section IsComplexAnalyticExistsPred26

variable {Λ X : Type}

abbrev matrixLinearDef_1608 (e : Λ ⊕ X →₀ ℕ) : (Λ →₀ ℕ) × (X →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp e

theorem matrix_linear_eq_lem_12750 (e : Λ ⊕ X →₀ ℕ) : polynomialRingsDef_500 (matrixLinearDef_1608 e).1 (matrixLinearDef_1608 e).2 = e := by
  simp [polynomialRingsDef_500, matrixLinearDef_1608]

theorem matrix_linear_eq_lem_10906 (γ : Λ →₀ ℕ) (β : X →₀ ℕ) : matrixLinearDef_1608 (polynomialRingsDef_500 γ β) = (γ, β) := by
  simp [polynomialRingsDef_500, matrixLinearDef_1608]

theorem matrix_linear_eq_lem_1562 (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (i : Λ) : polynomialRingsDef_500 γ β (Sum.inl i) = γ i :=
  Finsupp.sumFinsuppEquivProdFinsupp_symm_inl _ _

theorem matrix_linear_eq_lem_13632 (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (i : X) : polynomialRingsDef_500 γ β (Sum.inr i) = β i :=
  Finsupp.sumFinsuppEquivProdFinsupp_symm_inr _ _

theorem matrix_linear_eq_lem_1718 (γ γ' : Λ →₀ ℕ) (β β' : X →₀ ℕ) :
    polynomialRingsDef_500 γ β + polynomialRingsDef_500 γ' β' = polynomialRingsDef_500 (γ + γ') (β + β') := by
  ext x
  cases x <;> simp [matrix_linear_eq_lem_1562, matrix_linear_eq_lem_13632]

theorem matrix_linear_iff_lem_130 {γ γ' : Λ →₀ ℕ} {β β' : X →₀ ℕ} :
    polynomialRingsDef_500 γ β ≤ polynomialRingsDef_500 γ' β' ↔ γ ≤ γ' ∧ β ≤ β' := by
  simp only [Finsupp.le_def, Sum.forall, matrix_linear_eq_lem_1562, matrix_linear_eq_lem_13632]

theorem matrix_linear_eq_lem_9772 (γ γ' : Λ →₀ ℕ) (β β' : X →₀ ℕ) :
    polynomialRingsDef_500 γ β - polynomialRingsDef_500 γ' β' = polynomialRingsDef_500 (γ - γ') (β - β') := by
  ext x
  cases x <;> simp [matrix_linear_eq_lem_1562, matrix_linear_eq_lem_13632]

theorem matrix_linear_iff_lem_598 {γ γ' : Λ →₀ ℕ} {β β' : X →₀ ℕ} :
    polynomialRingsDef_500 γ β = polynomialRingsDef_500 γ' β' ↔ γ = γ' ∧ β = β' := by
  constructor
  · intro h
    have := congrArg matrixLinearDef_1608 h
    rw [matrix_linear_eq_lem_10906, matrix_linear_eq_lem_10906] at this
    exact Prod.mk.inj this
  · rintro ⟨rfl, rfl⟩
    rfl

theorem coeff_eq_lem_646 (P Q : Λ ⊕ X →₀ ℕ) : matrixLinearDef_1608 (P + Q) = matrixLinearDef_1608 P + matrixLinearDef_1608 Q := by
  rw [← matrix_linear_eq_lem_12750 P, ← matrix_linear_eq_lem_12750 Q, matrix_linear_eq_lem_1718, matrix_linear_eq_lem_10906, matrix_linear_eq_lem_10906, matrix_linear_eq_lem_10906]
  rfl

theorem coeff_eq_lem_702 (F : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) (γ : Λ →₀ ℕ) :
    MvPowerSeries.coeff γ (slice F β) = MvPowerSeries.coeff (polynomialRingsDef_500 γ β) F := rfl

theorem matrix_linear_eq_lem_10192 {F G : MvPowerSeries (Λ ⊕ X) ℂ} (h : ∀ β, slice F β = slice G β) : F = G := by
  ext e
  have := congrArg (MvPowerSeries.coeff (matrixLinearDef_1608 e).1) (h (matrixLinearDef_1608 e).2)
  rwa [coeff_eq_lem_702, coeff_eq_lem_702, matrix_linear_eq_lem_12750] at this

theorem sum_mem_lem_1846 {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) :
    slice (∑ i ∈ s, F i) β = ∑ i ∈ s, slice (F i) β := by
  ext γ
  rw [coeff_eq_lem_702, map_sum, map_sum]
  simp only [coeff_eq_lem_702]

theorem coeff_prop_lem_46 (a : MvPowerSeries Λ ℂ) (e : Λ ⊕ X →₀ ℕ) (h : (matrixLinearDef_1608 e).2 = 0) :
    MvPowerSeries.coeff e (coeffDef_74 (X := X) a) = MvPowerSeries.coeff (matrixLinearDef_1608 e).1 a := by
  change coeffDef_74 (X := X) a e = _
  simp only [coeffDef_74]
  rw [if_pos h]

theorem coeff_prop_lem (a : MvPowerSeries Λ ℂ) (e : Λ ⊕ X →₀ ℕ) (h : (matrixLinearDef_1608 e).2 ≠ 0) :
    MvPowerSeries.coeff e (coeffDef_74 (X := X) a) = 0 := by
  change coeffDef_74 (X := X) a e = _
  simp only [coeffDef_74]
  rw [if_neg h]

theorem matrix_linear_eq_lem_9358 (a : MvPowerSeries Λ ℂ) (V : MvPowerSeries (Λ ⊕ X) ℂ) (η : X →₀ ℕ) :
    slice (coeffDef_74 a * V) η = a * slice V η := by
  classical
  ext δ
  rw [coeff_eq_lem_702, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  simp only [coeff_eq_lem_702]
  have zmodDef_48 : ∀ p : (Λ →₀ ℕ) × (Λ →₀ ℕ),
      MvPowerSeries.coeff p.1 a * MvPowerSeries.coeff (polynomialRingsDef_500 p.2 η) V =
        MvPowerSeries.coeff (polynomialRingsDef_500 p.1 0) (coeffDef_74 (X := X) a) *
          MvPowerSeries.coeff (polynomialRingsDef_500 p.2 η) V := by
    intro p
    rw [coeff_prop_lem_46 a _ (by rw [matrix_linear_eq_lem_10906]), matrix_linear_eq_lem_10906]
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ => (polynomialRingsDef_500 p.1 0, polynomialRingsDef_500 p.2 η)) ?_ ?_ ?_ ?_
  · intro p hp _
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    rw [matrix_linear_eq_lem_1718, hp, zero_add]
  · intro p _ _ q _ _ h
    simp only [Prod.mk.injEq, matrix_linear_iff_lem_598] at h
    exact Prod.ext h.1.1 h.2.1
  · intro P hP coeff_ne_zero_of_val_lem
    have h1 : (matrixLinearDef_1608 P.1).2 = 0 := by
      by_contra h
      apply coeff_ne_zero_of_val_lem
      rw [coeff_prop_lem a P.1 h, zero_mul]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hP
    have hsx := congrArg matrixLinearDef_1608 hP
    rw [coeff_eq_lem_646, matrix_linear_eq_lem_10906] at hsx
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, h1, zero_add] at hsx
    have h_eq_hyp_7744 : (polynomialRingsDef_500 (matrixLinearDef_1608 P.1).1 0, polynomialRingsDef_500 (matrixLinearDef_1608 P.2).1 η) = P := by
      refine Prod.ext ?_ ?_
      · show polynomialRingsDef_500 (matrixLinearDef_1608 P.1).1 0 = P.1
        rw [← h1, matrix_linear_eq_lem_12750]
      · show polynomialRingsDef_500 (matrixLinearDef_1608 P.2).1 η = P.2
        rw [← hsx.2, matrix_linear_eq_lem_12750]
    refine ⟨((matrixLinearDef_1608 P.1).1, (matrixLinearDef_1608 P.2).1), Finset.HasAntidiagonal.mem_antidiagonal.2 hsx.1, ?_, h_eq_hyp_7744⟩
    rw [zmodDef_48]
    have e1 : polynomialRingsDef_500 ((matrixLinearDef_1608 P.1).1, (matrixLinearDef_1608 P.2).1).1 0 = P.1 := congrArg Prod.fst h_eq_hyp_7744
    have e2 : polynomialRingsDef_500 ((matrixLinearDef_1608 P.1).1, (matrixLinearDef_1608 P.2).1).2 η = P.2 := congrArg Prod.snd h_eq_hyp_7744
    rw [e1, e2]
    exact coeff_ne_zero_of_val_lem
  · intro p _ _
    exact zmodDef_48 p

theorem matrix_linear_le_lem_946 (γ : X →₀ ℕ) (W : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) :
    slice (polynomialRingsDef_100 γ * W) β = if γ ≤ β then slice W (β - γ) else 0 := by
  ext δ
  rw [coeff_eq_lem_702, polynomialRingsDef_100, MvPowerSeries.coeff_monomial_mul]
  by_cases h : γ ≤ β
  · rw [if_pos (matrix_linear_iff_lem_130.2 ⟨zero_le, h⟩), if_pos h, one_mul, matrix_linear_eq_lem_9772, tsub_zero,
      coeff_eq_lem_702]
  · rw [if_neg (fun h' => h (matrix_linear_iff_lem_130.1 h').2), if_neg h, map_zero]

theorem matrix_linear_le_lem_1506 (c : MvPowerSeries Λ ℂ) (γ : X →₀ ℕ) (V : MvPowerSeries (Λ ⊕ X) ℂ)
    (β : X →₀ ℕ) :
    slice (coeffDef_74 c * polynomialRingsDef_100 γ * V) β = if γ ≤ β then c * slice V (β - γ) else 0 := by
  rw [show coeffDef_74 c * polynomialRingsDef_100 γ * V = polynomialRingsDef_100 γ * (coeffDef_74 c * V) by ring, matrix_linear_le_lem_946]
  split_ifs
  · rw [matrix_linear_eq_lem_9358]
  · rfl

end IsComplexAnalyticExistsPred26

section MatrixLinearNs1352

theorem matrix_linear_eq_lem_4220 (ha : NormStruct24) (hb : PolynomialRingsStruct182) (hc : PolynomialRingsStruct418) (h_step_hyp_14808 : SumStruct94) (h_step_hyp_21606 : SumStruct74) (h_step_hyp_37586 : PolynomialRingsStruct152) : MatrixLinearNs1352 := by
  intro Λ X _ _ Φ hΦ
  classical
  obtain ⟨ρ₀, h_le_hyp_2296, h_step_hyp_34650⟩ := hΦ
  let val_fld_2806 : Λ → ℝ≥0 := fun i => ρ₀ (Sum.inl i)
  let h_step_hyp_15456 : X → ℝ≥0 := fun i => ρ₀ (Sum.inr i)
  have h_step_hyp_37446 : IsPolynomialRingsLtPred8 val_fld_2806 := fun i => h_le_hyp_2296 _
  have h_step_hyp_55088 : IsPolynomialRingsLtPred8 h_step_hyp_15456 := fun i => h_le_hyp_2296 _
  have h_step_hyp_63376 : ρ₀ = Sum.elim val_fld_2806 h_step_hyp_15456 := by
    funext x
    cases x <;> rfl
  set a : (X →₀ ℕ) → MvPowerSeries Λ ℂ := slice Φ with h_step_hyp_7092
  have h_mem_hyp_1278 : ∀ β, a β ∈ IsAbsExistsPred254 Λ := by
    intro β
    refine matrix_linear_mem_lem_1820 h_step_hyp_37446 (matrix_linear_lt_lem_328 (matrix_linear_ne_zero_lem_796 h_step_hyp_55088 β) ?_ h_step_hyp_34650)
    rw [h_step_hyp_63376, h_step_hyp_14808 Λ X val_fld_2806 h_step_hyp_15456 Φ]
    exact ENNReal.le_tsum (f := fun β => coeffNormSumDef_2 val_fld_2806 (a β) * wt h_step_hyp_15456 β) β
  let a' : (X →₀ ℕ) → matrixLinearDef_1202 ha hb hc Λ := fun β => ⟨a β, (matrix_linear_iff_lem_118 ha hb hc).2 (h_mem_hyp_1278 β)⟩
  let IsAnalyticDetDerivLePred : (X →₀ ℕ) → Ideal (matrixLinearDef_1202 ha hb hc Λ) := fun β => Ideal.span (a' '' {γ | γ < β})
  let primeDef_170 : Set (X →₀ ℕ) := {β | a' β ∉ IsAnalyticDetDerivLePred β}
  have h_finite_hyp_14 : primeDef_170.Finite := by
    by_contra hinf
    let e := Set.Infinite.natEmbedding primeDef_170 hinf
    obtain ⟨gg, hgg⟩ := Set.PartiallyWellOrderedOn.exists_monotone_subseq
      (Set.isPWO_of_wellQuasiOrderedLE primeDef_170) (f := fun n => (e n : X →₀ ℕ)) (fun n => (e n).2)
    let β : ℕ → X →₀ ℕ := fun n => (e (gg n) : X →₀ ℕ)
    have h_inj_hyp_278 : Function.Injective β := fun m n h =>
      gg.injective (e.injective (Subtype.ext h))
    have h_lt_hyp_2066 : ∀ m n, m < n → β m < β n := fun m n hmn =>
      lt_of_le_of_ne (hgg m n hmn.le) (fun h => hmn.ne (h_inj_hyp_278 h))
    obtain ⟨F, h_mem_hyp_3848, h_mem_hyp_3276⟩ := h_step_hyp_37586 Λ (Set.range fun n => a (β n))
      (by rintro _ ⟨n, rfl⟩; exact h_mem_hyp_1278 _)
    have hFn : ∀ x ∈ F, ∃ n, a (β n) = x := fun x hx => h_mem_hyp_3848 hx
    choose! h_step_hyp_52440 h_ne_zero_hyp_980 using hFn
    set N := F.sup h_step_hyp_52440 with hN
    have h_step_hyp_58852 : a' (β (N + 1)) ∈ IsAnalyticDetDerivLePred (β (N + 1)) := by
      obtain ⟨h, h_mem_hyp_128, hsum⟩ := h_mem_hyp_3276 (a (β (N + 1))) ⟨N + 1, rfl⟩
      have hrw : a' (β (N + 1)) = ∑ x : F, (⟨h x, (matrix_linear_iff_lem_118 ha hb hc).2 (h_mem_hyp_128 x)⟩ :
          matrixLinearDef_1202 ha hb hc Λ) * a' (β (h_step_hyp_52440 x)) := by
        apply Subtype.ext
        show a (β (N + 1)) = ((∑ x : F, (⟨h x, (matrix_linear_iff_lem_118 ha hb hc).2 (h_mem_hyp_128 x)⟩ :
          matrixLinearDef_1202 ha hb hc Λ) * a' (β (h_step_hyp_52440 x)) : matrixLinearDef_1202 ha hb hc Λ) : MvPowerSeries Λ ℂ)
        push_cast
        refine hsum.trans (Finset.sum_congr rfl fun x _ => ?_)
        show h x * (x : MvPowerSeries Λ ℂ) = h x * a (β (h_step_hyp_52440 x))
        rw [h_ne_zero_hyp_980 x x.2]
      rw [hrw]
      refine Ideal.sum_mem _ fun x _ => Ideal.mul_mem_left _ _ (Ideal.subset_span
        ⟨β (h_step_hyp_52440 x), h_lt_hyp_2066 _ _ (Nat.lt_succ_of_le (Finset.le_sup x.2)), rfl⟩)
    exact (e (gg (N + 1))).2 h_step_hyp_58852
  set A : Finset (X →₀ ℕ) := h_finite_hyp_14.toFinset with h_step_hyp_56000
  have h_iff_hyp_24 : ∀ β, β ∈ A ↔ a' β ∉ IsAnalyticDetDerivLePred β := fun β => h_finite_hyp_14.mem_toFinset
  have h_ne_zero_hyp_666 : ∀ β ∈ A, a β ≠ 0 := by
    intro β hβ h0
    apply (h_iff_hyp_24 β).1 hβ
    have : a' β = 0 := Subtype.ext h0
    rw [this]
    exact (IsAnalyticDetDerivLePred β).zero_mem
  have hgen : ∀ β, a' β ∈ Ideal.span (a' '' {γ | γ ∈ A ∧ γ ≤ β}) := by
    intro β
    refine WellFoundedLT.induction
      (motive := fun β => a' β ∈ Ideal.span (a' '' {γ | γ ∈ A ∧ γ ≤ β})) β ?_
    intro β ih
    by_cases hβ : β ∈ A
    · exact Ideal.subset_span ⟨β, ⟨hβ, le_rfl⟩, rfl⟩
    · have h1 : a' β ∈ IsAnalyticDetDerivLePred β := not_not.1 ((h_iff_hyp_24 β).not.1 hβ)
      refine (Ideal.span_le.2 ?_) h1
      rintro _ ⟨γ, hγ, rfl⟩
      exact Ideal.span_mono (Set.image_mono (f := a') fun δ (hδ : δ ∈ A ∧ δ ≤ γ) =>
        (⟨hδ.1, hδ.2.trans hγ.le⟩ : δ ∈ A ∧ δ ≤ β)) (ih γ hγ)
  obtain ⟨ε, hε, h_le_hyp_10118⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ i, ε ≤ val_fld_2806 i := by
    by_cases hΛ : Nonempty Λ
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty val_fld_2806,
        (Finset.lt_inf'_iff _).2 fun i _ => h_step_hyp_37446 i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    · exact ⟨1, one_pos, fun i => (hΛ ⟨i⟩).elim⟩
  obtain ⟨h_step_hyp_25870, h_step_hyp_59506, h_step_hyp_51828, C, hC⟩ := h_step_hyp_21606 Λ (↥A.powerset) (fun T => ↥(T.1))
    (fun T j => a j.1) (fun T j => h_mem_hyp_1278 _) ε hε
  have hle : ∀ x, Sum.elim h_step_hyp_25870 h_step_hyp_15456 x ≤ ρ₀ x := by
    intro x
    cases x with
    | inl i => exact (h_step_hyp_51828 i).le.trans (h_le_hyp_10118 i)
    | inr i => exact le_rfl
  have h_sum_hyp_320 : ∑' β, coeffNormSumDef_2 h_step_hyp_25870 (a β) * wt h_step_hyp_15456 β < ⊤ := by
    rw [← h_step_hyp_14808 Λ X h_step_hyp_25870 h_step_hyp_15456 Φ]
    exact lt_of_le_of_lt (hc _ _ _ hle Φ) h_step_hyp_34650
  have h_step_hyp_15194 : ∀ β, coeffNormSumDef_2 h_step_hyp_25870 (a β) < ⊤ := fun β =>
    matrix_linear_lt_lem_328 (matrix_linear_ne_zero_lem_796 h_step_hyp_55088 β)
      (ENNReal.le_tsum (f := fun β => coeffNormSumDef_2 h_step_hyp_25870 (a β) * wt h_step_hyp_15456 β) β) h_sum_hyp_320
  have hrep : ∀ β, ∃ h : ↥(A.filter (· ≤ β)) → MvPowerSeries Λ ℂ,
      a β = ∑ j, h j * a j.1 ∧ ∀ j, coeffNormSumDef_2 h_step_hyp_25870 (h j) ≤ (C : ℝ≥0∞) * coeffNormSumDef_2 h_step_hyp_25870 (a β) := by
    intro β
    have hT : A.filter (· ≤ β) ∈ A.powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
    refine hC ⟨A.filter (· ≤ β), hT⟩ (a β) (h_step_hyp_15194 β) ?_
    have h_closed_hyp_32 : a' '' {γ | γ ∈ A ∧ γ ≤ β} =
        Set.range (fun j : ↥(A.filter (· ≤ β)) => a' j.1) := by
      ext x
      constructor
      · rintro ⟨γ, hγ, rfl⟩
        exact ⟨⟨γ, Finset.mem_filter.2 hγ⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j.1, Finset.mem_filter.1 j.2, rfl⟩
    have hg := hgen β
    rw [h_closed_hyp_32, Ideal.mem_span_range_iff_exists_fun] at hg
    obtain ⟨cc, hcc⟩ := hg
    refine ⟨fun j => (cc j : MvPowerSeries Λ ℂ), fun j => (cc j).2, ?_⟩
    have := congrArg Subtype.val hcc
    push_cast at this
    exact this.symm
  choose hr h_step_hyp_38714 h_step_hyp_24236 using hrep
  let H : (X →₀ ℕ) → (X →₀ ℕ) → MvPowerSeries Λ ℂ := fun β γ =>
    if β ∈ A then (if γ = β then 1 else 0) else
      (if hγ : γ ∈ A ∧ γ ≤ β then hr β ⟨γ, Finset.mem_filter.2 hγ⟩ else 0)
  have H1 : ∀ β, a β = ∑ γ ∈ A, H β γ * a γ := by
    intro β
    by_cases hβ : β ∈ A
    · simp only [H, if_pos hβ]
      rw [Finset.sum_eq_single β]
      · simp
      · intro γ _ hγ
        simp [hγ]
      · intro h
        exact absurd hβ h
    · simp only [H, if_neg hβ]
      rw [h_step_hyp_38714 β, ← Finset.sum_filter_of_ne (p := fun γ => γ ≤ β)]
      · rw [← Finset.sum_coe_sort (A.filter (fun γ => γ ≤ β))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dif_pos (Finset.mem_filter.1 j.2)]
      · intro γ _ coeff_ne_zero_of_val_lem
        by_contra hle
        apply coeff_ne_zero_of_val_lem
        rw [dif_neg (fun h => hle h.2), zero_mul]
  have H2 : ∀ β γ, H β γ ≠ 0 → γ ≤ β := by
    intro β γ h
    simp only [H] at h
    split_ifs at h with h1 h2 h3
    · exact le_of_eq h2
    · exact absurd rfl h
    · exact h3.2
    · exact absurd rfl h
  have hw1 : coeffNormSumDef_2 h_step_hyp_25870 (1 : MvPowerSeries Λ ℂ) = 1 := (ha Λ h_step_hyp_25870 0 0 0).2.2
  have MatrixLinearNs1458 : ∀ γ η, coeffNormSumDef_2 h_step_hyp_25870 (H (η + γ) γ) ≤
      (if η = 0 then 1 else 0) + (C : ℝ≥0∞) * coeffNormSumDef_2 h_step_hyp_25870 (a (η + γ)) := by
    intro γ η
    by_cases hβ : η + γ ∈ A
    · simp only [H, if_pos hβ]
      by_cases hγ : γ = η + γ
      · have hη : η = 0 := add_right_cancel (hγ.symm.trans (zero_add γ).symm)
        rw [if_pos hγ, if_pos hη, hw1]
        exact le_self_add
      · rw [if_neg hγ, TensorLiouvilleNs66.B.mvpoly_poly_supp_ne_zero_lem_2]
        exact zero_le
    · simp only [H, if_neg hβ]
      by_cases h : γ ∈ A ∧ γ ≤ η + γ
      · rw [dif_pos h]
        exact le_add_left (h_step_hyp_24236 _ _)
      · rw [dif_neg h, TensorLiouvilleNs66.B.mvpoly_poly_supp_ne_zero_lem_2]
        exact zero_le
  let U : (X →₀ ℕ) → MvPowerSeries (Λ ⊕ X) ℂ := fun γ e =>
    MvPowerSeries.coeff (matrixLinearDef_1608 e).1 (H ((matrixLinearDef_1608 e).2 + γ) γ)
  have hUs : ∀ γ η, slice (U γ) η = H (η + γ) γ := by
    intro γ η
    ext δ
    rw [coeff_eq_lem_702]
    show MvPowerSeries.coeff (matrixLinearDef_1608 (polynomialRingsDef_500 δ η)).1 (H ((matrixLinearDef_1608 (polynomialRingsDef_500 δ η)).2 + γ) γ) = _
    rw [matrix_linear_eq_lem_10906]
  have hpos : IsPolynomialRingsLtPred8 (Sum.elim h_step_hyp_25870 h_step_hyp_15456) := by
    intro x
    cases x with
    | inl i => exact h_step_hyp_59506 i
    | inr i => exact h_step_hyp_55088 i
  have h_mem_hyp_2976 : ∀ γ, U γ ∈ IsAbsExistsPred254 (Λ ⊕ X) := by
    intro γ
    refine matrix_linear_mem_lem_1820 hpos ?_
    rw [h_step_hyp_14808 Λ X h_step_hyp_25870 h_step_hyp_15456 (U γ)]
    simp_rw [hUs]
    have hwt : ∀ η, wt h_step_hyp_15456 η = wt h_step_hyp_15456 (η + γ) * (wt h_step_hyp_15456 γ)⁻¹ := by
      intro η
      rw [matrix_linear_ne_zero_lem_758, mul_assoc, ENNReal.mul_inv_cancel (matrix_linear_ne_zero_lem_796 h_step_hyp_55088 γ) (prod_ne_lem_2 _ _),
        mul_one]
    calc ∑' η, coeffNormSumDef_2 h_step_hyp_25870 (H (η + γ) γ) * wt h_step_hyp_15456 η
        ≤ ∑' η, ((if η = 0 then 1 else 0) + (C : ℝ≥0∞) * coeffNormSumDef_2 h_step_hyp_25870 (a (η + γ))) * wt h_step_hyp_15456 η :=
          ENNReal.tsum_le_tsum fun η => mul_le_mul_of_nonneg_right (MatrixLinearNs1458 γ η) zero_le
      _ = ∑' η, (if η = 0 then 1 else 0) * wt h_step_hyp_15456 η + (C : ℝ≥0∞) *
            ((∑' η, coeffNormSumDef_2 h_step_hyp_25870 (a (η + γ)) * wt h_step_hyp_15456 (η + γ)) * (wt h_step_hyp_15456 γ)⁻¹) := by
          rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
          refine tsum_congr fun η => ?_
          rw [hwt η]
          ring
      _ < ⊤ := by
          refine ENNReal.add_lt_top.2 ⟨?_, ENNReal.mul_lt_top ENNReal.coe_lt_top
            (ENNReal.mul_lt_top ?_ ?_)⟩
          · rw [tsum_eq_single 0 (fun η hη => by simp [hη])]
            simp [matrix_linear_eq_lem_10114]
          · exact lt_of_le_of_lt (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective γ)
              (fun β => coeffNormSumDef_2 h_step_hyp_25870 (a β) * wt h_step_hyp_15456 β)) h_sum_hyp_320
          · exact ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 (matrix_linear_ne_zero_lem_796 h_step_hyp_55088 γ))
  refine ⟨A, U, fun β hβ => h_ne_zero_hyp_666 β hβ, fun β hβ => ⟨h_mem_hyp_2976 β, ?_⟩, ?_⟩
  · rw [hUs, zero_add]
    simp [H, hβ]
  · apply matrix_linear_eq_lem_10192
    intro β
    rw [sum_mem_lem_1846]
    simp_rw [matrix_linear_le_lem_1506, hUs]
    change a β = _
    rw [H1 β]
    refine Finset.sum_congr rfl fun γ _ => ?_
    split_ifs with h
    · rw [tsub_add_cancel_of_le h, mul_comm]
    · have : H β γ = 0 := by
        by_contra coeff_ne_zero_of_val_lem
        exact h (H2 β γ coeff_ne_zero_of_val_lem)
      rw [this, zero_mul]

end MatrixLinearNs1352

theorem matrix_linear_eq_lem_5890 (ha : NormStruct24) (hb : PolynomialRingsStruct182) (hc : PolynomialRingsStruct418) (h_step_hyp_14808 : SumStruct94) (h4 : ArtinGaloisNs1758) : MatrixLinearNs1352 :=
  matrix_linear_eq_lem_4220 ha hb hc h_step_hyp_14808 (matrix_linear_eq_lem_8612 ha hb hc h4) (matrix_linear_eq_lem_4264 ha hb hc h4)

end

end TensorLiouvilleNs66.B.MatrixLinearNormsNs2
