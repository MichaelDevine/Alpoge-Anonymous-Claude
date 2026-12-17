import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet14

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.B.SubmoduleIdealNs6

open scoped NNReal ENNReal Topology
open Filter aux_sym_2662.B

noncomputable section

section Norms

variable {σ : Type} [Fintype σ]

theorem complex_coeff_eq_lem_7 (F : (σ →₀ ℕ) → ℂ) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (F : MvPowerSeries σ ℂ) = F n := rfl

theorem eq_of_nnreal_lem_386 (ρ : σ → ℝ≥0) : wt ρ 0 = 1 := by simp [wt]

theorem eq_of_nnreal_lem_473 (ρ : σ → ℝ≥0) (a b : σ →₀ ℕ) : wt ρ (a + b) = wt ρ a * wt ρ b := by
  simp [wt, pow_add, Finset.prod_mul_distrib]

theorem ne_zero_of_nnreal_lem_7 {ρ : σ → ℝ≥0} (hρ : nnrealDef_6 ρ) (a : σ →₀ ℕ) : wt ρ a ≠ 0 := by
  unfold wt
  refine Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ?_
  exact_mod_cast (hρ i).ne'

theorem ne_of_nnreal_lem (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) : wt ρ a ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

theorem ennreal_nnreal_eq_lem_6 (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) :
    wt ρ a = ((∏ i, ρ i ^ a i : ℝ≥0) : ℝ≥0∞) := by
  simp [wt]

theorem norm_ennreal_le_of_complex_lem_3 (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α ≤ coeffSumDef_14 ρ f :=
  ENNReal.le_tsum (f := fun α => (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α) α

theorem lt_of_ennreal_nnreal_lem_4 {x w y : ℝ≥0∞} (hw : w ≠ 0) (h : x * w ≤ y) (hy : y < ⊤) : x < ⊤ := by
  by_contra hx
  rw [not_lt, top_le_iff] at hx
  rw [hx, ENNReal.top_mul hw] at h
  exact hy.ne (top_le_iff.1 h)

theorem eq_of_complex_nnreal_lem_2 (ha : complexDef_319) (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) :
    coeffSumDef_14 ρ (-f) = coeffSumDef_14 ρ f := by
  have := (ha σ ρ f 0 (-1)).2.1
  rw [neg_one_smul] at this
  simpa using this

theorem le_of_complex_nnreal_lem_4 (ha : complexDef_319) (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ) :
    coeffSumDef_14 ρ (f - g) ≤ coeffSumDef_14 ρ f + coeffSumDef_14 ρ g := by
  rw [sub_eq_add_neg, ← eq_of_complex_nnreal_lem_2 ha ρ g]
  exact (ha σ ρ f (-g) 0).1

theorem sum_le_of_complex_nnreal_lem_4 (ha : complexDef_319) {ι : Type} (ρ : σ → ℝ≥0) (s : Finset ι)
    (F : ι → MvPowerSeries σ ℂ) : coeffSumDef_14 ρ (∑ i ∈ s, F i) ≤ ∑ i ∈ s, coeffSumDef_14 ρ (F i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [aux_sym_2662.B.aux_sym_1570]
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    calc coeffSumDef_14 ρ (F i + ∑ j ∈ s, F j) ≤ coeffSumDef_14 ρ (F i) + coeffSumDef_14 ρ (∑ j ∈ s, F j) :=
          (ha σ ρ _ _ 0).1
      _ ≤ _ := by gcongr

theorem norm_ennreal_eq_of_complex_lem_6 (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) (c : ℂ) :
    coeffSumDef_14 ρ (MvPowerSeries.monomial α c) = (‖c‖₊ : ℝ≥0∞) * wt ρ α := by
  classical
  unfold coeffSumDef_14
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro β hβ
    simp [MvPowerSeries.coeff_monomial, hβ]

theorem mem_of_complex_nnreal_lem {ρ : σ → ℝ≥0} (hρ : nnrealDef_6 ρ) {f : MvPowerSeries σ ℂ} (hf : coeffSumDef_14 ρ f < ⊤) :
    f ∈ complexNnrealDef σ := ⟨ρ, hρ, hf⟩

theorem nnreal_lem_62 : nnrealDef_6 (fun _ : σ => (1 : ℝ≥0)) := fun _ => one_pos

theorem mem_of_complex_lem_161 (α : σ →₀ ℕ) (c : ℂ) : MvPowerSeries.monomial α c ∈ complexNnrealDef σ :=
  mem_of_complex_nnreal_lem nnreal_lem_62 (by
    rw [norm_ennreal_eq_of_complex_lem_6]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.2 (ne_of_nnreal_lem _ _)))

theorem complex_mem_lem_41 : (0 : MvPowerSeries σ ℂ) ∈ complexNnrealDef σ :=
  mem_of_complex_nnreal_lem nnreal_lem_62 (by simp [aux_sym_2662.B.aux_sym_1570])

theorem complex_mem_lem_32 : (1 : MvPowerSeries σ ℂ) ∈ complexNnrealDef σ := by
  rw [← MvPowerSeries.monomial_zero_one]
  exact mem_of_complex_lem_161 0 1

theorem of_nnreal_lem_231 {ρ ρ' : σ → ℝ≥0} (h : nnrealDef_6 ρ) (h' : nnrealDef_6 ρ') :
    nnrealDef_6 (fun i => min (ρ i) (ρ' i)) := fun i => lt_min (h i) (h' i)

theorem mem_of_complex_lem_31 (ha : complexDef_319) (hc : complexDef_580) {f g : MvPowerSeries σ ℂ} (hf : f ∈ complexNnrealDef σ)
    (hg : g ∈ complexNnrealDef σ) : f + g ∈ complexNnrealDef σ := by
  obtain ⟨ρ, hρ, h_step_26771⟩ := hf
  obtain ⟨ρ', h_step_39170, h_step_11552⟩ := hg
  refine mem_of_complex_nnreal_lem (of_nnreal_lem_231 hρ h_step_39170)
    (lt_of_le_of_lt (ha σ _ f g 0).1 (ENNReal.add_lt_top.2 ⟨?_, ?_⟩))
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ (fun i => min_le_left _ _) f) h_step_26771
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ' (fun i => min_le_right _ _) g) h_step_11552

theorem mem_of_complex_lem_95 (hb : complexDef_247) (hc : complexDef_580) {f g : MvPowerSeries σ ℂ} (hf : f ∈ complexNnrealDef σ)
    (hg : g ∈ complexNnrealDef σ) : f * g ∈ complexNnrealDef σ := by
  obtain ⟨ρ, hρ, h_step_26771⟩ := hf
  obtain ⟨ρ', h_step_39170, h_step_11552⟩ := hg
  refine mem_of_complex_nnreal_lem (of_nnreal_lem_231 hρ h_step_39170)
    (lt_of_le_of_lt (hb σ _ f g) (ENNReal.mul_lt_top ?_ ?_))
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ (fun i => min_le_left _ _) f) h_step_26771
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ' (fun i => min_le_right _ _) g) h_step_11552

theorem mem_of_complex_lem_70 (ha : complexDef_319) {f : MvPowerSeries σ ℂ} (hf : f ∈ complexNnrealDef σ) : -f ∈ complexNnrealDef σ := by
  obtain ⟨ρ, hρ, h_step_26771⟩ := hf
  exact mem_of_complex_nnreal_lem hρ (by rwa [eq_of_complex_nnreal_lem_2 ha])

theorem mem_of_complex_lem_160 (ha : complexDef_319) (hc : complexDef_580) {f g : MvPowerSeries σ ℂ} (hf : f ∈ complexNnrealDef σ)
    (hg : g ∈ complexNnrealDef σ) : f - g ∈ complexNnrealDef σ := by
  rw [sub_eq_add_neg]
  exact mem_of_complex_lem_31 ha hc hf (mem_of_complex_lem_70 ha hg)

def aux_sym_8223 (ha : complexDef_319) (hb : complexDef_247) (hc : complexDef_580) (σ : Type) [Fintype σ] :
    Subring (MvPowerSeries σ ℂ) where
  carrier := complexNnrealDef σ
  mul_mem' := mem_of_complex_lem_95 hb hc
  one_mem' := complex_mem_lem_32
  add_mem' := mem_of_complex_lem_31 ha hc
  zero_mem' := complex_mem_lem_41
  neg_mem' := mem_of_complex_lem_70 ha

theorem iff_of_complex_lem_8 (ha : complexDef_319) (hb : complexDef_247) (hc : complexDef_580) {x : MvPowerSeries σ ℂ} :
    x ∈ aux_sym_8223 ha hb hc σ ↔ x ∈ complexNnrealDef σ := Iff.rfl

end Norms

section Order

variable {σ : Type} [Fintype σ]

def aux_sym_7730 (σ : Type) [Fintype σ] (i : σ) : ℕ := Nat.nth Nat.Prime (Fintype.equivFin σ i)

theorem prime_lem_5 (i : σ) : (aux_sym_7730 σ i).Prime := Nat.prime_nth_prime _

theorem aux_injective_lem_61 : Function.Injective (aux_sym_7730 σ) := by
  intro i j h
  have := Nat.nth_injective (by exact Nat.infinite_setOfPred_prime) h
  exact (Fintype.equivFin σ).injective (Fin.ext this)

def aux_sym_9563 (α : σ →₀ ℕ) : ℕ := ∏ i, aux_sym_7730 σ i ^ α i

theorem aux_lt_lem_1329 (α : σ →₀ ℕ) : 0 < aux_sym_9563 α :=
  Finset.prod_pos fun i _ => pow_pos (prime_lem_5 i).pos _

theorem aux_eq_lem_10831 (α : σ →₀ ℕ) (i : σ) : (aux_sym_9563 α).factorization (aux_sym_7730 σ i) = α i := by
  classical
  unfold aux_sym_9563
  rw [Nat.factorization_prod fun j _ => pow_ne_zero _ (prime_lem_5 j).ne_zero,
    Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [Nat.factorization_pow, (prime_lem_5 i).factorization]
    simp
  · intro j _ hj
    rw [Nat.factorization_pow, (prime_lem_5 j).factorization]
    simp [Finsupp.single_apply, aux_injective_lem_61.ne hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem aux_injective_lem_55 : Function.Injective (aux_sym_9563 (σ := σ)) := fun a b h =>
  Finsupp.ext fun i => by rw [← aux_eq_lem_10831 a i, ← aux_eq_lem_10831 b i, h]

open Classical in
def aux_sym_10605 (f : MvPowerSeries σ ℂ) : σ →₀ ℕ :=
  if h : ∃ α, MvPowerSeries.coeff α f ≠ 0 then
    Function.argminOn aux_sym_9563 {α | MvPowerSeries.coeff α f ≠ 0} h else 0

theorem coeff_ne_zero_of_complex_lem {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) :
    ∃ α, MvPowerSeries.coeff α f ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (MvPowerSeries.ext fun n => by simp [h n])

theorem coeff_ne_zero_of_complex_lem_2 {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) : MvPowerSeries.coeff (aux_sym_10605 f) f ≠ 0 := by
  have h := coeff_ne_zero_of_complex_lem hf
  unfold aux_sym_10605
  rw [dif_pos h]
  exact Function.argminOn_mem aux_sym_9563 {α | MvPowerSeries.coeff α f ≠ 0} h

theorem lt_of_complex_coeff_lem {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) {α : σ →₀ ℕ}
    (hα : MvPowerSeries.coeff α f ≠ 0) (aux_sym_8036 : α ≠ aux_sym_10605 f) : aux_sym_9563 (aux_sym_10605 f) < aux_sym_9563 α := by
  have h := coeff_ne_zero_of_complex_lem hf
  have hle : aux_sym_9563 (aux_sym_10605 f) ≤ aux_sym_9563 α := by
    unfold aux_sym_10605
    rw [dif_pos h]
    exact not_lt.1 (Function.not_lt_argminOn aux_sym_9563 {α | MvPowerSeries.coeff α f ≠ 0} hα)
  exact lt_of_le_of_ne hle fun e => aux_sym_8036 (aux_injective_lem_55 e).symm

end Order

section Weights

variable {σ : Type} [Fintype σ]

def aux_sym_4713 (σ : Type) [Fintype σ] (s : ℕ) : σ → ℝ≥0 := fun i => ((aux_sym_7730 σ i : ℝ≥0) ^ s)⁻¹

theorem aux_lem_24685 (s : ℕ) : nnrealDef_6 (aux_sym_4713 σ s) := fun i => by
  unfold aux_sym_4713
  have : (0 : ℝ≥0) < (aux_sym_7730 σ i : ℝ≥0) := by exact_mod_cast (prime_lem_5 i).pos
  positivity

theorem nnreal_eq_lem_55 (s : ℕ) (α : σ →₀ ℕ) :
    wt (aux_sym_4713 σ s) α = ((((aux_sym_9563 α : ℕ) : ℝ≥0) ^ s)⁻¹ : ℝ≥0) := by
  rw [ennreal_nnreal_eq_lem_6]
  congr 1
  unfold aux_sym_4713 aux_sym_9563
  rw [Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.cast_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]

theorem nnreal_le_lem_27 (s : ℕ) (i : σ) : aux_sym_4713 σ s i ≤ (2⁻¹ : ℝ≥0) ^ s := by
  unfold aux_sym_4713
  rw [inv_pow]
  have h2 : (2 : ℝ≥0) ≤ (aux_sym_7730 σ i : ℝ≥0) := by exact_mod_cast (prime_lem_5 i).two_le
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h2 s)

theorem eventually_filter_lt_of_nnreal_lem (ε : ℝ≥0) (hε : 0 < ε) : ∀ᶠ s in atTop, ∀ i, aux_sym_4713 σ s i < ε := by
  have ht : Tendsto (fun s : ℕ => (2⁻¹ : ℝ≥0) ^ s) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with s hs i
  exact lt_of_le_of_lt (nnreal_le_lem_27 s i) hs

theorem eventually_filter_lt_of_complex_lem (hc : complexDef_580) (t : MvPowerSeries σ ℂ) (ht : t ∈ complexNnrealDef σ) :
    ∀ᶠ s in atTop, coeffSumDef_14 (aux_sym_4713 σ s) t < ⊤ := by
  obtain ⟨ρ, hρ, hfin⟩ := ht
  have : ∀ᶠ s in atTop, ∀ i, aux_sym_4713 σ s i ≤ ρ i :=
    Filter.eventually_all.2 fun i => (eventually_filter_lt_of_nnreal_lem (ρ i) (hρ i)).mono fun s hs => (hs i).le
  filter_upwards [this] with s hs
  exact lt_of_le_of_lt (hc σ _ _ hs t) hfin

end Weights

section AuxNs5705

variable {σ : Type} [Fintype σ]

theorem eventually_filter_le_of_complex_lem (ha : complexDef_319) (hc : complexDef_580) (g : MvPowerSeries σ ℂ) (hg : g ∈ complexNnrealDef σ)
    (a : σ →₀ ℕ) (h1 : MvPowerSeries.coeff a g = 1)
    (hlt : ∀ α, α ≠ a → MvPowerSeries.coeff α g ≠ 0 → aux_sym_9563 a < aux_sym_9563 α) :
    ∀ᶠ s in atTop, coeffSumDef_14 (aux_sym_4713 σ s) (g - MvPowerSeries.monomial a 1) ≤ wt (aux_sym_4713 σ s) a / 2 := by
  classical
  set u := g - MvPowerSeries.monomial a (1 : ℂ) with h_step_24134
  have hu : ∀ α, MvPowerSeries.coeff α u ≠ 0 → aux_sym_9563 a + 1 ≤ aux_sym_9563 α := by
    intro α hα
    by_cases hαa : α = a
    · subst hαa
      simp [u, h1, MvPowerSeries.coeff_monomial] at hα
    · have : MvPowerSeries.coeff α g ≠ 0 := by
        simpa [u, MvPowerSeries.coeff_monomial, hαa] using hα
      exact hlt α hαa this
  obtain ⟨s₀, hs₀⟩ := (eventually_filter_lt_of_complex_lem hc u (mem_of_complex_lem_160 ha hc hg (mem_of_complex_lem_161 a 1))).exists
  set M : ℝ≥0 := (coeffSumDef_14 (aux_sym_4713 σ s₀) u).toNNReal with hM
  have h_step_43725 : coeffSumDef_14 (aux_sym_4713 σ s₀) u = (M : ℝ≥0∞) := (ENNReal.coe_toNNReal hs₀.ne).symm
  set c : ℝ≥0 := ((aux_sym_9563 a : ℕ) : ℝ≥0) with h_step_12036
  have hc0 : 0 < c := by
    simp only [c]
    exact_mod_cast aux_lt_lem_1329 a
  set d : ℝ≥0 := c + 1 with h_step_42880
  have hbound : ∀ t : ℕ, coeffSumDef_14 (aux_sym_4713 σ (s₀ + t)) u ≤
      (M : ℝ≥0∞) * (((d ^ t)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    intro t
    rw [← h_step_43725]
    unfold coeffSumDef_14
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun α => ?_
    by_cases hα : MvPowerSeries.coeff α u = 0
    · simp [hα]
    · rw [mul_assoc]
      gcongr
      rw [nnreal_eq_lem_55, nnreal_eq_lem_55, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
      have hN : d ≤ ((aux_sym_9563 α : ℕ) : ℝ≥0) := by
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
  filter_upwards [hT', eventually_ge_atTop s₀] with s hs1 aux_sym_4074
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le aux_sym_4074
  rw [Nat.add_sub_cancel_left] at hs1
  refine (hbound t).trans ?_
  rw [nnreal_eq_lem_55, ← ENNReal.coe_mul, show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl,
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

end AuxNs5705

section Basis

variable {σ : Type} [Fintype σ]

theorem coeff_eq_lem_127 (c : ℂ) (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    MvPowerSeries.coeff α (MvPowerSeries.monomial 0 c * f) = c * MvPowerSeries.coeff α f := by
  rw [MvPowerSeries.coeff_monomial_mul]
  simp

theorem complex_finset_ne_zero_of_ideal_lem (ha : complexDef_319) (hb : complexDef_247) (hc : complexDef_580) (I : Ideal (aux_sym_8223 ha hb hc σ)) :
    ∃ (A : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → MvPowerSeries σ ℂ),
      (∀ a ∈ A, ∃ hg : g a ∈ complexNnrealDef σ, (⟨g a, hg⟩ : aux_sym_8223 ha hb hc σ) ∈ I) ∧
      (∀ a ∈ A, MvPowerSeries.coeff a (g a) = 1 ∧
        ∀ α, α ≠ a → MvPowerSeries.coeff α (g a) ≠ 0 → aux_sym_9563 a < aux_sym_9563 α) ∧
      ∀ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 → ∃ a ∈ A, a ≤ aux_sym_10605 (f : MvPowerSeries σ ℂ) := by
  classical
  let E : Set (σ →₀ ℕ) :=
    {e | ∃ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 ∧ aux_sym_10605 (f : MvPowerSeries σ ℂ) = e}
  let Mi : Set (σ →₀ ℕ) := {e | Minimal (· ∈ E) e}
  have h_step_7680 : E.IsPWO := Set.isPWO_of_wellQuasiOrderedLE E
  have h_step_9532 : Mi.Finite := by
    have hanti : IsAntichain (· ≤ ·) Mi := by
      intro x hx y hy aux_sym_8036 hle
      exact aux_sym_8036 (le_antisymm hle (hy.2 hx.1 hle))
    exact WellQuasiOrderedLE.finite_of_isAntichain hanti
  let pick : (σ →₀ ℕ) → aux_sym_8223 ha hb hc σ := fun e => if he : e ∈ E then Classical.choose he else 0
  have h_step_46044 : ∀ e ∈ E, pick e ∈ I ∧ (pick e : MvPowerSeries σ ℂ) ≠ 0 ∧
      aux_sym_10605 (pick e : MvPowerSeries σ ℂ) = e := by
    intro e he
    simp only [pick, dif_pos he]
    exact Classical.choose_spec he
  let g : (σ →₀ ℕ) → MvPowerSeries σ ℂ := fun e =>
    MvPowerSeries.monomial 0 ((MvPowerSeries.coeff e (pick e : MvPowerSeries σ ℂ))⁻¹) *
      (pick e : MvPowerSeries σ ℂ)
  refine ⟨h_step_9532.toFinset, g, ?_, ?_, ?_⟩
  · intro a h_step_43564
    have h_step_52434 : a ∈ E := ((Set.Finite.mem_toFinset h_step_9532).1 h_step_43564).1
    refine ⟨mem_of_complex_lem_95 hb hc (mem_of_complex_lem_161 _ _) (pick a).2, ?_⟩
    have : (⟨g a, mem_of_complex_lem_95 hb hc (mem_of_complex_lem_161 _ _) (pick a).2⟩ : aux_sym_8223 ha hb hc σ) =
        ⟨MvPowerSeries.monomial 0 ((MvPowerSeries.coeff a (pick a : MvPowerSeries σ ℂ))⁻¹),
          mem_of_complex_lem_161 _ _⟩ * pick a := rfl
    rw [this]
    exact I.mul_mem_left _ (h_step_46044 a h_step_52434).1
  · intro a h_step_43564
    have h_step_52434 : a ∈ E := ((Set.Finite.mem_toFinset h_step_9532).1 h_step_43564).1
    obtain ⟨-, aux_sym_8036, h_step_35198⟩ := h_step_46044 a h_step_52434
    have hmem := coeff_ne_zero_of_complex_lem_2 aux_sym_8036
    rw [h_step_35198] at hmem
    refine ⟨?_, ?_⟩
    · simp only [g]
      rw [coeff_eq_lem_127, inv_mul_cancel₀ hmem]
    · intro α hαa hα
      simp only [g] at hα
      rw [coeff_eq_lem_127] at hα
      have hα' : MvPowerSeries.coeff α (pick a : MvPowerSeries σ ℂ) ≠ 0 := right_ne_zero_of_mul hα
      have := lt_of_complex_coeff_lem aux_sym_8036 hα' (by rw [h_step_35198]; exact hαa)
      rwa [h_step_35198] at this
  · intro f hf aux_sym_706
    have hE : aux_sym_10605 (f : MvPowerSeries σ ℂ) ∈ E := ⟨f, hf, aux_sym_706, rfl⟩
    obtain ⟨m, hm, aux_sym_2099⟩ := h_step_7680.exists_le_minimal hE
    exact ⟨m, (Set.Finite.mem_toFinset h_step_9532).2 aux_sym_2099, hm⟩

theorem lt_of_ennreal_nnreal_lem {x : ℝ≥0∞} (hx : x < ⊤) : 2 * x < ⊤ :=
  ENNReal.mul_lt_top (by simp) hx

theorem complex_eventually_le_of_ideal_lem (ha : complexDef_319) (hb : complexDef_247) (hc : complexDef_580) (h4 : aux_sym_6115) (I : Ideal (aux_sym_8223 ha hb hc σ))
    (A : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → MvPowerSeries σ ℂ)
    (h_step_13974 : ∀ a ∈ A, ∃ hg : g a ∈ complexNnrealDef σ, (⟨g a, hg⟩ : aux_sym_8223 ha hb hc σ) ∈ I)
    (hlead : ∀ a ∈ A, MvPowerSeries.coeff a (g a) = 1 ∧
      ∀ α, α ≠ a → MvPowerSeries.coeff α (g a) ≠ 0 → aux_sym_9563 a < aux_sym_9563 α)
    (aux_sym_2099 : ∀ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 → ∃ a ∈ A, a ≤ aux_sym_10605 (f : MvPowerSeries σ ℂ)) :
    ∀ᶠ s in atTop, ∀ f ∈ I, coeffSumDef_14 (aux_sym_4713 σ s) (f : MvPowerSeries σ ℂ) < ⊤ →
      ∃ q : A → MvPowerSeries σ ℂ, (∀ a, q a ∈ complexNnrealDef σ) ∧
        (f : MvPowerSeries σ ℂ) = ∑ a, q a * g a ∧
        ∑ a, coeffSumDef_14 (aux_sym_4713 σ s) (q a) * wt (aux_sym_4713 σ s) (a : σ →₀ ℕ) ≤
          2 * coeffSumDef_14 (aux_sym_4713 σ s) (f : MvPowerSeries σ ℂ) := by
  classical
  have aux_sym_398 : ∀ᶠ s in atTop, ∀ a : A,
      coeffSumDef_14 (aux_sym_4713 σ s) (g a - MvPowerSeries.monomial (a : σ →₀ ℕ) 1) ≤
        wt (aux_sym_4713 σ s) (a : σ →₀ ℕ) / 2 :=
    Filter.eventually_all.2 fun a =>
      eventually_filter_le_of_complex_lem ha hc (g a) (h_step_13974 a a.2).1 a (hlead a a.2).1 (hlead a a.2).2
  filter_upwards [aux_sym_398] with s hs
  intro f hfI hfin
  obtain ⟨h, r, hfr, hbound, h_step_1963⟩ := h4 σ A (aux_sym_4713 σ s) (aux_lem_24685 s) (fun a => (a : σ →₀ ℕ))
    (fun a => g a - MvPowerSeries.monomial (a : σ →₀ ℕ) 1) hs (f : MvPowerSeries σ ℂ) hfin
  have h_step_28823 : (f : MvPowerSeries σ ℂ) = ∑ a, h a * g a + r := by
    simpa only [add_sub_cancel] using hfr
  have h_step_1428 : ∀ a, h a ∈ complexNnrealDef σ := by
    intro a
    refine mem_of_complex_nnreal_lem (aux_lem_24685 s) (lt_of_ennreal_nnreal_lem_4 (ne_zero_of_nnreal_lem_7 (aux_lem_24685 s) (a : σ →₀ ℕ)) ?_
      (lt_of_ennreal_nnreal_lem hfin))
    exact le_trans (Finset.single_le_sum (f := fun a => coeffSumDef_14 (aux_sym_4713 σ s) (h a) *
      wt (aux_sym_4713 σ s) (a : σ →₀ ℕ)) (fun _ _ => zero_le) (Finset.mem_univ a)) hbound
  let rr : aux_sym_8223 ha hb hc σ := f - ∑ a, (⟨h a, (iff_of_complex_lem_8 ha hb hc).2 (h_step_1428 a)⟩ : aux_sym_8223 ha hb hc σ) *
    ⟨g a, (iff_of_complex_lem_8 ha hb hc).2 (h_step_13974 a a.2).1⟩
  have h_step_52018 : rr ∈ I :=
    I.sub_mem hfI (I.sum_mem fun a _ => I.mul_mem_left _ (h_step_13974 a a.2).2)
  have h_step_12771 : (rr : MvPowerSeries σ ℂ) = r := by
    simp only [rr]
    push_cast
    rw [h_step_28823]
    ring
  have hr0 : r = 0 := by
    by_contra hr
    obtain ⟨a, h_step_43564, hle⟩ := aux_sym_2099 rr h_step_52018 (by rw [h_step_12771]; exact hr)
    rw [h_step_12771] at hle
    exact h_step_1963 (aux_sym_10605 r) (coeff_ne_zero_of_complex_lem_2 hr) ⟨a, h_step_43564⟩ hle
  exact ⟨h, h_step_1428, by rw [h_step_28823, hr0, add_zero], hbound⟩

end Basis

section AuxNs3085

theorem aux_lem_20261 (ha : complexDef_319) (hb : complexDef_247) (hc : complexDef_580) (h4 : aux_sym_6115) : complexEnnrealNnrealDef_2 := by
  intro σ K _ _ J _ a h_step_15612 ε hε
  classical
  let a' : ∀ k, J k → aux_sym_8223 ha hb hc σ := fun k j => ⟨a k j, (iff_of_complex_lem_8 ha hb hc).2 (h_step_15612 k j)⟩
  let I : K → Ideal (aux_sym_8223 ha hb hc σ) := fun k => Ideal.span (Set.range (a' k))
  choose A g h_step_13974 hlead aux_sym_2099 using fun k => complex_finset_ne_zero_of_ideal_lem ha hb hc (I k)
  have hcx : ∀ k (e : A k), ∃ c : J k → aux_sym_8223 ha hb hc σ,
      ∑ j, c j * a' k j = ⟨g k e, (iff_of_complex_lem_8 ha hb hc).2 (h_step_13974 k e e.2).1⟩ :=
    fun k e => (Ideal.mem_span_range_iff_exists_fun).1 (h_step_13974 k e e.2).2
  choose c h_step_48676 using hcx
  have E2 := Filter.eventually_all.2 fun k =>
    complex_eventually_le_of_ideal_lem ha hb hc h4 (I k) (A k) (g k) (h_step_13974 k) (hlead k) (aux_sym_2099 k)
  have aux_sym_2639 : ∀ᶠ s in atTop, ∀ k (e : A k) (j : J k),
      coeffSumDef_14 (aux_sym_4713 σ s) (c k e j : MvPowerSeries σ ℂ) < ⊤ :=
    Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun e =>
      Filter.eventually_all.2 fun j => eventually_filter_lt_of_complex_lem hc _ (c k e j).2
  obtain ⟨s, hs1, aux_sym_4074, h_step_49251⟩ := ((eventually_filter_lt_of_nnreal_lem (σ := σ) ε hε).and (E2.and aux_sym_2639)).exists
  set ρ := aux_sym_4713 σ s with hρ
  let d : ∀ k, A k → J k → ℝ≥0 := fun k e j =>
    (2 * coeffSumDef_14 ρ (c k e j : MvPowerSeries σ ℂ) / wt ρ (e : σ →₀ ℕ)).toNNReal
  have hd : ∀ k e j, ((d k e j : ℝ≥0) : ℝ≥0∞) =
      2 * coeffSumDef_14 ρ (c k e j : MvPowerSeries σ ℂ) / wt ρ (e : σ →₀ ℕ) := by
    intro k e j
    exact ENNReal.coe_toNNReal
      (ENNReal.div_lt_top (lt_of_ennreal_nnreal_lem (h_step_49251 k e j)).ne (ne_zero_of_nnreal_lem_7 (aux_lem_24685 s) _)).ne
  refine ⟨ρ, aux_lem_24685 s, hs1, ∑ k, ∑ e : A k, ∑ j, d k e j, ?_⟩
  intro k f hf h_step_8985
  have h_step_24803 : f ∈ complexNnrealDef σ := mem_of_complex_nnreal_lem (aux_lem_24685 s) hf
  have hfI : (⟨f, (iff_of_complex_lem_8 ha hb hc).2 h_step_24803⟩ : aux_sym_8223 ha hb hc σ) ∈ I k := by
    obtain ⟨h, h_step_1428, hfh⟩ := h_step_8985
    rw [Ideal.mem_span_range_iff_exists_fun]
    refine ⟨fun j => ⟨h j, (iff_of_complex_lem_8 ha hb hc).2 (h_step_1428 j)⟩, Subtype.ext ?_⟩
    simp only [a']
    push_cast
    exact hfh.symm
  obtain ⟨q, h_step_54392, hfq, hqb⟩ := aux_sym_4074 k _ hfI hf
  have hg : ∀ e : A k, g k e = ∑ j, (c k e j : MvPowerSeries σ ℂ) * a k j := by
    intro e
    have := congrArg Subtype.val (h_step_48676 k e)
    simp only [a'] at this
    push_cast at this
    exact this.symm
  refine ⟨fun j => ∑ e : A k, q e * (c k e j : MvPowerSeries σ ℂ), ?_, ?_⟩
  · change f = _ at hfq
    rw [hfq]
    simp_rw [hg, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · intro j
    have hq : ∀ e : A k, coeffSumDef_14 ρ (q e) ≤ 2 * coeffSumDef_14 ρ f / wt ρ (e : σ →₀ ℕ) := by
      intro e
      rw [ENNReal.le_div_iff_mul_le (Or.inl (ne_zero_of_nnreal_lem_7 (aux_lem_24685 s) _))
        (Or.inl (ne_of_nnreal_lem _ _))]
      exact le_trans (Finset.single_le_sum (f := fun e : A k => coeffSumDef_14 ρ (q e) *
        wt ρ (e : σ →₀ ℕ)) (fun _ _ => zero_le) (Finset.mem_univ e)) hqb
    have hsum : ∑ e : A k, d k e j ≤ ∑ k', ∑ e : A k', ∑ j', d k' e j' :=
      calc ∑ e : A k, d k e j ≤ ∑ e : A k, ∑ j', d k e j' :=
            Finset.sum_le_sum fun e _ =>
              Finset.single_le_sum (f := fun j' => d k e j') (fun _ _ => zero_le)
                (Finset.mem_univ j)
        _ ≤ ∑ k', ∑ e : A k', ∑ j', d k' e j' :=
            Finset.single_le_sum (f := fun k' => ∑ e : A k', ∑ j', d k' e j')
              (fun _ _ => zero_le) (Finset.mem_univ k)
    calc coeffSumDef_14 ρ (∑ e : A k, q e * (c k e j : MvPowerSeries σ ℂ))
        ≤ ∑ e : A k, coeffSumDef_14 ρ (q e * (c k e j : MvPowerSeries σ ℂ)) := sum_le_of_complex_nnreal_lem_4 ha ρ _ _
      _ ≤ ∑ e : A k, coeffSumDef_14 ρ (q e) * coeffSumDef_14 ρ (c k e j : MvPowerSeries σ ℂ) :=
          Finset.sum_le_sum fun e _ => hb σ ρ _ _
      _ ≤ ∑ e : A k, (2 * coeffSumDef_14 ρ f / wt ρ (e : σ →₀ ℕ)) *
            coeffSumDef_14 ρ (c k e j : MvPowerSeries σ ℂ) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hq e) zero_le
      _ = ∑ e : A k, ((d k e j : ℝ≥0) : ℝ≥0∞) * coeffSumDef_14 ρ f := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hd]
          simp only [div_eq_mul_inv]
          ring
      _ = ((∑ e : A k, d k e j : ℝ≥0) : ℝ≥0∞) * coeffSumDef_14 ρ f := by
          push_cast
          rw [Finset.sum_mul]
      _ ≤ ((∑ k, ∑ e : A k, ∑ j, d k e j : ℝ≥0) : ℝ≥0∞) * coeffSumDef_14 ρ f :=
          mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 hsum) zero_le

theorem aux_lem_10106 (ha : complexDef_319) (hb : complexDef_247) (hc : complexDef_580) (h4 : aux_sym_6115) : complexFinsetDef_5 := by
  intro σ _ S hS
  classical
  let S' : Set (aux_sym_8223 ha hb hc σ) := {x | (x : MvPowerSeries σ ℂ) ∈ S}
  let I : Ideal (aux_sym_8223 ha hb hc σ) := Ideal.span S'
  obtain ⟨A, g, h_step_13974, hlead, aux_sym_2099⟩ := complex_finset_ne_zero_of_ideal_lem ha hb hc I
  have hT : ∀ e : A, ∃ T : Finset (aux_sym_8223 ha hb hc σ), (↑T : Set (aux_sym_8223 ha hb hc σ)) ⊆ S' ∧
      (⟨g e, (iff_of_complex_lem_8 ha hb hc).2 (h_step_13974 e e.2).1⟩ : aux_sym_8223 ha hb hc σ) ∈
        Submodule.span (aux_sym_8223 ha hb hc σ) (↑T : Set (aux_sym_8223 ha hb hc σ)) :=
    fun e => Submodule.mem_span_finite_of_mem_span (h_step_13974 e e.2).2
  choose T hTS h_step_26337 using hT
  let aux_sym_7257 : Finset (aux_sym_8223 ha hb hc σ) := Finset.univ.biUnion T
  refine ⟨aux_sym_7257.image Subtype.val, ?_, ?_⟩
  · intro x hx
    rw [Finset.coe_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨e, -, he⟩ := Finset.mem_biUnion.1 hy
    exact hTS e he
  · intro f hf
    have h_step_24803 : f ∈ complexNnrealDef σ := hS hf
    have hfI : (⟨f, (iff_of_complex_lem_8 ha hb hc).2 h_step_24803⟩ : aux_sym_8223 ha hb hc σ) ∈ I := Ideal.subset_span hf
    obtain ⟨s, hs1, aux_sym_4074⟩ :=
      ((complex_eventually_le_of_ideal_lem ha hb hc h4 I A g h_step_13974 hlead aux_sym_2099).and (eventually_filter_lt_of_complex_lem hc f h_step_24803)).exists
    obtain ⟨q, h_step_54392, hfq, -⟩ := hs1 _ hfI aux_sym_4074
    have h_step_26873 : (⟨f, (iff_of_complex_lem_8 ha hb hc).2 h_step_24803⟩ : aux_sym_8223 ha hb hc σ) ∈
        Submodule.span (aux_sym_8223 ha hb hc σ) (↑aux_sym_7257 : Set (aux_sym_8223 ha hb hc σ)) := by
      have : (⟨f, (iff_of_complex_lem_8 ha hb hc).2 h_step_24803⟩ : aux_sym_8223 ha hb hc σ) =
          ∑ e : A, (⟨q e, (iff_of_complex_lem_8 ha hb hc).2 (h_step_54392 e)⟩ : aux_sym_8223 ha hb hc σ) *
            ⟨g e, (iff_of_complex_lem_8 ha hb hc).2 (h_step_13974 e e.2).1⟩ := by
        apply Subtype.ext
        push_cast
        exact hfq
      rw [this]
      refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_
      exact Submodule.span_mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem T (Finset.mem_univ e))) (h_step_26337 e)
    obtain ⟨cf, -, hcf⟩ := Submodule.mem_span_finset.1 h_step_26873
    refine ⟨fun x => if hx : (x : MvPowerSeries σ ℂ) ∈ complexNnrealDef σ then
      ((cf ⟨x, (iff_of_complex_lem_8 ha hb hc).2 hx⟩ : aux_sym_8223 ha hb hc σ) : MvPowerSeries σ ℂ) else 0, ?_, ?_⟩
    · intro x
      dsimp only
      split_ifs with hx
      · exact (cf _).2
      · exact complex_mem_lem_41
    · have h1 := congrArg Subtype.val hcf
      simp only [smul_eq_mul] at h1
      push_cast at h1
      rw [Finset.sum_coe_sort (aux_sym_7257.image Subtype.val) (fun x => (if hx : x ∈ complexNnrealDef σ then
        ((cf ⟨x, (iff_of_complex_lem_8 ha hb hc).2 hx⟩ : aux_sym_8223 ha hb hc σ) : MvPowerSeries σ ℂ) else 0) * x),
        Finset.sum_image (fun x _ y _ h => Subtype.ext h), ← h1]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hy : (y : MvPowerSeries σ ℂ) ∈ complexNnrealDef σ := y.2
      rw [dif_pos hy]

end AuxNs3085

section derivationAlgHomCoeffDef

variable {Λ X : Type}

abbrev aux_sym_10903 (e : Λ ⊕ X →₀ ℕ) : (Λ →₀ ℕ) × (X →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp e

theorem aux_eq_lem_15082 (e : Λ ⊕ X →₀ ℕ) : auxDef_5687 (aux_sym_10903 e).1 (aux_sym_10903 e).2 = e := by
  simp [auxDef_5687, aux_sym_10903]

theorem aux_eq_lem_12826 (γ : Λ →₀ ℕ) (β : X →₀ ℕ) : aux_sym_10903 (auxDef_5687 γ β) = (γ, β) := by
  simp [auxDef_5687, aux_sym_10903]

theorem aux_eq_lem_1951 (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (i : Λ) : auxDef_5687 γ β (Sum.inl i) = γ i :=
  Finsupp.sumFinsuppEquivProdFinsupp_symm_inl _ _

theorem aux_eq_lem_16129 (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (i : X) : auxDef_5687 γ β (Sum.inr i) = β i :=
  Finsupp.sumFinsuppEquivProdFinsupp_symm_inr _ _

theorem aux_eq_lem_2159 (γ γ' : Λ →₀ ℕ) (β β' : X →₀ ℕ) :
    auxDef_5687 γ β + auxDef_5687 γ' β' = auxDef_5687 (γ + γ') (β + β') := by
  ext x
  cases x <;> simp [aux_eq_lem_1951, aux_eq_lem_16129]

theorem aux_iff_lem_224 {γ γ' : Λ →₀ ℕ} {β β' : X →₀ ℕ} :
    auxDef_5687 γ β ≤ auxDef_5687 γ' β' ↔ γ ≤ γ' ∧ β ≤ β' := by
  simp only [Finsupp.le_def, Sum.forall, aux_eq_lem_1951, aux_eq_lem_16129]

theorem aux_eq_lem_11505 (γ γ' : Λ →₀ ℕ) (β β' : X →₀ ℕ) :
    auxDef_5687 γ β - auxDef_5687 γ' β' = auxDef_5687 (γ - γ') (β - β') := by
  ext x
  cases x <;> simp [aux_eq_lem_1951, aux_eq_lem_16129]

theorem aux_iff_lem_1001 {γ γ' : Λ →₀ ℕ} {β β' : X →₀ ℕ} :
    auxDef_5687 γ β = auxDef_5687 γ' β' ↔ γ = γ' ∧ β = β' := by
  constructor
  · intro h
    have := congrArg aux_sym_10903 h
    rw [aux_eq_lem_12826, aux_eq_lem_12826] at this
    exact Prod.mk.inj this
  · rintro ⟨rfl, rfl⟩
    rfl

theorem aux_eq_lem_10473 (P Q : Λ ⊕ X →₀ ℕ) : aux_sym_10903 (P + Q) = aux_sym_10903 P + aux_sym_10903 Q := by
  rw [← aux_eq_lem_15082 P, ← aux_eq_lem_15082 Q, aux_eq_lem_2159, aux_eq_lem_12826, aux_eq_lem_12826, aux_eq_lem_12826]
  rfl

theorem coeff_eq_lem_136 (F : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) (γ : Λ →₀ ℕ) :
    MvPowerSeries.coeff γ (slice F β) = MvPowerSeries.coeff (auxDef_5687 γ β) F := rfl

theorem eq_of_complex_lem_791 {F G : MvPowerSeries (Λ ⊕ X) ℂ} (h : ∀ β, slice F β = slice G β) : F = G := by
  ext e
  have := congrArg (MvPowerSeries.coeff (aux_sym_10903 e).1) (h (aux_sym_10903 e).2)
  rwa [coeff_eq_lem_136, coeff_eq_lem_136, aux_eq_lem_15082] at this

theorem sum_eq_of_complex_finset_lem_15 {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) :
    slice (∑ i ∈ s, F i) β = ∑ i ∈ s, slice (F i) β := by
  ext γ
  rw [coeff_eq_lem_136, map_sum, map_sum]
  simp only [coeff_eq_lem_136]

theorem coeff_eq_of_complex_lem_18 (a : MvPowerSeries Λ ℂ) (e : Λ ⊕ X →₀ ℕ) (h : (aux_sym_10903 e).2 = 0) :
    MvPowerSeries.coeff e (complexCoeffFinsuppDef_3 (X := X) a) = MvPowerSeries.coeff (aux_sym_10903 e).1 a := by
  change complexCoeffFinsuppDef_3 (X := X) a e = _
  simp only [complexCoeffFinsuppDef_3]
  rw [if_pos h]

theorem coeff_eq_zero_of_complex_lem (a : MvPowerSeries Λ ℂ) (e : Λ ⊕ X →₀ ℕ) (h : (aux_sym_10903 e).2 ≠ 0) :
    MvPowerSeries.coeff e (complexCoeffFinsuppDef_3 (X := X) a) = 0 := by
  change complexCoeffFinsuppDef_3 (X := X) a e = _
  simp only [complexCoeffFinsuppDef_3]
  rw [if_neg h]

theorem eq_of_complex_lem_733 (a : MvPowerSeries Λ ℂ) (V : MvPowerSeries (Λ ⊕ X) ℂ) (η : X →₀ ℕ) :
    slice (complexCoeffFinsuppDef_3 a * V) η = a * slice V η := by
  classical
  ext δ
  rw [coeff_eq_lem_136, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  simp only [coeff_eq_lem_136]
  have aux_sym_1515 : ∀ p : (Λ →₀ ℕ) × (Λ →₀ ℕ),
      MvPowerSeries.coeff p.1 a * MvPowerSeries.coeff (auxDef_5687 p.2 η) V =
        MvPowerSeries.coeff (auxDef_5687 p.1 0) (complexCoeffFinsuppDef_3 (X := X) a) *
          MvPowerSeries.coeff (auxDef_5687 p.2 η) V := by
    intro p
    rw [coeff_eq_of_complex_lem_18 a _ (by rw [aux_eq_lem_12826]), aux_eq_lem_12826]
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ => (auxDef_5687 p.1 0, auxDef_5687 p.2 η)) ?_ ?_ ?_ ?_
  · intro p hp _
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    rw [aux_eq_lem_2159, hp, zero_add]
  · intro p _ _ q _ _ h
    simp only [Prod.mk.injEq, aux_iff_lem_1001] at h
    exact Prod.ext h.1.1 h.2.1
  · intro P hP aux_sym_8036
    have h1 : (aux_sym_10903 P.1).2 = 0 := by
      by_contra h
      apply aux_sym_8036
      rw [coeff_eq_zero_of_complex_lem a P.1 h, zero_mul]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hP
    have hsx := congrArg aux_sym_10903 hP
    rw [aux_eq_lem_10473, aux_eq_lem_12826] at hsx
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, h1, zero_add] at hsx
    have h_step_44488 : (auxDef_5687 (aux_sym_10903 P.1).1 0, auxDef_5687 (aux_sym_10903 P.2).1 η) = P := by
      refine Prod.ext ?_ ?_
      · show auxDef_5687 (aux_sym_10903 P.1).1 0 = P.1
        rw [← h1, aux_eq_lem_15082]
      · show auxDef_5687 (aux_sym_10903 P.2).1 η = P.2
        rw [← hsx.2, aux_eq_lem_15082]
    refine ⟨((aux_sym_10903 P.1).1, (aux_sym_10903 P.2).1), Finset.HasAntidiagonal.mem_antidiagonal.2 hsx.1, ?_, h_step_44488⟩
    rw [aux_sym_1515]
    have e1 : auxDef_5687 ((aux_sym_10903 P.1).1, (aux_sym_10903 P.2).1).1 0 = P.1 := congrArg Prod.fst h_step_44488
    have e2 : auxDef_5687 ((aux_sym_10903 P.1).1, (aux_sym_10903 P.2).1).2 η = P.2 := congrArg Prod.snd h_step_44488
    rw [e1, e2]
    exact aux_sym_8036
  · intro p _ _
    exact aux_sym_1515 p

theorem le_of_complex_lem_47 (γ : X →₀ ℕ) (W : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) :
    slice (aux_sym_890 γ * W) β = if γ ≤ β then slice W (β - γ) else 0 := by
  ext δ
  rw [coeff_eq_lem_136, aux_sym_890, MvPowerSeries.coeff_monomial_mul]
  by_cases h : γ ≤ β
  · rw [if_pos (aux_iff_lem_224.2 ⟨zero_le, h⟩), if_pos h, one_mul, aux_eq_lem_11505, tsub_zero,
      coeff_eq_lem_136]
  · rw [if_neg (fun h' => h (aux_iff_lem_224.1 h').2), if_neg h, map_zero]

theorem le_of_complex_lem_70 (c : MvPowerSeries Λ ℂ) (γ : X →₀ ℕ) (V : MvPowerSeries (Λ ⊕ X) ℂ)
    (β : X →₀ ℕ) :
    slice (complexCoeffFinsuppDef_3 c * aux_sym_890 γ * V) β = if γ ≤ β then c * slice V (β - γ) else 0 := by
  rw [show complexCoeffFinsuppDef_3 c * aux_sym_890 γ * V = aux_sym_890 γ * (complexCoeffFinsuppDef_3 c * V) by ring, le_of_complex_lem_47]
  split_ifs
  · rw [eq_of_complex_lem_733]
  · rfl

end derivationAlgHomCoeffDef

section aux_sym_5200

theorem aux_lem_9993 (ha : complexDef_319) (hb : complexDef_247) (hc : complexDef_580) (h_step_13057 : complexSumDef_40) (h_step_19117 : complexEnnrealNnrealDef_2) (h_step_33173 : complexFinsetDef_5) : aux_sym_5200 := by
  intro Λ X _ _ Φ hΦ
  classical
  obtain ⟨ρ₀, h_step_8417, h_step_30541⟩ := hΦ
  let aux_sym_4694 : Λ → ℝ≥0 := fun i => ρ₀ (Sum.inl i)
  let h_step_13644 : X → ℝ≥0 := fun i => ρ₀ (Sum.inr i)
  have h_step_33061 : nnrealDef_6 aux_sym_4694 := fun i => h_step_8417 _
  have h_step_48762 : nnrealDef_6 h_step_13644 := fun i => h_step_8417 _
  have h_step_56125 : ρ₀ = Sum.elim aux_sym_4694 h_step_13644 := by
    funext x
    cases x <;> rfl
  set a : (X →₀ ℕ) → MvPowerSeries Λ ℂ := slice Φ with h_step_6211
  have h_step_15612 : ∀ β, a β ∈ complexNnrealDef Λ := by
    intro β
    refine mem_of_complex_nnreal_lem h_step_33061 (lt_of_ennreal_nnreal_lem_4 (ne_zero_of_nnreal_lem_7 h_step_48762 β) ?_ h_step_30541)
    rw [h_step_56125, h_step_13057 Λ X aux_sym_4694 h_step_13644 Φ]
    exact ENNReal.le_tsum (f := fun β => coeffSumDef_14 aux_sym_4694 (a β) * wt h_step_13644 β) β
  let a' : (X →₀ ℕ) → aux_sym_8223 ha hb hc Λ := fun β => ⟨a β, (iff_of_complex_lem_8 ha hb hc).2 (h_step_15612 β)⟩
  let aux_sym_10635 : (X →₀ ℕ) → Ideal (aux_sym_8223 ha hb hc Λ) := fun β => Ideal.span (a' '' {γ | γ < β})
  let aux_sym_6836 : Set (X →₀ ℕ) := {β | a' β ∉ aux_sym_10635 β}
  have h_step_2914 : aux_sym_6836.Finite := by
    by_contra hinf
    let e := Set.Infinite.natEmbedding aux_sym_6836 hinf
    obtain ⟨gg, hgg⟩ := Set.PartiallyWellOrderedOn.exists_monotone_subseq
      (Set.isPWO_of_wellQuasiOrderedLE aux_sym_6836) (f := fun n => (e n : X →₀ ℕ)) (fun n => (e n).2)
    let β : ℕ → X →₀ ℕ := fun n => (e (gg n) : X →₀ ℕ)
    have h_step_43981 : Function.Injective β := fun m n h =>
      gg.injective (e.injective (Subtype.ext h))
    have h_step_49909 : ∀ m n, m < n → β m < β n := fun m n hmn =>
      lt_of_le_of_ne (hgg m n hmn.le) (fun h => hmn.ne (h_step_43981 h))
    obtain ⟨F, h_step_49295, h_step_42471⟩ := h_step_33173 Λ (Set.range fun n => a (β n))
      (by rintro _ ⟨n, rfl⟩; exact h_step_15612 _)
    have hFn : ∀ x ∈ F, ∃ n, a (β n) = x := fun x hx => h_step_49295 hx
    choose! h_step_46425 h_step_27243 using hFn
    set N := F.sup h_step_46425 with hN
    have h_step_52093 : a' (β (N + 1)) ∈ aux_sym_10635 (β (N + 1)) := by
      obtain ⟨h, h_step_1428, hsum⟩ := h_step_42471 (a (β (N + 1))) ⟨N + 1, rfl⟩
      have hrw : a' (β (N + 1)) = ∑ x : F, (⟨h x, (iff_of_complex_lem_8 ha hb hc).2 (h_step_1428 x)⟩ :
          aux_sym_8223 ha hb hc Λ) * a' (β (h_step_46425 x)) := by
        apply Subtype.ext
        show a (β (N + 1)) = ((∑ x : F, (⟨h x, (iff_of_complex_lem_8 ha hb hc).2 (h_step_1428 x)⟩ :
          aux_sym_8223 ha hb hc Λ) * a' (β (h_step_46425 x)) : aux_sym_8223 ha hb hc Λ) : MvPowerSeries Λ ℂ)
        push_cast
        refine hsum.trans (Finset.sum_congr rfl fun x _ => ?_)
        show h x * (x : MvPowerSeries Λ ℂ) = h x * a (β (h_step_46425 x))
        rw [h_step_27243 x x.2]
      rw [hrw]
      refine Ideal.sum_mem _ fun x _ => Ideal.mul_mem_left _ _ (Ideal.subset_span
        ⟨β (h_step_46425 x), h_step_49909 _ _ (Nat.lt_succ_of_le (Finset.le_sup x.2)), rfl⟩)
    exact (e (gg (N + 1))).2 h_step_52093
  set A : Finset (X →₀ ℕ) := h_step_2914.toFinset with h_step_49589
  have h_step_11608 : ∀ β, β ∈ A ↔ a' β ∉ aux_sym_10635 β := fun β => h_step_2914.mem_toFinset
  have h_step_19507 : ∀ β ∈ A, a β ≠ 0 := by
    intro β hβ h0
    apply (h_step_11608 β).1 hβ
    have : a' β = 0 := Subtype.ext h0
    rw [this]
    exact (aux_sym_10635 β).zero_mem
  have hgen : ∀ β, a' β ∈ Ideal.span (a' '' {γ | γ ∈ A ∧ γ ≤ β}) := by
    intro β
    refine WellFoundedLT.induction
      (motive := fun β => a' β ∈ Ideal.span (a' '' {γ | γ ∈ A ∧ γ ≤ β})) β ?_
    intro β ih
    by_cases hβ : β ∈ A
    · exact Ideal.subset_span ⟨β, ⟨hβ, le_rfl⟩, rfl⟩
    · have h1 : a' β ∈ aux_sym_10635 β := not_not.1 ((h_step_11608 β).not.1 hβ)
      refine (Ideal.span_le.2 ?_) h1
      rintro _ ⟨γ, hγ, rfl⟩
      exact Ideal.span_mono (Set.image_mono (f := a') fun δ (hδ : δ ∈ A ∧ δ ≤ γ) =>
        (⟨hδ.1, hδ.2.trans hγ.le⟩ : δ ∈ A ∧ δ ≤ β)) (ih γ hγ)
  obtain ⟨ε, hε, h_step_35997⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ i, ε ≤ aux_sym_4694 i := by
    by_cases hΛ : Nonempty Λ
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty aux_sym_4694,
        (Finset.lt_inf'_iff _).2 fun i _ => h_step_33061 i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    · exact ⟨1, one_pos, fun i => (hΛ ⟨i⟩).elim⟩
  obtain ⟨h_step_22866, h_step_52655, h_step_45890, C, hC⟩ := h_step_19117 Λ (↥A.powerset) (fun T => ↥(T.1))
    (fun T j => a j.1) (fun T j => h_step_15612 _) ε hε
  have hle : ∀ x, Sum.elim h_step_22866 h_step_13644 x ≤ ρ₀ x := by
    intro x
    cases x with
    | inl i => exact (h_step_45890 i).le.trans (h_step_35997 i)
    | inr i => exact le_rfl
  have h_step_49188 : ∑' β, coeffSumDef_14 h_step_22866 (a β) * wt h_step_13644 β < ⊤ := by
    rw [← h_step_13057 Λ X h_step_22866 h_step_13644 Φ]
    exact lt_of_le_of_lt (hc _ _ _ hle Φ) h_step_30541
  have h_step_13424 : ∀ β, coeffSumDef_14 h_step_22866 (a β) < ⊤ := fun β =>
    lt_of_ennreal_nnreal_lem_4 (ne_zero_of_nnreal_lem_7 h_step_48762 β)
      (ENNReal.le_tsum (f := fun β => coeffSumDef_14 h_step_22866 (a β) * wt h_step_13644 β) β) h_step_49188
  have hrep : ∀ β, ∃ h : ↥(A.filter (· ≤ β)) → MvPowerSeries Λ ℂ,
      a β = ∑ j, h j * a j.1 ∧ ∀ j, coeffSumDef_14 h_step_22866 (h j) ≤ (C : ℝ≥0∞) * coeffSumDef_14 h_step_22866 (a β) := by
    intro β
    have hT : A.filter (· ≤ β) ∈ A.powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
    refine hC ⟨A.filter (· ≤ β), hT⟩ (a β) (h_step_13424 β) ?_
    have h_step_10179 : a' '' {γ | γ ∈ A ∧ γ ≤ β} =
        Set.range (fun j : ↥(A.filter (· ≤ β)) => a' j.1) := by
      ext x
      constructor
      · rintro ⟨γ, hγ, rfl⟩
        exact ⟨⟨γ, Finset.mem_filter.2 hγ⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j.1, Finset.mem_filter.1 j.2, rfl⟩
    have hg := hgen β
    rw [h_step_10179, Ideal.mem_span_range_iff_exists_fun] at hg
    obtain ⟨cc, hcc⟩ := hg
    refine ⟨fun j => (cc j : MvPowerSeries Λ ℂ), fun j => (cc j).2, ?_⟩
    have := congrArg Subtype.val hcc
    push_cast at this
    exact this.symm
  choose hr h_step_34194 h_step_21475 using hrep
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
      rw [h_step_34194 β, ← Finset.sum_filter_of_ne (p := fun γ => γ ≤ β)]
      · rw [← Finset.sum_coe_sort (A.filter (fun γ => γ ≤ β))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dif_pos (Finset.mem_filter.1 j.2)]
      · intro γ _ aux_sym_8036
        by_contra hle
        apply aux_sym_8036
        rw [dif_neg (fun h => hle h.2), zero_mul]
  have H2 : ∀ β γ, H β γ ≠ 0 → γ ≤ β := by
    intro β γ h
    simp only [H] at h
    split_ifs at h with h1 h2 h3
    · exact le_of_eq h2
    · exact absurd rfl h
    · exact h3.2
    · exact absurd rfl h
  have hw1 : coeffSumDef_14 h_step_22866 (1 : MvPowerSeries Λ ℂ) = 1 := (ha Λ h_step_22866 0 0 0).2.2
  have aux_sym_5587 : ∀ γ η, coeffSumDef_14 h_step_22866 (H (η + γ) γ) ≤
      (if η = 0 then 1 else 0) + (C : ℝ≥0∞) * coeffSumDef_14 h_step_22866 (a (η + γ)) := by
    intro γ η
    by_cases hβ : η + γ ∈ A
    · simp only [H, if_pos hβ]
      by_cases hγ : γ = η + γ
      · have hη : η = 0 := add_right_cancel (hγ.symm.trans (zero_add γ).symm)
        rw [if_pos hγ, if_pos hη, hw1]
        exact le_self_add
      · rw [if_neg hγ, aux_sym_2662.B.aux_sym_1570]
        exact zero_le
    · simp only [H, if_neg hβ]
      by_cases h : γ ∈ A ∧ γ ≤ η + γ
      · rw [dif_pos h]
        exact le_add_left (h_step_21475 _ _)
      · rw [dif_neg h, aux_sym_2662.B.aux_sym_1570]
        exact zero_le
  let U : (X →₀ ℕ) → MvPowerSeries (Λ ⊕ X) ℂ := fun γ e =>
    MvPowerSeries.coeff (aux_sym_10903 e).1 (H ((aux_sym_10903 e).2 + γ) γ)
  have hUs : ∀ γ η, slice (U γ) η = H (η + γ) γ := by
    intro γ η
    ext δ
    rw [coeff_eq_lem_136]
    show MvPowerSeries.coeff (aux_sym_10903 (auxDef_5687 δ η)).1 (H ((aux_sym_10903 (auxDef_5687 δ η)).2 + γ) γ) = _
    rw [aux_eq_lem_12826]
  have hpos : nnrealDef_6 (Sum.elim h_step_22866 h_step_13644) := by
    intro x
    cases x with
    | inl i => exact h_step_52655 i
    | inr i => exact h_step_48762 i
  have h_step_38500 : ∀ γ, U γ ∈ complexNnrealDef (Λ ⊕ X) := by
    intro γ
    refine mem_of_complex_nnreal_lem hpos ?_
    rw [h_step_13057 Λ X h_step_22866 h_step_13644 (U γ)]
    simp_rw [hUs]
    have hwt : ∀ η, wt h_step_13644 η = wt h_step_13644 (η + γ) * (wt h_step_13644 γ)⁻¹ := by
      intro η
      rw [eq_of_nnreal_lem_473, mul_assoc, ENNReal.mul_inv_cancel (ne_zero_of_nnreal_lem_7 h_step_48762 γ) (ne_of_nnreal_lem _ _),
        mul_one]
    calc ∑' η, coeffSumDef_14 h_step_22866 (H (η + γ) γ) * wt h_step_13644 η
        ≤ ∑' η, ((if η = 0 then 1 else 0) + (C : ℝ≥0∞) * coeffSumDef_14 h_step_22866 (a (η + γ))) * wt h_step_13644 η :=
          ENNReal.tsum_le_tsum fun η => mul_le_mul_of_nonneg_right (aux_sym_5587 γ η) zero_le
      _ = ∑' η, (if η = 0 then 1 else 0) * wt h_step_13644 η + (C : ℝ≥0∞) *
            ((∑' η, coeffSumDef_14 h_step_22866 (a (η + γ)) * wt h_step_13644 (η + γ)) * (wt h_step_13644 γ)⁻¹) := by
          rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
          refine tsum_congr fun η => ?_
          rw [hwt η]
          ring
      _ < ⊤ := by
          refine ENNReal.add_lt_top.2 ⟨?_, ENNReal.mul_lt_top ENNReal.coe_lt_top
            (ENNReal.mul_lt_top ?_ ?_)⟩
          · rw [tsum_eq_single 0 (fun η hη => by simp [hη])]
            simp [eq_of_nnreal_lem_386]
          · exact lt_of_le_of_lt (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective γ)
              (fun β => coeffSumDef_14 h_step_22866 (a β) * wt h_step_13644 β)) h_step_49188
          · exact ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 (ne_zero_of_nnreal_lem_7 h_step_48762 γ))
  refine ⟨A, U, fun β hβ => h_step_19507 β hβ, fun β hβ => ⟨h_step_38500 β, ?_⟩, ?_⟩
  · rw [hUs, zero_add]
    simp [H, hβ]
  · apply eq_of_complex_lem_791
    intro β
    rw [sum_eq_of_complex_finset_lem_15]
    simp_rw [le_of_complex_lem_70, hUs]
    change a β = _
    rw [H1 β]
    refine Finset.sum_congr rfl fun γ _ => ?_
    split_ifs with h
    · rw [tsub_add_cancel_of_le h, mul_comm]
    · have : H β γ = 0 := by
        by_contra aux_sym_8036
        exact h (H2 β γ aux_sym_8036)
      rw [this, zero_mul]

end aux_sym_5200

theorem aux_lem_13927 (ha : complexDef_319) (hb : complexDef_247) (hc : complexDef_580) (h_step_13057 : complexSumDef_40) (h4 : aux_sym_6115) : aux_sym_5200 :=
  aux_lem_9993 ha hb hc h_step_13057 (aux_lem_20261 ha hb hc h4) (aux_lem_10106 ha hb hc h4)

end

end aux_sym_2662.B.SubmoduleIdealNs6
