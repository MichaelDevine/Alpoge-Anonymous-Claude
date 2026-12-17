module

public import Proofs.Measure.MeasureIntegralPrime6
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace aux_sym_10207.AuxNs404

open Real MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

noncomputable def integralPrimeLogDef (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f g : G → ℝ → ℝ) : ℝ :=
  ∑ p ∈ Finset.Iic ⌊rexp T⌋₊ with p.Prime ∧ K0 < p,
    ∑ j ∈ Finset.Icc 1 ⌊T / Real.log p⌋₊,
      Real.log p * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..T, f τ (u - j * Real.log p) * g (c ^ j * τ) u * rexp (-u)

theorem aux_eq_lem_12458 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f : G → ℝ → ℝ) :
    aux_sym_10207.integralPrimeLogDef_2 sh K0 T f = integralPrimeLogDef sh K0 T f f := rfl

def AuxNs5212 (f : G → ℝ → ℝ) : Prop :=
  ∀ τ, Measurable (f τ) ∧ ∃ C : ℝ, ∀ u, |f τ u| ≤ C

theorem aux_lem_15869 : AuxNs5212 (0 : G → ℝ → ℝ) :=
  fun _ => ⟨measurable_const, 0, fun _ => by simp⟩

theorem AuxNs5212.add {f g : G → ℝ → ℝ} (hf : AuxNs5212 f) (hg : AuxNs5212 g) : AuxNs5212 (f + g) := by
  intro τ
  obtain ⟨hf1, C, hC⟩ := hf τ
  obtain ⟨hg1, D, hD⟩ := hg τ
  refine ⟨hf1.add hg1, C + D, fun u => ?_⟩
  simp only [Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (hC u) (hD u))

theorem AuxNs5212.smul {f : G → ℝ → ℝ} (c : ℝ) (hf : AuxNs5212 f) : AuxNs5212 (c • f) := by
  intro τ
  obtain ⟨hf1, C, hC⟩ := hf τ
  refine ⟨hf1.const_mul c, |c| * C, fun u => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC u) (abs_nonneg c)

theorem sum_mem_of_finset_lem_39 {ι : Type*} (s : Finset ι) (f : ι → G → ℝ → ℝ) (hf : ∀ i ∈ s, AuxNs5212 (f i)) :
    AuxNs5212 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (aux_lem_15869 : AuxNs5212 (0 : G → ℝ → ℝ))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem measure_of_measurable_lem_6 {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ}
    (hC : ∀ u, |h u| ≤ C) (a b : ℝ) : IntervalIntegrable h volume a b := by
  have hi : IntegrableOn h (Set.uIoc a b) volume := by
    refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne
      hm.aestronglyMeasurable ?_
    exact ae_of_all _ fun u => by simpa [Real.norm_eq_abs] using hC u
  exact (intervalIntegrable_iff).2 hi

theorem measure_lem_8 {f g : G → ℝ → ℝ} (hf : AuxNs5212 f) (hg : AuxNs5212 g) (τ τ' : G)
    (a T : ℝ) : IntervalIntegrable (fun u => f τ (u - a) * g τ' u * rexp (-u)) volume 0 T := by
  obtain ⟨hf1, C, hC⟩ := hf τ
  obtain ⟨hg1, D, hD⟩ := hg τ'
  have hm : Measurable (fun u => f τ (u - a) * g τ' u) := by fun_prop
  have h1 : IntervalIntegrable (fun u => f τ (u - a) * g τ' u) volume 0 T :=
    measure_of_measurable_lem_6 hm (C := C * D) (fun u => by
      rw [abs_mul]
      exact mul_le_mul (hC _) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hC 0))) 0 T
  exact h1.mul_continuousOn (Real.continuous_exp.comp continuous_neg).continuousOn

theorem measure_lem_13 {f : G → ℝ → ℝ} (hf : AuxNs5212 f) (τ : G) (T : ℝ) :
    IntervalIntegrable (fun u => f τ u * rexp (-u)) volume 0 T := by
  obtain ⟨hf1, C, hC⟩ := hf τ
  exact (measure_of_measurable_lem_6 hf1 hC 0 T).mul_continuousOn
    (Real.continuous_exp.comp continuous_neg).continuousOn

theorem aux_eq_zero_lem_983 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (g : G → ℝ → ℝ) :
    integralPrimeLogDef sh K0 T 0 g = 0 := by
  simp [integralPrimeLogDef]

theorem aux_eq_zero_lem_182 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f : G → ℝ → ℝ) :
    integralPrimeLogDef sh K0 T f 0 = 0 := by
  simp [integralPrimeLogDef]

theorem aux_eq_lem_16403 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {f f' g : G → ℝ → ℝ}
    (hf : AuxNs5212 f) (hf' : AuxNs5212 f') (hg : AuxNs5212 g) :
    integralPrimeLogDef sh K0 T (f + f') g = integralPrimeLogDef sh K0 T f g + integralPrimeLogDef sh K0 T f' g := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, (f + f') τ (u - a) * g τ' u * rexp (-u)) =
        (∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u)) +
          ∫ u in (0 : ℝ)..T, f' τ (u - a) * g τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_add (measure_lem_8 hf hg τ τ' a T)
      (measure_lem_8 hf' hg τ τ' a T)]
    congr 1
    funext u
    simp only [Pi.add_apply]
    ring
  simp only [integralPrimeLogDef, key, mul_add, Finset.sum_add_distrib]

theorem aux_eq_lem_3705 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {f g g' : G → ℝ → ℝ}
    (hf : AuxNs5212 f) (hg : AuxNs5212 g) (hg' : AuxNs5212 g') :
    integralPrimeLogDef sh K0 T f (g + g') = integralPrimeLogDef sh K0 T f g + integralPrimeLogDef sh K0 T f g' := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, f τ (u - a) * (g + g') τ' u * rexp (-u)) =
        (∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u)) +
          ∫ u in (0 : ℝ)..T, f τ (u - a) * g' τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_add (measure_lem_8 hf hg τ τ' a T)
      (measure_lem_8 hf hg' τ τ' a T)]
    congr 1
    funext u
    simp only [Pi.add_apply]
    ring
  simp only [integralPrimeLogDef, key, mul_add, Finset.sum_add_distrib]

theorem sum_eq_of_finset_lem_73 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {ι : Type*} (s : Finset ι)
    (f : ι → G → ℝ → ℝ) (hf : ∀ i ∈ s, AuxNs5212 (f i)) {g : G → ℝ → ℝ} (hg : AuxNs5212 g) :
    integralPrimeLogDef sh K0 T (∑ i ∈ s, f i) g = ∑ i ∈ s, integralPrimeLogDef sh K0 T (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_983]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, AuxNs5212 (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      aux_eq_lem_16403 sh K0 T (hf a (Finset.mem_insert_self a s)) (sum_mem_of_finset_lem_39 s f hs) hg, ih hs]

theorem sum_eq_of_finset_lem_47 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {ι : Type*} (s : Finset ι)
    {f : G → ℝ → ℝ} (hf : AuxNs5212 f) (g : ι → G → ℝ → ℝ) (hg : ∀ i ∈ s, AuxNs5212 (g i)) :
    integralPrimeLogDef sh K0 T f (∑ i ∈ s, g i) = ∑ i ∈ s, integralPrimeLogDef sh K0 T f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_182]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, AuxNs5212 (g i) := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      aux_eq_lem_3705 sh K0 T hf (hg a (Finset.mem_insert_self a s)) (sum_mem_of_finset_lem_39 s g hs), ih hs]

theorem aux_eq_lem_14595 (sh : G → ℕ → ℝ) (K0 : ℕ) (T c : ℝ) (f g : G → ℝ → ℝ) :
    integralPrimeLogDef sh K0 T (c • f) g = c * integralPrimeLogDef sh K0 T f g := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, (c • f) τ (u - a) * g τ' u * rexp (-u)) =
        c * ∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [integralPrimeLogDef, key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun τ _ => by ring

theorem aux_eq_lem_7522 (sh : G → ℕ → ℝ) (K0 : ℕ) (T c : ℝ) (f g : G → ℝ → ℝ) :
    integralPrimeLogDef sh K0 T f (c • g) = c * integralPrimeLogDef sh K0 T f g := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, f τ (u - a) * (c • g) τ' u * rexp (-u)) =
        c * ∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [integralPrimeLogDef, key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun τ _ => by ring

theorem sum_eq_of_finset_lem_129 (T : ℝ) {ι : Type*} (s : Finset ι) (f : ι → G → ℝ → ℝ)
    (hf : ∀ i ∈ s, AuxNs5212 (f i)) : integralSumDef_3 T (∑ i ∈ s, f i) = ∑ i ∈ s, integralSumDef_3 T (f i) := by
  unfold integralSumDef_3
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← intervalIntegral.integral_finset_sum fun i hi => measure_lem_13 (hf i hi) τ T]
  congr 1
  funext u
  simp only [Finset.sum_apply, Finset.sum_mul]

theorem sum_lem_234 (T : ℝ) {ι : Type*} (s : Finset ι) (f : ι → G → ℝ → ℝ)
    (hf : ∀ i ∈ s, AuxNs5212 (f i)) : aux_sym_127 T (∑ i ∈ s, f i) = ∑ i ∈ s, aux_sym_127 T (f i) := by
  unfold aux_sym_127
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← intervalIntegral.integral_finset_sum fun i hi =>
    (let h := hf i hi τ; measure_of_measurable_lem_6 h.1 h.2.choose_spec 0 T)]
  congr 1
  funext u
  simp only [Finset.sum_apply]

theorem aux_eq_lem_7331 (T c : ℝ) (f : G → ℝ → ℝ) : integralSumDef_3 T (c • f) = c * integralSumDef_3 T f := by
  simp only [integralSumDef_3, Pi.smul_apply, smul_eq_mul, mul_assoc, intervalIntegral.integral_const_mul,
    Finset.mul_sum]

theorem aux_eq_lem_939 (T c : ℝ) (f : G → ℝ → ℝ) : aux_sym_127 T (c • f) = c * aux_sym_127 T f := by
  simp only [aux_sym_127, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul,
    Finset.mul_sum]

open scoped Classical in
noncomputable def auxDef_6335 {ι : Type*} (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (aux_sym_5829 : ι → G)
    (num start : ι → ℕ) (i : ι) : G → ℝ → ℝ :=
  fun τ u => if aux_sym_5829 i = τ then aux_sym_7892 η (φ τ ⌊(start i : ℝ) * η⌋₊ (num i)) (start i) u else 0

theorem sum_eq_lem_910 {ι : Type*} [Fintype ι] (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ)
    (aux_sym_5829 : ι → G) (num start : ι → ℕ) :
    aux_decl_779 η φ aux_sym_5829 num start = ∑ i, auxDef_6335 η φ aux_sym_5829 num start i := by
  classical
  funext τ u
  simp only [aux_decl_779, auxDef_6335, Finset.sum_apply, Finset.sum_filter]

theorem measurable_lem_16 (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (aux_sym_7892 η ψ s) := by
  unfold aux_sym_7892
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  exact (measurable_from_nat (f := ψ)).comp
    (Nat.measurable_floor.comp ((measurable_id.sub_const _).div_const _))

theorem aux_le_lem_5552 {η : ℝ} {ψ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hψ : ∀ k, |ψ k| ≤ C) (s : ℕ)
    (u : ℝ) : |aux_sym_7892 η ψ s u| ≤ C := by
  unfold aux_sym_7892
  split_ifs
  · exact hψ _
  · simpa using hC

theorem aux_lem_8741 {ι : Type*} (η : ℝ) {φ : G → ℕ → ℕ → ℕ → ℝ}
    (hφ : ∀ τ b n k, |φ τ b n k| ≤ n) (aux_sym_5829 : ι → G) (num start : ι → ℕ) (i : ι) :
    AuxNs5212 (auxDef_6335 η φ aux_sym_5829 num start i) := by
  classical
  intro τ
  refine ⟨?_, num i, fun u => ?_⟩
  · unfold auxDef_6335
    split_ifs
    · exact measurable_lem_16 _ _ _
    · exact measurable_const
  · unfold auxDef_6335
    split_ifs
    · exact aux_le_lem_5552 (Nat.cast_nonneg _) (hφ _ _ _) _ _
    · simp

end aux_sym_10207.AuxNs404
