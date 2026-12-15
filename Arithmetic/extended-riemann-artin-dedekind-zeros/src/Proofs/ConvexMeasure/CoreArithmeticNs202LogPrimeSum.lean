module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmetic2130
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs202

open Real MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

noncomputable def IsLogPrimeSumLtPred (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f g : G → ℝ → ℝ) : ℝ :=
  ∑ p ∈ Finset.Iic ⌊rexp T⌋₊ with p.Prime ∧ K0 < p,
    ∑ j ∈ Finset.Icc 1 ⌊T / Real.log p⌋₊,
      Real.log p * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..T, f τ (u - j * Real.log p) * g (c ^ j * τ) u * rexp (-u)

theorem convex_measure_eq_lem_5676 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f : G → ℝ → ℝ) :
    ArtinDedekindLSeries.IsLogPrimeSumLtPred2 sh K0 T f = IsLogPrimeSumLtPred sh K0 T f f := rfl

def ArtinGaloisNs2378 (f : G → ℝ → ℝ) : Prop :=
  ∀ τ, Measurable (f τ) ∧ ∃ C : ℝ, ∀ u, |f τ u| ≤ C

theorem convex_measure_mem_lem_268 : ArtinGaloisNs2378 (0 : G → ℝ → ℝ) :=
  fun _ => ⟨measurable_const, 0, fun _ => by simp⟩

theorem ArtinGaloisNs2378.add {f g : G → ℝ → ℝ} (hf : ArtinGaloisNs2378 f) (hg : ArtinGaloisNs2378 g) : ArtinGaloisNs2378 (f + g) := by
  intro τ
  obtain ⟨hf1, C, hC⟩ := hf τ
  obtain ⟨hg1, D, hD⟩ := hg τ
  refine ⟨hf1.add hg1, C + D, fun u => ?_⟩
  simp only [Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (hC u) (hD u))

theorem ArtinGaloisNs2378.smul {f : G → ℝ → ℝ} (c : ℝ) (hf : ArtinGaloisNs2378 f) : ArtinGaloisNs2378 (c • f) := by
  intro τ
  obtain ⟨hf1, C, hC⟩ := hf τ
  refine ⟨hf1.const_mul c, |c| * C, fun u => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC u) (abs_nonneg c)

theorem sum_mem_lem_1078 {ι : Type*} (s : Finset ι) (f : ι → G → ℝ → ℝ) (hf : ∀ i ∈ s, ArtinGaloisNs2378 (f i)) :
    ArtinGaloisNs2378 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (convex_measure_mem_lem_268 : ArtinGaloisNs2378 (0 : G → ℝ → ℝ))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem integrable_prop_of_measurable_abs_lem_18 {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ}
    (hC : ∀ u, |h u| ≤ C) (a b : ℝ) : IntervalIntegrable h volume a b := by
  have hi : IntegrableOn h (Set.uIoc a b) volume := by
    refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne
      hm.aestronglyMeasurable ?_
    exact ae_of_all _ fun u => by simpa [Real.norm_eq_abs] using hC u
  exact (intervalIntegrable_iff).2 hi

theorem integrable_eq_lem_90 {f g : G → ℝ → ℝ} (hf : ArtinGaloisNs2378 f) (hg : ArtinGaloisNs2378 g) (τ τ' : G)
    (a T : ℝ) : IntervalIntegrable (fun u => f τ (u - a) * g τ' u * rexp (-u)) volume 0 T := by
  obtain ⟨hf1, C, hC⟩ := hf τ
  obtain ⟨hg1, D, hD⟩ := hg τ'
  have hm : Measurable (fun u => f τ (u - a) * g τ' u) := by fun_prop
  have h1 : IntervalIntegrable (fun u => f τ (u - a) * g τ' u) volume 0 T :=
    integrable_prop_of_measurable_abs_lem_18 hm (C := C * D) (fun u => by
      rw [abs_mul]
      exact mul_le_mul (hC _) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hC 0))) 0 T
  exact h1.mul_continuousOn (Real.continuous_exp.comp continuous_neg).continuousOn

theorem integrable_eq_lem_140 {f : G → ℝ → ℝ} (hf : ArtinGaloisNs2378 f) (τ : G) (T : ℝ) :
    IntervalIntegrable (fun u => f τ u * rexp (-u)) volume 0 T := by
  obtain ⟨hf1, C, hC⟩ := hf τ
  exact (integrable_prop_of_measurable_abs_lem_18 hf1 hC 0 T).mul_continuousOn
    (Real.continuous_exp.comp continuous_neg).continuousOn

theorem convex_measure_eq_zero_lem_524 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (g : G → ℝ → ℝ) :
    IsLogPrimeSumLtPred sh K0 T 0 g = 0 := by
  simp [IsLogPrimeSumLtPred]

theorem convex_measure_eq_zero_lem_94 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f : G → ℝ → ℝ) :
    IsLogPrimeSumLtPred sh K0 T f 0 = 0 := by
  simp [IsLogPrimeSumLtPred]

theorem convex_measure_eq_lem_7606 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {f f' g : G → ℝ → ℝ}
    (hf : ArtinGaloisNs2378 f) (hf' : ArtinGaloisNs2378 f') (hg : ArtinGaloisNs2378 g) :
    IsLogPrimeSumLtPred sh K0 T (f + f') g = IsLogPrimeSumLtPred sh K0 T f g + IsLogPrimeSumLtPred sh K0 T f' g := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, (f + f') τ (u - a) * g τ' u * rexp (-u)) =
        (∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u)) +
          ∫ u in (0 : ℝ)..T, f' τ (u - a) * g τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_add (integrable_eq_lem_90 hf hg τ τ' a T)
      (integrable_eq_lem_90 hf' hg τ τ' a T)]
    congr 1
    funext u
    simp only [Pi.add_apply]
    ring
  simp only [IsLogPrimeSumLtPred, key, mul_add, Finset.sum_add_distrib]

theorem convex_measure_eq_lem_1732 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {f g g' : G → ℝ → ℝ}
    (hf : ArtinGaloisNs2378 f) (hg : ArtinGaloisNs2378 g) (hg' : ArtinGaloisNs2378 g') :
    IsLogPrimeSumLtPred sh K0 T f (g + g') = IsLogPrimeSumLtPred sh K0 T f g + IsLogPrimeSumLtPred sh K0 T f g' := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, f τ (u - a) * (g + g') τ' u * rexp (-u)) =
        (∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u)) +
          ∫ u in (0 : ℝ)..T, f τ (u - a) * g' τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_add (integrable_eq_lem_90 hf hg τ τ' a T)
      (integrable_eq_lem_90 hf hg' τ τ' a T)]
    congr 1
    funext u
    simp only [Pi.add_apply]
    ring
  simp only [IsLogPrimeSumLtPred, key, mul_add, Finset.sum_add_distrib]

theorem sum_mem_lem_902 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {ι : Type*} (s : Finset ι)
    (f : ι → G → ℝ → ℝ) (hf : ∀ i ∈ s, ArtinGaloisNs2378 (f i)) {g : G → ℝ → ℝ} (hg : ArtinGaloisNs2378 g) :
    IsLogPrimeSumLtPred sh K0 T (∑ i ∈ s, f i) g = ∑ i ∈ s, IsLogPrimeSumLtPred sh K0 T (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [convex_measure_eq_zero_lem_524]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, ArtinGaloisNs2378 (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      convex_measure_eq_lem_7606 sh K0 T (hf a (Finset.mem_insert_self a s)) (sum_mem_lem_1078 s f hs) hg, ih hs]

theorem sum_mem_lem_608 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {ι : Type*} (s : Finset ι)
    {f : G → ℝ → ℝ} (hf : ArtinGaloisNs2378 f) (g : ι → G → ℝ → ℝ) (hg : ∀ i ∈ s, ArtinGaloisNs2378 (g i)) :
    IsLogPrimeSumLtPred sh K0 T f (∑ i ∈ s, g i) = ∑ i ∈ s, IsLogPrimeSumLtPred sh K0 T f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [convex_measure_eq_zero_lem_94]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, ArtinGaloisNs2378 (g i) := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      convex_measure_eq_lem_1732 sh K0 T hf (hg a (Finset.mem_insert_self a s)) (sum_mem_lem_1078 s g hs), ih hs]

theorem convex_measure_eq_lem_6744 (sh : G → ℕ → ℝ) (K0 : ℕ) (T c : ℝ) (f g : G → ℝ → ℝ) :
    IsLogPrimeSumLtPred sh K0 T (c • f) g = c * IsLogPrimeSumLtPred sh K0 T f g := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, (c • f) τ (u - a) * g τ' u * rexp (-u)) =
        c * ∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [IsLogPrimeSumLtPred, key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun τ _ => by ring

theorem convex_measure_eq_lem_3414 (sh : G → ℕ → ℝ) (K0 : ℕ) (T c : ℝ) (f g : G → ℝ → ℝ) :
    IsLogPrimeSumLtPred sh K0 T f (c • g) = c * IsLogPrimeSumLtPred sh K0 T f g := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, f τ (u - a) * (c • g) τ' u * rexp (-u)) =
        c * ∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [IsLogPrimeSumLtPred, key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun τ _ => by ring

theorem sum_mem_of_measurable_abs_lem (T : ℝ) {ι : Type*} (s : Finset ι) (f : ι → G → ℝ → ℝ)
    (hf : ∀ i ∈ s, ArtinGaloisNs2378 (f i)) : sumIntegralDef_10 T (∑ i ∈ s, f i) = ∑ i ∈ s, sumIntegralDef_10 T (f i) := by
  unfold sumIntegralDef_10
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← intervalIntegral.integral_finset_sum fun i hi => integrable_eq_lem_140 (hf i hi) τ T]
  congr 1
  funext u
  simp only [Finset.sum_apply, Finset.sum_mul]

theorem sum_eq_of_cont_measurable_lem (T : ℝ) {ι : Type*} (s : Finset ι) (f : ι → G → ℝ → ℝ)
    (hf : ∀ i ∈ s, ArtinGaloisNs2378 (f i)) : mass_2 T (∑ i ∈ s, f i) = ∑ i ∈ s, mass_2 T (f i) := by
  unfold mass_2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← intervalIntegral.integral_finset_sum fun i hi =>
    (let h := hf i hi τ; integrable_prop_of_measurable_abs_lem_18 h.1 h.2.choose_spec 0 T)]
  congr 1
  funext u
  simp only [Finset.sum_apply]

theorem convex_measure_eq_lem_3338 (T c : ℝ) (f : G → ℝ → ℝ) : sumIntegralDef_10 T (c • f) = c * sumIntegralDef_10 T f := by
  simp only [sumIntegralDef_10, Pi.smul_apply, smul_eq_mul, mul_assoc, intervalIntegral.integral_const_mul,
    Finset.mul_sum]

theorem convex_measure_eq_lem_444 (T c : ℝ) (f : G → ℝ → ℝ) : mass_2 T (c • f) = c * mass_2 T f := by
  simp only [mass_2, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul,
    Finset.mul_sum]

open scoped Classical in
noncomputable def mvpolyPolySuppDef_44 {ι : Type*} (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (convexMeasureDef_462 : ι → G)
    (num start : ι → ℕ) (i : ι) : G → ℝ → ℝ :=
  fun τ u => if convexMeasureDef_462 i = τ then coreArithmeticDef_2130 η (φ τ ⌊(start i : ℝ) * η⌋₊ (num i)) (start i) u else 0

theorem sum_eq_lem_2558 {ι : Type*} [Fintype ι] (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ)
    (convexMeasureDef_462 : ι → G) (num start : ι → ℕ) :
    supp_subset_lem_56 η φ convexMeasureDef_462 num start = ∑ i, mvpolyPolySuppDef_44 η φ convexMeasureDef_462 num start i := by
  classical
  funext τ u
  simp only [supp_subset_lem_56, mvpolyPolySuppDef_44, Finset.sum_apply, Finset.sum_filter]

theorem measurable_abs_sum_le_lem (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (coreArithmeticDef_2130 η ψ s) := by
  unfold coreArithmeticDef_2130
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  exact (measurable_from_nat (f := ψ)).comp
    (Nat.measurable_floor.comp ((measurable_id.sub_const _).div_const _))

theorem abs_sum_le_lem_120 {η : ℝ} {ψ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hψ : ∀ k, |ψ k| ≤ C) (s : ℕ)
    (u : ℝ) : |coreArithmeticDef_2130 η ψ s u| ≤ C := by
  unfold coreArithmeticDef_2130
  split_ifs
  · exact hψ _
  · simpa using hC

theorem convex_measure_prop_of_abs_lem_8 {ι : Type*} (η : ℝ) {φ : G → ℕ → ℕ → ℕ → ℝ}
    (hφ : ∀ τ b n k, |φ τ b n k| ≤ n) (convexMeasureDef_462 : ι → G) (num start : ι → ℕ) (i : ι) :
    ArtinGaloisNs2378 (mvpolyPolySuppDef_44 η φ convexMeasureDef_462 num start i) := by
  classical
  intro τ
  refine ⟨?_, num i, fun u => ?_⟩
  · unfold mvpolyPolySuppDef_44
    split_ifs
    · exact measurable_abs_sum_le_lem _ _ _
    · exact measurable_const
  · unfold mvpolyPolySuppDef_44
    split_ifs
    · exact abs_sum_le_lem_120 (Nat.cast_nonneg _) (hφ _ _ _) _ _
    · simp

end ArtinDedekindLSeries.CoreArithmeticNs202
