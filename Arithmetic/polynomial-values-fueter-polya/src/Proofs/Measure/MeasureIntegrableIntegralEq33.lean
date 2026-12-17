module
public import Proofs.Measure.MeasureIntegralComplex14

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs3261
open UnitAddTorus MeasureTheory ComplexConjugate Finset

namespace AuxNs4080

theorem integral_complex_eq_lem_11 (m n : Fin 2 → ℤ) :
    ∫ t, mFourier m t * conj (mFourier n t) = if n = m then (1 : ℂ) else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 2))) n m
  rw [ContinuousMap.inner_toLp] at h
  have aux_sym_6589 : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  convert h using 4
  funext i
  show AddCircle.measureSpace 1 = ⟨AddCircle.haarAddCircle⟩
  rw [aux_sym_6589]
  rfl

def aux_sym_2922 (x : Fin 4 → ℤ) : Fin 2 → ℤ := ![∑ i, x i, ∑ i, x i ^ 3]

theorem sum_iff_lem_28 (x : Fin 4 → ℤ) (s c : ℤ) : aux_sym_2922 x = ![s, c] ↔ ∑ i, x i = s ∧ ∑ i, x i ^ 3 = c := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem sum_prod_eq_of_finset_lem_26 {ι : Type*} (s : Finset ι) (w : ι → Fin 2 → ℤ) (t : UnitAddTorus (Fin 2)) :
    ∏ i ∈ s, mFourier (w i) t = mFourier (∑ i ∈ s, w i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mFourier_zero]
  | insert j s hj ih => rw [prod_insert hj, sum_insert hj, mFourier_add, ih]

theorem sum_prod_eq_of_complex_lem_8 (I : Finset ℤ) (a : ℤ → ℂ) (t : UnitAddTorus (Fin 2)) :
    complexFinsetSumDef_2 I a t ^ 4 = ∑ x ∈ Fintype.piFinset (fun _ : Fin 4 => I),
      (∏ i, a (x i)) * mFourier (aux_sym_2922 x) t := by
  rw [complexFinsetSumDef_2, ← Fin.prod_const, prod_univ_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib, sum_prod_eq_of_finset_lem_26]
  congr 2

theorem integral_lem (I : Finset ℤ) (a : ℤ → ℂ) :
    ((∫ t, ‖complexFinsetSumDef_2 I a t‖ ^ 8 : ℝ) : ℂ) = ∑ x ∈ Fintype.piFinset (fun _ : Fin 4 => I),
      ∑ y ∈ Fintype.piFinset (fun _ : Fin 4 => I),
        (∏ i, a (x i)) * conj (∏ i, a (y i)) * (if aux_sym_2922 y = aux_sym_2922 x then 1 else 0) := by
  rw [← integral_complex_ofReal]
  have h : ∀ t, ((‖complexFinsetSumDef_2 I a t‖ ^ 8 : ℝ) : ℂ) = ∑ x ∈ Fintype.piFinset (fun _ : Fin 4 => I),
      ∑ y ∈ Fintype.piFinset (fun _ : Fin 4 => I),
        (∏ i, a (x i)) * conj (∏ i, a (y i)) * (mFourier (aux_sym_2922 x) t * conj (mFourier (aux_sym_2922 y) t)) := by
    intro t
    rw [show ‖complexFinsetSumDef_2 I a t‖ ^ 8 = ‖complexFinsetSumDef_2 I a t ^ 4‖ ^ 2 by rw [norm_pow, ← pow_mul]]
    rw [Complex.ofReal_pow, ← Complex.mul_conj', sum_prod_eq_of_complex_lem_8, map_sum, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [map_mul]
    ring
  simp_rw [h]
  have hc : ∀ m n : Fin 2 → ℤ, Integrable (fun t => mFourier m t * conj (mFourier n t)) := by
    intro m n
    exact (by fun_prop : Continuous fun t => mFourier m t * conj (mFourier n t)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hc _ _).const_mul _]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => (hc _ _).const_mul _]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, integral_complex_eq_lem_11]

end AuxNs4080

open AuxNs4080 in
theorem aux_lem_23071 : AuxNs4080 := by
  intro I a R hR
  set S := Fintype.piFinset fun _ : Fin 4 => I with hS
  set c : (Fin 4 → ℤ) → ℂ := fun x => ∏ i, a (x i) with hc
  have h_step_40890 : ∀ x, ((S.filter fun y => aux_sym_2922 y = aux_sym_2922 x).card : ℝ) ≤ R := by
    intro x
    have h : S.filter (fun y => aux_sym_2922 y = aux_sym_2922 x) =
        S.filter (fun y => ∑ i, y i = ∑ i, x i ∧ ∑ i, y i ^ 3 = ∑ i, x i ^ 3) :=
      filter_congr fun y _ => sum_iff_lem_28 y _ _
    rw [h]
    exact hR _ _
  have h_step_42243 : ∑ x ∈ S, ‖c x‖ ^ 2 = complexNormFinsetDef_12 I a ^ 4 := by
    simp only [hc, norm_prod, ← prod_pow]
    rw [hS, ← prod_univ_sum (t := fun _ : Fin 4 => I) (f := fun _ n => ‖a n‖ ^ 2), Fin.prod_const,
      complexNormFinsetDef_12]
  have hle : ∫ t, ‖complexFinsetSumDef_2 I a t‖ ^ 8 ≤
      ∑ x ∈ S, ∑ y ∈ S, if aux_sym_2922 y = aux_sym_2922 x then ‖c x‖ * ‖c y‖ else 0 := by
    have h1 := congrArg norm (integral_lem I a)
    rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun t => by positivity)] at h1
    rw [h1]
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => (norm_sum_le _ _).trans
      (le_of_eq (sum_congr rfl fun y _ => ?_)))
    split_ifs <;> simp [hc]
  have h2 : 2 * ∑ x ∈ S, ∑ y ∈ S, (if aux_sym_2922 y = aux_sym_2922 x then ‖c x‖ * ‖c y‖ else 0) ≤
      ∑ x ∈ S, ∑ y ∈ S, (if aux_sym_2922 y = aux_sym_2922 x then ‖c x‖ ^ 2 else 0) +
        ∑ x ∈ S, ∑ y ∈ S, (if aux_sym_2922 x = aux_sym_2922 y then ‖c y‖ ^ 2 else 0) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    by_cases h : aux_sym_2922 y = aux_sym_2922 x
    · simp only [h, ↓reduceIte]
      nlinarith [sq_nonneg (‖c x‖ - ‖c y‖)]
    · simp [h, Ne.symm h]
  have hA : ∑ x ∈ S, ∑ y ∈ S, (if aux_sym_2922 y = aux_sym_2922 x then ‖c x‖ ^ 2 else 0) ≤ R * complexNormFinsetDef_12 I a ^ 4 := by
    rw [← h_step_42243, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h_step_40890 x) (by positivity)
  have hB : ∑ x ∈ S, ∑ y ∈ S, (if aux_sym_2922 x = aux_sym_2922 y then ‖c y‖ ^ 2 else 0) =
      ∑ x ∈ S, ∑ y ∈ S, (if aux_sym_2922 y = aux_sym_2922 x then ‖c x‖ ^ 2 else 0) := sum_comm
  linarith

end aux_sym_5167.AuxNs6785.AuxNs3261
