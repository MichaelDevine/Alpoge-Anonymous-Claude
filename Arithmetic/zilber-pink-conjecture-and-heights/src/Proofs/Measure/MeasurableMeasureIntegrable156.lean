module
public import Proofs.Polynomial.PolyZmodPrime8
public import Proofs.Measure.MeasureIntegralZmod16
public import Proofs.Measure.MeasurableMeasurePrimeEq6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs257
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 Classical

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def zmodNnrealSumDef_3 (A : ι → ℕ → ℝ → ℝ≥0) (x : ι → OnePoint (ZMod p)) (v : OnePoint (ZMod p)) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => ∑ i, if x i = v then A i m μ else 0

private theorem eq_of_zmod_nnreal_lem_93 {N : Finset (OnePoint (ZMod p))} {ω ω' : OnePoint (ZMod p) → ℝ≥0}
    (h : ∀ v ∈ N, ω v = ω' v) : aux_sym_3839 N ω = aux_sym_3839 N ω' := by
  have hl := sum_le_lem_360 N ω ω'
  have h0 : ∑ v ∈ N, |(ω v : ℝ) - ω' v| = 0 := Finset.sum_eq_zero fun v aux_sym_6589 => by simp [h v aux_sym_6589]
  rw [h0] at hl
  exact NNReal.coe_injective (sub_eq_zero.mp (abs_nonpos_iff.mp hl))

private theorem zmod_continuous_of_finset_lem (N : Finset (OnePoint (ZMod p))) :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 => aux_sym_3839 N ω := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.card : ℝ≥0)) fun ω ω' => ?_).continuous
  rw [NNReal.dist_eq]
  calc |(aux_sym_3839 N ω : ℝ) - aux_sym_3839 N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := sum_le_lem_360 N ω ω'
    _ ≤ ∑ v ∈ N, dist ω ω' := Finset.sum_le_sum fun v _ => by
        rw [← NNReal.dist_eq]; exact dist_le_pi_dist ω ω' v
    _ = (N.card : ℝ≥0) * dist ω ω' := by simp

private theorem measurable_of_zmod_nnreal_lem_3 (N : Finset (OnePoint (ZMod p))) (g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (m : ℕ) (hg : ∀ v, Measurable (g v m)) : Measurable fun μ => aux_sym_9833.Cone.zmodNnrealFinsetDef_25 N g m μ := by
  unfold aux_sym_9833.Cone.zmodNnrealFinsetDef_25
  exact measurable_real_toNNReal.mul ((zmod_continuous_of_finset_lem N).measurable.comp
    (measurable_pi_iff.mpr fun v => (hg v).div measurable_real_toNNReal))

private theorem measurable_lem_50 (N : Finset (OnePoint (ZMod p))) (g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (m : ℕ) (hg : ∀ v, Measurable (g v m)) : Measurable fun μ => aux_sym_9833.Cone.zmodNnrealFinsetDef_13 N g m μ := by
  unfold aux_sym_9833.Cone.zmodNnrealFinsetDef_13
  refine measurable_real_toNNReal.comp ((Finset.measurable_sum _ fun v _ => ?_).sub
    (measurable_const.mul measurable_id))
  exact (measurable_const.mul ((hg v).coe_nnreal_real.min measurable_id)).sub (hg v).coe_nnreal_real

private theorem sum_eq_of_zmod_nnreal_lem_16 (d : ι → ℝ≥0) (c : ℝ≥0) (x : ι → OnePoint (ZMod p)) :
    push (fun i => d i / c) x = fun v => (∑ i, if x i = v then d i else 0) / c := by
  funext v
  simp only [push, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

private theorem sum_eq_of_zmod_nnreal_lem_12 (d : ι → ℝ≥0) {μ : ℝ} (hμ : 0 < μ) (x : ι → OnePoint (ZMod p)) :
    (aux_sym_9833.Cone.zmodNnrealFinsetDef_25 (aux_decl_839 x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) ^ 2 -
        (aux_sym_9833.Cone.zmodNnrealFinsetDef_13 (aux_decl_839 x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) ^ 2 =
      μ ^ 2 * aux_sym_3986 (fun i => d i / μ.toNNReal) x := by
  have h_step_5761 : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
  have h1 : (aux_sym_9833.Cone.zmodNnrealFinsetDef_25 (aux_decl_839 x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) =
      μ * aux_sym_3839 (aux_decl_839 x) (push (fun i => d i / μ.toNNReal) x) := by
    simp only [aux_sym_9833.Cone.zmodNnrealFinsetDef_25, sum_eq_of_zmod_nnreal_lem_16, NNReal.coe_mul, h_step_5761]
  have h2 : (aux_sym_9833.Cone.zmodNnrealFinsetDef_13 (aux_decl_839 x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) =
      μ * max (zmodNnrealFinsetDef_10 (aux_decl_839 x) (push (fun i => d i / μ.toNNReal) x)) 0 := by
    simp only [aux_sym_9833.Cone.zmodNnrealFinsetDef_13, zmodNnrealFinsetDef_10, sum_eq_of_zmod_nnreal_lem_16, NNReal.coe_div, h_step_5761, Real.coe_toNNReal']
    rw [mul_max_of_nonneg _ _ hμ.le, mul_zero, mul_sub, Finset.mul_sum]
    congr 2
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_sub, ← mul_assoc, mul_comm μ 2, mul_assoc, mul_comm μ (min _ _), min_mul_of_nonneg _ _ hμ.le,
        div_mul_cancel₀ _ hμ.ne', one_mul, mul_div_cancel₀ _ hμ.ne']
    · ring
  rw [h1, h2, aux_sym_3986]
  ring

private theorem sum_eq_of_zmod_nnreal_lem_3 (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) :
    ∑ v ∈ aux_decl_839 x, push w x v = ∑ i, w i := by
  simp only [push]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp [aux_decl_839]

private theorem sum_le_of_zmod_nnreal_lem_4 (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) : aux_sym_3986 w x ≤ (∑ i, (w i : ℝ)) ^ 2 := by
  have hD : (aux_sym_3839 (aux_decl_839 x) (push w x) : ℝ) ≤ ∑ i, (w i : ℝ) := by
    have h := sum_le_lem_209 (aux_decl_839 x) (push w x)
    rw [sum_eq_of_zmod_nnreal_lem_3] at h
    exact_mod_cast h
  have h0 : (0 : ℝ) ≤ aux_sym_3839 (aux_decl_839 x) (push w x) := NNReal.coe_nonneg _
  unfold aux_sym_3986
  nlinarith [sq_nonneg (max (zmodNnrealFinsetDef_10 (aux_decl_839 x) (push w x)) 0)]

variable {T : ι → Type} [∀ i, Fintype (T i)] (cls : ∀ i, T i → OnePoint (ZMod p)) (π : ∀ i, T i → ℝ≥0)

theorem card_sum_le_of_nnreal_lem_6 (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ}
    (h_step_22640 : 0 ≤ ρ)
    (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ) (d : ι → ℝ≥0) {μ t l : ℝ} (hμ : 1 ≤ μ)
    (hμp : μ < p) (hd : ∀ i, (d i : ℝ) ≤ t) (hl : ∑ i, (d i : ℝ) ≤ l) (aux_sym_2101 : l ≤ 2 * p) :
    ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then
          ((aux_sym_9833.Cone.zmodNnrealFinsetDef_25 (aux_decl_839 fun j => cls j (τ j))
              (fun v _ _ => ∑ i, if cls i (τ i) = v then d i else 0) 0 μ : ℝ) ^ 2 -
            (aux_sym_9833.Cone.zmodNnrealFinsetDef_13 (aux_decl_839 fun j => cls j (τ j))
              (fun v _ _ => ∑ i, if cls i (τ i) = v then d i else 0) 0 μ : ℝ) ^ 2) else 0) ≤
      t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 := by
  have hμ0 : 0 < μ := by linarith
  have h_step_5761 : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ0.le
  set w : ι → ℝ≥0 := fun i => d i / μ.toNNReal with hw
  have hwc : ∀ i, (w i : ℝ) = d i / μ := fun i => by simp [hw, h_step_5761]
  have hsum : ∑ i, (w i : ℝ) = (∑ i, (d i : ℝ)) / μ := by simp only [hwc, Finset.sum_div]
  have hS0 : 0 ≤ ∑ i, (d i : ℝ) := Finset.sum_nonneg fun i _ => (d i).2
  have ha : ∀ i, (w i : ℝ) ≤ t / μ := fun i => by rw [hwc]; exact div_le_div_of_nonneg_right (hd i) hμ0.le
  have h_step_54887 : ∑ i, (w i : ℝ) ≤ 2 * p := by
    rw [hsum]; exact (div_le_self hS0 hμ).trans (hl.trans aux_sym_2101)
  have h_step_47938 := card_sum_le_lem_25 w cls π hπ hρ ha h_step_54887
  have hk : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) ^ 2 + 2) := by positivity
  calc _ ≤ ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * (μ ^ 2 * aux_sym_3986 w fun j => cls j (τ j)) := by
        refine Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun j _ => (π j (τ j)).2)
        rw [sum_eq_of_zmod_nnreal_lem_12 d hμ0]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (sq_nonneg _) (aux_sym_9086 w _)
    _ = μ ^ 2 * ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * aux_sym_3986 w fun j => cls j (τ j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
    _ ≤ μ ^ 2 * ((t / μ) ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 +
          ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (w i : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left h_step_47938 (sq_nonneg _)
    _ = t ^ 2 + (μ / p) ^ 2 * (Fintype.card ι : ℝ) ^ 2 +
          ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (d i : ℝ)) ^ 2 := by
        rw [hsum]; field_simp
    _ ≤ t ^ 2 + 1 * (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 := by
        have hp0 : (0 : ℝ) < p := by linarith
        have h1 : (μ / p) ^ 2 ≤ 1 := by
          rw [div_pow, div_le_one (by positivity)]
          exact pow_le_pow_left₀ hμ0.le hμp.le 2
        have h2 : (∑ i, (d i : ℝ)) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hS0 hl 2
        gcongr
    _ = _ := by ring

theorem log_card_le_of_measurable_lem (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ}
    (h_step_22640 : 0 ≤ ρ)
    (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ) (n : ℕ) (A C : ι → ℕ → ℝ → ℝ≥0)
    (hA : ∀ i m, Measurable (A i m)) (hC : ∀ i m, Measurable (C i m)) (h_step_41930 : ∀ μ ∈ aux_decl_165 p, 1 ≤ μ ∧ μ < p)
    {t l : ℝ} (hd : ∀ i m, ∀ μ ∈ aux_decl_165 p, ((A i m μ - C i m μ : ℝ≥0) : ℝ) ≤ t)
    (hl : ∀ m, ∀ μ ∈ aux_decl_165 p, ∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ) ≤ l) (aux_sym_2101 : l ≤ 2 * p) :
    ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then
          aux_sym_9833.Cone.integralZmodPrimeDef p n (aux_decl_839 fun j => cls j (τ j)) (zmodNnrealSumDef_3 A fun j => cls j (τ j))
            (zmodNnrealSumDef_3 C fun j => cls j (τ j)) else 0) ≤
      (1 / 2) * n * Real.log p * (t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2) := by
  have h_step_28851 : MeasurableSet (aux_decl_165 p) := (show MeasurableSet (aux_decl_165 p) from measurableSet_Ioo)
  have hfin : IsFiniteMeasure (measureEnnrealDef p) := aux_lem_18775
  set K := t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 with hK
  set F : ℕ → (ι → OnePoint (ZMod p)) → ℝ → ℝ := fun m x μ =>
    (aux_sym_9833.Cone.zmodNnrealFinsetDef_25 (aux_decl_839 x) (zmodNnrealSumDef_3 A x - zmodNnrealSumDef_3 C x) m μ : ℝ) ^ 2 -
      (aux_sym_9833.Cone.zmodNnrealFinsetDef_13 (aux_decl_839 x) (zmodNnrealSumDef_3 A x - zmodNnrealSumDef_3 C x) m μ : ℝ) ^ 2 with h_step_29193
  have h_step_34580 : ∀ x, aux_sym_9833.Cone.integralZmodPrimeDef p n (aux_decl_839 x) (zmodNnrealSumDef_3 A x) (zmodNnrealSumDef_3 C x) =
      (1 / 2) * ∑ m ∈ Finset.range n, ∫ μ in aux_decl_165 p, F m x μ ∂measureEnnrealDef p := fun x => rfl
  have hsub : ∀ x : ι → OnePoint (ZMod p), Function.Injective x → ∀ m μ, ∀ v ∈ aux_decl_839 x,
      (zmodNnrealSumDef_3 A x - zmodNnrealSumDef_3 C x) v m μ = ∑ i, if x i = v then (A i m μ - C i m μ) else 0 := by
    intro x hx m μ v aux_sym_6589
    obtain ⟨i0, -, rfl⟩ := Finset.mem_image.mp aux_sym_6589
    have aux_sym_3753 : ∀ f : ι → ℝ≥0, (∑ i, if x i = x i0 then f i else 0) = f i0 := fun f => by
      rw [Finset.sum_eq_single i0 (fun b _ hb => by simp [hx.ne hb]) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    simp only [Pi.sub_apply, zmodNnrealSumDef_3]
    rw [aux_sym_3753 (fun i => A i m μ), aux_sym_3753 (fun i => C i m μ), aux_sym_3753 (fun i => A i m μ - C i m μ)]
  have hgs : ∀ x : ι → OnePoint (ZMod p), Function.Injective x → ∀ m μ,
      aux_sym_9833.Cone.zmodNnrealFinsetDef_25 (aux_decl_839 x) (zmodNnrealSumDef_3 A x - zmodNnrealSumDef_3 C x) m μ =
        aux_sym_9833.Cone.zmodNnrealFinsetDef_25 (aux_decl_839 x) (fun v _ _ => ∑ i, if x i = v then (A i m μ - C i m μ) else 0) 0 μ := by
    intro x hx m μ
    unfold aux_sym_9833.Cone.zmodNnrealFinsetDef_25
    congr 1
    exact eq_of_zmod_nnreal_lem_93 fun v aux_sym_6589 => by simp only [hsub x hx m μ v aux_sym_6589]
  have hgi : ∀ x : ι → OnePoint (ZMod p), Function.Injective x → ∀ m μ,
      aux_sym_9833.Cone.zmodNnrealFinsetDef_13 (aux_decl_839 x) (zmodNnrealSumDef_3 A x - zmodNnrealSumDef_3 C x) m μ =
        aux_sym_9833.Cone.zmodNnrealFinsetDef_13 (aux_decl_839 x) (fun v _ _ => ∑ i, if x i = v then (A i m μ - C i m μ) else 0) 0 μ := by
    intro x hx m μ
    unfold aux_sym_9833.Cone.zmodNnrealFinsetDef_13
    congr 2
    exact Finset.sum_congr rfl fun v aux_sym_6589 => by rw [hsub x hx m μ v aux_sym_6589]
  have h_step_46817 : ∀ (x : ι → OnePoint (ZMod p)) (m : ℕ) (v : OnePoint (ZMod p)), Measurable ((zmodNnrealSumDef_3 A x - zmodNnrealSumDef_3 C x) v m) := by
    intro x m v
    have hP : ∀ B : ι → ℕ → ℝ → ℝ≥0, (∀ i m, Measurable (B i m)) → Measurable (zmodNnrealSumDef_3 B x v m) := by
      intro B hB
      unfold zmodNnrealSumDef_3
      exact Finset.measurable_sum _ fun i _ => by by_cases h : x i = v <;> simp [h, hB i m]
    exact (hP A hA).sub (hP C hC)
  have h_step_46652 : ∀ (m : ℕ) (x : ι → OnePoint (ZMod p)), Function.Injective x → Integrable (F m x) ((measureEnnrealDef p).restrict (aux_decl_165 p)) := by
    intro m x hx
    refine (integrable_const (l ^ 2)).mono' ?_ ?_
    · exact (((measurable_of_zmod_nnreal_lem_3 _ _ m (h_step_46817 x m)).coe_nnreal_real.pow_const 2).sub
        ((measurable_lem_50 _ _ m (h_step_46817 x m)).coe_nnreal_real.pow_const 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem h_step_28851] with μ hμ
      have hμ0 : 0 < μ := by linarith [(h_step_41930 μ hμ).1]
      have h_step_5761 : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ0.le
      simp only [h_step_29193]
      rw [hgs x hx m μ, hgi x hx m μ, sum_eq_of_zmod_nnreal_lem_12 (fun i => A i m μ - C i m μ) hμ0 x, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (sq_nonneg _) (aux_sym_9086 _ _))]
      calc
        _ ≤ μ ^ 2 * (∑ i, (((A i m μ - C i m μ) / μ.toNNReal : ℝ≥0) : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_of_zmod_nnreal_lem_4 _ x) (sq_nonneg _)
        _ = (∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ)) ^ 2 := by
          simp only [NNReal.coe_div, h_step_5761, ← Finset.sum_div]
          field_simp
        _ ≤ l ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _) (hl m μ hμ) 2
  have hInt : ∀ m (τ : ∀ j, T j), Integrable (fun μ => (∏ j, (π j (τ j) : ℝ)) *
      (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0))
      ((measureEnnrealDef p).restrict (aux_decl_165 p)) := by
    intro m τ
    by_cases hinj : Function.Injective (fun j => cls j (τ j))
    · simp only [hinj, if_true]
      exact (h_step_46652 m _ hinj).const_mul _
    · simp only [hinj, if_false, mul_zero]
      exact integrable_zero _ _ _
  have aux_sym_6716 : ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then
          aux_sym_9833.Cone.integralZmodPrimeDef p n (aux_decl_839 fun j => cls j (τ j)) (zmodNnrealSumDef_3 A fun j => cls j (τ j))
            (zmodNnrealSumDef_3 C fun j => cls j (τ j)) else 0) =
      (1 / 2) * ∑ m ∈ Finset.range n, ∫ μ in aux_decl_165 p, (∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0)) ∂measureEnnrealDef p := by
    have e1 : ∀ m ∈ Finset.range n, (∫ μ in aux_decl_165 p, (∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0)) ∂measureEnnrealDef p) =
        ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * (if Function.Injective (fun j => cls j (τ j)) then
          (∫ μ in aux_decl_165 p, F m (fun j => cls j (τ j)) μ ∂measureEnnrealDef p) else 0) := by
      intro m _
      rw [integral_finset_sum _ fun τ _ => hInt m τ]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [integral_const_mul]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [h_step_34580]
    split_ifs
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    · simp
  have hK0 : 0 ≤ K := by positivity
  have h_step_42243 : (measureEnnrealDef p).real (aux_decl_165 p) ≤ Real.log p :=
    (measureReal_mono (Set.subset_univ _)).trans_eq log_eq_lem_102
  rw [aux_sym_6716]
  calc
    _ ≤ (1 / 2) * ∑ m ∈ Finset.range n, (∫ _ in aux_decl_165 p, K ∂measureEnnrealDef p) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by norm_num)
      refine integral_mono_ae (integrable_finset_sum _ fun τ _ => hInt m τ) (integrable_const K) ?_
      filter_upwards [ae_restrict_mem h_step_28851] with μ hμ
      obtain ⟨h1, h2⟩ := h_step_41930 μ hμ
      refine le_of_eq_of_le ?_ (card_sum_le_of_nnreal_lem_6 cls π hπ h_step_22640 hρ (fun i => A i m μ - C i m μ) h1 h2
        (fun i => hd i m μ hμ) (hl m μ hμ) aux_sym_2101)
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs with hinj
      · simp only [h_step_29193]
        rw [hgs _ hinj, hgi _ hinj]
      · rfl
    _ = (1 / 2) * n * ((measureEnnrealDef p).real (aux_decl_165 p) * K) := by
      simp only [setIntegral_const, smul_eq_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ (1 / 2) * n * (Real.log p * K) := by gcongr
    _ = _ := by ring

end aux_sym_9833.AuxNs257
