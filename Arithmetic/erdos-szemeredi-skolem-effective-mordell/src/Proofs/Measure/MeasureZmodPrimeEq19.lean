module

public import Proofs.Measure.MeasureZmodPrime28
import Proofs.Measure.MeasureZmodPrime26
import Proofs.Measure.MeasureZmodPrimeLe
import Proofs.Measure.MeasureIntegrableIntegralLe8

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
open aux_sym_10033
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}
open AuxNs112 AuxNs5423
variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1) (X : AuxNs112 a)
include hM
theorem aux_eq_lem_10906 {ε : ℝ} (hε : 0 < ε) : ∃ j₀ h_step_8403, ∀ j ≥ j₀, ∀ ϱ ≥ h_step_8403, ∀ θ ∈ Set.Ico (0 : ℝ) 1,
    ∃ Φ : AuxNs473 X ε, Φ.H = X.aux_sym_9834 j θ ϱ ∧ (∀ Z, Φ.AuxNs11 0 Z) ∧ (∀ Y, Φ.aux_sym_384 ε Y) ∧ Φ.AuxNs99 0 := by
  have hS := aux_sym_6881 X.auxDef_10489
  obtain ⟨η, h_step_52266, h_step_5053, hη⟩ := ((aux_le_lem_4237 (E := fun η => 4 * (p + 1) * η * aux_sym_2804 X.auxDef_10489)
    (by fun_prop) (by simp) hε).and ((aux_le_lem_4237 (E := fun η =>
      (p + 1) * (2 * η * aux_sym_2804 X.auxDef_10489) + p * (2 * η * aux_sym_2804 (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * aux_sym_2804 X.auxDef_10489 + p * aux_sym_2804 (X.f 0)) + ((2 * p + 1) * η) ^ 2)
    (by fun_prop) (by simp) hε).and self_mem_nhdsWithin)).exists
  have hη : 0 < η := hη
  have h_step_54166 : 2 * η * aux_sym_2804 X.auxDef_10489 ≤ ε := by nlinarith [mul_nonneg hη.le hS, Nat.cast_nonneg (α := ℝ) p]
  have aux_sym_5647 : Tendsto (fun j : ℕ => 2 / (p : ℝ) ^ j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop 2
  obtain ⟨j₀, aux_sym_1391⟩ := eventually_atTop.1 (aux_sym_5647.eventually (eventually_le_nhds (half_pos hη)))
  obtain ⟨h_step_8403, h_step_54613⟩ :=
    eventually_atTop.1 ((aux_sym_6440.tendsto_nhds_lem_263 (X.f 0)).eventually (eventually_le_nhds (half_pos hη)))
  refine ⟨j₀, h_step_8403, fun j hj ϱ h_step_2350 θ hθ => ?_⟩
  have aux_sym_3124 := dist_lem_20 hM X j hθ ϱ
  have le : dist (X.f 0) ((X.f 0).aux_decl_133 ϱ) + 2 / p ^ j ≤ η := by linarith [aux_sym_1391 j hj, h_step_54613 ϱ h_step_2350]
  have h : AuxNs3805 X j (auxDef_3599 p X.aux_sym_2786 j θ ϱ) η := ⟨aux_sym_3124.inv, aux_sym_3124.aux_sym_10934, aux_sym_3124.aux_sym_3679.trans le, aux_sym_3124.aux_sym_827.trans le⟩
  refine ⟨{ H := aux_decl_476 X j (auxDef_3599 p X.aux_sym_2786 j θ ϱ)
            fld_2958 := fun g _ => h.aux_eq_lem_1082 g
            aux_sym_6056 := fun _ v hr => eq_of_zmod_lem_298 X j _ hr v
            tail := fun A => by rw [dist_of_nnreal_lem_3]; linarith
            norm := by rw [aux_eq_lem_14719, sub_self, abs_zero]; exact hε.le
            mean := by rw [aux_eq_zero_lem_1830, abs_zero]; exact hε.le
            aux_sym_4773 := fun i hi => (h.aux_sym_4773 i hi).trans h_step_54166
            fld_227 := h.aux_le_lem_5825.trans h_step_54166
            aux_sym_3472 := h.aux_sym_3472.trans (add_le_add le_rfl h_step_5053) }, rfl, fun Z aux_sym_5944 => ?_, fun Y hY => ?_,
    fun N φ hφ n n' hn hk => ?_⟩
  · simpa using h.aux_sym_233 aux_sym_5944
  · refine (h.aux_sym_353 hY).trans (add_le_add le_rfl (h_step_52266.trans ?_))
    exact le_mul_of_one_le_right hε.le (one_le_pow₀ (le_add_of_nonneg_right (aux_sym_6881 _)))
  · simpa using sum_le_lem_460 X j θ ϱ φ (hφ Unit) hn hk
theorem nnreal_lem_51 (j θ ϱ) : X.aux_sym_9834 j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V' =
    (zmodFinsetDef_13 X.aux_sym_9018).auxDef_6872 j (0 : K) (auxDef_3599 p X.aux_sym_2786 j θ ϱ) := by
  have keep := of_nnreal_lem_454 j (0 : K) X.aux_lem_27520 (fun s => (X.aux_sym_9629.aux_lem_11901 s).1)
    (aux_lem_16353 (p := p) X.aux_sym_2786 j θ ϱ (aux_lem_5773 X)) (aux_lem_16353 X.aux_sym_2786 j θ ϱ (aux_lem_3663 X)) (1 / 2)
  simp only [(X.nnreal_eq_lem_35 _).1, mul_one_div] at keep
  rw [aux_sym_9834, aux_eq_lem_748, keep]
theorem nnreal_lem_13 (h : aux_sym_6440.aux_sym_9799 (X.h 1) (X.f 1)) (j θ ϱ) :
    a.aux_sym_4638 (primeDef_163 p 0 1) (X.aux_decl_343.aux_sym_9834 j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.aux_decl_343.V') =
      (zmodFinsetDef_13 X.aux_sym_9018).auxDef_6872 j (0 : K) (auxDef_3599 p h j θ ϱ) := by
  obtain ⟨γ, h₁, h₂⟩ := zmod_eq_lem_208 (p := p) (neg_ne_zero.2 one_ne_zero)
  have aux_sym_2786 := (aux_lem_8935 (a.hom (primeDef_163 p 0 1)) (a.aux_sym_6360 _ Unit)).2 X.aux_decl_343.aux_sym_2786
  have cells := aux_eq_lem_1752 (p := p) X.aux_decl_343.aux_sym_2786 j θ ϱ _ _ aux_sym_2786
  have hf : a.aux_sym_4638 (primeDef_163 p 0 1) (X.aux_decl_343.f 0) = X.h 1 := by rw [aux_eq_lem_2885, aux_eq_lem_9467, Equiv.swap_apply_left]
  have hh : a.aux_sym_4638 (primeDef_163 p 0 1) (X.aux_decl_343.h 0) = X.f 1 := by rw [aux_eq_lem_13608, aux_eq_lem_7911, Equiv.swap_apply_left]
  rw [aux_eq_lem_11005 (p := p) aux_sym_2786 h hf hh] at cells
  have aux_sym_10363 : (fun s => aux_sym_3844.aux_decl_926 (a.hom (primeDef_163 p 0 1)) (a.aux_sym_6360 _ Unit) (X.aux_decl_343.aux_sym_9018 s)) = fun s => X.aux_sym_9018 (γ • s) :=
    funext (eq_of_zmod_lem_38 X h₁ h₂)
  rw [nnreal_lem_51 hM, AuxStruct247.aux_sym_4638, aux_lem_27447 _ _ _ _ _ _ _ cells.1 cells.2, aux_sym_10363, ← aux_sym_3539 (p := p), eq_of_zmod_lem_49,
    h₂, mul_zero]
theorem AuxNs473.aux_lem_28127 {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ (Φ : AuxNs473 X η) (c : aux_sym_10033.AuxNs66 M),
    (∀ g, a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) c.z = c.z ∧ a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) c.z' = c.z') →
    (∀ i ≤ 1, aux_sym_6440.AuxNs5301 c.z c.z' (X.f i) ∧ aux_sym_6440.AuxNs5301 c.z c.z' (X.h i)) →
    ∃ Φ' : AuxNs473 X ε, (∀ v, Φ'.H v = c.aux_sym_10573.aux_sym_4638 (Φ.H v)) ∧ ∀ δ, Φ.AuxNs99 δ → Φ'.AuxNs99 δ := by
  obtain ⟨η, h_step_52266, h_step_5053, hη⟩ := ((aux_le_lem_4237 (E := fun η => 3 * η) (by fun_prop) (by simp) hε).and
    ((aux_le_lem_4237 (E := fun η => η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (aux_sym_2804 X.auxDef_10489 + η + aux_sym_2804 (X.f 0))))
      (by fun_prop) (by simp) hε).and self_mem_nhdsWithin)).exists
  have hη : 0 < η := hη
  have le : η ≤ ε := by linarith
  refine ⟨η, hη, fun Φ c inv aux_sym_10934 => ?_⟩
  have h : AuxNs95 X c := ⟨inv, aux_sym_10934⟩
  have tail (A : ℝ≥0) : dist (c.aux_sym_10573.aux_sym_4638 Φ.H₀) ((c.aux_sym_10573.aux_sym_4638 Φ.H₀).aux_decl_133 A) = dist Φ.H₀ (Φ.H₀.aux_decl_133 A) := by
    rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, aux_sym_6440.integral_dist_eq_of_nnreal_lem, aux_sym_6440.integral_dist_eq_of_nnreal_lem, aux_eq_lem_8936]
  refine ⟨{ H := fun v => c.aux_sym_10573.aux_sym_4638 (Φ.H v)
            fld_2958 := fun g v aux_sym_6589 => by rw [h.aux_eq_lem_3265, Φ.fld_2958 g v aux_sym_6589]
            aux_sym_6056 := fun r v hr => by rw [Φ.aux_sym_6056 r v hr]
            tail := fun A => (tail A).trans_le ((Φ.tail A).trans (add_le_add le_rfl le))
            norm := by rw [aux_eq_lem_5348]; exact Φ.norm.trans le
            mean := by rw [aux_eq_lem_5575]; exact Φ.mean.trans le
            aux_sym_4773 := fun i hi => (h.aux_sym_4773 Φ i hi).trans le
            fld_227 := (h.aux_le_lem_5825 Φ).trans h_step_52266
            aux_sym_3472 := (h.aux_sym_3472 Φ hM).trans (add_le_add le_rfl h_step_5053) }, fun _ => rfl,
    fun δ aux_sym_940 N φ hφ n n' hn hk => ?_⟩
  exact (aux_sym_940 N φ hφ n n' hn hk).trans (aux_le_lem_7310 c φ (hφ Unit) hn hk _)

end aux_sym_4249.aux_sym_1256
