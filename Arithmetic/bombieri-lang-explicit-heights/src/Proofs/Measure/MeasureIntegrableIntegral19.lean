module

public import Proofs.Measure.MeasureIntegrableIntegralLe26
public import Proofs.Measure.MeasurableMeasureIntegrable26

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs6010
universe u
open aux_sym_10020 aux_sym_6440

section One
variable {L : Type*} [aux_sym_7861 L]

theorem integrable_norm_lem_3 (x : aux_sym_6440 L) : Integrable (fun a : ℝ => ‖a‖ ^ 2) x.aux_decl_3 := by
  simpa only [Real.norm_eq_abs, sq_abs] using (aux_lem_10232 x).integrable_sq

theorem integral_dist_eq_of_nnreal_lem_4 (A : ℝ≥0) (x : aux_sym_6440 L) : dist x (x.aux_decl_133 A) ^ 2 = ∫ a, aux_sym_3986 A a ∂x.aux_decl_3 := integral_dist_eq_of_nnreal_lem A x

theorem aux_eq_lem_1199 {φ : ℝ → ℝ} (h : AuxNs1460 φ) (x : aux_sym_6440 L) : (comp φ h x).aux_decl_3 = x.aux_decl_3.map φ := by
  have hm := h.mono.measurable
  rw [aux_decl_3, aux_eq_lem_11156, ← aux_eq_lem_11641 x x, Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map hm measurable_fst]
  rfl

theorem dist_le_of_nnreal_lem_58 {φ : ℝ → ℝ} (h : AuxNs1460 φ) {K : ℝ≥0} (hK : ∀ a, |φ a| ≤ K * (1 + |a|)) (A : ℝ≥0)
    (x : aux_sym_6440 L) : dist (comp φ h x) ((comp φ h x).aux_decl_133 (K * (1 + A))) ≤ K * dist x (x.aux_decl_133 A) := by
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [mul_pow, integral_dist_eq_of_nnreal_lem_4, integral_dist_eq_of_nnreal_lem_4, aux_eq_lem_1199,
    integral_map h.mono.measurable.aemeasurable (continuous_lem_165 _).aestronglyMeasurable, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun a => sq_nonneg _)
    ((integrable_of_measure_norm_lem (integrable_norm_lem_3 x) A).const_mul _) (ae_of_all _ fun a => ?_)
  simp only [aux_sym_3986, ← mul_pow, Real.norm_eq_abs]
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
  have := mul_le_mul_of_nonneg_left (le_max_left (|a| - A) 0) K.coe_nonneg
  push_cast
  linarith [hK a]

theorem aux_lem_25573 {x : aux_sym_6440 L} {R : ℝ} (h₁ : const (-R) ≤ x) (h₂ : x ≤ const R) : AuxNs381 x R :=
  aux_iff_lem_219.2 ⟨h₁, h₂⟩

theorem aux_lem_31970 {x y : aux_sym_6440 L} {R R' : ℝ} (hx : AuxNs381 x R) (hy : AuxNs381 y R') : AuxNs381 (x ⊞₂ y) (R + R') := by
  have sum : ∀ c d : ℝ, (const c : aux_sym_6440 L) ⊞₂ const d = const (c + d) := fun c d => by
    rw [aux_eq_lem_10516, ← aux_eq_lem_13215, aux_eq_lem_752, aux_eq_lem_13215]
  refine aux_lem_25573 ?_ ?_
  · rw [neg_add, ← sum]; exact aux_lem_19508 (aux_iff_lem_219.1 hx).1 (aux_iff_lem_219.1 hy).1
  · rw [← sum]; exact aux_lem_19508 (aux_iff_lem_219.1 hx).2 (aux_iff_lem_219.1 hy).2

end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, aux_sym_7861 (L i)] {x y : ∀ i, aux_sym_6440 (L i)}

def AuxNs2532 (𝒰 : Ultrafilter I) (x : ∀ i, aux_sym_6440 (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).aux_decl_133 A) ≤ ε

namespace AuxNs2532

theorem aux_lem_33218 {R : ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), AuxNs381 (x i) R) : AuxNs2532 𝒰 x :=
  fun _ hε => ⟨R.toNNReal, h.mono fun _ hi => by
    rw [(hi.mono (Real.le_coe_toNNReal R)).aux_eq_lem_10710, dist_self]; exact hε.le⟩

theorem aux_lem_546 (h : ∀ ε > 0, ∃ y, AuxNs2532 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) : AuxNs2532 𝒰 x := by
  intro ε hε
  obtain ⟨y, hy, aux_sym_3679⟩ := h (ε / 4) (by positivity)
  obtain ⟨A, hA⟩ := hy (ε / 4) (by positivity)
  refine ⟨A, (aux_sym_3679.and hA).mono fun i hi => ?_⟩
  linarith [dist_le_of_nnreal_lem_60 (x := x i) (of_nnreal_lem_371 (y i) A), dist_triangle (x i) (y i) ((y i).aux_decl_133 A),
    hi.1, hi.2]

theorem congr (hx : AuxNs2532 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : AuxNs2532 𝒰 y :=
  fun ε hε => (hx ε hε).imp fun _ hA => (hA.and h).mono fun _ hi => hi.2 ▸ hi.1

theorem aux_lem_19640 {L' : I → Type u} [∀ i, aux_sym_7861 (L' i)] {x' : ∀ i, aux_sym_6440 (L' i)} (hx : AuxNs2532 𝒰 x)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).aux_decl_3 = (x i).aux_decl_3) : AuxNs2532 𝒰 x' := fun ε hε =>
  (hx ε hε).imp fun A hA => (hA.and h).mono fun i hi => le_trans (le_of_eq <|
    (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [integral_dist_eq_of_nnreal_lem, integral_dist_eq_of_nnreal_lem, hi.2])) hi.1

theorem of_measure_eventually_lem {μ : Measure ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), (x i).aux_decl_3 = μ) : AuxNs2532 𝒰 x := by
  obtain ⟨j, hj⟩ := h.exists
  intro ε hε
  obtain ⟨A, hA⟩ := (Metric.tendsto_nhds.1 (tendsto_nhds_lem_256 (x j)) ε hε).exists
  refine ⟨A, h.mono fun i hi => le_trans (le_of_eq ?_) (dist_comm (x j) _ ▸ hA).le⟩
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [integral_dist_eq_of_nnreal_lem, integral_dist_eq_of_nnreal_lem, hi, hj])

theorem aux_lem_6477 {ι : Type*} (s : Finset ι) {z : ι → ∀ i, aux_sym_6440 (L i)} (h : ∀ k ∈ s, AuxNs2532 𝒰 (z k)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ k ∈ s, dist (z k i) ((z k i).aux_decl_133 A) ≤ ε := by
  choose! A hA using fun k hk => h k hk (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun k hk => (hA k hk).mono fun i hi => ?_⟩
  linarith [dist_le_of_nnreal_lem_30 (z k i) (Finset.le_sup (f := A) hk)]

theorem aux_sym_352 (hx : AuxNs2532 𝒰 x) (hy : AuxNs2532 𝒰 y) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I),
    dist (x i) ((x i).aux_decl_133 A) ≤ ε ∧ dist (y i) ((y i).aux_decl_133 A) ≤ ε := by
  obtain ⟨A, hA⟩ := aux_lem_6477 Finset.univ (z := fun b : Bool => if b then x else y)
    (fun b _ => by cases b; exacts [hy, hx]) hε
  exact ⟨A, hA.mono fun i hi => ⟨hi true (Finset.mem_univ _), hi false (Finset.mem_univ _)⟩⟩

theorem comp (hx : AuxNs2532 𝒰 x) {φ : ℝ → ℝ} (h : AuxNs1460 φ) : AuxNs2532 𝒰 fun i => (x i).comp φ h := by
  obtain ⟨C, hC⟩ := h.aux_sym_1741
  have hK : ∀ a, |φ a| ≤ C.toNNReal * (1 + |a|) := fun a =>
    (hC a).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (by positivity))
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (C.toNNReal + 1)) (by positivity)
  refine ⟨_, hA.mono fun i hi => (dist_le_of_nnreal_lem_58 h hK A (x i)).trans ?_⟩
  rw [le_div_iff₀ (by positivity)] at hi
  nlinarith [dist_nonneg (x := x i) (y := (x i).aux_decl_133 A)]

theorem box (hx : AuxNs2532 𝒰 x) (hy : AuxNs2532 𝒰 y) : AuxNs2532 𝒰 fun i => x i ⊞₂ y i := by
  refine aux_lem_546 fun ε hε => ?_
  obtain ⟨A, hA⟩ := hx.aux_sym_352 hy (half_pos hε)
  refine ⟨fun i => (x i).aux_decl_133 A ⊞₂ (y i).aux_decl_133 A, aux_lem_33218 (.of_forall fun i =>
    aux_lem_31970 (of_nnreal_lem_371 _ A) (of_nnreal_lem_371 _ A)), hA.mono fun i hi => (dist_lem_19 _ _ _ _).trans ?_⟩
  linarith [hi.1, hi.2]

end AuxNs2532
end aux_sym_4249.AuxNs6010
