module

public import Proofs.Measure.MeasureTendstoNhdsLe7
public import Proofs.Measure.MeasurableMeasureIntegrable108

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
  simpa [Real.norm_eq_abs, sq_abs] using (aux_lem_10232 x).integrable_sq

theorem integral_dist_eq_of_nnreal_lem_4 (A : ℝ≥0) (x : aux_sym_6440 L) : dist x (x.aux_decl_133 A) ^ 2 = ∫ a, aux_sym_3986 A a ∂x.aux_decl_3 := by
  simpa [aux_sym_3986, Real.norm_eq_abs] using aux_sym_6440.integral_dist_eq_of_nnreal_lem A x

theorem aux_eq_lem_1199 {φ : ℝ → ℝ} (h : AuxNs1460 φ) (x : aux_sym_6440 L) : (comp φ h x).aux_decl_3 = x.aux_decl_3.map φ := by
  have hφ : Measurable φ := h.mono.measurable
  simp only [aux_sym_6440.aux_decl_3]
  rw [aux_eq_lem_11156 φ φ h h x x, Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map hφ measurable_fst]
  rfl

theorem dist_le_of_nnreal_lem_58 {φ : ℝ → ℝ} (h : AuxNs1460 φ) {K : ℝ≥0} (hK : ∀ a, |φ a| ≤ K * (1 + |a|))
    (A : ℝ≥0) (x : aux_sym_6440 L) :
    dist (comp φ h x) ((comp φ h x).aux_decl_133 (K * (1 + A))) ≤ K * dist x (x.aux_decl_133 A) := by
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, integral_dist_eq_of_nnreal_lem_4, integral_dist_eq_of_nnreal_lem_4, aux_eq_lem_1199, ← integral_const_mul,
    integral_map h.mono.measurable.aemeasurable (continuous_lem_165 _).aestronglyMeasurable]
  refine integral_mono_of_nonneg (ae_of_all _ fun a => by simp only [aux_sym_3986]; positivity)
    ((integrable_of_measure_norm_lem (integrable_norm_lem_3 x) A).const_mul _) (ae_of_all _ fun a => ?_)
  simp only [aux_sym_3986, Real.norm_eq_abs, ← mul_pow]
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
  push_cast
  nlinarith [hK a, mul_le_mul_of_nonneg_left (le_max_left (|a| - A) 0) K.coe_nonneg]

theorem aux_lem_25573 {x : aux_sym_6440 L} {R : ℝ} (h₁ : const (-R) ≤ x) (h₂ : x ≤ const R) : AuxNs381 x R :=
  aux_iff_lem_219.2 ⟨h₁, h₂⟩

theorem aux_lem_31970 {x y : aux_sym_6440 L} {R R' : ℝ} (hx : AuxNs381 x R) (hy : AuxNs381 y R') :
    AuxNs381 (x ⊞₂ y) (R + R') := by
  obtain ⟨hx₁, hx₂⟩ := aux_iff_lem_219.1 hx
  obtain ⟨hy₁, hy₂⟩ := aux_iff_lem_219.1 hy
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · refine top_unique ((le_of_eq ?_).trans (aux_lem_19508 (L := L) hx₁ hy₁ a))
    rw [aux_eq_lem_10516, aux_sym_3903, aux_eq_lem_12571 (by linarith)]
  · refine le_bot_iff.1 ((aux_lem_19508 (L := L) hx₂ hy₂ a).trans (le_of_eq ?_))
    rw [aux_eq_lem_10516, aux_sym_3903, aux_eq_lem_3421 (by linarith)]

end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, aux_sym_7861 (L i)] {x y : ∀ i, aux_sym_6440 (L i)}

def AuxNs2532 (𝒰 : Ultrafilter I) (x : ∀ i, aux_sym_6440 (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).aux_decl_133 A) ≤ ε

namespace AuxNs2532

theorem aux_lem_33218 {R : ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), AuxNs381 (x i) R) : AuxNs2532 𝒰 x := by
  intro ε hε
  refine ⟨R.toNNReal, h.mono fun i hi => ?_⟩
  rw [(hi.mono (Real.le_coe_toNNReal R)).aux_eq_lem_10710, dist_self]
  exact hε.le

theorem aux_lem_546 (h : ∀ ε > 0, ∃ y, AuxNs2532 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) :
    AuxNs2532 𝒰 x := by
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := h (ε / 3) (by positivity)
  obtain ⟨A, hA⟩ := hy (ε / 3) (by positivity)
  refine ⟨A, (hxy.and hA).mono fun i ⟨h₁, h₂⟩ => ?_⟩
  have h₃ : dist ((y i).aux_decl_133 A) ((x i).aux_decl_133 A) ≤ dist (x i) (y i) := by
    simpa [dist_comm] using (of_nnreal_lem_366 (L := L i) A).dist_le_mul (y i) (x i)
  linarith [dist_triangle4 (x i) (y i) ((y i).aux_decl_133 A) ((x i).aux_decl_133 A)]

theorem congr (hx : AuxNs2532 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : AuxNs2532 𝒰 y := by
  intro ε hε
  obtain ⟨A, hA⟩ := hx ε hε
  exact ⟨A, (hA.and h).mono fun i ⟨h₁, h₂⟩ => h₂ ▸ h₁⟩

theorem aux_lem_19640 {L' : I → Type u} [∀ i, aux_sym_7861 (L' i)] {x' : ∀ i, aux_sym_6440 (L' i)} (hx : AuxNs2532 𝒰 x)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).aux_decl_3 = (x i).aux_decl_3) : AuxNs2532 𝒰 x' := by
  intro ε hε
  obtain ⟨A, hA⟩ := hx ε hε
  refine ⟨A, (hA.and h).mono fun i ⟨h₁, h₂⟩ => Eq.trans_le ?_ h₁⟩
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, integral_dist_eq_of_nnreal_lem_4, integral_dist_eq_of_nnreal_lem_4, h₂]

theorem of_measure_eventually_lem {μ : Measure ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), (x i).aux_decl_3 = μ) : AuxNs2532 𝒰 x := by
  obtain ⟨i₀, hi₀⟩ := h.exists
  have hc : AuxNs2532 𝒰 (L := fun _ => L i₀) fun _ => x i₀ := by
    intro ε hε
    obtain ⟨n, hn⟩ := ((tendsto_order.1 (tendsto_nhds_lem_263 (x i₀))).2 ε hε).exists
    exact ⟨n, Eventually.of_forall fun _ => by simpa using hn.le⟩
  exact aux_lem_19640 hc (h.mono fun i hi => hi.trans hi₀.symm)

theorem aux_lem_6477 {ι : Type*} (s : Finset ι) {z : ι → ∀ i, aux_sym_6440 (L i)}
    (h : ∀ k ∈ s, AuxNs2532 𝒰 (z k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ k ∈ s, dist (z k i) ((z k i).aux_decl_133 A) ≤ ε := by
  choose! A hA using fun k hk => h k hk (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun k hk => (hA k hk).mono fun i hi => ?_⟩
  linarith [dist_le_of_nnreal_lem_30 (z k i) (Finset.le_sup (f := A) hk)]

theorem aux_sym_352 (hx : AuxNs2532 𝒰 x) (hy : AuxNs2532 𝒰 y) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I),
    dist (x i) ((x i).aux_decl_133 A) ≤ ε ∧ dist (y i) ((y i).aux_decl_133 A) ≤ ε := by
  obtain ⟨A, hA⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨B, hB⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨max A B, (hA.and hB).mono fun i ⟨h₁, h₂⟩ => ⟨?_, ?_⟩⟩
  · linarith [dist_le_of_nnreal_lem_30 (x i) (le_max_left A B)]
  · linarith [dist_le_of_nnreal_lem_30 (y i) (le_max_right A B)]

theorem comp (hx : AuxNs2532 𝒰 x) {φ : ℝ → ℝ} (h : AuxNs1460 φ) : AuxNs2532 𝒰 fun i => (x i).comp φ h := by
  obtain ⟨C, hC⟩ := h.aux_sym_1741
  set K : ℝ≥0 := C.toNNReal
  have hK : ∀ a, |φ a| ≤ K * (1 + |a|) := fun a =>
    (hC a).trans (by gcongr; exact Real.le_coe_toNNReal C)
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (K + 1)) (by positivity)
  refine ⟨K * (1 + A), hA.mono fun i hi => (dist_le_of_nnreal_lem_58 h hK A (x i)).trans ?_⟩
  have hq : ε / (K + 1) * (K + 1) = ε := div_mul_cancel₀ ε (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hi K.coe_nonneg,
    div_nonneg hε.le (by positivity : (0 : ℝ) ≤ K + 1)]

theorem box (hx : AuxNs2532 𝒰 x) (hy : AuxNs2532 𝒰 y) : AuxNs2532 𝒰 fun i => x i ⊞₂ y i := by
  refine aux_lem_546 fun ε hε => ?_
  obtain ⟨A, hA⟩ := aux_sym_352 hx hy (half_pos hε)
  refine ⟨fun i => (x i).aux_decl_133 A ⊞₂ (y i).aux_decl_133 A,
    aux_lem_33218 (R := A + A) (Eventually.of_forall fun i =>
      aux_lem_31970 (of_nnreal_lem_371 _ _) (of_nnreal_lem_371 _ _)),
    hA.mono fun i ⟨h₁, h₂⟩ => (dist_lem_19 _ _ _ _).trans (by linarith)⟩

end AuxNs2532
end aux_sym_4249.AuxNs6010
