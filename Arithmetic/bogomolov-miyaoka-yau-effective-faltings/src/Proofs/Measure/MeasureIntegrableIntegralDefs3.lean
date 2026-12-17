module

public import Proofs.Convex.ConvexMeasureIntegrableLe2
import Proofs.Convex.ConvexMeasurableMeasureEq

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace aux_sym_4249
namespace AuxNs423
open AuxStruct315 AuxNs3889
variable {L : Type*} [Lattice L] [AuxNs3889 L]

structure AuxNs3158 (F G : AuxNs423 L) (μ : Measure ℝ) : Prop where
  mass : μ univ = ENNReal.ofReal (rank L)
  integrable : Integrable (fun a => a) μ
  mean : ∫ a, a ∂μ = F.aux_sym_10069 - G.aux_sym_10069
  aux_sym_9886 : ∀ r, aux_sym_3447 F G r = ∫ a, max (a - r) 0 ∂μ

theorem aux_exists_lem_209 (F G : AuxNs423 L) : ∃ μ, AuxNs3158 F G μ := by
  obtain ⟨μ, mass, int, mean, eq⟩ :=
    AuxNs3710.measure_eq_lem_13 (convex_lem_18 F G) (tendsto_nhds_lem_232 F G) (tendsto_nhds_lem_303 F G)
  exact ⟨μ, mass, int, mean, fun r => (eq r).symm⟩

namespace AuxNs3158
variable {F G : AuxNs423 L} {μ : Measure ℝ} (h : AuxNs3158 F G μ)
include h

theorem aux_lem_596 : IsFiniteMeasure μ := ⟨h.mass ▸ ENNReal.ofReal_lt_top⟩

theorem aux_eq_lem_9729 : μ.real univ = rank L := by rw [Measure.real, h.mass, ENNReal.toReal_ofReal aux_le_lem_7854]

theorem integral_eq_lem_24 (r : ℝ) : aux_sym_3447 G F r = ∫ a, max (-a - r) 0 ∂μ := by
  have := h.aux_lem_596
  have e : (fun a : ℝ => max (-a - r) 0) = fun a => max (a - -r) 0 - (a + r) := funext fun a => by
    rw [← max_sub_sub_right, max_comm]
    congr 1 <;> ring
  have lin : Integrable (fun a => a + r) μ := h.integrable.add (integrable_const r)
  rw [e, integral_sub (AuxNs3710.integrable_lem_31 h.integrable _) lin, ← h.aux_sym_9886,
    integral_add h.integrable (integrable_const r), integral_const, h.mean, h.aux_eq_lem_9729, aux_eq_lem_8425, smul_eq_mul]
  ring

theorem integrable_integral_eq_lem_11 (s : ℝ) :
    Integrable (fun a => (a + s) ^ 2) μ ∧ aux_sym_6416 (F.shift s) G ^ 2 = ∫ a, (a + s) ^ 2 ∂μ := by
  have := h.aux_lem_596
  have e₁ : ∀ r, aux_sym_3447 (F.shift s) G r = ∫ a, max (a + s - r) 0 ∂μ := fun r => by
    have : aux_sym_3447 (F.shift s) G r = aux_sym_3447 F G (r - s) := by
      rw [aux_sym_3447, aux_sym_3447, ← aux_eq_lem_7064 s F.pt, ← shift_add, add_sub_cancel, aux_eq_lem_8339]
    simp only [this, h.aux_sym_9886, sub_sub_eq_add_sub]
  have e₂ : ∀ r, aux_sym_3447 G (F.shift s) r = ∫ a, max (-(a + s) - r) 0 ∂μ := fun r => by
    have : aux_sym_3447 G (F.shift s) r = aux_sym_3447 G F (s + r) := by rw [aux_sym_3447, aux_sym_3447, aux_eq_lem_8339, ← shift_add, add_comm]
    simp only [this, h.integral_eq_lem_24, neg_add', sub_sub]
  have key := AuxNs3710.integral_lem_18 (X := fun a => a + s) (by fun_prop) (h.integrable.add (integrable_const s))
  simp only [← e₁, ← e₂] at key
  rw [integral_eq_lem_103]
  exact (key ((integrable_lem_74 _ _).add (integrable_lem_74 _ _))).imp_right .symm

theorem integrable_lem_2 : Integrable (fun a => a ^ 2) μ := by simpa only [add_zero] using (h.integrable_integral_eq_lem_11 0).1

theorem integral_eq_lem_103 : aux_sym_6416 F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  have zero : F.shift 0 = F := AuxNs423.ext (aux_lem_18303 _)
  simpa only [add_zero, zero] using (h.integrable_integral_eq_lem_11 0).2

end AuxNs3158

theorem aux_eq_lem_7680 (s : ℝ) (F G : AuxNs423 L) :
    aux_sym_6416 (F.shift s) G ^ 2 = aux_sym_6416 F G ^ 2 + 2 * s * (F.aux_sym_10069 - G.aux_sym_10069) + s ^ 2 * rank L := by
  obtain ⟨μ, h⟩ := aux_exists_lem_209 F G
  have := h.aux_lem_596
  have e : (fun a : ℝ => (a + s) ^ 2) = fun a => a ^ 2 + 2 * s * a + s ^ 2 := funext fun a => by ring
  have lin := h.integrable.const_mul (2 * s)
  have aux_sym_1413 : Integrable (fun a => a ^ 2 + 2 * s * a) μ := h.integrable_lem_2.add lin
  rw [(h.integrable_integral_eq_lem_11 s).2, e, integral_add aux_sym_1413 (integrable_const _), integral_add h.integrable_lem_2 lin,
    integral_const_mul, integral_const, h.mean, h.aux_eq_lem_9729, h.integral_eq_lem_103, smul_eq_mul, mul_comm (rank L)]

theorem aux_le_lem_2842 (F G : AuxNs423 L) : aux_decl_247 F.pt G.pt ≤ √(rank L) * aux_sym_6416 F G := by
  obtain ⟨μ, h⟩ := aux_exists_lem_209 F G
  have := h.aux_lem_596
  have e : aux_decl_247 F.pt G.pt = ∫ a, |a| ∂μ := by
    have : aux_decl_247 F.pt G.pt = aux_sym_3447 F G 0 + aux_sym_3447 G F 0 := by simp only [aux_sym_3447, aux_lem_18303, aux_eq_lem_3486]
    rw [this, h.aux_sym_9886, h.integral_eq_lem_24, ← integral_add (AuxNs3710.integrable_lem_31 h.integrable 0)
      (AuxNs3710.integrable_lem_31 (X := fun a => -a) h.integrable.neg 0)]
    simp only [sub_zero, max_zero_add_max_neg_zero_eq_abs_self]
  have cs := AuxNs3710.integral_le_of_integrable_lem h.integrable h.integrable_lem_2
  rwa [← e, h.aux_eq_lem_9729, ← h.integral_eq_lem_103, Real.sqrt_sq (aux_sym_8853 F G)] at cs

theorem aux_le_lem_9514 {F G : AuxNs423 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : aux_sym_3447 F G δ = 0) (h₂ : aux_sym_3447 G F δ = 0) :
    aux_sym_6416 F G ≤ δ * √(rank L) := by
  obtain ⟨μ, h⟩ := aux_exists_lem_209 F G
  have := h.aux_lem_596
  replace h₁ := (integral_eq_zero_iff_of_nonneg (fun a => le_max_right _ _)
    (AuxNs3710.integrable_lem_31 h.integrable δ)).1 ((h.aux_sym_9886 δ).symm.trans h₁)
  replace h₂ := (integral_eq_zero_iff_of_nonneg (fun a => le_max_right _ _)
    (AuxNs3710.integrable_lem_31 (X := fun a => -a) h.integrable.neg δ)).1 ((h.integral_eq_lem_24 δ).symm.trans h₂)
  have bound : ∫ a, a ^ 2 ∂μ ≤ ∫ _, δ ^ 2 ∂μ := by
    refine integral_mono_ae h.integrable_lem_2 (integrable_const _) ?_
    filter_upwards [h₁, h₂] with a up down
    have up : a - δ ≤ 0 := max_eq_right_iff.1 up
    have down : -a - δ ≤ 0 := max_eq_right_iff.1 down
    exact sq_le_sq' (by linarith) (by linarith)
  rw [integral_const, h.aux_eq_lem_9729, ← h.integral_eq_lem_103, smul_eq_mul] at bound
  refine le_of_sq_le_sq ?_ (by positivity)
  rwa [mul_pow, Real.sq_sqrt aux_le_lem_7854, mul_comm]

end AuxNs423
end aux_sym_4249
