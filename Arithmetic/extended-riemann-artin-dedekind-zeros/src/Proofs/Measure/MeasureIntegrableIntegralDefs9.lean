module

public import Proofs.Convex.ConvexMeasureIntegrableLe3
import Proofs.Convex.ConvexMeasurableMeasureLe3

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
  obtain ⟨μ, hm, hi, he, hl⟩ := AuxNs3710.measure_eq_lem_13 (convex_lem_18 F G) (tendsto_nhds_lem_232 F G)
    (tendsto_nhds_lem_303 F G)
  exact ⟨μ, hm, hi, he, fun r => (hl r).symm⟩

namespace AuxNs3158
variable {F G : AuxNs423 L} {μ : Measure ℝ} (h : AuxNs3158 F G μ)
include h

theorem aux_lem_596 : IsFiniteMeasure μ :=
  ⟨by rw [h.mass]; exact ENNReal.ofReal_lt_top⟩

theorem aux_eq_lem_9729 : μ.real univ = rank L := by
  rw [Measure.real, h.mass, ENNReal.toReal_ofReal AuxNs3889.aux_le_lem_7854]

theorem integral_eq_lem_24 (r : ℝ) : aux_sym_3447 G F r = ∫ a, max (-a - r) 0 ∂μ := by
  have := h.aux_lem_596
  have e : (fun a : ℝ => max (-a - r) 0) = fun a => max (a - -r) 0 - (a + r) := by
    funext a; rw [max_def, max_def]; split_ifs <;> linarith
  rw [e, integral_sub (g := fun a => a + r) (AuxNs3710.integrable_lem_31 h.integrable (-r))
    (h.integrable.add (integrable_const r)), integral_add h.integrable (integrable_const r), h.mean,
    integral_const, smul_eq_mul, h.aux_eq_lem_9729, ← h.aux_sym_9886, aux_eq_lem_8425 F G r]
  ring

theorem integrable_integral_eq_lem_11 (s : ℝ) :
    Integrable (fun a => (a + s) ^ 2) μ ∧ aux_sym_6416 (F.shift s) G ^ 2 = ∫ a, (a + s) ^ 2 ∂μ := by
  have := h.aux_lem_596
  have e (r : ℝ) : aux_sym_3447 (F.shift s) G r + aux_sym_3447 G (F.shift s) r =
      ∫ a, max ((a + s) - r) 0 ∂μ + ∫ a, max (-(a + s) - r) 0 ∂μ := by
    have e1 : aux_sym_3447 (F.shift s) G r = aux_sym_3447 F G (r - s) := by
      simp only [aux_sym_3447, aux_eq_lem_8339]
      rw [← AuxNs3889.aux_eq_lem_7064 s F.pt, ← AuxNs3889.shift_add, add_sub_cancel]
    have e2 : aux_sym_3447 G (F.shift s) r = aux_sym_3447 G F (r + s) := by
      simp only [aux_sym_3447, aux_eq_lem_8339, ← AuxNs3889.shift_add]
    rw [e1, e2, h.aux_sym_9886, h.integral_eq_lem_24]
    congr! 4 <;> ring
  obtain ⟨hi, hq⟩ := AuxNs3710.integral_lem_18 (X := fun a => a + s) (by fun_prop)
    (h.integrable.add (integrable_const s)) (((integrable_lem_74 _ G).add
      (integrable_lem_74 G _)).congr_fun (fun r _ => e r) measurableSet_Ioi)
  exact ⟨hi, by rw [AuxNs423.integral_eq_lem_103, hq]; simp only [e]⟩

theorem integrable_lem_2 : Integrable (fun a => a ^ 2) μ := by
  simpa using (h.integrable_integral_eq_lem_11 0).1

theorem integral_eq_lem_103 : aux_sym_6416 F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  have e : F.shift 0 = F := AuxNs423.ext (by simp [AuxNs3889.aux_lem_18303])
  simpa [e] using (h.integrable_integral_eq_lem_11 0).2

end AuxNs3158

theorem aux_eq_lem_7680 (s : ℝ) (F G : AuxNs423 L) :
    aux_sym_6416 (F.shift s) G ^ 2 = aux_sym_6416 F G ^ 2 + 2 * s * (F.aux_sym_10069 - G.aux_sym_10069) + s ^ 2 * rank L := by
  obtain ⟨μ, h⟩ := aux_exists_lem_209 F G
  have := h.aux_lem_596
  have j : Integrable (fun a : ℝ => 2 * s * a) μ := h.integrable.const_mul (2 * s)
  have e (a : ℝ) : (a + s) ^ 2 = a ^ 2 + 2 * s * a + s ^ 2 := by ring
  simp_rw [(h.integrable_integral_eq_lem_11 s).2, h.integral_eq_lem_103, e]
  rw [integral_add (f := fun a => a ^ 2 + 2 * s * a) (h.integrable_lem_2.add j) (integrable_const _),
    integral_add h.integrable_lem_2 j,
    integral_const_mul, h.mean, integral_const, smul_eq_mul, h.aux_eq_lem_9729]
  ring

theorem aux_le_lem_2842 (F G : AuxNs423 L) : aux_decl_247 F.pt G.pt ≤ √(rank L) * aux_sym_6416 F G := by
  obtain ⟨μ, h⟩ := aux_exists_lem_209 F G
  have := h.aux_lem_596
  have hd : aux_decl_247 F.pt G.pt = aux_sym_3447 F G 0 + aux_sym_3447 G F 0 := by
    simp only [aux_sym_3447, AuxNs3889.aux_lem_18303, aux_decl_247, AuxStruct315.rel]
    rw [inf_comm G.pt]; linarith [AuxStruct315.aux_sym_4634 F.pt G.pt]
  rw [hd, h.aux_sym_9886, h.integral_eq_lem_24, ← integral_add (AuxNs3710.integrable_lem_31 h.integrable 0)
    (AuxNs3710.integrable_lem_31 (X := fun a => -a) h.integrable.neg 0)]
  simp only [sub_zero, max_zero_add_max_neg_zero_eq_abs_self]
  refine (AuxNs3710.integral_le_of_integrable_lem (X := fun a => a) h.integrable h.integrable_lem_2).trans_eq ?_
  rw [h.aux_eq_lem_9729, ← h.integral_eq_lem_103, Real.sqrt_sq (aux_sym_8853 F G)]

theorem aux_le_lem_9514 {F G : AuxNs423 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : aux_sym_3447 F G δ = 0)
    (h₂ : aux_sym_3447 G F δ = 0) :
    aux_sym_6416 F G ≤ δ * √(rank L) := by
  obtain ⟨μ, h⟩ := aux_exists_lem_209 F G
  have := h.aux_lem_596
  have aux_sym_7014 := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _)
    (AuxNs3710.integrable_lem_31 h.integrable δ)).1 ((h.aux_sym_9886 δ).symm.trans h₁)
  have aux_sym_619 := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _)
    (AuxNs3710.integrable_lem_31 (X := fun a => -a) h.integrable.neg δ)).1 ((h.integral_eq_lem_24 δ).symm.trans h₂)
  have hb : ∀ᵐ a ∂μ, a ^ 2 ≤ δ ^ 2 := by
    filter_upwards [aux_sym_7014, aux_sym_619] with a e1 e2
    simp only [Pi.zero_apply, max_eq_right_iff, sub_nonpos] at e1 e2
    nlinarith
  refine (pow_le_pow_iff_left₀ (aux_sym_8853 F G) (mul_nonneg hδ (Real.sqrt_nonneg _))
    two_ne_zero).1 ?_
  rw [h.integral_eq_lem_103, mul_pow, Real.sq_sqrt AuxNs3889.aux_le_lem_7854, ← h.aux_eq_lem_9729]
  exact (integral_mono_ae h.integrable_lem_2 (integrable_const _) hb).trans_eq (by simp [mul_comm])

end AuxNs423
end aux_sym_4249
