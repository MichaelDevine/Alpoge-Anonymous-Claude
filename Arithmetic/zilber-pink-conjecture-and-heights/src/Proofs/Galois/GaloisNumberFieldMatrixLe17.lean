module
public import Proofs.Measure.MeasureIntegrableGalois3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field.AuxNs4978.AuxNs1161.AuxNs3653.AuxNs3297
open aux_sym_4249

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem sum_le_lem_130 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) (hS : h.W.AuxNs457 S) :
    (∀ q : aux_sym_360 L, (h.aux_sym_7739 q).aux_sym_358 t S ≠ ∞) ∧ ∀ s : Finset (aux_sym_360 L),
      ∑ q ∈ s, ((h.aux_sym_7739 q).aux_sym_358 t S).toReal * h.logCardDef_9 q ≤ h.A.aux_sym_358 (aux_decl_305 h.ω t) (h.e κ S) / Fintype.card h.D := by
  classical
  have hW : h.A.AuxNs457 (h.e κ S) := h.aux_sym_10175 S hS
  have h_step_37586 : h.A.auxDef_10820 (aux_decl_305 h.ω t) (h.e κ S) ≠ ∞ := h.deg.summable _ _ hW
  have h_step_2547 : ∀ P : Nat.Primes, h.A.matrixEnnrealNnrealDef_2 P (aux_decl_305 h.ω t) (h.e κ S) ≠ ∞ := fun P =>
    aux_sym_279.aux_ne_lem_227 P h_step_37586
  have aux_sym_8036 : ∀ q : aux_sym_360 L, (h.aux_sym_7739 q).aux_sym_358 t S ≠ ∞ := by
    intro q
    have hs := h.aux_sym_10848 q.1.P {q} (by simp) t S
    rw [Finset.sum_singleton] at hs
    exact ne_top_of_le_ne_top (h_step_2547 _) hs
  refine ⟨aux_sym_8036, fun s => ?_⟩
  set T := s.image fun p : aux_sym_360 L => p.1.P with hT
  have hP : ∀ P : Nat.Primes, ∑ q ∈ s with q.1.P = P, ((h.aux_sym_7739 q).aux_sym_358 t S).toReal ≤
      h.A.aux_sym_9836 P (aux_decl_305 h.ω t) (h.e κ S) := by
    intro P
    have hs := h.aux_sym_10848 P (s.filter fun q => q.1.P = P) (fun q hq => (Finset.mem_filter.1 hq).2) t S
    rw [aux_sym_279.eq_of_matrix_lem_838, ← ENNReal.toReal_sum (fun q _ => aux_sym_8036 q)]
    exact ENNReal.toReal_mono (h_step_2547 P) hs
  have aux_sym_5417 : ∀ P : Nat.Primes, 0 ≤ Real.log (P : ℕ) := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have h_step_23817 : ∑ q ∈ s, ((h.aux_sym_7739 q).aux_sym_358 t S).toReal * h.logCardDef_9 q =
      (∑ P ∈ T, Real.log (P : ℕ) * ∑ q ∈ s with q.1.P = P, ((h.aux_sym_7739 q).aux_sym_358 t S).toReal) /
        (Fintype.card h.D : ℝ) := by
    rw [Finset.sum_div]
    conv_lhs => rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : aux_sym_360 L => p.1.P) (t := T)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q hq => ?_
    have h_step_38416 := (Finset.mem_filter.1 hq).2
    simp only [Ext.logCardDef_9, h_step_38416]
    ring
  rw [h_step_23817]
  gcongr
  calc ∑ P ∈ T, Real.log (P : ℕ) * ∑ q ∈ s with q.1.P = P, ((h.aux_sym_7739 q).aux_sym_358 t S).toReal
      ≤ ∑ P ∈ T, Real.log (P : ℕ) * h.A.aux_sym_9836 P (aux_decl_305 h.ω t) (h.e κ S) :=
        Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (hP P) (aux_sym_5417 P)
    _ ≤ ∑' P : Nat.Primes, Real.log (P : ℕ) * h.A.aux_sym_9836 P (aux_decl_305 h.ω t) (h.e κ S) :=
        Summable.sum_le_tsum T (fun P _ => mul_nonneg (aux_sym_5417 P)
          (by rw [aux_sym_279.eq_of_matrix_lem_838]; exact ENNReal.toReal_nonneg)) (aux_sym_279.log_of_matrix_lem h_step_37586)
    _ = h.A.aux_sym_358 (aux_decl_305 h.ω t) (h.e κ S) := rfl

end aux_sym_9833.Field.AuxNs4978.AuxNs1161.AuxNs3653.AuxNs3297
