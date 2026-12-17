module

public import Proofs.Measure.MeasurableMeasureIntegrable30

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct315
namespace aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}

namespace AuxNs768

theorem le_of_continuous_lem_3 {F G : AuxNs4528 Λ M → AuxNs4528 Λ M → ℝ} (hF : Continuous fun p : AuxNs4528 Λ M × AuxNs4528 Λ M => F p.1 p.2)
    (hG : Continuous fun p : AuxNs4528 Λ M × AuxNs4528 Λ M => G p.1 p.2)
    (h : ∀ f (c c' : AuxStruct209 M), F (c.auxDef_782 Λ f) (c'.auxDef_782 Λ f) ≤ G (c.auxDef_782 Λ f) (c'.auxDef_782 Λ f)) (ξ η : AuxNs4528 Λ M) :
    F ξ η ≤ G ξ η := by
  refine (isClosed_le hF hG).closure_subset (a := (ξ, η)) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, -, c, c', aux_sym_3679, aux_sym_827⟩ := AuxNs4528.aux_lem_32638 ξ η (half_pos hε) 0
  exact ⟨(c.auxDef_782 Λ f, c'.auxDef_782 Λ f), h f c c', (max_le aux_sym_3679 aux_sym_827).trans_lt (half_lt_self hε)⟩

theorem le_of_continuous_lem {F G : AuxNs4528 Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ f (c : AuxStruct209 M), F (c.auxDef_782 Λ f) ≤ G (c.auxDef_782 Λ f)) (ξ : AuxNs4528 Λ M) : F ξ ≤ G ξ :=
  le_of_continuous_lem_3 (F := fun ξ _ => F ξ) (G := fun ξ _ => G ξ) (hF.comp continuous_fst) (hG.comp continuous_fst)
    (fun f c _ => h f c) ξ ξ

variable (ξ η : AuxNs4528 Λ M) (s : OnePoint K) (z z' : M.F)

theorem aux_eq_zero_lem_1836 : AuxNs4528.aux_sym_281 s (0 : M.F) ξ = 0 := by simp [AuxNs4528.aux_sym_281, aux_sym_6440.integralDef_6, aux_sym_8690.aux_lem_6402]

theorem dist_le_lem_65 : AuxNs4528.aux_sym_281 s z ξ - AuxNs4528.aux_sym_281 s z η ≤ aux_sym_2804 z * dist ξ η := by
  have clip : ∀ A : ℝ≥0, AuxNs4528.aux_sym_281 s (z.aux_decl_133 A) ξ - AuxNs4528.aux_sym_281 s (z.aux_decl_133 A) η ≤ dist (z.aux_decl_133 A) 0 * dist ξ η := fun A =>
    le_of_continuous_lem_3 (F := fun ξ η => AuxNs4528.aux_sym_281 s (z.aux_decl_133 A) ξ - AuxNs4528.aux_sym_281 s (z.aux_decl_133 A) η)
      (G := fun ξ η => dist (z.aux_decl_133 A) 0 * dist ξ η)
      (((continuous_of_nnreal_lem s z A).comp continuous_fst).sub ((continuous_of_nnreal_lem s z A).comp continuous_snd))
      (continuous_dist.const_mul _)
      (fun f c c' => by simpa only [aux_eq_zero_lem_1836, sub_zero] using dist_le_lem_237 c c' f s (z.aux_decl_133 A) 0) ξ η
  exact le_of_tendsto_of_tendsto' ((tendsto_nhds_lem_165 ξ s z).sub (tendsto_nhds_lem_165 η s z))
    ((z.tendsto_nhds_lem_256.dist tendsto_const_nhds).mul_const _) clip

@[fun_prop] theorem continuous_lem_132 : Continuous (AuxNs4528.aux_sym_281 s z : AuxNs4528 Λ M → ℝ) :=
  (LipschitzWith.of_le_add_mul' (aux_sym_2804 z) fun ξ η => sub_le_iff_le_add'.1 (dist_le_lem_65 ξ η s z)).continuous

theorem continuous_lem_212 : Continuous fun ξ : AuxNs4528 Λ M => ξ.aux_sym_347 s :=
  (LipschitzWith.mk_one fun ξ η => AuxNs4528.dist_le_lem_139 ξ η s).continuous

end AuxNs768
end aux_sym_10033
end aux_sym_4249
