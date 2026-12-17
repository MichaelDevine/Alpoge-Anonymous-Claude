module
public import Proofs.Measure.MeasurableMeasureIntegrable113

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
  obtain ⟨f, -, c, c', hc, hc'⟩ := AuxNs4528.aux_lem_32638 ξ η (half_pos hε) 0
  exact ⟨(c.auxDef_782 Λ f, c'.auxDef_782 Λ f), h f c c',
    (Prod.dist_eq ..).trans_lt (max_lt (by linarith) (by linarith))⟩

theorem le_of_continuous_lem {F G : AuxNs4528 Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ f (c : AuxStruct209 M), F (c.auxDef_782 Λ f) ≤ G (c.auxDef_782 Λ f)) (ξ : AuxNs4528 Λ M) : F ξ ≤ G ξ :=
  le_of_continuous_lem_3 (F := fun ξ _ => F ξ) (G := fun ξ _ => G ξ) (hF.comp continuous_fst) (hG.comp continuous_fst)
    (fun f c _ => h f c) ξ ξ

variable (ξ η : AuxNs4528 Λ M) (s : OnePoint K) (z z' : M.F)

theorem aux_eq_zero_lem_1836 : AuxNs4528.aux_sym_281 s (0 : M.F) ξ = 0 := by
  have hc : AuxNs4528.aux_sym_2745 Λ (0 : M.F) = 0 := aux_iff_lem_479.1 (by rw [← AuxNs4528.aux_eq_lem_8989 _ s, AuxNs4528.aux_eq_lem_12057, aux_eq_zero_lem_2150])
  have h0 (x : aux_sym_8690 Λ M) : aux_sym_8690.aux_sym_281 s (0 : M.F) x = 0 := le_antisymm
    (by simpa [aux_eq_zero_lem_235] using aux_le_lem_9146 s 0 x)
    (by simpa [hc, aux_eq_zero_lem_235] using aux_le_lem_4484 s 0 x)
  simp [AuxNs4528.aux_sym_281, aux_sym_6440.integralDef_6, h0]

theorem dist_le_lem_65 : AuxNs4528.aux_sym_281 s z ξ - AuxNs4528.aux_sym_281 s z η ≤ aux_sym_2804 z * dist ξ η := by
  have clip (A : ℝ≥0) : AuxNs4528.aux_sym_281 s (z.aux_decl_133 A) ξ - AuxNs4528.aux_sym_281 s (z.aux_decl_133 A) η ≤ aux_sym_2804 (z.aux_decl_133 A) * dist ξ η := by
    refine le_of_continuous_lem_3 (F := fun ξ η => AuxNs4528.aux_sym_281 s (z.aux_decl_133 A) ξ - AuxNs4528.aux_sym_281 s (z.aux_decl_133 A) η)
      (G := fun ξ η => aux_sym_2804 (z.aux_decl_133 A) * dist ξ η) ?_ (continuous_const.mul continuous_dist)
      (fun f c c' => ?_) ξ η
    · exact ((continuous_of_nnreal_lem s z A).comp continuous_fst).sub
        ((continuous_of_nnreal_lem s z A).comp continuous_snd)
    · have q := dist_le_lem_237 (Λ := Λ) c c' f s (z.aux_decl_133 A) 0
      rwa [aux_eq_zero_lem_1836, aux_eq_zero_lem_1836, sub_zero, sub_zero] at q
  exact le_of_tendsto_of_tendsto' ((tendsto_nhds_lem_165 ξ s z).sub (tendsto_nhds_lem_165 η s z))
    (((aux_sym_6440.tendsto_nhds_lem_256 z).dist tendsto_const_nhds).mul_const _) clip

@[fun_prop] theorem continuous_lem_132 : Continuous (AuxNs4528.aux_sym_281 s z : AuxNs4528 Λ M → ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := (aux_sym_2804 z).toNNReal) fun ξ η => ?_).continuous
  rw [Real.dist_eq, abs_sub_le_iff, Real.coe_toNNReal _ (aux_sym_6881 z)]
  exact ⟨dist_le_lem_65 ξ η s z, dist_comm ξ η ▸ dist_le_lem_65 η ξ s z⟩

theorem continuous_lem_212 : Continuous fun ξ : AuxNs4528 Λ M => ξ.aux_sym_347 s :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun ξ η => by simpa using AuxNs4528.dist_le_lem_139 ξ η s).continuous

end AuxNs768
end aux_sym_10033
end aux_sym_4249
