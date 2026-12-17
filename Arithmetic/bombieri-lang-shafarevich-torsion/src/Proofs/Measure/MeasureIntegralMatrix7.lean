import Proofs.Measure.MeasureIntegralMatrixLe

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace aux_sym_7646.aux_sym_8701
open aux_sym_4033.aux_sym_8701

theorem aux_lem_16685 : AuxStruct228 → detComplexDerivDef_9 → integralDetComplexDef → detComplexContinuousDef → integralDetComplexDef_3 → detComplexListDef_2 := by
  intro h aux_sym_1860 ol am aux_sym_5985 n V _ _ _ G
  obtain ⟨C, hC⟩ := ol n V G
  refine ⟨max C 1, le_max_right _ _, fun Z X K ψ F r b l a hψ hb hl => ?_⟩
  obtain ⟨ht, aux_sym_8385, hc, -⟩ := aux_sym_1860 n V G Z X ψ F hψ
  obtain ⟨hk, hd⟩ := am n Z X ψ F hψ
  haveI := K.aux_sym_10069.1
  have hu : Continuous fun q : ℝ × Z.M => ‖F q.2‖ ^ 2 / (X.g (ψ q.2)).det.re *
      ((pull (aux_decl_361 ψ q.2) (X.g (ψ q.2)) + (q.1 : ℂ) • Z.g q.2).det.re / (Z.g q.2).det.re) :=
    (hc.comp continuous_snd).mul hd
  have h1 := (AuxNs3231.aux_decl_25 K.μ hu).const_mul (C * (((n : ℝ) * a) ^ 2) ^ l.length)
  have h2 : aux_sym_1914 (K.aux_sym_205 b (l.map Prod.fst) fun z => F z * (aux_sym_211 (aux_decl_361 ψ z)).det) ≤
      C * (((n : ℝ) * a) ^ 2) ^ l.length * ∫ x, ‖F x‖ ^ 2 / (X.g (ψ x)).det.re *
        ((pull (aux_decl_361 ψ x) (X.g (ψ x)) + ((0 : ℝ) : ℂ) • Z.g x).det.re / (Z.g x).det.re) ∂K.μ := by
    refine ge_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
    have e0 : 0 < ε := hε
    obtain ⟨⟨K'⟩, hK⟩ := h.aux_sym_3143 n V G (Z.aux_sym_152 _ (hk ε e0))
    obtain ⟨-, b', hb'⟩ := hK K'
    obtain ⟨r1, r2⟩ := aux_sym_5985 n V G Z K _ (hk ε e0) K'
    have s1 := r2 r _ b b' (l.map Prod.fst) _ hb hb' ht fun μ hμ => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hμ
      obtain ⟨⟨-, w, hw⟩, h3, -⟩ := hl q hq
      refine ⟨fun x => ?_, h3⟩
      obtain ⟨c, c', W, W', h4, -⟩ := hw x
      exact ⟨c, W, h4⟩
    have s2 := hC (Z.aux_sym_152 _ (hk ε e0)) X K' ψ F hψ (fun z w => by
      show auxDef_9734 (X.g (ψ z)) (aux_decl_361 (Z := Z) ψ z w) ≤ auxDef_9734 (pull (aux_decl_361 (Z := Z) ψ z) (X.g (ψ z)) + (ε : ℂ) • Z.g z) w
      rw [AuxNs3231.complex_eq_lem_740, (((h.aux_sym_4746 n).1 _ (aux_sym_8385 z)).2.2.2.2.2 _).2.1]
      exact le_add_of_nonneg_right (mul_nonneg e0.le (AuxNs3231.aux_le_lem_1675 (Z.pos z).posSemidef w))) _ b' hb' l a
      fun q hq => ⟨(hl q hq).1, (hl q hq).2.2⟩
    refine s1.trans ?_
    rw [← r1 _ hc]
    refine le_trans (le_of_eq ?_) s2
    unfold AuxNs400.aux_sym_205
    rw [List.map_map]
    rfl
  obtain ⟨-, t1, -, t2, aux_sym_9222⟩ := h.AuxNs5476 n V G Z K _ ht
  obtain ⟨-, -, -, -, -, -, -, m1, -, -, aux_sym_1112⟩ := h.AuxNs3085 K.S K.P ((h.aux_sym_3143 n V G Z).2 K).1 r b hb
  have h3 : aux_sym_1914 (K.aux_sym_205 b [] fun z => F z * (aux_sym_211 (aux_decl_361 ψ z)).det) = ∫ x, ‖F x‖ ^ 2 / (X.g (ψ x)).det.re *
        ((pull (aux_decl_361 ψ x) (X.g (ψ x)) + ((0 : ℝ) : ℂ) • Z.g x).det.re / (Z.g x).det.re) ∂K.μ := by
    unfold AuxNs400.aux_sym_205
    rw [List.map_nil, List.prod_nil, Matrix.one_mulVec, (m1 _).2.1 (aux_sym_1112 _ t1 t2), Completion.norm_coe, aux_sym_9222]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    obtain ⟨a1, -, -, -, -, a2⟩ := (h.aux_sym_4746 n).1 _ (aux_sym_8385 x)
    have a3 := ((h.aux_sym_4746 n).2.1 _ (X.pos (ψ x))).1.ne'
    have aux_sym_6438 := ((h.aux_sym_4746 n).2.1 _ (Z.pos x)).1.ne'
    show ‖F x * (aux_sym_211 (aux_decl_361 ψ x)).det‖ ^ 2 / (Z.g x).det.re = ‖F x‖ ^ 2 / (X.g (ψ x)).det.re *
        ((pull (aux_decl_361 ψ x) (X.g (ψ x)) + ((0 : ℝ) : ℂ) • Z.g x).det.re / (Z.g x).det.re)
    rw [Complex.ofReal_zero, zero_smul, add_zero, (a2 _).2.2.1, Complex.re_ofReal_mul, a1, norm_mul]
    field_simp
  rw [← h3] at h2
  refine h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) ?_)
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

end aux_sym_7646.aux_sym_8701
