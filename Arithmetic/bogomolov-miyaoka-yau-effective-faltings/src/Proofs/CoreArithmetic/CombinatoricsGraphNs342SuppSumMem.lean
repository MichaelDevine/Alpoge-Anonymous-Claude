import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem supp_sum_mem_lem_40 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {b : Valuation Ω ℝ≥0} (w : Valuation F ℝ≥0)
    (hw : ∀ e, w (algebraMap Ω F e) = b e) {e : Ω} (he : e ≠ 0) {x u : F} (hx : x ≠ 0) (hu : w u = 1) (k : ℤ)
    (m : Ω →₀ ℤ) (h : ∀ ξ ∈ m.support, x - algebraMap Ω F ξ ≠ 0) :
    matrixLinearDef_900 (w (e • (x ^ k * m.prod (fun ξ j => (x - algebraMap Ω F ξ) ^ j) * u))) =
      matrixLinearDef_900 (b e) + k * matrixLinearDef_900 (w x) + ∑ ξ ∈ m.support, m ξ * matrixLinearDef_900 (w (x - algebraMap Ω F ξ)) := by
  have nz : ∀ {f : F}, f ≠ 0 → w f ≠ 0 := fun h => (map_ne_zero w).mpr h
  have A : ∀ s ⊆ m.support, matrixLinearDef_900 (w (∏ ξ ∈ s, (x - algebraMap Ω F ξ) ^ m ξ)) =
      ∑ ξ ∈ s, m ξ * matrixLinearDef_900 (w (x - algebraMap Ω F ξ)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp [matrix_linear_eq_zero_lem_146]
    | insert ξ s hξ ih =>
      have hs' := (Finset.subset_insert ξ s).trans hs
      rw [Finset.prod_insert hξ, Finset.sum_insert hξ, map_mul,
        artin_galois_le_lem_1172 (nz (zpow_ne_zero _ (h ξ (hs (Finset.mem_insert_self ξ s)))))
          (nz (Finset.prod_ne_zero_iff.mpr fun η hη => zpow_ne_zero _ (h η (hs' hη)))), ih hs', map_zpow₀, log_iff_lem_4]
  have p0 := nz (Finset.prod_ne_zero_iff.mpr fun η hη => zpow_ne_zero (m η) (h η hη))
  rw [Algebra.smul_def, map_mul, map_mul, map_mul, hu, mul_one, hw, Finsupp.prod,
    artin_galois_le_lem_1172 ((map_ne_zero b).mpr he) (mul_ne_zero (nz (zpow_ne_zero _ hx)) p0), artin_galois_le_lem_1172 (nz (zpow_ne_zero _ hx)) p0,
    A _ subset_rfl, map_zpow₀, log_iff_lem_4, add_assoc]

theorem core_arithmetic_iff_lem_780 {a : ℝ≥0} (ha : a ≠ 0) : a ≤ 1 ↔ 0 ≤ matrixLinearDef_900 a := by rw [← log_iff_lem_6 one_ne_zero ha, matrix_linear_eq_zero_lem_146]

theorem core_arithmetic_eq_lem_5960 : IsArtinGaloisEqPred1076 := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ c μ hc hμ w hw hO hlt a reg h1 h2
  have hC := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have nz : ∀ (v : Valuation F ℝ≥0) {f : F}, f ≠ 0 → v f ≠ 0 := fun v _ h => (map_ne_zero v).mpr h
  obtain ⟨-, linear_recurrence_le_lem_88, h_eq_hyp_4736, -⟩ := K.coord L Ω F t hB X b S M hM β
  have cl := (K.clear L Ω F t hB X b S M hM β).1
  have x0 : M.par β ≠ 0 := fun h => by simp [h] at h_eq_hyp_4736
  have IsCoreArithmeticLtPred24 := (zero_le.trans_lt (hc.2 hβ)).ne'
  have c0 : c ≠ 0 := (map_ne_zero _).mp IsCoreArithmeticLtPred24
  rw [core_arithmetic_iff_lem_780 (nz _ ha)] at h1 h2 ⊢
  obtain ⟨e, k, m, u, he, -, hm, hu, matrix_linear_eq_lem_13958, ho⟩ := K.factor L Ω F t hB X b S M hM β a ha
  have d0 : ∀ ξ ∈ m.support, M.par β - algebraMap Ω F ξ ≠ 0 := fun ξ hξ h => by simpa [h] using (cl ξ (hm ξ hξ)).1
  have h_eq_hyp_9716 := hμ.1.combinatorics_graph_eq_lem_3662 c0 0
  rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at h_eq_hyp_9716
  rw [matrix_linear_eq_lem_13958, supp_sum_mem_lem_40 _ hμ.1.combinatorics_graph_eq_lem_1312 he x0 (hu.combinatorics_graph_eq_lem_5522 hC μ hμ.2) k m d0, h_eq_hyp_9716] at h1
  rw [matrix_linear_eq_lem_13958, supp_sum_mem_lem_40 _ (hM.ext β.1) he x0 (hu.2 β (.inl rfl)).1 k m d0, h_eq_hyp_4736, matrix_linear_eq_zero_lem_146,
    Finset.sum_eq_zero fun ξ hξ => by rw [(cl ξ (hm ξ hξ)).1, matrix_linear_eq_zero_lem_146, mul_zero]] at h2
  rw [matrix_linear_eq_lem_13958, supp_sum_mem_lem_40 _ hw he x0 (hu.combinatorics_graph_eq_lem_5522 hC w hO) k m d0]
  have abelianHeightsDef_526 := (log_iff_lem_10 IsCoreArithmeticLtPred24).mpr hc.1
  have p0 := (core_arithmetic_iff_lem_780 (nz w x0)).mp (hO _ (hM.par β).1)
  have p1 := (log_iff_lem_6 (nz w x0) IsCoreArithmeticLtPred24).mpr hlt.le
  have key : matrixLinearDef_900 (w (M.par β)) * ∑ ξ ∈ m.support, m ξ * matrixLinearDef_900 (μ (M.par β - algebraMap Ω F ξ)) ≤
      matrixLinearDef_900 (b.1 c) * ∑ ξ ∈ m.support, m ξ * matrixLinearDef_900 (w (M.par β - algebraMap Ω F ξ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ hξ => ?_
    rw [hμ.1.combinatorics_graph_eq_lem_3662 c0]
    rcases le_or_gt (b.1 ξ) (b.1 c) with h | h
    · rw [max_eq_left h, w.map_sub_eq_of_lt_left ((hw ξ).trans_lt (h.trans_lt hlt))]
      exact le_of_eq (by ring)
    · obtain ⟨y, ⟨hy, rfl⟩, -⟩ := linear_recurrence_le_lem_88 ξ (hm ξ hξ)
      have m0 : (0 : ℝ) ≤ m (y.val (M.par β)) := by exact_mod_cast ho y hy ▸ (reg y hy h).resolve_left ha
      have h_step_hyp_30534 := (zero_le.trans_lt h).ne'
      have q0 := (log_iff_lem_10 h_step_hyp_30534).mpr (hm _ hξ).1
      have witt_subspace_eq_lem_336 := (log_iff_lem_6 h_step_hyp_30534 IsCoreArithmeticLtPred24).mpr h.le
      rw [max_eq_right h.le, mul_left_comm, mul_left_comm (matrixLinearDef_900 (b.1 c))]
      refine mul_le_mul_of_nonneg_left ?_ m0
      rcases le_max_iff.mp (w.map_sub (M.par β) (algebraMap Ω F (y.val (M.par β)))) with h3 | h3
      · have := (log_iff_lem_6 (nz w x0) (nz w (d0 _ hξ))).mpr h3
        nlinarith
      · have := (log_iff_lem_6 h_step_hyp_30534 (nz w (d0 _ hξ))).mpr (hw _ ▸ h3)
        nlinarith
  refine nonneg_of_mul_nonneg_right (a := matrixLinearDef_900 (b.1 c)) ?_ abelianHeightsDef_526
  nlinarith [mul_nonneg p0 h1, mul_nonneg (sub_nonneg.mpr p1) h2]

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
