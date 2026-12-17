import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem alg_hom_sum_mem_of_valuation_lem {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {b : Valuation Ω ℝ≥0} (w : Valuation F ℝ≥0)
    (hw : ∀ e, w (algebraMap Ω F e) = b e) {e : Ω} (he : e ≠ 0) {x u : F} (hx : x ≠ 0) (hu : w u = 1) (k : ℤ)
    (m : Ω →₀ ℤ) (h : ∀ ξ ∈ m.support, x - algebraMap Ω F ξ ≠ 0) :
    aux_sym_6360 (w (e • (x ^ k * m.prod (fun ξ j => (x - algebraMap Ω F ξ) ^ j) * u))) =
      aux_sym_6360 (b e) + k * aux_sym_6360 (w x) + ∑ ξ ∈ m.support, m ξ * aux_sym_6360 (w (x - algebraMap Ω F ξ)) := by
  have nz : ∀ {f : F}, f ≠ 0 → w f ≠ 0 := fun h => (map_ne_zero w).mpr h
  have A : ∀ s ⊆ m.support, aux_sym_6360 (w (∏ ξ ∈ s, (x - algebraMap Ω F ξ) ^ m ξ)) =
      ∑ ξ ∈ s, m ξ * aux_sym_6360 (w (x - algebraMap Ω F ξ)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp [aux_sym_1385]
    | insert ξ s hξ ih =>
      have hs' := (Finset.subset_insert ξ s).trans hs
      rw [Finset.prod_insert hξ, Finset.sum_insert hξ, map_mul,
        aux_lem_10854 (nz (zpow_ne_zero _ (h ξ (hs (Finset.mem_insert_self ξ s)))))
          (nz (Finset.prod_ne_zero_iff.mpr fun η hη => zpow_ne_zero _ (h η (hs' hη)))), ih hs', map_zpow₀, aux_eq_lem_2543]
  have p0 := nz (Finset.prod_ne_zero_iff.mpr fun η hη => zpow_ne_zero (m η) (h η hη))
  rw [Algebra.smul_def, map_mul, map_mul, map_mul, hu, mul_one, hw, Finsupp.prod,
    aux_lem_10854 ((map_ne_zero b).mpr he) (mul_ne_zero (nz (zpow_ne_zero _ hx)) p0), aux_lem_10854 (nz (zpow_ne_zero _ hx)) p0,
    A _ subset_rfl, map_zpow₀, aux_eq_lem_2543, add_assoc]

theorem iff_of_nnreal_lem_12 {a : ℝ≥0} (ha : a ≠ 0) : a ≤ 1 ↔ 0 ≤ aux_sym_6360 a := by rw [← iff_of_nnreal_lem_7 one_ne_zero ha, aux_sym_1385]

theorem aux_lem_7728 : auxDef_6875 := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ c μ hc hμ w hw hO hlt a reg h1 h2
  have hC := G.aux_sym_5632
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have nz : ∀ (v : Valuation F ℝ≥0) {f : F}, f ≠ 0 → v f ≠ 0 := fun v _ h => (map_ne_zero v).mpr h
  obtain ⟨-, aux_sym_7853, h_step_27447, -⟩ := K.coord L Ω F t hB X b S M hM β
  have cl := (K.clear L Ω F t hB X b S M hM β).1
  have x0 : M.par β ≠ 0 := fun h => by simp [h] at h_step_27447
  have aux_sym_3044 := (zero_le.trans_lt (hc.2 hβ)).ne'
  have c0 : c ≠ 0 := (map_ne_zero _).mp aux_sym_3044
  rw [iff_of_nnreal_lem_12 (nz _ ha)] at h1 h2 ⊢
  obtain ⟨e, k, m, u, he, -, hm, hu, aux_sym_10896, ho⟩ := K.factor L Ω F t hB X b S M hM β a ha
  have d0 : ∀ ξ ∈ m.support, M.par β - algebraMap Ω F ξ ≠ 0 := fun ξ hξ h => by simpa [h] using (cl ξ (hm ξ hξ)).1
  have h_step_55545 := hμ.1.alg_hom_eq_lem_238 c0 0
  rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at h_step_55545
  rw [aux_sym_10896, alg_hom_sum_mem_of_valuation_lem _ hμ.1.alg_hom_eq_lem_94 he x0 (hu.eq_of_valuation_nnreal_lem_31 hC μ hμ.2) k m d0, h_step_55545] at h1
  rw [aux_sym_10896, alg_hom_sum_mem_of_valuation_lem _ (hM.ext β.1) he x0 (hu.2 β (.inl rfl)).1 k m d0, h_step_27447, aux_sym_1385,
    Finset.sum_eq_zero fun ξ hξ => by rw [(cl ξ (hm ξ hξ)).1, aux_sym_1385, mul_zero]] at h2
  rw [aux_sym_10896, alg_hom_sum_mem_of_valuation_lem _ hw he x0 (hu.eq_of_valuation_nnreal_lem_31 hC w hO) k m d0]
  have aux_sym_6612 := (iff_of_nnreal_lem_11 aux_sym_3044).mpr hc.1
  have p0 := (iff_of_nnreal_lem_12 (nz w x0)).mp (hO _ (hM.par β).1)
  have p1 := (iff_of_nnreal_lem_7 (nz w x0) aux_sym_3044).mpr hlt.le
  have key : aux_sym_6360 (w (M.par β)) * ∑ ξ ∈ m.support, m ξ * aux_sym_6360 (μ (M.par β - algebraMap Ω F ξ)) ≤
      aux_sym_6360 (b.1 c) * ∑ ξ ∈ m.support, m ξ * aux_sym_6360 (w (M.par β - algebraMap Ω F ξ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ hξ => ?_
    rw [hμ.1.alg_hom_eq_lem_238 c0]
    rcases le_or_gt (b.1 ξ) (b.1 c) with h | h
    · rw [max_eq_left h, w.map_sub_eq_of_lt_left ((hw ξ).trans_lt (h.trans_lt hlt))]
      exact le_of_eq (by ring)
    · obtain ⟨y, ⟨hy, rfl⟩, -⟩ := aux_sym_7853 ξ (hm ξ hξ)
      have m0 : (0 : ℝ) ≤ m (y.val (M.par β)) := by exact_mod_cast ho y hy ▸ (reg y hy h).resolve_left ha
      have h_step_26947 := (zero_le.trans_lt h).ne'
      have q0 := (iff_of_nnreal_lem_11 h_step_26947).mpr (hm _ hξ).1
      have aux_sym_1323 := (iff_of_nnreal_lem_7 h_step_26947 aux_sym_3044).mpr h.le
      rw [max_eq_right h.le, mul_left_comm, mul_left_comm (aux_sym_6360 (b.1 c))]
      refine mul_le_mul_of_nonneg_left ?_ m0
      rcases le_max_iff.mp (w.map_sub (M.par β) (algebraMap Ω F (y.val (M.par β)))) with h3 | h3
      · have := (iff_of_nnreal_lem_7 (nz w x0) (nz w (d0 _ hξ))).mpr h3
        nlinarith
      · have := (iff_of_nnreal_lem_7 h_step_26947 (nz w (d0 _ hξ))).mpr (hw _ ▸ h3)
        nlinarith
  refine nonneg_of_mul_nonneg_right (a := aux_sym_6360 (b.1 c)) ?_ aux_sym_6612
  nlinarith [mul_nonneg p0 h1, mul_nonneg (sub_nonneg.mpr p1) h2]

end aux_sym_5167.AuxNs6291.AuxNs2339
