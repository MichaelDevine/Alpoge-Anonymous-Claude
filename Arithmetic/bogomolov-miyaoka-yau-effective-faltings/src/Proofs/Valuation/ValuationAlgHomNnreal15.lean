import Proofs.Valuation.ValuationAlgHomNnrealMem

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem aux_lem_29587 : auxDef_4528 := by
  intro G K hO L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ c C hc w hw hle
  have hC := G.aux_sym_5632
  have cp := zero_le.trans_lt (hc.aux_sym_6549.2 hβ)
  have c0 : c ≠ 0 := (map_ne_zero _).mp cp.ne'
  have cF : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr c0
  obtain ⟨-, aux_sym_7853, h_step_27447, -⟩ := K.coord L Ω F t hB X b S M hM β
  have x0 : M.par β ≠ 0 := fun h => by simp [h] at h_step_27447
  have nz : ∀ (v : Valuation F ℝ≥0) {f : F}, f ≠ 0 → v f ≠ 0 := fun v _ h => (map_ne_zero v).mpr h
  rcases lt_trichotomy (w (M.par β)) (b.1 c) with h | h | h
  · obtain ⟨d, d0, -, hxy⟩ := (hM.par β).2.2 hβ
    have dp : 0 < b.1 d := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr d0)
    have v2 : M.v (S.aux_sym_2786 β).1 (M.par β) = b.1 d := by
      rw [← hM.ext (S.aux_sym_2786 β).1, ← hxy, map_mul, (K.coord L Ω F t hB X b S M hM _).2.2.1, mul_one]
    have flip : ∀ p q : ℝ≥0, p * q = b.1 d → (b.1 (d / c) < q ↔ p < b.1 c) := fun p q e => by
      rw [map_div₀, div_lt_iff₀ cp, ← e, mul_comm, mul_lt_mul_iff_right₀ (pos_iff_ne_zero.mpr fun h => ?_)]
      exact dp.ne' (by rw [← e, h, mul_zero])
    refine ⟨some 0, fun a h1 h2 _ h3 => hO L Ω F t hB X b S M hM _ (S.aux_sym_1375.mpr hβ) (d / c) C.m
      ⟨(flip _ 1 ((mul_one _).trans v2)).mpr (hc.aux_sym_6549.2 hβ), fun _ => ?_⟩ ⟨?_, M.aux_lem_29337 β ▸ hc.mid.2⟩ w hw
      (M.aux_lem_29337 β ▸ hle) ((flip _ _ (by rw [← map_mul, hxy, hw])).mpr h) a (fun x hx hb => ?_) h2 (h3 rfl)⟩
    · rw [S.aux_sym_5386, map_div₀, lt_div_iff₀ cp,
        show M.v β.1 (M.par (S.aux_sym_2786 β)) = b.1 d by rw [← hM.ext β.1, ← hxy, map_mul, h_step_27447, one_mul]]
      exact mul_lt_of_lt_one_right dp hc.aux_sym_6549.1
    · convert hc.mid.1.aux_decl_130 using 1
      have aux_sym_3129 := right_ne_zero_of_mul (hxy ▸ (map_ne_zero (algebraMap Ω F)).mpr d0)
      rw [map_div₀, ← hxy]
      field_simp
    · have hx' := M.aux_sym_5876.mp hx
      refine h1 x hx' ((hc.dir x hx' 0).mpr ?_)
      rw [map_zero, sub_zero, map_div₀, div_lt_one₀ cp]
      refine (flip _ _ ?_).mp hb
      rw [← map_mul, ← x.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 ((hM.par β).1.1 x hx')
        ((hM.par _).1.1 x hx), hxy, x.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]
  swap
  · exact ⟨none, fun a h1 h2 h3 _ => hO L Ω F t hB X b S M hM β hβ c C.m hc.aux_sym_6549 hc.mid w hw hle h a
      (fun x hx hb => h1 x hx ((hc.out x hx).mpr hb)) h2 (h3 rfl)⟩
  obtain ⟨l, hl⟩ : ∃ l : L, ∀ ξ, w (M.par β - algebraMap Ω F ξ) < b.1 c → b.1 (ξ / c - algebraMap L Ω l) < 1 := by
    by_cases e : ∃ η, w (M.par β - algebraMap Ω F η) < b.1 c
    swap
    · exact ⟨0, fun ξ h => (e ⟨ξ, h⟩).elim⟩
    obtain ⟨η, e⟩ := e
    obtain ⟨l, hl⟩ := (G.fld_761.mean L Ω t hB).residue b (η / c) (by
      have := w.map_sub_le h.le e.le
      rwa [sub_sub_cancel, hw, ← div_le_one₀ cp, ← map_div₀] at this)
    refine ⟨l, fun ξ hξ => ?_⟩
    have := w.map_sub_lt e hξ
    rw [sub_sub_sub_cancel_left, ← map_sub, hw, ← div_lt_one₀ cp, ← map_div₀, sub_div] at this
    simpa using b.1.map_add_lt this hl
  refine ⟨some l, fun a reg h1 _ _ => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  obtain ⟨e, k, m, u, he, -, hm, hu, aux_sym_10896, ho⟩ := K.factor L Ω F t hB X b S M hM β a ha
  have d0 : ∀ ξ ∈ m.support, M.par β - algebraMap Ω F ξ ≠ 0 := fun ξ hξ h => by
    simpa [h] using ((K.clear L Ω F t hB X b S M hM β).1 ξ (hm ξ hξ)).1
  have h_step_55545 := hc.mid.1.alg_hom_eq_lem_238 c0 0
  rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at h_step_55545
  refine ((iff_of_nnreal_lem_7 (nz C.m ha) (nz w ha)).mp ?_).trans h1
  rw [aux_sym_10896, alg_hom_sum_mem_of_valuation_lem _ hc.mid.1.alg_hom_eq_lem_94 he x0 (hu.eq_of_valuation_nnreal_lem_31 hC _ hc.mid.2) k m d0, h_step_55545,
    alg_hom_sum_mem_of_valuation_lem _ hw he x0 (hu.eq_of_valuation_nnreal_lem_31 hC w hle) k m d0, h]
  refine add_le_add_right (Finset.sum_le_sum fun ξ hξ => ?_) _
  have le : w (M.par β - algebraMap Ω F ξ) ≤ C.m (M.par β - algebraMap Ω F ξ) := by
    rw [hc.mid.1.alg_hom_eq_lem_238 c0, ← h, ← hw]
    exact w.map_sub _ _
  by_cases h3 : w (M.par β - algebraMap Ω F ξ) < b.1 c
  · obtain ⟨y, ⟨hy, rfl⟩, -⟩ := aux_sym_7853 ξ (hm ξ hξ)
    exact mul_le_mul_of_nonneg_left ((iff_of_nnreal_lem_7 (nz _ (d0 _ hξ)) (nz _ (d0 _ hξ))).mpr le)
      (by exact_mod_cast ho y hy ▸ (reg y hy ((hc.dir y hy l).mpr (hl _ h3))).resolve_left ha)
  · rw [le_antisymm le ?_]
    rw [hc.mid.1.alg_hom_eq_lem_238 c0]
    refine max_le (not_lt.mp h3) ?_
    have := w.map_sub_le (h.le.trans (not_lt.mp h3)) le_rfl
    rwa [sub_sub_cancel, hw] at this

end aux_sym_5167.AuxNs6291.AuxNs2339
