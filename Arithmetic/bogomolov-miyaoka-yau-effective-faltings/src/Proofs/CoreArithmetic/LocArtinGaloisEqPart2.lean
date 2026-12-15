import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem artin_galois_eq_lem_9016 : IsArtinGaloisEqPred1858 := by
  intro T hb hI hm hL hc L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM E μ hE A hA hf
  have hC := T.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  have matrixLinearDef_486 := hb L Ω F t₀ hB X b S M hM.pre 2
  have id := hI L Ω F t₀ hB X b S M hM.pre
  have li := hL L Ω F t₀ hB hg X b S M hM hE.val_fld_652
  have nd : ∀ β ∈ E, β ∈ S.convexMeasureDef_14 := fun β h => (Finset.mem_filter.mp (hE.det_eq_lem_278.1 h)).1
  have μb : b.1 μ ≠ 0 := (map_ne_zero _).mpr hE.small.1
  have main : ∀ β, ∃ c : Ω, β ∈ E → M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β) < b.1 c ∧
      (∀ a ∈ A, ∃ e, b.1 e ≤ b.1 c ∧ IsMatrixLinearExistsPred226 M β (a * M.gen X β ^ 2 - algebraMap Ω F e)) ∧
      ∀ φ ∈ core_arithmetic_mem_lem_4 X b.1 2, (b.1 c < 1 → ∃ e, b.1 e ≤ b.1 c ∧ IsMatrixLinearExistsPred226 M β (φ * M.gen X β ^ 2 - algebraMap Ω F e)) →
        ∃ a ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b.1) A, IsMatrixLinearExistsPred226 M β ((μ • φ - a) * M.gen X β ^ 2) := fun β => by
    by_cases hβ : β ∈ E
    swap
    · exact ⟨0, fun h => (hβ h).elim⟩
    obtain ⟨l, l1, sqrtNormIntegralDef⟩ := hm L Ω F t₀ hB X b S M hM.pre β (nd β hβ)
    have core_arithmetic_le_lem_1308 : ∀ e, l (algebraMap Ω F e) = e := fun e => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, l1, smul_eq_mul, mul_one]
    have core_arithmetic_le_lem_2090 : ∀ a ∈ M.CoreArithmeticNs16 β, b.1 (l a) ≤ 1 := fun a h => by
      simpa using b.1.map_add_le (sqrtNormIntegralDef a h).1.le (b.artin_galois_exists_lem_4 (M.ev β a))
    obtain ⟨d, hd⟩ := hM.group (S.matrix_linear_eq_lem_3368 β).1 (M.par β)
    have d0 : b.1 d ≠ 0 := hd ▸ (map_ne_zero _).mpr fun h => by
      simpa [h] using (T.loc.coord L Ω F t₀ hB X b S M hM.pre β).2.2.1
    obtain ⟨c, c1, c2⟩ := Set.exists_max_image (insert (d / μ) ((fun a => l (a * M.gen X β ^ 2)) '' A)) b.1
      ((hf.image _).insert _) (Set.insert_nonempty _ _)
    have matrix_linear_eq_lem_12938 : b.1 d < b.1 c := lt_of_lt_of_le (by
      rw [map_div₀, lt_div_iff₀ (pos_iff_ne_zero.mpr μb)]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr d0) hE.small.2) (c2 _ (.inl rfl))
    refine ⟨c, fun _ => ⟨hd ▸ matrix_linear_eq_lem_12938, fun a ha => ⟨_, c2 _ (.inr ⟨a, ha, rfl⟩), ?_⟩, fun φ hφ h => ?_⟩⟩
    · have m := (matrixLinearDef_486.1 a).mp (hA ha) β
      exact (sqrtNormIntegralDef _ ((M.ring hC β).sub_mem m (M.core_arithmetic_mem_lem_1034 hC hM.toCoreArithmeticNs1792 β (core_arithmetic_le_lem_2090 _ m)))).2.mpr (by simp [core_arithmetic_le_lem_1308])
    have m := (matrixLinearDef_486.1 φ).mp hφ β
    have linear_recurrence_eq_lem_486 : b.1 (l (φ * M.gen X β ^ 2)) ≤ b.1 c := by
      by_cases h1 : b.1 c < 1
      · obtain ⟨e, e1, e2⟩ := h h1
        have := (sqrtNormIntegralDef _ ((id β).2.2.2.2.1 _ e2).1).2.mp e2
        rw [map_sub, core_arithmetic_le_lem_1308, hd] at this
        simpa using b.1.map_add_le (this.trans matrix_linear_eq_lem_12938.le) e1
      · exact (core_arithmetic_le_lem_2090 _ m).trans (not_lt.mp h1)
    have m1 := (id β).2.2.2.2.2.1 μ hE.small.2.le _ m
    rcases c1 with rfl | ⟨a, ha, rfl⟩
    · refine ⟨0, sum_eq_zero_lem_160, ?_⟩
      rw [sub_zero, smul_mul_assoc, (sqrtNormIntegralDef _ m1).2, map_smul, smul_eq_mul, map_mul, hd, mul_comm]
      rwa [map_div₀, le_div_iff₀ (pos_iff_ne_zero.mpr μb)] at linear_recurrence_eq_lem_486
    · have linear_recurrence_eq_lem_500 : b.1 (μ * (l (φ * M.gen X β ^ 2) / l (a * M.gen X β ^ 2))) ≤ 1 := by
        rw [map_mul, map_div₀]
        exact mul_le_one' hE.small.2.le (div_le_one_of_le₀ linear_recurrence_eq_lem_486 zero_le)
      have linear_recurrence_eq_lem_320 : l (a * M.gen X β ^ 2) ≠ 0 := (map_ne_zero _).mp (zero_le.trans_lt matrix_linear_eq_lem_12938).ne'
      refine ⟨_, convex_measure_eq_of_zmod_lem_578 linear_recurrence_eq_lem_500 (submodule_mem_lem_82 ha), ?_⟩
      rw [sub_mul, smul_mul_assoc, smul_mul_assoc,
        (sqrtNormIntegralDef _ ((M.ring hC β).sub_mem m1 ((id β).2.2.2.2.2.1 _ linear_recurrence_eq_lem_500 _ ((matrixLinearDef_486.1 a).mp (hA ha) β)))).2]
      simp [mul_assoc, linear_recurrence_eq_lem_320]
  choose c hc' using main
  have sub := Finset.filter_subset (fun β => b.1 (c β) < 1) E
  obtain ⟨S', M', P, p1, p2⟩ := hc L Ω F t₀ hB X b S M hM.pre (E.filter fun β => b.1 (c β) < 1) c
    ⟨hM, fun β h => nd β (sub h), fun β => by
      obtain ⟨s, s1, s2⟩ := (li 3).1 le_rfl β
      exact ⟨s, s1.1, s1.2, s2⟩, fun β _ => by
      obtain ⟨s, s1, s2⟩ := (li 2).2.1 le_rfl E hE.det_eq_lem_278.1 (fun β h => (hE.det_eq_lem_278.2 β (hE.det_eq_lem_278.1 h)).mp h)
        fun β' => if β' = β then 1 else 0
      exact ⟨s, s1.1, s1.2, fun β' h => s2 β' (sub h)⟩⟩
    (fun β h => ⟨nd β (sub h), fun h' => ((T.loc.skel L S).2.2.2.2.1 hE.val_fld_652 β (nd β (sub h))).1.mp (hE.det_eq_lem_278.1 (sub h))
      (hE.det_eq_lem_278.1 (sub h'))⟩) fun β h => ⟨(Finset.mem_filter.mp h).2, fun _ => (hc' β (sub h)).1⟩
  exact ⟨S', M', P, p1, fun a ha => (p2 a).mpr ⟨hA ha, fun β h => (hc' β (sub h)).2.1 a ha⟩, fun φ hφ β hβ =>
    (hc' β hβ).2.2 φ ((p2 φ).mp hφ).1 fun h => ((p2 φ).mp hφ).2 β (Finset.mem_filter.mpr ⟨hβ, h⟩)⟩

end Arithmetic2.Parshin.Loc
