import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_28412 : auxDef_11819 := by
  intro T hb hI hm hL hc L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM E μ hE A hA hf
  have hC := T.aux_sym_6199.aux_sym_5632
  have aux_sym_3452 := hb L Ω F t₀ hB X b S M hM.pre 2
  have id := hI L Ω F t₀ hB X b S M hM.pre
  have li := hL L Ω F t₀ hB hg X b S M hM hE.aux_sym_1380
  have nd : ∀ β ∈ E, β ∈ S.aux_decl_114 := fun β h => (Finset.mem_filter.mp (hE.aux_sym_8482.1 h)).1
  have μb : b.1 μ ≠ 0 := (map_ne_zero _).mpr hE.small.1
  have main : ∀ β, ∃ c : Ω, β ∈ E → M.v (S.aux_sym_2786 β).1 (M.par β) < b.1 c ∧
      (∀ a ∈ A, ∃ e, b.1 e ≤ b.1 c ∧ auxDef_5431 M β (a * M.gen X β ^ 2 - algebraMap Ω F e)) ∧
      ∀ φ ∈ aux_decl_65 X b.1 2, (b.1 c < 1 → ∃ e, b.1 e ≤ b.1 c ∧ auxDef_5431 M β (φ * M.gen X β ^ 2 - algebraMap Ω F e)) →
        ∃ a ∈ aux_sym_113 (aux_decl_53 b.1) A, auxDef_5431 M β ((μ • φ - a) * M.gen X β ^ 2) := fun β => by
    by_cases hβ : β ∈ E
    swap
    · exact ⟨0, fun h => (hβ h).elim⟩
    obtain ⟨l, l1, aux_sym_1247⟩ := hm L Ω F t₀ hB X b S M hM.pre β (nd β hβ)
    have aux_sym_2187 : ∀ e, l (algebraMap Ω F e) = e := fun e => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, l1, smul_eq_mul, mul_one]
    have aux_sym_3490 : ∀ a ∈ M.AuxStruct4 β, b.1 (l a) ≤ 1 := fun a h => by
      simpa using b.1.map_add_le (aux_sym_1247 a h).1.le (b.alg_hom_le_lem (M.ev β a))
    obtain ⟨d, hd⟩ := hM.group (S.aux_sym_2786 β).1 (M.par β)
    have d0 : b.1 d ≠ 0 := hd ▸ (map_ne_zero _).mpr fun h => by
      simpa [h] using (T.loc.coord L Ω F t₀ hB X b S M hM.pre β).2.2.1
    obtain ⟨c, c1, c2⟩ := Set.exists_max_image (insert (d / μ) ((fun a => l (a * M.gen X β ^ 2)) '' A)) b.1
      ((hf.image _).insert _) (Set.insert_nonempty _ _)
    have aux_sym_10146 : b.1 d < b.1 c := lt_of_lt_of_le (by
      rw [map_div₀, lt_div_iff₀ (pos_iff_ne_zero.mpr μb)]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr d0) hE.small.2) (c2 _ (.inl rfl))
    refine ⟨c, fun _ => ⟨hd ▸ aux_sym_10146, fun a ha => ⟨_, c2 _ (.inr ⟨a, ha, rfl⟩), ?_⟩, fun φ hφ h => ?_⟩⟩
    · have m := (aux_sym_3452.1 a).mp (hA ha) β
      exact (aux_sym_1247 _ ((M.ring hC β).sub_mem m (M.alg_hom_mem_of_valuation_nnreal_lem_2 hC hM.toAuxStruct159 β (aux_sym_3490 _ m)))).2.mpr (by simp [aux_sym_2187])
    have m := (aux_sym_3452.1 φ).mp hφ β
    have aux_sym_5336 : b.1 (l (φ * M.gen X β ^ 2)) ≤ b.1 c := by
      by_cases h1 : b.1 c < 1
      · obtain ⟨e, e1, e2⟩ := h h1
        have := (aux_sym_1247 _ ((id β).2.2.2.2.1 _ e2).1).2.mp e2
        rw [map_sub, aux_sym_2187, hd] at this
        simpa using b.1.map_add_le (this.trans aux_sym_10146.le) e1
      · exact (aux_sym_3490 _ m).trans (not_lt.mp h1)
    have m1 := (id β).2.2.2.2.2.1 μ hE.small.2.le _ m
    rcases c1 with rfl | ⟨a, ha, rfl⟩
    · refine ⟨0, aux_sym_6338, ?_⟩
      rw [sub_zero, smul_mul_assoc, (aux_sym_1247 _ m1).2, map_smul, smul_eq_mul, map_mul, hd, mul_comm]
      rwa [map_div₀, le_div_iff₀ (pos_iff_ne_zero.mpr μb)] at aux_sym_5336
    · have aux_sym_5555 : b.1 (μ * (l (φ * M.gen X β ^ 2) / l (a * M.gen X β ^ 2))) ≤ 1 := by
        rw [map_mul, map_div₀]
        exact mul_le_one' hE.small.2.le (div_le_one_of_le₀ aux_sym_5336 zero_le)
      have aux_sym_3657 : l (a * M.gen X β ^ 2) ≠ 0 := (map_ne_zero _).mp (zero_le.trans_lt aux_sym_10146).ne'
      refine ⟨_, aux_sym_9718 aux_sym_5555 (aux_mem_lem_519 ha), ?_⟩
      rw [sub_mul, smul_mul_assoc, smul_mul_assoc,
        (aux_sym_1247 _ ((M.ring hC β).sub_mem m1 ((id β).2.2.2.2.2.1 _ aux_sym_5555 _ ((aux_sym_3452.1 a).mp (hA ha) β)))).2]
      simp [mul_assoc, aux_sym_3657]
  choose c hc' using main
  have sub := Finset.filter_subset (fun β => b.1 (c β) < 1) E
  obtain ⟨S', M', P, p1, p2⟩ := hc L Ω F t₀ hB X b S M hM.pre (E.filter fun β => b.1 (c β) < 1) c
    ⟨hM, fun β h => nd β (sub h), fun β => by
      obtain ⟨s, s1, s2⟩ := (li 3).1 le_rfl β
      exact ⟨s, s1.1, s1.2, s2⟩, fun β _ => by
      obtain ⟨s, s1, s2⟩ := (li 2).2.1 le_rfl E hE.aux_sym_8482.1 (fun β h => (hE.aux_sym_8482.2 β (hE.aux_sym_8482.1 h)).mp h)
        fun β' => if β' = β then 1 else 0
      exact ⟨s, s1.1, s1.2, fun β' h => s2 β' (sub h)⟩⟩
    (fun β h => ⟨nd β (sub h), fun h' => ((T.loc.skel L S).2.2.2.2.1 hE.aux_sym_1380 β (nd β (sub h))).1.mp (hE.aux_sym_8482.1 (sub h))
      (hE.aux_sym_8482.1 (sub h'))⟩) fun β h => ⟨(Finset.mem_filter.mp h).2, fun _ => (hc' β (sub h)).1⟩
  exact ⟨S', M', P, p1, fun a ha => (p2 a).mpr ⟨hA ha, fun β h => (hc' β (sub h)).2.1 a ha⟩, fun φ hφ β hβ =>
    (hc' β hβ).2.2 φ ((p2 φ).mp hφ).1 fun h => ((p2 φ).mp hφ).2 β (Finset.mem_filter.mpr ⟨hβ, h⟩)⟩

end aux_sym_5167.AuxNs6225.Loc
