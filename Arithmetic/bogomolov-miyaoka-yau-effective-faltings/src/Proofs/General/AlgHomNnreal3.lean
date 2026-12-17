import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem aux_lem_5525 : auxDef_10825 := by
  intro G K hS L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC := G.aux_sym_5632
  have hV := hM.toAuxStruct159
  have hM' := K.fill L Ω F t hB X b S M hM
  have size : ∀ β c m, c ≠ 0 → M.valuationAlgHomNnrealDef_18 b.1 β c m → m (M.par β) = b.1 c ∧
      (β ∈ S.aux_decl_114 → m (M.par (S.aux_sym_2786 β)) = M.v (S.aux_sym_2786 β).1 (M.par β) * (b.1 c)⁻¹) := by
    intro β c m hc hm
    have h1 := hm.1.alg_hom_eq_lem_238 hc 0
    rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at h1
    refine ⟨h1, fun hβ => ?_⟩
    obtain ⟨c0, -, -, hxy⟩ := (hM.par β).2.2 hβ
    rw [eq_mul_inv_iff_mul_eq₀ ((map_ne_zero _).mpr hc), ← h1, mul_comm, ← map_mul, hxy, hm.1.alg_hom_eq_lem_94,
      ← hV.ext (S.aux_sym_2786 β).1, ← hxy, map_mul, (K.coord L Ω F t hB X b S M hM _).2.2.1, mul_one]
  have aux_sym_3679 : ∀ β c m, c ≠ 0 → M.aux_sym_7899 b.1 β c → M.valuationAlgHomNnrealDef_18 b.1 β c m → ∀ a ∈ M.AuxStruct4 β,
      m (a - algebraMap Ω F (algebraMap L Ω (β.2.val (M.red β.1 a)))) < 1 := by
    intro β c m hc h hm a ha
    obtain ⟨s1, s2⟩ := size β c m hc hm
    have m1 := s1.trans_lt h.1
    have aux_sym_1112 : m (M.par (S.aux_sym_2786 β)) < 1 := by
      by_cases hβ : β ∈ S.aux_decl_114
      · rw [s2 hβ, mul_inv_lt_iff₀ (zero_le.trans_lt (h.2 hβ)), one_mul]
        exact h.2 hβ
      · rwa [S.aux_iff_lem_272.mp hβ]
    obtain ⟨e, -, a', h1, a'', h2, he⟩ := (K.split L Ω F t hB X b S M hM β).2 a ha
    obtain ⟨x, hx⟩ := hM'.aux_sym_6565 β
    have hx' := M.aux_sym_5876.mpr hx
    have small : ∀ γ, M.Over x γ → ∀ f ∈ M.AuxStruct4 β, x.aux_decl_218 0 (M.par γ * f) ∧ b.1 (x.val (M.par γ * f)) < 1 := by
      intro γ hγ f hf
      have r := (hM.par γ).1.1 x hγ
      have f1 := b.1.map_add_le ((hM'.value β f hf).2 x hx).le (b.alg_hom_le_lem (β.2.val (M.red β.1 f)))
      rw [sub_add_cancel] at f1
      refine ⟨x.aux_sym_1014 hC.aux_sym_7194 r (hf.1 x hx), ?_⟩
      rw [x.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 r (hf.1 x hx), map_mul]
      exact mul_lt_one_of_lt_of_le ((K.coord L Ω F t hB X b S M hM γ).1 x hγ).1.1 f1
    obtain ⟨p1, p2⟩ := small β hx a' h1
    obtain ⟨aux_sym_1323, aux_sym_1492⟩ := small _ hx' a'' h2
    have v := (hM'.value β a ha).2 x hx
    generalize algebraMap L Ω (β.2.val (M.red β.1 a)) = l at v ⊢
    have r := x.aux_sym_1816 hC.fld_124 e
    rw [he, x.aux_lem_530 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (hC.aux_sym_3120 _ _ _ _ _ _ r p1) aux_sym_1323,
      x.aux_lem_530 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 r p1,
      x.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926] at v
    have w := b.1.map_sub_lt (b.1.map_sub_lt v p2) aux_sym_1492
    rw [show a - algebraMap Ω F l = algebraMap Ω F (e - l) + M.par β * a' + M.par (S.aux_sym_2786 β) * a'' by
      rw [he, map_sub]
      ring]
    refine m.map_add_lt (m.map_add_lt ?_ ?_) ?_
    · rw [hm.1.alg_hom_eq_lem_94]
      convert w using 2
      ring
    · exact map_mul m _ _ ▸ mul_lt_one_of_lt_of_le m1 (hm.2 _ h1)
    · exact map_mul m _ _ ▸ mul_lt_one_of_lt_of_le aux_sym_1112 (hm.2 _ h2)
  intro β c m hc h hm
  have sep : ∀ γ, γ ≠ β → γ ≠ S.aux_sym_2786 β → ∃ a ∈ M.AuxStruct4 γ, m a < 1 ∧ γ.2.val (M.red γ.1 a) = 1 := fun γ h1 h2 => by
    obtain ⟨a, -, a2, a3, aux_sym_6438⟩ := hS L Ω F t hB X b S M hM β γ ∅ h1 h2
    have := aux_sym_3679 β c m hc h hm a (a2 β (by simp))
    rw [a3, map_zero, map_zero, sub_zero] at this
    exact ⟨a, a2 γ (by simp), this, aux_sym_6438⟩
  refine ⟨aux_sym_3679 β c m hc h hm, ?_, fun γ c' hc' h' hm' => ?_, fun hβ => ?_⟩
  · rintro i rfl
    have := hC.fld_2430 L (S.K i)
    obtain ⟨_, ⟨P, rfl⟩, hP⟩ := (Set.infinite_range_of_injective
      (sigma_mk_injective (β := fun i => aux_sym_9762 L (S.K i)) (i := i))).exists_notMem_finset {β, S.aux_sym_2786 β}
    obtain ⟨a, a1, a2, a3⟩ := sep ⟨i, P⟩ (fun h => hP (by simp [h])) fun h => hP (by simp [h])
    rw [(hV.aux_sym_2057 _ _ a2.le).mpr a2, (P.aux_iff_lem_8 hC (.inl rfl)).mpr (.inl rfl)] at a3
    exact zero_ne_one a3
  · by_contra hn
    obtain ⟨a, a1, a2, a3⟩ := sep γ (not_or.mp hn).1 (not_or.mp hn).2
    have := aux_sym_3679 γ c' m hc' h' hm' a a1
    rw [a3, map_one, map_one] at this
    exact a2.ne (AuxNs270.eq_of_valuation_nnreal_lem_24 m this)
  · have x0 : M.par β ≠ 0 := fun h => hm.1.aux_sym_356 (by rw [h, zero_div])
    rw [(size β c m hc hm).2 hβ, aux_lem_10854 ((map_ne_zero _).mpr x0) (inv_ne_zero ((map_ne_zero _).mpr hc)), aux_eq_lem_503]
    rfl

end aux_sym_5167.AuxNs6291.AuxNs2339
