import Proofs.Submodule.SubmoduleAlgHomEventuallyDefs
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.aux_sym_141

open Module
open scoped NNReal Classical

theorem aux_decl_522 : auxDef_8969 := by
  intro G L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC := G.aux_sym_5632
  have hR := G.fld_761.mean L Ω t hB
  have hV := hM.toAuxStruct159
  have nz : ∀ {i a}, M.v i a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have v1 : ∀ β, M.v β.1 (M.par β) = 1 := fun β => (hV.aux_iff_lem_2068 (hM.par β).1.2.1).mpr fun h => by
    have := (hM.par β).2.1
    rw [h, aux_sym_9762.aux_sym_210] at this
    exact zero_ne_one this
  have v2 : ∀ β c, M.par β * M.par (S.aux_sym_2786 β) = algebraMap Ω F c → M.v (S.aux_sym_2786 β).1 (M.par β) = b.1 c := by
    intro β c h
    rw [← hV.ext (S.aux_sym_2786 β).1, ← h, map_mul, v1, mul_one]
  have reg : ∀ β ξ x, M.Over x β → x.aux_decl_218 0 (M.par β - algebraMap Ω F ξ) := fun β ξ x hx =>
    x.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 ((hM.par β).1.1 x hx) (x.aux_sym_1816 hC.fld_124 _)
  have aux_sym_7269 : ∀ (γ : S.aux_sym_10325) (a : F) (ξ : Ω), ξ ≠ 0 → M.v γ.1 (ξ⁻¹ • a) ≤ 1 → γ.2.aux_decl_218 1 (M.red γ.1 (ξ⁻¹ • a)) →
      M.v γ.1 ((-ξ⁻¹) • (a - algebraMap Ω F ξ)) = 1 ∧
        γ.2.aux_sym_61 (M.red γ.1 ((-ξ⁻¹) • (a - algebraMap Ω F ξ))) = 0 := by
    intro γ a ξ h0 h1 h2
    have e : (-ξ⁻¹) • (a - algebraMap Ω F ξ) = 1 - ξ⁻¹ • a := by
      rw [neg_smul, smul_sub, neg_sub, Algebra.smul_def ξ⁻¹ (algebraMap Ω F ξ), ← map_mul, inv_mul_cancel₀ h0, map_one]
    have h3 : γ.2.aux_decl_218 1 (M.red γ.1 (1 - ξ⁻¹ • a) - 1) := by
      rw [hV.aux_eq_lem_5028 (map_one _).le h1, hV.aux_lem_22769, sub_sub_cancel_left]
      exact γ.2.aux_sym_7075 hC.aux_sym_7194 h2
    rw [e]
    exact ⟨(hV.aux_iff_lem_2068 (hV.aux_le_lem_7799 (map_one _).le h1)).mpr (γ.2.aux_ne_zero_lem_919 hC h3),
      γ.2.aux_eq_zero_lem_2154 hC h3⟩
  have aux_sym_4293 : ∀ β ξ (c : Ω), (β ∈ S.aux_decl_114 → M.v (S.aux_sym_2786 β).1 (M.par β) < b.1 ξ) →
      M.v β.1 (c • (M.par β - algebraMap Ω F ξ)) = 1 →
      M.aux_sym_4293 β (M.par β - algebraMap Ω F ξ) = β.2.aux_sym_61 (M.red β.1 (c • (M.par β - algebraMap Ω F ξ))) := by
    intro β ξ c h hc
    by_cases hβ : β ∈ S.aux_decl_114
    · have hp : 0 < b.1 ξ := zero_le.trans_lt (h hβ)
      have h1 : M.v (S.aux_sym_2786 β).1 (ξ⁻¹ • M.par β) < 1 := by
        rw [hV.aux_eq_lem_1998, map_inv₀, inv_mul_lt_one₀ hp]
        exact h hβ
      obtain ⟨h2, h3⟩ := aux_sym_7269 (S.aux_sym_2786 β) (M.par β) ξ ((map_ne_zero _).mp hp.ne') h1.le
        (.inl ((hV.aux_sym_2057 _ _ h1.le).mpr h1))
      have := hM.slope β _ c _ hc h2
      rwa [h3, ite_self, add_zero] at this
    · have := hM.slope β _ c c hc (by rwa [S.aux_iff_lem_272.mp hβ])
      rwa [if_neg hβ, add_zero] at this
  have small : ∀ β x, M.Over x β → b.1 (x.val (M.par β)) < 1 := by
    intro β x hx
    by_contra h
    rw [not_lt] at h
    have hp := zero_lt_one.trans_le h
    have h0 : b.1 (x.val (M.par β))⁻¹ ≤ 1 := by rwa [map_inv₀, inv_le_one₀ hp]
    obtain ⟨l, hl⟩ := hR.residue b _ h0
    obtain ⟨h2, h3⟩ := aux_sym_7269 β (M.par β) _ ((map_ne_zero _).mp hp.ne') (by rwa [hV.aux_eq_lem_1998, v1, mul_one]) (by
      rw [Algebra.smul_def, hV.aux_sym_6601 _ _ _ ((hV.ext _ _).le.trans h0) (v1 β).le,
        hV.alg_hom_eq_lem_282 (b.alg_hom_le_lem l) hl]
      exact zero_add (1 : ℤ) ▸ β.2.aux_sym_1014 hC.aux_sym_7194 (β.2.aux_sym_1816 hC.fld_124 l) (.inr (hM.par β).2.1.ge))
    have h4 := aux_sym_4293 β _ _ (fun hβ => by
      obtain ⟨c, -, hc, hxy⟩ := (hM.par β).2.2 hβ
      exact (v2 β c hxy).trans_lt (hc.trans_le h)) h2
    have a0 := right_ne_zero_of_smul (nz h2)
    have h5 := M.aux_le_lem_6204 hC a0 (reg β _) hx
    have aux_sym_10106 := (x.alg_hom_lem_99 hC ((hM.par β).1.1 x hx)).resolve_left a0
    omega
  intro β
  have one : ∀ ξ, M.aux_sym_7899 b.1 β ξ → M.par β - algebraMap Ω F ξ ≠ 0 ∧ M.aux_sym_4293 β (M.par β - algebraMap Ω F ξ) = 1 := by
    intro ξ h
    have h1 : M.v β.1 (algebraMap Ω F ξ) < 1 := (hV.ext _ _).trans_lt h.1
    have h2 : M.red β.1 (M.par β - algebraMap Ω F ξ) = M.red β.1 (M.par β) := by
      rw [hV.aux_eq_lem_5028 (v1 β).le h1.le, (hV.aux_sym_2057 _ _ h1.le).mpr h1, sub_zero]
    have h3 := (hV.aux_iff_lem_2068 (hV.aux_le_lem_7799 (v1 β).le h1.le)).mpr (h2 ▸ (hV.aux_iff_lem_2068 (v1 β).le).mp (v1 β))
    exact ⟨nz h3, by rw [aux_sym_4293 β ξ 1 h.2 (by rwa [one_smul]), one_smul, h2, (hM.par β).2.1]⟩
  have first : ∀ x, M.Over x β → M.aux_sym_7899 b.1 β (x.val (M.par β)) ∧
      x.aux_sym_61 (M.par β - algebraMap Ω F (x.val (M.par β))) = 1 := by
    intro x hx
    have hm : M.aux_sym_7899 b.1 β (x.val (M.par β)) := ⟨small β x hx, fun hβ => by
      obtain ⟨c, hc0, -, hxy⟩ := (hM.par β).2.2 hβ
      have hx' := M.aux_sym_5876.mpr hx
      have h1 := x.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 ((hM.par β).1.1 x hx) ((hM.par _).1.1 x hx')
      rw [hxy, x.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926] at h1
      rw [v2 β c hxy, h1, map_mul]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr (left_ne_zero_of_mul (h1 ▸ hc0))))
        (small _ x hx')⟩
    obtain ⟨a0, a1⟩ := one _ hm
    exact ⟨hm, le_antisymm (a1 ▸ M.aux_le_lem_6204 hC a0 (reg β _) hx)
      ((x.alg_hom_lem_99 hC ((hM.par β).1.1 x hx)).resolve_left a0)⟩
  refine ⟨first, fun ξ hξ => ?_, v1 β, fun hβ => ?_⟩
  · obtain ⟨a0, a1⟩ := one ξ hξ
    obtain ⟨y, hy, hy0⟩ : ∃ y, M.Over y β ∧ y.aux_sym_61 (M.par β - algebraMap Ω F ξ) ≠ 0 := by
      by_contra h
      have := (M.aux_iff_lem_1819 hC a0 (reg β ξ)).mpr fun x hx => not_not.mp fun h' => h ⟨x, hx, h'⟩
      omega
    have aux_sym_2778 := (reg β ξ y hy).resolve_left a0
    refine ⟨y, ⟨hy, y.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (.inr (by omega))⟩, ?_⟩
    rintro x ⟨hx, rfl⟩
    by_contra aux_sym_8036
    have x1 := (first x hx).2
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (s := {x, y}) (t := (hC.fld_2726 Ω F _ a0).toFinset)
      (f := fun z => if M.Over z β then z.aux_sym_61 (M.par β - algebraMap Ω F (x.val (M.par β))) else 0)
      (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · simp [x1]
        · simpa [Finset.mem_singleton.mp hz] using hy0)
      fun z _ _ => M.aux_le_lem_8855 (reg β _) a0 z
    rw [← M.sum_eq_lem_143 hC β a0, Finset.sum_pair aux_sym_8036, if_pos hx, if_pos hy] at hs
    omega
  · obtain ⟨c, hc0, hc, hxy⟩ := (hM.par β).2.2 hβ
    have h1 := v2 (S.aux_sym_2786 β) c (by rwa [S.aux_sym_5386, mul_comm])
    unfold AuxStruct121.aux_sym_272
    rw [h1, v2 β c hxy]
    exact ⟨(iff_of_nnreal_lem_11 ((map_ne_zero _).mpr hc0)).mpr hc, rfl⟩

end aux_sym_5167.AuxNs6291.aux_sym_141
