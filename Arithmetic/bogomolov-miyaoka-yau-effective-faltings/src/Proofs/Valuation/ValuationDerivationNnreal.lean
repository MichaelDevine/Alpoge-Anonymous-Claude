import Proofs.Submodule.SubmoduleAlgHomEventuallyDefs
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.aux_sym_141

open Module
open scoped NNReal Classical

theorem aux_lem_28654 : auxDef_13572 := by
  intro G hS h_step_46992 h_step_8071 hR hVx
  have cl := G.aux_sym_5632
  suffices h : valuationNnrealDef_15 fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β, (∀ x, M.Over x β → x.aux_sym_61 (M.gen X β) = X.K x) ∧
      M.aux_sym_4658 X (-1) β.1 (M.gen X β) = 1 ∧ β.2.aux_sym_61 (M.aux_sym_8801 X (-1) (M.gen X β) β.1 / S.gen β) = 0 ∧
      (β ∈ S.aux_decl_114 → M.gen X (S.aux_sym_2786 β) = -M.gen X β ∧ β.2.aux_decl_218 1 (M.aux_sym_8801 X (-1) (M.gen X β) β.1 / S.gen β - 1)) by
    refine ⟨fun L Ω F _ _ _ _ _ _ t hB X b S M hM β => ?_, fun L Ω F _ _ _ _ _ _ t hB X b S M hM β =>
      (h L Ω F t hB X b S M hM β).2.2.2⟩
    obtain ⟨h1, h2, h3, h4⟩ := h L Ω F t hB X b S M hM β
    refine ⟨h1, h2, ?_, h3⟩
    by_cases hβ : β ∈ S.aux_decl_114
    · have := (h L Ω F t hB X b S M hM (S.aux_sym_2786 β)).2.1
      rwa [(h4 hβ).1, AuxStruct121.aux_sym_4658, neg_div, Valuation.map_neg] at this
    · rwa [S.aux_iff_lem_272.1 hβ]
  intro L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hV := hM.toAuxStruct159
  have basic : ∀ γ : S.aux_sym_10325, M.v γ.1 (X.D (M.par γ) / X.D (M.z γ.1)) = 1 := fun γ => by
    obtain ⟨h1, -, h2⟩ := hVx L Ω F t hB X b S M hM γ.1
    rw [map_div₀, (h1 _ (hM.par γ).1.2.1 fun c hc => ?_).2, div_self (by simpa using h2)]
    exact ((S.X γ.1).aux_ne_zero_lem_598 cl.fld_124 cl.aux_sym_4124 cl.fld_949 γ.2 (hM.par γ).2.1) (by simp [hc])
  have hD : ∀ γ : S.aux_sym_10325, X.D (M.par γ) ≠ 0 := fun γ h => by simpa [h] using basic γ
  obtain ⟨co, -, v1, -⟩ := h_step_46992 L Ω F t hB X b S M hM β
  have hx0 : M.par β ≠ 0 := fun h => by simp [h] at v1
  have hn : M.v β.1 (if β ∈ S.aux_decl_114 then M.par β else 1) = 1 := by split_ifs <;> simp [v1]
  have e : M.gen X β / X.D (M.z β.1) ^ (-1 : ℤ) =
      (if β ∈ S.aux_decl_114 then M.par β else 1) / (X.D (M.par β) / X.D (M.z β.1)) := by
    rw [AuxStruct121.gen, zpow_neg_one, div_inv_eq_mul, div_div_eq_mul_div, div_mul_eq_mul_div]
  have ho := (hM.par β).2.1
  have hu := β.2.aux_eq_lem_12895 cl.fld_1474
  have hu0 := β.2.aux_ne_zero_lem_266 cl.fld_1474
  have hr0 : M.red β.1 (M.par β) ≠ 0 := (hV.aux_iff_lem_2068 v1.le).1 v1
  obtain ⟨d1, aux_sym_5336⟩ := (S.X β.1).aux_ne_zero_lem_1183 cl.fld_124 cl.aux_sym_4124 cl.fld_949 cl.fld_1197 β.2 ho
  have hrf : M.aux_sym_8801 X (-1) (M.gen X β) β.1 =
      (if β ∈ S.aux_decl_114 then M.red β.1 (M.par β) else 1) / (S.X β.1).D (M.red β.1 (M.par β)) := by
    rw [AuxStruct121.aux_sym_8801, e, hV.aux_eq_lem_15086 hn.le (basic β), ← hR L Ω F t hB X b S M hM β.1 _ v1.le, AuxStruct121.aux_sym_8801, zpow_one]
    split_ifs <;> simp [hV.aux_lem_22769]
  obtain ⟨-, hcusp, hgen, -⟩ := hS L S
  have aux_sym_8036 : M.aux_sym_8801 X (-1) (M.gen X β) β.1 ≠ 0 := by
    rw [hrf]
    split_ifs <;> simp [hr0, d1]
  have h_step_26621 : β.2.aux_sym_61 (M.aux_sym_8801 X (-1) (M.gen X β) β.1 / S.gen β) = 0 := by
    rw [β.2.aux_eq_lem_10546 cl.aux_sym_7194 aux_sym_8036 (hgen β).1, (hgen β).2, hcusp, hrf, aux_sym_5336]
    split_ifs
    · rw [β.2.aux_eq_lem_10546 cl.aux_sym_7194 hr0 d1, ho]
      ring
    · rw [one_div, β.2.aux_eq_lem_15486 cl.aux_sym_7194 d1]
      ring
  refine ⟨fun x hx => ?_, by rw [AuxStruct121.aux_sym_4658, e, map_div₀, hn, basic, div_one], h_step_26621, fun hβ => ⟨?_, ?_⟩⟩
  · have := cl.fld_1197 Ω F X x _ (co x hx).2
    rw [map_sub, Derivation.map_algebraMap, sub_zero] at this
    rw [this, AuxStruct121.gen]
    split_ifs with hβ
    · rw [x.aux_eq_lem_10546 cl.aux_sym_7194 hx0 (hD β), (h_step_8071 L Ω F t hB X b S M hM β).2.1 hβ x hx, zero_sub]
    · rw [one_div, x.aux_eq_lem_15486 cl.aux_sym_7194 (hD β)]
  · obtain ⟨c, -, -, hc⟩ := (hM.par β).2.2 hβ
    have := congrArg X.D hc
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, smul_eq_mul] at this
    rw [AuxStruct121.gen, AuxStruct121.gen, if_pos hβ, if_pos (S.aux_sym_1375.2 hβ), ← neg_div, div_eq_div_iff (hD _) (hD _)]
    linear_combination this
  · have h1 := cl.fld_1103 L _ (S.X β.1) β.2 _ hr0
    rw [cl.fld_1124 L _ (S.X β.1) β.2 _ _ hu (Or.inr (by rw [β.2.aux_eq_lem_10546 cl.aux_sym_7194 d1 hr0, ho, aux_sym_5336]; omega)), ho] at h1
    have h2 : (M.aux_sym_8801 X (-1) (M.gen X β) β.1 / S.gen β)⁻¹ = (S.X β.1).D (M.red β.1 (M.par β)) / M.red β.1 (M.par β) *
        β.2.aux_sym_350 / (S.X β.1).D β.2.aux_sym_350 := by
      rw [hrf, AuxNs5357.gen, if_pos hβ, if_pos hβ, inv_div, div_eq_mul_inv, inv_div]
      ring
    have h3 := β.2.alg_hom_lem_99 cl (β.2.aux_lem_32867 cl (div_ne_zero aux_sym_8036 (hgen β).1) h_step_26621)
    rw [congrArg β.2.val h2, h1, Int.cast_one, map_one] at h3
    simpa only [inv_inv] using β.2.aux_lem_28293 cl h3

end aux_sym_5167.AuxNs6291.aux_sym_141
