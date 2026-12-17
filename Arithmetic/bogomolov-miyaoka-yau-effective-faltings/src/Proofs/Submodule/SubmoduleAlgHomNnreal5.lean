import Proofs.Valuation.ValuationMatrixDet
import Proofs.Valuation.ValuationAlgHomNnrealNeZero

namespace aux_sym_5167.AuxNs6291.AuxNs6143

open Module
open scoped Classical NNReal

theorem aux_lem_25773 : auxDef_2981 := by
  intro AuxStruct114 K aux_sym_8265 aux_sym_3555 aux_sym_5026 L Ω F _ _ _ _ _ _ t ht X b S M hP s G T Z y hs hG hT hg hn hy
  have cl := AuxStruct114.aux_sym_5632
  have aux_sym_3389 : ∀ β ∈ S.aux_decl_114, M.aux_sym_2528 s G β ≠ 0 := fun β hβ => by
    have : M.v β.1 ((s β.1)⁻¹ • G β) = 1 := by
      rw [hP.toAuxStruct159.aux_eq_lem_1998, (hG β hβ).2, map_inv₀, inv_mul_cancel₀ (by simpa using hs _)]
    exact (hP.toAuxStruct159.aux_iff_lem_2068 this.le).1 this
  have ex : ∀ i, ∃ E : AuxNs84 L (S.K i), (∀ P, ⟨i, P⟩ ∈ S.aux_decl_114 → E P = P.aux_sym_61 (M.aux_sym_2528 s G ⟨i, P⟩)) ∧
      (∀ P, ⟨i, P⟩ ∉ S.aux_decl_114 → (i ∈ T ∨ ⟨i, P⟩ ∈ Z → E P = 0) ∧ P.aux_decl_218 (-E P) (y i)) ∧
      (i ∉ T → S.d i < E.aux_sym_377) := fun i => by
    obtain ⟨E, hE⟩ : ∃ E : AuxNs84 L (S.K i), ∀ P, E P =
        if ⟨i, P⟩ ∈ S.aux_decl_114 then P.aux_sym_61 (M.aux_sym_2528 s G ⟨i, P⟩) else max 0 (-P.aux_sym_61 (y i)) := by
      have fin : {P : aux_sym_9762 L (S.K i) | P.aux_sym_61 (y i) ≠ 0}.Finite := by
        by_cases h : y i = 0
        · simp [h, aux_sym_9762.aux_sym_210]
        · exact cl.fld_2726 _ _ _ h
      refine ⟨_, AuxNs84.aux_eq_lem_7444 _ ((fin.union (S.aux_decl_114.finite_toSet.preimage
        (sigma_mk_injective (β := fun i => aux_sym_9762 L (S.K i)) (i := i)).injOn)).subset fun P hP => ?_)⟩
      rw [Function.mem_support] at hP
      split_ifs at hP with c
      exacts [Or.inr c, Or.inl fun h => hP (by simp [h])]
    have z : ∀ P, ⟨i, P⟩ ∉ S.aux_decl_114 → i ∈ T ∨ ⟨i, P⟩ ∈ Z → E P = 0 := fun P h h' => by
      rw [hE, if_neg h]
      rcases hy _ h h' with c | c
      · simp [show y i = 0 from c, aux_sym_9762.aux_sym_210]
      · exact max_eq_left (neg_nonpos.2 c)
    by_cases hi : i ∈ T
    · refine ⟨E, fun P h => by rw [hE, if_pos h], fun P h => ⟨z P h, Or.inr ?_⟩, fun h => absurd hi h⟩
      rw [hE, if_neg h]
      omega
    obtain ⟨Q, hQ, hQ'⟩ := (S.aux_lem_29640 cl.fld_2430 i).exists_notMem_finite
      (Z.finite_toSet.preimage (sigma_mk_injective (β := fun i => aux_sym_9762 L (S.K i)) (i := i)).injOn)
    refine ⟨E + Finsupp.single Q (|S.d i - E.aux_sym_377| + 1), fun P h => ?_, fun P h => ⟨fun h' => ?_, Or.inr ?_⟩,
      fun _ => ?_⟩
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne fun c : P = Q => hQ (c ▸ h), hE, if_pos h, add_zero]
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne fun c : P = Q => hQ' (c ▸ h'.resolve_left hi), z P h h', add_zero]
    · have := abs_nonneg (S.d i - E.aux_sym_377)
      rw [Finsupp.add_apply, hE, if_neg h, Finsupp.single_apply]
      split_ifs <;> omega
    · have := le_abs_self (S.d i - E.aux_sym_377)
      rw [AuxNs84.aux_lem_25787, AuxNs84.aux_sym_377.eq_1 (Finsupp.single _ _), Finsupp.sum_single_index rfl]
      omega
  choose E aux_sym_10280 E2 aux_sym_2639 using ex
  obtain ⟨D, d1, d2, d3, aux_sym_5663⟩ := aux_sym_5026 L Ω F t ht X b S M hP s G E hs fun β hβ =>
    ⟨(hG β hβ).1, (hG β hβ).2, (aux_sym_10280 _ _ hβ).symm⟩
  have e1 := aux_sym_8265 L S 1 E (M.aux_sym_2528 s G) T (one_mul 1) (fun β hβ => ⟨aux_sym_3389 β hβ, (aux_sym_10280 _ _ hβ).symm⟩) hT (fun i hi => by
    convert hg i hi
    rw [AuxNs84.aux_sym_377, Finsupp.sum_of_support_subset _ (s := S.aux_decl_114.preimage (Sigma.mk i) sigma_mk_injective.injOn)
      (fun P h => Finset.mem_preimage.2 (by_contra fun c => Finsupp.mem_support_iff.1 h ((E2 i P c).1 (Or.inl hi))))
      _ (by simp), Finset.sum_congr rfl fun P h => aux_sym_10280 i P (Finset.mem_preimage.1 h),
      Finset.sum_preimage' (Sigma.mk i) _ _ fun β : S.aux_sym_10325 => β.2.aux_sym_61 (M.aux_sym_2528 s G β)]
    congr 1
    ext β
    simp [Set.range_sigmaMk]) aux_sym_2639
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← d1, K.degree L Ω F t ht X b S M hP] at e1
  have e2 := cl.aux_sym_3234 Ω F X D
  have aux_sym_10448 : ∀ (q : F) i, q * algebraMap Ω F (s i) = s i • q := fun q i => by rw [mul_comm, Algebra.smul_def]
  have fin : Module.Finite L (Submodule.span L (S.AuxNs6868 1 E (M.aux_sym_2528 s G))) := by
    have : Module.Finite L (Submodule.pi Set.univ fun i => aux_sym_2217 L (E i)) :=
      Module.Finite.iff_fg.2 (Submodule.fg_pi fun i => Module.Finite.iff_fg.1 (cl.fld_1753 _ _ _))
    exact Submodule.finiteDimensional_of_le (S₂ := Submodule.pi Set.univ fun i => aux_sym_2217 L (E i))
      (Submodule.span_le.2 fun q hq i _ => hq.1 i)
  obtain ⟨a, ha, h⟩ := (aux_sym_3555 L Ω F t ht X b S M hP (fun i => algebraMap Ω F (s i)) (aux_sym_2217 Ω D) _
    (fun h => hs S.pos.some (by simpa using congrFun h _)) (cl.fld_1753 _ _ _) fin fun q hq aux_sym_6589 => by
      simp only [aux_sym_10448] at aux_sym_6589 ⊢
      exact Submodule.subset_span (aux_sym_5663 q hq aux_sym_6589)).2 (by omega) y (Submodule.subset_span
    ⟨fun i => (cl.aux_sym_3971 _ _ _ _).2 fun P => by
      by_cases c : (⟨i, P⟩ : S.aux_sym_10325) ∈ S.aux_decl_114
      · refine (eq_or_ne _ 0).imp_right fun h0 => ?_
        have := (hn _ c).1
        rw [aux_sym_9762.aux_iff_lem_967 _ (mul_ne_zero h0 (aux_sym_3389 _ c)), cl.aux_sym_7194 _ _ _ _ _ h0 (aux_sym_3389 _ c)] at this
        rwa [aux_sym_10280 i P c, neg_le_iff_add_nonneg]
      · exact (E2 i P c).2, fun β hβ => by rw [one_mul, (hn β hβ).2]⟩)
  rw [cl.aux_sym_3971] at ha
  refine ⟨a, by simpa only [aux_sym_10448] using h, fun β hβ x hx => ?_, fun β hβ h' x hx => ?_⟩
  · simpa using x.aux_sym_1014 cl.aux_sym_7194 (ha x) (Or.inr (d2 β hβ x hx).le)
  · obtain rfl : M.sp x = β := hx.elim id fun h => h.trans (S.aux_iff_lem_272.1 hβ)
    simpa [d3 x hβ ((E2 _ _ hβ).1 h')] using ha x

end aux_sym_5167.AuxNs6291.AuxNs6143
