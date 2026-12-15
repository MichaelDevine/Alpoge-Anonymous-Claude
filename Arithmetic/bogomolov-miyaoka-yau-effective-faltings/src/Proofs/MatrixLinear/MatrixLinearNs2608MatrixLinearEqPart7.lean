import Proofs.MatrixLinear.CoreArithmeticNs3662CoreArithmeticNs3992
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608

open Module
open scoped Classical NNReal

theorem matrix_linear_eq_lem_10898 : IsArtinGaloisEqPred478 := by
  intro PolynomialRingsNs712 K convexMeasureDef_662 matrix_linear_exists_lem_470 mvpoly_poly_tot_deg_exists_lem_18 L Ω F _ _ _ _ _ _ t ht X b S M hP s G T Z y hs hG hT hg hn hy
  have cl := PolynomialRingsNs712.polynomial_rings_mem_of_has_deriv_deriv_lem
  have matrix_linear_eq_lem_4104 : ∀ β ∈ S.convexMeasureDef_14, M.IsPolynomialRingsExistsPred102 s G β ≠ 0 := fun β hβ => by
    have : M.v β.1 ((s β.1)⁻¹ • G β) = 1 := by
      rw [hP.toCoreArithmeticNs1792.core_arithmetic_le_lem_834, (hG β hβ).2, map_inv₀, inv_mul_cancel₀ (by simpa using hs _)]
    exact (hP.toCoreArithmeticNs1792.core_arithmetic_iff_lem_1046 this.le).1 this
  have ex : ∀ i, ∃ E : SchemesCurvesNs8 L (S.K i), (∀ P, ⟨i, P⟩ ∈ S.convexMeasureDef_14 → E P = P.nat_deg_exists_lem (M.IsPolynomialRingsExistsPred102 s G ⟨i, P⟩)) ∧
      (∀ P, ⟨i, P⟩ ∉ S.convexMeasureDef_14 → (i ∈ T ∨ ⟨i, P⟩ ∈ Z → E P = 0) ∧ P.suppSumProdDef (-E P) (y i)) ∧
      (i ∉ T → S.d i < E.deg_ne_lem) := fun i => by
    obtain ⟨E, hE⟩ : ∃ E : SchemesCurvesNs8 L (S.K i), ∀ P, E P =
        if ⟨i, P⟩ ∈ S.convexMeasureDef_14 then P.nat_deg_exists_lem (M.IsPolynomialRingsExistsPred102 s G ⟨i, P⟩) else max 0 (-P.nat_deg_exists_lem (y i)) := by
      have fin : {P : Place L (S.K i) | P.nat_deg_exists_lem (y i) ≠ 0}.Finite := by
        by_cases h : y i = 0
        · simp [h, Place.artin_galois_eq_zero_lem_4]
        · exact cl.val_fld_6160 _ _ _ h
      refine ⟨_, SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ ((fin.union (S.convexMeasureDef_14.finite_toSet.preimage
        (sigma_mk_injective (β := fun i => Place L (S.K i)) (i := i)).injOn)).subset fun P hP => ?_)⟩
      rw [Function.mem_support] at hP
      split_ifs at hP with c
      exacts [Or.inr c, Or.inl fun h => hP (by simp [h])]
    have z : ∀ P, ⟨i, P⟩ ∉ S.convexMeasureDef_14 → i ∈ T ∨ ⟨i, P⟩ ∈ Z → E P = 0 := fun P h h' => by
      rw [hE, if_neg h]
      rcases hy _ h h' with c | c
      · simp [show y i = 0 from c, Place.artin_galois_eq_zero_lem_4]
      · exact max_eq_left (neg_nonpos.2 c)
    by_cases hi : i ∈ T
    · refine ⟨E, fun P h => by rw [hE, if_pos h], fun P h => ⟨z P h, Or.inr ?_⟩, fun h => absurd hi h⟩
      rw [hE, if_neg h]
      omega
    obtain ⟨Q, hQ, hQ'⟩ := (S.abs_prop_lem_68 cl.val_fld_5518 i).exists_notMem_finite
      (Z.finite_toSet.preimage (sigma_mk_injective (β := fun i => Place L (S.K i)) (i := i)).injOn)
    refine ⟨E + Finsupp.single Q (|S.d i - E.deg_ne_lem| + 1), fun P h => ?_, fun P h => ⟨fun h' => ?_, Or.inr ?_⟩,
      fun _ => ?_⟩
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne fun c : P = Q => hQ (c ▸ h), hE, if_pos h, add_zero]
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne fun c : P = Q => hQ' (c ▸ h'.resolve_left hi), z P h h', add_zero]
    · have := abs_nonneg (S.d i - E.deg_ne_lem)
      rw [Finsupp.add_apply, hE, if_neg h, Finsupp.single_apply]
      split_ifs <;> omega
    · have := le_abs_self (S.d i - E.deg_ne_lem)
      rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.deg_ne_lem.eq_1 (Finsupp.single _ _), Finsupp.sum_single_index rfl]
      omega
  choose E CoreArithmeticNs3744 E2 PolynomialRingsNs606 using ex
  obtain ⟨D, d1, d2, d3, core_arithmetic_le_lem_3474⟩ := mvpoly_poly_tot_deg_exists_lem_18 L Ω F t ht X b S M hP s G E hs fun β hβ =>
    ⟨(hG β hβ).1, (hG β hβ).2, (CoreArithmeticNs3744 _ _ hβ).symm⟩
  have e1 := convexMeasureDef_662 L S 1 E (M.IsPolynomialRingsExistsPred102 s G) T (one_mul 1) (fun β hβ => ⟨matrix_linear_eq_lem_4104 β hβ, (CoreArithmeticNs3744 _ _ hβ).symm⟩) hT (fun i hi => by
    convert hg i hi
    rw [SchemesCurvesNs8.deg_ne_lem, Finsupp.sum_of_support_subset _ (s := S.convexMeasureDef_14.preimage (Sigma.mk i) sigma_mk_injective.injOn)
      (fun P h => Finset.mem_preimage.2 (by_contra fun c => Finsupp.mem_support_iff.1 h ((E2 i P c).1 (Or.inl hi))))
      _ (by simp), Finset.sum_congr rfl fun P h => CoreArithmeticNs3744 i P (Finset.mem_preimage.1 h),
      Finset.sum_preimage' (Sigma.mk i) _ _ fun β : S.CoreArithmeticNs3758 => β.2.nat_deg_exists_lem (M.IsPolynomialRingsExistsPred102 s G β)]
    congr 1
    ext β
    simp [Set.range_sigmaMk]) PolynomialRingsNs606
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← d1, K.degree L Ω F t ht X b S M hP] at e1
  have e2 := cl.val_fld_1850 Ω F X D
  have matrix_linear_le_lem_2338 : ∀ (q : F) i, q * algebraMap Ω F (s i) = s i • q := fun q i => by rw [mul_comm, Algebra.smul_def]
  have fin : Module.Finite L (Submodule.span L (S.CoreArithmeticNs3992 1 E (M.IsPolynomialRingsExistsPred102 s G))) := by
    have : Module.Finite L (Submodule.pi Set.univ fun i => matrixDef_200 L (E i)) :=
      Module.Finite.iff_fg.2 (Submodule.fg_pi fun i => Module.Finite.iff_fg.1 (cl.val_fld_3990 _ _ _))
    exact Submodule.finiteDimensional_of_le (S₂ := Submodule.pi Set.univ fun i => matrixDef_200 L (E i))
      (Submodule.span_le.2 fun q hq i _ => hq.1 i)
  obtain ⟨a, ha, h⟩ := (matrix_linear_exists_lem_470 L Ω F t ht X b S M hP (fun i => algebraMap Ω F (s i)) (matrixDef_200 Ω D) _
    (fun h => hs S.pos.some (by simpa using congrFun h _)) (cl.val_fld_3990 _ _ _) fin fun q hq core_arithmetic_eq_lem_15176 => by
      simp only [matrix_linear_le_lem_2338] at core_arithmetic_eq_lem_15176 ⊢
      exact Submodule.subset_span (core_arithmetic_le_lem_3474 q hq core_arithmetic_eq_lem_15176)).2 (by omega) y (Submodule.subset_span
    ⟨fun i => (cl.val_fld_2362 _ _ _ _).2 fun P => by
      by_cases c : (⟨i, P⟩ : S.CoreArithmeticNs3758) ∈ S.convexMeasureDef_14
      · refine (eq_or_ne _ 0).imp_right fun h0 => ?_
        have := (hn _ c).1
        rw [Place.matrix_linear_iff_lem_570 _ (mul_ne_zero h0 (matrix_linear_eq_lem_4104 _ c)), cl.val_eq_lem_308 _ _ _ _ _ h0 (matrix_linear_eq_lem_4104 _ c)] at this
        rwa [CoreArithmeticNs3744 i P c, neg_le_iff_add_nonneg]
      · exact (E2 i P c).2, fun β hβ => by rw [one_mul, (hn β hβ).2]⟩)
  rw [cl.val_fld_2362] at ha
  refine ⟨a, by simpa only [matrix_linear_le_lem_2338] using h, fun β hβ x hx => ?_, fun β hβ h' x hx => ?_⟩
  · simpa using x.matrix_linear_le_lem_176 cl.val_eq_lem_308 (ha x) (Or.inr (d2 β hβ x hx).le)
  · obtain rfl : M.sp x = β := hx.elim id fun h => h.trans (S.core_arithmetic_iff_lem_156.1 hβ)
    simpa [d3 x hβ ((E2 _ _ hβ).1 h')] using ha x

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608
