import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred8
import Proofs.ArtinGalois.ArtinGaloisNs2Le4
import Proofs.ArtinGalois.ArtinGaloisNs1622CoreArithmetic758

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12 ArtinGaloisNs1622
open scoped NNReal Classical Matrix

theorem artin_galois_eq_lem_4990 : IsMatrixLinearEqPred742 := by
  intro k abs_exists_lem_148 h_eq_hyp_7338 h_step_hyp_14516 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA
  set X := E.X with hX
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hM : IsModel X b.1 M := hP.model
  have hpre := hM.pre
  have hF : ConvexMeasureNs1966 X b.1 M := core_arithmetic_eq_lem_24 k hB X b M hM
  have hsub : P ⊆ S.convexMeasureDef_14 := hP.sub
  have := hB.char
  have hb2 : b.1 2 = 1 := by
    have h := b.core_arithmetic_le_lem_50 (a := (2 : L)) two_ne_zero
    rwa [map_ofNat] at h
  have witt_subspace_eq_zero_lem_174 : ∀ y, X.tensor_liouville_le_lem_2 y 0 = 0 := fun y => by simpa using (hC.val_fld_5768 Ω F X y 0 0 0).2
  have := hC.val_fld_5518 Ω F
  choose! Y Y' h_step_hyp_36436 h_step_hyp_23804 h_step_hyp_2136 h_mem_hyp_1488 h_step_hyp_7680 h_step_hyp_15382 using
    fun β (hβ : β ∈ P) => h_eq_hyp_7338 L Ω F t hB X b S M hpre β (hsub hβ) _ (hA.width β hβ)
  obtain ⟨D, h_exists_hyp_264, hinj, hD⟩ := h_step_hyp_14516 L Ω F t hB hg X b S M hM
  have hx0 : X.x ≠ 0 := fun h => by
    have := X.hD
    rw [h, map_zero] at this
    exact zero_ne_one this
  set CombinatoricsGraphNs800 := (hC.val_fld_6160 Ω F X.x hx0).toFinset with h_sum_hyp_82
  have h_step_hyp_32114 : ∀ y j, y ∉ CombinatoricsGraphNs800 → E.complexAnalyticDef_2 y.R j = 0 := by
    intro y j hy
    have h0 : y.nat_deg_exists_lem X.x = 0 := by simpa [CombinatoricsGraphNs800] using hy
    have hmem : X.x ∈ y.R := (hC.val_fld_892 Ω F y X.x).2 (Or.inr h0.ge)
    exact ite_eq_left hmem
  set h_sum_mem_hyp_12 := P.biUnion fun β => ({Y β, Y' β} : Finset (Place Ω F)) with h_le_hyp_9800
  have h_iff_hyp_8 : ∀ y, y ∈ h_sum_mem_hyp_12 ↔ ∃ β ∈ P, y = Y β ∨ y = Y' β := by
    intro y
    simp [h_sum_mem_hyp_12]
  have h_ne_hyp_136 : ∀ y, y ∉ h_sum_mem_hyp_12 → ∀ β ∈ P, y ≠ Y β ∧ y ≠ Y' β := fun y hy β hβ =>
    ⟨fun e => hy ((h_iff_hyp_8 y).2 ⟨β, hβ, Or.inl e⟩), fun e => hy ((h_iff_hyp_8 y).2 ⟨β, hβ, Or.inr e⟩)⟩
  have norm_le_lem_540 : ∀ q ∈ X.R 2 0, ∀ y : Place Ω F, y.suppSumProdDef (-(2 * X.K y)) q := by
    intro q hq y
    have := (hC.val_fld_2362 Ω F _ q).1 hq y
    simpa [Frame.R] using this
  have hw0 : ∀ k, w k ≠ 0 := fun k h => by
    have h1 := hA.on.apply k
    simp only [h, inv_zero, zero_smul] at h1
    rw [hA.on.core_arithmetic_eq_zero_lem_6] at h1
    exact zero_ne_one h1
  let ψ : Fin ρ → F →ₗ[Ω] Ω := fun j => ∑ y ∈ CombinatoricsGraphNs800, coreArithmeticDef_758 X hC y (E.complexAnalyticDef_2 y.R j) -
    ∑ β ∈ P, if j = io β then coreArithmeticDef_758 X hC (Y β) (artinGaloisDef_314 X M β) + coreArithmeticDef_758 X hC (Y' β) (artinGaloisDef_314 X M β) else 0
  have hψ : ∀ j q, ψ j q = ∑ y ∈ CombinatoricsGraphNs800, X.tensor_liouville_le_lem_2 y (E.complexAnalyticDef_2 y.R j * q) - ∑ β ∈ P,
      if j = io β then X.tensor_liouville_le_lem_2 (Y β) (artinGaloisDef_314 X M β * q) + X.tensor_liouville_le_lem_2 (Y' β) (artinGaloisDef_314 X M β * q) else 0 := by
    intro j q
    simp only [ψ, LinearMap.sub_apply, LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs <;> simp [submodule_le_lem_134]
  have h_sum_hyp_218 : ∀ j k, ∑ y ∈ CombinatoricsGraphNs800, X.tensor_liouville_le_lem_2 y (E.complexAnalyticDef_2 y.R j * η k) = if j = k then 1 else 0 := by
    intro j k
    rw [← hE.dual j k, finsum_eq_sum_of_support_subset _ (s := CombinatoricsGraphNs800) ?_]
    intro y hy
    by_contra h
    exact (Function.mem_support.1 hy) (by rw [h_step_hyp_32114 y j h, zero_mul, witt_subspace_eq_zero_lem_174])
  have hbound : ∀ j k, b.1 (ψ j (η k)) ≤ b.1 (w k) := by
    intro j k
    rw [hψ, h_sum_hyp_218]
    by_cases hj : ∃ β ∈ P, io β = j
    · obtain ⟨β, hβ, rfl⟩ := hj
      have hsum : (∑ β' ∈ P, if io β = io β' then X.tensor_liouville_le_lem_2 (Y β') (artinGaloisDef_314 X M β' * η k) +
          X.tensor_liouville_le_lem_2 (Y' β') (artinGaloisDef_314 X M β' * η k) else 0) =
          X.tensor_liouville_le_lem_2 (Y β) (artinGaloisDef_314 X M β * η k) + X.tensor_liouville_le_lem_2 (Y' β) (artinGaloisDef_314 X M β * η k) := by
        rw [Finset.sum_eq_single_of_mem β hβ]
        · exact ite_eq_left rfl
        · intro β' hβ' coeff_ne_zero_of_val_lem
          exact ite_eq_right fun e => coeff_ne_zero_of_val_lem (hA.inj hβ' hβ e.symm)
      rw [hsum]
      refine core_arithmetic_le_lem_3424 X M hC hF hb2 (hsub hβ) (hw0 _) (h_step_hyp_23804 β hβ) (h_step_hyp_2136 β hβ) (h_step_hyp_15382 β hβ)
        (fun a ha h => (h_step_hyp_7680 β hβ a ha).1 h) (hw0 k) ?_ ?_
      · by_cases hk : io β = k
        · exact Or.inr ⟨by rw [hk], ite_eq_left hk⟩
        · exact Or.inl (ite_eq_right hk)
      · obtain ⟨a, ha, a', ha', he⟩ := hA.value β hβ k
        refine ⟨a, ha, a', ha', ?_⟩
        rw [← he]
        congr 1
        by_cases hk : io β = k
        · simp [hk]
        · simp [hk, Ne.symm hk]
    · simp only [not_exists, not_and] at hj
      have hsum : (∑ β ∈ P, if j = io β then X.tensor_liouville_le_lem_2 (Y β) (artinGaloisDef_314 X M β * η k) +
          X.tensor_liouville_le_lem_2 (Y' β) (artinGaloisDef_314 X M β * η k) else 0) = 0 :=
        Finset.sum_eq_zero fun β hβ => ite_eq_right fun e => hj β hβ e.symm
      rw [hsum, sub_zero]
      by_cases hk : j = k
      · subst hk
        rw [ite_eq_left rfl, hA.one j hj]
      · rw [ite_eq_right hk, map_zero]
        exact zero_le
  have h_eq_hyp_188 : ∀ j (q : X.R 2 0), b.1 ((ψ j).domRestrict (X.R 2 0) q) ≤ IsAbsExistsPred188 X 2 b.1 q.1 := fun j q => by
    rw [LinearMap.domRestrict_apply]
    exact artin_galois_le_of_submodule_lem_10 b.1 _ hA.on (ψ j) (hbound j) (by rw [hE.span]; exact q.2)
  choose cs h_le_hyp_8200 hcs using fun j => hD ((ψ j).domRestrict (X.R 2 0)) (h_eq_hyp_188 j)
  have h_step_hyp_16522 : ∀ y (f g : F), X.tensor_liouville_le_lem_2 y (f - g) = X.tensor_liouville_le_lem_2 y f - X.tensor_liouville_le_lem_2 y g := by
    intro y f g
    have e : f - g = f + algebraMap Ω F (-1) * g := by simp [sub_eq_add_neg]
    rw [e, (hC.val_fld_5768 Ω F X y _ _ 0).1, (hC.val_fld_5768 Ω F X y _ 0 (-1)).2]
    ring
  have hdisj : (P : Set S.CoreArithmeticNs3758).PairwiseDisjoint fun β => ({Y β, Y' β} : Finset (Place Ω F)) := by
    intro β hβ β' hβ' coeff_ne_zero_of_val_lem
    refine Finset.disjoint_left.2 fun y hy hy' => ?_
    have ho : M.Over y β := by
      rcases Finset.mem_insert.1 hy with e | e
      · exact e ▸ h_step_hyp_23804 β hβ
      · exact (Finset.mem_singleton.1 e) ▸ h_step_hyp_2136 β hβ
    have ho' : M.Over y β' := by
      rcases Finset.mem_insert.1 hy' with e | e
      · exact e ▸ h_step_hyp_23804 β' hβ'
      · exact (Finset.mem_singleton.1 e) ▸ h_step_hyp_2136 β' hβ'
    rcases M.witt_subspace_eq_lem_1676 ho ho' with e | e
    · exact coeff_ne_zero_of_val_lem e.symm
    · exact hA.edge β hβ (e ▸ hβ')
  have h_mem_hyp_4142 : ∀ y ∈ h_sum_mem_hyp_12, M.sp y ∈ S.convexMeasureDef_14 := by
    intro y hy
    obtain ⟨β, hβ, e⟩ := (h_iff_hyp_8 y).1 hy
    have ho : M.Over y β := by
      rcases e with e | e
      · exact e ▸ h_step_hyp_23804 β hβ
      · exact e ▸ h_step_hyp_2136 β hβ
    rcases ho with e | e
    · exact e ▸ hsub hβ
    · exact e ▸ S.artin_galois_ne_zero_lem_92.2 (hsub hβ)
  have h_disjoint_hyp_34 : Disjoint h_sum_mem_hyp_12 D := Finset.disjoint_left.2 fun y hy h_mem_hyp_2138 => h_exists_hyp_264 y h_mem_hyp_2138 (h_mem_hyp_4142 y hy)
  set CoreArithmeticNs3092 := CombinatoricsGraphNs800 ∪ h_sum_mem_hyp_12 ∪ D with val_fld_6544
  have h_mem_hyp_1392 : ∀ j, ∀ q ∈ X.R 2 0,
      ∑ y ∈ CoreArithmeticNs3092, X.tensor_liouville_le_lem_2 y ((E.complexAnalyticDef_2 y.R j - IsWittProdEqZeroPred X M P io D cs (M.sp y) j) * q) = 0 := by
    intro j q hq
    have h_step_hyp_62604 := norm_le_lem_540 q hq
    simp only [sub_mul, h_step_hyp_16522, Finset.sum_sub_distrib]
    have h1 : ∑ y ∈ CoreArithmeticNs3092, X.tensor_liouville_le_lem_2 y (E.complexAnalyticDef_2 y.R j * q) = ∑ y ∈ CombinatoricsGraphNs800, X.tensor_liouville_le_lem_2 y (E.complexAnalyticDef_2 y.R j * q) := by
      refine (Finset.sum_subset (fun y hy => ?_) fun y _ hy => ?_).symm
      · simp [CoreArithmeticNs3092, hy]
      · rw [h_step_hyp_32114 y j hy, zero_mul, witt_subspace_eq_zero_lem_174]
    have h2 : ∑ y ∈ CoreArithmeticNs3092, X.tensor_liouville_le_lem_2 y (IsWittProdEqZeroPred X M P io D cs (M.sp y) j * q) =
        ∑ y ∈ h_sum_mem_hyp_12 ∪ D, X.tensor_liouville_le_lem_2 y (IsWittProdEqZeroPred X M P io D cs (M.sp y) j * q) := by
      refine (Finset.sum_subset (fun y hy => ?_) fun y _ hy => ?_).symm
      · rcases Finset.mem_union.1 hy with h | h <;> simp [CoreArithmeticNs3092, h]
      · have h_le_hyp_5110 : y ∉ h_sum_mem_hyp_12 := fun h => hy (Finset.mem_union_left _ h)
        have h_mem_hyp_2138 : y ∉ D := fun h => hy (Finset.mem_union_right _ h)
        exact hC.val_fld_6264 Ω F X y _ (y.sum_mem_lem_1812 (le_of_eq (by ring)) (y.matrix_linear_le_lem_176 hC.val_eq_lem_308
          (artin_galois_prop_lem_2642 X M hC hF hsub cs h_mem_hyp_1488 y (h_ne_hyp_136 y h_le_hyp_5110) h_mem_hyp_2138 j) (h_step_hyp_62604 y)))
    have h3 : ∑ y ∈ D, X.tensor_liouville_le_lem_2 y (IsWittProdEqZeroPred X M P io D cs (M.sp y) j * q) = ψ j q := by
      have := hcs j ⟨q, hq⟩
      rw [LinearMap.domRestrict_apply] at this
      rw [this]
      exact Finset.sum_congr rfl fun y hy => artin_galois_eq_lem_1824 X M hC hF hsub h_exists_hyp_264 hinj cs hy j (h_step_hyp_62604 y)
    have h4 : ∑ y ∈ h_sum_mem_hyp_12, X.tensor_liouville_le_lem_2 y (IsWittProdEqZeroPred X M P io D cs (M.sp y) j * q) = ∑ β ∈ P,
        if j = io β then X.tensor_liouville_le_lem_2 (Y β) (artinGaloisDef_314 X M β * q) + X.tensor_liouville_le_lem_2 (Y' β) (artinGaloisDef_314 X M β * q) else 0 := by
      rw [h_le_hyp_9800, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [Finset.sum_pair (h_step_hyp_36436 β hβ), artin_galois_eq_lem_140 X M hC hF hsub hA.matrix_linear_eq_lem_3368 h_exists_hyp_264 cs hβ (h_step_hyp_23804 β hβ) j (h_step_hyp_62604 _),
        artin_galois_eq_lem_140 X M hC hF hsub hA.matrix_linear_eq_lem_3368 h_exists_hyp_264 cs hβ (h_step_hyp_2136 β hβ) j (h_step_hyp_62604 _)]
      split_ifs <;> simp
    rw [h1, h2, Finset.sum_union h_disjoint_hyp_34, h3, h4, hψ]
    ring
  have hR : X.R 1 (-(-X.K)) = X.R 2 0 := by
    simp only [Frame.R, neg_neg, one_smul, two_smul, add_zero]
  have hf : ∀ j, ∃ f : F, ∀ y : Place Ω F, y.suppSumProdDef (X.K y) (f - (E.complexAnalyticDef_2 y.R j - IsWittProdEqZeroPred X M P io D cs (M.sp y) j)) := by
    intro j
    obtain ⟨f, core_arithmetic_prop_lem_2620, hout⟩ := (hC.core_arithmetic_eq_lem_1738 Ω F X (-X.K) CoreArithmeticNs3092
      (fun y => E.complexAnalyticDef_2 y.R j - IsWittProdEqZeroPred X M P io D cs (M.sp y) j)).2 fun q hq => h_mem_hyp_1392 j q (hR ▸ hq)
    refine ⟨f, fun y => ?_⟩
    by_cases hy : y ∈ CoreArithmeticNs3092
    · simpa using core_arithmetic_prop_lem_2620 y hy
    · have hyx : y ∉ CombinatoricsGraphNs800 := fun h => hy (by simp [CoreArithmeticNs3092, h])
      have h_le_hyp_5110 : y ∉ h_sum_mem_hyp_12 := fun h => hy (by simp [CoreArithmeticNs3092, h])
      have h_mem_hyp_2138 : y ∉ D := fun h => hy (by simp [CoreArithmeticNs3092, h])
      rw [h_step_hyp_32114 y j hyx, zero_sub, sub_neg_eq_add]
      exact hC.artinGaloisDef_482 Ω F y _ _ _ (by simpa using hout y hy)
        (artin_galois_prop_lem_2642 X M hC hF hsub cs h_mem_hyp_1488 y (h_ne_hyp_136 y h_le_hyp_5110) h_mem_hyp_2138 j)
  choose f hf using hf
  refine ⟨f, fun β j => f j + IsWittProdEqZeroPred X M P io D cs β j, ⟨?_, ?_, ?_⟩⟩
  ·
    intro β y hy j
    have hg0 := hF.MvpolyPolyCardStruct48 β
    have hinv : y.suppSumProdDef (-(X.K y)) (M.gen X β)⁻¹ := by
      rw [y.matrix_linear_iff_lem_570 (inv_ne_zero hg0), y.artin_galois_eq_lem_9850 hC.val_eq_lem_308 hg0, hF.complex_analytic_eq_lem_98 β y hy]
    have hsplit : (E.complexAnalyticDef_2 y.R j - (f j + IsWittProdEqZeroPred X M P io D cs β j)) / M.gen X β =
        -(f j - (E.complexAnalyticDef_2 y.R j - IsWittProdEqZeroPred X M P io D cs (M.sp y) j)) * (M.gen X β)⁻¹ +
          (IsWittProdEqZeroPred X M P io D cs (M.sp y) j - IsWittProdEqZeroPred X M P io D cs β j) / M.gen X β := by
      field_simp
      ring
    rw [hsplit]
    refine hC.artinGaloisDef_482 Ω F y _ _ _ ?_ ?_
    · have := y.matrix_linear_le_lem_176 hC.val_eq_lem_308 (y.matrix_linear_eq_lem_9004 hC.val_eq_lem_308 (hf j y)) hinv
      simpa using this
    · rcases M.witt_subspace_eq_lem_1676 hy (M.core_arithmetic_iff_lem_880 y) with e | e
      · rw [e, sub_self, zero_div]
        exact y.matrix_linear_le_lem_2294 _
      · rw [e, artin_galois_mem_lem_1082 X M hsub hA.matrix_linear_eq_lem_3368 h_exists_hyp_264 cs hF.node β j, add_sub_cancel_left]
        split_ifs with h
        · have h_le_hyp_8284 : β ∈ S.convexMeasureDef_14 := h.1.elim (fun h => hsub h) fun h => S.artin_galois_ne_zero_lem_92.1 (hsub h)
          obtain ⟨-, hx, hy', -⟩ := hF.node β h_le_hyp_8284
          have hxy := mul_ne_zero hx hy'
          have e2 : M.gen X β / (M.par β * M.par (S.matrix_linear_eq_lem_3368 β)) / M.gen X β = (M.par β * M.par (S.matrix_linear_eq_lem_3368 β))⁻¹ := by
            field_simp
          rw [e2, y.matrix_linear_iff_lem_570 (inv_ne_zero hxy), y.artin_galois_eq_lem_9850 hC.val_eq_lem_308 hxy, hC.val_eq_lem_308 Ω F y _ _ hx hy',
            hF.clear β h_le_hyp_8284 y hy, hF.clear _ (S.artin_galois_ne_zero_lem_92.2 h_le_hyp_8284) y (M.core_arithmetic_iff_lem_572.2 hy)]
          simp
        · rw [zero_div]
          exact y.matrix_linear_le_lem_2294 _
  ·
    intro β j
    rw [add_sub_cancel_left]
    unfold IsWittProdEqZeroPred
    rw [add_div]
    refine (M.v β.1).map_add_le ?_ ?_
    · split_ifs with h
      · have h_le_hyp_8284 : β ∈ S.convexMeasureDef_14 := h.1.elim (fun h => hsub h) fun h => S.artin_galois_ne_zero_lem_92.1 (hsub h)
        obtain ⟨-, hx, -, hxy⟩ := hF.node β h_le_hyp_8284
        have e2 : artinGaloisDef_314 X M β / M.gen X β = (M.par β * (M.par β - M.par (S.matrix_linear_eq_lem_3368 β)))⁻¹ := by
          unfold artinGaloisDef_314
          have := hF.MvpolyPolyCardStruct48 β
          field_simp
        rw [e2, map_inv₀, map_mul, hF.prop_fld_42 β,
          Valuation.map_sub_eq_of_lt_left _ (by rw [hF.prop_fld_42 β]; exact hF.prop_fld_2282 β h_le_hyp_8284), hF.prop_fld_42 β]
        simp
      · rw [zero_div, map_zero]
        exact zero_le
    · rw [sumDef_66, Finset.sum_div]
      refine (M.v β.1).map_sum_le fun y hy => ?_
      obtain ⟨-, mvpoly_poly_submodule_exists_lem_6⟩ := Finset.mem_filter.1 hy
      have h_mem_hyp_1504 : M.Over y β := by
        rw [← mvpoly_poly_submodule_exists_lem_6]
        exact M.core_arithmetic_iff_lem_880 y
      have hlt : M.v β.1 (algebraMap Ω F (y.val (M.par β))) < M.v β.1 (M.par β) := by
        rw [hF.ext, hF.prop_fld_42 β]
        exact hF.mid β y h_mem_hyp_1504
      have hz : M.v β.1 (M.par β - algebraMap Ω F (y.val (M.par β))) = 1 := by
        rw [Valuation.map_sub_eq_of_lt_left _ hlt, hF.prop_fld_42 β]
      have h_step_hyp_21172 : M.par β - algebraMap Ω F (y.val (M.par β)) ≠ 0 := fun h => by
        rw [h, map_zero] at hz
        exact zero_ne_one hz
      have e2 : algebraMap Ω F (cs j y) * (M.gen X β / (M.par β - algebraMap Ω F (y.val (M.par β)))) /
          M.gen X β = algebraMap Ω F (cs j y) * (M.par β - algebraMap Ω F (y.val (M.par β)))⁻¹ := by
        have := hF.MvpolyPolyCardStruct48 β
        field_simp
      rw [e2, map_mul, map_inv₀, hz, inv_one, mul_one, hF.ext]
      exact h_le_hyp_8200 j y
  ·
    intro β j
    rw [artin_galois_mem_lem_1082 X M hsub hA.matrix_linear_eq_lem_3368 h_exists_hyp_264 cs hF.node β j]
    ring

end Arithmetic2.Parshin.ArtinGaloisNs2
