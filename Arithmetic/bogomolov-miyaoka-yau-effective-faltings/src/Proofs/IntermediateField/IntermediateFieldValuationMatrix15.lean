import Proofs.IntermediateField.IntermediateFieldValuationDerivation32
import Proofs.Galois.GaloisIntermediateFieldMatrixIff
import Proofs.IntermediateField.IntermediateFieldValuationMatrix14

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36 AuxNs3628
open scoped NNReal Classical Matrix

theorem aux_sym_5483 : auxDef_5575 := by
  intro k aux_sym_3262 h_step_41999 h_step_12801 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA
  set X := E.X with hX
  have hC := k.aux_sym_5632
  have hM : AuxNs6188 X b.1 M := hP.model
  have hpre := hM.pre
  have hF : AuxStruct299 X b.1 M := aux_lem_53 k hB X b M hM
  have hsub : P ⊆ S.aux_decl_114 := hP.sub
  have := hB.char
  have hb2 : b.1 2 = 1 := by
    have h := b.aux_eq_lem_84 (a := (2 : L)) two_ne_zero
    rwa [map_ofNat] at h
  have aux_sym_6647 : ∀ y, X.aux_sym_81 y 0 = 0 := fun y => by simpa using (hC.fld_2548 Ω F X y 0 0 0).2
  have := hC.fld_2430 Ω F
  choose! Y Y' h_step_32150 h_step_21084 h_step_1843 h_step_18346 h_step_6749 h_step_13586 using
    fun β (hβ : β ∈ P) => h_step_41999 L Ω F t hB X b S M hpre β (hsub hβ) _ (hA.width β hβ)
  obtain ⟨D, h_step_30864, hinj, hD⟩ := h_step_12801 L Ω F t hB hg X b S M hM
  have hx0 : X.x ≠ 0 := fun h => by
    have := X.hD
    rw [h, map_zero] at this
    exact zero_ne_one this
  set aux_sym_8053 := (hC.fld_2726 Ω F X.x hx0).toFinset with h_step_15048
  have h_step_28323 : ∀ y j, y ∉ aux_sym_8053 → E.aux_sym_260 y.R j = 0 := by
    intro y j hy
    have h0 : y.aux_sym_61 X.x = 0 := by simpa [aux_sym_8053] using hy
    have hmem : X.x ∈ y.R := (hC.aux_sym_1768 Ω F y X.x).2 (Or.inr h0.ge)
    exact ite_eq_left hmem
  set h_step_5545 := P.biUnion fun β => ({Y β, Y' β} : Finset (aux_sym_9762 Ω F)) with h_step_34918
  have h_step_2224 : ∀ y, y ∈ h_step_5545 ↔ ∃ β ∈ P, y = Y β ∨ y = Y' β := by
    intro y
    simp [h_step_5545]
  have h_step_16882 : ∀ y, y ∉ h_step_5545 → ∀ β ∈ P, y ≠ Y β ∧ y ≠ Y' β := fun y hy β hβ =>
    ⟨fun e => hy ((h_step_2224 y).2 ⟨β, hβ, Or.inl e⟩), fun e => hy ((h_step_2224 y).2 ⟨β, hβ, Or.inr e⟩)⟩
  have aux_sym_5010 : ∀ q ∈ X.R 2 0, ∀ y : aux_sym_9762 Ω F, y.aux_decl_218 (-(2 * X.K y)) q := by
    intro q hq y
    have := (hC.aux_sym_3971 Ω F _ q).1 hq y
    simpa [Frame.R] using this
  have hw0 : ∀ k, w k ≠ 0 := fun k h => by
    have h1 := hA.on.apply k
    simp only [h, inv_zero, zero_smul] at h1
    rw [hA.on.aux_eq_zero_lem_15] at h1
    exact zero_ne_one h1
  let ψ : Fin ρ → F →ₗ[Ω] Ω := fun j => ∑ y ∈ aux_sym_8053, linearMapDef_33 X hC y (E.aux_sym_260 y.R j) -
    ∑ β ∈ P, if j = io β then linearMapDef_33 X hC (Y β) (auxDef_2408 X M β) + linearMapDef_33 X hC (Y' β) (auxDef_2408 X M β) else 0
  have hψ : ∀ j q, ψ j q = ∑ y ∈ aux_sym_8053, X.aux_sym_81 y (E.aux_sym_260 y.R j * q) - ∑ β ∈ P,
      if j = io β then X.aux_sym_81 (Y β) (auxDef_2408 X M β * q) + X.aux_sym_81 (Y' β) (auxDef_2408 X M β * q) else 0 := by
    intro j q
    simp only [ψ, LinearMap.sub_apply, LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs <;> simp [aux_eq_lem_8075]
  have h_step_35907 : ∀ j k, ∑ y ∈ aux_sym_8053, X.aux_sym_81 y (E.aux_sym_260 y.R j * η k) = if j = k then 1 else 0 := by
    intro j k
    rw [← hE.dual j k, finsum_eq_sum_of_support_subset _ (s := aux_sym_8053) ?_]
    intro y hy
    by_contra h
    exact (Function.mem_support.1 hy) (by rw [h_step_28323 y j h, zero_mul, aux_sym_6647])
  have hbound : ∀ j k, b.1 (ψ j (η k)) ≤ b.1 (w k) := by
    intro j k
    rw [hψ, h_step_35907]
    by_cases hj : ∃ β ∈ P, io β = j
    · obtain ⟨β, hβ, rfl⟩ := hj
      have hsum : (∑ β' ∈ P, if io β = io β' then X.aux_sym_81 (Y β') (auxDef_2408 X M β' * η k) +
          X.aux_sym_81 (Y' β') (auxDef_2408 X M β' * η k) else 0) =
          X.aux_sym_81 (Y β) (auxDef_2408 X M β * η k) + X.aux_sym_81 (Y' β) (auxDef_2408 X M β * η k) := by
        rw [Finset.sum_eq_single_of_mem β hβ]
        · exact ite_eq_left rfl
        · intro β' hβ' aux_sym_8036
          exact ite_eq_right fun e => aux_sym_8036 (hA.inj hβ' hβ e.symm)
      rw [hsum]
      refine aux_le_lem_5236 X M hC hF hb2 (hsub hβ) (hw0 _) (h_step_21084 β hβ) (h_step_1843 β hβ) (h_step_13586 β hβ)
        (fun a ha h => (h_step_6749 β hβ a ha).1 h) (hw0 k) ?_ ?_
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
      have hsum : (∑ β ∈ P, if j = io β then X.aux_sym_81 (Y β) (auxDef_2408 X M β * η k) +
          X.aux_sym_81 (Y' β) (auxDef_2408 X M β * η k) else 0) = 0 :=
        Finset.sum_eq_zero fun β hβ => ite_eq_right fun e => hj β hβ e.symm
      rw [hsum, sub_zero]
      by_cases hk : j = k
      · subst hk
        rw [ite_eq_left rfl, hA.one j hj]
      · rw [ite_eq_right hk, map_zero]
        exact zero_le
  have h_step_1255 : ∀ j (q : X.R 2 0), b.1 ((ψ j).domRestrict (X.R 2 0) q) ≤ aux_sym_5384 X 2 b.1 q.1 := fun j q => by
    rw [LinearMap.domRestrict_apply]
    exact le_of_valuation_submodule_lem_3 b.1 _ hA.on (ψ j) (hbound j) (by rw [hE.span]; exact q.2)
  choose cs h_step_29430 hcs using fun j => hD ((ψ j).domRestrict (X.R 2 0)) (h_step_1255 j)
  have h_step_14553 : ∀ y (f g : F), X.aux_sym_81 y (f - g) = X.aux_sym_81 y f - X.aux_sym_81 y g := by
    intro y f g
    have e : f - g = f + algebraMap Ω F (-1) * g := by simp [sub_eq_add_neg]
    rw [e, (hC.fld_2548 Ω F X y _ _ 0).1, (hC.fld_2548 Ω F X y _ 0 (-1)).2]
    ring
  have hdisj : (P : Set S.aux_sym_10325).PairwiseDisjoint fun β => ({Y β, Y' β} : Finset (aux_sym_9762 Ω F)) := by
    intro β hβ β' hβ' aux_sym_8036
    refine Finset.disjoint_left.2 fun y hy hy' => ?_
    have ho : M.Over y β := by
      rcases Finset.mem_insert.1 hy with e | e
      · exact e ▸ h_step_21084 β hβ
      · exact (Finset.mem_singleton.1 e) ▸ h_step_1843 β hβ
    have ho' : M.Over y β' := by
      rcases Finset.mem_insert.1 hy' with e | e
      · exact e ▸ h_step_21084 β' hβ'
      · exact (Finset.mem_singleton.1 e) ▸ h_step_1843 β' hβ'
    rcases M.aux_sym_5340 ho ho' with e | e
    · exact aux_sym_8036 e.symm
    · exact hA.edge β hβ (e ▸ hβ')
  have h_step_53220 : ∀ y ∈ h_step_5545, M.sp y ∈ S.aux_decl_114 := by
    intro y hy
    obtain ⟨β, hβ, e⟩ := (h_step_2224 y).1 hy
    have ho : M.Over y β := by
      rcases e with e | e
      · exact e ▸ h_step_21084 β hβ
      · exact e ▸ h_step_1843 β hβ
    rcases ho with e | e
    · exact e ▸ hsub hβ
    · exact e ▸ S.aux_sym_1375.2 (hsub hβ)
  have h_step_43355 : Disjoint h_step_5545 D := Finset.disjoint_left.2 fun y hy h_step_27721 => h_step_30864 y h_step_27721 (h_step_53220 y hy)
  set aux_sym_8373 := aux_sym_8053 ∪ h_step_5545 ∪ D with aux_sym_10652
  have h_step_16983 : ∀ j, ∀ q ∈ X.R 2 0,
      ∑ y ∈ aux_sym_8373, X.aux_sym_81 y ((E.aux_sym_260 y.R j - aux_decl_489 X M P io D cs (M.sp y) j) * q) = 0 := by
    intro j q hq
    have h_step_55426 := aux_sym_5010 q hq
    simp only [sub_mul, h_step_14553, Finset.sum_sub_distrib]
    have h1 : ∑ y ∈ aux_sym_8373, X.aux_sym_81 y (E.aux_sym_260 y.R j * q) = ∑ y ∈ aux_sym_8053, X.aux_sym_81 y (E.aux_sym_260 y.R j * q) := by
      refine (Finset.sum_subset (fun y hy => ?_) fun y _ hy => ?_).symm
      · simp [aux_sym_8373, hy]
      · rw [h_step_28323 y j hy, zero_mul, aux_sym_6647]
    have h2 : ∑ y ∈ aux_sym_8373, X.aux_sym_81 y (aux_decl_489 X M P io D cs (M.sp y) j * q) =
        ∑ y ∈ h_step_5545 ∪ D, X.aux_sym_81 y (aux_decl_489 X M P io D cs (M.sp y) j * q) := by
      refine (Finset.sum_subset (fun y hy => ?_) fun y _ hy => ?_).symm
      · rcases Finset.mem_union.1 hy with h | h <;> simp [aux_sym_8373, h]
      · have h_step_18367 : y ∉ h_step_5545 := fun h => hy (Finset.mem_union_left _ h)
        have h_step_27721 : y ∉ D := fun h => hy (Finset.mem_union_right _ h)
        exact hC.fld_2770 Ω F X y _ (y.aux_lem_27824 (le_of_eq (by ring)) (y.aux_sym_1014 hC.aux_sym_7194
          (of_valuation_nnreal_lem_13 X M hC hF hsub cs h_step_18346 y (h_step_16882 y h_step_18367) h_step_27721 j) (h_step_55426 y)))
    have h3 : ∑ y ∈ D, X.aux_sym_81 y (aux_decl_489 X M P io D cs (M.sp y) j * q) = ψ j q := by
      have := hcs j ⟨q, hq⟩
      rw [LinearMap.domRestrict_apply] at this
      rw [this]
      exact Finset.sum_congr rfl fun y hy => eq_of_valuation_nnreal_lem_9 X M hC hF hsub h_step_30864 hinj cs hy j (h_step_55426 y)
    have h4 : ∑ y ∈ h_step_5545, X.aux_sym_81 y (aux_decl_489 X M P io D cs (M.sp y) j * q) = ∑ β ∈ P,
        if j = io β then X.aux_sym_81 (Y β) (auxDef_2408 X M β * q) + X.aux_sym_81 (Y' β) (auxDef_2408 X M β * q) else 0 := by
      rw [h_step_34918, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [Finset.sum_pair (h_step_32150 β hβ), eq_of_valuation_nnreal_lem_2 X M hC hF hsub hA.aux_sym_2786 h_step_30864 cs hβ (h_step_21084 β hβ) j (h_step_55426 _),
        eq_of_valuation_nnreal_lem_2 X M hC hF hsub hA.aux_sym_2786 h_step_30864 cs hβ (h_step_1843 β hβ) j (h_step_55426 _)]
      split_ifs <;> simp
    rw [h1, h2, Finset.sum_union h_step_43355, h3, h4, hψ]
    ring
  have hR : X.R 1 (-(-X.K)) = X.R 2 0 := by
    simp only [Frame.R, neg_neg, one_smul, two_smul, add_zero]
  have hf : ∀ j, ∃ f : F, ∀ y : aux_sym_9762 Ω F, y.aux_decl_218 (X.K y) (f - (E.aux_sym_260 y.R j - aux_decl_489 X M P io D cs (M.sp y) j)) := by
    intro j
    obtain ⟨f, aux_sym_7472, hout⟩ := (hC.aux_sym_982 Ω F X (-X.K) aux_sym_8373
      (fun y => E.aux_sym_260 y.R j - aux_decl_489 X M P io D cs (M.sp y) j)).2 fun q hq => h_step_16983 j q (hR ▸ hq)
    refine ⟨f, fun y => ?_⟩
    by_cases hy : y ∈ aux_sym_8373
    · simpa using aux_sym_7472 y hy
    · have hyx : y ∉ aux_sym_8053 := fun h => hy (by simp [aux_sym_8373, h])
      have h_step_18367 : y ∉ h_step_5545 := fun h => hy (by simp [aux_sym_8373, h])
      have h_step_27721 : y ∉ D := fun h => hy (by simp [aux_sym_8373, h])
      rw [h_step_28323 y j hyx, zero_sub, sub_neg_eq_add]
      exact hC.aux_sym_3120 Ω F y _ _ _ (by simpa using hout y hy)
        (of_valuation_nnreal_lem_13 X M hC hF hsub cs h_step_18346 y (h_step_16882 y h_step_18367) h_step_27721 j)
  choose f hf using hf
  refine ⟨f, fun β j => f j + aux_decl_489 X M P io D cs β j, ⟨?_, ?_, ?_⟩⟩
  ·
    intro β y hy j
    have hg0 := hF.aux_sym_7960 β
    have hinv : y.aux_decl_218 (-(X.K y)) (M.gen X β)⁻¹ := by
      rw [y.aux_iff_lem_967 (inv_ne_zero hg0), y.aux_eq_lem_15486 hC.aux_sym_7194 hg0, hF.aux_sym_1281 β y hy]
    have hsplit : (E.aux_sym_260 y.R j - (f j + aux_decl_489 X M P io D cs β j)) / M.gen X β =
        -(f j - (E.aux_sym_260 y.R j - aux_decl_489 X M P io D cs (M.sp y) j)) * (M.gen X β)⁻¹ +
          (aux_decl_489 X M P io D cs (M.sp y) j - aux_decl_489 X M P io D cs β j) / M.gen X β := by
      field_simp
      ring
    rw [hsplit]
    refine hC.aux_sym_3120 Ω F y _ _ _ ?_ ?_
    · have := y.aux_sym_1014 hC.aux_sym_7194 (y.aux_sym_7075 hC.aux_sym_7194 (hf j y)) hinv
      simpa using this
    · rcases M.aux_sym_5340 hy (M.aux_sym_9276 y) with e | e
      · rw [e, sub_self, zero_div]
        exact y.aux_sym_10205 _
      · rw [e, eq_of_finset_lem_332 X M hsub hA.aux_sym_2786 h_step_30864 cs hF.node β j, add_sub_cancel_left]
        split_ifs with h
        · have h_step_29713 : β ∈ S.aux_decl_114 := h.1.elim (fun h => hsub h) fun h => S.aux_sym_1375.1 (hsub h)
          obtain ⟨-, hx, hy', -⟩ := hF.node β h_step_29713
          have hxy := mul_ne_zero hx hy'
          have e2 : M.gen X β / (M.par β * M.par (S.aux_sym_2786 β)) / M.gen X β = (M.par β * M.par (S.aux_sym_2786 β))⁻¹ := by
            field_simp
          rw [e2, y.aux_iff_lem_967 (inv_ne_zero hxy), y.aux_eq_lem_15486 hC.aux_sym_7194 hxy, hC.aux_sym_7194 Ω F y _ _ hx hy',
            hF.clear β h_step_29713 y hy, hF.clear _ (S.aux_sym_1375.2 h_step_29713) y (M.aux_sym_5876.2 hy)]
          simp
        · rw [zero_div]
          exact y.aux_sym_10205 _
  ·
    intro β j
    rw [add_sub_cancel_left]
    unfold aux_decl_489
    rw [add_div]
    refine (M.v β.1).map_add_le ?_ ?_
    · split_ifs with h
      · have h_step_29713 : β ∈ S.aux_decl_114 := h.1.elim (fun h => hsub h) fun h => S.aux_sym_1375.1 (hsub h)
        obtain ⟨-, hx, -, hxy⟩ := hF.node β h_step_29713
        have e2 : auxDef_2408 X M β / M.gen X β = (M.par β * (M.par β - M.par (S.aux_sym_2786 β)))⁻¹ := by
          unfold auxDef_2408
          have := hF.aux_sym_7960 β
          field_simp
        rw [e2, map_inv₀, map_mul, hF.fld_58 β,
          Valuation.map_sub_eq_of_lt_left _ (by rw [hF.fld_58 β]; exact hF.fld_2843 β h_step_29713), hF.fld_58 β]
        simp
      · rw [zero_div, map_zero]
        exact zero_le
    · rw [algHomFinsetSumDef_2, Finset.sum_div]
      refine (M.v β.1).map_sum_le fun y hy => ?_
      obtain ⟨-, aux_sym_2720⟩ := Finset.mem_filter.1 hy
      have h_step_18509 : M.Over y β := by
        rw [← aux_sym_2720]
        exact M.aux_sym_9276 y
      have hlt : M.v β.1 (algebraMap Ω F (y.val (M.par β))) < M.v β.1 (M.par β) := by
        rw [hF.ext, hF.fld_58 β]
        exact hF.mid β y h_step_18509
      have hz : M.v β.1 (M.par β - algebraMap Ω F (y.val (M.par β))) = 1 := by
        rw [Valuation.map_sub_eq_of_lt_left _ hlt, hF.fld_58 β]
      have h_step_18726 : M.par β - algebraMap Ω F (y.val (M.par β)) ≠ 0 := fun h => by
        rw [h, map_zero] at hz
        exact zero_ne_one hz
      have e2 : algebraMap Ω F (cs j y) * (M.gen X β / (M.par β - algebraMap Ω F (y.val (M.par β)))) /
          M.gen X β = algebraMap Ω F (cs j y) * (M.par β - algebraMap Ω F (y.val (M.par β)))⁻¹ := by
        have := hF.aux_sym_7960 β
        field_simp
      rw [e2, map_mul, map_inv₀, hz, inv_one, mul_one, hF.ext]
      exact h_step_29430 j y
  ·
    intro β j
    rw [eq_of_finset_lem_332 X M hsub hA.aux_sym_2786 h_step_30864 cs hF.node β j]
    ring

end aux_sym_5167.AuxNs6225.AuxNs18
