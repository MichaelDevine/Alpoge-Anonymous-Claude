import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationRingHomAlgHomEq
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace IntermediateFieldFinrankNs10

variable {L K : Type} [Field L] [Field K] [Algebra L K] [AuxNs699 L K]

theorem aux_le_lem_5585 (D : AuxNs84 L K) (h : ∀ Q, 0 ≤ D Q) (P : aux_sym_9762 L K) : D P ≤ D.aux_sym_377 := by
  classical
  unfold AuxNs84.aux_sym_377 Finsupp.sum
  by_cases h0 : D P = 0
  · rw [h0]; exact Finset.sum_nonneg fun Q _ => h Q
  · exact Finset.single_le_sum (f := fun Q => D Q) (fun Q _ => h Q) (Finsupp.mem_support_iff.2 h0)

theorem eq_of_intermediate_field_alg_hom_lem_20 (σ : K ≃ₐ[L] K) (x : K) (hx : IntermediateField.adjoin L {x} = ⊤) (h : σ x = x) : σ = 1 := by
  have key : (σ : K →ₐ[L] K).comp (IntermediateField.adjoin L ({x} : Set K)).val =
      (IntermediateField.adjoin L ({x} : Set K)).val := by
    apply IntermediateField.adjoin_algHom_ext
    intro y hy
    have hy' : y = x := Set.mem_singleton_iff.1 hy
    subst hy'
    simpa using h
  ext a
  have ha : a ∈ IntermediateField.adjoin L {x} := by rw [hx]; trivial
  have := DFunLike.congr_fun key ⟨a, ha⟩
  rw [AlgEquiv.one_apply]
  simpa using this

theorem inj (φ : K ≃ₐ[L] K) (f : K) (hf : f ≠ 0) : φ f ≠ 0 :=
  fun h => hf (φ.injective (h.trans (map_zero φ).symm))

theorem aux_sym_9800 (hC : AuxNs2638) (h_step_16885 : AuxStruct247) (X : Frame L K) (P Q : aux_sym_9762 L K) (x : K)
    (hxP : P.aux_sym_61 x = 1) (hxQ : Q.aux_sym_61 x = -1) (hxR : ∀ R : aux_sym_9762 L K, R ≠ P → R ≠ Q → R.aux_sym_61 x = 0)
    (hgen : IntermediateField.adjoin L {x} = ⊤) (φ : K ≃ₐ[L] K) :
    (aux_sym_47 φ P = P → aux_sym_47 φ Q = Q → aux_sym_7321 φ P * aux_sym_7321 φ Q = 1) ∧ (aux_sym_47 φ P = Q → aux_sym_47 φ Q = P → φ ^ 2 = 1) := by
  obtain ⟨-, -, hA⟩ := h_step_16885 L K X
  have hbij := (hA φ φ).2.2.2.1
  have aux_sym_6778 := (hA φ φ).2.2.2.2.1
  have hM := hC.aux_sym_7194
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, P.aux_sym_210] at hxP
    exact absurd hxP (by norm_num)
  have h_step_46205 : φ x ≠ 0 := inj φ x hx0
  constructor
  · intro hP hQ
    have h_step_26621 : ∀ R : aux_sym_9762 L K, R.aux_sym_61 (φ x / x) = 0 := by
      intro R
      obtain ⟨R', rfl⟩ := hbij.2 R
      rw [(aux_sym_47 φ R').aux_eq_lem_10546 hM h_step_46205 hx0, (aux_sym_6778 R' x).1]
      by_cases h1 : R' = P
      · rw [h1, hP, sub_self]
      by_cases h2 : R' = Q
      · rw [h2, hQ, sub_self]
      have hne1 : aux_sym_47 φ R' ≠ P := fun h => h1 (hbij.1 (h.trans hP.symm))
      have hne2 : aux_sym_47 φ R' ≠ Q := fun h => h2 (hbij.1 (h.trans hQ.symm))
      rw [hxR R' h1 h2, hxR _ hne1 hne2, sub_self]
    obtain ⟨c, hc⟩ := hC.fld_1799 L K _ (fun R => Or.inr (h_step_26621 R).ge)
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, map_zero] at hc
      exact div_ne_zero h_step_46205 hx0 hc
    have aux_sym_10432 := (((hA φ φ).2.2.2.2.2.2 P hP).1 x hx0).2
    have h_step_41411 := (((hA φ φ).2.2.2.2.2.2 Q hQ).1 x hx0).2
    rw [hc, P.alg_hom_eq_lem_71 hM hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926, hxP, zpow_one] at aux_sym_10432
    rw [hc, Q.alg_hom_eq_lem_71 hM hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926, hxQ, zpow_neg_one] at h_step_41411
    have h_step_36931 : aux_sym_7321 φ Q ≠ 0 := by
      intro h
      rw [h, inv_zero] at h_step_41411
      exact hc0 h_step_41411
    rw [← aux_sym_10432, h_step_41411, inv_mul_cancel₀ h_step_36931]
  · intro hP hQ
    have h_step_26621 : ∀ R : aux_sym_9762 L K, R.aux_sym_61 (φ x * x) = 0 := by
      intro R
      obtain ⟨R', rfl⟩ := hbij.2 R
      rw [hM L K _ _ _ h_step_46205 hx0, (aux_sym_6778 R' x).1]
      by_cases h1 : R' = P
      · rw [h1, hP, hxP, hxQ]; norm_num
      by_cases h2 : R' = Q
      · rw [h2, hQ, hxP, hxQ]; norm_num
      have hne1 : aux_sym_47 φ R' ≠ P := fun h => h2 (hbij.1 (h.trans hQ.symm))
      have hne2 : aux_sym_47 φ R' ≠ Q := fun h => h1 (hbij.1 (h.trans hP.symm))
      rw [hxR R' h1 h2, hxR _ hne1 hne2]
      norm_num
    obtain ⟨c, hc⟩ := hC.fld_1799 L K _ (fun R => Or.inr (h_step_26621 R).ge)
    have hc0 : algebraMap L K c ≠ 0 := by rw [← hc]; exact mul_ne_zero h_step_46205 hx0
    have hφ : φ x = algebraMap L K c / x := eq_div_of_mul_eq hx0 hc
    have h2 : (φ ^ 2) x = x := by
      rw [pow_two, AlgEquiv.mul_apply, hφ, map_div₀, AlgEquiv.commutes, hφ]
      field_simp
    exact eq_of_intermediate_field_alg_hom_lem_20 (φ ^ 2) x hgen h2

theorem aux_sym_350 (hC : AuxNs2638) (X : Frame L K) (P Q : aux_sym_9762 L K) (x : K)
    (hxP : P.aux_sym_61 x = 1) (hxQ : Q.aux_sym_61 x = -1) (hxR : ∀ R : aux_sym_9762 L K, R ≠ P → R ≠ Q → R.aux_sym_61 x = 0)
    (R : aux_sym_9762 L K) (h_step_32953 : R ≠ P) (aux_sym_6679 : R ≠ Q) : X.K R = -R.aux_sym_61 (X.D x) := by
  have hM := hC.aux_sym_7194
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, P.aux_sym_210] at hxP
    exact absurd hxP (by norm_num)
  have h_step_35057 : ∀ R' : aux_sym_9762 L K, R' ≠ Q → R'.aux_decl_218 0 x := by
    intro R' hR'
    right
    by_cases h : R' = P
    · rw [h, hxP]; norm_num
    · rw [hxR R' h hR']
  obtain ⟨t, ht⟩ : ∃ t, t = x - algebraMap L K (R.val x) := ⟨_, rfl⟩
  have aux_sym_799 : R.aux_decl_218 1 t := by rw [ht]; exact R.aux_sym_1310 hC.aux_sym_7926 (h_step_35057 R aux_sym_6679)
  have aux_sym_9449 : t ≠ 0 := by
    intro h
    rw [ht, sub_eq_zero] at h
    by_cases hc : R.val x = 0
    · rw [hc, map_zero] at h; exact hx0 h
    · rw [h, hC.fld_124 L K P _ hc] at hxP; exact absurd hxP (by norm_num)
  have h_step_14367 : ∀ R' : aux_sym_9762 L K, R' ≠ Q → R'.aux_decl_218 0 t := fun R' h => by
    rw [ht]; exact R'.aux_sym_3675 hM hC.aux_sym_3120 (h_step_35057 R' h) (R'.aux_sym_1816 hC.fld_124 _)
  have h_step_19783 : Q.aux_decl_218 (-1) t := by
    rw [ht]
    exact Q.aux_sym_3675 hM hC.aux_sym_3120 (Or.inr (le_of_eq hxQ.symm)) (Q.aux_lem_27824 (by norm_num) (Q.aux_sym_1816 hC.fld_124 _))
  have hD0 : ∀ R', 0 ≤ (aux_decl_448 L t + Finsupp.single Q 1 : AuxNs84 L K) R' := by
    intro R'
    rw [Finsupp.add_apply, aux_sym_171 hC.fld_2726 aux_sym_9449, Finsupp.single_apply]
    by_cases h : R' = Q
    · rw [if_pos h.symm, h]
      have := (Q.aux_iff_lem_967 aux_sym_9449).1 h_step_19783
      omega
    · rw [if_neg (Ne.symm h)]
      have := (R'.aux_iff_lem_967 aux_sym_9449).1 (h_step_14367 R' h)
      omega
  have hs1 : AuxNs84.aux_sym_377 (Finsupp.single Q (1 : ℤ) : AuxNs84 L K) = 1 := by simp [AuxNs84.aux_sym_377]
  have hle := aux_le_lem_5585 _ hD0 R
  rw [AuxNs84.aux_lem_25787, hC.fld_2902 L K t aux_sym_9449, zero_add, hs1, Finsupp.add_apply, aux_sym_171 hC.fld_2726 aux_sym_9449,
    Finsupp.single_apply, if_neg (Ne.symm aux_sym_6679)] at hle
  have hto : R.aux_sym_61 t = 1 := by
    have := (R.aux_iff_lem_967 aux_sym_9449).1 aux_sym_799
    omega
  have h_step_21322 : X.D t = X.D x := by rw [ht, map_sub, X.D.map_algebraMap, sub_zero]
  rw [hC.fld_1197 L K X R t hto, h_step_21322]

theorem aux_sym_3108 (hC : AuxNs2638) (X : Frame L K) (P Q : aux_sym_9762 L K) (hg : aux_sym_2928 L K = 0) (hPQ : P ≠ Q) (x : K)
    (hxP : P.aux_sym_61 x = 1) (hxQ : Q.aux_sym_61 x = -1) (hxR : ∀ R : aux_sym_9762 L K, R ≠ P → R ≠ Q → R.aux_sym_61 x = 0) :
    ∃ y : K, X.R 2 (.single P 2 + .single Q 2) = L ∙ y ∧ P.val (y * (P.aux_sym_350 / X.D P.aux_sym_350) ^ 2) = 1 ∧
      Q.val (y * (Q.aux_sym_350 / X.D Q.aux_sym_350) ^ 2) = 1 := by
  have hM := hC.aux_sym_7194
  have hI := hC.aux_sym_3971
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, P.aux_sym_210] at hxP
    exact absurd hxP (by norm_num)
  obtain ⟨h_step_14152, hKP⟩ := X.aux_ne_zero_lem_1183 hC.fld_124 hC.aux_sym_4124 hC.fld_949 hC.fld_1197 P hxP
  have hxi : Q.aux_sym_61 x⁻¹ = 1 := by rw [Q.aux_eq_lem_15486 hM hx0, hxQ]; norm_num
  obtain ⟨h_step_1883, h_step_8837⟩ := X.aux_ne_zero_lem_1183 hC.fld_124 hC.aux_sym_4124 hC.fld_949 hC.fld_1197 Q hxi
  have hlb : X.D x⁻¹ * x = -(x⁻¹ * X.D x) := by
    have h := X.D.leibniz x x⁻¹
    rw [mul_inv_cancel₀ hx0, X.D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    linear_combination h.symm
  have h_step_31141 : X.K Q = -(Q.aux_sym_61 (X.D x)) - 2 := by
    have := congrArg Q.aux_sym_61 hlb
    rw [hM L K Q _ _ h_step_1883 hx0, Q.aux_sym_285 hM, hM L K Q _ _ (inv_ne_zero hx0) h_step_14152, Q.aux_eq_lem_15486 hM hx0, hxQ] at this
    rw [h_step_8837]
    linarith
  have hy0 : (X.D x / x) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero h_step_14152 hx0)
  have hyo : ∀ R : aux_sym_9762 L K, R.aux_sym_61 ((X.D x / x) ^ 2) = 2 * (R.aux_sym_61 (X.D x) - R.aux_sym_61 x) := by
    intro R
    rw [R.aux_lem_108 hM (div_ne_zero h_step_14152 hx0), R.aux_eq_lem_10546 hM h_step_14152 hx0]
    push_cast
    ring
  have h_step_24888 : (X.D x / x) ^ 2 ∈ X.R 2 (.single P 2 + .single Q 2) := by
    show _ ∈ aux_sym_2217 L _
    rw [hI]
    intro R
    rw [R.aux_iff_lem_967 hy0, hyo]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases h1 : R = P
    · rw [h1, if_pos rfl, if_neg (Ne.symm hPQ), hxP, hKP]
      omega
    by_cases h2 : R = Q
    · rw [h2, if_pos rfl, if_neg hPQ, hxQ, h_step_31141]
      omega
    rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2), hxR R h1 h2, aux_sym_350 hC X P Q x hxP hxQ hxR R h1 h2]
    omega
  have hs : ∀ R : aux_sym_9762 L K, AuxNs84.aux_sym_377 (Finsupp.single R (2 : ℤ) : AuxNs84 L K) = 2 :=
    fun R => by simp [AuxNs84.aux_sym_377]
  have aux_sym_8921 : ((2 : ℤ) • X.K + (Finsupp.single P 2 + Finsupp.single Q 2)).aux_sym_377 = 0 := by
    rw [AuxNs84.aux_lem_25787, AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, hC.fld_1093 L K X, hs, hs, hg]
    norm_num
  have hdim := hC.fld_1456 L K _ (le_of_eq aux_sym_8921.symm)
  rw [aux_sym_8921] at hdim
  have h_step_302 : (finrank L ↥(X.R 2 (.single P 2 + .single Q 2)) : ℤ) ≤ 0 + 1 := hdim
  have hfin : FiniteDimensional L (X.R 2 (.single P 2 + .single Q 2)) := hC.fld_1753 L K _
  have heq : L ∙ (X.D x / x) ^ 2 = X.R 2 (.single P 2 + .single Q 2) := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 h_step_24888)
    rw [finrank_span_singleton hy0]
    omega
  refine ⟨_, heq.symm, ?_, ?_⟩
  · have hz := P.aux_eq_lem_12895 hC.fld_1474
    have h_step_18726 := P.aux_ne_zero_lem_266 hC.fld_1474
    obtain ⟨hDz, h_step_47719⟩ := X.aux_ne_zero_lem_1183 hC.fld_124 hC.aux_sym_4124 hC.fld_949 hC.fld_1197 P hz
    have h_step_48273 := hC.fld_1103 L K X P x hx0
    rw [hxP, Int.cast_one] at h_step_48273
    have aux_sym_1561 : P.aux_decl_218 (-(X.K P) - 1) (X.D x / x) := by
      rw [P.aux_iff_lem_967 (div_ne_zero h_step_14152 hx0), P.aux_eq_lem_10546 hM h_step_14152 hx0, hxP, hKP]
      omega
    have h_step_25978 := hC.fld_1124 L K X P P.aux_sym_350 _ hz aux_sym_1561
    obtain ⟨s, hs⟩ : ∃ s, s = X.D x / x * P.aux_sym_350 / X.D P.aux_sym_350 := ⟨_, rfl⟩
    have hvs : P.val s = 1 := by rw [hs, ← h_step_25978, h_step_48273]
    have aux_sym_10391 : P.aux_sym_61 s = 0 := by
      rw [hs, P.aux_eq_lem_10546 hM (mul_ne_zero (div_ne_zero h_step_14152 hx0) h_step_18726) hDz,
        hM L K P _ _ (div_ne_zero h_step_14152 hx0) h_step_18726, P.aux_eq_lem_10546 hM h_step_14152 hx0, hxP, hz]
      linarith [hKP, h_step_47719]
    have aux_sym_8526 : (X.D x / x) ^ 2 * (P.aux_sym_350 / X.D P.aux_sym_350) ^ 2 = s ^ 2 := by rw [hs]; ring
    rw [aux_sym_8526, P.aux_lem_531 hC (Or.inr aux_sym_10391.ge), hvs, one_pow]
  · have hz := Q.aux_eq_lem_12895 hC.fld_1474
    have h_step_18726 := Q.aux_ne_zero_lem_266 hC.fld_1474
    obtain ⟨hDz, h_step_47719⟩ := X.aux_ne_zero_lem_1183 hC.fld_124 hC.aux_sym_4124 hC.fld_949 hC.fld_1197 Q hz
    have h_step_48273 := hC.fld_1103 L K X Q x hx0
    rw [hxQ] at h_step_48273
    have aux_sym_1561 : Q.aux_decl_218 (-(X.K Q) - 1) (X.D x / x) := by
      rw [Q.aux_iff_lem_967 (div_ne_zero h_step_14152 hx0), Q.aux_eq_lem_10546 hM h_step_14152 hx0, hxQ, h_step_31141]
      omega
    have h_step_25978 := hC.fld_1124 L K X Q Q.aux_sym_350 _ hz aux_sym_1561
    obtain ⟨s, hs⟩ : ∃ s, s = X.D x / x * Q.aux_sym_350 / X.D Q.aux_sym_350 := ⟨_, rfl⟩
    have hvs : Q.val s = -1 := by
      rw [hs, ← h_step_25978, h_step_48273]
      push_cast
      ring
    have aux_sym_10391 : Q.aux_sym_61 s = 0 := by
      rw [hs, Q.aux_eq_lem_10546 hM (mul_ne_zero (div_ne_zero h_step_14152 hx0) h_step_18726) hDz,
        hM L K Q _ _ (div_ne_zero h_step_14152 hx0) h_step_18726, Q.aux_eq_lem_10546 hM h_step_14152 hx0, hxQ, hz]
      linarith [h_step_31141, h_step_47719]
    have aux_sym_8526 : (X.D x / x) ^ 2 * (Q.aux_sym_350 / X.D Q.aux_sym_350) ^ 2 = s ^ 2 := by rw [hs]; ring
    rw [aux_sym_8526, Q.aux_lem_531 hC (Or.inr aux_sym_10391.ge), hvs]
    norm_num

end IntermediateFieldFinrankNs10

theorem aux_lem_7198 : auxDef_9354 := by
  intro hC h_step_16885 L K _ _ _ _ X P Q hg hPQ
  obtain ⟨x, hxP, hxQ, hxR, hgen⟩ := hC.fld_1930 L K P Q hg hPQ
  exact ⟨fun φ => IntermediateFieldFinrankNs10.aux_sym_9800 hC h_step_16885 X P Q x hxP hxQ hxR hgen φ,
    IntermediateFieldFinrankNs10.aux_sym_3108 hC X P Q hg hPQ x hxP hxQ hxR⟩

end aux_sym_5167.AuxNs6291.AuxNs3879
