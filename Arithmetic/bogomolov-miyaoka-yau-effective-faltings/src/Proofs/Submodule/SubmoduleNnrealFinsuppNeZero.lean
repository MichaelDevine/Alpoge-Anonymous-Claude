import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

namespace AuxNs3514

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

theorem aux_lem_7493 (hC : AuxNs2638) (E : AuxNs84 k F) (P : aux_sym_9762 k F)
    (h : 2 * (aux_sym_2928 k F : ℤ) ≤ E.aux_sym_377) : ∃ f ∈ aux_sym_2217 k E, f ≠ 0 ∧ P.aux_sym_61 f = -E P := by
  have hn := hC.fld_2718 k F E P h
  have := hC.fld_1753 k F (E - Finsupp.single P 1)
  have hnot : ¬ aux_sym_2217 k E ≤ aux_sym_2217 k (E - Finsupp.single P 1) := by
    intro hle
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨f, hf, hf'⟩ := Set.not_subset.mp hnot
  have aux_sym_706 : f ≠ 0 := fun h0 => hf' (h0 ▸ Submodule.zero_mem _)
  have hI := hC.aux_sym_3971
  have hE := (hI k F E f).mp hf
  have h_step_42058 : ¬ ∀ Q : aux_sym_9762 k F, Q.aux_decl_218 (-((E - Finsupp.single P 1 : AuxNs84 k F) Q)) f :=
    fun h' => hf' ((hI k F _ f).mpr h')
  push Not at h_step_42058
  obtain ⟨Q, hQ⟩ := h_step_42058
  have hQP : Q = P := by
    by_contra aux_sym_8036
    apply hQ
    have hs : (E - Finsupp.single P 1 : AuxNs84 k F) Q = E Q := by
      have hPQ : P ≠ Q := fun h => aux_sym_8036 h.symm
      simp [hPQ]
    rw [hs]
    exact hE Q
  subst hQP
  refine ⟨f, hf, aux_sym_706, ?_⟩
  have h1 := (Q.aux_iff_lem_967 aux_sym_706).mp (hE Q)
  have h2 : ¬ (-((E - Finsupp.single Q 1 : AuxNs84 k F) Q) ≤ Q.aux_sym_61 f) := fun h' => hQ (Or.inr h')
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h2
  omega

theorem aux_eq_zero_lem_1712 (hC : AuxNs2638) (Q : aux_sym_9762 k F) {a : F} (h : Q.aux_decl_218 1 a) : Q.val a = 0 :=
  Q.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (by simpa using h)

theorem aux_lem_253 (hC : AuxNs2638) (Q : aux_sym_9762 k F) {a : F} (ha : a ≠ 0) (h : Q.aux_sym_61 a = 0) :
    Q.val a ≠ 0 := by
  intro aux_sym_6589
  have h1 := Q.aux_sym_1310 hC.aux_sym_7926 ((Q.aux_iff_lem_967 ha).mpr h.ge)
  rw [aux_sym_6589, map_zero, sub_zero, Q.aux_iff_lem_967 ha] at h1
  omega

omit [AuxNs699 k F] in
theorem finsupp_eq_lem_38 (P : aux_sym_9762 k F) (a : ℤ) : AuxNs84.aux_sym_377 (Finsupp.single P a : AuxNs84 k F) = a := by
  unfold AuxNs84.aux_sym_377
  simp [Finsupp.sum_single_index]

end AuxNs3514

open AuxNs3514 in
theorem aux_lem_8608 : AuxNs3514 := by
  intro T L _ S γ n hd
  have hC := T.aux_sym_6199.aux_sym_5632
  obtain ⟨-, h_step_39080, hgen, -, -, h_step_6366, -⟩ := T.loc.skel L S
  obtain ⟨i, P⟩ := γ
  set G : AuxNs84 L (S.K i) := n • (S.X i).K + n • S.aux_sym_5043 i with hG
  have h_step_11323 : ∀ Q, G Q = n * (S.X i).K Q + n * S.aux_sym_5043 i Q := fun Q => by simp [hG]
  have hc : ∀ Q, S.aux_sym_5043 i Q = if (⟨i, Q⟩ : S.aux_sym_10325) ∈ S.aux_decl_114 then 1 else 0 := h_step_39080 i
  have h_step_10225 : ∀ (Q : aux_sym_9762 L (S.K i)) (f : S.K i), f ≠ 0 →
      Q.aux_sym_61 (f * S.gen ⟨i, Q⟩ ^ n) = Q.aux_sym_61 f + G Q := by
    intro Q f hf
    have hg := hgen ⟨i, Q⟩
    rw [hC.aux_sym_7194 _ _ Q f _ hf (zpow_ne_zero n hg.1), Q.aux_eq_lem_11419 hC.aux_sym_7194 hg.1, hg.2, h_step_11323]
    ring
  have h_step_53877 : ∀ (E : AuxNs84 L (S.K i)) (f : S.K i), f ∈ aux_sym_2217 L E → f ≠ 0 → ∀ Q,
      -E Q ≤ Q.aux_sym_61 f := fun E f hf aux_sym_706 Q => (Q.aux_iff_lem_967 aux_sym_706).mp ((hC.aux_sym_3971 _ _ E f).mp hf Q)
  have build : ∀ f : S.K i, f ∈ aux_sym_2217 L (n • (S.X i).K + (n • S.aux_sym_5043 i + 0)) →
      (∀ Q : aux_sym_9762 L (S.K i), (⟨i, Q⟩ : S.aux_sym_10325) ∈ S.aux_decl_114 → Q.aux_decl_218 1 (f * S.gen ⟨i, Q⟩ ^ n)) →
      (Pi.single i f : ∀ j, S.K j) ∈ S.aux_sym_4509 n 0 := by
    intro f hf aux_sym_6589
    have aux_sym_6534 : ∀ β ∈ S.aux_decl_114,
        β.2.val ((Pi.single i f : ∀ j, S.K j) β.1 * S.gen β ^ n) = 0 := by
      rintro ⟨j, Q⟩ hβ
      by_cases hj : j = i
      · subst hj
        simp only [Pi.single_eq_same]
        exact aux_eq_zero_lem_1712 hC Q (aux_sym_6589 Q hβ)
      · simp only [Pi.single_eq_of_ne hj, zero_mul]
        exact aux_eq_zero_lem_1712 hC Q (Or.inl rfl)
    rw [h_step_6366 n 0 _ (fun _ _ => rfl)]
    refine ⟨fun j => ?_, fun β hβ => ?_⟩
    · by_cases hj : j = i
      · subst hj
        simp only [Pi.single_eq_same]
        exact hf
      · rw [Pi.single_eq_of_ne hj]
        exact Submodule.zero_mem _
    · rw [aux_sym_6534 β hβ, aux_sym_6534 (S.aux_sym_2786 β) (S.aux_sym_1375.mpr hβ), mul_zero]
  have hK := hC.fld_1093 L (S.K i) (S.X i)
  have hdi : S.d i = (S.X i).K.aux_sym_377 + (S.aux_sym_5043 i).aux_sym_377 := AuxNs84.aux_lem_25787 _ _
  have h_step_43943 : G.aux_sym_377 = n * (S.X i).K.aux_sym_377 + n * (S.aux_sym_5043 i).aux_sym_377 := by
    rw [hG, AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, AuxNs84.aux_lem_9692]
  have hd' : 0 < S.d i := hd
  have h_step_55453 : ∀ Q, 0 ≤ S.aux_sym_5043 i Q ∧ S.aux_sym_5043 i Q ≤ 1 := fun Q => by rw [hc Q]; split_ifs <;> simp
  refine ⟨fun h3 hP => ?_, fun h7 => ?_⟩
  ·
    obtain ⟨f, hfE, aux_sym_706, hfP⟩ := aux_lem_7493 hC (G - S.aux_sym_5043 i) P (by
      rw [AuxNs84.aux_lem_22815, h_step_43943]
      nlinarith)
    have h_step_48520 : S.aux_sym_5043 i P = 0 := by simp [hc P, hP]
    have aux_sym_8976 := h_step_53877 _ f hfE aux_sym_706
    refine ⟨Pi.single i f, build f ?_ ?_, ?_⟩
    · rw [hC.aux_sym_3971]
      intro Q
      rw [Q.aux_iff_lem_967 aux_sym_706]
      have h1 : -(G Q - S.aux_sym_5043 i Q) ≤ Q.aux_sym_61 f := by simpa using aux_sym_8976 Q
      have h2 := (h_step_55453 Q).1
      have h4 : (n • (S.X i).K + (n • S.aux_sym_5043 i + 0)) Q = G Q := by simp [hG]
      rw [h4]
      linarith
    · intro Q hQ
      rw [Q.aux_iff_lem_967 (mul_ne_zero aux_sym_706 (zpow_ne_zero n (hgen ⟨i, Q⟩).1)), h_step_10225 Q f aux_sym_706]
      have h1 := aux_sym_8976 Q
      have h2 : S.aux_sym_5043 i Q = 1 := by simp [hc Q, hQ]
      simp only [Finsupp.coe_sub, Pi.sub_apply] at h1
      linarith
    · show P.val ((Pi.single i f : ∀ j, S.K j) i * S.gen ⟨i, P⟩ ^ n) ≠ 0
      rw [Pi.single_eq_same]
      apply aux_lem_253 hC P (mul_ne_zero aux_sym_706 (zpow_ne_zero n (hgen ⟨i, P⟩).1))
      rw [h_step_10225 P f aux_sym_706, hfP]
      simp [h_step_48520]
  ·
    set E : AuxNs84 L (S.K i) := G - (2 : ℤ) • S.aux_sym_5043 i + Finsupp.single P (2 * S.aux_sym_5043 i P - 1)
      with hE
    have h_step_4984 : ∀ Q, E Q = G Q - 2 * S.aux_sym_5043 i Q + if P = Q then 2 * S.aux_sym_5043 i P - 1 else 0 :=
      fun Q => by by_cases h : P = Q <;> simp [hE, h]
    obtain ⟨f, hfE, aux_sym_706, hfP⟩ := aux_lem_7493 hC E P (by
      rw [hE, AuxNs84.aux_lem_25787, AuxNs84.aux_lem_22815, AuxNs84.aux_lem_9692, finsupp_eq_lem_38, h_step_43943]
      have := (h_step_55453 P).1
      have h_step_21577 : 7 * S.d i ≤ n * S.d i := by nlinarith
      nlinarith)
    have aux_sym_8976 := h_step_53877 _ f hfE aux_sym_706
    have h_step_26621 : ∀ Q, Q.aux_sym_61 (f * S.gen ⟨i, Q⟩ ^ n) = Q.aux_sym_61 f + G Q := fun Q => h_step_10225 Q f aux_sym_706
    have h_step_24241 : P.aux_sym_61 (f * S.gen ⟨i, P⟩ ^ n) = 1 := by
      rw [h_step_26621, hfP, h_step_4984]
      simp only [↓reduceIte]
      ring
    have h_step_3913 : ∀ Q, (⟨i, Q⟩ : S.aux_sym_10325) ∈ S.aux_decl_114 → Q ≠ P → 2 ≤ Q.aux_sym_61 (f * S.gen ⟨i, Q⟩ ^ n) := by
      intro Q hQ aux_sym_8036
      have h1 := aux_sym_8976 Q
      have hPQ : P ≠ Q := fun h => aux_sym_8036 h.symm
      rw [h_step_4984] at h1
      simp only [hPQ, ↓reduceIte, add_zero] at h1
      have h2 : S.aux_sym_5043 i Q = 1 := by simp [hc Q, hQ]
      rw [h_step_26621]
      linarith
    have hg0 : ∀ Q, f * S.gen ⟨i, Q⟩ ^ n ≠ 0 := fun Q => mul_ne_zero aux_sym_706 (zpow_ne_zero n (hgen ⟨i, Q⟩).1)
    refine ⟨Pi.single i f, build f ?_ ?_, ?_, ?_⟩
    · rw [hC.aux_sym_3971]
      intro Q
      rw [Q.aux_iff_lem_967 aux_sym_706]
      have h1 := aux_sym_8976 Q
      have h2 := h_step_55453 Q
      have h3 := h_step_55453 P
      rw [h_step_4984] at h1
      have h4 : (n • (S.X i).K + (n • S.aux_sym_5043 i + 0)) Q = G Q := by simp [hG]
      rw [h4]
      split_ifs at h1 with hPQ
      · subst hPQ
        linarith
      · linarith
    · intro Q hQ
      rw [Q.aux_iff_lem_967 (hg0 Q)]
      by_cases hQP : Q = P
      · subst hQP
        rw [h_step_24241]
      · linarith [h_step_3913 Q hQ hQP]
    · show P.aux_sym_61 ((Pi.single i f : ∀ j, S.K j) i * S.gen ⟨i, P⟩ ^ n) = 1
      rw [Pi.single_eq_same]
      exact h_step_24241
    · rintro ⟨j, Q⟩ hβ aux_sym_8036
      by_cases hj : j = i
      · subst hj
        have hQP : Q ≠ P := fun h => aux_sym_8036 (by rw [h])
        show Q.aux_decl_218 2 ((Pi.single j f : ∀ j, S.K j) j * S.gen ⟨j, Q⟩ ^ n)
        rw [Pi.single_eq_same, Q.aux_iff_lem_967 (hg0 Q)]
        exact h_step_3913 Q hβ hQP
      · show Q.aux_decl_218 2 ((Pi.single i f : ∀ j, S.K j) j * S.gen ⟨j, Q⟩ ^ n)
        rw [Pi.single_eq_of_ne hj, zero_mul]
        exact Or.inl rfl

end aux_sym_5167.AuxNs6225.Loc
