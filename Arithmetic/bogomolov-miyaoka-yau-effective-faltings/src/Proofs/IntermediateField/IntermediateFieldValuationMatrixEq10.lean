import Proofs.IntermediateField.IntermediateFieldValuationDerivation32
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

namespace AuxNs324

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} {X : Frame Ω F} {b : Valuation Ω ℝ≥0}

omit [Algebra L Ω] in
theorem aux_eq_lem_15452 {i : S.ι} {β : S.aux_sym_10325} (h1 : M.v i (M.gen X β * X.D (M.z i)) = 1) (g : F) :
    M.v i (g / M.gen X β) = M.v i (g * X.D (M.z i)) := by
  have h0 : M.gen X β * X.D (M.z i) ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have e : g / M.gen X β = g * X.D (M.z i) / (M.gen X β * X.D (M.z i)) := by
    rw [mul_div_mul_right _ _ (right_ne_zero_of_mul h0)]
  rw [e, map_div₀, h1, div_one]

theorem aux_eq_lem_3274 (hV : AuxStruct159 b M.toAuxStruct285) {i : S.ι} {β : S.aux_sym_10325}
    (h1 : M.v i (M.gen X β * X.D (M.z i)) = 1) {g : F} (hg : M.v i (g * X.D (M.z i)) ≤ 1) :
    M.red i (g / M.gen X β) * M.red i (M.gen X β * X.D (M.z i)) = M.red i (g * X.D (M.z i)) := by
  have h0 : M.gen X β ≠ 0 := by
    intro h
    rw [h, zero_mul, map_zero] at h1
    exact zero_ne_one h1
  rw [← hV.aux_sym_6601 i _ _ ((aux_eq_lem_15452 h1 g).trans_le hg) h1.le]
  congr 1
  field_simp

variable [AuxNs699 Ω F]

theorem comp (hC : AuxNs2638) (hsk : auxDef_11286) (hM : AuxNs6188 X b M)
    (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1)
    (hF : ∀ β : S.aux_sym_10325, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 ∧
      M.v (S.aux_sym_2786 β).1 (M.gen X β * X.D (M.z (S.aux_sym_2786 β).1)) = 1 ∧
      β.2.aux_sym_61 (M.red β.1 (M.gen X β * X.D (M.z β.1)) / S.gen β) = 0)
    (hd : ∀ i, 0 ≤ S.d i) {g : F} (hg1 : ∀ i, M.v i (g * X.D (M.z i)) ≤ 1)
    (hH : ∀ β : S.aux_sym_10325, ∃ f', M.v β.1 (f' / M.gen X β) < 1 ∧ M.v (S.aux_sym_2786 β).1 (f' / M.gen X β) < 1 ∧
      ∀ y, M.Over y β → y.aux_decl_218 0 ((g - f') / M.gen X β))
    {i : S.ι} (hi : M.v i (g * X.D (M.z i)) = 1) :
    S.d i ≤ 0 ∧ ∀ P : aux_sym_9762 L (S.K i), (⟨i, P⟩ : S.aux_sym_10325) ∈ S.aux_decl_114 →
      M.v (S.aux_sym_2786 ⟨i, P⟩).1 (g * X.D (M.z (S.aux_sym_2786 ⟨i, P⟩).1)) = 1 := by
  have hV := hM.toAuxStruct159
  have hr0 : M.red i (g * X.D (M.z i)) ≠ 0 := (hV.aux_iff_lem_2068 (hg1 i)).1 hi
  have hdi : S.d i = ((S.X i).K + S.aux_sym_5043 i).aux_sym_377 := rfl
  have loc : ∀ P : aux_sym_9762 L (S.K i), ∃ a ∈ M.AuxStruct4 ⟨i, P⟩,
      M.v (S.aux_sym_2786 ⟨i, P⟩).1 (a - g / M.gen X ⟨i, P⟩) < 1 ∧ P.aux_decl_218 0 (M.red i a) ∧
      M.red i a * M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) = M.red i (g * X.D (M.z i)) := by
    intro P
    obtain ⟨f', h1, h2, h3⟩ := hH ⟨i, P⟩
    obtain ⟨e1, e2, -⟩ := hF ⟨i, P⟩
    have hgi : M.v i (g / M.gen X ⟨i, P⟩) ≤ 1 := (aux_eq_lem_15452 e1 g).trans_le (hg1 i)
    have h_step_9107 : M.v (S.aux_sym_2786 ⟨i, P⟩).1 (g / M.gen X ⟨i, P⟩) ≤ 1 := (aux_eq_lem_15452 e2 g).trans_le (hg1 _)
    have ha : (g - f') / M.gen X ⟨i, P⟩ ∈ M.AuxStruct4 ⟨i, P⟩ := by
      refine ⟨h3, ?_, ?_⟩
      · rw [sub_div]
        exact (Valuation.map_sub _ _ _).trans (max_le hgi h1.le)
      · rw [sub_div]
        exact (Valuation.map_sub _ _ _).trans (max_le h_step_9107 h2.le)
    refine ⟨_, ha, ?_, (hM.value ⟨i, P⟩ _ ha).1, ?_⟩
    · rw [sub_div, sub_sub_cancel_left, Valuation.map_neg]
      exact h2
    · have h_step_23599 : M.red i ((g - f') / M.gen X ⟨i, P⟩) = M.red i (g / M.gen X ⟨i, P⟩) := by
        rw [hV.aux_iff_lem_1135 ha.2.1 hgi, sub_div, sub_sub_cancel_left, Valuation.map_neg]
        exact h1
      rw [h_step_23599]
      exact aux_eq_lem_3274 hV e1 (hg1 i)
  have hρ : ∀ P : aux_sym_9762 L (S.K i), M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) ≠ 0 ∧
      P.aux_sym_61 (M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i))) = ((S.X i).K + S.aux_sym_5043 i) P := by
    intro P
    obtain ⟨e1, -, aux_sym_7858⟩ := hF ⟨i, P⟩
    obtain ⟨s0, s1⟩ := (hsk L S).2.2.1 ⟨i, P⟩
    have h0 : M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) ≠ 0 := (hV.aux_iff_lem_2068 e1.le).1 e1
    refine ⟨h0, ?_⟩
    have h_step_25258 : P.aux_sym_61 (M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) / S.gen ⟨i, P⟩) = 0 := aux_sym_7858
    have s1' : P.aux_sym_61 (S.gen ⟨i, P⟩) = (S.X i).K P + S.aux_sym_5043 i P := s1
    rw [P.aux_eq_lem_10546 hC.aux_sym_7194 h0 s0] at h_step_25258
    rw [Finsupp.add_apply]
    omega
  have h_step_26621 : ∀ P : aux_sym_9762 L (S.K i), ((S.X i).K + S.aux_sym_5043 i) P ≤ P.aux_sym_61 (M.red i (g * X.D (M.z i))) := by
    intro P
    obtain ⟨a, -, -, aux_sym_1561, hm⟩ := loc P
    obtain ⟨h0, h_step_1489⟩ := hρ P
    have ha0 : M.red i a ≠ 0 := by
      intro h
      rw [h, zero_mul] at hm
      exact hr0 hm.symm
    rw [← hm, hC.aux_sym_7194 L (S.K i) P _ _ ha0 h0, h_step_1489]
    have := (P.aux_iff_lem_967 ha0).1 aux_sym_1561
    omega
  have h_step_14446 : ∀ D : AuxNs84 L (S.K i), (∀ P, -(D P) ≤ P.aux_sym_61 (M.red i (g * X.D (M.z i)))) → 0 ≤ D.aux_sym_377 := by
    intro D hD
    by_contra hneg
    have hmem : M.red i (g * X.D (M.z i)) ∈ aux_sym_2217 L D :=
      (hC.aux_sym_3971 L (S.K i) D _).2 fun P => (P.aux_iff_lem_967 hr0).2 (hD P)
    rw [hC.fld_544 L (S.K i) D (by omega), Submodule.mem_bot] at hmem
    exact hr0 hmem
  refine ⟨?_, ?_⟩
  · have h := h_step_14446 (-((S.X i).K + S.aux_sym_5043 i)) fun P => by
      rw [Finsupp.neg_apply, neg_neg]
      exact h_step_26621 P
    rw [AuxNs84.aux_eq_lem_6122, ← hdi] at h
    omega
  · intro P hP
    obtain ⟨a, ha, hlt, aux_sym_1561, hm⟩ := loc P
    obtain ⟨h0, h_step_1489⟩ := hρ P
    have ha0 : M.red i a ≠ 0 := by
      intro h
      rw [h, zero_mul] at hm
      exact hr0 hm.symm
    have hex : P.aux_sym_61 (M.red i (g * X.D (M.z i))) = ((S.X i).K + S.aux_sym_5043 i) P := by
      refine le_antisymm ?_ (h_step_26621 P)
      by_contra hgt
      have h := h_step_14446 (-((S.X i).K + S.aux_sym_5043 i) - Finsupp.single P 1) fun Q => by
        by_cases hQ : Q = P
        · subst hQ
          rw [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_eq_same]
          omega
        · rw [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_eq_of_ne hQ]
          have := h_step_26621 Q
          omega
      have h1 : AuxNs84.aux_sym_377 (Finsupp.single P (1 : ℤ) : AuxNs84 L (S.K i)) = 1 := by
        simp [AuxNs84.aux_sym_377]
      rw [AuxNs84.aux_lem_22815, AuxNs84.aux_eq_lem_6122, ← hdi, h1] at h
      have := hd i
      omega
    have h_step_25904 : P.aux_sym_61 (M.red i a) = 0 := by
      rw [← hm, hC.aux_sym_7194 L (S.K i) P _ _ ha0 h0, h_step_1489] at hex
      omega
    have aux_sym_1515 : P.val (M.red i a) ≠ 0 := (P.aux_iff_lem_31 hC ha0 aux_sym_1561).2 h_step_25904
    have h_step_19063 := hM.eq_of_valuation_alg_hom_lem_11 hb ha
    have hj0 : M.red (S.aux_sym_2786 ⟨i, P⟩).1 a ≠ 0 := by
      intro h
      apply aux_sym_1515
      rw [h] at h_step_19063
      exact h_step_19063.trans (((S.aux_sym_2786 ⟨i, P⟩).2.aux_iff_lem_8 hC (aux_sym_9762.aux_sym_10205 _ 0)).2
        (aux_sym_9762.aux_sym_10205 _ 1))
    have h_step_20349 : M.v (S.aux_sym_2786 ⟨i, P⟩).1 a = 1 := (hV.aux_iff_lem_2068 ha.2.2).2 hj0
    rw [← aux_eq_lem_15452 (hF ⟨i, P⟩).2.1 g]
    have e : g / M.gen X ⟨i, P⟩ = a + -(a - g / M.gen X ⟨i, P⟩) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, h_step_20349]; exact hlt), h_step_20349]

theorem aux_decl_21 (hC : AuxNs2638) (hsk : auxDef_11286) (hM : AuxNs6188 X b M)
    (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1)
    (hF : ∀ β : S.aux_sym_10325, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 ∧
      M.v (S.aux_sym_2786 β).1 (M.gen X β * X.D (M.z (S.aux_sym_2786 β).1)) = 1 ∧
      β.2.aux_sym_61 (M.red β.1 (M.gen X β * X.D (M.z β.1)) / S.gen β) = 0)
    (hd : ∀ i, 0 ≤ S.d i) (hconn : S.AuxNs4271) (aux_sym_8921 : ∑ i, S.d i = 2 * (aux_sym_2928 Ω F : ℤ) - 2)
    (hg : 2 ≤ aux_sym_2928 Ω F) {f : F}
    (hf : ∀ β : S.aux_sym_10325, ∃ f', M.v β.1 (f' / M.gen X β) ≤ 1 ∧ M.v (S.aux_sym_2786 β).1 (f' / M.gen X β) ≤ 1 ∧
      ∀ y, M.Over y β → y.aux_decl_218 0 ((f - f') / M.gen X β)) (i : S.ι) :
    M.v i (f * X.D (M.z i)) ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have := S.pos
  obtain ⟨i0, -, aux_sym_8999⟩ := Finset.exists_max_image Finset.univ (fun j => M.v j (f * X.D (M.z j)))
    Finset.univ_nonempty
  obtain ⟨c, hc⟩ := hM.group i0 (f * X.D (M.z i0))
  have h_step_34892 : 1 < b c := hc ▸ lt_of_lt_of_le hlt (aux_sym_8999 i (Finset.mem_univ _))
  have hbc : b c ≠ 0 := (zero_lt_one.trans h_step_34892).ne'
  have h_step_9735 : ∀ j, M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) = (b c)⁻¹ * M.v j (f * X.D (M.z j)) := by
    intro j
    rw [mul_assoc, Valuation.map_mul, hM.ext, map_inv₀]
  have hg1 : ∀ j, M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) ≤ 1 := by
    intro j
    rw [h_step_9735, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hbc), mul_one, ← hc]
    exact aux_sym_8999 j (Finset.mem_univ _)
  have h_step_52608 : M.v i0 (algebraMap Ω F c⁻¹ * f * X.D (M.z i0)) = 1 := by
    rw [h_step_9735, hc, inv_mul_cancel₀ hbc]
  have h_step_41736 : ∀ j (q : F), M.v j q ≤ 1 → M.v j (algebraMap Ω F c⁻¹ * q) < 1 := by
    intro j q hq
    rw [Valuation.map_mul, hM.ext, map_inv₀]
    calc (b c)⁻¹ * M.v j q ≤ (b c)⁻¹ * 1 := by gcongr
      _ < 1 := by
        rw [mul_one]
        exact inv_lt_one_of_one_lt₀ h_step_34892
  have hH : ∀ β : S.aux_sym_10325, ∃ f', M.v β.1 (f' / M.gen X β) < 1 ∧ M.v (S.aux_sym_2786 β).1 (f' / M.gen X β) < 1 ∧
      ∀ y, M.Over y β → y.aux_decl_218 0 ((algebraMap Ω F c⁻¹ * f - f') / M.gen X β) := by
    intro β
    obtain ⟨f', h1, h2, h3⟩ := hf β
    refine ⟨algebraMap Ω F c⁻¹ * f', ?_, ?_, ?_⟩
    · rw [mul_div_assoc]
      exact h_step_41736 _ _ h1
    · rw [mul_div_assoc]
      exact h_step_41736 _ _ h2
    · intro y hy
      have e : (algebraMap Ω F c⁻¹ * f - algebraMap Ω F c⁻¹ * f') / M.gen X β =
          algebraMap Ω F c⁻¹ * ((f - f') / M.gen X β) := by ring
      rw [e]
      simpa using y.aux_sym_1014 hC.aux_sym_7194 (y.aux_sym_1816 hC.fld_124 c⁻¹) (h3 y hy)
  have hT : {j | M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) = 1} = Set.univ := by
    refine hconn _ ⟨i0, h_step_52608⟩ ?_
    rintro ⟨j, P⟩ hj
    by_cases hn : (⟨j, P⟩ : S.aux_sym_10325) ∈ S.aux_decl_114
    · exact (comp hC hsk hM hb hF hd hg1 hH hj).2 P hn
    · rw [S.aux_iff_lem_272.1 hn]
      exact hj
  have hsum : ∑ j, S.d j ≤ 0 := Finset.sum_nonpos fun j _ =>
    (comp hC hsk hM hb hF hd hg1 hH (show j ∈ {j | M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) = 1} by
      rw [hT]
      trivial)).1
  omega

end AuxNs324

theorem aux_sym_1566 : auxDef_403 := by
  intro K _ hT L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP f hf β
  have hF : ∀ β : S.aux_sym_10325, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 ∧
      M.v (S.aux_sym_2786 β).1 (M.gen X β * X.D (M.z (S.aux_sym_2786 β).1)) = 1 ∧
      β.2.aux_sym_61 (M.red β.1 (M.gen X β * X.D (M.z β.1)) / S.gen β) = 0 := fun β => by
    obtain ⟨e1, e2, aux_sym_7858⟩ := (K.form.aux_sym_4531 L Ω F t hB hg X b S M hM).2.2.1 β
    simp only [AuxStruct121.aux_sym_4658, AuxStruct121.aux_sym_8801, zpow_neg_one, div_inv_eq_mul] at e1 e2 aux_sym_7858
    exact ⟨e1, e2, aux_sym_7858⟩
  have hm := AuxNs324.aux_decl_21 K.aux_sym_5632 K.model.skel hM b.2.1 hF (hT L Ω F t hB hg X b S M hM P hP).1
    (K.conn L Ω F t hB hg X b S M hM) (K.model.degree L Ω F t hB X b S M hM.pre) hg hf
  exact (AuxNs324.aux_eq_lem_15452 (hF β).1 f).trans_le (hm β.1)

end aux_sym_5167.AuxNs6225.AuxNs18
