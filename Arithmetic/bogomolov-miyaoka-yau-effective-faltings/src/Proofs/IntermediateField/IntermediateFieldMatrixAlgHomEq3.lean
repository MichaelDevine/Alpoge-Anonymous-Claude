import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleMem
import Proofs.IntermediateField.IntermediateFieldValuationMatrixLe2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

namespace AuxNs1787

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem sum_eq_of_finset_lem_52 {ι : Type} (X : Frame Ω F) (P : Finset ι) (f : ι → aux_sym_9762 Ω F → ℝ) (n : ℤ) (q : F) :
    sum_aux_3 X (fun y => ∑ β ∈ P, f β y) n q = ∑ β ∈ P, sum_aux_3 X (f β) n q := by
  unfold sum_aux_3
  simp only [Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem aux_eq_lem_4513 (X : Frame Ω F) (c : ℝ) (f : aux_sym_9762 Ω F → ℝ) (n : ℤ) (q : F) :
    sum_aux_3 X (fun y => c * f y) n q = c * sum_aux_3 X f n q := by
  unfold sum_aux_3
  rw [Finsupp.mul_sum]
  congr 1
  ext y m
  ring

end AuxNs1787

theorem aux_sym_6689 : auxDef_6482 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hc hN hk hs hd
  obtain ⟨d₀, hd₀, aux_sym_10045, -⟩ := hd.aux_sym_6542
  have hpre := hP.model.pre
  have hR := o.aux_sym_3262.rings L Ω F t hB E.X b S M hpre
  have hC := o.fld_49 L Ω F t hB hg E.X E.l E.k hE.can b S M P hP
  have aux_sym_8282 := o.k.model.coord L Ω F t hB E.X b S M hpre
  have hg1 := o.k.model.fld_450 L Ω F t hB E.X b S M hpre
  have aux_sym_3753 := o.aux_sym_3262.one L Ω F t hB E.X b S M hpre
  obtain ⟨⟨hK0, h_step_13652, -⟩, -⟩ := o.aux_sym_3262.aux_sym_10060 L Ω F t hB E.X b S M hpre
  have h_step_27306 : ∀ β, M.gen E.X β ≠ 0 := fun β h => hK0.ne β (by simp [h])
  have h_step_52832 : ∀ y β, M.Over y β → y.aux_sym_61 (M.gen E.X β)⁻¹ = -E.X.K y := by
    intro y β hy
    have := (aux_sym_3753 _ hK0).1 y β hy
    rw [h_step_13652] at this
    simp only [Pi.inv_apply] at this
    linarith
  have h_step_10606 : ∀ y β, M.Over y β → y.aux_sym_61 (G β) = -((n : ℤ) * E.X.K y) := by
    intro y β hy
    have := (aux_sym_3753 _ hG.aux_sym_1281).1 y β hy
    rw [hG.aux_sym_6598] at this
    simp only [Finsupp.smul_apply, nsmul_eq_mul] at this
    linarith
  have h_step_15271 : ∀ β, ∀ a ∈ M.AuxStruct4 β, -a ∈ M.AuxStruct4 β := fun β a ha =>
    ((hR.2 β).2.2.1 _).2 fun V _ hV => V.neg_mem _ (hV a ha)
  have h_step_19359 : ∀ β, (-1 : F) ∈ M.AuxStruct4 β := fun β =>
    ((hR.2 β).2.2.1 _).2 fun V _ _ => V.neg_mem _ V.one_mem
  have h_step_28341 : ∀ β, ∀ a ∈ M.AuxStruct4 β, a ∈ auxDef_2326 M β := fun β a ha => ((hR.2 β).2.2.2 a ha).1
  have hlen : ∀ β ∈ P, 0 ≤ M.aux_sym_272 β := fun β hβ => ((aux_sym_8282 β).2.2.2 (hP.sub hβ)).1.le
  have aux_sym_10268 : ∀ β, β ∈ P ∨ S.aux_sym_2786 β ∈ P → β ∈ S.aux_decl_114 := by
    rintro β (h | h)
    · exact hP.sub h
    · have h' := hP.sub h
      simp only [AuxNs5357.aux_decl_114, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S.aux_sym_5386] at h' ⊢
      exact fun e => h' e.symm
  have hxx : ∀ β, β ∈ P ∨ S.aux_sym_2786 β ∈ P → aux_sym_4166 M P β = M.par β ∧ aux_sym_4166 M P (S.aux_sym_2786 β) = M.par (S.aux_sym_2786 β) := by
    intro β h
    have h' : S.aux_sym_2786 β ∈ P ∨ S.aux_sym_2786 (S.aux_sym_2786 β) ∈ P := by rw [S.aux_sym_5386]; exact h.symm
    exact ⟨by simp [aux_sym_4166, h], by simp only [aux_sym_4166, h', ite_true]⟩
  have hxx' : ∀ β, ¬(β ∈ P ∨ S.aux_sym_2786 β ∈ P) → aux_sym_4166 M P β = 1 := fun β h => by simp [aux_sym_4166, h]
  have h_step_792 : ∀ β (w₀ : Ω), M.par β * M.par (S.aux_sym_2786 β) = algebraMap Ω F w₀ → M.aux_sym_272 β = aux_sym_6360 (b.1 w₀) := by
    intro β w₀ hw
    have h1 := (aux_sym_8282 (S.aux_sym_2786 β)).2.2.1
    have h2 : M.v (S.aux_sym_2786 β).1 (M.par β) * M.v (S.aux_sym_2786 β).1 (M.par (S.aux_sym_2786 β)) = b.1 w₀ := by
      rw [← map_mul, hw, hpre.ext]
    rw [h1, mul_one] at h2
    simp only [AuxStruct121.aux_sym_272, h2]
  have aux_sym_5649 : ∀ β, β ∈ P ∨ S.aux_sym_2786 β ∈ P →
      (auxDef_2326 M β).valuation (M.par (S.aux_sym_2786 β)) ≤ (auxDef_2326 M β).valuation (M.par β) := by
    intro β h
    obtain ⟨w₀, hw0, hwb, hw⟩ := (hpre.par β).2.2 (aux_sym_10268 β h)
    have h1 := (aux_sym_8282 β).2.2.1
    have hp0 : M.par β ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
    rw [aux_lem_474 _ hp0, ((hR.2 β).1 _)]
    have h2 : M.v β.1 (M.par (S.aux_sym_2786 β)) = b.1 w₀ := by
      have := congrArg (M.v β.1) hw
      rw [map_mul, h1, one_mul, hpre.ext] at this
      exact this
    have h3 : M.v β.1 (M.par (S.aux_sym_2786 β) / M.par β) = b.1 w₀ := by rw [map_div₀, h1, h2, div_one]
    refine ⟨h3.le.trans hwb.le, Or.inl ?_⟩
    exact (hpre.aux_sym_2057 β.1 _ (h3.le.trans hwb.le)).2 (h3 ▸ hwb)
  have h_step_40095 : ∀ β, β ∈ P ∨ S.aux_sym_2786 β ∈ P → M.par β ≠ 0 := by
    intro β h
    obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β).2.2 (aux_sym_10268 β h)
    exact fun e => hw0 (by simpa [e] using hw.symm)
  have h_step_15707 : ∀ β, β ∈ P ∨ S.aux_sym_2786 β ∈ P → aux_sym_6738 M P β (auxDef_2326 M β) := by
    intro β h
    refine ⟨h_step_28341 β, ?_⟩
    rw [(hxx β h).1, (hxx β h).2, ← aux_lem_474 _ (h_step_40095 β h)]
    exact aux_sym_5649 β h
  have h_step_43489 : ∀ β (V : ValuationSubring F), (∀ a ∈ M.AuxStruct4 β, a ∈ V) → aux_sym_6786 d V = V.valuation (G β) :=
    fun β V hV => (aux_sym_10045 V).trans (hd₀.size β V hV)
  have h_step_3248 : ∀ β β', β' ∈ ({β} : Finset S.aux_sym_10325) ∨ S.aux_sym_2786 β' ∈ ({β} : Finset S.aux_sym_10325) → k β' = k β := by
    intro β β' h
    rcases h with h | h <;> rw [Finset.mem_singleton] at h
    · rw [h]
    · rw [← h, hk.aux_sym_2786]
  have h_step_27423 : ∀ β ∈ P, ∀ β', β' ∈ ({β} : Finset S.aux_sym_10325) ∨ S.aux_sym_2786 β' ∈ ({β} : Finset S.aux_sym_10325) → β' ∈ P ∨ S.aux_sym_2786 β' ∈ P := by
    intro β hβ β' h
    rcases h with h | h <;> rw [Finset.mem_singleton] at h
    · exact Or.inl (h ▸ hβ)
    · exact Or.inr (h ▸ hβ)
  have hsub : ∀ β ∈ P, ({β} : Finset S.aux_sym_10325) ⊆ S.aux_decl_114 := fun β hβ => by
    simpa using hP.sub hβ
  have aux_sym_5944 := fun β (hβ : β ∈ P) => o.zeros L Ω F t hB E.X b S M hpre {β} (hsub β hβ)
  set μ₁ : S.aux_sym_10325 → aux_sym_9762 Ω F → ℝ := fun β y => ∑ β' ∈ ({β} : Finset S.aux_sym_10325) with M.Over y β', M.aux_sym_272 β' / 2
  have hμ : (fun y => ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.aux_sym_272 β / 2) = fun y => ∑ β ∈ P, (k β : ℝ) * μ₁ β y := by
    ext y
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [μ₁, Finset.sum_filter, Finset.sum_singleton]
    split_ifs <;> ring
  have h_step_50466 : ∀ (m : ℤ) (q : F) (a : S.aux_sym_10325 → ℝ), (∀ β ∈ P, sum_aux_3 E.X (μ₁ β) m q ≤ a β) →
      sum_aux_3 E.X (fun y => ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.aux_sym_272 β / 2) m q ≤ ∑ β ∈ P, (k β : ℝ) * a β := by
    intro m q a h
    rw [hμ, AuxNs1787.sum_eq_of_finset_lem_52]
    refine Finset.sum_le_sum fun β hβ => ?_
    rw [AuxNs1787.aux_eq_lem_4513]
    exact mul_le_mul_of_nonneg_left (h β hβ) (Nat.cast_nonneg _)
  have hmem : ∀ β, β ∈ P ∨ S.aux_sym_2786 β ∈ P → auxDef_2326 M β ∈ (P ∪ P.image S.aux_sym_2786).image (auxDef_2326 M) := by
    intro β h
    refine Finset.mem_image.2 ⟨β, ?_, rfl⟩
    rcases h with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨S.aux_sym_2786 β, h, S.aux_sym_5386 β⟩)
  have aux_sym_8910 : ∀ β ∈ P, (k β : ℝ) * M.aux_sym_272 β = N * aux_sym_6360 (b.1 ω) := by
    intro β hβ
    have h := congrArg aux_sym_6360 (hk.pow β hβ).2
    simp only [aux_sym_6360, NNReal.coe_pow, Real.log_pow, AuxStruct121.aux_sym_272] at h ⊢
    ring_nf at h ⊢
    linarith
  have hsq : ∀ β ∈ P, (k β : ℝ) * ((k β : ℝ) * M.aux_sym_272 β) = (N : ℝ) ^ 2 * (aux_sym_6360 (b.1 ω) ^ 2 / M.aux_sym_272 β) := by
    intro β hβ
    by_cases hl : M.aux_sym_272 β = 0
    · have h0 : (N : ℝ) * aux_sym_6360 (b.1 ω) = 0 := by rw [← aux_sym_8910 β hβ, hl, mul_zero]
      simp [hl]
    · calc (k β : ℝ) * ((k β : ℝ) * M.aux_sym_272 β) = ((k β : ℝ) * M.aux_sym_272 β) ^ 2 / M.aux_sym_272 β := by field_simp
        _ = _ := by rw [aux_sym_8910 β hβ]; ring
  refine ⟨fun y => ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.aux_sym_272 β / 2, (P ∪ P.image S.aux_sym_2786).image (auxDef_2326 M),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hV
    exact (hR.2 β).2.1
  · intro y V h_step_26124
    set β₀ := M.sp y with hβ₀
    have hO : ∀ a ∈ M.AuxStruct4 β₀, a ∈ V := fun a ha =>
      (h_step_26124 a).2 (((hR.1 y).1 a).1 ((hR.1 y).2.2.2 β₀ (Or.inl rfl) a ha).1)
    have h_step_27837 : ∀ a ∈ M.AuxStruct4 (S.aux_sym_2786 β₀), a ∈ V := fun a ha => hO a (M.aux_lem_29337 β₀ ▸ ha)
    obtain ⟨β', h_step_46087, h_step_31185, h_step_18509⟩ : ∃ β', (∀ a ∈ M.AuxStruct4 β', a ∈ V) ∧ aux_sym_6738 M P β' V ∧ M.Over y β' := by
      rcases V.mem_or_inv_mem (aux_sym_4166 M P (S.aux_sym_2786 β₀) / aux_sym_4166 M P β₀) with h | h
      · exact ⟨β₀, hO, ⟨hO, h⟩, Or.inl rfl⟩
      · refine ⟨S.aux_sym_2786 β₀, h_step_27837, ⟨h_step_27837, ?_⟩, Or.inr (S.aux_sym_5386 β₀).symm⟩
        rw [inv_div] at h
        rwa [S.aux_sym_5386]
    have hsuv := h_step_43489 β' V h_step_46087
    have h_step_12157 := hd.top β' V h_step_31185
    have h_step_50472 : aux_sym_8248 t E V = E.l.sup V.valuation * V.valuation (M.gen E.X β') ^ 3 := (hC β' V h_step_46087).symm
    have hg0 : V.valuation (M.gen E.X β') ≠ 0 := (V.valuation.ne_zero_iff).2 (h_step_27306 β')
    suffices key : ∃ c₀ : Ω, c₀ ≠ 0 ∧ aux_sym_6360 (b.1 c₀) ≤ ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.aux_sym_272 β / 2 ∧
        V.valuation (algebraMap Ω F c₀) ≤ V.valuation (aux_sym_4166 M P β') ^ k β' by
      obtain ⟨c₀, hc0, hlg, hle⟩ := key
      refine ⟨c₀, hc0, hlg, ?_⟩
      rw [hsuv, h_step_12157, h_step_50472, map_div₀, map_mul, map_pow, div_pow, mul_comm (E.l.sup V.valuation), ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 3 hg0)]
      have : V.valuation (algebraMap Ω F c₀) * V.valuation (G β') ≤
          V.valuation (G β') * V.valuation (aux_sym_4166 M P β') ^ k β' := by
        rw [mul_comm]; gcongr
      exact mul_le_mul_left (pow_le_pow_left' this 3) _
    by_cases h : β' ∈ P ∨ S.aux_sym_2786 β' ∈ P
    · obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β').2.2 (aux_sym_10268 β' h)
      have := hB.closed
      obtain ⟨c₁, hc₁⟩ := IsAlgClosed.exists_pow_nat_eq w₀ (by norm_num : 0 < 2)
      have hc1 : c₁ ≠ 0 := by
        rintro rfl
        exact hw0 (by simpa using hc₁.symm)
      refine ⟨c₁ ^ k β', pow_ne_zero _ hc1, ?_, ?_⟩
      · have hlg : aux_sym_6360 (b.1 w₀) = 2 * aux_sym_6360 (b.1 c₁) := by
          rw [← hc₁, map_pow]
          simp only [aux_sym_6360, NNReal.coe_pow, Real.log_pow]
          push_cast
          ring
        have h_step_2423 : aux_sym_6360 (b.1 (c₁ ^ k β')) = k β' * aux_sym_6360 (b.1 c₁) := by
          simp only [map_pow, aux_sym_6360, NNReal.coe_pow, Real.log_pow]
          ring
        obtain ⟨β₁, h1, h_step_33862, hw1, aux_sym_6640⟩ : ∃ β₁ ∈ P, M.Over y β₁ ∧
            M.par β₁ * M.par (S.aux_sym_2786 β₁) = algebraMap Ω F w₀ ∧ k β₁ = k β' := by
          rcases h with h | h
          · exact ⟨β', h, h_step_18509, hw, rfl⟩
          · refine ⟨S.aux_sym_2786 β', h, ?_, by rw [S.aux_sym_5386, mul_comm]; exact hw, hk.aux_sym_2786 β'⟩
            rcases h_step_18509 with e | e
            · exact Or.inr (by rw [S.aux_sym_5386]; exact e)
            · exact Or.inl e
        have hl := h_step_792 β₁ w₀ hw1
        calc aux_sym_6360 (b.1 (c₁ ^ k β')) = (k β₁ : ℝ) * M.aux_sym_272 β₁ / 2 := by rw [h_step_2423, hl, hlg, aux_sym_6640]; ring
          _ ≤ _ := Finset.single_le_sum (f := fun β => (k β : ℝ) * M.aux_sym_272  β / 2)
            (fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1;        positivity)
            (Finset.mem_filter.2 ⟨h1, h_step_33862⟩)
      · have hp0 := h_step_40095 β' h
        have hle : V.valuation (M.par (S.aux_sym_2786 β')) ≤ V.valuation (M.par β') := by
          have h2 := h_step_31185.2
          rw [(hxx β' h).1, (hxx β' h).2] at h2
          exact (aux_lem_474 _ hp0).2 h2
        have aux_sym_5102 : V.valuation (algebraMap Ω F c₁) ≤ V.valuation (M.par β') := by
          rw [aux_lem_474 _ hp0]
          apply AuxNs2711.aux_mem_lem_1116
          have : (algebraMap Ω F c₁ / M.par β') ^ 2 = M.par (S.aux_sym_2786 β') / M.par β' := by
            rw [div_pow, ← map_pow, hc₁, ← hw, pow_two, mul_div_mul_left _ _ hp0]
          rw [this, ← aux_lem_474 _ hp0]
          exact hle
        rw [map_pow, map_pow, (hxx β' h).1]
        exact pow_le_pow_left' aux_sym_5102 _
    · refine ⟨1, one_ne_zero, ?_, ?_⟩
      · simp only [map_one, aux_sym_6360, NNReal.coe_one, Real.log_one, neg_zero]
        exact Finset.sum_nonneg fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1; positivity
      · rw [hxx' β' h, map_one, map_one, one_pow]
  · intro q hq aux_sym_2439 hqV
    refine (h_step_50466 ((n : ℤ) + 1) q (fun β => (k β : ℝ) * M.aux_sym_272 β) fun β hβ => ?_).trans
      (le_of_eq ((Finset.sum_congr rfl hsq).trans (Finset.mul_sum _ _ _).symm))
    have := aux_sym_5944 β hβ ((n : ℤ) + 1) (k β) q (fun β => G β * (M.gen E.X β)⁻¹) (by exact_mod_cast hq) aux_sym_2439
      fun β' h => by
        have h' := h_step_27423 β hβ β' h
        have h_step_46016 := (hg1 β' (aux_sym_10268 β' h')).1
        refine ⟨mul_ne_zero (hG.aux_sym_1281.ne β') (inv_ne_zero (h_step_27306 β')), ?_, fun y hy => ?_, ?_⟩
        · rw [h_step_46016, inv_neg, mul_neg, neg_div, mul_div_mul_right _ _ (inv_ne_zero (h_step_27306 β'))]
          exact h_step_15271 β' _ (hG.aux_sym_1281.aux_sym_2786 β')
        · rw [o.k.aux_sym_5632.aux_sym_7194 Ω F y _ _ (hG.aux_sym_1281.ne β') (inv_ne_zero (h_step_27306 β')), h_step_10606 y β' hy, h_step_52832 y β' hy]
          ring
        · rw [hqV _ (hmem β' h'), hd.top β' _ (h_step_15707 β' h'), (hxx β' h').1, h_step_3248 β β' h]
          congr 1
          rw [div_eq_mul_inv]
          ring
    simpa [μ₁] using this
  · intro q hq aux_sym_2439 hqV
    refine (h_step_50466 (n : ℤ) q (fun _ => 0) fun β hβ => ?_).trans (by simp)
    have := aux_sym_5944 β hβ (n : ℤ) 0 q G hq aux_sym_2439 fun β' h =>
      have h' := h_step_27423 β hβ β' h
      ⟨hG.aux_sym_1281.ne β', hG.aux_sym_1281.aux_sym_2786 β', fun y hy => h_step_10606 y β' hy, by
        rw [hqV _ (hmem β' h'), h_step_43489 β' _ (h_step_28341 β'), pow_zero, mul_one]⟩
    simpa [μ₁] using this
  · intro q hq aux_sym_2439 hqV
    refine (h_step_50466 3 q (fun _ => 0) fun β hβ => ?_).trans (by simp)
    set T : Ω := if b.1 t ≤ 1 then 1 else t ^ E.k with h_step_53689
    have aux_sym_4786 : T ≠ 0 := by
      rw [h_step_53689]
      split_ifs with hbt
      · exact one_ne_zero
      · exact pow_ne_zero _ fun h0 => hbt (by simp [h0])
    have := aux_sym_5944 β hβ 3 0 q (fun β => algebraMap Ω F T * (M.gen E.X β)⁻¹ ^ 3) hq aux_sym_2439 fun β' h => by
      have h' := h_step_27423 β hβ β' h
      have h_step_46016 := (hg1 β' (aux_sym_10268 β' h')).1
      have h_step_19614 : algebraMap Ω F T ≠ 0 := (map_ne_zero _).2 aux_sym_4786
      refine ⟨mul_ne_zero h_step_19614 (pow_ne_zero _ (inv_ne_zero (h_step_27306 β'))), ?_, fun y hy => ?_, ?_⟩
      · rw [h_step_46016, inv_neg, Odd.neg_pow (by decide), mul_neg, neg_div,
          div_self (mul_ne_zero h_step_19614 (pow_ne_zero _ (inv_ne_zero (h_step_27306 β'))))]
        exact h_step_19359 β'
      · have hm := o.k.aux_sym_5632.aux_sym_7194 Ω F y
        have hi := inv_ne_zero (h_step_27306 β')
        rw [pow_succ, pow_two, hm _ _ h_step_19614 (mul_ne_zero (mul_ne_zero hi hi) hi), hm _ _ (mul_ne_zero hi hi) hi,
          hm _ _ hi hi, o.k.aux_sym_5632.fld_124 Ω F y T aux_sym_4786, h_step_52832 y β' hy]
        ring
      · set V := auxDef_2326 M β'
        have h_step_52567 : V.valuation (algebraMap Ω F T) = max 1 (V.valuation (algebraMap Ω F t)) ^ E.k := by
          rw [h_step_53689]
          split_ifs with hbt
          · rw [map_one, map_one, max_eq_left ((V.valuation_le_one_iff _).2 ((hR.2 β').2.1 t hbt)), one_pow]
          · have h1 : 1 < V.valuation (algebraMap Ω F t) := lt_of_not_ge fun hle =>
              hbt ((hpre.ext β'.1 t) ▸ (((hR.2 β').1 _).1 ((V.valuation_le_one_iff _).1 hle)).1)
            simp only [map_pow]
            rw [max_eq_right h1.le]
        rw [hqV _ (hmem β' h'), pow_zero, mul_one, map_mul, map_pow, map_inv₀, h_step_52567, inv_pow, ← div_eq_mul_inv,
          eq_div_iff (pow_ne_zero 3 ((V.valuation.ne_zero_iff).2 (h_step_27306 β')))]
        exact hC β' V (h_step_28341 β')
    simpa [μ₁] using this

end aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585
