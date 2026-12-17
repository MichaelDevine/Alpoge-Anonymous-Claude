import Proofs.IntermediateField.IntermediateFieldValuationDerivation32
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

namespace AuxNs2711

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ : ℕ}

theorem aux_lem_1211 (V : ValuationSubring F) (s : Set (aux_sym_5458 F ρ)) (m : V.ValueGroup)
    (hs : ∀ g ∈ s, V.valuation g.2 ≤ m) : ∀ g ∈ Submodule.span V s, V.valuation g.2 ≤ m := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Prod.snd_add]
    exact (V.valuation.map_add x.2 y.2).trans (max_le hx hy)
  | smul a x _ hx =>
    have : (a • x).2 = (a : F) * x.2 := rfl
    rw [this, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one a)).trans hx

omit [Algebra L Ω] in
theorem aux_eq_lem_13125 {X : Frame Ω F} {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} {P : Finset S.aux_sym_10325} {τ : Ω}
    {lam : S.aux_sym_10325 → Fin ρ → F} {G : S.aux_sym_10325 → F} {d : Finset (AuxNs5020 Ω F ρ)} (hd : AuxNs6888 X M P τ lam G d)
    (β : S.aux_sym_10325) (V : ValuationSubring F) (hV : ∀ a ∈ M.AuxStruct4 β, a ∈ V) :
    aux_sym_178 d V = max (V.valuation (G β * (aux_sym_4166 M P β / M.gen X β)))
      (V.valuation (G β * (aux_sym_4166 M P (S.aux_sym_2786 β) / M.gen X (S.aux_sym_2786 β)))) := by
  have h_step_26873 := hd.span β V hV
  have hgen : ∀ g ∈ (G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {aux_sym_10943 X M P lam β, aux_sym_10943 X M P lam (S.aux_sym_2786 β)}), V.valuation g.2 ≤
        max (V.valuation (G β * (aux_sym_4166 M P β / M.gen X β)))
          (V.valuation (G β * (aux_sym_4166 M P (S.aux_sym_2786 β) / M.gen X (S.aux_sym_2786 β)))) := by
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with ⟨j, rfl⟩ | hg
    · simp
    · rcases hg with rfl | hg
      · exact le_of_eq_of_le (by simp [aux_sym_10943]) (le_max_left _ _)
      · rw [Set.mem_singleton_iff] at hg
        subst hg
        exact le_of_eq_of_le (by simp [aux_sym_10943]) (le_max_right _ _)
  have hsg : ∀ g ∈ aux_sym_5846 (aux_sym_7356 d) V, V.valuation g.2 ≤ aux_sym_178 d V := by
    refine aux_lem_1211 V _ _ fun g hg => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (show g ∈ d.image AuxNs5020.g from hg)
    exact Finset.le_sup (f := fun i : AuxNs5020 Ω F ρ => V.valuation i.g.2) hi
  rw [h_step_26873] at hsg
  apply le_antisymm
  · refine Finset.sup_le fun i hi => ?_
    have : i.g ∈ aux_sym_5846 (aux_sym_7356 d) V := Submodule.subset_span (by simp [aux_sym_7356]; exact ⟨i, hi, rfl⟩)
    rw [h_step_26873] at this
    exact aux_lem_1211 V _ _ hgen _ this
  · apply max_le
    · have := hsg (G β • aux_sym_10943 X M P lam β) (Submodule.subset_span ⟨_, Or.inr (by simp), rfl⟩)
      simpa [aux_sym_10943] using this
    · have := hsg (G β • aux_sym_10943 X M P lam (S.aux_sym_2786 β)) (Submodule.subset_span ⟨_, Or.inr (by simp), rfl⟩)
      simpa [aux_sym_10943] using this

theorem aux_mem_lem_1116 (V : ValuationSubring F) {a : F} (h : a ^ 2 ∈ V) : a ∈ V := by
  rcases V.mem_or_inv_mem a with ha | ha
  · exact ha
  · by_cases h0 : a = 0
    · simp [h0]
    · have : a = a ^ 2 * a⁻¹ := by field_simp
      rw [this]
      exact mul_mem h ha

end AuxNs2711

theorem aux_sym_503 : auxDef_1062 := by
  intro k aux_sym_3262 hcan hz L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hc hd
  have hpre := hP.model.pre
  have hR := aux_sym_3262.rings L Ω F t hB E.X b S M hpre
  have aux_sym_5944 := hz L Ω F t hB E.X b S M hpre P hP.sub
  have hC := hcan L Ω F t hB hg E.X E.l E.k hE.can b S M P hP
  have aux_sym_8282 := k.model.coord L Ω F t hB E.X b S M hpre
  have hg1 := k.model.fld_450 L Ω F t hB E.X b S M hpre
  have aux_sym_3753 := aux_sym_3262.one L Ω F t hB E.X b S M hpre
  obtain ⟨⟨hK0, h_step_13652, -⟩, -⟩ := aux_sym_3262.aux_sym_10060 L Ω F t hB E.X b S M hpre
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
  have h_step_54335 : ∀ β, β ∈ P ∨ S.aux_sym_2786 β ∈ P →
      aux_sym_178 d (auxDef_2326 M β) = (auxDef_2326 M β).valuation (G β * (M.par β / M.gen E.X β)) := by
    intro β h
    rw [AuxNs2711.aux_eq_lem_13125 hd β _ (h_step_28341 β), (hxx β h).1, (hxx β h).2, (hg1 β (aux_sym_10268 β h)).1]
    refine max_eq_left ?_
    simp only [map_mul, map_div₀, Valuation.map_neg]
    exact mul_le_mul_right (by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left (aux_sym_5649 β h) _) _
  have hmem : ∀ β, β ∈ P ∨ S.aux_sym_2786 β ∈ P → auxDef_2326 M β ∈ (P ∪ P.image S.aux_sym_2786).image (auxDef_2326 M) := by
    intro β h
    refine Finset.mem_image.2 ⟨β, ?_, rfl⟩
    rcases h with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨S.aux_sym_2786 β, h, S.aux_sym_5386 β⟩)
  refine ⟨fun y => ∑ β ∈ P with M.Over y β, M.aux_sym_272 β / 2, (P ∪ P.image S.aux_sym_2786).image (auxDef_2326 M), ?_, ?_, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hV
    exact (hR.2 β).2.1
  · intro y V h_step_26124
    set β₀ := M.sp y with hβ₀
    have hO : ∀ a ∈ M.AuxStruct4 β₀, a ∈ V := fun a ha =>
      (h_step_26124 a).2 (((hR.1 y).1 a).1 ((hR.1 y).2.2.2 β₀ (Or.inl rfl) a ha).1)
    have aux_sym_10045 := hd.size β₀ V hO
    have h_step_50472 : aux_sym_8248 t E V = E.l.sup V.valuation * V.valuation (M.gen E.X β₀) ^ 3 := (hC β₀ V hO).symm
    have hsg := AuxNs2711.aux_eq_lem_13125 hd β₀ V hO
    have hg0 : V.valuation (M.gen E.X β₀) ≠ 0 := (V.valuation.ne_zero_iff).2 (h_step_27306 β₀)
    suffices key : ∃ c₀ : Ω, c₀ ≠ 0 ∧ aux_sym_6360 (b.1 c₀) ≤ ∑ β ∈ P with M.Over y β, M.aux_sym_272 β / 2 ∧
        V.valuation (algebraMap Ω F c₀) * V.valuation (G β₀) ≤ aux_sym_178 d V * V.valuation (M.gen E.X β₀) by
      obtain ⟨c₀, hc0, hlg, hle⟩ := key
      refine ⟨c₀, hc0, hlg, ?_⟩
      rw [aux_sym_10045, h_step_50472]
      calc (V.valuation (algebraMap Ω F c₀) * V.valuation (G β₀)) ^ 3 * E.l.sup V.valuation
          ≤ (aux_sym_178 d V * V.valuation (M.gen E.X β₀)) ^ 3 * E.l.sup V.valuation :=
            mul_le_mul_left (pow_le_pow_left' hle 3) _
        _ = aux_sym_178 d V ^ 3 * (E.l.sup V.valuation * V.valuation (M.gen E.X β₀) ^ 3) := by
            rw [mul_pow, mul_assoc, mul_comm (V.valuation (M.gen E.X β₀) ^ 3)]
    have h_step_12338 : ∀ a : F, V.valuation (G β₀ * (a / M.gen E.X β₀)) * V.valuation (M.gen E.X β₀) =
        V.valuation a * V.valuation (G β₀) := by
      intro a
      rw [map_mul, map_div₀, div_eq_mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hg0, mul_one]
      exact mul_comm _ _
    by_cases h : β₀ ∈ P ∨ S.aux_sym_2786 β₀ ∈ P
    · obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β₀).2.2 (aux_sym_10268 β₀ h)
      have := hB.closed
      obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_pow_nat_eq w₀ (by norm_num : 0 < 2)
      have hc0 : c₀ ≠ 0 := by
        rintro rfl
        exact hw0 (by simpa using hc₀.symm)
      refine ⟨c₀, hc0, ?_, ?_⟩
      · obtain ⟨β₁, h1, h_step_18509, hw1⟩ : ∃ β₁ ∈ P, M.Over y β₁ ∧
            M.par β₁ * M.par (S.aux_sym_2786 β₁) = algebraMap Ω F w₀ := by
          rcases h with h | h
          · exact ⟨β₀, h, Or.inl rfl, hw⟩
          · exact ⟨S.aux_sym_2786 β₀, h, Or.inr (S.aux_sym_5386 β₀).symm, by rw [S.aux_sym_5386, mul_comm]; exact hw⟩
        have hl := h_step_792 β₁ w₀ hw1
        have hlg : aux_sym_6360 (b.1 w₀) = 2 * aux_sym_6360 (b.1 c₀) := by
          rw [← hc₀, map_pow]
          simp only [aux_sym_6360, NNReal.coe_pow, Real.log_pow]
          push_cast
          ring
        calc aux_sym_6360 (b.1 c₀) = M.aux_sym_272 β₁ / 2 := by rw [hl, hlg]; ring
          _ ≤ _ := Finset.single_le_sum (f := fun       β => M.aux_sym_272 β / 2)
            (fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1; positivity)
            (Finset.mem_filter.2 ⟨h1, h_step_18509⟩)
      · have hp0 : M.par β₀ ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
        have h_step_33565 : M.par (S.aux_sym_2786 β₀) ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
        have h_step_46016 := (hg1 β₀ (aux_sym_10268 β₀ h)).1
        rw [hsg, (hxx β₀ h).1, (hxx β₀ h).2, h_step_46016]
        have hneg : V.valuation (G β₀ * (M.par (S.aux_sym_2786 β₀) / -M.gen E.X β₀)) =
            V.valuation (G β₀ * (M.par (S.aux_sym_2786 β₀) / M.gen E.X β₀)) := by
          rw [div_neg, mul_neg, Valuation.map_neg]
        rw [hneg]
        have aux_sym_5102 : ∀ p p' : F, p ≠ 0 → p * p' = algebraMap Ω F w₀ → V.valuation p' ≤ V.valuation p →
            V.valuation (algebraMap Ω F c₀) ≤ V.valuation p := by
          intro p p' hp hpp hle
          rw [aux_lem_474 _ hp]
          apply AuxNs2711.aux_mem_lem_1116
          have : (algebraMap Ω F c₀ / p) ^ 2 = p' / p := by
            rw [div_pow, ← map_pow, hc₀, ← hpp, pow_two, mul_div_mul_left _ _ hp]
          rw [this, ← aux_lem_474 _ hp]
          exact hle
        rcases le_total (V.valuation (M.par (S.aux_sym_2786 β₀))) (V.valuation (M.par β₀)) with hle | hle
        · calc _ ≤ V.valuation (M.par β₀) * V.valuation (G β₀) := mul_le_mul_left (aux_sym_5102 _ _ hp0 hw hle) _
            _ = _ := (h_step_12338 _).symm
            _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
        · calc _ ≤ V.valuation (M.par (S.aux_sym_2786 β₀)) * V.valuation (G β₀) :=
                mul_le_mul_left (aux_sym_5102 _ _ h_step_33565 (by rw [mul_comm]; exact hw) hle) _
            _ = _ := (h_step_12338 _).symm
            _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
    · refine ⟨1, one_ne_zero, ?_, ?_⟩
      · simp only [map_one, aux_sym_6360, NNReal.coe_one, Real.log_one, neg_zero]
        exact Finset.sum_nonneg fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1; positivity
      · have := h_step_12338 (aux_sym_4166 M P β₀)
        rw [hxx' β₀ h, map_one, one_mul] at this
        rw [map_one, map_one, one_mul, ← this, hsg, hxx' β₀ h]
        exact mul_le_mul_left (le_max_left (V.valuation (G β₀ * (1 / M.gen E.X β₀))) _) _
  · intro q hq aux_sym_2439 hqV
    have := aux_sym_5944 ((n : ℤ) + 1) 1 q (fun β => G β * (M.gen E.X β)⁻¹) (by exact_mod_cast hq) aux_sym_2439 fun β h => by
      have h_step_46016 := (hg1 β (aux_sym_10268 β h)).1
      refine ⟨mul_ne_zero (hG.aux_sym_1281.ne β) (inv_ne_zero (h_step_27306 β)), ?_, fun y hy => ?_, ?_⟩
      · rw [h_step_46016, inv_neg, mul_neg, neg_div, mul_div_mul_right _ _ (inv_ne_zero (h_step_27306 β))]
        exact h_step_15271 β _ (hG.aux_sym_1281.aux_sym_2786 β)
      · rw [k.aux_sym_5632.aux_sym_7194 Ω F y _ _ (hG.aux_sym_1281.ne β) (inv_ne_zero (h_step_27306 β)), h_step_10606 y β hy, h_step_52832 y β hy]
        ring
      · rw [hqV _ (hmem β h), h_step_54335 β h, pow_one, mul_assoc, div_eq_mul_inv, mul_comm (M.par β)]
    simpa using this
  · intro q hq aux_sym_2439 hqV
    have := aux_sym_5944 (n : ℤ) 0 q G hq aux_sym_2439 fun β h => ⟨hG.aux_sym_1281.ne β, hG.aux_sym_1281.aux_sym_2786 β, fun y hy => h_step_10606 y β hy, by
      rw [hqV _ (hmem β h), hd.size β _ (h_step_28341 β), pow_zero, mul_one]⟩
    simpa using this
  · intro q hq aux_sym_2439 hqV
    set T : Ω := if b.1 t ≤ 1 then 1 else t ^ E.k with h_step_53689
    have aux_sym_4786 : T ≠ 0 := by
      rw [h_step_53689]
      split_ifs with hbt
      · exact one_ne_zero
      · exact pow_ne_zero _ fun h0 => hbt (by simp [h0])
    have := aux_sym_5944 3 0 q (fun β => algebraMap Ω F T * (M.gen E.X β)⁻¹ ^ 3) hq aux_sym_2439 fun β h => by
      have h_step_46016 := (hg1 β (aux_sym_10268 β h)).1
      have h_step_19614 : algebraMap Ω F T ≠ 0 := (map_ne_zero _).2 aux_sym_4786
      refine ⟨mul_ne_zero h_step_19614 (pow_ne_zero _ (inv_ne_zero (h_step_27306 β))), ?_, fun y hy => ?_, ?_⟩
      · rw [h_step_46016, inv_neg, Odd.neg_pow (by decide), mul_neg, neg_div,
          div_self (mul_ne_zero h_step_19614 (pow_ne_zero _ (inv_ne_zero (h_step_27306 β))))]
        exact h_step_19359 β
      · have hm := k.aux_sym_5632.aux_sym_7194 Ω F y
        have hi := inv_ne_zero (h_step_27306 β)
        rw [pow_succ, pow_two, hm _ _ h_step_19614 (mul_ne_zero (mul_ne_zero hi hi) hi), hm _ _ (mul_ne_zero hi hi) hi,
          hm _ _ hi hi, k.aux_sym_5632.fld_124 Ω F y T aux_sym_4786, h_step_52832 y β hy]
        ring
      · set V := auxDef_2326 M β
        have h_step_52567 : V.valuation (algebraMap Ω F T) = max 1 (V.valuation (algebraMap Ω F t)) ^ E.k := by
          rw [h_step_53689]
          split_ifs with hbt
          · rw [map_one, map_one, max_eq_left ((V.valuation_le_one_iff _).2 ((hR.2 β).2.1 t hbt)), one_pow]
          · have h1 : 1 < V.valuation (algebraMap Ω F t) := lt_of_not_ge fun hle =>
              hbt ((hpre.ext β.1 t) ▸ (((hR.2 β).1 _).1 ((V.valuation_le_one_iff _).1 hle)).1)
            simp only [map_pow]
            rw [max_eq_right h1.le]
        rw [hqV _ (hmem β h), pow_zero, mul_one, map_mul, map_pow, map_inv₀, h_step_52567, inv_pow, ← div_eq_mul_inv,
          eq_div_iff (pow_ne_zero 3 ((V.valuation.ne_zero_iff).2 (h_step_27306 β)))]
        exact hC β V (h_step_28341 β)
    simpa using this

end aux_sym_5167.AuxNs6225.AuxNs18
