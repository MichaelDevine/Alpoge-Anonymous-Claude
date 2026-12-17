import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation42
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078 NumberField
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 aux_sym_9860 auxDef_11161 auxDef_12950 auxDef_13032 auxDef_14249 numberFieldFinrankRingHomDef_39 auxDef_6 submoduleDef_146 ht aux_sym_7418 complexDef_221 AuxNs3849 aux_sym_7939 numberFieldComplexDef_9 aux_sym_10314 complexDef_463 AuxNs104 aux_sym_9930 aux_sym_7848)
open aux_sym_2832.aux_sym_2594 (aux_sym_9152 aux_sym_2926 Ext AuxNs474 aux_sym_6067 aux_sym_5841 numberFieldFinrankFinsetDef_15 traceFinrankDef_2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem aux_le_lem_6443 {E q h h₁ A W n : ℝ} (aux_sym_10280 : 1 ≤ E) (q0 : 0 ≤ q) (h0 : 0 ≤ h) (A1 : 1 ≤ A) (aux_sym_5737 : 0 ≤ W) (n0 : 0 ≤ n)
    (aux_sym_7388 : n ≤ E) (e : h₁ ≤ q * (E * (q * h + 1))) :
    n * (n * n * (h₁ / ((q + 1) ^ 2 * E ^ 4 * A) + W)) ≤ h / A + (1 + E ^ 3 * W) := by
  have a : h₁ / ((q + 1) ^ 2 * E ^ 4 * A) ≤ (h / A + 1) / E ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have : (h / A + 1) / E ^ 3 * ((q + 1) ^ 2 * E ^ 4 * A) = E * ((q + 1) ^ 2 * (h + A)) := by field_simp
    rw [this]
    refine e.trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    nlinarith [mul_nonneg q0 h0, mul_nonneg q0 (sub_nonneg.2 A1), mul_nonneg (mul_nonneg q0 q0) (zero_le_one.trans A1)]
  calc _ ≤ n * (n * n * ((h / A + 1) / E ^ 3 + W)) := by gcongr
    _ ≤ E * (E * E * ((h / A + 1) / E ^ 3 + W)) := by gcongr
    _ = _ := by field_simp; ring

theorem drop (h0 : auxDef_6) (wt : aux_sym_10314) (gc : aux_sym_5553) {M c2 : ℕ} (M0 : 0 < M) (h_step_21241 : 8 ∣ M)
    (ih : ∀ a < g, numberFieldComplexDef_9 a r M (fun _ _ _ => True) ∧ ringHomComplexDef_52 a M)
    (d2 : ∀ (X : ℝ) (T : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] y, 2 ≤ X →
      aux_sym_7939 M T k y → auxDef_13032 X T → ∃ g₀ < g, ∃ (T₀ : aux_sym_3628 (g₀ + r)) (aux_sym_2540 : Sub r) (k₀ : AuxStruct297) (_ : NumberField k₀) (y₀ : _ → k₀),
      k ≤ k₀ ∧ (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c2 * Module.finrank ℚ k ∧ aux_sym_7939 M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c2 * (ht y + 1) ∧
      aux_sym_9860 aux_sym_2540 ∧ ∀ (σ : ℂ ≃+* ℂ) T' h_step_15948 𝔲 (Y : ℝ), aux_sym_9860 𝔲 → σ (aux_sym_7288.aux_sym_9820 M) = aux_sym_7288.aux_sym_9820 M → F.AuxNs39 (aux_sym_10858 g r) (aux_sym_2832.co M) σ T T' →
      F.AuxNs39 (aux_sym_10858 g₀ r) (aux_sym_2832.co M) σ T₀ h_step_15948 → auxDef_11161 (𝔲 ⊔ aux_sym_2540) Y h_step_15948 T₀ → auxDef_11161 𝔲 ((X + Y) ^ c2) T' T) :
    ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ (𝔲 : Sub r) (T T' : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] y y', aux_sym_9860 𝔲 → aux_sym_7939 M T k y →
      aux_sym_7939 M T' k y' → auxDef_13032 A T' →
      aux_sym_7418 k (complexDef_221 (aux_sym_638 (aux_sym_2832.co M T)) (aux_sym_638 (aux_sym_2832.co M T'))) (ht y / A + A ^ c) ∨ auxDef_11161 𝔲 (A ^ c) T T' := by
  classical
  choose! c0 hc0 using fun a ha => (ih a ha).1
  obtain ⟨c1, hc1⟩ := aux_lem_14433 c0 g
  obtain ⟨q, hq⟩ := aux_lem_14433 (fun a => Fintype.card (aux_sym_3063 a r M) ^ 2) g
  have pE := aux_sym_7730.aux_decl_6.pow c2
  have aux_sym_5994 := (((((aux_sym_7730.const q).add aux_sym_7730.aux_sym_62).pow 2).mul (pE.pow 4)).mul aux_sym_7730.aux_decl_6).pow c1
  obtain ⟨c, hc⟩ := ((aux_sym_7730.aux_sym_62.add ((pE.pow 3).mul aux_sym_5994)).add (aux_sym_7730.const M)).add ((aux_sym_7730.aux_decl_6.add aux_sym_5994).pow c2)
  refine ⟨c, fun A A2 𝔲 T T' k _ y y' hu hT hT' aux_sym_8177 => or_iff_not_imp_right.2 fun nb => ?_⟩
  have hc := (hc A A2).2
  beta_reduce at hc
  have aux_sym_10280 : 1 ≤ A ^ c2 := one_le_pow₀ (by linarith)
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have aux_sym_8971 : 2 ≤ ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A := A2.trans (le_mul_of_one_le_left (by linarith)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ aux_sym_10280)))
  have hn := fun h₁ n => aux_le_lem_6443 (h₁ := h₁) (n := n) aux_sym_10280 q0 (aux_sym_6339 y) (by linarith : 1 ≤ A)
    (pow_nonneg (zero_le_two.trans aux_sym_8971) c1)
  generalize ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A = A' at hc aux_sym_8971 hn
  have aux_sym_5737 : 0 ≤ A' ^ c1 := by positivity
  have aux_sym_4170 : 0 ≤ (A ^ c2) ^ 3 * A' ^ c1 := by positivity
  have aux_sym_10278 : 0 ≤ (A + A' ^ c1) ^ c2 := by positivity
  have aux_sym_3129 := div_nonneg (aux_sym_6339 y) (zero_le_two.trans A2)
  refine aux_lem_11278 (of_complex_lem_116 wt M0 (t := ht y / A + (1 + (A ^ c2) ^ 3 * A' ^ c1)) (aux_lem_28305 (by linarith) ?_)) (fun _ => id)
    (by linarith)
  rintro O₁ ⟨⟨σ₁, i₁, e₁⟩, v₁⟩
  have le : IntermediateField.adjoin ℚ ({aux_sym_7288.aux_sym_9820 M} ∪ Set.range (aux_sym_638 (aux_sym_2832.co M T'))) ≤ k :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset (Set.singleton_subset_iff.2 hT.2.1)
      (Set.range_subset_iff.2 fun i => hT'.2.2 i ▸ (y' i).2))
  have := aux_lem_24813 le
  have := aux_sym_1319 (IntermediateField.adjoin ℚ ({aux_sym_7288.aux_sym_9820 M} ∪ Set.range (aux_sym_638 (aux_sym_2832.co M T'))))
  obtain ⟨a, aux_sym_4870, T₀, aux_sym_2540, k₀, _, y₀, h_step_44909, dg, h₀, hh, hu₁, tr⟩ := d2 A T'
    (IntermediateField.adjoin ℚ ({aux_sym_7288.aux_sym_9820 M} ∪ Set.range (aux_sym_638 (aux_sym_2832.co M T'))))
    (fun i => ⟨aux_sym_638 (aux_sym_2832.co M T') i, IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩)⟩) A2
    ⟨hT'.1, IntermediateField.subset_adjoin _ _ (.inl rfl), fun _ => rfl⟩ aux_sym_8177
  obtain ⟨S, hS, aux_sym_6263⟩ := aux_sym_4293 h_step_44909 y₀ dg
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (of_ring_hom_complex_lem_42 h0 σ₁ hT.2.2 (fun i => congrFun e₁ i) (hq g le_rfl)) 1) (zero_le_one.trans aux_sym_10280))
  have aux_sym_425 : ∀ {O σ}, AuxNs3849 O σ → O.valuation (M : ℂ) = 1 → (aux_sym_638 (aux_sym_2832.co M T') = fun i => σ (aux_sym_638 (aux_sym_2832.co M T) i)) →
      σ.symm (aux_sym_7288.aux_sym_9820 M) = aux_sym_7288.aux_sym_9820 M ∧ ∀ i, σ.symm (aux_sym_638 (aux_sym_2832.co M T') i) = aux_sym_638 (aux_sym_2832.co M T) i := fun i v e =>
    ⟨eq_of_ring_hom_complex_lem_2 (of_ring_hom_complex_lem_2 i) M0 h_step_21241 v, fun j => by rw [e, RingEquiv.symm_apply_apply]⟩
  refine aux_lem_11278 (card_of_prime_complex_lem wt S (fun s O => O.valuation (M : ℂ) = 1 ∧ ∃ σ, AuxNs3849 O σ ∧
      (aux_sym_638 (aux_sym_2832.co M T') = fun i => σ (aux_sym_638 (aux_sym_2832.co M T) i)) ∧ ∀ i, σ₁ (σ.symm (y₀ i)) = s i) (fun s _ => aux_lem_28305 ?_ ?_) ?_)
    (fun _ => id) (hn (q * ht y₀) _ (Nat.cast_nonneg _) hS (mul_le_mul_of_nonneg_left hh' q0))
  · have := aux_sym_6339 y₀
    positivity
  · rintro O₂ ⟨v₂, σ₂, i₂, e₂, s₂⟩
    obtain ⟨z₂, r₂⟩ := aux_sym_425 i₂ v₂ e₂
    obtain ⟨h_step_15948, -, -, aux_sym_4629⟩ := gc a r M M0 (ih a aux_sym_4870).2 σ₂.symm (eq_of_ring_hom_complex_lem_34 M0 z₂) T₀ h₀.1
    have aux_sym_4538 : ∀ i, aux_sym_638 (aux_sym_2832.co M h_step_15948) i = σ₂.symm (y₀ i) := fun i => by rw [eq_of_complex_lem_200 aux_sym_4629.2.2, aux_eq_lem_16259, h₀.2.2]
    obtain ⟨K, aux_sym_4889, h_step_55577, aux_sym_7216, aux_sym_2718⟩ := aux_decl_182 k _ (Sum.elim (fun i => (y₀ i : ℂ)) fun i => σ₂.symm (y₀ i))
      ((S ×ˢ S).image fun p => Sum.elim p.1 fun i => σ₂.symm (p.2 i)) fun σ hσ => Finset.mem_image.2
        ⟨(_, _), Finset.mem_product.2 ⟨aux_sym_6263 σ fun a ha => hσ a (le ha), aux_sym_6263 ((σ₂.symm.trans σ).trans σ₂) fun b hb => by
          have : σ₂.symm b ∈ k := aux_mem_lem_1247 σ₂.symm (by
            rintro _ (rfl | ⟨i, rfl⟩)
            exacts [z₂.symm ▸ hT.2.1, (r₂ i).symm ▸ hT.2.2 i ▸ (y i).2]) b hb
          simp [hσ _ this]⟩, by funext i; cases i <;> simp⟩
    have := aux_sym_1319 K
    obtain ⟨B, hB⟩ := hc0 a aux_sym_4870 A' aux_sym_8971
    have up : A' ^ c0 a ≤ A' ^ c1 := pow_le_pow_right₀ (by linarith) (hc1 a aux_sym_4870.le)
    rcases (hB (𝔲 ⊔ aux_sym_2540) h_step_15948 T₀ K (fun i => ⟨_, aux_sym_2718 (.inr i)⟩) (fun i => ⟨_, aux_sym_2718 (.inl i)⟩) (aux_lem_15937 hu hu₁)
      ⟨aux_sym_4629.2.1, h_step_55577 hT.2.1, fun i => (aux_sym_4538 i).symm⟩ ⟨h₀.1, h_step_55577 hT.2.1, h₀.2.2⟩).1 with w | n
    · refine aux_lem_11278 (((wt k).2.2.2 K _ _ (S.card * S.card) h_step_55577).2 (aux_sym_7216.trans (by
        rw [mul_comm, ← Finset.card_product]; exact Nat.mul_le_mul_right _ Finset.card_image_le)) w) ?_ ?_
      · rintro O ⟨-, σ, i, -, s⟩
        refine ⟨⟨σ, i, funext fun j => ?_⟩, trivial⟩
        rw [aux_sym_4538, σ₁.injective ((s₂ j).trans (s j).symm), RingEquiv.apply_symm_apply, h₀.2.2]
      · rw [Nat.cast_mul]
        refine mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right ?_ (by linarith)) up) (by positivity)
        exact of_ring_hom_complex_lem_42 h0 σ₂.symm h₀.2.2 (fun i => congrArg σ₂.symm (h₀.2.2 i)) (hq a aux_sym_4870.le)
    · refine absurd (aux_lem_21254 (tr σ₂.symm T h_step_15948 𝔲 _ hu z₂ ⟨hT'.1, hT.1, of_complex_lem_926 ?_⟩ aux_sym_4629 (aux_lem_21254 n up)) ?_) nb
      · rw [aux_eq_lem_16259]; exact funext fun i => (r₂ i).symm
      · have := Nat.cast_nonneg (α := ℝ) M
        linarith
  · rintro O - ⟨⟨σ, i, e⟩, v⟩
    refine ⟨_, aux_sym_6263 (σ.symm.trans σ₁) fun b hb => ?_, v, σ, i, e, fun _ => rfl⟩
    have := aux_eq_lem_5658 σ.symm σ₁.symm (by
      rintro _ (rfl | ⟨j, rfl⟩)
      exacts [(aux_sym_425 i v e).1.trans (aux_sym_425 i₁ v₁ e₁).1.symm, ((aux_sym_425 i v e).2 j).trans ((aux_sym_425 i₁ v₁ e₁).2 j).symm]) b hb
    simp [this]

theorem aux_lem_3049 (h0 : auxDef_6) : aux_sym_7288.auxDef_3027 := by
  intro lw wt gc good d1 d2 aux_sym_8370 aux_sym_3555 g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  refine aux_sym_6693 (aux_lem_9112 (aux_lem_9112 (lw g) (aux_lem_9112 (d2 g) (aux_sym_8370 g))) (aux_lem_5978 _ g fun a ha => aux_lem_9112 (ih a ha) (good a)))
    fun M M0 ⟨⟨l, d2, aux_sym_8370⟩, ih⟩ r => ?_
  obtain ⟨c2, d2⟩ := d2 r
  obtain ⟨cp, dp⟩ := drop h0 wt gc M0 (Dvd.dvd.trans (by norm_num) l.1)
    (fun a ha => ⟨(ih a ha).1 r, (ih a ha).2.elim fun _ x => x.elim fun _ y => y.aux_sym_7594⟩) d2
  obtain ⟨aux_sym_3044, aux_sym_8370⟩ := aux_sym_8370 r
  obtain ⟨cd, aux_sym_3555⟩ := aux_sym_3555 g M l r
  obtain ⟨c1, d1⟩ := d1 g r
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (aux_sym_3063 g r M) ^ 2 ≤ q := ⟨_, le_rfl⟩
  have p1 := ((aux_sym_7730.const q).add aux_sym_7730.aux_sym_62).mul aux_sym_7730.aux_decl_6
  obtain ⟨c, hc⟩ := ((p1.pow aux_sym_3044).add (p1.pow cd)).add (((p1.pow cd).add aux_sym_7730.aux_decl_6).pow cp)
  refine ⟨c, fun A A2 => ?_⟩
  have hc := (hc A A2).2
  beta_reduce at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have aux_sym_8971 : 2 ≤ ((q : ℝ) + 1) * A := by nlinarith
  obtain ⟨B, aux_sym_8370⟩ := aux_sym_8370 _ aux_sym_8971
  refine ⟨B + ⌊((((q : ℝ) + 1) * A) ^ cd + 2) ^ c1⌋₊, fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  have aux_sym_4170 : 0 ≤ (((q : ℝ) + 1) * A) ^ aux_sym_3044 := by positivity
  have aux_sym_10278 : 0 ≤ (((q : ℝ) + 1) * A) ^ cd := by positivity
  have aux_sym_6529 : 0 ≤ ((((q : ℝ) + 1) * A) ^ cd + A) ^ cp := by positivity
  have aux_sym_3129 := aux_sym_6339 y
  rcases aux_sym_3555 _ aux_sym_8971 T' k y' hT' with w | aux_sym_8177
  · have key : ∀ Q : ValuationSubring ℂ → Prop, aux_sym_7418 k (fun O => complexDef_221 (aux_sym_638 (aux_sym_2832.co M T)) (aux_sym_638 (aux_sym_2832.co M T')) O ∧
        complexDef_463 M T' O ∧ Q O) (ht y / ((q + 1) * A) + ((q + 1) * A) ^ aux_sym_3044) →
        aux_sym_7418 k (fun O => complexDef_221 (aux_sym_638 (aux_sym_2832.co M T)) (aux_sym_638 (aux_sym_2832.co M T')) O ∧ True ∧ Q O) (ht y / A + A ^ c) := fun Q h =>
      aux_lem_28305 (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => aux_lem_11278 (aux_lem_12440 wt h w fun O _ x =>
        (em (complexDef_463 M T' O)).imp_left fun z => ⟨x.1, z, x.2.2⟩) (fun _ => id) (by
          have a := div_le_div_of_nonneg_right (of_ring_hom_complex_lem_42 h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq)
            (zero_le_two.trans aux_sym_8971)
          have b : ht y / ((q + 1) * A) + q * ht y / ((q + 1) * A) = ht y / A := by field_simp; ring
          linarith)
    obtain ⟨r1, r2⟩ := aux_sym_8370 𝔲 T T' k y y' hu hT hT'
    exact ⟨r1.imp (fun h => aux_lem_11278 (key (fun _ => True) (aux_lem_11278 h (fun _ x => ⟨x.1, x.2.1⟩) le_rfl))
      (fun _ x => ⟨x.1, trivial, trivial⟩) le_rfl) fun h => aux_lem_21254 h (by linarith),
      r2.imp (key _) fun h => aux_lem_33427 h (Nat.le_add_right _ _)⟩
  · refine ⟨(dp _ (by linarith) 𝔲 T T' k y y' hu hT hT' (aux_lem_1192 aux_sym_8177 (le_add_of_nonneg_right (by linarith : 0 ≤ A)))).imp
      (fun h => aux_lem_11278 h (fun _ x => x.1) ?_) fun h => aux_lem_21254 h (by linarith),
      .inr (aux_lem_33427 (d1 _ 𝔲 hu T' hT'.1 aux_sym_8177) (Nat.le_add_left _ _))⟩
    have := div_le_div_of_nonneg_left aux_sym_3129 (by linarith : 0 < A) (le_add_of_nonneg_left aux_sym_10278)
    linarith
end aux_sym_2832.aux_sym_6662
