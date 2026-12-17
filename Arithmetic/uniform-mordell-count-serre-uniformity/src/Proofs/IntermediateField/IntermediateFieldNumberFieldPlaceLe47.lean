module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation58
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly96
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation30
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace84
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyNeZero

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892 Finset
  AuxNs3019.AuxNs6255.AuxNs5539

private theorem aux_le_lem_2106 {T₀ T a aux_sym_2850 C Hc ℓ κ H₀ H E aux_sym_5128 aux_sym_6097 aux_sym_2730 : ℝ}
    (hT₀ : 1 ≤ T₀) (h_step_23329 : T₀ ≤ T) (ha : a ≤ T₀) (h_step_3726 : 0 ≤ aux_sym_2850) (h_step_22929 : aux_sym_2850 ≤ T₀) (aux_sym_9176 : 0 ≤ C)
    (hC : C ≤ 2 * T₀ ^ 2) (h_step_30118 : 0 ≤ Hc) (h_step_3871 : Hc ≤ 4 * T₀ ^ 2 * (1 + H)) (h_step_6812 : 0 ≤ ℓ) (hℓ : ℓ ≤ T)
    (hκ : κ ≤ 8 * T₀ ^ 4) (h_step_265 : 0 ≤ H₀) (hH : 0 ≤ H) (hE : 0 ≤ E) (hk : 1 ≤ aux_sym_2730)
    (h_step_48459 : 1000 * T₀ ^ 10 ≤ aux_sym_5128) (h_step_48636 : 1000 * T ^ 10 ≤ aux_sym_6097) :
    a * (1 + H₀ + (E + aux_sym_2850 * (C * Hc / aux_sym_2730 + 2 * ℓ))) ≤ aux_sym_5128 * (1 + H₀ + E + H / aux_sym_2730) + aux_sym_6097 ∧
      κ * (E + (C * Hc / aux_sym_2730 + 2 * ℓ)) ≤ aux_sym_5128 * (E + H / aux_sym_2730) + aux_sym_6097 := by
  have aux_sym_6142 : 0 < aux_sym_2730 := by linarith
  have hh' : 0 ≤ H / aux_sym_2730 := div_nonneg hH aux_sym_6142.le
  have h_step_28776 : 1 / aux_sym_2730 ≤ 1 := by rw [div_le_one aux_sym_6142]; exact hk
  have h_step_27472 : 0 ≤ 1 / aux_sym_2730 := by positivity
  have aux_sym_4786 : 0 ≤ T₀ := by linarith
  have h_step_34840 : C * Hc ≤ 8 * T₀ ^ 4 * (1 + H) := by
    calc C * Hc ≤ (2 * T₀ ^ 2) * (4 * T₀ ^ 2 * (1 + H)) := mul_le_mul hC h_step_3871 h_step_30118 (by positivity)
      _ = 8 * T₀ ^ 4 * (1 + H) := by ring
  have h_step_54353 : 0 ≤ C * Hc / aux_sym_2730 := by positivity
  have hX : C * Hc / aux_sym_2730 ≤ 8 * T₀ ^ 4 * (1 + H / aux_sym_2730) := by
    calc C * Hc / aux_sym_2730 ≤ 8 * T₀ ^ 4 * (1 + H) / aux_sym_2730 := div_le_div_of_nonneg_right h_step_34840 aux_sym_6142.le
      _ = 8 * T₀ ^ 4 * (1 / aux_sym_2730 + H / aux_sym_2730) := by ring
      _ ≤ 8 * T₀ ^ 4 * (1 + H / aux_sym_2730) := by gcongr
  have aux_sym_2708 : T₀ ^ 4 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have aux_sym_2979 : T₀ ^ 6 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have h_step_44833 : T₀ ^ 8 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have aux_sym_9572 : T₀ ≤ T₀ ^ 10 := by simpa using pow_le_pow_right₀ hT₀ (show 1 ≤ 10 by norm_num)
  have h_step_27005 : 1 ≤ T := hT₀.trans h_step_23329
  have h_step_18917 : T ^ 5 ≤ T ^ 10 := pow_le_pow_right₀ h_step_27005 (by norm_num)
  have h_step_35683 : T₀ ^ 4 * T ≤ T ^ 5 := by
    calc T₀ ^ 4 * T ≤ T ^ 4 * T := by gcongr
      _ = T ^ 5 := by ring
  have h_step_47525 : T₀ ^ 2 * T ≤ T ^ 5 := by
    calc T₀ ^ 2 * T ≤ T ^ 2 * T := by gcongr
      _ = T ^ 3 := by ring
      _ ≤ T ^ 5 := pow_le_pow_right₀ h_step_27005 (by norm_num)
  have h_step_53901 : 0 ≤ T ^ 10 := by positivity
  constructor
  · have hQ : 0 ≤ 1 + H₀ + E + H / aux_sym_2730 := by positivity
    have hinner : 1 + H₀ + (E + aux_sym_2850 * (C * Hc / aux_sym_2730 + 2 * ℓ)) ≤
        (1 + H₀ + E) + T₀ * (8 * T₀ ^ 4 * (1      + H / aux_sym_2730)) + 2 * T₀ * T := by
      have : aux_sym_2850 * (C * Hc / aux_sym_2730 + 2 * ℓ) ≤ T₀ * (8 * T₀ ^ 4 * (1 + H / aux_sym_2730) + 2 * T) :=
        mul_le_mul h_step_22929 (by linarith) (by positivity) aux_sym_4786
      linarith
    have h_step_5343 : 0 ≤ 1 + H₀ + (E + aux_sym_2850 * (C * Hc / aux_sym_2730 + 2 * ℓ)) := by positivity
    calc a * (1 + H₀ + (E + aux_sym_2850 * (C * Hc / aux_sym_2730 + 2 * ℓ)))
        ≤ T₀ * ((1 + H₀ + E) + T₀ * (8 * T₀ ^     4 * (1 + H / aux_sym_2730)) + 2 * T₀ * T) :=
          mul_le_mul ha hinner h_step_5343 aux_sym_4786
      _ = T₀ * (1 + H₀ + E) + 8 * T₀ ^ 6 * (1     + H / aux_sym_2730) + 2 * (T₀ ^ 2 * T) := by ring
      _ ≤ 9 * T₀ ^ 10 * (1 + H₀ + E + H / aux_sym_2730) + 2 * T ^ 5 := by
          have e1 : T₀ * (1 + H₀ + E) ≤ T₀ ^      10 * (1 + H₀ + E + H / aux_sym_2730) :=
            mul_le_mul aux_sym_9572 (by linarith) (by  positivity) (by positivity)
          have e2 : 8 * T₀ ^ 6 * (1 + H / aux_sym_2730) ≤ 8 * T₀ ^ 10 * (1 + H₀ + E + H / aux_sym_2730) := by
            have : 1 + H / aux_sym_2730 ≤ 1 + H₀ + E + H / aux_sym_2730 := by linarith
            have := mul_le_mul aux_sym_2979 this (by positivity) (by positivity)
            linarith
          linarith
      _ ≤ aux_sym_5128 * (1 + H₀ + E + H / aux_sym_2730) + aux_sym_6097 := by
          have : 9 * T₀ ^ 10 ≤ aux_sym_5128 := by linarith [pow_nonneg aux_sym_4786 10]
          have := mul_le_mul_of_nonneg_right      this hQ
          linarith
  · have hinner : E + (C * Hc / aux_sym_2730 + 2 * ℓ) ≤ E + 8 * T₀ ^ 4 * (1 + H / aux_sym_2730) + 2 * T := by linarith
    have h_step_5343 : 0 ≤ E + (C * Hc / aux_sym_2730 + 2 * ℓ) := by positivity
    calc κ * (E + (C * Hc / aux_sym_2730 + 2 * ℓ)) ≤ 8 * T₀ ^ 4 * (E + 8 * T₀ ^ 4 * (1 + H / aux_sym_2730) + 2 * T) :=
          mul_le_mul hκ hinner h_step_5343 (by positivity)
      _ = 8 * T₀ ^ 4 * E + 64 * T₀ ^ 8 * (H / aux_sym_2730) + (64 * T₀ ^ 8 + 16 * (T₀ ^ 4 * T)) := by     ring
      _ ≤ aux_sym_5128 * (E + H / aux_sym_2730) + aux_sym_6097 := by
          have e1 : 8 * T₀ ^ 4 * E ≤ aux_sym_5128 * E := by
            apply mul_le_mul_of_nonneg_right _ hE; linarith [pow_nonneg aux_sym_4786 10]
          have e2 : 64 * T₀ ^ 8 * (H / aux_sym_2730) ≤ aux_sym_5128 * (H / aux_sym_2730) := by
            apply mul_le_mul_of_nonneg_right _ hh'; linarith [pow_nonneg aux_sym_4786 10]
          have aux_sym_7858 : 64 * T₀ ^ 8 + 16 * (T₀ ^ 4 * T) ≤ aux_sym_6097 := by
            have : T₀ ^ 8 ≤ T ^ 10 := h_step_44833.trans (pow_le_pow_left₀ aux_sym_4786 h_step_23329 10)
            linarith
          linarith

private theorem aux_le_lem_7771 (aux_sym_2850 I : ℕ) : auxDef_2054 aux_sym_2850 I ≤ 10 ^ 6 * (1 + I * 2 ^ I) * (aux_sym_2850 + 1) ^ 2 := by
  unfold auxDef_2054
  have h1 : (0 : ℝ) ≤ 1 + I * 2 ^ I := by positivity
  have h2 : (1 : ℝ) ≤ aux_sym_2850 + 1 := by linarith [(Nat.cast_nonneg aux_sym_2850 : (0 : ℝ) ≤ aux_sym_2850)]
  have h3 : (aux_sym_2850 + 1 : ℝ) ≤ (aux_sym_2850 + 1) ^ 2 := by nlinarith
  calc (100 : ℝ) * (1 + I * 2 ^ I) * (aux_sym_2850 + 1) ≤ 10 ^ 6 * (1 + I * 2 ^ I) * (aux_sym_2850 + 1) := by gcongr; norm_num
    _ ≤ 10 ^ 6 * (1 + I * 2 ^ I) * (aux_sym_2850 + 1) ^ 2 := by gcongr

private theorem le_of_number_field_lem_103 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem le_of_number_field_poly_lem_10 {F : Type} [Field F] [NumberField F] (G : F[X][X]) : 0 ≤ aux_decl_136 G :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_of_number_field_lem_103 _

set_option maxHeartbeats 4000000 in
theorem aux_lem_14426 : auxDef_3274 := by
  intro hpf h_step_34820 h_step_28292 h_step_44231 h_step_7987 h_step_38882 h_step_45947 h_step_39291 hgauge h_step_35701 h_step_26052 h_step_28973
    hbl h_step_756 hpe hee aux_sym_3877 aux_sym_6822 hgd h_step_13826 hgs aux_sym_8786 h_step_28260 G G' aux_sym_5952 hrep hcov aux_sym_6672 hfh h_step_15177 h_step_16731
  classical
  have h_step_51950 : Lift G G^[99] := ⟨aux_sym_5952.1, fun _ => le_rfl⟩
  have h_step_15124 := h_step_35701 hbl h_step_28260 h_step_756 hgd h_step_13826 G G^[99] h_step_51950 hrep
  have h_step_22574 := h_step_26052 hgauge h_step_34820 hbl hpe hee aux_sym_3877 aux_sym_6822 hgd hgs aux_sym_8786 G G^[99] h_step_51950 hrep hcov aux_sym_6672 hfh h_step_15177 h_step_16731
  have aux_sym_8976 := h_step_28973 hbl h_step_756 aux_sym_6822 G G^[99] h_step_51950 hrep hcov
  intro F K _ _ _ _ 𝓑 P₀ y g k H₀ H q M _ _ P j o a₀ a₁ aux_sym_2965 h_step_45267 hq h_step_34090 hM ho ha
  have hI2 : 2 ≤ Fintype.card 𝓑.AuxNs73 := Fintype.one_lt_card_iff.2 ⟨a₀, a₁, ha⟩
  have hgen : 2 ≤ aux_sym_2928 F K := by rw [(aux_sym_6822 F K 𝓑).2.2.2.1 aux_sym_2965.smooth]; exact hI2
  have hg2 : 2 ≤ g := hI2.trans aux_sym_2965.card_le
  have h_step_265 : 0 ≤ H₀ := (le_of_number_field_poly_lem_10 P₀).trans aux_sym_2965.height_le
  have hH : 0 ≤ H := h_step_265.trans h_step_45267
  have h_step_47354 : g ≤ G^[99] g := ((hbl G aux_sym_5952.1).2.2.2.1 0 99 g g (by norm_num) le_rfl)
  obtain ⟨n₁, Φ₁, h_step_2485, B₁, hn₁, hΦ₁, h_step_52115, hB₁, h_step_6957⟩ :=
    h_step_15124 F K 𝓑 P₀ y g H₀ H q M P j o a₀ a₁ aux_sym_2965 h_step_45267 hq h_step_34090 hM ho ha
  obtain ⟨n₂, Φ₂, Λ, h_step_1661, Sc, h_step_5891, h, r, N, B₂, hn₂, hΦ₂, h_step_36391, hΛ, h_step_39830, h_step_25045, h_step_22481, h_step_26565, hh,
    hr, aux_sym_6804, hN, hB₂, hch⟩ := h_step_22574 F K 𝓑 P₀ y g k H₀ H q M P j aux_sym_2965 h_step_45267 hq h_step_34090 ⟨a₀⟩ hM
  obtain ⟨h_step_25781, S₀, B₃, h_step_51972, h_step_52352, h_step_11691, h_step_1611, hlo⟩ := aux_sym_8976 F K 𝓑 P₀ y g H₀ aux_sym_2965 hgen
  obtain ⟨h_step_20159, aux_sym_8288, h_step_3575, h_step_149, h_step_54617, h_step_8070⟩ := hcov F K 𝓑 P₀ y g H₀ aux_sym_2965
  have h_step_13804 : ∀ f ∈ Λ, ∃ aux_sym_5171 : Set (aux_decl_252 F K), aux_sym_5171.encard ≤ G (G^[99] g) ∧ ∀ O ∉ aux_sym_5171,
      ht (aux_sym_42 O f) ≤ G (G^[99] g) * (1 + G^[99] g * (1 + H) + ht (aux_sym_42 O 𝓑.t) + ht (aux_sym_42 O y)) :=
    fun f hf => (le_of_number_field_poly_lem_9 hrep aux_sym_2965 h_step_47354 (by
      have h1 : (1 : ℝ) ≤ (G^[99] g : ℝ) := by exact_mod_cast (show 1 ≤ G^[99] g by omega)
      nlinarith) (hΛ f hf).2).2
  choose! h_step_14424 h_step_29741 h_step_30747 using h_step_13804
  set h_step_54160 : Finset K := insert 𝓑.t h_step_20159 with h_step_8064
  set h_step_17131 : Finset K := (h_step_25781 ∪ h_step_54160) ∪ (h_step_25781 ∪ h_step_54160).image 𝓑.D with h_step_44832
  set Ψ : Finset K := (Finset.univ.image 𝓑.s ∪ Finset.univ.image fun a => 𝓑.D (𝓑.s a)) ∪ h_step_17131 with hΨ
  set Φ : Fin (n₁ + n₂ + Ψ.card) → K :=
    Fin.append (Fin.append Φ₁ Φ₂) fun i => (Ψ.equivFin.symm i : K) with hΦ
  have h_step_7447 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.castAdd n₂ f)) = Φ₁ f := fun f => by simp [hΦ]
  have h_step_30061 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.natAdd n₁ f)) = Φ₂ f := fun f => by simp [hΦ]
  have h_step_39500 : ∀ f (hf : f ∈ Ψ), Φ (Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩)) = f := fun f hf => by simp [hΦ]
  have h_step_32643 : ∀ i, ∀ u ∈ h_step_5891 i, u ∈ P.aux_sym_60 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0 :=
    fun i u hu => ⟨IntermediateField.adjoin.mono _ _ _ (Set.biUnion_subset_biUnion_left (by simp))
      (h_step_26565 i u hu).2.2, (h_step_39830 _ (h_step_26565 i u hu).2.1).1⟩
  have h_step_11904 : ∀ u ∈ h_step_54160, 𝓑.D u ≠ 0 := fun u hu => by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [𝓑.fld_969]; exact one_ne_zero
    · exact (h_step_149 u hu).1
  obtain ⟨Ξ, h_step_14826, hT, hT', hsub, hdiff, aux_sym_8683, h_step_38022⟩ := h_step_39291 h_step_13826 F K aux_sym_2965.aux_sym_5632 𝓑 aux_sym_2965.smooth M P j o a₀ a₁ ho
    ha h_step_5891 h_step_25781 h_step_54160 h_step_32643 (fun u hu => (h_step_52352 u hu).1) h_step_11904
  set dt : P.L := (Matrix.of fun b c => aux_sym_317 P (.inr (j c)) b).det with hdt
  set U : Finset P.L :=
    ((Finset.univ ×ˢ h_step_17131).image fun p : M × K => P.x (.inr p.1) p.2) ∪
    ((Finset.univ.filter fun p : M × M => p.1 ≠ p.2).image fun p =>
      P.x (.inr p.1) 𝓑.t - P.x (.inr p.2) 𝓑.t) ∪ {1, dt} ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => aux_sym_177 P j o a₀ a₁ i) ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i =>
      P.pd (.inr i) (aux_sym_177 P j o a₀ a₁ i)) ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => AuxNs336 P j o a₀ a₁ i) ∪
    ((Finset.univ ×ˢ Finset.univ.filter fun i => i ∉ Set.range j).image fun p : 𝓑.AuxNs73 × M =>
      aux_sym_5765 P j p.1 p.2) with hU
  set 𝒰 : Finset P.L := h_step_2485 ∪ h_step_1661 ∪ U with h𝒰
  set S : Finset F := Sc ∪ aux_sym_8288 ∪ S₀ ∪ {(N : F)} with hS
  set B : Set (aux_decl_252 F K) := B₁ ∪ B₂ ∪ B₃ ∪ ⋃ f ∈ Λ, h_step_14424 f with hB
  have h_step_43301 : ∀ i, ∀ f ∈ h_step_17131, P.x (.inr i) f ∈ U := fun i f hf => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2
      ⟨(i, f), Finset.mem_product.2 ⟨Finset.mem_univ _, hf⟩, rfl⟩))))))
  have h_step_6070 : ∀ i l, i ≠ l → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ U := fun i l aux_sym_5033 => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨(i, l), Finset.mem_filter.2 ⟨Finset.mem_univ _, aux_sym_5033⟩, rfl⟩))))))
  have aux_sym_8118 : (1 : P.L) ∈ U := by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp)))))
  have h_step_23503 : ∀ i ∉ insert o (Set.range j), aux_sym_177 P j o a₀ a₁ i ∈ U ∧ P.pd (.inr i) (aux_sym_177 P j o a₀ a₁ i) ∈ U :=
    fun i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact ⟨Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩)))), Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩)))⟩
  have h_step_28696 : ∀ u ∈ U, u ∈ 𝒰 := fun u hu => by rw [h𝒰]; exact Finset.mem_union_right _ hu
  have h_step_19504 : ∀ u ∈ h_step_1661, u ∈ 𝒰 := fun u hu => by
    rw [h𝒰]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hu)
  have h_step_42110 : ∀ i, ∀ u, u ∈ Ξ i ∨ u ∈ h_step_14826 i → u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰 := by
    intro i u hu
    rcases h_step_38022 i u (Finset.mem_union.2 hu) with hc | ⟨f, hf, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨hi, rfl⟩
    · exact ⟨h_step_19504 _ (h_step_26565 i u hc).1, h_step_19504 _ (h_step_26565 i u hc).2.1⟩
    · refine ⟨h_step_28696 _ (h_step_43301 i f (Finset.mem_union_left _ hf)), ?_⟩
      have hpd : P.pd (.inr i) (P.x (.inr i) f) = P.x (.inr i) (𝓑.D f) := by simp [P.fld_2950]
      rw [hpd]
      exact h_step_28696 _ (h_step_43301 i _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf)))
    · refine ⟨h_step_28696 _ (h_step_6070 i l (Ne.symm hl)), ?_⟩
      have hpd : P.pd (.inr i) (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) = 1 := by
        simp [P.fld_2950, Ne.symm hl, 𝓑.fld_969]
      rw [hpd]
      exact h_step_28696 _ aux_sym_8118
    · exact ⟨h_step_28696 _ (h_step_23503 i hi).1, h_step_28696 _ (h_step_23503 i hi).2⟩
  have h_step_25701 := AuxNs5539.card_ne_zero_of_number_field_poly_lem hbl h_step_28260 h_step_13826 aux_sym_5952 hrep P j o a₀ a₁ aux_sym_2965 h_step_45267 hM ho ha hg2 h_step_265 hH h_step_47354
    hn₁ hΦ₁ h_step_52115 hB₁ hn₂ hΦ₂ h_step_36391 h_step_39830 h_step_25045 h_step_22481 aux_sym_6804 hN hB₂ h_step_51972 h_step_52352 h_step_11691 h_step_1611 h_step_3575 h_step_149 h_step_54617 h_step_29741 hT hT' hdiff h_step_17131 Ψ h_step_44832 hΨ
    Φ h_step_7447 h_step_30061 h_step_39500 (fun f => by simp [hΦ]) U 𝒰 S B hU h𝒰 hS hB
  refine ⟨n₁ + n₂ + Ψ.card, Φ, 𝒰, S, Ξ, h_step_14826, B, h_step_25701.1, h_step_25701.2.1, h_step_25701.2.2.1, h_step_25701.2.2.2.1, hT, hT',
    h_step_42110, h_step_25701.2.2.2.2, ?_⟩
  intro x z E hE hx aux_sym_398 hz hsF hsB
  have hxB : ∀ i, x i ∉ B₁ ∧ x i ∉ B₂ ∧ x i ∉ B₃ ∧ ∀ f ∈ Λ, x i ∉ h_step_14424 f := fun i => by
    have h1 := (hx i).1
    rw [hB] at h1
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at h1
    exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, fun f hf => h1.2 f hf⟩
  have h_step_34320 : ∀ i f, Φ f ∈ (x i).1 := fun i f => (hx i).2.2 f
  have h_step_30419 : ∀ i, ∀ f ∈ Ψ, f ∈ (x i).1 := fun i f hf => by rw [← h_step_39500 f hf]; exact h_step_34320 i _
  have hmem : ∀ i, ∀ f ∈ (x i).1, P.x (.inr i) f ∈ z.A ∧ z.val (P.x (.inr i) f) = aux_sym_42 (x i) f :=
    fun i f hf => aux_sym_398.mem (.inr i) f hf
  have h_step_19002 : ∀ u, z.val u ≠ 0 → u ∈ z.A := fun u hu => by
    by_contra hn; exact hu (aux_sym_5167.aux_sym_9420.aux_sym_5258.NumberFieldPlaceNs13.aux_eq_zero_lem_42 z hn)
  have h_step_23455 : ∀ u ∈ U, z.val u ≠ 0 := fun u hu => hz u (h_step_28696 u hu)
  have h_step_30071 : ∀ f ∈ h_step_17131, f ∈ Ψ := fun f hf => Finset.mem_union_right _ hf
  have h_step_39098 : ∀ a, 𝓑.s a ∈ Ψ := fun a =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have h_step_54126 : ∀ a, 𝓑.D (𝓑.s a) ∈ Ψ := fun a =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Finset.mem_univ a, rfl⟩))
  have h_step_16484 : ∀ u ∈ h_step_54160, u ∈ h_step_17131 ∧ 𝓑.D u ∈ h_step_17131 := fun u hu =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hu),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hu))⟩
  have h_step_28669 : ∀ u ∈ h_step_25781, u ∈ h_step_17131 ∧ 𝓑.D u ∈ h_step_17131 := fun u hu =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hu),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hu))⟩
  have ev : ∀ i, ∀ f ∈ Ψ, aux_sym_42 (x i) f = z.val (P.x (.inr i) f) := fun i f hf =>
    (hmem i f (h_step_30419 i f hf)).2.symm
  obtain ⟨aux_sym_6395, h_step_49885, h_step_48045⟩ := h_step_6957 x z
    (fun i => ⟨(hxB i).1, (hx i).2.1, fun f => by rw [← h_step_7447]; exact h_step_34320 i _⟩) aux_sym_398
    (fun u hu => hz u (by rw [h𝒰]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hu)))
  obtain ⟨c, m, e, h_step_6859, h_step_55191⟩ := hch x z
    (fun i => ⟨(hxB i).2.1, (hx i).2.1, fun f => by rw [← h_step_30061]; exact h_step_34320 i _⟩) aux_sym_398
    (fun u hu => hz u (h_step_19504 u hu))
  set h_step_39549 : Finset F := (Finset.univ ×ˢ Λ).image (fun p : M × K => aux_sym_42 (x p.1) p.2) with h_step_5490
  set Hc : ℝ := G^[99] g * (1 + H) + G (G^[99] g) * (1 + G^[99] g * (1 + H) + 2 * H) with h_step_3871
  have aux_sym_4939 : (1 : ℝ) ≤ G^[99] g := by exact_mod_cast (show 1 ≤ G^[99] g by omega)
  have h_step_38091 : (0 : ℝ) ≤ G (G^[99] g) := Nat.cast_nonneg _
  have h_step_30118 : 0 ≤ Hc := by rw [h_step_3871]; positivity
  have h_step_3548 : ∀ s ∈ Sc ∪ h_step_39549, ht s ≤ Hc := by
    intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · have h1 := (h_step_22481 s hs).2
      have h2 : 0 ≤ (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + 2 * H) := by positivity
      rw [h_step_3871]; linarith
    · obtain ⟨⟨i, f⟩, hp, rfl⟩ := Finset.mem_image.1 hs
      have hf : f ∈ Λ := (Finset.mem_product.1 hp).2
      have h1 := h_step_30747 f hf (x i) ((hxB i).2.2.2 f hf)
      have aux_sym_799 := ((hx i).2.1.2.2 𝓑.t (Or.inl rfl)).2
      have aux_sym_4050 := ((hx i).2.1.2.2 y (Or.inr (Or.inl rfl))).2
      have h3 : (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + ht (aux_sym_42 (x i) 𝓑.t) + ht (aux_sym_42 (x i) y)) ≤
          G (G^[99] g) * (1 + G^[99] g * (1 + H) + 2 * H) := by
        apply mul_le_mul_of_nonneg_left _ h_step_38091; linarith
      have h4 : 0 ≤ (G^[99] g : ℝ) * (1 + H) := by positivity
      rw [h_step_3871]; linarith
  have hcov' : ∀ i (w : FinitePlace F), (∀ s ∈ S, w s = 1) → ∃ u ∈ h_step_54160, w (z.val (P.x (.inr i) u)) = 1 ∧
      ∀ a b, w (z.val (aux_sym_317 P (.inr i) a)) ≤ w (z.val (P.x (.inr i) (𝓑.D u))) ∧
        w (z.val (aux_sym_317 P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
          z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (aux_sym_317 P (.inr i) b)) ≤
            w (z.val (P.x (.inr i) (𝓑.D u))) ^ 3 := by
    intro i w hw
    have aux_sym_1515 : ∀ u ∈ h_step_20159, aux_sym_42 (x i) u ≠ 0 := fun u hu => by
      have hu1 := (h_step_16484 u (Finset.mem_insert_of_mem hu)).1
      rw [ev i u (h_step_30071 u hu1)]; exact h_step_23455 _ (h_step_43301 i u hu1)
    have h_step_35558 : IsNonarchimedean (w.1 : AbsoluteValue F ℝ) := fun a b => FinitePlace.add_le w a b
    obtain ⟨u, hu, hu1, hab⟩ := ((h_step_8070 (x i) H (hx i).2.1 aux_sym_1515) w.1).2 h_step_35558
      (fun c hc => (hw c (by rw [hS]; simp [hc])).le)
    have hu' := h_step_16484 u (Finset.mem_insert_of_mem hu)
    refine ⟨u, Finset.mem_insert_of_mem hu, ?_, fun a b => ⟨?_, ?_⟩⟩
    · rw [← ev i u (h_step_30071 u hu'.1)]; exact hu1
    · have h1 := (hab a b).1
      rw [ev i _ (h_step_39098 a), ev i _ (h_step_30071 _ hu'.2)] at h1
      exact h1
    · have h1 := (hab a b).2
      have m1 := (hmem i _ (h_step_30419 i _ (h_step_39098 a))).1
      have aux_sym_1112 := (hmem i _ (h_step_30419 i _ (h_step_54126 b))).1
      have aux_sym_9946 := (hmem i _ (h_step_30419 i _ (h_step_39098 b))).1
      have aux_sym_3185 := (hmem i _ (h_step_30419 i _ (h_step_54126 a))).1
      have h_step_52881 : 𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a) ∈ (x i).1 :=
        sub_mem (mul_mem (h_step_30419 i _ (h_step_39098 a)) (h_step_30419 i _ (h_step_54126 b)))
          (mul_mem (h_step_30419 i _ (h_step_39098 b)) (h_step_30419 i _ (h_step_54126 a)))
      have hW : aux_sym_42 (x i) (𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a)) =
          z.val (aux_sym_317 P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
            z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (aux_sym_317 P (.inr i) b) := by
        rw [← (hmem i _ h_step_52881).2, map_sub, map_mul, map_mul,
          aux_sym_5167.aux_sym_9420.aux_sym_5258.NumberFieldPlaceNs13.aux_lem_432 z (z.A.mul_mem m1 aux_sym_1112) (z.A.mul_mem aux_sym_9946 aux_sym_3185),
          aux_sym_5167.aux_sym_9420.aux_sym_5258.NumberFieldPlaceNs13.aux_lem_585 z m1 aux_sym_1112,
          aux_sym_5167.aux_sym_9420.aux_sym_5258.NumberFieldPlaceNs13.aux_lem_585 z aux_sym_9946 aux_sym_3185]
        unfold aux_sym_317; ring
      rw [hW, ev i _ (h_step_30071 _ hu'.2)] at h1
      exact h1
  have h_step_3081 : ∀ i a, aux_sym_317 P (.inr i) a ∈ z.A ∧ P.x (.inr i) (𝓑.D (𝓑.s a)) ∈ z.A := fun i a =>
    ⟨(hmem i _ (h_step_30419 i _ (h_step_39098 a))).1, (hmem i _ (h_step_30419 i _ (h_step_54126 a))).1⟩
  have h_step_39331 : dt ∈ U := by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp)))))
  have h_step_52233 : dt ∈ z.A := h_step_19002 _ (h_step_23455 _ h_step_39331)
  have h_step_39132 : dt⁻¹ ∈ z.A := aux_sym_398.inv _ h_step_52233 (h_step_23455 _ h_step_39331)
  have hadj : ∀ a b, (Matrix.of fun b c => aux_sym_317 P (.inr (j c)) b).adjugate a b ∈ z.A := by
    intro a b
    let A' : Matrix 𝓑.AuxNs73 𝓑.AuxNs73 z.A := fun b c => ⟨aux_sym_317 P (.inr (j c)) b, (h_step_3081 (j c) b).1⟩
    have hA' : z.A.subtype.mapMatrix A' = Matrix.of fun b c => aux_sym_317 P (.inr (j c)) b := by ext; rfl
    rw [← hA', ← RingHom.map_adjugate]
    exact (A'.adjugate a b).2
  have hdc : ∀ a b, matrixDef_7 P j a b ∈ z.A := fun a b => by
    unfold matrixDef_7
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact z.A.mul_mem h_step_39132 (hadj a b)
  have h_step_53664 : ∀ a, ∀ i ∉ Set.range j, aux_sym_5765 P j a i ∈ U := fun a i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inr (Finset.mem_image.2 ⟨(a, i), Finset.mem_product.2 ⟨Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, rfl⟩)
  have hUS : ∀ i ∉ insert o (Set.range j), AuxNs336 P j o a₀ a₁ i ∈ U := fun i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩))
  have hS0 : ∀ s ∈ S, s ≠ 0 := by
    intro s hs; rw [hS] at hs
    simp only [Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with ((hs | hs) | hs) | rfl
    · exact (h_step_22481 s hs).1
    · exact (h_step_54617 s hs).1
    · exact (h_step_11691 s hs).1
    · exact Nat.cast_ne_zero.2 (by omega)
  obtain ⟨h_step_29503, h_step_12352⟩ := alg_hom_log_le_of_number_field_lem hpf h_step_34820 h_step_28292 h_step_44231 h_step_7987 h_step_38882 h_step_45947 P j o a₀ a₁ k ho z S Sc h_step_39549
    Ξ h_step_14826 h_step_5891 h_step_54160 h_step_25781 c h m e r N E Hc aux_sym_398.const
    (fun i u hu => Finset.mem_inter.1 (hsub i (Finset.mem_union_left _ hu)))
    (fun i f hf => Finset.mem_inter.1 (hsub i (Finset.mem_union_right _
      (Finset.mem_map_of_mem _ (Finset.mem_union_right _ hf)))))
    (fun i f hf => (Finset.mem_inter.1 (hsub i (Finset.mem_union_right _
      (Finset.mem_map_of_mem _ (Finset.mem_union_left _ hf))))).1)
    hdiff aux_sym_8683
    (fun i u hu => ⟨hz _ (h_step_42110 i u (Finset.mem_union.1 hu)).1, hz _ (h_step_42110 i u (Finset.mem_union.1 hu)).2⟩)
    h_step_3081 hdc (fun a i hi => h_step_23455 _ (h_step_53664 a i hi)) (fun i => hz _ (h_step_19504 _ (hh i)))
    (fun i hi => h_step_23455 _ (hUS i hi)) h_step_6859 hr aux_sym_6804 aux_sym_398.inv (by rw [hS]; simp)
    ⟨𝓑.t, Finset.mem_insert_self _ _⟩ (fun s hs => by rw [hS]; simp [hs]) h_step_3548 h_step_30118 hcov'
    (fun w μ hw hμ => ⟨fun ν hν hS' h_step_46660 h_step_13106 => (h_step_55191 w μ hw hμ).1 ν hν hS'
      (fun i f hf => h_step_46660 _ (Finset.mem_image.2 ⟨(i, f), Finset.mem_product.2 ⟨Finset.mem_univ _, hf⟩, rfl⟩)) h_step_13106,
      (h_step_55191 w μ hw hμ).2⟩) hE hsF hsB
  obtain ⟨h_step_32617, h_step_7353, h_step_12864, -, h_step_13633, h2g, h_step_48636, h_step_48459⟩ := aux_le_lem_9859 hbl aux_sym_5952 g k
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast aux_sym_6804
  have h_step_6812 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hℓ : Real.log N ≤ G^[110] (g + k) := by
    have h1 : Real.log N ≤ Real.log ((2 : ℝ) ^ G^[99] (g + k)) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hN)
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h3 : (G^[99] (g + k) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_step_32617 99 (by norm_num) _ le_rfl
    have h4 : (0 : ℝ) ≤ G^[99] (g + k) := Nat.cast_nonneg _
    have h5 : (G^[99] (g + k) : ℝ) * Real.log 2 ≤ G^[99] (g + k) := mul_le_of_le_one_right h4 h2.le
    linarith
  have h_step_26713 : g ≤ G^[110] g := by simpa using h_step_7353 0 (by norm_num) g le_rfl
  have h_step_55984 : (1 : ℝ) ≤ G^[110] g := by exact_mod_cast (show 1 ≤ G^[110] g by omega)
  have h_step_3337 : (g : ℝ) ≤ G^[110] g := by exact_mod_cast h_step_26713
  have h_step_31682 : (G^[110] g : ℝ) ≤ (G^[110] g : ℝ) ^ 2 := by nlinarith
  have h_step_19416 : (G^[110] g : ℝ) * G^[110] g = (G^[110] g : ℝ) ^ 2 := by ring
  have h_step_22780 : (G^[99] g : ℝ) ≤ G^[110] g := by exact_mod_cast h_step_7353 99 (by norm_num) g le_rfl
  have h_step_54144 : (G (G^[99] g) : ℝ) ≤ G^[110] g := by
    have : G (G^[99] g) = G^[100] g := (Function.iterate_succ_apply' G 99 g).symm
    rw [this]; exact_mod_cast h_step_7353 100 (by norm_num) g le_rfl
  have hMg : (Fintype.card M : ℝ) ≤ g := by exact_mod_cast hM
  have h_step_48458 : (Fintype.card 𝓑.AuxNs73 : ℝ) ≤ g := by exact_mod_cast aux_sym_2965.card_le
  have hC : ((Sc.card : ℝ) + h_step_39549.card) ≤ 2 * (G^[110] g : ℝ) ^ 2 := by
    have h1 : h_step_39549.card ≤ Fintype.card M * Λ.card := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_univ]
    have h_step_48525 : (h_step_39549.card : ℝ) ≤ Fintype.card M * Λ.card := by exact_mod_cast h1
    have h2 : (Λ.card : ℝ) ≤ G^[99] g := by exact_mod_cast h_step_36391
    have h3 : (Sc.card : ℝ) ≤ G^[99] g := by exact_mod_cast h_step_25045
    have h4 : (Fintype.card M : ℝ) * Λ.card ≤ G^[110] g * G^[110] g :=
      mul_le_mul (hMg.trans h_step_3337) (h2.trans h_step_22780) (Nat.cast_nonneg _) (by linarith)
    linarith
  have h_step_29896 : Hc ≤ 4 * (G^[110] g : ℝ) ^ 2 * (1 + H) := by
    rw [h_step_3871]
    have h1 : (G^[99] g : ℝ) * (1 + H) ≤ G^[110] g * (1 + H) := mul_le_mul_of_nonneg_right h_step_22780 (by linarith)
    have h2 : (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + 2 * H) ≤
        G^[110] g * (1 + G^[110] g * (1 + H) + 2 * H) :=
      mul_le_mul h_step_54144 (by linarith) (by positivity) (by linarith)
    have e1 : (G^[110] g : ℝ) * (1 + H) ≤ (G^[110] g : ℝ) ^ 2 * (1 + H) :=
      mul_le_mul_of_nonneg_right h_step_31682 (by linarith)
    have e2 : (G^[110] g : ℝ) * (1 + G^[110] g * (1 + H) + 2 * H) =
        (G^[110] g : ℝ) ^ 2 * (1 + H) + G^[110] g * (1 + 2 * H) := by ring
    have aux_sym_7858 : (G^[110] g : ℝ) * (1 + 2 * H) ≤ 2 * ((G^[110] g : ℝ) ^ 2 * (1 + H)) := by
      have : (G^[110] g : ℝ) * (1 + 2 * H) ≤ 2 * ((G^[110] g : ℝ) * (1 + H)) := by nlinarith
      linarith
    linarith
  have hκ : auxDef_2054 (Fintype.card M) (Fintype.card 𝓑.AuxNs73) ≤ 8 * (G^[110] g : ℝ) ^ 4 := by
    refine (aux_le_lem_7771 _ _).trans ?_
    have h_step_45149 : (10 : ℝ) ^ 6 * 2 ^ g ≤ G^[110] g := by exact_mod_cast h2g
    have hI2 : (2 : ℝ) ^ Fintype.card 𝓑.AuxNs73 ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) aux_sym_2965.card_le
    have hA : (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.AuxNs73 * 2 ^ Fintype.card 𝓑.AuxNs73) ≤ 2 * (G^[110] g) ^ 2 := by
      have h1 : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
      have h3 : (Fintype.card 𝓑.AuxNs73 : ℝ) * 2 ^ Fintype.card 𝓑.AuxNs73 ≤ g * 2 ^ g :=
        mul_le_mul h_step_48458 hI2 (by positivity) (Nat.cast_nonneg _)
      have h4 : (10 : ℝ) ^ 6 * (g * 2 ^ g) ≤ G^[110] g * G^[110] g := by
        have : (10 : ℝ) ^ 6 * (g * 2 ^ g) = g * (10 ^ 6 * 2 ^ g) := by ring
        rw [this]; exact mul_le_mul h_step_3337 h_step_45149 (by positivity) (by linarith)
      have h5 : (10 : ℝ) ^ 6 ≤ 10 ^ 6 * 2 ^ g := le_mul_of_one_le_right (by norm_num) h1
      have aux_sym_10106 : (10 : ℝ) ^ 6 * (Fintype.card 𝓑.AuxNs73 * 2 ^ Fintype.card 𝓑.AuxNs73) ≤ 10 ^ 6 * (g * 2 ^ g) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
      have h7 : (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.AuxNs73 * 2 ^ Fintype.card 𝓑.AuxNs73) =
        10 ^ 6 + 10 ^ 6 * (Fintype.card 𝓑.AuxNs73 * 2 ^ Fintype.card 𝓑.AuxNs73) := by ring
      linarith
    have hB : ((Fintype.card M : ℝ) + 1) ^ 2 ≤ 4 * (G^[110] g) ^ 2 := by
      have h1 : (Fintype.card M : ℝ) + 1 ≤ 2 * G^[110] g := by linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (2 * (G^[110] g : ℝ)) ^ 2 = 4 * (G^[110] g) ^ 2 := by ring
      linarith
    calc (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.AuxNs73 * 2 ^ Fintype.card 𝓑.AuxNs73) * (Fintype.card M + 1) ^ 2
        ≤ (2 * (G^[110] g) ^ 2) * (4 * (G^[110] g) ^ 2) := mul_le_mul hA hB (by positivity) (by positivity)
      _ = 8 * (G^[110] g : ℝ) ^ 4 := by ring
  have aux_sym_6640 : (1 : ℝ) ≤ k + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h_step_49439 : 1000 * (G^[110] g : ℝ) ^ 10 ≤ G' g := by exact_mod_cast h_step_48459
  have h_step_46288 : 1000 * (G^[110] (g + k) : ℝ) ^ 10 ≤ G' (g + k) := by exact_mod_cast h_step_48636
  have h_step_34054 : (G^[110] g : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_step_12864
  have h_step_25218 := fun κ (hκ' : κ ≤ 8 * (G^[110] g : ℝ) ^ 4) => aux_le_lem_2106 (T₀ := G^[110] g)
    (T := G^[110] (g + k)) (a := G^[99] g) (aux_sym_2850 := Fintype.card M) (C := Sc.card + h_step_39549.card) (Hc := Hc)
    (ℓ := Real.log N) (κ := κ) (H₀ := H₀) (H := H) (E := E) (aux_sym_5128 := G' g) (aux_sym_6097 := G' (g + k)) (aux_sym_2730 := k + 1)
    h_step_55984 h_step_34054 h_step_22780 (Nat.cast_nonneg _) (hMg.trans h_step_3337)
    (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC h_step_30118 h_step_29896 h_step_6812
    (by exact_mod_cast hℓ) hκ' h_step_265 hH hE aux_sym_6640 h_step_49439 h_step_46288
  refine ⟨fun i => ?_, aux_sym_6395, h_step_49885, fun i hi => ⟨(h_step_48045 i hi).1, (h_step_48045 i hi).2.1, fun a => ?_,
    fun i' hi' => ⟨(h_step_48045 i hi).2.2 i' hi', ?_⟩⟩⟩
  · have h_step_53550 := hlo P.L (P.pd (.inr i)) (P.x (.inr i)) z (x i)
      (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) _ (hxB i).2.2.1 (hmem i) aux_sym_398.const
      (fun f => aux_sym_5167.aux_sym_9420.aux_sym_5258.DerivationMatrixNs7.aux_eq_lem_9527 P i f) aux_sym_398.inv
      (fun u hu => ⟨h_step_30419 i u (h_step_30071 u (h_step_28669 u hu).1), h_step_30419 i _ (h_step_30071 _ (h_step_28669 u hu).2), by
        rw [ev i u (h_step_30071 u (h_step_28669 u hu).1)]; exact h_step_23455 _ (h_step_43301 i u (h_step_28669 u hu).1)⟩)
      (fun s hs => Finset.mem_map_of_mem _ (by rw [hS]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hs)))
      (add_nonneg hE (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (div_nonneg (mul_nonneg
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h_step_30118) (by linarith)) (by linarith)))) (h_step_29503 i)
    have hy0 := le_of_number_field_lem_103 (aux_sym_42 (x i) y)
    have := (h_step_25218 _ hκ).1
    linarith
  · have h1 := (h_step_12352 i hi i hi).1 a
    have := (h_step_25218 _ hκ).2
    linarith
  · have h1 := (h_step_12352 i hi i' hi').2
    have := (h_step_25218 _ hκ).2
    linarith

end AuxNs3019.AuxNs6255
