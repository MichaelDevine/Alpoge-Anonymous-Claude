module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Integration.IntegralPrimeExp
public import Proofs.Measure.MeasureGaloisNumberField133
public import Proofs.Galois.GaloisNumberFieldAlgHomLe34
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq30
public import Proofs.Galois.GaloisNumberFieldFinrank2
public import Proofs.Galois.GaloisNumberFieldExpLe
public import Proofs.Galois.GaloisNumberFieldExpLe3
public import Proofs.Galois.GaloisNumberFieldExp4
public import Proofs.Galois.GaloisNumberFieldLogLe5
public import Proofs.Galois.GaloisNumberFieldExpLe4
public import Proofs.Galois.GaloisNumberFieldNnreal
public import Proofs.Galois.GaloisNumberFieldPrimeLe

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


open AuxNs6602

open Classical in
theorem aux_le_lem_5106 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) (hR : galoisNumberFieldExpDef L) (hC : AuxNs4586 (idealAlgHomPrimeDef L)) :
    ∃ K₀ Q cH : ℕ, ∀ (β₀ A a : ℝ), 0 < β₀ → β₀ ≤ 1 / 10 → 12 ≤ A → 0 ≤ a → ∀ h_step_22687 : ℕ,
    ∃ aux_sym_10075 aux_sym_1105 c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ B : ℝ, ∃ x₀ : ℝ,
    ∀ AuxStruct101 : aux_sym_2318 L β₀ A a c B, x₀ ≤ AuxStruct101.x → 1 ≤ AuxStruct101.I → Nonempty (AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105) := by
  obtain ⟨Q, hQp, h_step_30660, h_step_17269⟩ := number_field_prime_le_lem L
  obtain ⟨h_step_48579, h_step_52760⟩ := aux_exists_lem_279 L hH 20
  obtain ⟨h_step_50520, h_step_23129, h_step_36281⟩ := aux_le_lem_4629 hR
  obtain ⟨X₀, h_step_36059⟩ := prime_le_lem_7 hC
  refine ⟨max Q (NumberField.discr L).natAbs, Q, max h_step_48579 1, ?_⟩
  intro β₀ A a hβ₀ h_step_10314 hA ha h_step_22687
  have aux_sym_1538 : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  obtain ⟨c', h_step_41243, h_step_31698⟩ := aux_sym_10207.AuxNs205.log_le_lem_567 hH (h_step_22687 + 8) (by omega)
  have h_step_6216 : 5 * ((h_step_22687 + 2 : ℕ) : ℝ) * h_step_50520 + 1 ≤ ((5 * (h_step_22687 + 2) * ⌈h_step_50520⌉₊ + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil h_step_50520
    push_cast
    nlinarith
  obtain ⟨h_step_15759, aux_sym_5406⟩ := exp_log_le_lem_13 a ha (max h_step_48579 1) (Fintype.card (L ≃ₐ[ℚ] L)) (h_step_22687 + 2)
    (5 * (h_step_22687 + 2) * ⌈h_step_50520⌉₊ + 1) c' (h_step_22687 + 8) h_step_22687 h_step_50520 h_step_23129 (by omega) (by omega) rfl h_step_41243 h_step_6216
  refine ⟨h_step_22687 + 2, 5 * (h_step_22687 + 2) * ⌈h_step_50520⌉₊ + 1, max h_step_15759 (max h_step_48579 1), fun c hc B => ?_⟩
  obtain ⟨h_step_8527, hxp⟩ := aux_sym_5406 c (le_of_max_le_left hc) B
  obtain ⟨h_step_48279, hxs⟩ := log_sqrt_le_lem_59 a ha (max h_step_48579 1) (Fintype.card (L ≃ₐ[ℚ] L)) (max Q (NumberField.discr L).natAbs)
    aux_sym_1538 h_step_50520 B
  obtain ⟨h_step_2432, hxg⟩ := exp_log_le_lem_100 a ha
  obtain ⟨h_step_26700, hxt⟩ := exp_log_le_lem_17 a ha
  refine ⟨max (max (max h_step_8527 h_step_48279) (max h_step_2432 h_step_26700)) (max X₀ 100), fun AuxStruct101 hx hI => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨h_step_43898, hxs'⟩, h_step_12197, h_step_19638⟩, h_step_24569, h_step_6518⟩ := hx
  have hS := AuxStruct101.aux_sym_4392
  have hx1 : (1 : ℝ) ≤ AuxStruct101.x := by linarith
  have hx0 : (0 : ℝ) < AuxStruct101.x := by linarith
  have hcpos : 1 ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hc)
  have aux_sym_9572 : (1 : ℝ) ≤ AuxStruct101.sc.T := by linarith [AuxStruct101.sc.aux_sym_5686]
  have h_step_23650 : (1 : ℝ) ≤ AuxStruct101.h := le_trans (one_le_pow₀ aux_sym_9572) hS.fld_2143
  have aux_sym_8602 : (0 : ℝ) < AuxStruct101.h := by linarith
  have h_step_17128 : (1 : ℝ) ≤ AuxStruct101.h * AuxStruct101.sc.T := by nlinarith
  have h_step_11548 : (1 : ℝ) ≤ AuxStruct101.sc.lo := le_trans (one_le_pow₀ h_step_17128) hS.aux_sym_4805
  have h_step_40926 : AuxStruct101.sc.lo ≤ AuxStruct101.sc.Y := by
    obtain ⟨P, hP⟩ : AuxStruct101.sc.ω.S.Nonempty := by
      by_contra aux_sym_8036
      rw [Finset.not_nonempty_iff_eq_empty] at aux_sym_8036
      have := AuxStruct101.sc.ω.aux_sym_7409
      rw [aux_sym_8036, Finset.sum_empty] at this
      exact zero_ne_one this
    exact le_trans (AuxStruct101.sc.aux_sym_7862 P hP).1 (AuxStruct101.sc.aux_sym_7862 P hP).2
  have aux_sym_2752 : (1 : ℝ) ≤ auxDef_8068 a (max h_step_48579 1) := by
    unfold auxDef_8068
    have : (0 : ℝ) ≤ ((max h_step_48579 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h_step_53387 : X₀ ≤ AuxStruct101.x ^ auxDef_8068 a (max h_step_48579 1) := by
    refine le_trans h_step_24569 ?_
    calc AuxStruct101.x = AuxStruct101.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ AuxStruct101.x ^ auxDef_8068 a (max h_step_48579 1) := Real.rpow_le_rpow_of_exponent_le hx1 aux_sym_2752
  obtain ⟨q₀, h_step_13674, h_step_11244, h_step_11828, h_step_22039⟩ := h_step_36059 _ h_step_53387
  obtain ⟨h_step_43784, h_step_34391, h_step_48475, h_step_11638, h_step_13800, h_step_4428, h_step_49575, h_step_24399, hxq, h_step_56136, h_step_6963, h_step_27679, h_step_18388, h_step_55426⟩ :=
    hxs AuxStruct101.x hxs' AuxStruct101.sc.lo AuxStruct101.sc.Y AuxStruct101.w.aux_sym_9065 AuxStruct101.q q₀ h_step_11548 h_step_40926 hS.log_fld_51 hS.aux_sym_5715 AuxStruct101.log_fld_26 (Nat.cast_pos.2 (Nat.pos_of_ne_zero AuxStruct101.fld_337.out)) h_step_11828 h_step_22039
  have h_step_16091 : 10 * h_step_50520 * max AuxStruct101.w.aux_sym_9065 1 ≤ auxDef_11631 (Fintype.card (L ≃ₐ[ℚ] L)) q₀ AuxStruct101.x a := by
    rwa [abs_of_pos (by linarith : (0 : ℝ) < h_step_50520)] at h_step_49575
  set Z := auxDef_11631 (Fintype.card (L ≃ₐ[ℚ] L)) q₀ AuxStruct101.x a with h_step_28647
  obtain ⟨h_step_37144, h_step_44386, h_step_26039, h_step_17782, h_step_32498, h_step_34613, h_step_31706, h_step_56121, hB1, h_step_29988, h_step_29741, h_step_7464, h_step_22097, h_step_54147, hγ, hβ₁⟩ :=
    hxp AuxStruct101.x AuxStruct101.sc.T AuxStruct101.h AuxStruct101.sc.lo AuxStruct101.sc.Y AuxStruct101.sc.ω.Λ AuxStruct101.w.aux_sym_9065 Z h_step_43898 hS.aux_sym_5686 hS.fld_2143 hS.aux_sym_4805 hS.fld_1990 h_step_40926
      hS.log_fld_51 h_step_48475 h_step_43784 h_step_16091
  have aux_sym_1266 : (1 : ℝ) ≤ Z := by linarith
  have h_step_36643 : Z ≤ Z ^ (h_step_22687 + 2) := le_self_pow₀ aux_sym_1266 (by omega)
  have h_step_51409 : (100 : ℝ) ≤ Z ^ (h_step_22687 + 2) := le_trans h_step_34391 h_step_36643
  have h_step_26071 : AuxStruct101.w.aux_sym_9065 ^ 10 ≤ Z ^ (h_step_22687 + 2) := le_trans h_step_11638 h_step_36643
  have hn1 : 1 ≤ ⌈Z⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨c'', sc', aux_sym_1661, h_step_22505, h_step_50089, hY', hn', hT', aux_sym_7719, hτ', hG', ⟨ℛ⟩⟩ :=
    h_step_31698 AuxStruct101.w AuxStruct101.sc (Z ^ (h_step_22687 + 2)) ⌈Z⌉₊ (AuxStruct101.h * AuxStruct101.x * Z ^ (h_step_22687 + 2))
      (aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs1736.mono (w := AuxStruct101.w) h_step_31706 hS.fld_916) hS.aux_sym_3345 hS.fld_1650 h_step_51409 h_step_26071 h_step_26039 hn1 h_step_56121
      hB1 h_step_29988 h_step_29741
  have h_step_38154 : (0 : ℝ) < Z ^ (h_step_22687 + 2) := lt_of_lt_of_le one_pos (le_trans aux_sym_1266 h_step_36643)
  have h_step_1054 : (0 : ℝ) < Z := lt_of_lt_of_le one_pos aux_sym_1266
  have he'' : sc'.e = (sc'.T ^ (h_step_22687 + 8))⁻¹ := by rw [aux_sym_7719, hT']
  have h_step_6479 : 0 < AuxStruct101.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) AuxStruct101.fld_2507
  have h_step_2837 : AuxStruct101.x ^ 6 ≤ ((⌈AuxStruct101.x ^ 6⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h_step_42681 : ((⌈AuxStruct101.x ^ 6⌉₊ : ℕ) : ℝ) ≤ AuxStruct101.x ^ 7 := by
    have h1 : ((⌈AuxStruct101.x ^ 6⌉₊ : ℕ) : ℝ) < AuxStruct101.x ^ 6 + 1 := Nat.ceil_lt_add_one (by positivity)
    have aux_sym_10106 : (1 : ℝ) ≤ AuxStruct101.x ^ 6 := one_le_pow₀ hx1
    have h2 : AuxStruct101.x ^ 6 + 1 ≤ AuxStruct101.x ^ 7 := by
      rw [pow_succ]
      have h7 : AuxStruct101.x ^ 6 * 2 ≤ AuxStruct101.x ^ 6 * AuxStruct101.x := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    linarith
  have h_step_26417 : (0 : ℝ) < ((⌈AuxStruct101.x ^ 6⌉₊ : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) h_step_2837
  have h_step_37799 : 0 < ⌈AuxStruct101.x ^ 6⌉₊ := by exact_mod_cast h_step_26417
  have h_step_15339 : AuxStruct101.x ^ (-6 : ℝ) = (AuxStruct101.x ^ 6)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have h_step_55260 : AuxStruct101.x ^ (-7 : ℝ) = (AuxStruct101.x ^ 7)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have h_step_23140 : AuxStruct101.η * AuxStruct101.x ^ (-7 : ℝ) ≤ AuxStruct101.η / ((⌈AuxStruct101.x ^ 6⌉₊ : ℕ) : ℝ) := by
    rw [h_step_55260, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left h_step_6479.le h_step_26417 h_step_42681
  have h_step_52191 : AuxStruct101.η / ((⌈AuxStruct101.x ^ 6⌉₊ : ℕ) : ℝ) ≤ AuxStruct101.η * AuxStruct101.x ^ (-6 : ℝ) := by
    rw [h_step_15339, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left h_step_6479.le (by positivity) h_step_2837
  have h_step_14831 : 0 < AuxStruct101.η / ((⌈AuxStruct101.x ^ 6⌉₊ : ℕ) : ℝ) := div_pos h_step_6479 h_step_26417
  have h_step_41853 : AuxStruct101.η / ((⌈AuxStruct101.x ^ 6⌉₊ : ℕ) : ℝ) ≤ 1 / 50 :=
    le_trans (div_le_self h_step_6479.le (by exact_mod_cast h_step_37799)) AuxStruct101.fld_1681
  have hK₁ : ((⌈AuxStruct101.x ^ 6⌉₊ * AuxStruct101.K : ℕ) : ℝ) * (AuxStruct101.η / ((⌈AuxStruct101.x ^ 6⌉₊ : ℕ) : ℝ)) = Real.log AuxStruct101.x := by
    rw [← AuxStruct101.aux_sym_8422]; push_cast; field_simp
  obtain ⟨h_step_32042, h_step_11416, h_step_51922, h_step_36758⟩ := hxt AuxStruct101.x h_step_19638 AuxStruct101.η (AuxStruct101.η / ((⌈AuxStruct101.x ^ 6⌉₊ : ℕ) : ℝ)) AuxStruct101.h Z q₀
    (⌈AuxStruct101.x ^ 6⌉₊ * AuxStruct101.K) aux_sym_8602 h_step_14831 h_step_41853 AuxStruct101.fld_2507 h_step_23140 hK₁ hxq h_step_56136
  have h_step_30075 : (1 : ℝ) ≤ q₀ := le_trans hx1 hxq
  have h_step_38481 : (1 : ℝ) ≤ AuxStruct101.x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have h_step_29175 : (q₀ : ℝ) ^ 3 ≤ Z := by
    have h3 : (q₀ : ℝ) ^ 3 ≤ (q₀ : ℝ) ^ 10 := pow_le_pow_right₀ h_step_30075 (by norm_num)
    have h_step_42554 : (q₀ : ℝ) ^ 10 ≤ (q₀ : ℝ) ^ 10 * AuxStruct101.x ^ (4 * (a + 30)) :=
      le_mul_of_one_le_right (by positivity) h_step_38481
    linarith
  have h_step_31781 : (q₀ : ℝ) ^ 2 ≤ Z := le_trans (pow_le_pow_right₀ h_step_30075 (by norm_num)) h_step_29175
  have h_step_40449 : 0 ≤ AuxStruct101.h * AuxStruct101.x := by positivity
  have h_step_4520 : ∀ g : aux_sym_6503, (g.K : ℝ) ≤ Z → Real.exp (g.K * g.η) ≤ Z → AuxStruct101.h * AuxStruct101.x / (Real.exp 1 * Z) ≤ g.β →
      g.β ≤ AuxStruct101.h * AuxStruct101.x → AuxStruct101.w.AuxNs3444 (h_step_22687 + 8) sc' g := by
    intro g hK hE hb1 hb2
    obtain ⟨h_step_28123, h_step_35999, h_step_38957, h_step_34540, -, -⟩ := hβ₁ g.β hb1 hb2
    have h_step_12496 := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs1736.mono (w := AuxStruct101.w) h_step_34613 hS.fld_916
    have hw : aux_sym_4585 (h_step_22687 + 8) sc' g sc'.T := by
      unfold aux_sym_9833.aux_sym_4585
      rw [hT', h_step_50089, hY', h_step_22505]
      exact ⟨le_trans hK h_step_36643, le_trans hE h_step_36643, h_step_35999, h_step_38957, h_step_34540, hS.fld_1650, h_step_12496.aux_decl_403, hS.aux_sym_3345⟩
    refine ⟨⟨⟨le_of_eq he'', ?_⟩, hw⟩, hw, ?_, ?_⟩
    · rw [hτ']
      exact inv_anti₀ (pow_pos h_step_38154 _) (le_trans (pow_le_pow_right₀ (le_trans aux_sym_1266 h_step_36643) aux_sym_1661) h_step_28123)
    · rw [hT', h_step_22505, h_step_50089]; exact h_step_12496
    · rw [hT']; exact h_step_26071
  obtain ⟨cp, hcp⟩ := h_step_36281 AuxStruct101.w.toAuxStruct6 AuxStruct101.w.aux_sym_9065 AuxStruct101.w.m0 AuxStruct101.w.fld_2853
  obtain ⟨s, hs, hscard⟩ := finrank_finset_iff_lem_2 (L := L) (q₀ ^ 2)
  have h_step_21179 : Q ≤ max Q (NumberField.discr L).natAbs := le_max_left _ _
  have h_step_34543 : max Q (NumberField.discr L).natAbs < q₀ := by exact_mod_cast h_step_24399
  have h_step_883 : q₀ ≤ q₀ ^ 2 := Nat.le_self_pow (by norm_num) _
  have hmem : ∀ p : aux_sym_360 L, p ∈ s.filter (fun p : aux_sym_360 L => max Q (NumberField.discr L).natAbs < (p.1.P : ℕ) ∨
      (p.1.P : ℕ) = Q) ↔ (max Q (NumberField.discr L).natAbs < (p.1.P : ℕ) ∧ (p.1.P : ℕ) ≤ q₀ ^ 2) ∨
      (p.1.P : ℕ) = Q := by
    intro p
    rw [Finset.mem_filter, hs]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr h2
    · rintro (⟨h1, h2⟩ | h2)
      · exact ⟨h2, Or.inl h1⟩
      · exact ⟨by omega, Or.inr h2⟩
  set supp := s.filter (fun p : aux_sym_360 L => max Q (NumberField.discr L).natAbs < (p.1.P : ℕ) ∨ (p.1.P : ℕ) = Q)
    with hsupp
  have h_step_17517 : ∀ p ∈ supp, 5 ≤ (p.1.P : ℕ) := by
    intro p hp
    rcases (hmem p).1 hp with ⟨h1, -⟩ | h2 <;> omega
  have hleq : ∀ p ∈ supp, (p.1.P : ℕ) ≤ q₀ ^ 2 := fun p hp => (hs p).1 (Finset.mem_filter.1 hp).1
  have aux_sym_4045 := fun (p : aux_sym_360 L) (hp : p ∈ supp) =>
    hxg AuxStruct101.x h_step_12197 AuxStruct101.h Z q₀ (p.1.P : ℕ) aux_sym_8602 (h_step_17517 p hp) (hleq p hp) hxq h_step_56136
  have h_step_617 : 0 < auxDef_9361 AuxStruct101.h AuxStruct101.x q₀ := by unfold auxDef_9361; positivity
  have h_step_35018 : AuxStruct101.h * AuxStruct101.x / (Real.exp 1 * Z) ≤ auxDef_9361 AuxStruct101.h AuxStruct101.x q₀ := by
    unfold auxDef_9361
    refine div_le_div_of_nonneg_left h_step_40449 (by positivity) ?_
    have : Z ≤ Real.exp 1 * Z := le_mul_of_one_le_left h_step_1054.le (by linarith [Real.add_one_le_exp (1 : ℝ)])
    linarith
  have h_step_34445 : auxDef_9361 AuxStruct101.h AuxStruct101.x q₀ ≤ AuxStruct101.h * AuxStruct101.x := by
    unfold auxDef_9361
    exact div_le_self h_step_40449 (one_le_pow₀ h_step_30075)
  have h_step_50019 : ((h_step_22687 + 8 : ℕ) : ℝ) ≤ sc'.T := by
    rw [hT']; exact le_trans (by exact_mod_cast h_step_41243) h_step_22097
  have h_step_48790 : ∀ y : ℝ, y ≤ Z → y ≤ Real.exp (sc'.T ^ 5) := by
    intro y hy
    have h1 : Z ≤ sc'.T ^ 5 := by
      rw [hT']
      exact le_trans h_step_36643 (le_self_pow₀ (le_trans aux_sym_1266 h_step_36643) (by norm_num))
    linarith [Real.add_one_le_exp (sc'.T ^ 5)]
  have h_step_54112 : AuxStruct101.w.aux_sym_9065 ≤ Real.exp (sc'.T ^ 5) := by
    refine h_step_48790 _ (le_trans (le_max_left _ 1) (le_trans ?_ h_step_16091))
    have : (1 : ℝ) ≤ 10 * h_step_50520 := by linarith
    have h0 : (0 : ℝ) ≤ max AuxStruct101.w.aux_sym_9065 1 := le_trans zero_le_one (le_max_right _ _)
    exact le_mul_of_one_le_left h0 this
  have h_step_4054 : sc'.G ≤ Real.exp (sc'.T ^ 5) := by
    rw [hG', hT']
    have hc : (Z ^ (h_step_22687 + 2)) ^ c'' ≤ (Z ^ (h_step_22687 + 2)) ^ c' := pow_le_pow_right₀ (le_trans aux_sym_1266 h_step_36643) aux_sym_1661
    calc AuxStruct101.h * AuxStruct101.x * Z ^ (h_step_22687 + 2) * (Z ^ (h_step_22687 + 2)) ^ c''
        ≤ AuxStruct101.h * AuxStruct101.x * Z ^ (h_step_22687 + 2) * (Z ^ (h_step_22687 + 2)) ^ c' :=
          mul_le_mul_of_nonneg_left hc (mul_nonneg h_step_40449 h_step_38154.le)
      _ = AuxStruct101.h * AuxStruct101.x * (Z ^ (h_step_22687 + 2)) ^ (c' + 1) := by ring
      _ ≤ _ := h_step_7464
  let G : ∀ p : aux_sym_360 L, p ∈ supp → aux_sym_6503 := fun p hp =>
    auxDef_4700 AuxStruct101.x a AuxStruct101.h q₀ (p.1.P : ℕ) h_step_617 (aux_sym_4045 p hp).1 (aux_sym_4045 p hp).2.1
  have h_step_48987 : ∀ p (hp : p ∈ supp), AuxStruct101.w.AuxNs3444 (h_step_22687 + 8) sc' (G p hp) := fun p hp =>
    h_step_4520 _ (aux_sym_4045 p hp).2.2.2.2.2.2.2.1 (aux_sym_4045 p hp).2.2.2.2.2.2.2.2.1 h_step_35018 h_step_34445
  have h_step_17594 : ∀ g : aux_sym_6503, g.β ≤ AuxStruct101.h * AuxStruct101.x → g.β * sc'.T ≤ AuxStruct101.h * AuxStruct101.x * Z ^ (h_step_22687 + 2) := by
    intro g hg
    rw [hT']
    exact mul_le_mul_of_nonneg_right hg h_step_38154.le
  have h_step_26611 : ∀ p : aux_sym_360 L, ∃ S : AuxNs2966 AuxStruct101.w.toAuxStruct6 cp p, ∀ hp : p ∈ supp,
      S.len ≤ Real.exp ((sc'.T ^ 5) ^ h_step_50520 * h_step_50520) ∧
      Indep S (auxDef_2511 ℛ (G p hp)) ((G p hp).β * Z).toNNReal sc'.T
        (h_step_50520 * max AuxStruct101.w.aux_sym_9065 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2))) := by
    intro p
    by_cases hp : p ∈ supp
    · obtain ⟨hA1, h_step_6701⟩ := (hβ₁ _ h_step_35018 h_step_34445).2.2.2.2
      obtain ⟨S, h1, h2⟩ := exp_le_lem_290 ℛ h_step_23129 hcp p (G p hp) Z (by omega) h_step_50019 he''
        (by rw [h_step_50089, hY']; exact h_step_40926) (h_step_48987 p hp) (h_step_17594 _ h_step_34445) hA1 (by rw [hT']; exact h_step_6701) h_step_4054 h_step_54112
      exact ⟨S, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(aux_lem_7885 hcp p).some, fun h => absurd h hp⟩
  have h_step_36020 : (0 : ℝ) < q₀ := by linarith
  have hu : (0 : ℝ) < (q₀ : ℝ) ^ AuxStruct101.sc.n * AuxStruct101.sc.lo ^ 3 := mul_pos (pow_pos h_step_36020 _) (pow_pos (by linarith) _)
  have h_step_39948 : (q₀ : ℝ) ^ AuxStruct101.sc.n * AuxStruct101.sc.lo ^ 3 ≤ AuxStruct101.q := by rw [hS.n_eq]; exact h_step_55426
  obtain ⟨r', h_step_2462, h_step_15027⟩ := aux_le_lem_5862 (by omega : 2 ≤ Q) hu h_step_39948
  have hℓ : 0 ≤ Real.exp ((sc'.T ^ 5) ^ h_step_50520 * h_step_50520) := (Real.exp_pos _).le
  have hcard : (supp.card : ℝ) ≤ Z := by
    have h1 : (supp.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_filter_le _ _
    have h2 : (Module.finrank ℚ L : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    have h3 := hscard
    rw [h2] at h3
    push_cast at h3
    linarith
  have h_step_21581 : aux_sym_153 (fun p => Classical.choose (h_step_26611 p)) supp ≤
      Real.exp (Z ^ (5 * (h_step_22687 + 2) * ⌈h_step_50520⌉₊ + 1)) := by
    have h1 := log_card_le_of_finset_lem_15 (fun p => Classical.choose (h_step_26611 p)) supp hℓ (M := (q₀ : ℝ) ^ 2)
      (fun p hp => by exact_mod_cast hleq p hp) (fun p hp => ((Classical.choose_spec (h_step_26611 p)) hp).1)
    refine le_trans h1 (le_trans ?_ h_step_54147)
    have h_step_17229 : 0 ≤ Real.log ((q₀ : ℝ) ^ 2) * Real.exp ((sc'.T ^ 5) ^ h_step_50520 * h_step_50520) :=
      mul_nonneg (Real.log_nonneg (one_le_pow₀ h_step_30075)) hℓ
    calc (supp.card : ℝ) * (Real.log ((q₀ : ℝ) ^ 2) * Real.exp ((sc'.T ^ 5) ^ h_step_50520 * h_step_50520))
        ≤ Z * (Z * Real.exp ((sc'.T ^ 5) ^ h_step_50520 * h_step_50520)) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_right h_step_18388 hℓ) h_step_17229 h_step_1054.le
      _ = Z ^ 2 * Real.exp (((Z ^ (h_step_22687 + 2)) ^ 5) ^ h_step_50520 * h_step_50520) := by rw [hT']; ring
  refine ⟨{
    I_pos := hI
    aux_sym_10029 := hA
    fld_404 := ha
    fld_707 := hβ₀
    fld_10 := h_step_10314
    fld_1327 := h_step_21179
    aux_sym_2048 := by rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_right _ _
    number_field_fld_3 := h_step_17269
    aux_sym_1041 := aux_lem_4924 (h_step_52760 AuxStruct101.w) (le_max_left _ _)
    fld_471 := le_max_right _ _
    fld_2797 := le_trans (le_max_right _ _) hc
    fld_2604 := h_step_17782
    prime_fld := hQp
    fld_645 := h_step_30660
    M₀ := ⌈AuxStruct101.x ^ 6⌉₊
    fld_972 := h_step_37799
    fld_2216 := h_step_23140
    fld_60 := h_step_52191
    q₀ := q₀
    prime_fld_3 := h_step_13674
    fld_364 := h_step_11244
    fld_986 := h_step_11828
    fld_2985 := h_step_22039
    Z := Z
    alg_hom_card_fld := le_of_eq rfl
    aux_sym_3820 := h_step_43784
    aux_sym_5516 := h_step_34391
    sc' := sc'
    B' := AuxStruct101.h * AuxStruct101.x * Z ^ (h_step_22687 + 2)
    aux_sym_2847 := h_step_22687 + 8
    ℛ := ℛ
    fld_380 := hT'
    n'_eq := hn'
    fld_1394 := h_step_22505
    fld_2492 := h_step_50089
    Y'_eq := hY'
    aux_sym_5715 := h_step_11638
    aux_sym_10437 := by rw [hn']; exact Nat.le_ceil _
    aux_sym_8071 := by rw [h_step_50089]; exact h_step_13800
    aux_sym_433 := by rw [hY']; exact h_step_4428
    fld_321 := h_step_34543
    fld_2191 := h_step_37144
    aux_sym_10604 := by rw [hT']; exact h_step_44386
    fld_1098 := by omega
    e'_eq := he''
    aux_sym_2272 := by
      calc AuxStruct101.sc.e ≤ (AuxStruct101.sc.T ^ c)⁻¹ := hS.aux_sym_2272
        _ ≤ ((Z ^ (h_step_22687 + 2)) ^ (h_step_22687 + 8 + 2))⁻¹ := h_step_32498
        _ = sc'.e / sc'.T ^ 2 := by rw [aux_sym_7719, hT', pow_add, mul_inv, div_eq_mul_inv]
    fld_1227 := expDef_56 AuxStruct101.x (AuxStruct101.η / ((⌈AuxStruct101.x ^ 6⌉₊ : ℕ) : ℝ)) AuxStruct101.h q₀ (⌈AuxStruct101.x ^ 6⌉₊ * AuxStruct101.K) aux_sym_8602 h_step_14831 h_step_41853
    fld_1757 := logDef_48 AuxStruct101.x (AuxStruct101.η / ((⌈AuxStruct101.x ^ 6⌉₊ : ℕ) : ℝ)) q₀
    fld_1830 := rfl
    exp_fld_3 := rfl
    exp_fld_8 := h_step_32042
    fld_1137 := h_step_11416
    fld_2320 := by
      refine h_step_4520 _ h_step_51922 h_step_36758 (le_trans ?_ h_step_32042) (le_trans h_step_11416 (div_le_self h_step_40449 (one_le_pow₀ h_step_30075)))
      refine div_le_div_of_nonneg_left h_step_40449 (by positivity) ?_
      exact mul_le_mul_of_nonneg_left h_step_31781 (Real.exp_pos 1).le
    fld_498 := h_step_17594 _ (le_trans h_step_11416 (div_le_self h_step_40449 (one_le_pow₀ h_step_30075)))
    fld_180 := rfl
    cp := cp
    fld_382 := fun p => Classical.choose (h_step_26611 p)
    supp := supp
    mem_supp := hmem
    β := auxDef_9361 AuxStruct101.h AuxStruct101.x q₀
    β_eq := rfl
    γ := h_step_50520 * max AuxStruct101.w.aux_sym_9065 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2))
    pl := fun p hp => {
      aux_sym_10850 := h_step_17517 p hp
      pow_le := by
        rw [alg_hom_card_eq_lem_2 AuxStruct101.w.toAuxStruct6]
        refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _) h_step_6963
        exact_mod_cast hleq p hp
      aux_sym_2504 := Classical.choose (alg_hom_eq_lem_314 p)
      frob := Classical.choose_spec (alg_hom_eq_lem_314 p)
      g := G p hp
      aux_sym_7415 := h_step_48987 p hp
      fld_2971 := h_step_17594 _ h_step_34445
      aux_sym_8480 := (aux_sym_4045 p hp).2.2.2.2.2.2.2.1
      aux_sym_4968 := (aux_sym_4045 p hp).2.2.2.2.2.2.2.2.1
      N₁ := auxDef_6217 AuxStruct101.x a
      m₁ := logDef_15 AuxStruct101.x a (p.1.P : ℕ)
      aux_sym_7328 := logDef_49 AuxStruct101.x a q₀ (p.1.P : ℕ)
      fld_1473 := (aux_sym_4045 p hp).2.2.1
      fld_423 := (aux_sym_4045 p hp).2.2.2.1
      fld_2823 := (aux_sym_4045 p hp).2.2.2.2.1
      fld_1624 := (aux_sym_4045 p hp).2.2.2.2.2.1
      aux_sym_5647 := (aux_sym_4045 p hp).2.2.2.2.2.2.1
      aux_sym_8422 := rfl
      υ := logDef_149 AuxStruct101.sc.lo (p.1.P : ℕ)
      fld_1571 := by rw [h_step_50089]; exact (aux_le_lem_3480 h_step_11548 (by have := h_step_17517 p hp; omega)).1
      fld_189 := by rw [h_step_50089]; exact (aux_le_lem_3480 h_step_11548 (by have := h_step_17517 p hp; omega)).2
      γ := h_step_50520 * max AuxStruct101.w.aux_sym_9065 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2))
      fld_329 := by
        have h1 : (0 : ℝ) < max AuxStruct101.w.aux_sym_9065 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
        have h2 : (0 : ℝ) < sc'.T := by rw [hT']; exact h_step_38154
        have h3 : (0 : ℝ) < sc'.e := by rw [he'']; positivity
        have h4 : (0 : ℝ) < h_step_50520 := by linarith
        positivity
      indep := ((Classical.choose_spec (h_step_26611 p)) hp).2 }
    fld_551 := fun _ _ => rfl
    fld_542 := fun _ _ => rfl
    fld_2924 := fun _ _ => rfl
    log_fld_3 := fun _ _ => rfl
    exp_fld := fun p hp => (aux_sym_4045 p hp).2.2.2.2.2.2.2.2.2.1
    exp_fld_5 := fun p hp => (aux_sym_4045 p hp).2.2.2.2.2.2.2.2.2.2
    fld_1504 := fun p hp => ⟨by show h_step_22687 ≤ h_step_22687 + 8; omega,
      by show Z ^ h_step_22687 ≤ sc'.T; rw [hT']; exact pow_le_pow_right₀ aux_sym_1266 (by omega),
      by
        show h_step_50520 * max AuxStruct101.w.aux_sym_9065 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2)) ≤ (sc'.T ^ h_step_22687)⁻¹
        rw [aux_sym_7719, hT']; exact hγ⟩
    aux_sym_1081 := h_step_21581
    r' := r'
    fld_1505 := by rw [mul_assoc]; exact h_step_2462
    fld_747 := by rw [mul_assoc]; exact h_step_15027 }⟩

end aux_sym_10207
