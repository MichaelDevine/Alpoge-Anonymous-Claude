import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Galois.GaloisNumberFieldFinrank11
import Proofs.NumberField.NumberFieldFinrankIdealLe18
import Proofs.Galois.GaloisIntermediateFieldNumberField52
import Proofs.Galois.GaloisNumberFieldIdeal16
import Proofs.Galois.GaloisIntermediateFieldNumberFieldMem12
import Proofs.Galois.GaloisNumberFieldSubmoduleEq3
import Proofs.NumberField.NumberFieldFinrankIdealLe17
import Proofs.NumberField.NumberFieldPlaceFinrankLe98

namespace AuxNs288

open NumberField IsDedekindDomain AuxNs4586

noncomputable section

private theorem ideal_le_lem_30 (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (x : ℝ) :
    {v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.Finite := by
  apply (aux_sym_193.aux_sym_10192 (K := F) ⌊x⌋₊).subset
  intro v aux_sym_6589
  exact Nat.le_floor aux_sym_6589.2

private theorem of_number_field_lem_85 (F : Type) [Field F] [NumberField F] :
    {w : HeightOneSpectrum (𝓞 F) | w.asIdeal ∣ differentIdeal ℤ (𝓞 F)}.Finite :=
  Ideal.finite_factors (differentIdeal_ne_bot)

private theorem aux_le_lem_2375 {C T n z U A c aux_sym_10729 aux_sym_7296 aux_sym_7591 : ℝ} (hC : 0 ≤ C) (hn : 0 < n) (hz : 0 < z)
    (hc : c * z = U * n) (habs : |A - aux_sym_7591 / n| ≤ C * T / n) (h_step_43301 : U ≤ A)
    (hAU : A ≤ U + aux_sym_10729 + aux_sym_7296) (hB1 : n * aux_sym_10729 ≤ 2 * T) (aux_sym_4104 : n * aux_sym_7296 ≤ 2 * T) :
    |c - 1 / z * aux_sym_7591| ≤ (C + 4) * (1 / z) * T := by
  have hc' : c = U * n / z := by rw [eq_div_iff hz.ne']; linarith
  have hsplit : c - 1 / z * aux_sym_7591 = (n / z) * (U - aux_sym_7591 / n) := by rw [hc']; field_simp
  have hdiff : |U - A| ≤ aux_sym_10729 + aux_sym_7296 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have h_step_2030 : |U - aux_sym_7591 / n| ≤ C * T / n + (aux_sym_10729 + aux_sym_7296) := by
    calc |U - aux_sym_7591 / n| ≤ |U - A| + |A - aux_sym_7591 / n| := abs_sub_le _ _ _
      _ ≤ (aux_sym_10729 + aux_sym_7296) + C * T / n := add_le_add hdiff habs
      _ = C * T / n + (aux_sym_10729 + aux_sym_7296) := by ring
  rw [hsplit, abs_mul, abs_of_nonneg (by positivity)]
  calc n / z * |U - aux_sym_7591 / n| ≤ (n / z) * (C * T / n + (aux_sym_10729 + aux_sym_7296)) := by gcongr
    _ = (C * T + (n * aux_sym_10729 + n * aux_sym_7296)) / z := by field_simp
    _ ≤ (C * T + (2 * T + 2 * T)) / z := by gcongr
    _ = (C + 4) * (1 / z) * T := by field_simp; ring

private theorem aux_le_lem_5621 {n aux_sym_10729 aux_sym_7388 aux_sym_10903 N T : ℝ} (hB1 : aux_sym_10729 ≤ aux_sym_7388 * aux_sym_10903) (hN : N = aux_sym_7388 * n)
    (hn : 0 ≤ n) (hsx : 0 ≤ aux_sym_10903) (h_step_45970 : 0 ≤ N) (aux_sym_10464 : aux_sym_10903 * N * 0.69 ≤ T) :
    n * aux_sym_10729 ≤ 2 * T := by
  have h1 : n * aux_sym_10729 ≤ aux_sym_10903 * N := by rw [hN]; nlinarith
  have h2 : 0 ≤ aux_sym_10903 * N := mul_nonneg hsx h_step_45970
  nlinarith

private theorem aux_le_lem_2578 {n aux_sym_7296 lE ℓ aux_sym_10903 T aux_sym_6360 : ℝ} (aux_sym_4104 : aux_sym_7296 * aux_sym_6360 ≤ lE) (hdisc : n * lE ≤ ℓ)
    (hn : 0 ≤ n) (h_step_1069 : 0 ≤ aux_sym_7296) (hlg : 0.69 < aux_sym_6360) (aux_sym_9572 : aux_sym_10903 * ℓ ≤ T) (hsx : 1 ≤ aux_sym_10903)
    (hℓ : 0 ≤ ℓ) : n * aux_sym_7296 ≤ 2 * T := by
  have h1 : n * aux_sym_7296 * aux_sym_6360 ≤ ℓ := by nlinarith
  have h2 : n * aux_sym_7296 * 0.69 ≤ ℓ := by nlinarith [mul_nonneg hn h_step_1069]
  nlinarith

theorem aux_lem_12060 {C : ℝ} (hC : 0 ≤ C) (h : galoisNumberFieldFinrankDef_7 C) :
    AuxNs5096 (C + 4) := by
  intro K L _ _ _ _ _ _ σ x hx
  have hab := h (intermediateFieldSubgroupDef_2 σ) L (aux_eq_lem_10147 σ) (intermediateFieldSubgroupDef σ) x hx
  set E := intermediateFieldSubgroupDef_2 σ with hE
  set n : ℕ := orderOf σ with hn
  set z : ℕ := Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) with hz
  set U : ℕ := (idealDef_78 σ x).ncard with hU
  set aux_sym_7370 : Set (HeightOneSpectrum (𝓞 E)) :=
    {w ∈ galoisNumberFieldIdealDef (intermediateFieldSubgroupDef σ) | (Ideal.absNorm w.asIdeal : ℝ) ≤ x} with hS2
  set h_step_21460 : Set (HeightOneSpectrum (𝓞 E)) :=
    {w | (Ideal.absNorm w.asIdeal : ℝ) ≤ x ∧ ¬ (Ideal.absNorm w.asIdeal).Prime} with h_step_7794
  set h_step_22735 : Set (HeightOneSpectrum (𝓞 E)) :=
    {w | w.asIdeal ∣ differentIdeal ℤ (𝓞 E)} with h_step_19265
  have hA : numberFieldIdealDef (galoisNumberFieldIdealDef (intermediateFieldSubgroupDef σ)) x = aux_sym_7370.ncard := rfl
  have h_step_20974 : U * n = z * numberFieldIdealDef (galoisNumberFieldIdealDef σ) x := subgroup_card_lem σ x
  have hnpos : 0 < n := orderOf_pos σ
  have hzpos : 0 < z := Nat.card_pos
  have h_step_36077 : aux_sym_7370.Finite := ideal_le_lem_30 _ _ x
  have h_step_43301 : U ≤ aux_sym_7370.ncard := by
    rw [hU, ← (aux_lem_5783 σ x).ncard_image]
    apply Set.ncard_le_ncard _ h_step_36077
    rintro _ ⟨Q, hQ, rfl⟩
    exact ideal_le_lem_49 σ x hQ
  have hAU : aux_sym_7370.ncard ≤ U + h_step_21460.ncard + h_step_22735.ncard := by
    have hsub : aux_sym_7370 ⊆ (idealDef_38 E '' idealDef_78 σ x ∪ h_step_21460) ∪ h_step_22735 := by
      rintro w ⟨hw, hwx⟩
      by_cases hp : (Ideal.absNorm w.asIdeal).Prime
      · by_cases hd : w.asIdeal ∣ differentIdeal ℤ (𝓞 E)
        · exact Or.inr hd
        · obtain ⟨Q, hQ, h_step_37359⟩ := ideal_eq_of_prime_lem_2 w hw hp hd
          exact Or.inl (Or.inl ⟨Q, ⟨hQ.1, hQ.2.1, hQ.2.2.trans hwx⟩, h_step_37359⟩)
      · exact Or.inl (Or.inr ⟨hwx, hp⟩)
    have hfin : ((idealDef_38 E '' idealDef_78 σ x ∪ h_step_21460) ∪ h_step_22735).Finite :=
      (((aux_lem_20315 σ x).image _).union
        ((ideal_le_lem_30 E Set.univ x).subset (fun w hw => ⟨trivial, hw.1⟩))).union
        (of_number_field_lem_85 E)
    calc aux_sym_7370.ncard ≤ ((idealDef_38 E '' idealDef_78 σ x ∪ h_step_21460) ∪ h_step_22735).ncard :=
          Set.ncard_le_ncard hsub hfin
      _ ≤ (idealDef_38 E '' idealDef_78 σ x ∪ h_step_21460).ncard + h_step_22735.ncard := Set.ncard_union_le _ _
      _ ≤ (idealDef_38 E '' idealDef_78 σ x).ncard + h_step_21460.ncard + h_step_22735.ncard := by
          gcongr; exact Set.ncard_union_le _ _
      _ ≤ U + h_step_21460.ncard + h_step_22735.ncard := by
          gcongr; exact Set.ncard_image_le (aux_lem_20315 σ x)
  have hB1 : (h_step_21460.ncard : ℝ) ≤ Module.finrank ℚ E * √x :=
    finrank_ideal_le_of_number_field_lem_4 E x (by linarith)
  have aux_sym_4104 : (h_step_22735.ncard : ℝ) * Real.log 2 ≤ numberFieldLogDef_3 E := log_le_of_number_field_lem_23 E
  have h_step_51422 : cardDef_108 σ = 1 / (z : ℝ) := subgroup_card_eq_lem σ
  have h_step_10236 : cardDef_108 (intermediateFieldSubgroupDef σ) = 1 / (n : ℝ) := by
    rw [card_eq_lem_97 (aux_eq_lem_10147 σ), card_eq_lem_69]
  have h_step_10567 : (Module.finrank ℚ L : ℝ) = Module.finrank ℚ E * n := by
    rw [finrank_eq_lem_10 σ]; push_cast; ring
  have hdisc : (n : ℝ) * numberFieldLogDef_3 E ≤ numberFieldLogDef_3 L := by
    have := finrank_le_of_number_field_lem_17 E L
    rwa [finrank_eq_lem_11] at this
  have hℓ : 0 ≤ numberFieldLogDef_3 L := le_of_number_field_lem_55 L
  have h_step_11388 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h_step_51966 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hsx : 1 ≤ √x := Real.one_le_sqrt.mpr (by linarith)
  have h_step_45970 : 0 ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
  set T := √x * (numberFieldLogDef_3 L + Module.finrank ℚ L * Real.log x) with hT
  have aux_sym_9572 : √x * numberFieldLogDef_3 L ≤ T := by
    rw [hT]; nlinarith [Real.sqrt_nonneg x, mul_nonneg h_step_45970 (le_trans (Real.log_nonneg (by norm_num)) h_step_51966)]
  have aux_sym_10464 : √x * Module.finrank ℚ L * 0.69 ≤ T := by
    rw [hT]; nlinarith [Real.sqrt_nonneg x, mul_nonneg (Real.sqrt_nonneg x) h_step_45970]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have h_step_27280 : (0 : ℝ) < z := by exact_mod_cast hzpos
  have habs : |(aux_sym_7370.ncard : ℝ) - aux_sym_7591 x / n| ≤ C * T / n := by
    have e1 : cardDef_108 (intermediateFieldSubgroupDef σ) * aux_sym_7591 x = aux_sym_7591 x / n := by rw [h_step_10236]; ring
    have e2 : C * cardDef_108 (intermediateFieldSubgroupDef σ) * √x *
        (numberFieldLogDef_3 L + Module.finrank ℚ L * Real.log x) = C * T / n := by rw [h_step_10236, hT]; ring
    rw [← hA, ← e1, ← e2]; exact hab
  have h_step_42789 : (U : ℝ) ≤ aux_sym_7370.ncard := by exact_mod_cast h_step_43301
  have h_step_54776 : (aux_sym_7370.ncard : ℝ) ≤ U + h_step_21460.ncard + h_step_22735.ncard := by exact_mod_cast hAU
  have hcz : (numberFieldIdealDef (galoisNumberFieldIdealDef σ) x : ℝ) * z = U * n := by
    have : (U : ℝ) * n = z * numberFieldIdealDef (galoisNumberFieldIdealDef σ) x := by exact_mod_cast h_step_20974
    linarith
  have h_step_9340 : (n : ℝ) * h_step_21460.ncard ≤ 2 * T := aux_le_lem_5621 hB1 h_step_10567 hnR.le (Real.sqrt_nonneg x) h_step_45970 aux_sym_10464
  have h_step_51581 : (n : ℝ) * h_step_22735.ncard ≤ 2 * T :=
    aux_le_lem_2578 aux_sym_4104 hdisc hnR.le (Nat.cast_nonneg _) h_step_11388 aux_sym_9572 hsx hℓ
  rw [h_step_51422]
  have hgoal : (C + 4) * (1 / (z : ℝ)) * √x * (numberFieldLogDef_3 L + Module.finrank ℚ L * Real.log x) =
      (C + 4) * (1 / (z : ℝ)) * T := by rw [hT]; ring
  rw [hgoal]
  exact aux_le_lem_2375 hC hnR h_step_27280 hcz habs h_step_42789 h_step_54776 h_step_9340 h_step_51581

theorem aux_lem_29715 {C : ℝ} (hC : 0 ≤ C) (h : galoisNumberFieldFinrankDef_8 C) :
    AuxNs5242 C := by
  intro K L _ _ _ _ _ _ σ hn
  obtain ⟨w, hw, hp, hd, hle⟩ := h (intermediateFieldSubgroupDef_2 σ) L (aux_eq_lem_10147 σ) (intermediateFieldSubgroupDef σ) hn
  have hd' := of_number_field_ideal_lem_3 (L := L) w hd
  obtain ⟨Q, hQ, h_step_37359⟩ := ideal_eq_of_prime_lem_2 w hw hp hd'
  have hnorm := ideal_eq_lem_45 hQ
  rw [h_step_37359] at hnorm
  refine ⟨idealDef_38 K Q, ⟨Q.asIdeal, Q.isMaximal, rfl, hQ.1, hQ.2.1⟩, ?_, ?_⟩
  · show (Ideal.absNorm (Q.asIdeal.under (𝓞 K))).Prime
    rw [← hnorm]; exact hp
  · show (Ideal.absNorm (Q.asIdeal.under (𝓞 K)) : ℝ) ≤ C * numberFieldLogDef_3 L ^ 2
    rw [← hnorm]; exact hle

end

end AuxNs288
