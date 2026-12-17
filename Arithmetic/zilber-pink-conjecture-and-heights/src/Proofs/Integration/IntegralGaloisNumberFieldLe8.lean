import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Galois.GaloisNumberFieldFinrank11
import Proofs.NumberField.NumberFieldFinrankIdealLe18
import Proofs.NumberField.NumberFieldFinrankIdealLe16
import Proofs.Galois.GaloisIntermediateFieldNumberField52
import Proofs.NumberField.NumberFieldFinrankIdealLe17
import Proofs.Galois.GaloisNumberFieldIdeal16
import Proofs.Galois.GaloisIntermediateFieldNumberFieldMem12
import Proofs.Galois.GaloisNumberFieldSubmoduleEq3
import Proofs.Galois.GaloisNumberFieldFinrankLe12
import Proofs.Measure.MeasureIntegralPrime12

namespace AuxNs288
namespace AuxNs1312

open NumberField IsDedekindDomain

private theorem ideal_le_of_number_field_lem (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (x : ℝ) :
    {v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.Finite := by
  apply (aux_sym_193.aux_sym_10192 (K := F) ⌊x⌋₊).subset
  intro v aux_sym_6589
  exact Nat.le_floor aux_sym_6589.2

private theorem of_number_field_lem_30 (F : Type) [Field F] [NumberField F] :
    {w : HeightOneSpectrum (𝓞 F) | w.asIdeal ∣ differentIdeal ℤ (𝓞 F)}.Finite :=
  Ideal.finite_factors (differentIdeal_ne_bot)

private theorem aux_le_lem_2860 {C T n z U A c aux_sym_10729 aux_sym_7296 aux_sym_7591 : ℝ} (hn : 0 < n) (hz : 0 < z)
    (hc : c * z = U * n) (habs : |A - aux_sym_7591 / n| ≤ C * T / n) (h_step_43301 : U ≤ A)
    (hAU : A ≤ U + aux_sym_10729 + aux_sym_7296) (hB : n * aux_sym_10729 + n * aux_sym_7296 ≤ T / 2) :
    |c - 1 / z * aux_sym_7591| ≤ (C + 1 / 2) * (1 / z) * T := by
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
    _ ≤ (C * T + T / 2) / z := by gcongr
    _ = (C + 1 / 2) * (1 / z) * T := by field_simp

private theorem aux_le_lem_719 {n aux_sym_10729 aux_sym_7296 aux_sym_7388 lE aux_sym_10903 N T aux_sym_6360 ℓ lx : ℝ} (hB1 : aux_sym_10729 ≤ aux_sym_7388 * aux_sym_10903)
    (hN : N = aux_sym_7388 * n) (hn : 0 ≤ n) (hsx : 31 ≤ aux_sym_10903) (h_step_45970 : 0 ≤ N)
    (aux_sym_4104 : aux_sym_7296 * aux_sym_6360 ≤ lE) (hdisc : n * lE ≤ ℓ) (h_step_1069 : 0 ≤ aux_sym_7296) (hlg : 0.69 < aux_sym_6360)
    (hℓ : 0 ≤ ℓ) (h_step_13788 : 6.2 ≤ lx) (hT : T = aux_sym_10903 * (ℓ + N * lx)) :
    n * aux_sym_10729 + n * aux_sym_7296 ≤ T / 2 := by
  have h1 : n * aux_sym_10729 ≤ aux_sym_10903 * N := by rw [hN]; nlinarith
  have h2 : n * aux_sym_7296 * 0.69 ≤ ℓ := by nlinarith [mul_nonneg hn h_step_1069]
  have h3 : 0 ≤ aux_sym_10903 * N := mul_nonneg (by linarith) h_step_45970
  have h4 : aux_sym_10903 * N * 6.2 ≤ aux_sym_10903 * N * lx := by nlinarith
  have h5 : 31 * ℓ ≤ aux_sym_10903 * ℓ := by nlinarith
  rw [hT]
  nlinarith

open AuxNs4586 in
private theorem finrank_log_le_of_galois_lem_2 {C : ℝ} (h : galoisNumberFieldFinrankDef_7 C) (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (σ : Gal(L/K)) (x : ℝ)
    (hx0 : 1000 ≤ x) :
    |(numberFieldIdealDef (galoisNumberFieldIdealDef σ) x : ℝ) - cardDef_108 σ * aux_sym_7591 x| ≤
      (C + 1 / 2) * cardDef_108 σ * √x * (numberFieldLogDef_3 L + Module.finrank ℚ L * Real.log x) := by
  have hx : 2 ≤ x := by linarith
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
  have h_step_36077 : aux_sym_7370.Finite := ideal_le_of_number_field_lem _ _ x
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
        ((ideal_le_of_number_field_lem E Set.univ x).subset (fun w hw => ⟨trivial, hw.1⟩))).union
        (of_number_field_lem_30 E)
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
  have h_step_13788 : 6.2 ≤ Real.log x := by
    have e : Real.log ((2 : ℝ) ^ 9) = 9 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have : Real.log ((2 : ℝ) ^ 9) ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hsx : 31 ≤ √x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have h_step_45970 : 0 ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
  set T := √x * (numberFieldLogDef_3 L + Module.finrank ℚ L * Real.log x) with hT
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
  have hB : (n : ℝ) * h_step_21460.ncard + n * h_step_22735.ncard ≤ T / 2 :=
    aux_le_lem_719 hB1 h_step_10567 hnR.le hsx h_step_45970 aux_sym_4104 hdisc (Nat.cast_nonneg _) h_step_11388 hℓ h_step_13788 hT
  rw [h_step_51422]
  have hgoal : (C + 1 / 2) * (1 / (z : ℝ)) * √x * (numberFieldLogDef_3 L + Module.finrank ℚ L * Real.log x) =
      (C + 1 / 2) * (1 / (z : ℝ)) * T := by rw [hT]; ring
  rw [hgoal]
  exact aux_le_lem_2860 hnR h_step_27280 hcz habs h_step_42789 h_step_54776 hB

open AuxNs4586 in
private theorem aux_lem_20873 {C : ℝ} (hC : 3 / 2 ≤ C) (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (σ : Gal(L/K)) (x : ℝ)
    (hx : 2 ≤ x) (hx' : x ≤ 1000) :
    |(numberFieldIdealDef (galoisNumberFieldIdealDef σ) x : ℝ) - cardDef_108 σ * aux_sym_7591 x| ≤
      (C + 1 / 2) * cardDef_108 σ * √x * (numberFieldLogDef_3 L + Module.finrank ℚ L * Real.log x) := by
  have hcd : 0 ≤ cardDef_108 σ := by unfold cardDef_108; positivity
  have hN1 : (1 : ℝ) ≤ Module.finrank ℚ L :=
    Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := L))
  have aux_sym_5417 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsq : 0 ≤ √x := Real.sqrt_nonneg x
  have hℓ : 0 ≤ numberFieldLogDef_3 L := le_of_number_field_lem_55 L
  have hP := log_finset_le_lem_3 x hx (by linarith)
  have h_step_45713 := finrank_finset_le_lem_2 σ x (by linarith)
  have h_step_26368 := log_le_lem_260 x hx (by linarith)
  have h_step_33587 : 0 ≤ aux_sym_7591 x := by
    unfold aux_sym_7591
    apply intervalIntegral.integral_nonneg hx
    intro u hu
    have : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
    positivity
  have hc0 : (0 : ℝ) ≤ numberFieldIdealDef (galoisNumberFieldIdealDef σ) x := Nat.cast_nonneg _
  have hM : 0 ≤ 3 / 2 * √x * Real.log x := by positivity
  have h_step_24476 : 0 ≤ cardDef_108 σ * Module.finrank ℚ L := mul_nonneg hcd (by linarith)
  have hA : (numberFieldIdealDef (galoisNumberFieldIdealDef σ) x : ℝ) ≤
      cardDef_108 σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) :=
    h_step_45713.trans (mul_le_mul_of_nonneg_left hP h_step_24476)
  have hB : cardDef_108 σ * aux_sym_7591 x ≤
      cardDef_108 σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) := by
    have h1 : cardDef_108 σ * aux_sym_7591 x ≤ cardDef_108 σ * (3 / 2 * √x * Real.log x) :=
      mul_le_mul_of_nonneg_left h_step_26368 hcd
    nlinarith [mul_nonneg (mul_nonneg hcd hM) (sub_nonneg.mpr hN1)]
  have hR : cardDef_108 σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) ≤
      (C + 1 / 2) * cardDef_108 σ * √x * (numberFieldLogDef_3 L + Module.finrank ℚ L * Real.log x) := by
    have e : (C + 1 / 2) * cardDef_108 σ * √x * (numberFieldLogDef_3 L + Module.finrank ℚ L * Real.log x) -
        cardDef_108 σ * Module.finrank ℚ L * (3 / 2 * √x * Real.log x) =
        (C + 1 / 2) * (cardDef_108 σ * √x * numberFieldLogDef_3 L) +
          (C - 1) * (cardDef_108 σ * √x * Module.finrank ℚ L * Real.log x) := by ring
    have h1 : 0 ≤ cardDef_108 σ * √x * numberFieldLogDef_3 L := by positivity
    have h2 : 0 ≤ cardDef_108 σ * √x * Module.finrank ℚ L * Real.log x := by positivity
    have h3 : 0 ≤ (C + 1 / 2) * (cardDef_108 σ * √x * numberFieldLogDef_3 L) :=
      mul_nonneg (by linarith) h1
    have h4 : 0 ≤ (C - 1) * (cardDef_108 σ * √x * Module.finrank ℚ L * Real.log x) :=
      mul_nonneg (by linarith) h2
    linarith
  have h_step_21317 : 0 ≤ cardDef_108 σ * aux_sym_7591 x := mul_nonneg hcd h_step_33587
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem aux_lem_7795 {C : ℝ} (hC : 3 / 2 ≤ C) (h : galoisNumberFieldFinrankDef_7 C) :
    AuxNs5096 (C + 1 / 2) := by
  intro K L _ _ _ _ _ _ σ x hx
  rcases le_or_gt 1000 x with h1 | h1
  · exact finrank_log_le_of_galois_lem_2 h K L σ x h1
  · exact aux_lem_20873 hC K L σ x hx h1.le

end AuxNs1312
end AuxNs288

