module
public import Proofs.Measure.MeasureGaloisNumberField355
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureGaloisNumberFieldEq130
public import Proofs.Measure.MeasureGaloisNumberFieldLe393
public import Proofs.Galois.GaloisNumberFieldLog10
public import Proofs.Measure.MeasureGaloisNumberField317
public import Proofs.Measure.MeasureGaloisNumberField312
public import Proofs.Measure.MeasureGaloisNumberField261
public import Proofs.Measure.MeasureZmodPrimeNonempty11
public import Proofs.Measure.MeasureSubgroupZmodLe9
public import Proofs.Measure.MeasureSubgroupZmodEq4
public import Proofs.Measure.MeasureGaloisNumberFieldLe383
public import Proofs.Measure.MeasureZmodLogLe16
public import Proofs.General.AuxIffLemmas3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.AuxNs6633

set_option maxHeartbeats 800000 in
theorem aux_lem_11597 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : logSqrtDef_12 L := by
  refine ⟨300 * Module.finrank ℚ L, ?_⟩
  intro w β ω S G hR Y n N' _ h_step_12496 hq hlq h_step_13787
  have hdc : Fintype.card w.D = Module.finrank ℚ L := w.finrank_card_eq_lem
  rw [← hdc] at h_step_12496 h_step_13787 ⊢
  set d := Fintype.card w.D with h_step_42880
  have hS : (100 : ℝ) ≤ S := hR.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hc : w.aux_sym_9065 ^ 10 ≤ S := hR.2.2
  have hIn : w.AuxStruct101 ω := hR.2.1
  have hc1 : 100 ≤ w.aux_sym_9065 := w.fld_2853.hundred
  have aux_sym_1538 : 1 ≤ d := w.card_le_lem_2
  have h_step_40507 : (d : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have hD : 0 < d := aux_sym_1538
  have aux_sym_4548 : S ^ 5 ≤ (Y : ℝ) := by
    refine le_trans (pow_le_pow_right₀ hS1 ?_) h_step_13787
    omega
  have h_step_33477 : 2 ≤ Y := by
    have h1 : (2 : ℝ) ≤ Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    exact_mod_cast h1
  have hq' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := by exact_mod_cast hq
  have h_step_12648 : (d : ℝ) * Real.log ((Y : ℝ) * N') ≤ S / 2 := by exact_mod_cast hlq
  have hN2 : 2 ≤ N' := by
    have h_step_33655 : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
    have h_step_40752 : (1 : ℝ) ≤ 2 * Y := by
      have : (2 : ℝ) ≤ Y := by exact_mod_cast h_step_33477
      linarith
    have h1 : 2 * (Y : ℝ) ≤ (2 * (Y : ℝ)) ^ (n + 6) := le_self_pow₀ h_step_40752 (by omega)
    have h2 : (2 : ℝ) ≤ N' := by nlinarith
    exact_mod_cast h2
  haveI : NeZero Y := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  set T := h_step_12496.aux_decl_135 with hT
  have h_step_22907 := h_step_12496.1
  refine ⟨T.V β N', T.of_alg_hom_lem_72 β h_step_33477 hN2 hS1 aux_sym_4548 hIn h_step_22907 (inv_le_one_of_one_le₀ (one_le_pow₀ hS1)) hq, ?_⟩
  intro t k B i₀ ht hk aux_sym_7550 aux_sym_4104 hBS hn om hom hle aux_sym_5024 _
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := ω.aux_sym_7409
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have num := fun P (hP : P ∈ ω.S) =>
    w.log_sqrt_le_lem_54 hS hc hc1 aux_sym_1538 h_step_40507 ht hk aux_sym_7550 (h_step_22907 P hP).1 (h_step_22907 P hP).2 hq' h_step_12648
  obtain ⟨-, ⟨h_step_6656, h_step_6777, -, h3, -, h_step_10908, hζ⟩, -, -, -, -, -⟩ := num P₀ hP₀
  set e : ℝ := 1 / (2 * (B : ℝ)) with he
  have hB : (2 : ℝ) ≤ B := by exact_mod_cast aux_sym_4104
  have he0 : 0 < e := by positivity
  have h_step_51153 : e ≤ 1 / 4 := by
    rw [he]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hn1 : 1 ≤ n := by omega
  have hyps : NnrealStruct4 t ((k : ℝ) * t) e S k i₀ n om :=
    { aux_sym_2130 := by nlinarith [one_le_pow₀ (n := 300 * d) hS1]
      k_pos := by
        have : (1 :  ℝ) ≤ k := le_trans (one_le_pow₀ hS1) hk
        exact_mod_cast this
      aux_sym_2466 := rfl
      aux_sym_1729 := he0
      aux_sym_2272 := h_step_51153
      fld_2754 := by
        have h1 : (1 : ℝ) / (2 * e) = B := by rw [he]; field_simp
        rw [h1]; exact_mod_cast hn
      aux_sym_3831 := hom
      aux_sym_9560 := hle
      fld_1655 := aux_sym_5024 }
  have h7 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := fun P hP => by
    have h1 : (7 : ℝ) < Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    have h2 := (h_step_22907 P hP).1
    have h3 : 7 < Y := by exact_mod_cast h1
    omega
  have hM2 : 2 ≤ w.aux_sym_1597 Y N' := by
    unfold AuxNs1686.aux_sym_1597
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc 2 * Y ≤ Y * N' := by nlinarith
      _ ≤ (Y * N') ^ d := Nat.le_self_pow (by omega) _
  have hex : ∀ P (hP : P ∈ ω.S), ∃ E : Fin 2 → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      AuxNs2909 (aux_sym_352 (E 0) (E 1)) ∧ w.AuxNs1163 P n (aux_sym_358 S) E (T.V β N') ∧
      ∀ᶠ I in atTop, ∀ [Fintype (Lift.subgroupFinsetDef_8 (aux_sym_9859 (w.finsetDef_213 Y N')) I)],
        Nonempty (AuxStruct27.SubgroupZmodDistStruct (w.sys P (h7 P hP)) n (E 0) (T.aux_sym_3736 P n (E 1)) t ((k : ℝ) * t) e S k i₀ om
          (w.finsetDef_213 Y N') (Lift.subgroupFinsetDef_8 (aux_sym_9859 (w.finsetDef_213 Y N')) I) (T.algHomZmodFinsetDef β P n (w.auxDef_7095 Y S) k)
          (w.auxDef_10354 β (H' := w.auxDef_7095 Y S)) (w.aux_sym_10696 β (H' := w.auxDef_7095 Y S)) (T.algHomDef_253 β P (H' := w.auxDef_7095 Y S))
          (T.aux_sym_120 P n) (T.AuxNs34 β N') (AuxNs4950.aux_decl_880 S k) (1 / k) (S⁻¹ ^ 30) S (w.logDef_17 S P n Y N')
          ((S⁻¹ ^ 30) ^ 2 / 4) (w.cardDef_33 Y S) (1 / (w.auxDef_7095 Y S : ℝ))) := by
    intro P hP
    obtain ⟨⟨hnS, hnp, aux_sym_799, aux_sym_9068, h_step_38402, -, aux_sym_5417⟩, ⟨h_step_45867, -, h_step_26231, h_step_54981, h_step_43303, -, hζ'⟩, -,
      ⟨h_step_13302, hQ, -, h_step_11485, h_step_24743, -, h_step_20004, -⟩, ⟨aux_sym_6897, h_step_27145, hδ1, -⟩, ⟨h_step_18726, aux_sym_10234⟩, -⟩ := num P hP
    have h_step_28053 := (h_step_22907 P hP).1
    have h_step_41939 : (P : ℕ) ≤ 2 * Y := by
      have h1 := (h_step_22907 P hP).2
      have hz : (S ^ (300 * d))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
      have h_step_33655 : (0 : ℝ) ≤ Y := by positivity
      have h2 : (P : ℝ) ≤ 2 * Y := by nlinarith
      exact_mod_cast h2
    obtain ⟨E, h_step_50981, -, h_step_25703⟩ := T.aux_lem_4050 β h_step_33477 hN2 (hIn hP) h_step_28053 h_step_13302
    have h_step_28441 : AuxNs2909 (fun o α => E α o) := by
      have h1 : (fun o α => E α o) = fun o α => ![E 0, E 1] α o := by
        funext o α; fin_cases α <;> rfl
      rw [h1]; exact aux_iff_lem_313.2 h_step_50981
    have h_step_4308 : w.AuxNs1163 P n (AuxNs4950.aux_decl_515 P n N') E (T.V β N') :=
      ⟨h_step_28441, fun α => by unfold AuxNs4950.aux_decl_515; exact_mod_cast h_step_25703 α⟩
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
    have aux_sym_1041 := T.of_alg_hom_zmod_lem β hIn hP hn1 h_step_4308
    have hτ1 : w.cardDef_94 S P n Y N' ≤ 1 :=
      h_step_20004.trans (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1))
    have h_step_14260 : Real.sqrt (2 * Real.log ((Y : ℝ) * w.aux_sym_1597 Y N')) ≤ S :=
      le_trans (le_add_of_nonneg_right zero_le_one) aux_sym_5417
    have hL := T.of_alg_hom_zmod_lem_16 β (k := k) hIn hP hn1 h_step_33477 hN2 h_step_28053 h_step_41939 hQ hS hc hc1 h_step_40507 hζ' h_step_4308 hτ1 h_step_45867 h_step_54981 h_step_43303
      (by omega) h_step_14260
    obtain ⟨hcard, -⟩ := T.zmod_card_eq_of_alg_hom_lem β P n (w.auxDef_7095 Y S) k (by omega)
    have h_step_33908 : aux_sym_2804 (aux_sym_9505 (w.core P).W' (aux_sym_9859 (w.finsetDef_213 Y N'))) + 1 ≤ S := by
      have h1 := (log_sqrt_le_lem_35 (w.core P).W' h_step_33477 hM2).1
      change aux_sym_2804 (aux_sym_9505 (w.core P).W' (aux_sym_9859 (aux_sym_9833.finsetDef_12 Y (w.aux_sym_1597 Y N')))) + 1 ≤ S
      exact le_trans (by linarith only [h1]) aux_sym_5417
    refine ⟨E, h_step_50981, ⟨h_step_28441, fun α => (h_step_4308.2 α).trans h_step_24743⟩, ?_⟩
    exact AuxStruct27.eventually_filter_nonempty_of_zmod_lem (w.sys P (h7 P hP)) w.aux_sym_545 hyps (aux_iff_lem_313.1 aux_sym_1041.1)
      (fun i => T.of_alg_hom_lem_8 β h_step_33477 hN2 i) aux_sym_1041 hL hcard hS1 hnS hnp h_step_33908 aux_sym_799 (aux_sym_10234.trans
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1))) h_step_18726 aux_sym_9068 h_step_38402 h_step_11485 aux_sym_6897 (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) h_step_27145 hδ1
      (by positivity)
  choose E h_step_50981 h_step_15213 hI using hex
  have aux_sym_398 : ∀ᶠ I in atTop, ∀ P ∈ ω.S, ∀ hP : P ∈ ω.S,
      ∀ [Fintype (Lift.subgroupFinsetDef_8 (aux_sym_9859 (w.finsetDef_213 Y N')) I)],
        Nonempty (AuxStruct27.SubgroupZmodDistStruct (w.sys P (h7 P hP)) n (E P hP 0) (T.aux_sym_3736 P n (E P hP 1)) t ((k : ℝ) * t) e S k i₀
          om (w.finsetDef_213 Y N') (Lift.subgroupFinsetDef_8 (aux_sym_9859 (w.finsetDef_213 Y N')) I) (T.algHomZmodFinsetDef β P n (w.auxDef_7095 Y S) k)
          (w.auxDef_10354 β (H' := w.auxDef_7095 Y S)) (w.aux_sym_10696 β (H' := w.auxDef_7095 Y S)) (T.algHomDef_253 β P (H' := w.auxDef_7095 Y S))
          (T.aux_sym_120 P n) (T.AuxNs34 β N') (AuxNs4950.aux_decl_880 S k) (1 / k) (S⁻¹ ^ 30) S (w.logDef_17 S P n Y N')
          ((S⁻¹ ^ 30) ^ 2 / 4) (w.cardDef_33 Y S) (1 / (w.auxDef_7095 Y S : ℝ))) :=
    (eventually_all_finset ω.S).2 fun P hP => (hI P hP).mono fun I hx _ _ => hx
  obtain ⟨I, h_step_16481⟩ := aux_sym_398.exists
  haveI : Finite (Lift.subgroupFinsetDef_8 (aux_sym_9859 (w.finsetDef_213 Y N')) I) := Lift.of_finset_lem_45 _ _
  letI : Fintype (Lift.subgroupFinsetDef_8 (aux_sym_9859 (w.finsetDef_213 Y N')) I) := Fintype.ofFinite _
  have hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0) := by positivity
  have hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ he0.le]
    linarith
  have h_step_6378 := T.number_field_le_of_alg_hom_card_lem_2 β hc1 h_step_40507 hζ hS h3 h_step_10908
  have h_step_31698 := T.ne_zero_of_alg_hom_card_lem β hc1 h_step_40507 hS hc h3
  refine ⟨Fin k → (Bool × (w.D → Fin (w.auxDef_7095 Y S))) × Lift.subgroupFinsetDef_8 (aux_sym_9859 (w.finsetDef_213 Y N')) I, inferInstance,
    ⟨w.auxDef_10559 h_step_6777⟩, T.numberFieldMatrixAlgHomDef β N' t (1 / 2 + e.toNNReal) h_step_33477 hN2 hD h_step_6777 hθ hθ₁ h_step_6378 h_step_31698, ?_⟩
  intro P hP
  obtain ⟨F⟩ := h_step_16481 P hP hP
  obtain ⟨-, -, -, -, -, -, ⟨h_step_44430, h_step_1770⟩⟩ := num P hP
  have hs := MeasureGaloisNs120.dist_finset_le_of_galois_lem T β (h7 P hP) hIn hP hn1 (h_step_50981 P hP) F h_step_33477 hN2 hD h_step_6777 hθ hθ₁ h_step_6378 h_step_31698
    h_step_44430 h_step_1770 hS1
  exact ⟨hs.1, E P hP, h_step_15213 P hP, hs.2⟩

end aux_sym_9833.Field.AuxNs305
