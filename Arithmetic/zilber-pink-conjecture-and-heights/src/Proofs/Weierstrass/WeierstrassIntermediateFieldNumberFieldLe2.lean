import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation3
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq14

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392

open NumberField Height IntermediateField

noncomputable section

namespace AuxNs3487

theorem aux_le_lem_10372 {F : Type*} [Field F] [CharZero F] (w : AbsoluteValue F ℝ)
    (hna : ∀ x y : F, w (x + y) ≤ max (w x) (w y)) (l J : F)
    (aux_sym_5952 : J * (l ^ 2 * (l - 1) ^ 2) = 256 * (l ^ 2 - l + 1) ^ 3) :
    w l ≤ max 1 (w J) ^ 1 * ((w ((2 : ℕ) : F))⁻¹) ^ 4 := by
  set t := w l with ht
  set q := w ((2 : ℕ) : F) with hq
  have aux_sym_2439 : 0 < q := w.pos (by exact_mod_cast (two_ne_zero : (2 : ℕ) ≠ 0))
  have aux_sym_1386 : q ≤ 1 := by
    have h := hna 1 1
    rw [map_one, max_self] at h
    rw [hq]
    convert h using 2
    push_cast; ring
  have hM1 : 1 ≤ max 1 (w J) := le_max_left _ _
  have h_step_42409 : 1 ≤ q⁻¹ := one_le_inv₀ aux_sym_2439 |>.mpr aux_sym_1386
  rcases le_or_gt t 1 with h1 | h1
  · calc t ≤ 1 := h1
      _ ≤ max 1 (w J) ^ 1 * (q⁻¹) ^ 4 := by
        rw [pow_one]
        exact one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ h_step_42409)
  have aux_sym_2961 : w (l - 1) ≤ t := by
    have h := hna l (-1)
    rw [map_neg_eq_map, map_one, ← sub_eq_add_neg] at h
    exact h.trans (max_le le_rfl h1.le)
  have hX : t ^ 2 ≤ w (l ^ 2 - l + 1) := by
    have h := hna (l ^ 2 - l + 1) (l - 1)
    rw [show l ^ 2 - l + 1 + (l - 1) = l ^ 2 by ring, map_pow] at h
    rcases le_max_iff.mp h with h2 | h2
    · exact h2
    · nlinarith
  have hw := congrArg w aux_sym_5952
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
    show (256 : F) = ((2 : ℕ) : F) ^ 8 by push_cast; norm_num, map_pow] at hw
  rw [← ht, ← hq] at hw
  set X := w (l ^ 2 - l + 1)
  set Y := w (l - 1)
  have h_step_33655 : 0 ≤ Y := w.nonneg _
  have aux_sym_9449 : 0 < t := by linarith
  have h_step_35628 : 0 ≤ w J := w.nonneg _
  have h_step_21241 : 0 < q ^ 8 := by positivity
  have h_step_31342 : t ^ 6 ≤ X ^ 3 := by
    calc t ^ 6 = (t ^ 2) ^ 3 := by ring
      _ ≤ X ^ 3 := pow_le_pow_left₀ (by positivity) hX 3
  have hA : q ^ 8 * t ^ 6 ≤ w J * t ^ 4 := by
    have h_step_33477 : Y ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ h_step_33655 aux_sym_2961 2
    calc q ^ 8 * t ^ 6 ≤ q ^ 8 * X ^ 3 := mul_le_mul_of_nonneg_left h_step_31342 h_step_21241.le
      _ = w J * (t ^ 2 * Y ^ 2) := hw.symm
      _ ≤ w J * (t ^ 2 * t ^ 2) := by gcongr
      _ = w J * t ^ 4 := by ring
  have hB : (t * q ^ 4) ^ 2 ≤ w J := by
    have aux_sym_4785 : 0 < t ^ 4 := by positivity
    have : (t * q ^ 4) ^ 2 * t ^ 4 ≤ w J * t ^ 4 := by
      calc (t * q ^ 4) ^ 2 * t ^ 4 = q ^ 8 * t ^ 6 := by ring
        _ ≤ w J * t ^ 4 := hA
    exact le_of_mul_le_mul_right this aux_sym_4785
  have hC : t * q ^ 4 ≤ max 1 (w J) := by
    have hm : w J ≤ max 1 (w J) ^ 2 := by
      have := le_max_right 1 (w J)
      nlinarith
    have h2 : (t * q ^ 4) ^ 2 ≤ max 1 (w J) ^ 2 := hB.trans hm
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h2
  have hq4 : 0 < q ^ 4 := by positivity
  rw [pow_one, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hq4]
  exact hC

theorem aux_le_lem_6830 {F : Type*} [Field F] (w : AbsoluteValue F ℝ) (h_step_51120 : w 256 = 256) (l J : F)
    (aux_sym_5952 : J * (l ^ 2 * (l - 1) ^ 2) = 256 * (l ^ 2 - l + 1) ^ 3) :
    w l ≤ 2 * max 1 (w J) ^ 1 := by
  set t := w l with ht
  rw [pow_one]
  have hM1 : 1 ≤ max 1 (w J) := le_max_left _ _
  rcases le_or_gt t 2 with h1 | h1
  · linarith
  have h_step_33329 : w (l - 1) ≤ t + 1 := by
    have h := w.add_le l (-1)
    rw [map_neg_eq_map, map_one, ← sub_eq_add_neg] at h
    exact h
  have hX : t ^ 2 - t - 1 ≤ w (l ^ 2 - l + 1) := by
    have h := w.add_le (l ^ 2 - l + 1) (l - 1)
    rw [show l ^ 2 - l + 1 + (l - 1) = l ^ 2 by ring, map_pow] at h
    linarith
  have hw := congrArg w aux_sym_5952
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, h_step_51120] at hw
  rw [← ht] at hw
  set X := w (l ^ 2 - l + 1)
  set Y := w (l - 1)
  have h_step_33655 : 0 ≤ Y := w.nonneg _
  have h_step_35628 : 0 ≤ w J := w.nonneg _
  have h_step_15949 : t ^ 2 / 4 ≤ X := by nlinarith
  have h_step_31342 : (t ^ 2 / 4) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by positivity) h_step_15949 3
  have h_step_33477 : Y ^ 2 ≤ (3 / 2 * t) ^ 2 := pow_le_pow_left₀ h_step_33655 (by linarith) 2
  have hA : 4 * t ^ 6 ≤ w J * (9 / 4 * t ^ 4) := by
    calc 4 * t ^ 6 = 256 * (t ^ 2 / 4) ^ 3 := by ring
      _ ≤ 256 * X ^ 3 := by linarith
      _ = w J * (t ^ 2 * Y ^ 2) := hw.symm
      _ ≤ w J * (t ^ 2 * (3 / 2 * t) ^ 2) := by gcongr
      _ = w J * (9 / 4 * t ^ 4) := by ring
  have aux_sym_4785 : 0 < t ^ 4 := by positivity
  have hB : t ≤ w J := by
    have : (16 / 9 * t ^ 2) * t ^ 4 ≤ w J * t ^ 4 := by nlinarith
    have h2 := le_of_mul_le_mul_right this aux_sym_4785
    nlinarith
  linarith [le_max_right 1 (w J)]

theorem eq_of_weierstrass_lem_93 {R : Type*} [Field R] (E : WeierstrassCurve R) [E.IsElliptic] :
    E.j = E.c₄ ^ 3 / E.Δ := by
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', div_eq_inv_mul]

theorem aux_eq_lem_6684 {R : Type*} [Field R] (l : R) : (aux_sym_7379 l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  simp [aux_sym_7379, aux_decl_67, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem aux_eq_lem_10211 {R : Type*} [Field R] (l : R) : (aux_sym_7379 l).c₄ = 16 * (l ^ 2 - l + 1) := by
  simp [aux_sym_7379, aux_decl_67, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem finrank_log_le_of_number_field_lem_33 (F : Type) [Field F] [NumberField F] (l J : F)
    (aux_sym_5952 : J * (l ^ 2 * (l - 1) ^ 2) = 256 * (l ^ 2 - l + 1) ^ 3) :
    logHeight₁ l ≤ logHeight₁ J + Module.finrank ℚ F * (5 * Real.log 2) := by
  have hfin : ∀ (v : FinitePlace F) (i : Unit), v ((fun _ : Unit => l) i) ≤
      max 1 (v J) ^ 1 * ((v ((2 : ℕ) : F))⁻¹) ^ 4 := fun v _ =>
    aux_le_lem_10372 v.val (fun x y => v.add_le x y) l J aux_sym_5952
  have hinf : ∀ (v : InfinitePlace F) (i : Unit), v ((fun _ : Unit => l) i) ≤
      2 * max 1 (v J) ^ 1 := by
    intro v _
    have h := aux_sym_8266.G.IntermediateFieldNumberFieldNs39.eq_of_place_lem_33 v 256
    have h_step_51120 : v.val 256 = 256 := by
      have e : ((256 : ℤ) : F) = 256 := by norm_num
      rw [e] at h
      rw [show v.val 256 = v 256 from rfl, h]
      norm_num
    exact aux_le_lem_6830 v.val h_step_51120 l J aux_sym_5952
  have h := aux_sym_8266.G.aux_lem_881 F Unit (fun _ => l) J 1 4 2 2 (by norm_num) (by norm_num) hfin hinf
  have hle : logHeight₁ l ≤ logHeight (aux_sym_8266.G.optionDef_69 (fun _ : Unit => l)) := by
    rw [logHeight₁_eq_logHeight]
    have e : ![l, 1] = aux_sym_8266.G.optionDef_69 (fun _ : Unit => l) ∘ ![some (), none] := by
      funext i; fin_cases i <;> rfl
    rw [e]
    exact logHeight_comp_le _ _
  have e2 : Real.log 2 + 4 * Real.log 2 = 5 * Real.log 2 := by ring
  push_cast at h
  nlinarith [h, hle]

end AuxNs3487

theorem aux_lem_25986 : auxDef_3491 := by
  intro K _ _ W _ l h_step_3829
  obtain ⟨aux_sym_8690, h_step_31245⟩ := h_step_3829
  have : (W.baseChange (AlgebraicClosure K)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap K (AlgebraicClosure K))).IsElliptic
  have hΔ : (aux_sym_7379 l).Δ ≠ 0 := by
    rw [← h_step_31245, WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (WeierstrassCurve.isUnit_Δ _).ne_zero
  have h_step_49070 := hΔ
  rw [AuxNs3487.aux_eq_lem_6684] at hΔ
  have h_step_17229 : l ≠ 0 := by rintro rfl; apply hΔ; ring
  have aux_sym_2961 : l - 1 ≠ 0 := by intro h; apply hΔ; rw [h]; ring
  have hj : algebraMap K (AlgebraicClosure K) W.j = 256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2) := by
    have e1 : (W.baseChange (AlgebraicClosure K)).j = algebraMap K (AlgebraicClosure K) W.j := WeierstrassCurve.map_j _ _
    rw [← e1, ← WeierstrassCurve.variableChange_j (W.baseChange (AlgebraicClosure K)) aux_sym_8690, AuxNs3487.eq_of_weierstrass_lem_93,
      h_step_31245, AuxNs3487.aux_eq_lem_10211, AuxNs3487.aux_eq_lem_6684]
    rw [div_eq_div_iff (by rw [← AuxNs3487.aux_eq_lem_6684]; exact h_step_49070)
      (mul_ne_zero (pow_ne_zero _ h_step_17229) (pow_ne_zero _ aux_sym_2961))]
    ring
  have hint : IsIntegral ℚ l := isIntegral_trans (R := ℚ) (A := K) l (Algebra.IsIntegral.isIntegral l)
  let _ : FiniteDimensional ℚ ℚ⟮l⟯ := adjoin.finiteDimensional hint
  let _ : NumberField ℚ⟮l⟯ := {}
  set g := AdjoinSimple.gen ℚ l
  have hg : algebraMap ℚ⟮l⟯ (AlgebraicClosure K) g = l := AdjoinSimple.algebraMap_gen ℚ l
  have hg0 : g ≠ 0 := by
    intro h; apply h_step_17229; rw [← hg, h, map_zero]
  have hg1 : g - 1 ≠ 0 := by
    intro h; apply aux_sym_2961; rw [← hg, ← map_one (algebraMap ℚ⟮l⟯ (AlgebraicClosure K)), ← map_sub, h, map_zero]
  set J := 256 * (g ^ 2 - g + 1) ^ 3 / (g ^ 2 * (g - 1) ^ 2)
  have aux_sym_5952 : J * (g ^ 2 * (g - 1) ^ 2) = 256 * (g ^ 2 - g + 1) ^ 3 :=
    div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hg0) (pow_ne_zero _ hg1))
  have h_step_4603 : algebraMap ℚ⟮l⟯ (AlgebraicClosure K) J = algebraMap K (AlgebraicClosure K) W.j := by
    rw [hj]
    simp only [J, map_div₀, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, hg]
  have hb := AuxNs3487.finrank_log_le_of_number_field_lem_33 ℚ⟮l⟯ g J aux_sym_5952
  have h1 := aux_sym_8266.G.AuxNs3487.finrank_eq_of_number_field_ring_hom_lem (algebraMap ℚ⟮l⟯ (AlgebraicClosure K)) g
  have h2 := aux_sym_8266.G.AuxNs3487.finrank_eq_of_number_field_ring_hom_lem (algebraMap ℚ⟮l⟯ (AlgebraicClosure K)) J
  rw [hg] at h1
  rw [h_step_4603, aux_sym_8266.G.ring_hom_eq_lem_32 K (AlgebraicClosure K) (algebraMap K (AlgebraicClosure K)) W.j] at h2
  have hd : (0 : ℝ) < Module.finrank ℚ ℚ⟮l⟯ := by
    have := Module.finrank_pos (R := ℚ) (M := ℚ⟮l⟯); exact_mod_cast this
  have aux_sym_5417 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  rw [h1, h2]
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith

end

end aux_sym_8266.aux_sym_6392
