import Proofs.NumberField.NumberFieldMvpolyPolyEq28
import Proofs.NumberField.NumberFieldPolyComplexLe5
import Proofs.NumberField.NumberFieldMvpolyPoly51
import Proofs.Galois.GaloisIntermediateFieldNumberFieldIff3
import Proofs.NumberField.NumberFieldPlacePolyLe12
import Proofs.NumberField.NumberFieldPlacePolyLe10
import Proofs.NumberField.NumberFieldPolyRingHomLe
import Proofs.NumberField.NumberFieldPolyNorm2
import Proofs.NumberField.NumberFieldMvpolyPolyEq25
import Proofs.NumberField.NumberFieldPolyAlgHomExists
import Proofs.NumberField.NumberFieldMvpolyPoly52
import Proofs.NumberField.NumberFieldMvpolyPoly58
import Proofs.NumberField.NumberFieldPolyRingHomLe4
import Proofs.NumberField.NumberFieldPolyAlgHomEq3
import Proofs.NumberField.NumberFieldPlacePolyLe7
import Proofs.NumberField.NumberFieldPlacePolyIff
import Proofs.Galois.GaloisNumberFieldPlaceIff
import Proofs.NumberField.NumberFieldPlacePolyLe13
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe36
import Proofs.NumberField.NumberFieldPolyFinrankLe11
import Proofs.NumberField.NumberFieldMvpolyPolyEq26
import Proofs.General.AuxLemmas523
import Proofs.NumberField.NumberFieldPlaceMvpoly99

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs2938

open NumberField Height Module Polynomial aux_sym_5167.V.aux_sym_7037
open aux_sym_279

namespace AuxNs6440

theorem aux_sym_1462 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

theorem aux_le_lem_1076 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b * b ≤ G b :=
  calc b * b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem aux_le_lem_474 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : 2 ^ b ≤ G b :=
  calc 2 ^ b ≤ (b + 2) ^ b := Nat.pow_le_pow_left (by omega) b
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem aux_le_lem_261 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (aux_sym_1462 hG b) h

theorem aux_le_lem_5806 (d : ℕ) :
    2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) ≤ 2 ^ (1 + 2 * d + (d + 2) ^ 4) := by
  have e1 : 2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) =
      2 * 3 ^ d * 2 ^ ((d + 2) ^ 3 * (d + 2)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_add, pow_add]
    ring
  have e2 : 2 ^ (1 + 2 * d + (d + 2) ^ 4) = 2 * 4 ^ d * 2 ^ ((d + 2) ^ 3 * (d + 2)) := by
    rw [show 1 + 2 * d + (d + 2) ^ 4 = 1 + 2 * d + (d + 2) ^ 3 * (d + 2) by ring, pow_add,
      pow_add, pow_mul 2 2 d]
    norm_num
  rw [e1, e2]
  gcongr
  norm_num

theorem aux_le_lem_15 {G G' : ℕ → ℕ} (hG : aux_sym_8606 G) (hL : ∀ b, G^[99] b ≤ G' b) (d g : ℕ)
    (aux_sym_4448 : d ≤ g) :
    2 * G ((3 * d + 1) * (g + 1)) * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) ≤
      G' g := by
  have h1 : (g + 2) ^ 2 ≤ G g :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h2 : (g + 2) ^ 4 ≤ G^[2] g := by
    calc (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
      _ ≤ G g * G g := Nat.mul_le_mul h1 h1
      _ ≤ G (G g) := aux_le_lem_1076 hG _
  have h3 : (g + 2) ^ 8 ≤ G^[3] g := by
    calc (g + 2) ^ 8 = (g + 2) ^ 4 * (g + 2) ^ 4 := by ring
      _ ≤ G^[2] g * G^[2] g := Nat.mul_le_mul h2 h2
      _ ≤ G (G^[2] g) := aux_le_lem_1076 hG _
      _ = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have hg' : (3 * d + 1) * (g + 1) ≤ G^[2] g := by
    refine le_trans ?_ h2
    have aux_sym_8407 : (3 * d + 1) * (g + 1) ≤ (3 * g + 1) * (g + 1) := by gcongr
    have aux_sym_6691 : 4 ≤ (g + 2) ^ 2 := by nlinarith
    calc (3 * d + 1) * (g + 1) ≤ 4 * (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ 2 * (g + 2) ^ 2 := Nat.mul_le_mul_right _ aux_sym_6691
      _ = (g + 2) ^ 4 := by ring
  have h_step_2695 : G ((3 * d + 1) * (g + 1)) ≤ G^[4] g := by
    calc G ((3 * d + 1) * (g + 1)) ≤ G (G^[2] g) := hG.1 hg'
      _ = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
      _ ≤ G^[4] g := aux_le_lem_261 hG (by norm_num) g
  have hE : 1 + 2 * d + (d + 2) ^ 4 ≤ (g + 2) ^ 8 := by
    have a1 : (d + 2) ^ 4 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have a2 : 16 ≤ (g + 2) ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have a3 : g + 2 ≤ (g + 2) ^ 4 := Nat.le_self_pow (by omega) _
    have aux_sym_6438 : (g + 2) ^ 8 = (g + 2) ^ 4 * (g + 2) ^ 4 := by ring
    rw [aux_sym_6438]
    nlinarith
  have hK : 2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) ≤ G^[4] g := by
    calc _ ≤ 2 ^ (1 + 2 * d + (d + 2) ^ 4) := aux_le_lem_5806 d
      _ ≤ 2 ^ (G^[3] g) := Nat.pow_le_pow_right (by omega) (hE.trans h3)
      _ ≤ G (G^[3] g) := aux_le_lem_474 hG _
      _ = G^[4] g := (Function.iterate_succ_apply' G 3 g).symm
  calc 2 * G ((3 * d + 1) * (g + 1)) * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d)
        = G ((3 * d + 1) * (g + 1)) *
            (2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d)) := by
          ring
    _ ≤ G^[4] g * G^[4] g := Nat.mul_le_mul h_step_2695 hK
    _ ≤ G (G^[4] g) := aux_le_lem_1076 hG _
    _ = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
    _ ≤ G^[99] g := aux_le_lem_261 hG (by norm_num) g
    _ ≤ G' g := hL g

theorem aux_le_lem_135 {G G' : ℕ → ℕ} (hG : aux_sym_8606 G) (hL : ∀ b, G^[99] b ≤ G' b) (d g : ℕ)
    (aux_sym_4448 : d ≤ g) :
    2 * (G ((3 * d + 1) * (g + 1)) : ℝ) * (aux_sym_8728 d ^ 2 * (3 * aux_sym_8728 d) ^ d) ≤ (G' g : ℝ) := by
  have h := aux_le_lem_15 hG hL d g aux_sym_4448
  have e : 2 * (G ((3 * d + 1) * (g + 1)) : ℝ) * (aux_sym_8728 d ^ 2 * (3 * aux_sym_8728 d) ^ d) =
      ((2 * G ((3 * d + 1) * (g + 1)) * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) : ℕ) :
        ℝ) := by
    unfold aux_sym_8728
    push_cast
    ring
  rw [e]
  exact_mod_cast h

end AuxNs6440

theorem AuxNs6440 : auxDef_1297 := by
  intro hS G G' hL hD g d aux_sym_4448 f hf hdisc α hα β hβ q hq h_step_42051
  subst hf
  set n := f.natDegree with hn
  set c0 : ℝ := aux_sym_8728 n with h_step_17458
  have hc0 : 1 ≤ c0 := by rw [h_step_17458]; unfold aux_sym_8728; exact one_le_pow₀ (by norm_num)
  set g' : ℕ := (3 * n + 1) * (g + 1) with h_step_36442
  have h_step_13757 : n ≤ g' := by rw [h_step_36442]; nlinarith
  have hB : polyComplexNormDef_17 n (1 / ((g' : ℝ) + 1)) (G g' : ℝ) := hD g' n h_step_13757
  set e : ℝ := 1 / ((g' : ℝ) + 1) with h_step_49467
  have he : 0 < e := by positivity
  have he1 : e ≤ 1 := by
    rw [h_step_49467, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ g' := Nat.cast_nonneg _
    linarith
  have aux_sym_4200 : ((3 * n + 1 : ℕ) : ℝ) * e ≤ 1 / ((g : ℝ) + 1) := by
    rw [h_step_49467, h_step_36442, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  set aux_sym_9577 : ℝ := (G g' : ℝ) with h_step_864
  have hB0 : 1 ≤ aux_sym_9577 := by
    rw [h_step_864]
    exact_mod_cast (Nat.one_le_pow _ _ (by omega)).trans (hL.1.2 g')
  have h_step_7952 : 0 < aux_sym_9577 := by linarith
  set K : ℝ := c0 ^ 2 * (3 * c0) ^ n with hK
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc0) (one_le_pow₀ (by linarith))
  have h_step_30515 : 0 < K := by linarith
  have hfne : f ≠ 0 := (mem_rootSet.mp hα).1
  obtain ⟨h_step_1118, aux_sym_5102, -, h_step_3270⟩ := hS n f hfne rfl
  have hS1 : 1 ≤ size f := le_of_poly_lem_3 f hfne
  have h_step_38878 : ∀ z ∈ f.rootSet ℂ, (q : ℂ) ≠ z := by
    intro z hz hqz
    apply hq
    have h0 := (mem_rootSet.mp hz).2
    rw [← hqz] at h0
    have h1 : aeval ((algebraMap ℚ ℂ) q) f = algebraMap ℚ ℂ (aeval q f) :=
      aeval_algebraMap_apply ℂ q f
    rw [eq_ratCast, h0] at h1
    exact (map_eq_zero_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).mp h1.symm
  have hqa := h_step_38878 α hα
  have hqb := h_step_38878 β hβ
  have hm : 0 < ‖α - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqa.symm)
  set x : ℤ := q.num with h_step_5469
  set y : ℤ := (q.den : ℤ) with h_step_11123
  have hyR : ((y : ℤ) : ℝ) = (q.den : ℝ) := by simp [h_step_11123]
  have hy0 : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hy1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have hxC : ((x : ℤ) : ℂ) = (q : ℂ) * ((y : ℤ) : ℂ) := by
    have := q.den_nz
    rw [h_step_5469, h_step_11123, Rat.cast_def]
    push_cast
    field_simp
  have h_step_21267 : ((y : ℤ) : ℂ) = ((q.den : ℝ) : ℂ) := by simp [h_step_11123]
  have hcop : IsCoprime x y := Rat.isCoprime_num_den q
  set V : ℤ := MvPolynomial.eval ![x, y] (f.homogenize n) with h_step_49860
  have h_step_3948 : ((V : ℤ) : ℚ) = aeval q f * (q.den : ℚ) ^ n := by
    have h1 := MvPolynomial.map_eval (Int.castRingHom ℚ) ![x, y] (f.homogenize n)
    have hx1 : ((Int.castRingHom ℚ) ∘ ![x, y]) 1 ≠ 0 := by simp [h_step_11123, q.den_nz]
    rw [← homogenize_map, eval_homogenize natDegree_map_le _ hx1] at h1
    have hx0 : ((Int.castRingHom ℚ) ∘ ![x, y]) 0 / ((Int.castRingHom ℚ) ∘ ![x, y]) 1 = q := by
      simp [h_step_5469, h_step_11123, Rat.num_div_den]
    have aux_sym_7719 : eval q (f.map (Int.castRingHom ℚ)) = aeval q f := by
      rw [eval_map, aeval_def]; rfl
    rw [hx0, aux_sym_7719] at h1
    rw [← h_step_49860] at h1
    simpa [h_step_11123] using h1
  have hV0 : V ≠ 0 := by
    intro h0
    have h2 : aeval q f * (q.den : ℚ) ^ n = 0 := by rw [← h_step_3948, h0]; simp
    rcases mul_eq_zero.mp h2 with h | h
    · exact hq h
    · exact pow_ne_zero _ (by exact_mod_cast q.den_nz) h
  obtain ⟨αs, h_step_42465, hmem⟩ := AuxNs3130.aux_lem_19611 f
  obtain ⟨a, ha⟩ := hmem α hα
  obtain ⟨b, hb⟩ := hmem β hβ
  obtain ⟨-, p, β', hpdeg, h_step_16521, h_step_10893, h_step_7731, h_step_6402⟩ :=
    AuxNs3015 AuxNs3056 f n x y V αs rfl h_step_42465 hcop h_step_49860 hV0
  have aux_sym_8976 := AuxNs3130.aux_decl_171 α β q (x : ℂ) (y : ℂ) (q.den : ℝ) hy0 h_step_21267 hxC h_step_42051 hqa hqb
  have hdiff := h_step_6402 a b
  rw [ha, hb] at hdiff
  rw [← hdiff] at aux_sym_8976
  have aux_sym_10764 := (hB p hpdeg (by rw [h_step_10893]; exact hdisc) (β' a) (h_step_7731 a) (β' b)
    (h_step_7731 b)).1
  have h_step_35767 : aux_sym_8815 p = aux_sym_8815 f := by simp only [aux_sym_8815, h_step_10893, hpdeg, hn]
  rw [h_step_35767, h_step_16521, h_step_10893] at aux_sym_10764
  have h_step_17563 : V * f.discr ≠ 0 := mul_ne_zero hV0 hdisc
  have h_step_19283 := aux_le_lem_494 (V * f.discr) h_step_17563
  have h_step_30865 := aux_le_lem_5503 (V * f.discr)
  have aux_sym_5980 : ‖(q : ℂ)‖ ≤ 3 * c0 * size f := by
    have h1 := aux_sym_5102 α hα
    have h2 := aux_sym_5102 β hβ
    have h3 : ‖(q : ℂ)‖ ≤ ‖α‖ + ‖α - q‖ := by
      calc ‖(q : ℂ)‖ = ‖α - (α - q)‖ := by ring_nf
        _ ≤ ‖α‖ + ‖α - q‖ := norm_sub_le _ _
    have h4 : ‖α - β‖ ≤ ‖α‖ + ‖β‖ := norm_sub_le _ _
    linarith
  have hxR : |((x : ℤ) : ℝ)| ≤ 3 * c0 * (size f * q.den) := by
    have h := congrArg norm hxC
    rw [norm_mul, Complex.norm_intCast, h_step_21267, Complex.norm_real, Real.norm_of_nonneg hy0.le] at h
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_right aux_sym_5980 hy0.le]
  have h_step_21590 := h_step_3270 x y
  rw [← h_step_49860, hyR] at h_step_21590
  have h_step_23407 := AuxNs3130.aux_decl_293 c0 (size f) (q.den : ℝ) (x : ℝ) (V : ℝ) (f.discr : ℝ) n
    hc0 hS1 hy1 hxR h_step_21590 h_step_1118
  have h_step_8318 : aux_sym_6549 (V * f.discr) ≤ K * (size f * q.den) ^ (3 * n + 1) := by
    calc aux_sym_6549 (V * f.discr) ≤ |((V * f.discr : ℤ) : ℝ)| := h_step_19283
      _ = |(V : ℝ)| * |(f.discr : ℝ)| := by push_cast; exact abs_mul _ _
      _ ≤ _ := h_step_23407
  set T := size f * (q.den : ℝ) with h_step_53689
  have aux_sym_9572 : 1 ≤ T := by nlinarith
  have aux_sym_5406 : aux_sym_6549 (V * f.discr) ^ e ≤ K * T ^ (1 / ((g : ℝ) + 1)) := by
    calc aux_sym_6549 (V * f.discr) ^ e ≤ (K * T ^ (3 * n + 1)) ^ e :=
          Real.rpow_le_rpow (by linarith) h_step_8318 he.le
      _ = K ^ e * T ^ (((3 * n + 1 : ℕ) : ℝ) * e) := by
          rw [Real.mul_rpow h_step_30515.le (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by linarith)]
      _ ≤ K * T ^ (1 / ((g : ℝ) + 1)) :=
          mul_le_mul (Real.rpow_le_self_of_one_le hK1 he1)
            (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 aux_sym_4200) (by positivity) h_step_30515.le
  have h_step_3396 : 0 < aux_sym_8815 f := by
    unfold aux_sym_8815
    have hD0 : (0 : ℝ) < |(f.discr : ℝ)| := abs_pos.mpr (by exact_mod_cast hdisc)
    exact lt_min hD0 (mul_pos (lt_of_lt_of_le one_pos (aux_le_lem_5503 f.discr))
      (Real.rpow_pos_of_pos hD0 _))
  have h_step_39840 : 0 < T ^ (1 / ((g : ℝ) + 1)) := Real.rpow_pos_of_pos (by linarith) _
  have hP : ‖β' a - β' b‖ ≤ aux_sym_9577 * aux_sym_8815 f * (K * T ^ (1 / ((g : ℝ) + 1))) := by
    calc ‖β' a - β' b‖ ≤ aux_sym_9577 * aux_sym_8815 f * aux_sym_6549 (V * f.discr) ^ e := aux_sym_10764
      _ ≤ aux_sym_9577 * aux_sym_8815 f * (K * T ^ (1 / ((g : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left aux_sym_5406 (mul_pos h_step_7952 h_step_3396).le
  have h2 := aux_sym_8976.trans hP
  rw [div_le_iff₀ (mul_pos (mul_pos two_pos (pow_pos hy0 2)) hm)] at h2
  have hC : 2 * aux_sym_9577 * K ≤ (G' g : ℝ) := AuxNs6440.aux_le_lem_135 hL.1 hL.2 n g aux_sym_4448
  have h_step_9145 : 0 < 2 * aux_sym_9577 * K := by positivity
  rw [div_le_iff₀ (mul_pos (mul_pos h_step_3396 (pow_pos hy0 2)) h_step_39840)]
  calc (G' g : ℝ)⁻¹ ≤ (2 * aux_sym_9577 * K)⁻¹ := inv_anti₀ h_step_9145 hC
    _ ≤ ‖α - q‖ * (aux_sym_8815 f * (q.den : ℝ) ^ 2 * T ^ (1 / ((g : ℝ) + 1))) := by
      rw [inv_eq_one_div, div_le_iff₀ h_step_9145]
      exact h2.trans_eq (by ring)

end aux_sym_5167.aux_sym_7962.AuxNs2938
