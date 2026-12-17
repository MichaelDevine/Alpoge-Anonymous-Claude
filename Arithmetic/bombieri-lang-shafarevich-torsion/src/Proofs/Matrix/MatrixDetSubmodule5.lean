import Mathlib
import Proofs.Polynomial.PolyMatrixDet13
import Proofs.Matrix.MatrixComplexAnalytic5
import Proofs.Weierstrass.WeierstrassMatrixSubmoduleNeZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.J.MatrixDetNs27

open UpperHalfPlane
open scoped MatrixGroups

abbrev AuxNs358 : Type := Matrix (Fin 2) (Fin 2) ℤ

theorem aux_eq_lem_3073 {a b c d a' b' c' d' : ℤ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    (!![a, b; c, d] : AuxNs358) = !![a', b'; c', d'] := by rw [h1, h2, h3, h4]

theorem aux_lem_27389 {A : AuxNs358} (B : AuxNs358) {k : ℤ} (h : ∀ i j, k ∣ A i j) : ∀ i j, k ∣ (B * A) i j :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (h l j) _

theorem aux_lem_1386 {A : AuxNs358} (B : AuxNs358) {k : ℤ} (h : ∀ i j, k ∣ A i j) : ∀ i j, k ∣ (A * B) i j :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_left (h i l) _

theorem aux_lem_9202 (γ : SL(2, ℤ)) {A : AuxNs358} (h : AuxNs369 A) : AuxNs369 ((γ : AuxNs358) * A) := by
  intro k hk
  refine h k ?_
  have e : ((γ⁻¹ : SL(2, ℤ)) : AuxNs358) * ((γ : AuxNs358) * A) = A := by
    rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  rw [← e]; exact aux_lem_27389 _ hk

theorem aux_lem_8482 (γ : SL(2, ℤ)) {A : AuxNs358} (h : AuxNs369 A) : AuxNs369 (A * (γ : AuxNs358)) := by
  intro k hk
  refine h k ?_
  have e : (A * (γ : AuxNs358)) * ((γ⁻¹ : SL(2, ℤ)) : AuxNs358) = A := by
    rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  rw [← e]; exact aux_lem_1386 _ hk

theorem aux_lem_984 (N : ℤ) : AuxNs369 (aux_sym_92 N) := fun k h => isUnit_of_dvd_one (by simpa [aux_sym_92] using h 1 1)

theorem aux_exists_lem_170 (e b d : ℤ) (hd : 0 < d) (he : 0 < e)
    (h : ∀ k : ℤ, k ∣ e → k ∣ b → k ∣ d → IsUnit k) : ∃ x : ℤ, IsCoprime (e * x + b) d := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m := ⟨d.toNat, (Int.toNat_of_nonneg hd.le).symm⟩
  have hm : 0 < m := by exact_mod_cast hd
  have : NeZero m := ⟨hm.ne'⟩
  have aux_sym_1930 : 0 < Int.gcd e m := Int.gcd_pos_of_ne_zero_left _ he.ne'
  have : NeZero (Int.gcd e m) := ⟨aux_sym_1930.ne'⟩
  have hnm : Int.gcd e m ∣ m := by
    have : ((Int.gcd e m : ℕ) : ℤ) ∣ (m : ℤ) := Int.gcd_dvd_right _ _
    exact_mod_cast this
  have aux_sym_9715 : IsCoprime b (Int.gcd e m : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hk := h (Int.gcd b (Int.gcd e m)) (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _))
      (Int.gcd_dvd_left _ _) (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _))
    rw [Int.isUnit_iff] at hk
    omega
  have hx0 : (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) = b % (Int.gcd e m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast aux_sym_1930.ne'))
  have h_step_32899 : Nat.Coprime (b % (Int.gcd e m : ℤ)).toNat (Int.gcd e m) := by
    rw [← Nat.isCoprime_iff_coprime, hx0, Int.emod_def]
    rw [sub_eq_add_neg, ← mul_neg]
    exact aux_sym_9715.add_mul_left_left _
  obtain ⟨v, aux_sym_6589⟩ := ZMod.unitsMap_surjective hnm (ZMod.unitOfCoprime _ h_step_32899)
  have hy : Nat.Coprime (v : ZMod m).val m := ZMod.val_coe_unit_coprime v
  have hyx : (((v : ZMod m).val : ℕ) : ZMod (Int.gcd e m)) = (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ZMod (Int.gcd e m)) := by
    have := congrArg Units.val aux_sym_6589
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] at this
    rw [ZMod.natCast_val]; exact this
  have h_step_37899 : (Int.gcd e m : ℤ) ∣ ((v : ZMod m).val : ℤ) - b := by
    have h1 : (Int.gcd e m : ℤ) ∣ ((v : ZMod m).val : ℤ) - (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) := by
      refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ?_
      push_cast; exact hyx.symm
    have h2 : (Int.gcd e m : ℤ) ∣ (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) - b :=
      ⟨-(b / (Int.gcd e m : ℤ)), by rw [hx0, Int.emod_def]; ring⟩
    have := dvd_add h1 h2; rwa [sub_add_sub_cancel] at this
  obtain ⟨k, hk⟩ := h_step_37899
  refine ⟨Int.gcdA e m * k, ?_⟩
  have hbz := Int.gcd_eq_gcd_ab e m
  have h3 : e * (Int.gcdA e m * k) + b = ((v : ZMod m).val : ℤ) + (m : ℤ) * (-(Int.gcdB e m * k)) := by
    linear_combination (-1 : ℤ) * hk + (-k) * hbz
  rw [h3, IsCoprime.add_mul_left_left_iff]
  exact Nat.isCoprime_iff_coprime.mpr hy

end aux_sym_1422.J.MatrixDetNs27

namespace aux_sym_1422.J.MatrixDetNs27

open UpperHalfPlane
open scoped MatrixGroups

theorem eq_of_det_lem_8 (A : AuxNs358) (h : A.det = 1) : ∃ γ : SL(2, ℤ), (γ : AuxNs358) = A := ⟨⟨A, h⟩, rfl⟩

theorem det_eq_lem_77 (g : AuxNs358) (hg : AuxNs369 g) (hN : 0 < g.det) :
    ∃ γ γ' : SL(2, ℤ), g = (γ' : AuxNs358) * aux_sym_92 g.det * (γ : AuxNs358) := by
  set N := g.det with h_step_50861
  have hpr : ¬ (g 0 0 = 0 ∧ g 1 0 = 0) := by
    rintro ⟨h1, h2⟩
    rw [h_step_50861, Matrix.det_fin_two, h1, h2] at hN; simp at hN
  have hg0 : 0 < Int.gcd (g 0 0) (g 1 0) := by
    rcases Nat.eq_zero_or_pos (Int.gcd (g 0 0) (g 1 0)) with h | h
    · exact absurd (Int.gcd_eq_zero_iff.mp h) hpr
    · exact h
  set e : ℤ := (Int.gcd (g 0 0) (g 1 0) : ℤ) with he
  have he0 : 0 < e := by rw [he]; exact_mod_cast hg0
  obtain ⟨p', hp⟩ := Int.gcd_dvd_left (g 0 0) (g 1 0)
  obtain ⟨r', hr⟩ := Int.gcd_dvd_right (g 0 0) (g 1 0)
  rw [← he] at hp hr
  have hbz := Int.gcd_eq_gcd_ab (g 0 0) (g 1 0)
  rw [← he] at hbz
  set s := Int.gcdA (g 0 0) (g 1 0)
  set t := Int.gcdB (g 0 0) (g 1 0)
  have hB : s * p' + t * r' = 1 := by
    refine mul_left_cancel₀ he0.ne' ?_
    linear_combination (-s) * hp + (-t) * hr - hbz
  obtain ⟨h_step_18614, h_step_29846⟩ := eq_of_det_lem_8 !![s, t; -r', p'] (by rw [Matrix.det_fin_two_of]; linear_combination hB)
  obtain ⟨h_step_36996, h_step_22867⟩ := eq_of_det_lem_8 !![p', -t; r', s] (by rw [Matrix.det_fin_two_of]; linear_combination hB)
  set b := s * g 0 1 + t * g 1 1
  set d := -r' * g 0 1 + p' * g 1 1
  have hA : (h_step_18614 : AuxNs358) * g = !![e, b; 0, d] := by
    conv_lhs => rw [Matrix.eta_fin_two g]
    rw [h_step_29846, Matrix.mul_fin_two]
    exact aux_eq_lem_3073 (by linear_combination s * hp + t * hr + e * hB) rfl
      (by linear_combination (-r') * hp + p' * hr) rfl
  have h_step_3918 : N = e * d := by
    have h := congrArg Matrix.det hA
    rw [Matrix.det_mul, h_step_18614.prop, one_mul, Matrix.det_fin_two_of] at h
    rw [h_step_50861, h]; ring
  have aux_sym_6653 : 0 < d := by
    rw [h_step_3918] at hN; exact pos_of_mul_pos_right hN he0.le
  have h_step_13420 : AuxNs369 (!![e, b; 0, d] : AuxNs358) := hA ▸ aux_lem_9202 h_step_18614 hg
  obtain ⟨x, hx⟩ := aux_exists_lem_170 e b d aux_sym_6653 he0 (fun k h1 h2 h3 => h_step_13420 k (by
    intro i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]))
  obtain ⟨u, s', hus⟩ := hx
  obtain ⟨h_step_37974, h_step_33313⟩ := eq_of_det_lem_8 !![x, -1; 1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨h_step_41865, h_step_10238⟩ := eq_of_det_lem_8 !![0, 1; -1, x] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨h_step_44019, h_step_49831⟩ := eq_of_det_lem_8 !![e * x + b, -s'; d, u] (by rw [Matrix.det_fin_two_of]; linear_combination hus)
  obtain ⟨aux_sym_10453, h_step_50624⟩ := eq_of_det_lem_8 !![0, -1; 1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨aux_sym_9075, h_step_38964⟩ := eq_of_det_lem_8 !![0, 1; -1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨T', hT'⟩ := eq_of_det_lem_8 !![1, -(u * e); 0, 1] (by rw [Matrix.det_fin_two_of]; ring)
  have h1 : (h_step_36996 : AuxNs358) * (h_step_18614 : AuxNs358) = 1 := by
    rw [h_step_22867, h_step_29846, Matrix.mul_fin_two, Matrix.one_fin_two]
    exact aux_eq_lem_3073 (by linear_combination hB) (by ring) (by ring) (by linear_combination hB)
  have h2 : (h_step_37974 : AuxNs358) * (h_step_41865 : AuxNs358) = 1 := by
    rw [h_step_33313, h_step_10238, Matrix.mul_fin_two, Matrix.one_fin_two]
    exact aux_eq_lem_3073 (by ring) (by ring) (by ring) (by ring)
  have h3 : (!![e, b; 0, d] : AuxNs358) * (h_step_37974 : AuxNs358) =
      (h_step_44019 : AuxNs358) * ((aux_sym_10453 : AuxNs358) * aux_sym_92 N * (aux_sym_9075 : AuxNs358) * (T' : AuxNs358)) := by
    rw [h_step_33313, h_step_49831, h_step_50624, h_step_38964, hT', aux_sym_92]
    simp only [Matrix.mul_fin_two]
    exact aux_eq_lem_3073 (by ring) (by linear_combination e * hus + s' * h_step_3918) (by ring)
      (by linear_combination (-u) * h_step_3918)
  refine ⟨aux_sym_9075 * T' * h_step_41865, h_step_36996 * h_step_44019 * aux_sym_10453, ?_⟩
  calc g = ((h_step_36996 : AuxNs358) * (h_step_18614 : AuxNs358)) * g * ((h_step_37974 : AuxNs358) * (h_step_41865 : AuxNs358)) := by
        rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    _ = (h_step_36996 : AuxNs358) * (((h_step_18614 : AuxNs358) * g) * (h_step_37974 : AuxNs358)) * (h_step_41865 : AuxNs358) := by
        simp only [Matrix.mul_assoc]
    _ = (h_step_36996 : AuxNs358) * ((h_step_44019 : AuxNs358) * ((aux_sym_10453 : AuxNs358) * aux_sym_92 N * (aux_sym_9075 : AuxNs358) * (T' : AuxNs358))) * (h_step_41865 : AuxNs358) := by
        rw [hA, h3]
    _ = _ := by simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

end aux_sym_1422.J.MatrixDetNs27

namespace aux_sym_1422.J.MatrixDetNs27

theorem lt_of_complex_lem_26 {τ : ℂ} (hτ : 0 < τ.im) {a b c : ℤ} (ha : a ≠ 0)
    (hq : (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0) : b ^ 2 - 4 * a * c < 0 := by
  have h1 : ((2 * a : ℂ) * τ + b) ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ) := by
    push_cast; linear_combination (4 * (a : ℂ)) * hq
  have aux_sym_6739 : ((2 * a : ℂ) * τ + b).im = 2 * a * τ.im := by simp [Complex.mul_im]
  have e1 : (((2 * a : ℂ) * τ + b) ^ 2).im = 0 := by rw [h1, Complex.intCast_im]
  have e2 : (((2 * a : ℂ) * τ + b) ^ 2).re = ((b ^ 2 - 4 * a * c : ℤ) : ℝ) := by
    rw [h1, Complex.intCast_re]
  rw [sq, Complex.mul_im] at e1
  rw [sq, Complex.mul_re] at e2
  have hwi : ((2 * a : ℂ) * τ + b).im ≠ 0 := by
    rw [aux_sym_6739]; have : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    exact mul_ne_zero (mul_ne_zero two_ne_zero this) hτ.ne'
  have hwr : ((2 * a : ℂ) * τ + b).re = 0 := by
    have : 2 * ((2 * a : ℂ) * τ + b).re * ((2 * a : ℂ) * τ + b).im = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hwi
  have : ((b ^ 2 - 4 * a * c : ℤ) : ℝ) < 0 := by
    rw [← e2, hwr]; nlinarith [mul_self_pos.mpr hwi]
  exact_mod_cast this

theorem aux_lem_30493 : aux_sym_1422.J.detComplexDef_4 := by
  intro τ a b c κ hτ ha hq hprim hk
  have hD := lt_of_complex_lem_26 hτ ha hq
  have aux_sym_6395 := det_eq_lem_49 a b c κ
  obtain ⟨P, hP⟩ : ∃ P, P = a * c := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = κ * κ := ⟨_, rfl⟩
  have hi : 2 ≤ (matrixDef_310 a b c κ).det ∧ |b ^ 2 - 4 * a * c| ≤ 4 * (matrixDef_310 a b c κ).det ∧
      (matrixDef_310 a b c κ).det ≤ |b ^ 2 - 4 * a * c| := by
    rw [abs_of_neg hD, aux_sym_6395]
    rcases hk with hk | hk
    · have hb : b = 2 - 2 * κ := by omega
      have e1 : b ^ 2 - 4 * a * c = 4 - 8 * κ + 4 * Q - 4 * P := by rw [hb, hP, hQ]; ring
      have e2 : κ * (κ + b) + a * c = 2 * κ - Q + P := by rw [hb, hP, hQ]; ring
      rw [e1] at hD ⊢; rw [e2]; omega
    · have hb : b = 3 - 2 * κ := by omega
      have e1 : b ^ 2 - 4 * a * c = 9 - 12 * κ + 4 * Q - 4 * P := by rw [hb, hP, hQ]; ring
      have e2 : κ * (κ + b) + a * c = 3 * κ - Q + P := by rw [hb, hP, hQ]; ring
      rw [e1] at hD ⊢; rw [e2]; omega
  refine ⟨⟨by omega, ?_⟩, ?_, ?_, hi.2.2⟩
  · simp only [matrixDef_310, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast; linear_combination (-1 : ℂ) * hq
  · intro d hd
    have h_step_44196 := hd 0 0; have aux_sym_3145 := hd 0 1; have h_step_42554 := hd 1 0; have h_step_11541 := hd 1 1
    simp only [matrixDef_310, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at h_step_44196 aux_sym_3145 h_step_42554 h_step_11541
    refine hprim d h_step_42554 ?_ (dvd_neg.mp aux_sym_3145)
    have := dvd_sub h_step_11541 h_step_44196; rwa [add_sub_cancel_left] at this
  · rw [max_le_iff]
    constructor
    · exact_mod_cast hi.1
    · rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by linarith [hi.2.1] : |b ^ 2 - 4 * a * c| ≤ (matrixDef_310 a b c κ).det * 4)

end aux_sym_1422.J.MatrixDetNs27

namespace aux_sym_1422.J.MatrixDetNs27

open UpperHalfPlane
open scoped MatrixGroups

theorem of_complex_lem_318 {g h : AuxNs358} {z w u : ℂ} (h1 : matrixDetComplexDef_46 g z w) (h2 : matrixDetComplexDef_46 h w u) : matrixDetComplexDef_46 (h * g) z u := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos h2.1 h1.1, ?_⟩
  have e1 := h1.2; have e2 := h2.2
  simp only [Matrix.mul_apply, Fin.sum_univ_two]; push_cast
  linear_combination ((h 0 0 : ℂ) - u * (h 1 0 : ℂ)) * e1 +
    ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) * e2

theorem complex_ne_zero_of_det_lem {g : AuxNs358} {z : ℂ} (hz : 0 < z.im) (aux_sym_6395 : g.det ≠ 0) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h0
  have i0 := congrArg Complex.im h0
  simp at i0
  have hc : g 1 0 = 0 := by
    rcases i0 with i0 | i0
    · exact_mod_cast i0
    · linarith
  have hd : (g 1 1 : ℂ) = 0 := by rw [hc] at h0; simpa using h0
  have hd' : g 1 1 = 0 := by exact_mod_cast hd
  rw [Matrix.det_fin_two, hc, hd'] at aux_sym_6395; simp at aux_sym_6395

theorem aux_sym_3930 {g : AuxNs358} {z w : ℂ} (hz : 0 < z.im) (h : matrixDetComplexDef_46 g z w) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := complex_ne_zero_of_det_lem hz h.1.ne'

theorem eq_of_complex_lem_1057 {g : AuxNs358} {z w w' : ℂ} (hz : 0 < z.im) (h : matrixDetComplexDef_46 g z w) (h' : matrixDetComplexDef_46 g z w') :
    w = w' := by
  have hd := aux_sym_3930 hz h
  have e : w * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) = w' * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) := by
    rw [← h.2, ← h'.2]
  exact mul_right_cancel₀ hd e

theorem complex_lem_66 (γ : SL(2, ℤ)) (τ : ℍ) : matrixDetComplexDef_46 (γ : AuxNs358) τ ((γ • τ : ℍ) : ℂ) := by
  refine ⟨by rw [γ.prop]; norm_num, ?_⟩
  have hd : ((γ : AuxNs358) 1 0 : ℂ) * τ + ((γ : AuxNs358) 1 1 : ℂ) ≠ 0 :=
    complex_ne_zero_of_det_lem τ.im_pos (by rw [γ.prop]; norm_num)
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [div_mul_cancel₀ _ hd]

theorem complex_lem_163 (N : ℕ) (hN : 0 < N) (τ : ℂ) : matrixDetComplexDef_46 (aux_sym_92 N) τ ((N : ℂ) * τ) := by
  refine ⟨by rw [det_eq_lem_27]; exact_mod_cast hN, ?_⟩
  simp [aux_sym_92]

theorem eq_of_complex_lem_868 {z : ℂ} (hz : z ∈ AuxNs14) : aux_sym_5590 z = aux_sym_8934 ⟨z, hz⟩ := by
  unfold aux_sym_5590; rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]

theorem aux_eq_lem_11956 (γ : SL(2, ℤ)) (τ : ℍ) : aux_sym_8934 (γ • τ) = aux_sym_8934 τ := (MatrixComplexNs16.matrix_complex_eq_lem_4 γ τ).1

theorem aux_eq_lem_16393 {g : AuxNs358} (h : AuxNs369 g) : aux_decl_22 g = 1 := by
  have hd : ∀ i j, (aux_decl_22 g : ℤ) ∣ g i j := by
    intro i j; fin_cases i <;> fin_cases j
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
  have := Int.isUnit_iff.mp (h _ hd)
  omega

theorem aux_lem_16953 : aux_sym_1422.J.matrixDetComplexDef_52 := by
  intro g z w hz hM
  set c0 := aux_decl_22 g with hc0
  have hd : ∀ i j, (c0 : ℤ) ∣ g i j := by
    intro i j; fin_cases i <;> fin_cases j
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
  have h_step_46588 : 0 < c0 := by
    rcases Nat.eq_zero_or_pos c0 with h | h
    · exfalso
      have h0 : ∀ i j, g i j = 0 := fun i j => by
        have := hd i j; rw [h, Nat.cast_zero, zero_dvd_iff] at this; exact this
      have := hM.1; rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at this; simp at this
    · exact h
  set aux_sym_6713 : AuxNs358 := Matrix.of fun i j => g i j / c0 with hg0
  have hgg : ∀ i j, g i j = c0 * aux_sym_6713 i j := fun i j => by
    rw [hg0, Matrix.of_apply, Int.mul_ediv_cancel' (hd i j)]
  have aux_sym_6395 : g.det = (c0 : ℤ) ^ 2 * aux_sym_6713.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hgg 0 0, hgg 0 1, hgg 1 0, hgg 1 1]; ring
  have h_step_4714 : (c0 : ℤ) ≠ 0 := by exact_mod_cast h_step_46588.ne'
  have hN : g.det / (c0 : ℤ) ^ 2 = aux_sym_6713.det := by
    rw [aux_sym_6395, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 h_step_4714)]
  have hpos : 0 < aux_sym_6713.det := by
    have := hM.1; rw [aux_sym_6395] at this; exact pos_of_mul_pos_right this (by positivity)
  have hP0 : AuxNs369 aux_sym_6713 := by
    intro k hk
    have h1 : ∀ i j, (k.natAbs * c0 : ℕ) ∣ (g i j).natAbs := fun i j => by
      rw [hgg i j, Int.natAbs_mul, mul_comm]; exact Nat.mul_dvd_mul_left _ (Int.natAbs_dvd_natAbs.mpr (hk i j))
    have h2 : k.natAbs * c0 ∣ c0 := by
      rw [hc0]; unfold aux_decl_22
      refine Nat.dvd_gcd ?_ ?_ <;> (rw [Int.natAbs_natCast]) <;> refine Nat.dvd_gcd ?_ ?_
      · exact h1 0 0
      · exact h1 0 1
      · exact h1 1 0
      · exact h1 1 1
    have h3 : k.natAbs ∣ 1 := by
      have := Nat.le_of_dvd h_step_46588 h2
      have aux_sym_6142 : k.natAbs ≠ 0 := by
        intro h0; rw [h0, zero_mul, zero_dvd_iff] at h2; omega
      have : k.natAbs = 1 := by nlinarith [Nat.pos_of_ne_zero aux_sym_6142]
      rw [this]
    exact Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp h3)
  have aux_sym_7333 : matrixDetComplexDef_46 aux_sym_6713 z w := by
    refine ⟨hpos, ?_⟩
    have e := hM.2
    rw [hgg 0 0, hgg 0 1, hgg 1 0, hgg 1 1] at e
    push_cast at e
    have hc : (c0 : ℂ) ≠ 0 := by exact_mod_cast h_step_46588.ne'
    refine mul_left_cancel₀ hc ?_
    linear_combination e
  obtain ⟨γ, γ', hγ⟩ := aux_sym_1422.J.MatrixDetNs27.det_eq_lem_77 aux_sym_6713 hP0 hpos
  rw [hN]
  set τ : ℍ := γ • (⟨z, hz⟩ : ℍ)
  have hn : 0 < aux_sym_6713.det.toNat := by omega
  set τ' : ℍ := ⟨(aux_sym_6713.det.toNat : ℂ) * τ, by
    rw [Complex.mul_im]; simp; exact mul_pos (by exact_mod_cast hn) τ.im_pos⟩
  have h1 : matrixDetComplexDef_46 (γ : AuxNs358) z τ := complex_lem_66 γ ⟨z, hz⟩
  have h2 : matrixDetComplexDef_46 (aux_sym_92 aux_sym_6713.det) (τ : ℂ) τ' := by
    have := complex_lem_163 _ hn τ; rw [Int.toNat_of_nonneg hpos.le] at this; exact this
  have h3 := of_complex_lem_318 (of_complex_lem_318 h1 h2) (complex_lem_66 γ' τ')
  rw [← Matrix.mul_assoc, ← hγ] at h3
  have hw := eq_of_complex_lem_1057 hz aux_sym_7333 h3
  refine ⟨τ, τ', rfl, ?_, ?_⟩
  · rw [eq_of_complex_lem_868 hz, aux_eq_lem_11956]
  · rw [hw, complex_eq_lem_22, aux_eq_lem_11956]

end aux_sym_1422.J.MatrixDetNs27

namespace aux_sym_1422.J.MatrixDetNs27

open UpperHalfPlane
open scoped MatrixGroups

theorem lt_of_complex_lem_23 {N : ℕ} {x y : ℂ} (h : complexDef_349 N x y) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · exact absurd (h0 ▸ h) (aux_sym_1422.of_complex_lem_649 x y)
  · exact h0

theorem complex_lem_191 (γ : SL(2, ℤ)) (τ : ℍ) : matrixDetComplexDef_46 ((γ⁻¹ : SL(2, ℤ)) : AuxNs358) ((γ • τ : ℍ) : ℂ) τ := by
  have := complex_lem_66 γ⁻¹ (γ • τ); rwa [inv_smul_smul] at this

theorem aux_lem_26876 (h_step_16821 : aux_sym_1422.P.auxDef_10666) : aux_sym_1422.J.matrixDetComplexDef_32 := by
  intro N z w hz hw ⟨τ, τ', hτ', hx, hy⟩
  have hN := lt_of_complex_lem_23 ⟨τ, τ', hτ', hx, hy⟩
  obtain ⟨h_step_37974, h1⟩ := h_step_16821 τ ⟨z, hz⟩ (by rw [← hx, eq_of_complex_lem_868 hz])
  obtain ⟨h_step_44019, h2⟩ := h_step_16821 τ' ⟨w, hw⟩ (by rw [← hy, eq_of_complex_lem_868 hw])
  refine ⟨(h_step_44019 : AuxNs358) * (aux_sym_92 N * ((h_step_37974⁻¹ : SL(2, ℤ)) : AuxNs358)), ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc]; exact aux_lem_8482 _ (aux_lem_9202 _ (aux_lem_984 _))
  · rw [Matrix.det_mul, Matrix.det_mul, h_step_44019.prop, (h_step_37974⁻¹).prop, det_eq_lem_27]; ring
  · have a1 := complex_lem_191 h_step_37974 τ
    rw [← h1] at a1
    have a2 := complex_lem_163 N hN τ; rw [← hτ'] at a2
    have a3 := complex_lem_66 h_step_44019 τ'; rw [← h2] at a3
    exact of_complex_lem_318 (of_complex_lem_318 a1 a2) a3

theorem aux_lem_12442 : aux_sym_1422.J.complexDef_284 := by
  intro N x y ⟨τ, τ', hτ', hx, hy⟩
  have hN := lt_of_complex_lem_23 ⟨τ, τ', hτ', hx, hy⟩
  refine ⟨ModularGroup.S • τ', ModularGroup.S • τ, ?_, ?_, ?_⟩
  · rw [modular_S_smul, modular_S_smul]
    show (-(τ : ℂ))⁻¹ = (N : ℂ) * (-(τ' : ℂ))⁻¹
    rw [hτ']
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have := τ.ne_zero
    field_simp
  · rw [hy, aux_eq_lem_11956]
  · rw [hx, aux_eq_lem_11956]

theorem aux_lem_12745 (h_step_16821 : aux_sym_1422.P.auxDef_10666) : aux_sym_1422.J.complexDef_278 := by
  intro N M x y w ⟨τ, h_step_31902, h1, hx, hy⟩ ⟨σ, σ1, h2, hy', hw⟩
  have hN := lt_of_complex_lem_23 ⟨τ, h_step_31902, h1, hx, hy⟩
  have hM := lt_of_complex_lem_23 ⟨σ, σ1, h2, hy', hw⟩
  obtain ⟨γ, hγ⟩ := h_step_16821 h_step_31902 σ (by rw [← hy, ← hy'])
  have a1 := complex_lem_163 N hN τ; rw [← h1] at a1
  have a2 := complex_lem_66 γ h_step_31902; rw [← hγ] at a2
  have a3 := complex_lem_163 M hM σ; rw [← h2] at a3
  have := aux_lem_16953 _ _ _ τ.im_pos (of_complex_lem_318 (of_complex_lem_318 a1 a2) a3)
  rw [complex_eq_lem_22, complex_eq_lem_22, ← hx, ← hw] at this
  exact ⟨_, this⟩

def aux_sym_5642 (τ : ℂ) : Prop :=
  ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0

theorem of_complex_lem_240 {g : AuxNs358} {σ τ : ℂ} (hτ : 0 < τ.im) (h : matrixDetComplexDef_46 g σ τ) (hq : aux_sym_5642 σ) : aux_sym_5642 τ := by
  obtain ⟨a, b, c, ha, hq⟩ := hq
  set p := g 0 0; set q := g 0 1; set r := g 1 0; set s := g 1 1
  have hσ : (p : ℂ) * σ + q = τ * (r * σ + s) := h.2
  set A := a * s ^ 2 - b * s * r + c * r ^ 2
  set B := -2 * a * s * q + b * (s * p + q * r) - 2 * c * p * r
  set C := a * q ^ 2 - b * q * p + c * p ^ 2
  have hE : (A : ℂ) * τ ^ 2 + (B : ℂ) * τ + (C : ℂ) = 0 := by
    simp only [A, B, C]; push_cast
    linear_combination (((p : ℂ) - r * τ) ^ 2) * hq +
      (-((a : ℂ) * ((s : ℂ) * τ - q + ((p : ℂ) - r * τ) * σ) + (b : ℂ) * ((p : ℂ) - r * τ))) * hσ
  have aux_sym_6395 : g.det ^ 2 * a = A * p ^ 2 + B * p * r + C * r ^ 2 := by
    rw [Matrix.det_fin_two]; simp only [A, B, C, p, q, r, s]; ring
  refine ⟨A, B, C, ?_, hE⟩
  intro hA
  rw [hA] at hE; simp at hE
  have aux_sym_7635 := congrArg Complex.im hE; simp at aux_sym_7635
  have hB : B = 0 := by
    rcases aux_sym_7635 with aux_sym_7635 | aux_sym_7635
    · exact_mod_cast aux_sym_7635
    · linarith
  rw [hB] at hE; simp at hE
  have hC : C = 0 := by exact_mod_cast hE
  rw [hA, hB, hC] at aux_sym_6395
  have h0 : g.det ^ 2 * a = 0 := by simpa using aux_sym_6395
  rcases mul_eq_zero.mp h0 with h0 | h0
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h0) h.1.ne'
  · exact ha h0

theorem iff_of_complex_lem_111 (x : ℂ) : complexDef_637 x ↔ ∃ τ : ℍ, aux_sym_5642 τ ∧ x = aux_sym_8934 τ :=
  ⟨fun ⟨τ, a, b, c, ha, hq, hx⟩ => ⟨τ, ⟨a, b, c, ha, hq⟩, hx⟩,
    fun ⟨τ, ⟨a, b, c, ha, hq⟩, hx⟩ => ⟨τ, a, b, c, ha, hq, hx⟩⟩

theorem aux_lem_22574 (h_step_16821 : aux_sym_1422.P.auxDef_10666) {σ τ : ℍ} (h : aux_sym_8934 σ = aux_sym_8934 τ) (hq : aux_sym_5642 σ) : aux_sym_5642 τ := by
  obtain ⟨γ, hγ⟩ := h_step_16821 σ τ h
  have := complex_lem_66 γ σ; rw [← hγ] at this
  exact of_complex_lem_240 τ.im_pos this hq

theorem aux_lem_1591 (h_step_16821 : aux_sym_1422.P.auxDef_10666) : aux_sym_1422.J.complexDef_544 := by
  intro N x y ⟨τ, τ', hτ', hx, hy⟩
  have hN := lt_of_complex_lem_23 ⟨τ, τ', hτ', hx, hy⟩
  rw [iff_of_complex_lem_111, iff_of_complex_lem_111]
  constructor
  · rintro ⟨σ, hq, hσ⟩
    have aux_sym_1323 := aux_lem_22574 h_step_16821 (hσ.symm.trans hx) hq
    have a1 := complex_lem_163 N hN τ; rw [← hτ'] at a1
    exact ⟨τ', of_complex_lem_240 τ'.im_pos a1 aux_sym_1323, hy⟩
  · rintro ⟨σ, hq, hσ⟩
    have aux_sym_1323 := aux_lem_22574 h_step_16821 (hσ.symm.trans hy) hq
    have a1 : matrixDetComplexDef_46 (!![1, 0; 0, (N : ℤ)] : AuxNs358) τ' τ := by
      refine ⟨by rw [Matrix.det_fin_two_of]; simp; exact hN, ?_⟩
      simp [hτ']; ring
    exact ⟨τ, of_complex_lem_240 τ.im_pos a1 aux_sym_1323, hx⟩

end aux_sym_1422.J.MatrixDetNs27

namespace aux_sym_1422.J.MatrixDetNs27

open UpperHalfPlane
open scoped MatrixGroups

theorem aux_lem_499 {k : ℤ} {g : ℕ} (hg : 0 < g) (h : k.natAbs * g ∣ g) : IsUnit k := by
  have h1 := Nat.le_of_dvd hg h
  have aux_sym_6142 : k.natAbs ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_dvd_iff] at h; omega
  have : k.natAbs = 1 := by nlinarith [Nat.pos_of_ne_zero aux_sym_6142]
  exact Int.isUnit_iff_natAbs_eq.mpr this

theorem aux_ne_zero_lem_1134 {a b c : ℤ} (ha : a ≠ 0) : ∃ a' b' c' k : ℤ, k ≠ 0 ∧ a = k * a' ∧ b = k * b' ∧
    c = k * c' ∧ ∀ d : ℤ, d ∣ a' → d ∣ b' → d ∣ c' → IsUnit d := by
  have hg : 0 < Int.gcd a (Int.gcd b c) := Int.gcd_pos_of_ne_zero_left _ ha
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a (Int.gcd b c)
  obtain ⟨b', hb'⟩ := dvd_trans (Int.gcd_dvd_right a (Int.gcd b c)) (Int.gcd_dvd_left b c)
  obtain ⟨c', hc'⟩ := dvd_trans (Int.gcd_dvd_right a (Int.gcd b c)) (Int.gcd_dvd_right b c)
  refine ⟨a', b', c', _, by exact_mod_cast hg.ne', ha', hb', hc', ?_⟩
  intro d h1 h2 h3
  have k : ∀ {y y' : ℤ}, y = (Int.gcd a (Int.gcd b c) : ℤ) * y' → d ∣ y' →
      ((d.natAbs * Int.gcd a (Int.gcd b c) : ℕ) : ℤ) ∣ y := by
    intro y y' hy hd
    rw [hy, Nat.cast_mul, mul_comm (d.natAbs : ℤ)]
    exact mul_dvd_mul_left _ (Int.natAbs_dvd.mpr hd)
  exact aux_lem_499 hg (Int.dvd_gcd (k ha' h1)
    (Int.natCast_dvd_natCast.mpr (Int.dvd_gcd (k hb' h2) (k hc' h3))))

theorem aux_lem_32680 (h_step_16821 : aux_sym_1422.P.auxDef_10666) : aux_sym_1422.J.complexDef_616 := by
  intro x
  constructor
  · rintro ⟨τ, a, b, c, ha, hq, hx⟩
    obtain ⟨a', b', c', k, hk, rfl, rfl, rfl, hp⟩ := aux_ne_zero_lem_1134 (b := b) (c := c) ha
    have ha' : a' ≠ 0 := by rintro rfl; simp at ha
    have hq' : (a' : ℂ) * τ ^ 2 + (b' : ℂ) * τ + (c' : ℂ) = 0 := by
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      refine mul_left_cancel₀ hk' ?_
      push_cast at hq; linear_combination hq
    obtain ⟨h1, h2, h3, -⟩ := aux_lem_30493 τ a' b' c' ((3 - b') / 2) τ.im_pos ha' hq' hp (by omega)
    have h4 := aux_lem_16953 _ _ _ τ.im_pos h1
    rw [aux_eq_lem_16393 h2, Nat.cast_one, one_pow, Int.ediv_one, complex_eq_lem_22, ← hx] at h4
    refine ⟨_, ?_, h4⟩
    have h5 : (2 : ℝ) ≤ ((matrixDef_310 a' b' c' ((3 - b') / 2)).det : ℝ) := le_trans (le_max_left _ _) h3
    have aux_sym_10106 : (2 : ℤ) ≤ (matrixDef_310 a' b' c' ((3 - b') / 2)).det := by exact_mod_cast h5
    omega
  · rintro ⟨N, hN2, τ, τ', hτ', hx, hy⟩
    obtain ⟨γ, hγ⟩ := h_step_16821 τ' τ (by rw [← hy, ← hx])
    have hN : 0 < N := by omega
    have a1 := complex_lem_163 N hN τ; rw [← hτ'] at a1
    have a2 := complex_lem_66 γ τ'; rw [← hγ] at a2
    have a3 := of_complex_lem_318 a1 a2
    have hP : AuxNs369 ((γ : AuxNs358) * aux_sym_92 N) := aux_lem_9202 _ (aux_lem_984 _)
    have aux_sym_6395 : ((γ : AuxNs358) * aux_sym_92 N).det = N := by rw [Matrix.det_mul, γ.prop, det_eq_lem_27, one_mul]
    set hm := (γ : AuxNs358) * aux_sym_92 N
    have e := a3.2
    rw [iff_of_complex_lem_111]
    refine ⟨τ, ?_, hx⟩
    by_cases hc : hm 1 0 = 0
    · exfalso
      have e' : ((hm 1 1 - hm 0 0 : ℤ) : ℂ) * τ = (hm 0 1 : ℂ) := by
        rw [hc] at e; push_cast at e ⊢; linear_combination -e
      have aux_sym_7635 := congrArg Complex.im e'
      rw [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.intCast_im, zero_mul,
        add_zero] at aux_sym_7635
      have hd : hm 1 1 = hm 0 0 := by
        rcases mul_eq_zero.mp aux_sym_7635 with h | h
        · have : hm 1 1 - hm 0 0 = 0 := by exact_mod_cast h
          omega
        · exact absurd h τ.im_pos.ne'
      rw [hd, sub_self, Int.cast_zero, zero_mul] at e'
      have hb : hm 0 1 = 0 := by exact_mod_cast e'.symm
      have hu := hP (hm 0 0) (by
        intro i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, hd])
      rw [Matrix.det_fin_two, hb, hc, hd] at aux_sym_6395
      rcases Int.isUnit_iff.mp hu with h | h <;> rw [h] at aux_sym_6395 <;> omega
    · exact ⟨hm 1 0, hm 1 1 - hm 0 0, -hm 0 1, hc, by push_cast; linear_combination -e⟩

theorem lin_indep_complex_lem_4 {τ : ℂ} (hτ : 0 < τ.im) : LinearIndependent ℝ ![(1 : ℂ), τ] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have i := congrArg Complex.im hst
  simp at i
  have ht : t = 0 := by
    rcases i with i | i
    · exact i
    · linarith
  subst ht; simp at hst; exact ⟨hst, rfl⟩

theorem aux_eq_lem_2595 {L L' : PeriodPair} (h : L.lattice = L'.lattice) : aux_sym_1422.P.aux_sym_3518 L = aux_sym_1422.P.aux_sym_3518 L' := by
  have hG : L.G = L'.G := by funext n; unfold PeriodPair.G; rw [h]
  unfold aux_sym_1422.P.aux_sym_3518 PeriodPair.g₂ PeriodPair.g₃; rw [hG]

theorem aux_eq_lem_2654 (L : PeriodPair) :
    ∃ L' : PeriodPair, L'.ω₁ = L.ω₂ ∧ L'.ω₂ = L.ω₁ ∧ L'.lattice = L.lattice := by
  refine ⟨⟨L.ω₂, L.ω₁, ?_⟩, rfl, rfl, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have := LinearIndependent.pair_iff.mp L.indep t s (by rw [add_comm]; exact h)
    exact ⟨this.2, this.1⟩
  · show Submodule.span ℤ {L.ω₂, L.ω₁} = Submodule.span ℤ {L.ω₁, L.ω₂}
    rw [Set.pair_comm]

theorem aux_ne_zero_lem_61 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  have := L.indep.ne_zero 0; simpa using this

theorem aux_ne_zero_lem_259 (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro h
  have hz : ((L.ω₂ / L.ω₁).re : ℂ) = L.ω₂ / L.ω₁ := Complex.ext (by simp) (by simp [h])
  have := LinearIndependent.pair_iff.mp L.indep (L.ω₂ / L.ω₁).re (-1) (by
    rw [Complex.real_smul, hz, div_mul_cancel₀ _ (aux_ne_zero_lem_61 L)]; simp)
  norm_num at this

theorem aux_lem_18483 (h_step_13057 : aux_sym_1422.P.complexDef_480) : aux_sym_1422.J.complexDef_285 := by
  intro x
  constructor
  · rintro ⟨τ, a, b, c, ha, hq, hx⟩
    obtain ⟨L, h1, h2⟩ : ∃ L : PeriodPair, L.ω₁ = 1 ∧ L.ω₂ = τ :=
      ⟨⟨1, τ, lin_indep_complex_lem_4 τ.im_pos⟩, rfl, rfl⟩
    refine ⟨L, ?_, (a : ℂ) * τ, ?_, ?_⟩
    · rw [h_step_13057.1 L (by rw [h1, h2, div_one]; exact τ.im_pos), h1, h2, div_one, complex_eq_lem_22, hx]
    · rintro ⟨n, hn⟩
      have aux_sym_7635 := congrArg Complex.im hn
      rw [Complex.intCast_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
        add_zero] at aux_sym_7635
      rcases mul_eq_zero.mp aux_sym_7635.symm with h | h
      · exact ha (by exact_mod_cast h)
      · exact τ.im_pos.ne' h
    · intro ω hω
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
      refine PeriodPair.mem_lattice.mpr ⟨-n * c, a * m - n * b, ?_⟩
      rw [h1, h2]; push_cast; linear_combination (-(n : ℂ)) * hq
  · rintro ⟨L, hL, β, hβ, hmul⟩
    obtain ⟨L', h_step_6662, hj, hpos⟩ : ∃ L' : PeriodPair, L'.lattice = L.lattice ∧
        aux_sym_1422.P.aux_sym_3518 L' = aux_sym_1422.P.aux_sym_3518 L ∧ 0 < (L'.ω₂ / L'.ω₁).im := by
      rcases lt_trichotomy (L.ω₂ / L.ω₁).im 0 with h | h | h
      · obtain ⟨L', e1, e2, aux_sym_7858⟩ := aux_eq_lem_2654 L
        refine ⟨L', aux_sym_7858, aux_eq_lem_2595 aux_sym_7858, ?_⟩
        rw [e1, e2, ← inv_div, Complex.inv_im]
        have : L.ω₂ / L.ω₁ ≠ 0 := fun h0 => aux_ne_zero_lem_259 L (by rw [h0]; simp)
        exact div_pos (neg_pos.mpr h) (Complex.normSq_pos.mpr this)
      · exact absurd h (aux_ne_zero_lem_259 L)
      · exact ⟨L, rfl, rfl, h⟩
    have hω := aux_ne_zero_lem_61 L'
    have h_step_17356 : L'.ω₂ = L'.ω₂ / L'.ω₁ * L'.ω₁ := by rw [div_mul_cancel₀ _ hω]
    have m1 := hmul _ (h_step_6662 ▸ L'.ω₁_mem_lattice); rw [← h_step_6662] at m1
    have aux_sym_1112 := hmul _ (h_step_6662 ▸ L'.ω₂_mem_lattice); rw [← h_step_6662] at aux_sym_1112
    obtain ⟨m, n, e1⟩ := PeriodPair.mem_lattice.mp m1
    obtain ⟨p, q, e2⟩ := PeriodPair.mem_lattice.mp aux_sym_1112
    set τ := L'.ω₂ / L'.ω₁
    rw [h_step_17356] at e1 e2
    have hb1 : β = m + n * τ := mul_right_cancel₀ hω (by linear_combination (-1 : ℂ) * e1)
    have hb2 : β * τ = p + q * τ := mul_right_cancel₀ hω (by linear_combination (-1 : ℂ) * e2)
    have hn : n ≠ 0 := by
      rintro rfl; exact hβ ⟨m, by rw [hb1]; simp⟩
    have hτ : ((UpperHalfPlane.ofComplex τ : ℍ) : ℂ) = τ := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
    refine ⟨UpperHalfPlane.ofComplex τ, n, m - q, -p, hn, ?_, ?_⟩
    · rw [hτ]; push_cast; linear_combination (-τ) * hb1 + hb2
    · rw [← hL, ← hj, h_step_13057.1 L' hpos]; rfl

end aux_sym_1422.J.MatrixDetNs27

namespace aux_sym_1422.J

theorem aux_lem_8606 : matrixDetDef_13 := MatrixDetNs27.det_eq_lem_77
theorem aux_lem_18782 : matrixDetComplexDef_52 := MatrixDetNs27.aux_lem_16953
theorem aux_lem_10723 : matrixDetComplexDef_32 := MatrixDetNs27.aux_lem_26876 aux_lem_28575
theorem aux_lem_19443 : auxDef_1337 := ⟨aux_lem_18782, aux_lem_10723⟩
theorem aux_lem_25185 : complexDef_284 := MatrixDetNs27.aux_lem_12442
theorem aux_lem_16885 : complexDef_278 := MatrixDetNs27.aux_lem_12745 aux_lem_28575
theorem aux_lem_18687 : complexDef_544 := MatrixDetNs27.aux_lem_1591 aux_lem_28575
theorem aux_lem_11355 : auxDef_9925 := ⟨aux_lem_25185, aux_lem_16885, aux_lem_18687⟩
theorem aux_lem_8269 : detComplexDef_4 := MatrixDetNs27.aux_lem_30493
theorem aux_lem_4817 : complexDef_616 := MatrixDetNs27.aux_lem_32680 aux_lem_28575
theorem aux_lem_12044 : complexDef_285 := MatrixDetNs27.aux_lem_18483 aux_lem_24236
theorem aux_lem_3195 : auxDef_6435 := ⟨aux_lem_8269, aux_lem_4817, aux_lem_12044⟩
theorem aux_lem_16899 : aux_sym_3765 := ⟨aux_lem_8606, aux_lem_19443, aux_lem_11355, aux_lem_3195⟩

end aux_sym_1422.J
