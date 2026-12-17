module
public import Proofs.NumberField.NumberFieldMatrixAlgHom2
public import Proofs.Matrix.MatrixZmodPrimeEq17
import Proofs.NumberField.NumberFieldMatrixDetNeZero6
import Proofs.General.AuxLemmas1021

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma matrix_zmod_lem_7 {p : ℕ} (g h : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
  exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma matrix_det_eq_lem_38 (c : ℕ) : ∃ (l : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ),
    l.Prime ∧ A.det = l ∧ aux_sym_9908 A (complexDef_102 c) (complexDef_102 c) := by
  by_cases hc : c = 0
  · refine ⟨3, !![1, -1; 1, 2], Nat.prime_three, by simp [Matrix.det_fin_two_of],
      by simp [Matrix.det_fin_two_of], ?_⟩
    have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [complexDef_102, hc, ↓reduceIte, UpperHalfPlane.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    apply Complex.ext <;> simp <;> nlinarith [h3]
  · refine ⟨2, !![1, -1; 1, 1], Nat.prime_two, by simp [Matrix.det_fin_two_of],
      by simp [Matrix.det_fin_two_of], ?_⟩
    simp only [complexDef_102, hc, ↓reduceIte, UpperHalfPlane.coe_I, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    apply Complex.ext <;> simp

private lemma of_complex_lem_903 {p : ℕ} [Fact p.Prime] {y : ℂ}
    (hy : y ∈ aux_sym_540 p) : IsIntegral ℤ y := by
  have hle : aux_sym_540 p ≤ (integralClosure ℤ ℂ).toSubring := by
    unfold aux_sym_540
    refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
    have aux_sym_5406 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    show IsIntegral ℤ _
    refine ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 (Fact.out : p.Prime).ne_zero, ?_⟩
    simp [aux_sym_5406]
  exact hle hy

private lemma eq_of_number_field_lem_17 {M : Type} [Field M] [NumberField M] {p : ℕ}
    {w' : HeightOneSpectrum (𝓞 M)} (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) {n : ℕ}
    (hn : n ∣ 6 * p) : w'.valuation M (n : M) = 1 := by
  obtain ⟨k, hk⟩ := hn
  rw [← map_natCast (algebraMap (𝓞 M) M), HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro h
  exact hw' (by rw [hk, Nat.cast_mul]; exact w'.asIdeal.mul_mem_right _ h)

theorem eq_of_number_field_matrix_lem_8 (hT : AuxStruct167) {M : Type} [Field M]
    [NumberField M] (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) (c : ℕ)
    (g : SL(2, ℤ)) (Ξ : (Fin 2 → ZMod p) → M)
    (h_step_53136 : ∀ v, v ≠ 0 → ιM (Ξ v) = aux_sym_3180 (auxDef_13531 c) p *
      zmodComplexDef_17 (auxDef_13531 c) p v (g • complexDef_102 c))
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ U : SL(2, ℤ), U • (g • complexDef_102 c) = g • complexDef_102 c →
      b ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a) :
    w'.valuation M (Ξ a - Ξ b) = 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set k := auxDef_13531 c with hk
  set τ := complexDef_102 c with hτ
  have hpre : ∀ v : Fin 2 → ZMod p, ∃ v', (g.1.map ((↑) : ℤ → ZMod p)).mulVec v' = v := fun v =>
    ⟨(g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec v, by rw [← matrix_zmod_lem_7, mul_inv_cancel]; simp⟩
  obtain ⟨a', rfl⟩ := hpre a
  obtain ⟨b', rfl⟩ := hpre b
  have ha' : a' ≠ 0 := fun h => ha (by rw [h, Matrix.mulVec_zero])
  have hb' : b' ≠ 0 := fun h => hb (by rw [h, Matrix.mulVec_zero])
  have hab' : ∀ U ∈ finsetDef_139 c, b' ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a' := by
    intro U hU h_step_5851
    have hfix : (g * U * g⁻¹) • (g • τ) = g • τ := by
      rw [mul_smul, mul_smul, inv_smul_smul, (aux_iff_lem_2063 c U).2 hU]
    apply hab _ hfix
    rw [h_step_5851]
    simp only [← matrix_zmod_lem_7, inv_mul_cancel_right]
  obtain ⟨aux_sym_8036, m, hm⟩ :=
    complex_ne_of_matrix_zmod_lem_3 aux_lem_1193 ha' hb' hab'
  have h_step_51456 : ιM (Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a')) =
      aux_sym_3180 k p * zmodComplexDef_17 k p a' τ := by
    rw [h_step_53136 _ ha, hT.fld_2885]
  have h_step_52590 : ιM (Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b')) =
      aux_sym_3180 k p * zmodComplexDef_17 k p b' τ := by
    rw [h_step_53136 _ hb, hT.fld_2885]
  obtain ⟨l, A, hl, hA, h_step_45515⟩ := matrix_det_eq_lem_38 c
  have h_step_39215 : IsIntegral ℤ (aux_sym_10519 (g • τ)) := by
    rw [(hT.aux_sym_1287.2 τ (g • τ)).2 ⟨g, rfl⟩ |>.symm]
    exact of_matrix_det_lem_28 hT hl hA h_step_45515
  have hint : ∀ v, v ≠ 0 → w'.valuation M (Ξ v) ≤ 1 := by
    intro v aux_sym_6589
    have hC : IsIntegral ℤ (ιM.toIntAlgHom (Ξ v)) := by
      rw [RingHom.toIntAlgHom_apply, h_step_53136 v aux_sym_6589]
      exact complex_of_zmod_prime_lem hT k p h_step_39215 aux_sym_6589
    exact w'.valuation_le_one (K := M)
      (⟨Ξ v, (isIntegral_algHom_iff _ ιM.injective).1 hC⟩ : 𝓞 M)
  have h_step_26602 : w'.valuation M ((6 * p : ℕ) : M) = 1 := eq_of_number_field_lem_17 hw' dvd_rfl
  have h_step_55998 : w'.valuation M (aux_sym_3180 k p : M) = 1 := by
    rw [aux_sym_3180, Nat.cast_pow, map_pow, show 12 * p = 2 * (6 * p) by ring, Nat.cast_mul,
      map_mul, eq_of_number_field_lem_17 hw' (Dvd.dvd.mul_right (by norm_num) p), h_step_26602,
      one_mul, one_pow]
  set d : M := Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b') -
    Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a') with hd
  have hμ0 : ((aux_sym_3180 k p : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (by positivity))
  have h_step_30850 : zmodComplexDef_17 k p b' τ - zmodComplexDef_17 k p a' τ ≠ 0 := sub_ne_zero.2 aux_sym_8036
  have h_step_42111 : ιM d = aux_sym_3180 k p * (zmodComplexDef_17 k p b' τ - zmodComplexDef_17 k p a' τ) := by
    rw [hd, map_sub, h_step_51456, h_step_52590]
    ring
  have aux_sym_6653 : d ≠ 0 := fun h => by
    have h' := h_step_42111
    rw [h, map_zero] at h'
    exact mul_ne_zero hμ0 h_step_30850 h'.symm
  set y : M := (aux_sym_3180 k p : M) * ((6 * p : ℕ) : M) ^ m / d with hy
  have h_step_54420 : ιM y = (6 * p : ℂ) ^ m / (zmodComplexDef_17 k p b' τ - zmodComplexDef_17 k p a' τ) := by
    rw [hy, map_div₀, map_mul, map_pow, map_natCast, map_natCast, h_step_42111]
    push_cast
    field_simp
  have h_step_6147 : IsIntegral ℤ (ιM y) := by
    have : Algebra.IsIntegral ℤ (aux_sym_540 p) := ⟨fun z =>
      (isIntegral_algHom_iff (aux_sym_540 p).subtype.toIntAlgHom Subtype.val_injective).1
        (of_complex_lem_903 z.2)⟩
    rw [h_step_54420]
    exact isIntegral_trans _ hm
  have hy1 : w'.valuation M y ≤ 1 :=
    w'.valuation_le_one (K := M) (⟨y, (isIntegral_algHom_iff ιM.toIntAlgHom ιM.injective).1 h_step_6147⟩ : 𝓞 M)
  have hdy : d * y = (aux_sym_3180 k p : M) * ((6 * p : ℕ) : M) ^ m := by
    rw [hy, mul_div_cancel₀ _ aux_sym_6653]
  have aux_sym_1561 : 1 ≤ w'.valuation M d := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w'.valuation M) hdy
    rw [map_mul, map_mul, map_pow, h_step_55998, h_step_26602, one_pow, one_mul] at h
    exact (mul_lt_one_of_lt_of_le hlt hy1).ne h
  have hle : w'.valuation M d ≤ 1 :=
    ((w'.valuation M).map_sub _ _).trans (max_le (hint _ hb) (hint _ ha))
  rw [Valuation.map_sub_swap]
  exact le_antisymm hle aux_sym_1561

end AuxNs3019
