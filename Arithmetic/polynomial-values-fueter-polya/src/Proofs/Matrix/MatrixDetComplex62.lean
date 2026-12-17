module
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.NumberTheory.Divisors

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix
open scoped MatrixGroups

def finsetDef_382 (M : ℕ) : Finset (ℕ × ℕ) :=
  (M.divisors ×ˢ Finset.range M).filter fun x => x.2 < x.1

def matrixDef_157 (M : ℕ) (x : ℕ × ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(x.1 : ℤ), (x.2 : ℤ); 0, ((M / x.1 : ℕ) : ℤ)]

private theorem aux_iff_lem_1228 {M : ℕ} {x : ℕ × ℕ} :
    x ∈ finsetDef_382 M ↔ x.1 ∣ M ∧ M ≠ 0 ∧ x.2 < M ∧ x.2 < x.1 := by
  simp [finsetDef_382, Nat.mem_divisors, and_assoc]

theorem det_eq_lem_69 {M : ℕ} {x : ℕ × ℕ} (hx : x ∈ finsetDef_382 M) : (matrixDef_157 M x).det = M := by
  obtain ⟨hdvd, -, -, -⟩ := aux_iff_lem_1228.mp hx
  rw [matrixDef_157, Matrix.det_fin_two_of]
  simp only [mul_zero, sub_zero]
  exact_mod_cast Nat.mul_div_cancel' hdvd

theorem eq_of_matrix_det_lem_38 {M : ℕ} (hM : 0 < M) (Z : Matrix (Fin 2) (Fin 2) ℤ) (aux_sym_5944 : Z.det = M) :
    ∃ x ∈ finsetDef_382 M, ∃ γ : SL(2, ℤ), Z = matrixDef_157 M x * γ.1 := by
  have aux_sym_6395 : Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0 = M := by rw [← aux_sym_5944, Matrix.det_fin_two]
  have h_step_20222 := Int.gcd_eq_gcd_ab (Z 1 0) (Z 1 1)
  obtain ⟨c', hc'⟩ : ((Z 1 0).gcd (Z 1 1) : ℤ) ∣ Z 1 0 := Int.gcd_dvd_left ..
  obtain ⟨d', hd'⟩ : ((Z 1 0).gcd (Z 1 1) : ℤ) ∣ Z 1 1 := Int.gcd_dvd_right ..
  have hg0 : (0 : ℤ) ≤ ((Z 1 0).gcd (Z 1 1) : ℤ) := Int.natCast_nonneg _
  generalize ((Z 1 0).gcd (Z 1 1) : ℤ) = g at h_step_20222 hc' hd' hg0
  generalize Int.gcdA (Z 1 0) (Z 1 1) = A at h_step_20222
  generalize Int.gcdB (Z 1 0) (Z 1 1) = B at h_step_20222
  have h_step_5340 : (M : ℤ) = (Z 0 0 * d' - Z 0 1 * c') * g := by
    rw [← aux_sym_6395, hc', hd']
    ring
  have h_step_52482 : (0 : ℤ) < M := by exact_mod_cast hM
  have hg : 0 < g := by
    rcases hg0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at h_step_5340
      omega
  have ha : 0 < Z 0 0 * d' - Z 0 1 * c' := by nlinarith
  generalize h_step_6211 : Z 0 0 * d' - Z 0 1 * c' = a at h_step_5340 ha
  have hunit : c' * A + d' * B = 1 := by
    have h1 : g * (c' * A + d' * B) = g * 1 := by rw [hc', hd'] at h_step_20222; linear_combination -h_step_20222
    exact mul_left_cancel₀ hg.ne' h1
  set b : ℤ := Z 0 0 * A + Z 0 1 * B with hb
  set k : ℤ := -(b / a) with hk
  let S : SL(2, ℤ) := ⟨!![d', A + d' * k; -c', B - c' * k], by
    rw [Matrix.det_fin_two_of]
    linear_combination hunit⟩
  have hr0 : 0 ≤ b % a := Int.emod_nonneg _ ha.ne'
  have hr1 : b % a < a := Int.emod_lt_of_pos _ ha
  have haM : a ≤ M := by nlinarith
  have h_step_30828 : ((M / a.toNat : ℕ) : ℤ) = g := by
    have hM' : M = a.toNat * g.toNat := by
      have : ((a.toNat * g.toNat : ℕ) : ℤ) = M := by
        push_cast
        rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hg.le, h_step_5340]
      exact_mod_cast this.symm
    rw [hM', Nat.mul_div_cancel_left _ (by omega)]
    exact Int.toNat_of_nonneg hg.le
  have hmem : (a.toNat, (b % a).toNat) ∈ finsetDef_382 M := by
    have hM' : M = a.toNat * g.toNat := by
      have : ((a.toNat * g.toNat : ℕ) : ℤ) = M := by
        push_cast
        rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hg.le, h_step_5340]
      exact_mod_cast this.symm
    refine aux_iff_lem_1228.mpr ⟨⟨g.toNat, hM'⟩, hM.ne', ?_, ?_⟩ <;> simp only <;> omega
  have hH : matrixDef_157 M (a.toNat, (b % a).toNat) = !![a, b % a; 0, g] := by
    rw [matrixDef_157]
    simp only [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hr0, h_step_30828]
  have hZS : Z * S.1 = matrixDef_157 M (a.toNat, (b % a).toNat) := by
    rw [hH]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_two, Int.emod_def]
    · linear_combination h_step_6211
    · linear_combination -hb + k * h_step_6211 + a * hk
    · linear_combination d' * hc' - c' * hd'
    · linear_combination -h_step_20222 + k * (d' * hc' - c' * hd')
  refine ⟨_, hmem, S⁻¹, ?_⟩
  rw [← hZS, Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]

theorem aux_eq_lem_11445 {M : ℕ} {x y : ℕ × ℕ} (hx : x ∈ finsetDef_382 M) (hy : y ∈ finsetDef_382 M)
    (γ : SL(2, ℤ)) (h : matrixDef_157 M x * γ.1 = matrixDef_157 M y) : x = y := by
  obtain ⟨hxd, aux_sym_7333, h_step_53391, h_step_4758⟩ := aux_iff_lem_1228.mp hx
  obtain ⟨h_step_33282, -, h_step_37977, h_step_27134⟩ := aux_iff_lem_1228.mp hy
  have hex : 0 < M / x.1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero aux_sym_7333) hxd) (by omega)
  have h_step_38403 : 0 < M / y.1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero aux_sym_7333) h_step_33282) (by omega)
  have aux_sym_6395 : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact γ.2
  have aux_sym_6981 := congrFun (congrFun h 0) 0
  have h_step_39727 := congrFun (congrFun h 0) 1
  have aux_sym_10327 := congrFun (congrFun h 1) 0
  have h_step_19138 := congrFun (congrFun h 1) 1
  simp only [matrixDef_157, Int.natCast_ediv, Fin.isValue, Matrix.mul_apply, of_apply, cons_val',
    cons_val_fin_one, cons_val_zero, Fin.sum_univ_two, cons_val_one, zero_mul, zero_add,
    mul_eq_zero] at aux_sym_6981 h_step_39727 aux_sym_10327 h_step_19138
  have hex' : (0 : ℤ) < (M : ℤ) / (x.1 : ℤ) := by exact_mod_cast hex
  have h_step_47081 : (0 : ℤ) < (M : ℤ) / (y.1 : ℤ) := by exact_mod_cast h_step_38403
  have hr : γ.1 1 0 = 0 := aux_sym_10327.resolve_left hex'.ne'
  rw [hr, mul_zero, sub_zero] at aux_sym_6395
  rw [hr, mul_zero, add_zero] at aux_sym_6981
  have hs : 0 < γ.1 1 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hp : 0 < γ.1 0 0 := by nlinarith
  have hs1 : γ.1 1 1 = 1 := by nlinarith
  have hp1 : γ.1 0 0 = 1 := by nlinarith
  rw [hp1, mul_one] at aux_sym_6981
  rw [hs1, mul_one] at h_step_39727
  have h21 : (x.2 : ℤ) < x.1 := by exact_mod_cast h_step_4758
  have h_step_33519 : (y.2 : ℤ) < y.1 := by exact_mod_cast h_step_27134
  have h_step_11988 : (0 : ℤ) ≤ x.2 := Int.natCast_nonneg _
  have h_step_18993 : (0 : ℤ) ≤ y.2 := Int.natCast_nonneg _
  have hq : γ.1 0 1 = 0 := by
    rcases lt_trichotomy (γ.1 0 1) 0 with hq | hq | hq
    · nlinarith
    · exact hq
    · nlinarith
  rw [hq, mul_zero, zero_add] at h_step_39727
  exact Prod.ext (by exact_mod_cast aux_sym_6981) (by exact_mod_cast h_step_39727)

private noncomputable def matrixDef_350 (M : ℕ) (Z : Matrix (Fin 2) (Fin 2) ℤ) : ℕ × ℕ :=
  Classical.epsilon fun x => x ∈ finsetDef_382 M ∧ ∃ γ : SL(2, ℤ), Z = matrixDef_157 M x * γ.1

private theorem eq_of_matrix_det_lem_57 {M : ℕ} (hM : 0 < M) {Z : Matrix (Fin 2) (Fin 2) ℤ}
    (aux_sym_5944 : Z.det = M) :
    matrixDef_350 M Z ∈ finsetDef_382 M ∧ ∃ γ : SL(2, ℤ), Z = matrixDef_157 M (matrixDef_350 M Z) * γ.1 := by
  obtain ⟨x, hx, γ, h⟩ := eq_of_matrix_det_lem_38 hM Z aux_sym_5944
  exact Classical.epsilon_spec (p := fun x => x ∈ finsetDef_382 M ∧ ∃ γ : SL(2, ℤ),
    Z = matrixDef_157 M x * γ.1) ⟨x, hx, γ, h⟩

private theorem aux_eq_lem_7512 {M : ℕ} (hM : 0 < M) (g : SL(2, ℤ)) {x : ℕ × ℕ}
    (hx : x ∈ finsetDef_382 M) :
    matrixDef_350 M (g⁻¹.1 * matrixDef_157 M (matrixDef_350 M (g.1 * matrixDef_157 M x))) = x := by
  obtain ⟨hy, h_step_37974, h1⟩ := eq_of_matrix_det_lem_57 hM (Z := g.1 * matrixDef_157 M x)
    (by rw [Matrix.det_mul, g.2, one_mul, det_eq_lem_69 hx])
  generalize matrixDef_350 M (g.1 * matrixDef_157 M x) = y at hy h1 ⊢
  obtain ⟨hz, h_step_44019, h2⟩ := eq_of_matrix_det_lem_57 hM (Z := g⁻¹.1 * matrixDef_157 M y)
    (by rw [Matrix.det_mul, (g⁻¹).2, one_mul, det_eq_lem_69 hy])
  generalize matrixDef_350 M (g⁻¹.1 * matrixDef_157 M y) = z at hz h2 ⊢
  apply aux_eq_lem_11445 hz hx (h_step_44019 * h_step_37974)
  calc matrixDef_157 M z * (h_step_44019 * h_step_37974).1 = matrixDef_157 M z * h_step_44019.1 * h_step_37974.1 := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    _ = g⁻¹.1 * (matrixDef_157 M y * h_step_37974.1) := by rw [← h2, Matrix.mul_assoc]
    _ = matrixDef_157 M x := by
        rw [← h1, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

theorem sum_eq_of_matrix_det_lem_7 {β : Type*} [AddCommMonoid β] {M : ℕ} (hM : 0 < M)
    (Φ : Matrix (Fin 2) (Fin 2) ℤ → β)
    (hΦ : ∀ Z : Matrix (Fin 2) (Fin 2) ℤ, Z.det = M → ∀ γ : SL(2, ℤ), Φ (Z * γ.1) = Φ Z)
    (g : SL(2, ℤ)) :
    ∑ x ∈ finsetDef_382 M, Φ (g.1 * matrixDef_157 M x) = ∑ x ∈ finsetDef_382 M, Φ (matrixDef_157 M x) := by
  refine Finset.sum_nbij' (fun x => matrixDef_350 M (g.1 * matrixDef_157 M x))
    (fun y => matrixDef_350 M (g⁻¹.1 * matrixDef_157 M y)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact (eq_of_matrix_det_lem_57 hM (by rw [Matrix.det_mul, g.2, one_mul, det_eq_lem_69 hx])).1
  · intro y hy
    exact (eq_of_matrix_det_lem_57 hM (by rw [Matrix.det_mul, (g⁻¹).2, one_mul, det_eq_lem_69 hy])).1
  · intro x hx
    exact aux_eq_lem_7512 hM g hx
  · intro y hy
    have := aux_eq_lem_7512 hM g⁻¹ hy
    rwa [inv_inv] at this
  · intro x hx
    obtain ⟨hy, γ, h⟩ := eq_of_matrix_det_lem_57 hM (Z := g.1 * matrixDef_157 M x)
      (by rw [Matrix.det_mul, g.2, one_mul, det_eq_lem_69 hx])
    exact (congrArg Φ h).trans (hΦ _ (det_eq_lem_69 hy) γ)

noncomputable def matrixComplexDef_186 (Z : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) : ℍ :=
  ofComplex (((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ))

private theorem complex_ne_zero_lem_58 {u v : ℤ} (h : u ≠ 0 ∨ v ≠ 0) (τ : ℍ) : (u : ℂ) * τ + v ≠ 0 := by
  intro h0
  have aux_sym_6739 := congrArg Complex.im h0
  have aux_sym_8919 := congrArg Complex.re h0
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, sub_zero, Complex.zero_re] at aux_sym_6739 aux_sym_8919
  have hu : (u : ℝ) = 0 := by
    rcases mul_eq_zero.mp aux_sym_6739 with h1 | h1
    · exact h1
    · exact absurd h1 τ.im_pos.ne'
  rw [hu, zero_mul, zero_add] at aux_sym_8919
  have hu' : u = 0 := by exact_mod_cast hu
  have hv' : v = 0 := by exact_mod_cast aux_sym_8919
  rcases h with h | h <;> contradiction

private theorem complex_ne_zero_of_matrix_det_lem {Z : Matrix (Fin 2) (Fin 2) ℤ} (aux_sym_5944 : Z.det ≠ 0) (τ : ℍ) :
    (Z 0 0 : ℂ) - Z 1 0 * τ ≠ 0 := by
  have h : -Z 1 0 ≠ 0 ∨ Z 0 0 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply aux_sym_5944
    rw [Matrix.det_fin_two, neg_eq_zero.mp hc.1, hc.2]
    ring
  have := complex_ne_zero_lem_58 h τ
  push_cast at this
  convert this using 1
  ring

private theorem det_complex_of_matrix_lem_8 (Z : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) :
    (((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ)).im =
      (Z.det : ℝ) * τ.im / Complex.normSq ((Z 0 0 : ℂ) - Z 1 0 * τ) := by
  rw [Complex.div_im, Matrix.det_fin_two]
  simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, add_zero]
  push_cast
  rw [UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
  ring

theorem complex_eq_of_matrix_det_lem_9 {Z : Matrix (Fin 2) (Fin 2) ℤ} (aux_sym_5944 : 0 < Z.det) (τ : ℍ) :
    (matrixComplexDef_186 Z τ : ℂ) = ((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ) := by
  have aux_sym_6739 : 0 < (((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ)).im := by
    rw [det_complex_of_matrix_lem_8]
    have hd : (0 : ℝ) < Z.det := by exact_mod_cast aux_sym_5944
    exact div_pos (mul_pos hd τ.im_pos) (Complex.normSq_pos.mpr (complex_ne_zero_of_matrix_det_lem aux_sym_5944.ne' τ))
  rw [matrixComplexDef_186, ofComplex_apply_of_im_pos aux_sym_6739]

private theorem eq_of_complex_lem_114 (N D p q r s : ℂ) (hD : D ≠ 0) :
    (p * (N / D) + q) / (r * (N / D) + s) = (p * N + q * D) / (r * N + s * D) := by
  rw [show p * (N / D) + q = (p * N + q * D) / D by field_simp,
    show r * (N / D) + s = (r * N + s * D) / D by field_simp, div_div_div_cancel_right₀ hD]

private theorem eq_of_complex_lem_354 (N D a b c d : ℂ) (hD : D ≠ 0) :
    (d * (N / D) - b) / (a - c * (N / D)) = (d * N - b * D) / (a * D - c * N) := by
  rw [show d * (N / D) - b = (d * N - b * D) / D by field_simp,
    show a - c * (N / D) = (a * D - c * N) / D by field_simp, div_div_div_cancel_right₀ hD]

theorem eq_of_matrix_det_lem_83 {Z : Matrix (Fin 2) (Fin 2) ℤ} (aux_sym_5944 : 0 < Z.det) (γ : SL(2, ℤ)) (τ : ℍ) :
    matrixComplexDef_186 (Z * γ.1) τ = γ⁻¹ • matrixComplexDef_186 Z τ := by
  have aux_sym_6395 : 0 < (Z * γ.1).det := by rw [Matrix.det_mul, γ.2, mul_one]; exact aux_sym_5944
  apply UpperHalfPlane.ext
  rw [complex_eq_of_matrix_det_lem_9 aux_sym_6395, coe_specialLinearGroup_apply, complex_eq_of_matrix_det_lem_9 aux_sym_5944,
    eq_of_complex_lem_114 _ _ _ _ _ _ (complex_ne_zero_of_matrix_det_lem aux_sym_5944.ne' τ), Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  congr 1 <;> ring

theorem eq_of_matrix_det_lem_55 {Z : Matrix (Fin 2) (Fin 2) ℤ} (aux_sym_5944 : 0 < Z.det) (g : SL(2, ℤ)) (τ : ℍ) :
    matrixComplexDef_186 (g.1 * Z) (g • τ) = matrixComplexDef_186 Z τ := by
  have aux_sym_6395 : 0 < (g.1 * Z).det := by rw [Matrix.det_mul, g.2, one_mul]; exact aux_sym_5944
  have hg : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
  have hD : (g.1 1 0 : ℂ) * τ + g.1 1 1 ≠ 0 := by
    refine complex_ne_zero_lem_58 ?_ τ
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at hg
    simp at hg
  apply UpperHalfPlane.ext
  rw [complex_eq_of_matrix_det_lem_9 aux_sym_6395, coe_specialLinearGroup_apply, complex_eq_of_matrix_det_lem_9 aux_sym_5944]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [eq_of_complex_lem_354 _ _ _ _ _ _ hD]
  have h_step_46364 : (g.1 0 0 : ℂ) * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by exact_mod_cast hg
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  congr 1
  · linear_combination ((Z 1 1 : ℂ) * τ - Z 0 1) * h_step_46364
  · linear_combination ((Z 0 0 : ℂ) - Z 1 0 * τ) * h_step_46364

end AuxNs3019
