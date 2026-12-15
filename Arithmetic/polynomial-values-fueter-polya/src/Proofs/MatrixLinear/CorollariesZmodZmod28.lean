module

public import Mathlib

@[expose] public section

namespace Corollaries

open Matrix Module
open scoped MatrixGroups

variable {p : ℕ}

private def zmodZmodDef_28 (t : ZMod p) : GL (Fin 2) (ZMod p) :=
  ⟨!![1, t; 0, 1], !![1, -t; 0, 1], by simp [one_fin_two],
    by simp [one_fin_two]⟩

private def matrixZmodZmodDef (t : ZMod p) : GL (Fin 2) (ZMod p) :=
  ⟨!![1, 0; t, 1], !![1, 0; -t, 1], by simp [one_fin_two],
    by simp [one_fin_two]⟩

private lemma matrix_zmod_eq_lem_56 (t : ZMod p) :
    (zmodZmodDef_28 t : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![1, t; 0, 1] :=
  rfl

private lemma matrix_zmod_eq_lem_10 (t : ZMod p) :
    (matrixZmodZmodDef t : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![1, 0; t, 1] :=
  rfl

private lemma abs_zmod_lt_lem : zmodZmodDef_28 (0 : ZMod p) = 1 :=
  Units.ext <| by simp [matrix_zmod_eq_lem_56, one_fin_two]

private lemma matrix_linear_eq_of_zmod_lem_12 (s t : ZMod p) :
    zmodZmodDef_28 s * zmodZmodDef_28 t = zmodZmodDef_28 (s + t) :=
  Units.ext <| by simp [matrix_zmod_eq_lem_56, add_comm]

private lemma zmod_eq_lem_1150 (t : ZMod p) (n : ℕ) :
    zmodZmodDef_28 t ^ n = zmodZmodDef_28 ((n : ZMod p) * t) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, abs_zmod_lt_lem]
  | succ n ih => rw [pow_succ, ih, matrix_linear_eq_of_zmod_lem_12, Nat.cast_succ, add_one_mul]

private lemma abs_zmod_lt_lem_2 : matrixZmodZmodDef (0 : ZMod p) = 1 :=
  Units.ext <| by simp [matrix_zmod_eq_lem_10, one_fin_two]

private lemma matrix_linear_eq_of_zmod_lem_54 (s t : ZMod p) :
    matrixZmodZmodDef s * matrixZmodZmodDef t = matrixZmodZmodDef (s + t) :=
  Units.ext <| by simp [matrix_zmod_eq_lem_10]

private lemma zmod_eq_lem_1124 (t : ZMod p) (n : ℕ) :
    matrixZmodZmodDef t ^ n = matrixZmodZmodDef ((n : ZMod p) * t) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, abs_zmod_lt_lem_2]
  | succ n ih => rw [pow_succ, ih, matrix_linear_eq_of_zmod_lem_54, Nat.cast_succ, add_one_mul]

variable [Fact p.Prime]

private lemma matrix_linear_mem_of_zmod_lem_16 {K : Subgroup (GL (Fin 2) (ZMod p))} {a : ZMod p} (ha : a ≠ 0)
    (hK : zmodZmodDef_28 a ∈ K) (t : ZMod p) : zmodZmodDef_28 t ∈ K := by
  have h := K.pow_mem hK (t / a).val
  rwa [zmod_eq_lem_1150, ZMod.natCast_zmod_val, div_mul_cancel₀ t ha] at h

private lemma matrix_linear_mem_of_zmod_lem_12 {K : Subgroup (GL (Fin 2) (ZMod p))} {a : ZMod p} (ha : a ≠ 0)
    (hK : matrixZmodZmodDef a ∈ K) (t : ZMod p) : matrixZmodZmodDef t ∈ K := by
  have h := K.pow_mem hK (t / a).val
  rwa [zmod_eq_lem_1124, ZMod.natCast_zmod_val, div_mul_cancel₀ t ha] at h

private lemma matrix_linear_eq_of_matrix_det_lem_136 {A : Matrix (Fin 2) (Fin 2) (ZMod p)} (hA : A.det = 1)
    (hc : A 1 0 ≠ 0) :
    A = !![1, (A 0 0 - 1) / A 1 0; 0, 1] * !![1, 0; A 1 0, 1] *
      !![1, (A 1 1 - 1) / A 1 0; 0, 1] := by
  rw [det_fin_two] at hA
  have hb : A 0 1 = (A 0 0 * A 1 1 - 1) / A 1 0 := by
    field_simp
    linear_combination -hA
  rw [mul_fin_two, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hb] <;> field_simp <;> ring

private lemma matrix_linear_mem_of_det_zmod_lem {K : Subgroup (GL (Fin 2) (ZMod p))}
    (hU : ∀ t, zmodZmodDef_28 t ∈ K) (hL : ∀ t, matrixZmodZmodDef t ∈ K) (s : GL (Fin 2) (ZMod p))
    (hs : GeneralLinearGroup.det s = 1) : s ∈ K := by
  have key (s : GL (Fin 2) (ZMod p)) (hs : (s : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1)
      (hc : (s : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 ≠ 0) : s ∈ K := by
    set A := (s : Matrix (Fin 2) (Fin 2) (ZMod p))
    have hfac : s = zmodZmodDef_28 ((A 0 0 - 1) / A 1 0) * matrixZmodZmodDef (A 1 0) *
        zmodZmodDef_28 ((A 1 1 - 1) / A 1 0) :=
      Units.ext (matrix_linear_eq_of_matrix_det_lem_136 hs hc)
    rw [hfac]
    exact K.mul_mem (K.mul_mem (hU _) (hL _)) (hU _)
  have hs' : (s : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := by
    simpa using congrArg Units.val hs
  by_cases hc : (s : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0
  · have diff_det_eq_of_matrix_lem_6 := hs'
    rw [det_fin_two, hc, mul_zero, sub_zero] at diff_det_eq_of_matrix_lem_6
    have h1 : ((matrixZmodZmodDef 1 * s : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0
        ≠ 0 := by
      rw [Units.val_mul, matrix_zmod_eq_lem_10, mul_apply, Fin.sum_univ_two, hc]
      simpa using left_ne_zero_of_mul_eq_one diff_det_eq_of_matrix_lem_6
    have h2 := key _ (by rw [Units.val_mul, det_mul, hs', matrix_zmod_eq_lem_10, det_fin_two_of]; ring)
      h1
    simpa using K.mul_mem (K.inv_mem (hL 1)) h2
  · exact key s hs' hc

private lemma det_eq_of_matrix_zmod_lem_4 (N : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    N * N = N.trace • N - N.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, trace_fin_two, det_fin_two] <;> ring

private lemma matrix_linear_eq_zero_of_matrix_zmod_lem {N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hN : N ^ p = 0) :
    N * N = 0 := by
  have hp := (Fact.out : p.Prime)
  have diff_det_eq_of_matrix_lem_6 : N.det = 0 := by
    have h := congrArg det hN
    rw [det_pow, det_zero] at h
    exact eq_zero_of_pow_eq_zero h
  have hsq := det_eq_of_matrix_zmod_lem_4 N
  rw [diff_det_eq_of_matrix_lem_6, zero_smul, sub_zero] at hsq
  have deriv_coeff_nat_deg_le_lem_6 (k : ℕ) : N ^ (k + 1) = N.trace ^ k • N := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, smul_mul_assoc, hsq, smul_smul, pow_succ]
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_le).symm⟩
  have hk' := deriv_coeff_nat_deg_le_lem_6 k
  rw [← hk, hN, eq_comm, smul_eq_zero] at hk'
  rcases hk' with h | h
  · rw [hsq, eq_zero_of_pow_eq_zero h, zero_smul]
  · rw [h, zero_mul]

private lemma zmod_eq_of_matrix_lem_22 {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hMp : M ^ p = 1)
    (hM1 : M ≠ 1) :
    ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ M *ᵥ v = v ∧ (∀ x, ∃ c : ZMod p, M *ᵥ x = x + c • v) ∧
      ∀ x, M *ᵥ x = x → ∃ c : ZMod p, c • v = x := by
  set N := M - 1 with hN
  have hMN (x : Fin 2 → ZMod p) : M *ᵥ x = x + N *ᵥ x := by simp [hN, sub_mulVec]
  have h_lt_hyp_628 : N ^ p = 0 := by
    have h := add_pow_char_of_commute p (Commute.one_left N)
    rwa [hN, add_sub_cancel, hMp, one_pow, left_eq_add] at h
  have hNN := matrix_linear_eq_zero_of_matrix_zmod_lem h_lt_hyp_628
  obtain ⟨x, hx⟩ : ∃ x, N *ᵥ x ≠ 0 := by
    by_contra! h
    exact sub_ne_zero.mpr hM1 <| toLin'.injective <| LinearMap.ext fun x => by
      rw [toLin'_apply, h x, map_zero, LinearMap.zero_apply]
  set v := N *ᵥ x
  have hle : LinearMap.range (toLin' N) ≤ LinearMap.ker (toLin' N) := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, toLin'_apply, toLin'_apply, mulVec_mulVec, hNN, zero_mulVec]
  have core_arithmetic_eq_lem_15176 : Submodule.span (ZMod p) {v} ≤ LinearMap.range (toLin' N) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨x, toLin'_apply N x⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker (toLin' N)
  have h1 := Submodule.finrank_mono core_arithmetic_eq_lem_15176
  have h2 := Submodule.finrank_mono hle
  rw [finrank_span_singleton hx] at h1
  rw [finrank_fin_fun] at hrank
  have det_exists_lem_30 : Submodule.span (ZMod p) {v} = LinearMap.ker (toLin' N) :=
    Submodule.eq_of_le_of_finrank_eq (core_arithmetic_eq_lem_15176.trans hle) (by rw [finrank_span_singleton hx]; omega)
  have hmem (y : Fin 2 → ZMod p) (hy : N *ᵥ y = 0) : ∃ c : ZMod p, c • v = y := by
    rw [← Submodule.mem_span_singleton, det_exists_lem_30, LinearMap.mem_ker, toLin'_apply]
    exact hy
  refine ⟨v, hx, ?_, fun y => ?_, fun y hy => hmem y ?_⟩
  · rw [hMN, show N *ᵥ v = 0 by rw [mulVec_mulVec, hNN, zero_mulVec], add_zero]
  · obtain ⟨c, hc⟩ := hmem (N *ᵥ y) (by rw [mulVec_mulVec, hNN, zero_mulVec])
    exact ⟨c, by rw [hMN, hc]⟩
  · rwa [hMN, add_eq_left] at hy

private def matrixDef_618 (v w : Fin 2 → ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![v 0, w 0; v 1, w 1]

private lemma matrix_linear_eq_of_zmod_lem_190 (v w u : Fin 2 → ZMod p) :
    matrixDef_618 v w *ᵥ u = u 0 • v + u 1 • w := by
  ext i
  fin_cases i <;> simp [matrixDef_618, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma det_ne_zero_of_zmod_lem_4 {v w : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0)
    (hw : ∀ c : ZMod p, w ≠ c • v) : (matrixDef_618 v w).det ≠ 0 := by
  intro h
  obtain ⟨u, hu0, hu⟩ := exists_mulVec_eq_zero_iff.mpr h
  rw [matrix_linear_eq_of_zmod_lem_190] at hu
  have hu1 : u 1 ≠ 0 := by
    intro h1
    rw [h1, zero_smul, add_zero, smul_eq_zero] at hu
    exact hu0 (funext fun i => by fin_cases i <;> simp [hu.resolve_right core_arithmetic_eq_lem_15176, h1])
  refine hw (-(u 0 / u 1)) (funext fun i => ?_)
  have hi := congrFun hu i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
  field_simp
  linear_combination hi

private lemma matrix_linear_eq_of_matrix_zmod_lem_24 {A B : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ u, A *ᵥ u = B *ᵥ u) : A = B :=
  toLin'.injective (LinearMap.ext fun u => by simpa using h u)

theorem zmod_mem_of_matrix_card_lem (G : Subgroup (GL (Fin 2) (ZMod p))) (hdvd : p ∣ Nat.card G) :
    (∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ ∀ g ∈ G, ∃ c : ZMod p,
      (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = c • v) ∨
    ∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ G := by
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hg1 : g ≠ 1 := by
    rintro rfl
    exact (Fact.out : p.Prime).one_lt.ne (by rw [← hg, orderOf_one])
  set M : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    ((g : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) with hM
  have hgp := pow_orderOf_eq_one g
  rw [hg] at hgp
  have hMp : M ^ p = 1 := by
    rw [hM, ← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow, hgp]
    rfl
  have hM1 : M ≠ 1 := fun h => hg1 (Subtype.ext (Units.ext h))
  obtain ⟨v, abs_sum_le_lem_246, h_step_hyp_61964, matrix_linear_mem_of_ideal_lem_42, hfix⟩ := zmod_eq_of_matrix_lem_22 hMp hM1
  by_cases core_arithmetic_eq_lem_7230 : ∀ h ∈ G, ∃ c : ZMod p, (h : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = c • v
  · exact Or.inl ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_7230⟩
  refine Or.inr ?_
  push Not at core_arithmetic_eq_lem_7230
  obtain ⟨h, hG, hw⟩ := core_arithmetic_eq_lem_7230
  set H : Matrix (Fin 2) (Fin 2) (ZMod p) := (h : Matrix (Fin 2) (Fin 2) (ZMod p))
  set H' : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    ((h⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p))
  have h_step_hyp_20984 : H * H' = 1 := Units.mul_inv h
  have h_step_hyp_60450 : H' * H = 1 := Units.inv_mul h
  set w := H *ᵥ v
  obtain ⟨a, ha⟩ := matrix_linear_mem_of_ideal_lem_42 w
  have ha0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hfix w (by rw [ha, zero_smul, add_zero])
    exact hw c hc.symm
  obtain ⟨b, hb⟩ := matrix_linear_mem_of_ideal_lem_42 (H' *ᵥ v)
  have h_step_hyp_55882 : H *ᵥ (H' *ᵥ v) = v := by rw [mulVec_mulVec, h_step_hyp_20984, one_mulVec]
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hfix _ (by rw [hb, zero_smul, add_zero])
    have hvw : v = c • w := by rw [← h_step_hyp_55882, ← hc, mulVec_smul]
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact abs_sum_le_lem_246 (by simpa using hvw)
    exact hw c⁻¹ (by rw [hvw, smul_smul, inv_mul_cancel₀ hc0, one_smul])
  have h_step_hyp_14550 : (H * M * H') *ᵥ v = v + b • w := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hb, mulVec_add, h_step_hyp_55882, mulVec_smul]
  have h_step_hyp_23140 : H' *ᵥ w = v := by rw [show w = H *ᵥ v from rfl, mulVec_mulVec, h_step_hyp_60450, one_mulVec]
  have h_step_hyp_58246 : (H * M * H') *ᵥ w = w := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, h_step_hyp_23140, h_step_hyp_61964]
  have hQ := det_ne_zero_of_zmod_lem_4 abs_sum_le_lem_246 hw
  set Q := GeneralLinearGroup.mkOfDetNeZero _ hQ
  set K := G.comap (MulAut.conj Q).toMonoidHom
  have hconj {s k : GL (Fin 2) (ZMod p)} (hk : k ∈ G)
      (hs : matrixDef_618 v w * s = k * matrixDef_618 v w) : s ∈ K := by
    have hQs : Q * s = k * Q := Units.ext hs
    simpa [K, hQs] using hk
  have hU : zmodZmodDef_28 a ∈ K := hconj g.2 <| matrix_linear_eq_of_matrix_zmod_lem_24 fun u => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_eq_of_zmod_lem_190, matrix_linear_eq_of_zmod_lem_190, mulVec_add,
      mulVec_smul, mulVec_smul, h_step_hyp_61964, ha]
    simp [matrix_zmod_eq_lem_56, mulVec, dotProduct, Fin.sum_univ_two]
    module
  have hL : matrixZmodZmodDef b ∈ K := hconj (G.mul_mem (G.mul_mem hG g.2) (G.inv_mem hG)) <|
    matrix_linear_eq_of_matrix_zmod_lem_24 fun u => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_eq_of_zmod_lem_190, matrix_linear_eq_of_zmod_lem_190,
        show ((h * g * h⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = H * M * H'
          from rfl, mulVec_add, mulVec_smul, mulVec_smul, h_step_hyp_14550, h_step_hyp_58246]
      simp [matrix_zmod_eq_lem_10, mulVec, dotProduct, Fin.sum_univ_two]
      module
  intro s
  have hs := matrix_linear_mem_of_det_zmod_lem (matrix_linear_mem_of_zmod_lem_16 ha0 hU) (matrix_linear_mem_of_zmod_lem_12 polynomial_rings_eq_lem_496 hL)
    (Q⁻¹ * s * Q)
    (by rw [map_mul, map_mul, map_inv, SpecialLinearGroup.coeToGL_det, mul_one, inv_mul_cancel])
  simpa [K, mul_assoc] using hs

end Corollaries
