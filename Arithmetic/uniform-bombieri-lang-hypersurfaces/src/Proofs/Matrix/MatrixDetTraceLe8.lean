module

public import Proofs.Matrix.MatrixDetTrace22
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open scoped UpperHalfPlane

namespace AuxNs1262

theorem trace_le_of_matrix_det_lem {p : ℕ} (hp : p.Prime) {l : ℕ}
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = l)
    (hs : ∀ s : ℤ, A ≠ s • 1) {τ : ℍ} (hτ : aux_sym_9908 A τ τ)
    {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_5952 : J.trace = 0) {c : ZMod p} (hc : c ≠ 1)
    (h_step_37372 : A.map ((↑) : ℤ → ZMod p) * J = c • (J * A.map ((↑) : ℤ → ZMod p))) (a : ZMod p) :
    aux_sym_9908 (2 • A - A.trace • 1) τ τ ∧
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) →
        AuxNs1222 (a • 1 + J) ((k : ℤ) • (2 • A - A.trace • 1)) := by
  have hpf : Fact p.Prime := ⟨hp⟩
  have hX : 2 • A - A.trace • 1 =
      !![A 0 0 - A 1 1, 2 * A 0 1; 2 * A 1 0, A 1 1 - A 0 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, two_smul,
        Matrix.add_apply, Matrix.trace_fin_two] <;> simp <;> ring
  rw [hX]
  have h_step_36542 : (!![A 0 0 - A 1 1, 2 * A 0 1; 2 * A 1 0, A 1 1 - A 0 0] :
      Matrix (Fin 2) (Fin 2) ℤ).det = 4 * A.det - A.trace ^ 2 := by
    simp [Matrix.det_fin_two, Matrix.trace_fin_two]
    ring
  have hD : 0 < 4 * A.det - A.trace ^ 2 :=
    sub_pos.mpr (det_trace_ne_zero_of_matrix_lem hs hτ).2
  refine ⟨⟨h_step_36542 ▸ hD, ?_⟩, ?_⟩
  · simp
    linear_combination 2 * hτ.2
  intro k aux_sym_6640 hk
  have hl : 0 < l := by
    have : (0 : ℤ) < l := by nlinarith [sq_nonneg A.trace]
    exact_mod_cast this
  have aux_sym_8910 : (k : ℝ) * (3 * l) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := (le_div_iff₀ (by positivity)).mp hk
  have h_step_24319 : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have h_step_33405 : 81 * k ^ 4 * l ^ 4 ≤ p := by
    have h : ((81 * k ^ 4 * l ^ 4 : ℕ) : ℝ) ≤ p :=
      calc ((81 * k ^ 4 * l ^ 4 : ℕ) : ℝ) = ((k : ℝ) * (3 * l)) ^ 4 := by push_cast; ring
        _ ≤ ((p : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := pow_le_pow_left₀ (by positivity) aux_sym_8910 4
        _ = p := h_step_24319
    exact_mod_cast h
  have aux_sym_6142 : (0 : ℤ) < k := by exact_mod_cast aux_sym_6640
  have hdk : ((k : ℤ) • !![A 0 0 - A 1 1, 2 * A 0 1; 2 * A 1 0, A 1 1 - A 0 0] :
      Matrix (Fin 2) (Fin 2) ℤ).det = (k : ℤ) ^ 2 * (4 * A.det - A.trace ^ 2) := by
    rw [Matrix.det_smul, h_step_36542]
    simp
  have h_step_21006 : 0 < (k : ℤ) ^ 2 * (4 * A.det - A.trace ^ 2) := mul_pos (pow_pos aux_sym_6142 2) hD
  have hsq : ((k : ℤ) ^ 2 * (4 * A.det - A.trace ^ 2)) ^ 2 ≤ p := by
    have h_step_19628 : 4 * A.det - A.trace ^ 2 ≤ 4 * l := by rw [hA]; nlinarith [sq_nonneg A.trace]
    have aux_sym_8433 := pow_le_pow_left₀ hD.le h_step_19628 2
    have aux_sym_2961 : (1 : ℤ) ≤ l := by exact_mod_cast hl
    calc ((k : ℤ) ^ 2 * (4 * A.det - A.trace ^ 2)) ^ 2
        = (k : ℤ) ^ 4 * (4 * A.det - A.trace ^ 2) ^ 2 := by ring
      _ ≤ (k : ℤ) ^ 4 * (4 * l) ^ 2 := mul_le_mul_of_nonneg_left aux_sym_8433 (by positivity)
      _ ≤ 81 * (k : ℤ) ^ 4 * l ^ 4 := by
        nlinarith [mul_nonneg (by positivity : (0 : ℤ) ≤ (k : ℤ) ^ 4 * l ^ 2)
          (by nlinarith : (0 : ℤ) ≤ 81 * l ^ 2 - 16)]
      _ ≤ p := by exact_mod_cast h_step_33405
  refine ⟨?_, hdk ▸ h_step_21006, Or.inl ⟨?_, hdk ▸ hsq⟩⟩
  · intro h0
    have h := RingHom.map_det (Int.castRingHom (ZMod p))
      ((k : ℤ) • !![A 0 0 - A 1 1, 2 * A 0 1; 2 * A 1 0, A 1 1 - A 0 0])
    have hm : (Int.castRingHom (ZMod p)).mapMatrix
        ((k : ℤ) • !![A 0 0 - A 1 1, 2 * A 0 1; 2 * A 1 0, A 1 1 - A 0 0]) = 0 := h0
    rw [hm, Matrix.det_zero, hdk] at h
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h
    have h_step_49394 := Int.le_of_dvd h_step_21006 hdvd
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    nlinarith
  · have h1 : (A.map ((↑) : ℤ → ZMod p) * J).trace = c * (A.map ((↑) : ℤ → ZMod p) * J).trace := by
      conv_lhs => rw [h_step_37372, Matrix.trace_smul, Matrix.trace_mul_comm J]
      rfl
    have hT : (A.map ((↑) : ℤ → ZMod p) * J).trace = 0 := by
      have : (1 - c) * (A.map ((↑) : ℤ → ZMod p) * J).trace = 0 := by linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc.symm)
    rw [Matrix.adjugate_fin_two]
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at hT aux_sym_5952 ⊢
    linear_combination (k : ZMod p) * ((A 0 0 : ZMod p) + A 1 1) * aux_sym_5952 - 2 * (k : ZMod p) * hT

end AuxNs1262
