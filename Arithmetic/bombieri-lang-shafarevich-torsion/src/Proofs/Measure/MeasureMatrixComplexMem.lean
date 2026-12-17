import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.MvPolynomial.MvpolyMatrixSubmodule2
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq5
import Proofs.Matrix.MatrixMod15
import Proofs.Matrix.MatrixComplexDist

set_option linter.unusedSectionVars false
open Module Matrix AuxNs2092.K aux_sym_1701 AuxNs1944
noncomputable section
namespace aux_sym_4240.K.aux_sym_2504

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem aux_mem_lem_2750 {m : ℕ} (b : aux_sym_6119 (Fin g) m) : m • aux_sym_9366 b ∈ AuxStruct291 (Fin g) := by
  rcases eq_or_ne m 0 with rfl | h
  · rw [zero_smul]; exact zero_mem _
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h
  refine aux_iff_lem_1005.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i <;> simp [auxDef_6564, aux_sym_9366] <;> field_simp

theorem aux_mem_lem_75 {m k : ℕ} (d : m ∣ k) {a : aux_sym_9092 (Fin g)} (h : m • a ∈ AuxStruct291 _) : k • a ∈ AuxStruct291 _ := by
  obtain ⟨c, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem h _

theorem norm_eq_lem_18 (s : aux_sym_4990 Ω) (x : V (Fin g)) (l) : ‖aux_sym_4578 Ω (x + aux_sym_5846 l)‖ = ‖aux_sym_4578 Ω x‖ := by
  rw [aux_eq_lem_395 s, norm_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_sub, norm_eq_lem_80, one_mul]

theorem aux_ne_zero_lem_452 (d : 2 ∣ r) (z : r ≠ 0) (s : aux_sym_4990 Ω) : aux_sym_3755 (aux_sym_8261 r Ω · ≠ 0) := by
  intro b
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (s.aux_ne_zero_lem_1108 even_two two_ne_zero ((2 : ℝ)⁻¹ • aux_sym_152 (aux_sym_9366 b)))
  have h1 : aux_sym_4578 Ω (aux_sym_152 (aux_sym_9366 b + aux_sym_9366 c)) ≠ 0 := by
    simp only [AuxNs2092.K.aux_sym_317, aux_sym_79, Pi.zero_apply, Nat.cast_ofNat] at hc
    rw [smul_inv_smul₀ two_ne_zero] at hc
    rw [aux_eq_lem_15161, aux_eq_lem_1528 c]
    exact right_ne_zero_of_mul hc
  obtain ⟨i, l, e⟩ := aux_eq_lem_5893 z (b := aux_sym_9366 b + aux_sym_9366 c) (by
    rw [smul_add]; exact add_mem (aux_mem_lem_2750 b) (aux_mem_lem_75 d (aux_mem_lem_2750 c)))
  refine ⟨i, ?_, ?_⟩
  · rw [show aux_sym_9366 i - aux_sym_9366 b = aux_sym_9366 c - auxDef_6564 l by rw [sub_eq_sub_iff_add_eq_add, ← e, add_comm], smul_sub]
    exact sub_mem (aux_mem_lem_75 (by norm_num) (aux_mem_lem_2750 c)) (nsmul_mem (aux_iff_lem_1005.2 ⟨l, rfl⟩) _)
  · rw [e, aux_eq_lem_15161, aux_eq_lem_16112, ← norm_ne_zero_iff, norm_eq_lem_18 s, norm_ne_zero_iff] at h1
    exact h1

theorem aux_le_lem_4751 (z : r ≠ 0) (s : aux_sym_4990 Ω) {a : aux_sym_9092 (Fin g)} (h : r • a ∈ AuxStruct291 _) : ‖aux_sym_4578 Ω (aux_sym_152 a)‖ ≤ ‖aux_sym_8261 r Ω‖ := by
  obtain ⟨i, l, rfl⟩ := aux_eq_lem_5893 z h
  rw [aux_eq_lem_15161, aux_eq_lem_16112, norm_eq_lem_18 s]
  exact norm_le_pi_norm (aux_sym_8261 r Ω) i

theorem norm_le_lem_47 (s : aux_sym_4990 Ω) : ∃ x, 1 ≤ ‖aux_sym_4578 Ω x‖ ∧ ∀ y, ‖aux_sym_4578 Ω y‖ ≤ ‖aux_sym_4578 Ω x‖ := by
  obtain ⟨K, aux_sym_5336, aux_sym_5555⟩ := compact_eq_lem_3 (n := Fin g)
  obtain ⟨x, -, hx⟩ := aux_sym_5336.exists_isMaxOn ((aux_sym_5555 0).imp fun _ h => h.1)
    s.aux_sym_5811.continuous_lem_6.norm.continuousOn
  have all : ∀ y, ‖aux_sym_4578 Ω y‖ ≤ ‖aux_sym_4578 Ω x‖ := fun y => by
    obtain ⟨u, hu, l, rfl⟩ := aux_sym_5555 y
    rw [norm_eq_lem_18 s]
    exact hx hu
  refine ⟨x, ?_, all⟩
  have h := AuxNs824.aux_eq_lem_16211 s 0
  have z : AuxNs824.aux_decl_329 (0 : Fin g → ℤ) = 0 := funext fun i => by simp [AuxNs824.aux_decl_329]
  simp only [AuxNs824.co, AuxNs824.aux_eq_zero_lem_647, z, zero_dotProduct, mul_zero, add_zero, neg_zero, aux_eq_lem_5886,
    one_mul] at h
  have := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
    (s := AuxNs824.aux_sym_8728 (0 : Fin g → ℝ)) (f := fun y => aux_sym_4578 Ω (0, y)) (C := ‖aux_sym_4578 Ω x‖)
    (by rw [AuxNs824.aux_sym_10069]; simp) fun y _ => all _
  rw [h] at this
  simpa [MeasureTheory.measureReal_def, AuxNs824.aux_sym_10069] using this

theorem low (d : 2 ∣ r) (z : r ≠ 0) (s : aux_sym_4990 Ω) : 1 ≤ 2 ^ g * ‖aux_sym_8261 r Ω‖ := by
  obtain ⟨x, x1, hx⟩ := norm_le_lem_47 s
  obtain ⟨c, hc⟩ := (aux_lem_20576 s two_ne_zero).aux_sym_9317
  have aux_sym_3759 := norm_nonneg (aux_sym_8261 r Ω)
  set N := ‖aux_sym_8261 r Ω‖ with hN
  set S := ‖aux_sym_4578 Ω x‖
  have key : ∀ a : aux_sym_9092 (Fin g), 2 ^ g * ‖aux_sym_4578 Ω (aux_sym_152 a)‖ ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S)) := fun a => by
    have h := congrArg norm (hc ![0, (2 : ℚ) • a, 0, 0])
    have e : ((2 : ℕ) : ℚ)⁻¹ • ∑ j : Fin (2 * 2), ![0, (2 : ℚ) • a, 0, 0] j = a := by
      simp [Fin.sum_univ_four, smul_smul]
    have ev := (aux_lem_20576 s two_ne_zero).even a
    rw [e, Fin.prod_univ_four] at h
    simp only [Matrix.cons_val, zero_sub, two_smul, add_sub_cancel_right, ev, norm_mul, norm_pow,
      Fintype.card_fin, Nat.cast_ofNat, Complex.norm_ofNat] at h
    refine (le_of_eq (by rw [← h]; ring)).trans ((norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (N ^ 3 * S) fun b _ => ?_).trans (le_of_eq ?_)))
    · have t := aux_le_lem_4751 z s (aux_mem_lem_75 d (aux_mem_lem_2750 b))
      rw [norm_mul, ← Complex.ofReal_ratCast, norm_eq_lem_80, one_mul, Fin.prod_univ_four]
      simp only [Matrix.cons_val, zero_add, norm_mul]
      have := hx (aux_sym_152 (a + a + aux_sym_9366 b))
      calc _ ≤ N * S * N * N := by gcongr
        _ = _ := by ring
    · simp [mul_assoc]
  have cl : IsClosed {y : V (Fin g) | 2 ^ g * ‖aux_sym_4578 Ω y‖ ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S))} :=
    isClosed_le (continuous_const.mul (s.aux_sym_5811.continuous_lem_6.norm.pow 4)) continuous_const
  have h1 : 2 ^ g * S ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S)) :=
    (cl.closure_subset_iff.2 (by rintro _ ⟨a, -, rfl⟩; exact key a)) (aux_sym_2702 le_rfl x)
  have h2 := le_of_mul_le_mul_left h1 (by positivity)
  rw [← mul_assoc, pow_succ] at h2
  have h3 := (one_le_pow₀ x1).trans (le_of_mul_le_mul_right h2 (by positivity))
  have p : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ one_le_two
  by_contra! H
  have : N ≤ 1 := by nlinarith
  have : N ^ 3 ≤ N := pow_le_of_le_one aux_sym_3759 this (by norm_num)
  nlinarith

end aux_sym_4240.K.aux_sym_2504

end
