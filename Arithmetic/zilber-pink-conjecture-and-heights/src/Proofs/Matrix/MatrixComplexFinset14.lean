import Proofs.MvPolynomial.MvpolyPolyMatrix5
import Proofs.Matrix.MatrixComplexFinset2

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_10572
open Matrix Complex aux_sym_9078.aux_sym_6091 aux_sym_9078.AuxNs6879

theorem sum_lem_94 {g h : ℕ} (h0 : 0 < h) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (a b c d y : AuxStruct24 g)
    (e : a + b + c + d + (2 : ℤ) • y = 0) : 2 ^ g * (aux_sym_3191 h τ a * aux_sym_3191 h τ b * aux_sym_3191 h τ c * aux_sym_3191 h τ d) =
    ∑ m : aux_sym_6975 g → Fin 2, aux_sym_10798 h (4 * h ^ 2 * 0 + 2 * h * aux_sym_251 y (aux_sym_106 m)) * (aux_sym_3191 h τ (a + y + (h : ℤ) • aux_sym_106 m) *
      aux_sym_3191 h τ (b + y + (h : ℤ) • aux_sym_106 m) * aux_sym_3191 h τ (c + y + (h : ℤ) • aux_sym_106 m) * aux_sym_3191 h τ (d + y + (h : ℤ) • aux_sym_106 m)) := by
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have u : ∀ a, aux_sym_3191 h τ a = auxDef_12410 τ ((2 * h : ℂ)⁻¹ • aux_sym_7755 a) := fun a => (aux_eq_lem_7650 τ a _).trans (by push_cast; rfl)
  have v : ∀ a m : AuxStruct24 g, (2 * h : ℂ)⁻¹ • aux_sym_7755 (a + (h : ℤ) • m) = (2 * h : ℂ)⁻¹ • aux_sym_7755 a + (2 : ℂ)⁻¹ • aux_sym_7755 m := fun a m => by
    rw [map_add, complex_eq_lem_731, smul_add, smul_smul]; congr 2; push_cast; field_simp
  · simp only [u, v]
    simp only [map_add, smul_add]
    rw [aux_sym_4782 hτ (y := (2 * h : ℂ)⁻¹ • aux_sym_7755 y) (by
      simp only [← smul_add, ← map_add]; rw [add_assoc _ y, ← two_smul ℤ y, e, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
    rw [aux_eq_lem_3684, aux_eq_lem_1337, aux_sym_10798]; congr 1; push_cast; field_simp; ring

theorem aux_eq_lem_9779 {h : ℕ} (h0 : 0 < h) (n : ℤ) : ∃ k : ℕ, aux_sym_10798 h n = aux_sym_9820 (2 * h) ^ k := by
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n (show (8 * h ^ 2 : ℤ) ≠ 0 by positivity))
  refine ⟨k, ?_⟩
  rw [← Int.emod_add_mul_ediv n (8 * h ^ 2), hk, aux_sym_10798, aux_sym_9820, ex, ex, ← exp_nat_mul, exp_eq_exp_iff_exists_int]
  refine ⟨n / (8 * h ^ 2), ?_⟩
  generalize n / (8 * h ^ 2) = q
  push_cast
  field_simp
  ring

end aux_sym_9078.aux_sym_10572

namespace aux_sym_3620.U.AuxNs2474
open aux_sym_9078 aux_sym_9078.aux_sym_6091 aux_sym_9078.aux_sym_10572

theorem aux_sym_8590 : AuxNs2474 := by
  rintro g _ _ h0 ⟨f, rfl⟩ ⟨t, rfl⟩
  have t0 := Nat.pos_of_mul_pos_left h0
  have aux_sym_1305 : 0 < f := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right h0)
  refine ⟨fun c => ⟨fun i => ⟨c i * t, Nat.mul_lt_mul_of_pos_right (c i).2 t0⟩, fun τ => congrArg (aux_sym_5344 τ)
    (funext fun i => by push_cast; field_simp)⟩, ?_⟩
  rw [mul_assoc]
  have h0 := Nat.mul_pos aux_sym_1305 t0
  generalize f * t = h at h0
  intro x
  have p : (0 : ℤ) < 2 * h := by positivity
  have nu : ∀ τ (c : aux_sym_6119 g (2 * h)), aux_sym_9136 (2 * h) τ c = aux_sym_3191 h τ fun i => (c i : ℕ) := fun τ c =>
    congrArg (aux_sym_5344 τ) (funext fun i => by push_cast; rfl)
  have dec : ∀ w : AuxStruct24 g, ∃ (r : aux_sym_6119 g (2 * h)) (n : AuxStruct24 g), w = (fun i => ((r i : ℕ) : ℤ)) + (2 * h : ℤ) • n := fun w =>
    ⟨fun i => ⟨(w i % (2 * h)).toNat, by have := Int.emod_lt_of_pos (w i) p; omega⟩, fun i => w i / (2 * h),
      funext fun i => by simp [Int.emod_nonneg _ p.ne', Int.emod_add_mul_ediv]⟩
  let a : AuxStruct24 g := fun i => (x i : ℕ)
  choose r n e using fun m => dec (a + a + (h : ℤ) • aux_sym_106 m)
  choose k hk using aux_eq_lem_9779 h0
  refine ⟨fun m => k (4 * h ^ 2 * 0 + 2 * h * aux_sym_251 a (aux_sym_106 m)) + k (4 * h ^ 2 * aux_sym_178 (n m) + 2 * h * aux_sym_251 (n m) fun i =>
    (r m i : ℕ)), r, fun m i => ⟨m i * f, Nat.mul_lt_mul_of_pos_right (m i).2 aux_sym_1305⟩, fun τ hτ => ?_⟩
  have S := (aux_lem_19106 g h h0 τ hτ).1
  have := sum_lem_94 h0 hτ a (-a) (-a) (-a) a (by rw [two_smul]; abel)
  rw [S.even] at this
  refine (congrArg _ (by rw [nu]; ring)).trans (this.trans (Finset.sum_congr rfl fun m _ => ?_))
  rw [e, S.aux_sym_5201, neg_add_cancel, zero_add, pow_add, ← hk, ← hk, nu, show aux_sym_3191 h τ ((h : ℤ) • aux_sym_106 m) = aux_sym_9136 (2 * f) τ
    fun i => ⟨m i * f, Nat.mul_lt_mul_of_pos_right (m i).2 aux_sym_1305⟩ from congrArg (aux_sym_5344 τ) (funext fun i => by
      simp only [aux_sym_106, Pi.smul_apply, smul_eq_mul]; push_cast; field_simp)]
  ring

end aux_sym_3620.U.AuxNs2474
