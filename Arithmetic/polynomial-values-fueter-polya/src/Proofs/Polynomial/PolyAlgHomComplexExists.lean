module

public import Proofs.Complex.ComplexFinsetIff
public import Proofs.PowerSeries.PowerSeriesComplexAnalytic
public import Proofs.Complex.AlgHomComplex7
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.Minpoly

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace aux_sym_3002

theorem complex_exists_lem_15 {m : ℕ} {x : ℕ × ℕ × ℕ}
    (hx : x ∈ aux_sym_6642 m) :
    ∃ c : ℕ → integralClosure ℤ ℂ,
      AuxNs5314 m (m ^ 2) c fun τ ↦ aux_sym_7873 (aux_sym_5569 x τ) := by
  obtain ⟨a, b, d⟩ := x
  obtain ⟨aux_sym_5150, hm, -⟩ := aux_iff_lem_551.1 hx
  have hd : 0 < d := Nat.pos_of_ne_zero fun h ↦ hm (by simp [← aux_sym_5150, h])
  have ha : 0 < a := Nat.pos_of_ne_zero fun h ↦ hm (by simp [← aux_sym_5150, h])
  have ham : a ≤ m := aux_sym_5150 ▸ Nat.le_mul_of_pos_right a hd
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_left ham 2)
  obtain ⟨c, -, -, hc⟩ := complex_eq_lem_59
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d) with h_step_35449
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
  let z : integralClosure ℤ ℂ := ⟨ζ, hζ.isIntegral hd⟩
  let g : ℕ → ℕ := fun n ↦ a ^ 2 * n + r
  have hg : g.Injective := fun n k h ↦
    Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_right_cancel h)
  refine ⟨Function.extend g (fun n ↦ algebraMap ℤ _ (c n) * z ^ (b * (d - 1) + b * n)) 0,
    fun τ ↦ ?_⟩
  set T := Function.Periodic.qParam (m : ℝ) (τ : ℂ) with hT
  have hQ : Function.Periodic.qParam 1 (aux_sym_5569 (a, b, d) τ : ℂ) = ζ ^ b * T ^ (a ^ 2) := by
    have aux_sym_2239 : (m : ℂ) = a * d := by exact_mod_cast aux_sym_5150.symm
    have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [complex_eq_lem_47 hx, h_step_35449, hT]
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    rw [aux_sym_2239]
    field_simp
    ring
  have h_step_30632 : ζ ^ (b * (d - 1)) * ζ ^ b = 1 := by
    rw [← pow_add, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hd, pow_mul',
      hζ.pow_eq_one, one_pow]
  have hsum := (hc (aux_sym_5569 (a, b, d) τ)).mul_left (ζ ^ (b * (d - 1)) * T ^ r)
  rw [← hg.hasSum_iff fun k hk ↦ by rw [Function.extend_apply' _ _ _ hk]; simp]
  convert hsum using 1
  · funext n
    simp only [Function.comp_apply, hg.extend_apply, hQ, g, z]
    simp [pow_add, pow_mul, mul_pow]
    ring
  · rw [hQ, hr, pow_add]
    linear_combination -(T ^ (a ^ 2) * T ^ r * aux_sym_7873 (aux_sym_5569 (a, b, d) τ)) * h_step_30632

end aux_sym_3002
