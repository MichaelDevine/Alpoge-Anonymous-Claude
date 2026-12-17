import Proofs.MvPolynomial.MvpolyMatrixComplex15
import Proofs.MvPolynomial.MvpolyMatrixComplex16

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs1032
open MvPolynomial Complex AuxNs6372

variable {g M : ℕ}

private def auxDef_253 (N : ℕ) (l : Fin g → ℤ) (b : Fin g → Fin N) : ℂ :=
  exp (2 * Real.pi * I * (∑ j, (l j : ℂ) * ((b j : ℕ) : ℂ)) / N)

private theorem complex_exp_lem_23 {N : ℕ} (hN : N ≠ 0) (l : ℤ) :
    ∑ b : Fin N, exp (2 * Real.pi * I * ((l : ℂ) * ((b : ℕ) : ℂ)) / N) =
      if (N : ℤ) ∣ l then (N : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp N hN
  set ζ := exp (2 * Real.pi * I / N) with h_step_2941
  have h1 : ∀ b : ℕ, exp (2 * Real.pi * I * ((l : ℂ) * b) / N) = (ζ ^ l) ^ b := fun b => by
    rw [h_step_2941, ← exp_int_mul, ← exp_nat_mul]; congr 1; ring
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range fun b => (ζ ^ l) ^ b]
  split_ifs with h
  · simp [(hζ.zpow_eq_one_iff_dvd l).2 h]
  · have h2 : (ζ ^ l) ^ N = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one,
        _root_.one_zpow]
    rw [geom_sum_eq (mt (hζ.zpow_eq_one_iff_dvd l).1 h), h2, sub_self, zero_div]

private theorem complex_sum_eq_lem_70 {N : ℕ} (hN : N ≠ 0) (l : Fin g → ℤ) :
    ∑ b, auxDef_253 N l b = if ∀ j, (N : ℤ) ∣ l j then (N : ℂ) ^ g else 0 := by
  have h : ∀ b : Fin g → Fin N, auxDef_253 N l b =
      ∏ j, exp (2 * Real.pi * I * ((l j : ℂ) * ((b j : ℕ) : ℂ)) / N) := fun b => by
    rw [auxDef_253, ← Complex.exp_sum, Finset.mul_sum, Finset.sum_div]
  simp only [h]
  rw [← Fintype.prod_sum fun j (b : Fin N) => exp (2 * Real.pi * I * ((l j : ℂ) * ((b : ℕ) : ℂ)) / N)]
  simp only [complex_exp_lem_23 hN]
  split_ifs with h'
  · simp [h']
  · obtain ⟨j, hj⟩ := not_forall.1 h'
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

private def aux_decl_96 (M : ℕ) (a b : Fin g → Fin M) : ℂ :=
  exp (-(2 * Real.pi * I * ∑ j, ((a j : ℕ) : ℂ) / M * (((b j : ℕ) : ℂ) / M)))

private theorem complex_of_matrix_lem_38 (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) (a b : Fin g → Fin M) :
    aux_decl_96 M a b * aux_sym_8395 τ (fun j => ((b j : ℕ) : ℂ) / M) (fun j => n j + ((a j : ℕ) : ℝ) / M) =
      aux_sym_8395 τ 0 (fun j => n j + ((a j : ℕ) : ℝ) / M) * auxDef_253 M n b := by
  have hs : (fun j => (((n j : ℝ) + ((a j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ (fun j => ((b j : ℕ) : ℂ) / M) =
      ∑ j, ((a j : ℕ) : ℂ) / M * (((b j : ℕ) : ℂ) / M) + (∑ j, (n j : ℂ) * ((b j : ℕ) : ℂ)) / M := by
    simp only [dotProduct]
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp only [aux_decl_96, auxDef_253, aux_sym_8395, dotProduct_zero, mul_zero, add_zero, ← exp_add]
  congr 1
  rw [hs]
  ring

private def auxDef_713 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) (a a' : Fin g → Fin M)
    (n : (Fin g → ℤ) × (Fin g → ℤ)) : ℂ :=
  mvpolyComplexEvalDef_4 P (fun j => n.1 j + ((a j : ℕ) : ℝ) / M) (fun j => n.2 j + ((a' j : ℕ) : ℝ) / M) *
    aux_sym_8395 τ 0 (fun j => n.1 j + ((a j : ℕ) : ℝ) / M) * aux_sym_8395 τ 0 (fun j => n.2 j + ((a' j : ℕ) : ℝ) / M)

private theorem of_mvpoly_matrix_lem_24 (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ)
    (a a' b b' : Fin g → Fin M) (n : (Fin g → ℤ) × (Fin g → ℤ)) :
    aux_decl_96 M a b * aux_decl_96 M a' b' * mvpolyMatrixComplexDef_4 τ ((a, b), (a', b')) P n =
      auxDef_713 M τ P a a' n * (auxDef_253 M n.1 b * auxDef_253 M n.2 b') := by
  have h1 := complex_of_matrix_lem_38 τ n.1 a b
  have h2 := complex_of_matrix_lem_38 τ n.2 a' b'
  simp only [mvpolyMatrixComplexDef_4, auxDef_713, mvpolyComplexEvalDef_4]
  rw [show ∀ w w' F t t' : ℂ, w * w' * (F * t * t') = F * (w * t) * (w' * t') from
    fun _ _ _ _ _ => by ring, h1, h2]
  ring

theorem aux_lem_24286 : mvpolyMatrixComplexDef_40 := by
  intro g M τ P hM hτ hP a a'
  have aux_sym_7333 : M ≠ 0 := hM.ne'
  have hS : ∀ b b' : Fin g → Fin M,
      Summable fun n => aux_decl_96 M a b * aux_decl_96 M a' b' * mvpolyMatrixComplexDef_4 τ ((a, b), (a', b')) P n :=
    fun b b' => (of_mvpoly_matrix_lem_11 hτ _ P).mul_left _
  have h0 : ∑' n, ∑ b, ∑ b', aux_decl_96 M a b * aux_decl_96 M a' b' * mvpolyMatrixComplexDef_4 τ ((a, b), (a', b')) P n = 0 := by
    rw [Summable.tsum_finsetSum fun b _ => summable_sum fun b' _ => hS b b']
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Summable.tsum_finsetSum fun b' _ => hS b b']
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [tsum_mul_left, ← sum_eq_of_mvpoly_matrix_lem_4, hP, mul_zero]
  set F : (Fin g → ℤ) × (Fin g → ℤ) → ℂ := fun n => auxDef_713 M τ P a a' n *
    ((if ∀ j, (M : ℤ) ∣ n.1 j then (M : ℂ) ^ g else 0) * (if ∀ j, (M : ℤ) ∣ n.2 j then (M : ℂ) ^ g else 0))
    with hF
  have h1 : ∀ n, ∑ b, ∑ b', aux_decl_96 M a b * aux_decl_96 M a' b' * mvpolyMatrixComplexDef_4 τ ((a, b), (a', b')) P n = F n :=
    fun n => by
      simp only [of_mvpoly_matrix_lem_24, hF]
      rw [← complex_sum_eq_lem_70 aux_sym_7333 n.1, ← complex_sum_eq_lem_70 aux_sym_7333 n.2, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
  let i : (Fin g → ℤ) × (Fin g → ℤ) → (Fin g → ℤ) × (Fin g → ℤ) :=
    fun k => (fun j => (M : ℤ) * k.1 j, fun j => (M : ℤ) * k.2 j)
  have hi : Function.Injective i := fun k k' h => by
    have aux_sym_5944 : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.2 aux_sym_7333
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    exact Prod.ext (funext fun j => mul_left_cancel₀ aux_sym_5944 (congrFun e1 j))
      (funext fun j => mul_left_cancel₀ aux_sym_5944 (congrFun e2 j))
  have hsupp : Function.support F ⊆ Set.range i := by
    intro n hn
    have hn' := Function.mem_support.1 hn
    have d1 : ∀ j, (M : ℤ) ∣ n.1 j := by
      by_contra h
      exact hn' (by simp only [hF, if_neg h, zero_mul, mul_zero])
    have d2 : ∀ j, (M : ℤ) ∣ n.2 j := by
      by_contra h
      exact hn' (by simp only [hF, if_neg h, mul_zero])
    choose k hk using d1
    choose k' hk' using d2
    exact ⟨(k, k'), Prod.ext (funext fun j => (hk j).symm) (funext fun j => (hk' j).symm)⟩
  have hu : ∀ (k : Fin g → ℤ) (c : Fin g → Fin M),
      (fun j => ((((M : ℤ) * k j : ℤ) : ℝ) + ((c j : ℕ) : ℝ) / M)) = fun j => ((c j : ℕ) : ℝ) / M + M * k j :=
    fun k c => funext fun j => by push_cast; ring
  have h2 : ∀ k, F (i k) = matrixComplexDef_15 M τ (mvpolyComplexEvalDef_4 P) (fun j => ((a j : ℕ) : ℝ) / M)
      (fun j => ((a' j : ℕ) : ℝ) / M) k * ((M : ℂ) ^ g * (M : ℂ) ^ g) := fun k => by
    have p1 : ∀ j, (M : ℤ) ∣ (i k).1 j := fun j => dvd_mul_right _ _
    have p2 : ∀ j, (M : ℤ) ∣ (i k).2 j := fun j => dvd_mul_right _ _
    simp only [hF, if_pos p1, if_pos p2]
    simp only [i, auxDef_713, matrixComplexDef_15, hu k.1 a, hu k.2 a']
  have key : sumDef_153 M τ (mvpolyComplexEvalDef_4 P) (fun j => ((a j : ℕ) : ℝ) / M) (fun j => ((a' j : ℕ) : ℝ) / M) *
      ((M : ℂ) ^ g * (M : ℂ) ^ g) = 0 := by
    rw [sumDef_153, ← tsum_mul_right, ← tsum_congr h2, hi.tsum_eq hsupp, ← tsum_congr h1, h0]
  have hC : (M : ℂ) ^ g * (M : ℂ) ^ g ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 aux_sym_7333)) (pow_ne_zero _ (Nat.cast_ne_zero.2 aux_sym_7333))
  exact (mul_eq_zero.1 key).resolve_right hC

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs1032
