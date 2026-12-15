module
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphSum
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphEqPart3
public import Proofs.CombinatoricsGraph.AbelianHeightsSumEq670
public import Proofs.CombinatoricsGraph.AbelianHeightsMatrix738
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinear1310

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def combinatoricsGraphDef_92 (M : ℕ) [NeZero M] : Equiv.Perm (CoreArithmeticNs3768 (g + 1) M) where
  toFun c := (Function.update c.1 0 (-c.2 0), Function.update c.2 0 (c.1 0))
  invFun c := (Function.update c.1 0 (c.2 0), Function.update c.2 0 (-c.1 0))
  left_inv c := by simp
  right_inv c := by simp

private lemma combinatorics_graph_prop_lem_58 {M : ℕ} [NeZero M] (x : Fin M) :
    (((-x : Fin M) : ℕ) : ℤ) ≡ -((x : ℕ) : ℤ) [ZMOD M] := by
  rw [Fin.val_neg', Int.natCast_mod]
  have hx : (x : ℕ) ≤ M := x.isLt.le
  refine (Int.mod_modEq _ _).trans ((Int.modEq_iff_dvd).2 ⟨-1, ?_⟩)
  push_cast [hx]
  ring

private lemma combinatorics_graph_eq_lem_1498 {M : ℕ} {x y : Fin M} (h : ((x : ℕ) : ℤ) ≡ ((y : ℕ) : ℤ) [ZMOD M]) : x = y := by
  have hx := x.isLt
  have hy := y.isLt
  unfold Int.ModEq at h
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
  exact Fin.ext (by exact_mod_cast h)

private lemma combinatorics_graph_lt_lem_628 (x : Fin 2) : -x = x := by
  fin_cases x <;> rfl

private lemma combinatorics_graph_eq_lem_2526 {M x y s : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (hs : s < 2)
    (hxy : (x : ℤ) ≡ -(y : ℤ) [ZMOD M]) (hy : y % (M / 2) = s * (M / 4)) : x % (M / 2) = s * (M / 4) := by
  obtain ⟨m, rfl⟩ := h4
  have h2 : 4 * m / 2 = 2 * m := by omega
  have h_eq_hyp_1048 : 4 * m / 4 = m := by omega
  rw [h2, h_eq_hyp_1048] at hy ⊢
  have hm : 0 < m := by omega
  have hx2 : (x : ℤ) ≡ -(y : ℤ) [ZMOD (2 * m : ℕ)] :=
    Int.ModEq.of_dvd ⟨2, by push_cast; ring⟩ hxy
  have hy2 : (y : ℤ) ≡ ((s * m : ℕ) : ℤ) [ZMOD (2 * m : ℕ)] := by
    rw [← hy]
    exact (Int.mod_modEq _ _).symm.trans (by rw [Int.natCast_mod])
  have hneg : -((s * m : ℕ) : ℤ) ≡ ((s * m : ℕ) : ℤ) [ZMOD (2 * m : ℕ)] :=
    (Int.modEq_iff_dvd).2 ⟨s, by push_cast; ring⟩
  have hx : (x : ℤ) ≡ ((s * m : ℕ) : ℤ) [ZMOD (2 * m : ℕ)] := hx2.trans (hy2.neg.trans hneg)
  have hlt : s * m < 2 * m := by nlinarith
  have := hx
  unfold Int.ModEq at this
  rw [Int.emod_eq_of_lt (a := ((s * m : ℕ) : ℤ)) (by positivity) (by exact_mod_cast hlt),
    ← Int.natCast_mod] at this
  exact_mod_cast this

private lemma combinatorics_graph_eq_lem_312 {M x y : ℕ} (h2 : 2 ∣ M) (hxy : (x : ℤ) ≡ -(y : ℤ) [ZMOD M]) :
    x % 2 = y % 2 := by
  have hx2 : (x : ℤ) ≡ -(y : ℤ) [ZMOD 2] := Int.ModEq.of_dvd (by exact_mod_cast h2) hxy
  have hneg : -(y : ℤ) ≡ (y : ℤ) [ZMOD 2] := (Int.modEq_iff_dvd).2 ⟨y, by ring⟩
  have := hx2.trans hneg
  unfold Int.ModEq at this
  omega

theorem combinatorics_graph_prop_lem_1358 {M : ℕ} [NeZero M] (h4 : 4 ∣ M) {c : CoreArithmeticNs3768 (g + 1) M}
    {s : CoreArithmeticNs3768 (g + 1) 2} (h : IsCombinatoricsGraphEqPred28 c s) : IsCombinatoricsGraphEqPred28 (combinatoricsGraphDef_92 M c) (combinatoricsGraphDef_92 2 s) := by
  intro j
  by_cases hj : j = 0
  · subst hj
    refine ⟨?_, ?_⟩
    · simp only [combinatoricsGraphDef_92, Equiv.coe_fn_mk, Function.update_self, combinatorics_graph_lt_lem_628]
      exact combinatorics_graph_eq_lem_2526 (NeZero.pos M) h4 (s.2 0).isLt (combinatorics_graph_prop_lem_58 _) (h 0).2
    · simpa [combinatoricsGraphDef_92] using (h 0).1
  · simpa [combinatoricsGraphDef_92, Function.update_of_ne hj] using h j

theorem combinatorics_graph_prop_lem_20 {M : ℕ} [NeZero M] (h2 : 2 ∣ M) {c c' : CoreArithmeticNs3768 (g + 1) M}
    (h : IsMatrixLinearEqPred618 c c') : IsMatrixLinearEqPred618 (combinatoricsGraphDef_92 M c) (combinatoricsGraphDef_92 M c') := by
  intro j
  by_cases hj : j = 0
  · subst hj
    refine ⟨?_, ?_⟩
    · simp only [combinatoricsGraphDef_92, Equiv.coe_fn_mk, Function.update_self]
      rw [combinatorics_graph_eq_lem_312 h2 (combinatorics_graph_prop_lem_58 _), combinatorics_graph_eq_lem_312 h2 (combinatorics_graph_prop_lem_58 _)]
      exact (h 0).2
    · simpa [combinatoricsGraphDef_92] using (h 0).1
  · simpa [combinatoricsGraphDef_92, Function.update_of_ne hj] using h j

private lemma combinatorics_graph_eq_lem_5410 (M a b k : ℕ) [NeZero M] :
    matrixLinearDef_1310 M ^ (8 * a * b + 8 * M * k) =
      cexp (2 * Real.pi * I * (((a : ℝ) / M : ℝ) : ℂ) * (((b : ℝ) / M : ℝ) : ℂ)) * cexp (2 * Real.pi * I / M) ^ k := by
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [matrixLinearDef_1310, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

private lemma combinatorics_graph_eq_of_matrix_lem_126 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (t : ℂ) (v : Fin (g + 1) → ℂ) :
    matrixMatrixDef_308 τ (t • v) = t • matrixMatrixDef_308 τ v := by
  funext i
  simp only [matrixMatrixDef_308, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private def combinatoricsGraphDef_44 {M : ℕ} (c : CoreArithmeticNs3768 (g + 1) M) : Fin (g + 1) → ℤ :=
  Function.update (fun j => ((c.1 j : ℕ) : ℤ)) 0 (-((c.2 0 : ℕ) : ℤ))

private def matrixDef_714 {M : ℕ} (c : CoreArithmeticNs3768 (g + 1) M) : Fin (g + 1) → ℤ :=
  Function.update (fun j => ((c.2 j : ℕ) : ℤ)) 0 ((c.1 0 : ℕ) : ℤ)

private lemma combinatorics_graph_eq_of_matrix_lem_148 {M : ℕ} [NeZero M]
    {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel τ) (c : CoreArithmeticNs3768 (g + 1) M)
    (ζ : Fin (g + 1) → ℂ) :
    matrixSumMatrixDef_30 0 τ (fun j => ((c.1 j : ℕ) : ℝ) / M) (fun j => ζ j + ((c.2 j : ℕ) : ℂ) / M) =
      matrixDef_376 τ * cexp (-Real.pi * I * ζ 0 ^ 2 / τ 0 0) *
        cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)) *
        matrixSumMatrixDef_30 0 (matrixDetAbsDef τ) (fun j => (combinatoricsGraphDef_44 c j : ℝ) / M)
          (fun j => matrixMatrixDef_308 τ ζ j + (matrixDef_714 c j : ℂ) / M) := by
  have h := combinatorics_graph_eq_of_matrix_lem_116 hτ (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => ((c.2 j : ℕ) : ℝ) / M) ζ
  have e1 : (fun j => ζ j + ((c.2 j : ℕ) : ℂ) / M) = fun j => ζ j + ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
    funext j
    push_cast
    ring
  have e2 : Function.update (fun j => ((c.1 j : ℕ) : ℝ) / M) 0 (-(((c.2 0 : ℕ) : ℝ) / M)) =
      fun j => (combinatoricsGraphDef_44 c j : ℝ) / M := by
    funext j
    by_cases hj : j = 0
    · subst hj
      simp [combinatoricsGraphDef_44, neg_div]
    · simp [combinatoricsGraphDef_44, Function.update_of_ne hj]
  have matrix_linear_eq_lem_9940 : (fun j => matrixMatrixDef_308 τ ζ j +
      ((Function.update (fun j => ((c.2 j : ℕ) : ℝ) / M) 0 (((c.1 0 : ℕ) : ℝ) / M) j : ℝ) : ℂ)) =
      fun j => matrixMatrixDef_308 τ ζ j + (matrixDef_714 c j : ℂ) / M := by
    funext j
    by_cases hj : j = 0
    · subst hj
      simp [matrixDef_714]
    · simp [matrixDef_714, Function.update_of_ne hj]
  rw [e1, h, e2, matrix_linear_eq_lem_9940]

private lemma combinatorics_graph_eq_lem_1872 {M : ℕ} [NeZero M] (c : CoreArithmeticNs3768 (g + 1) M)
    (c' : CoreArithmeticNs3768 (g + 1) M)
    (h : ∀ j, ((c'.1 j : ℕ) : ℤ) ≡ combinatoricsGraphDef_44 c j [ZMOD M] ∧ ((c'.2 j : ℕ) : ℤ) ≡ matrixDef_714 c j [ZMOD M]) :
    c' = combinatoricsGraphDef_92 M c := by
  refine Prod.ext (funext fun j => combinatorics_graph_eq_lem_1498 ?_) (funext fun j => combinatorics_graph_eq_lem_1498 ?_)
  · refine (h j).1.trans ?_
    by_cases hj : j = 0
    · subst hj
      simpa [combinatoricsGraphDef_44, combinatoricsGraphDef_92] using (combinatorics_graph_prop_lem_58 (c.2 0)).symm
    · simp [combinatoricsGraphDef_44, combinatoricsGraphDef_92, Function.update_of_ne hj]
  · refine (h j).2.trans ?_
    by_cases hj : j = 0
    · subst hj
      simp [matrixDef_714, combinatoricsGraphDef_92]
    · simp [matrixDef_714, combinatoricsGraphDef_92, Function.update_of_ne hj]

private lemma combinatorics_graph_prop_of_matrix_lem_26 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel τ) :
    Siegel (matrixDetAbsDef τ) := by
  have h_le_hyp_8702 : τ 0 0 ≠ 0 := by
    intro h0
    have := hτ.2.diag_pos (i := 0)
    simp [h0] at this
  rw [← core_arithmetic_eq_of_matrix_lem_882 h_le_hyp_8702]
  exact matrix_linear_prop_of_matrix_lem_216 matrix_det_mem_lem_12 hτ

private lemma has_deriv_eq_of_matrix_lem (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (v : Fin (g + 1) → ℂ) :
    HasDerivAt (fun t : ℂ => cexp (-Real.pi * I * (t • v) 0 ^ 2 / τ 0 0)) 0 0 := by
  have h := ((((hasDerivAt_id (0 : ℂ)).mul_const (v 0)).pow 2).const_mul (-Real.pi * I)).div_const (τ 0 0) |>.cexp
  convert h using 1
  · funext t
    simp [mul_assoc]
  · simp

theorem matrix_sum_eq_lem_174 {M : ℕ} [NeZero M] :
    ∃ e : CoreArithmeticNs3768 (g + 1) M → ℕ, ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, Siegel τ → ∀ c,
      matrixDef_900 0 M τ 0 c =
        matrixLinearDef_1310 M ^ e c * matrixDef_376 τ * matrixDef_900 0 M (matrixDetAbsDef τ) 0 (combinatoricsGraphDef_92 M c) ∧
      ∀ j, matrixDef_900 {j} M τ 0 c = matrixLinearDef_1310 M ^ e c * matrixDef_376 τ *
        ∑ k, matrixMatrixDef_308 τ (Pi.single j 1) k * matrixDef_900 {k} M (matrixDetAbsDef τ) 0 (combinatoricsGraphDef_92 M c) := by
  have hx := fun c : CoreArithmeticNs3768 (g + 1) M =>
    matrix_exists_lem_310 (NeZero.pos M) (combinatoricsGraphDef_44 c) (matrixDef_714 c)
  choose c' k hcong heq using hx
  have hc' : ∀ c, c' c = combinatoricsGraphDef_92 M c := fun c => combinatorics_graph_eq_lem_1872 c (c' c) (hcong c)
  refine ⟨fun c => 8 * (c.1 0 : ℕ) * (c.2 0 : ℕ) + 8 * M * k c, fun τ hτ c => ⟨?_, fun j => ?_⟩⟩
  · have h := combinatorics_graph_eq_of_matrix_lem_148 hτ c 0
    have core_arithmetic_eq_lem_15176 : matrixMatrixDef_308 τ 0 = 0 := by
      funext i
      simp [matrixMatrixDef_308]
    rw [core_arithmetic_eq_lem_15176, heq c 0 (matrixDetAbsDef τ) 0, hc'] at h
    rw [matrixDef_900, h, combinatorics_graph_eq_lem_5410, matrixDef_900]
    simp
    ring
  · have hτ' := combinatorics_graph_prop_of_matrix_lem_26 hτ
    have hf := has_deriv_sum_eq_of_matrix_lem_4 0 hτ (fun i => ((c.1 i : ℕ) : ℝ) / M)
      (fun i => ((c.2 i : ℕ) : ℂ) / M) (Pi.single j 1) 0
    have hH := has_deriv_sum_eq_of_matrix_lem_4 0 hτ' (fun i => (combinatoricsGraphDef_44 c i : ℝ) / M)
      (fun i => (matrixDef_714 c i : ℂ) / M) (matrixMatrixDef_308 τ (Pi.single j 1)) 0
    have hh := ((has_deriv_eq_of_matrix_lem τ (Pi.single j 1)).mul hH).const_mul (matrixDef_376 τ *
      cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)))
    have h_eq_hyp_9734 : (fun t : ℂ => matrixSumMatrixDef_30 0 τ (fun i => ((c.1 i : ℕ) : ℝ) / M)
        ((fun i => ((c.2 i : ℕ) : ℂ) / M) + t • Pi.single j 1)) = fun t => matrixDef_376 τ *
          cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)) *
          (cexp (-Real.pi * I * (t • (Pi.single j 1 : Fin (g + 1) → ℂ)) 0 ^ 2 / τ 0 0) *
            matrixSumMatrixDef_30 0 (matrixDetAbsDef τ) (fun i => (combinatoricsGraphDef_44 c i : ℝ) / M)
              ((fun i => (matrixDef_714 c i : ℂ) / M) + t • matrixMatrixDef_308 τ (Pi.single j 1))) := by
      funext t
      have h := combinatorics_graph_eq_of_matrix_lem_148 hτ c (t • Pi.single j 1)
      have e1 : (fun i => ((c.2 i : ℕ) : ℂ) / M) + t • Pi.single j 1 =
          fun i => (t • (Pi.single j 1 : Fin (g + 1) → ℂ)) i + ((c.2 i : ℕ) : ℂ) / M := by
        funext i
        simp only [Pi.add_apply]
        ring
      have e2 : (fun i => (matrixDef_714 c i : ℂ) / M) + t • matrixMatrixDef_308 τ (Pi.single j 1) =
          fun i => matrixMatrixDef_308 τ (t • Pi.single j 1) i + (matrixDef_714 c i : ℂ) / M := by
        funext i
        rw [combinatorics_graph_eq_of_matrix_lem_126]
        simp only [Pi.add_apply]
        ring
      rw [e1, e2, h]
      ring
    rw [h_eq_hyp_9734] at hf
    have hd := hf.unique hh
    simp only [smul_eq_mul, zero_mul, Pi.smul_apply, zero_smul, add_zero, Multiset.cons_zero, Pi.single_apply,
      ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_pow two_ne_zero, neg_mul, zero_div,
      mul_zero, Complex.exp_zero] at hd
    have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hs : ∀ (a : ℂ) (u v : Fin (g + 1) → ℂ), ∑ x, u x * (a * v x) = a * ∑ x, u x * v x := fun a u v => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hk : ∀ x, matrixSumMatrixDef_30 {x} (matrixDetAbsDef τ) (fun i => (combinatoricsGraphDef_44 c i : ℝ) / M)
        (fun i => (matrixDef_714 c i : ℂ) / M) =
          cexp (2 * Real.pi * I / M) ^ k c * matrixDef_900 {x} M (matrixDetAbsDef τ) 0 (combinatoricsGraphDef_92 M c) :=
      fun x => by
        rw [← hc', ← heq]
        simp
    have hl : matrixDef_900 {j} M τ 0 c = matrixSumMatrixDef_30 {j} τ (fun i => ((c.1 i : ℕ) : ℝ) / M)
        (fun i => ((c.2 i : ℕ) : ℂ) / M) := by
      simp [matrixDef_900]
    rw [zero_add, mul_left_comm] at hd
    rw [hl, mul_left_cancel₀ h2 hd]
    simp only [hk, hs]
    rw [combinatorics_graph_eq_lem_5410]
    push_cast
    ring

end Arithmetic2.AbelianHeights
