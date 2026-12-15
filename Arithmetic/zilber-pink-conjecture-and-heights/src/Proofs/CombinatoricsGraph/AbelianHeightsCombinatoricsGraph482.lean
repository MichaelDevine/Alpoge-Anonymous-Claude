module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinear1310
public import Proofs.CoreArithmetic.AbelianHeightsMatrixMatrix178
public import Proofs.CombinatoricsGraph.AbelianHeightsSumEq670

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private def combinatoricsGraphDef_482 {N : ℕ} (hN : 0 < N) (x : ℤ) : Fin N :=
  ⟨(x % N).toNat, by
    have h1 := Int.emod_nonneg x (by omega : (N : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < N)
    generalize x % (N : ℤ) = r at h1 h2 ⊢
    omega⟩

private lemma combinatorics_graph_eq_lem_5480 {N : ℕ} (hN : 0 < N) (x : ℤ) :
    ((combinatoricsGraphDef_482 hN x : ℕ) : ℤ) = x % N :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

private lemma combinatorics_graph_eq_lem_3198 {N : ℕ} (hN : 0 < N) (x t : ℤ) :
    combinatoricsGraphDef_482 hN (((combinatoricsGraphDef_482 hN x : ℕ) : ℤ) + t) = combinatoricsGraphDef_482 hN (x + t) := by
  refine Fin.ext (Nat.cast_injective (R := ℤ) ?_)
  rw [combinatorics_graph_eq_lem_5480, combinatorics_graph_eq_lem_5480, combinatorics_graph_eq_lem_5480, Int.emod_add_emod]

private lemma combinatorics_graph_eq_lem_4786 {N : ℕ} (hN : 0 < N) (x t : ℤ) :
    combinatoricsGraphDef_482 hN (((combinatoricsGraphDef_482 hN x : ℕ) : ℤ) - t) = combinatoricsGraphDef_482 hN (x - t) := by
  rw [sub_eq_add_neg, combinatorics_graph_eq_lem_3198, ← sub_eq_add_neg]

private lemma combinatorics_graph_eq_lem_1838 {N : ℕ} (hN : 0 < N) (x : Fin N) :
    combinatoricsGraphDef_482 hN ((x : ℕ) : ℤ) = x := by
  refine Fin.ext (Nat.cast_injective (R := ℤ) ?_)
  rw [combinatorics_graph_eq_lem_5480]
  exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast x.isLt)

private def combinatoricsGraphDef_118 {N : ℕ} (hN : 0 < N) (σ : Fin N → ℤ) : Equiv.Perm (CoreArithmeticNs3768 (g + 1) N) where
  toFun c := (c.1, Function.update c.2 0 (combinatoricsGraphDef_482 hN (((c.2 0 : ℕ) : ℤ) - σ (c.1 0))))
  invFun c := (c.1, Function.update c.2 0 (combinatoricsGraphDef_482 hN (((c.2 0 : ℕ) : ℤ) + σ (c.1 0))))
  left_inv c := by
    simp only [Function.update_self, Function.update_idem]
    rw [combinatorics_graph_eq_lem_3198, sub_add_cancel, combinatorics_graph_eq_lem_1838, Function.update_eq_self]
  right_inv c := by
    simp only [Function.update_self, Function.update_idem]
    rw [combinatorics_graph_eq_lem_4786, add_sub_cancel_right, combinatorics_graph_eq_lem_1838, Function.update_eq_self]

private lemma combinatorics_graph_eq_lem_194 {N : ℕ} (hN : 0 < N) (σ : Fin N → ℤ) (c : CoreArithmeticNs3768 (g + 1) N) :
    (combinatoricsGraphDef_118 hN σ c).1 = c.1 := rfl

private lemma combinatorics_graph_eq_lem_4402 {N : ℕ} (hN : 0 < N) (σ : Fin N → ℤ) (c : CoreArithmeticNs3768 (g + 1) N) :
    (combinatoricsGraphDef_118 hN σ c).2 =
      Function.update c.2 0 (combinatoricsGraphDef_482 hN (((c.2 0 : ℕ) : ℤ) - σ (c.1 0))) := rfl

private lemma matrix_eq_lem_496 (v : Fin (g + 1) → ℂ) (c : ℂ) :
    v ⬝ᵥ (Matrix.single 0 0 c *ᵥ v) = c * v 0 ^ 2 := by
  simp [dotProduct, mulVec, Matrix.single_apply, ite_and, Finset.sum_ite_eq]
  ring

private lemma matrix_eq_lem_2922 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (z : Fin (g + 1) → ℂ) (k : ℤ)
    (α : Fin (g + 1) → ℝ) (n : Fin (g + 1) → ℤ) :
    matrixDef_738 (τ + Matrix.single 0 0 (k : ℂ)) z (fun j => n j + α j) =
      exp (-(Real.pi * I * k * α 0 * (1 + α 0))) *
        matrixDef_738 τ (fun j => z j + (Pi.single 0 ((k : ℂ) / 2 + k * α 0) : Fin (g + 1) → ℂ) j) (fun j => n j + α j) := by
  obtain ⟨t, ht⟩ := Int.even_mul_pred_self (n 0)
  have ht' : ((n 0 : ℤ) : ℂ) * ((n 0 : ℂ) - 1) = t + t := by exact_mod_cast ht
  unfold matrixDef_738
  rw [← Complex.exp_add, add_mulVec, dotProduct_add, matrix_eq_lem_496]
  have hz : (fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ (fun j => z j + (Pi.single 0 ((k : ℂ) / 2 + k * α 0) : Fin (g + 1) → ℂ) j) =
      (fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ z + ((n 0 : ℂ) + α 0) * ((k : ℂ) / 2 + k * α 0) := by
    have h : (fun j => z j + (Pi.single 0 ((k : ℂ) / 2 + k * α 0) : Fin (g + 1) → ℂ) j) = z + (Pi.single 0 ((k : ℂ) / 2 + k * α 0) : Fin (g + 1) → ℂ) :=
      rfl
    rw [h, dotProduct_add, dotProduct_single]
    push_cast
    rfl
  rw [hz]
  have key : Real.pi * I * ((fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ τ *ᵥ fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) +
      Real.pi * I * ((k : ℂ) * (((n 0 : ℝ) + α 0 : ℝ) : ℂ) ^ 2) +
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ z) =
      (-(Real.pi * I * k * α 0 * (1 + α 0)) +
        (Real.pi * I * ((fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ τ *ᵥ fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) +
          2 * Real.pi * I * ((fun j => (((n j : ℝ) + α j : ℝ) : ℂ)) ⬝ᵥ z +
            ((n 0 : ℂ) + α 0) * ((k : ℂ) / 2 + k * α 0)))) + ((k * t : ℤ) : ℂ) * (2 * Real.pi * I) := by
    push_cast
    linear_combination (Real.pi * I * k) * ht'
  rw [mul_add, key, Complex.exp_add _ (((k * t : ℤ) : ℂ) * _), Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma matrix_eq_lem_72 (s : Multiset (Fin (g + 1))) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ)
    (k : ℤ) (α : Fin (g + 1) → ℝ) (z : Fin (g + 1) → ℂ) :
    matrixSumMatrixDef_30 s (τ + Matrix.single 0 0 (k : ℂ)) α z =
      exp (-(Real.pi * I * k * α 0 * (1 + α 0))) *
        matrixSumMatrixDef_30 s τ α (fun j => z j + (Pi.single 0 ((k : ℂ) / 2 + k * α 0) : Fin (g + 1) → ℂ) j) := by
  unfold matrixSumMatrixDef_30
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [matrix_eq_lem_2922]
  ring

private lemma combinatorics_graph_eq_lem_4292 {M : ℕ} (hM : 0 < M) (E : ℤ) :
    matrixLinearDef_1310 M ^ (E % (8 * M ^ 2 : ℕ)).toNat = exp (2 * Real.pi * I / (8 * M ^ 2) * E) := by
  have hD : ((8 * M ^ 2 : ℕ) : ℤ) ≠ 0 := by positivity
  have hk : (((E % (8 * M ^ 2 : ℕ)).toNat : ℕ) : ℤ) = E % (8 * M ^ 2 : ℕ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hD)
  have h_ne_zero_hyp_806 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  generalize hn : (E % (8 * M ^ 2 : ℕ)).toNat = n at hk ⊢
  have hE : (E : ℂ) = (n : ℂ) + ((8 * M ^ 2 : ℕ) : ℂ) * ((E / (8 * M ^ 2 : ℕ) : ℤ) : ℂ) := by
    have h := Int.emod_add_mul_ediv E (8 * M ^ 2 : ℕ)
    rw [← hk] at h
    exact_mod_cast h.symm
  rw [matrixLinearDef_1310, ← Complex.exp_nat_mul, hE]
  have h : 2 * (Real.pi : ℂ) * I / (8 * M ^ 2) * ((n : ℂ) + ((8 * M ^ 2 : ℕ) : ℂ) * ((E / (8 * M ^ 2 : ℕ) : ℤ) : ℂ)) =
      n * (2 * Real.pi * I / (8 * M ^ 2)) + ((E / (8 * M ^ 2 : ℕ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    push_cast
    field_simp
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private def IsMatrixLtPred18 (M h : ℕ) (k : ℤ) (c : CoreArithmeticNs3768 (g + 1) M) : ℕ :=
  ((4 * k * ((c.1 0 : ℕ) : ℤ) * (M + ((c.1 0 : ℕ) : ℤ)) +
    8 * M * ((c.1 0 : ℕ) : ℤ) * ((((c.2 0 : ℕ) : ℤ) - (k * ((c.1 0 : ℕ) : ℤ) + k * h)) / M)) %
      (8 * M ^ 2 : ℕ)).toNat

private lemma matrix_eq_lem_572 {M h : ℕ} (hM : 0 < M) (hh : M = 2 * h) (k : ℤ)
    (s : Multiset (Fin (g + 1))) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (c : CoreArithmeticNs3768 (g + 1) M) :
    matrixDef_900 s M τ 0 c = matrixLinearDef_1310 M ^ IsMatrixLtPred18 M h k c *
      matrixDef_900 s M (τ + Matrix.single 0 0 (k : ℂ)) 0
        (combinatoricsGraphDef_118 hM (fun a => k * ((a : ℕ) : ℤ) + k * (h : ℤ)) c) := by
  set a₀ : ℤ := ((c.1 0 : ℕ) : ℤ) with ha₀
  set b₀ : ℤ := ((c.2 0 : ℕ) : ℤ) with hb₀
  set q₀ : ℤ := (b₀ - (k * a₀ + k * h)) / M with hq₀
  have h_ne_zero_hyp_806 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h_step_hyp_33772 : (M : ℂ) = 2 * h := by exact_mod_cast hh
  have h_step_hyp_17194 : (h : ℂ) ≠ 0 := by
    have : h ≠ 0 := by omega
    exact_mod_cast this
  have h_eq_hyp_2286 : ((c.1 0 : ℕ) : ℂ) = (a₀ : ℂ) := by simp [ha₀]
  have h_eq_hyp_6188 : ((c.2 0 : ℕ) : ℂ) = (b₀ : ℂ) := by simp [hb₀]
  have hr : ((combinatoricsGraphDef_482 hM (b₀ - (k * a₀ + k * h)) : ℕ) : ℂ) = b₀ - (k * a₀ + k * h) - M * q₀ := by
    have h1 := combinatorics_graph_eq_lem_5480 hM (b₀ - (k * a₀ + k * h))
    have h2 := Int.emod_add_mul_ediv (b₀ - (k * a₀ + k * h)) M
    have h3 : ((combinatoricsGraphDef_482 hM (b₀ - (k * a₀ + k * h)) : ℕ) : ℤ) = b₀ - (k * a₀ + k * h) - M * q₀ := by
      rw [h1, hq₀]
      linarith
    exact_mod_cast h3
  have hz : (fun j => ((0 : Fin (g + 1) → ℂ) j +
      (((combinatoricsGraphDef_118 hM (fun a => k * ((a : ℕ) : ℤ) + k * (h : ℤ)) c).2 j : ℕ) : ℂ) / M) +
        (Pi.single 0 ((k : ℂ) / 2 + k * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ)) : Fin (g + 1) → ℂ) j) =
      fun j => ((0 : Fin (g + 1) → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) + ((Pi.single 0 (-q₀) : Fin (g + 1) → ℤ) j : ℂ) := by
    funext j
    by_cases hj : j = 0
    · subst hj
      rw [combinatorics_graph_eq_lem_4402, Function.update_self, hr]
      simp only [Pi.zero_apply, Pi.single_eq_same, zero_add]
      push_cast
      simp only [h_eq_hyp_2286, h_eq_hyp_6188]
      rw [h_step_hyp_33772]
      field_simp
      ring
    · rw [combinatorics_graph_eq_lem_4402, Function.update_of_ne hj]
      simp [Pi.single_eq_of_ne hj]
  have h_eq_hyp_1326 : matrixDef_900 s M (τ + Matrix.single 0 0 (k : ℂ)) 0
      (combinatoricsGraphDef_118 hM (fun a => k * ((a : ℕ) : ℤ) + k * (h : ℤ)) c) =
      exp (-(Real.pi * I * k * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * (1 + ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ)))) *
        (exp (2 * Real.pi * I * ∑ j, ((((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) * ((Pi.single 0 (-q₀) : Fin (g + 1) → ℤ) j : ℂ)) *
          matrixDef_900 s M τ 0 c) := by
    rw [matrixDef_900, combinatorics_graph_eq_lem_194, matrix_eq_lem_72, hz, sum_eq_of_matrix_lem_88]
    rfl
  rw [h_eq_hyp_1326, IsMatrixLtPred18, combinatorics_graph_eq_lem_4292 hM, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add]
  convert (one_mul (matrixDef_900 s M τ 0 c)).symm using 2
  convert Complex.exp_zero using 2
  rw [Finset.sum_eq_single (0 : Fin (g + 1)) (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp only [Pi.single_eq_same]
  push_cast
  simp only [h_eq_hyp_2286]
  field_simp
  ring

private lemma combinatorics_graph_eq_lem_6004 (x : matrixDef_596 g → ℂ) (t : ℂ) (p : matrixDef_580 g) :
    matrixDef_182 (x + Pi.single (some p) t) = matrixDef_182 x + t • matrixDef_632 p := by
  simp only [matrixDef_182, IsMatrixSumLePred2, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

private def combinatoricsGraphDef_70 : matrixDef_580 (g + 1) := ⟨(0, 0), le_rfl⟩

private lemma combinatorics_graph_prop_lem_900 (k : ℤ) :
    ((k : ℂ) / 2) • matrixDef_632 (combinatoricsGraphDef_70 (g := g)) = Matrix.single 0 0 (k : ℂ) := by
  ext i j
  simp only [matrixDef_632, combinatoricsGraphDef_70, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply,
    smul_eq_mul]
  split_ifs <;> ring

private lemma matrix_prop_lem_36 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel τ) (k : ℤ) :
    Siegel (τ + Matrix.single 0 0 (k : ℂ)) := by
  refine ⟨?_, ?_⟩
  · refine Matrix.IsSymm.ext fun i j => ?_
    rw [Matrix.add_apply, Matrix.add_apply, hτ.1.apply i j, Matrix.single_apply, Matrix.single_apply]
    exact congrArg _ (if_congr and_comm rfl rfl)
  · have h : (τ + Matrix.single 0 0 (k : ℂ)).map Complex.im = τ.map Complex.im := by
      ext i j
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.single_apply, Complex.add_im]
      split_ifs <;> simp
    rw [h]
    exact hτ.2

theorem matrix_eq_lem_748 {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (k : ℤ) :
    ∃ Γ : MatrixLinearNs1210 (g + 1) M, ∀ τ, Γ.act τ = τ + Matrix.single 0 0 (k : ℂ) := by
  obtain ⟨q, hq⟩ := h4
  have hh : M = 2 * (2 * q) := by omega
  have polynomial_rings_eq_lem_1442 : 0 < q := by omega
  have hM2 : M / 2 = 2 * q := by omega
  have h_le_hyp_9894 : M / 4 = q := by omega
  refine ⟨{
    map := fun x => x + Pi.single (some combinatoricsGraphDef_70) ((k : ℂ) / 2)
    contDiffOn := (contDiff_id.add contDiff_const).contDiffOn
    mapsTo := fun x hx => by
      change Siegel (matrixDef_182 x) at hx
      change Siegel (matrixDef_182 (x + Pi.single (some combinatoricsGraphDef_70) ((k : ℂ) / 2)))
      rw [combinatorics_graph_eq_lem_6004, combinatorics_graph_prop_lem_900]
      exact matrix_prop_lem_36 hx k
    surjOn := fun y hy => by
      change Siegel (matrixDef_182 y) at hy
      refine ⟨y + Pi.single (some combinatoricsGraphDef_70) (((-k : ℤ) : ℂ) / 2), ?_, ?_⟩
      · change Siegel (matrixDef_182 (y + Pi.single (some combinatoricsGraphDef_70) (((-k : ℤ) : ℂ) / 2)))
        rw [combinatorics_graph_eq_lem_6004, combinatorics_graph_prop_lem_900]
        exact matrix_prop_lem_36 hy (-k)
      · change y + Pi.single (some combinatoricsGraphDef_70) (((-k : ℤ) : ℂ) / 2) +
          Pi.single (some combinatoricsGraphDef_70) ((k : ℂ) / 2) = y
        rw [add_assoc, ← Pi.single_add]
        push_cast
        rw [neg_div, neg_add_cancel, Pi.single_zero, add_zero]
    act := fun τ => τ + Matrix.single 0 0 (k : ℂ)
    factor := fun _ => 1
    prop_fld_2376 := fun x => by
      rw [combinatorics_graph_eq_lem_6004, combinatorics_graph_prop_lem_900]
    map_none := fun x => by simp
    polynomial_rings_ne_zero_lem_186 := fun _ _ => one_ne_zero
    perm := combinatoricsGraphDef_118 hM (fun a => k * ((a : ℕ) : ℤ) + k * ((2 * q : ℕ) : ℤ))
    val_fld_912 := combinatoricsGraphDef_118 two_pos (fun s => k * ((s : ℕ) : ℤ))
    exponent := IsMatrixLtPred18 M (2 * q) k
    val_fld_808 := 0
    val_fld_1910 := 0
    prop_fld_594 := fun a s ha j => by
      refine ⟨(ha j).1, ?_⟩
      rw [combinatorics_graph_eq_lem_4402, combinatorics_graph_eq_lem_4402]
      by_cases hj : j = 0
      · subst hj
        rw [Function.update_self, Function.update_self, hM2, h_le_hyp_9894]
        have ha0 := (ha 0).1
        have polynomial_rings_eq_lem_496 := (ha 0).2
        rw [hM2, h_le_hyp_9894] at ha0 polynomial_rings_eq_lem_496
        have h_ne_zero_hyp_982 : ((a.1 0 : ℕ) : ℤ) % (2 * q) = ((s.1 0 : ℕ) : ℤ) * q := by exact_mod_cast ha0
        have h_ne_zero_hyp_44 : ((a.2 0 : ℕ) : ℤ) % (2 * q) = ((s.2 0 : ℕ) : ℤ) * q := by exact_mod_cast polynomial_rings_eq_lem_496
        apply Nat.cast_injective (R := ℤ)
        push_cast
        rw [combinatorics_graph_eq_lem_5480, combinatorics_graph_eq_lem_5480]
        have hdvd : (2 * (q : ℤ)) ∣ (M : ℤ) := ⟨2, by rw [hq]; push_cast; ring⟩
        rw [Int.emod_emod_of_dvd _ hdvd]
        have hA := Int.emod_add_mul_ediv ((a.1 0 : ℕ) : ℤ) (2 * q)
        have hB := Int.emod_add_mul_ediv ((a.2 0 : ℕ) : ℤ) (2 * q)
        rw [h_ne_zero_hyp_982] at hA
        rw [h_ne_zero_hyp_44] at hB
        have e : ((a.2 0 : ℕ) : ℤ) - (k * ((a.1 0 : ℕ) : ℤ) + k * (2 * q)) =
            q * (((s.2 0 : ℕ) : ℤ) - k * ((s.1 0 : ℕ) : ℤ)) +
              2 * q * (((a.2 0 : ℕ) : ℤ) / (2 * q) - k * (((a.1 0 : ℕ) : ℤ) / (2 * q)) - k) := by
          linear_combination -hB + k * hA
        rw [e, Int.add_mul_emod_self_left, show (2 * (q : ℤ)) = q * 2 by ring,
          Int.mul_emod_mul_of_pos _ _ (by exact_mod_cast polynomial_rings_eq_lem_1442), mul_comm]
        norm_num
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact (ha j).2
    prop_fld_1462 := fun a b hab j => by
      refine ⟨(hab j).1, ?_⟩
      rw [combinatorics_graph_eq_lem_4402, combinatorics_graph_eq_lem_4402]
      by_cases hj : j = 0
      · subst hj
        rw [Function.update_self, Function.update_self]
        have h1 : ((a.1 0 : ℕ) : ℤ) ≡ ((b.1 0 : ℕ) : ℤ) [ZMOD 2] := by
          unfold Int.ModEq
          exact_mod_cast (hab 0).1
        have h2 : ((a.2 0 : ℕ) : ℤ) ≡ ((b.2 0 : ℕ) : ℤ) [ZMOD 2] := by
          unfold Int.ModEq
          exact_mod_cast (hab 0).2
        have h3 := h2.sub ((h1.mul_left k).add_right (k * ((2 * q : ℕ) : ℤ)))
        unfold Int.ModEq at h3
        have hdvd : (2 : ℤ) ∣ (M : ℤ) := ⟨2 * q, by rw [hq]; push_cast; ring⟩
        apply Nat.cast_injective (R := ℤ)
        push_cast at h3 ⊢
        rw [combinatorics_graph_eq_lem_5480, combinatorics_graph_eq_lem_5480, Int.emod_emod_of_dvd _ hdvd,
          Int.emod_emod_of_dvd _ hdvd]
        exact h3
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact (hab j).2
    sum_eq_of_matrix_lem_112 := fun τ _ a => by
      rw [matrixDef_668, matrixDef_668, combinatorics_graph_eq_of_matrix_lem_98, combinatorics_graph_eq_of_matrix_lem_98,
        matrix_eq_lem_572 hM hh k 0 τ a, mul_one]
    matrix_det_eq_lem_366 := fun τ _ E => by
      have hA : (Matrix.of fun i j => matrixDef_900 {j} M τ 0 (E i)) = Matrix.of fun i j =>
          matrixLinearDef_1310 M ^ IsMatrixLtPred18 M (2 * q) k (E i) *
            matrixDef_900 {j} M (τ + Matrix.single 0 0 (k : ℂ)) 0
              (combinatoricsGraphDef_118 hM (fun a => k * ((a : ℕ) : ℤ) + k * ((2 * q : ℕ) : ℤ)) (E i)) := by
        ext i j
        exact matrix_eq_lem_572 hM hh k {j} τ (E i)
      simp only [matrixDetMatrixDef_14]
      rw [hA]
      refine (Matrix.det_mul_column (fun i => matrixLinearDef_1310 M ^ IsMatrixLtPred18 M (2 * q) k (E i))
        (Matrix.of fun i j => matrixDef_900 {j} M (τ + Matrix.single 0 0 (k : ℂ)) 0
          (combinatoricsGraphDef_118 hM (fun a => k * ((a : ℕ) : ℤ) + k * ((2 * q : ℕ) : ℤ)) (E i)))).trans ?_
      rw [Finset.prod_pow_eq_pow_sum, zero_add, one_pow, mul_one]
      rfl
    det_deriv_eq_fld := fun x => by
      rw [fderiv_add_const, fderiv_fun_id]
      simp }, fun _ => rfl⟩

end Arithmetic2.AbelianHeights
