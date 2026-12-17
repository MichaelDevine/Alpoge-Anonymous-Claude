module
public import Proofs.Matrix.MatrixDetLinearMap12
public import Proofs.Matrix.MatrixComplex12
public import Proofs.Matrix.MatrixComplexExp7

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private def auxDef_9539 {N : ℕ} (hN : 0 < N) (x : ℤ) : Fin N :=
  ⟨(x % N).toNat, by
    have h1 := Int.emod_nonneg x (by omega : (N : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < N)
    generalize x % (N : ℤ) = r at h1 h2 ⊢
    omega⟩

private lemma aux_eq_lem_14316 {N : ℕ} (hN : 0 < N) (x : ℤ) :
    ((auxDef_9539 hN x : ℕ) : ℤ) = x % N :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

private lemma aux_eq_lem_8659 {N : ℕ} (hN : 0 < N) (x t : ℤ) :
    auxDef_9539 hN (((auxDef_9539 hN x : ℕ) : ℤ) + t) = auxDef_9539 hN (x + t) := by
  refine Fin.ext (Nat.cast_injective (R := ℤ) ?_)
  rw [aux_eq_lem_14316, aux_eq_lem_14316, aux_eq_lem_14316, Int.emod_add_emod]

private lemma aux_eq_lem_12650 {N : ℕ} (hN : 0 < N) (x t : ℤ) :
    auxDef_9539 hN (((auxDef_9539 hN x : ℕ) : ℤ) - t) = auxDef_9539 hN (x - t) := by
  rw [sub_eq_add_neg, aux_eq_lem_8659, ← sub_eq_add_neg]

private lemma aux_eq_lem_5184 {N : ℕ} (hN : 0 < N) (x : Fin N) :
    auxDef_9539 hN ((x : ℕ) : ℤ) = x := by
  refine Fin.ext (Nat.cast_injective (R := ℤ) ?_)
  rw [aux_eq_lem_14316]
  exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast x.isLt)

private def auxDef_1640 {N : ℕ} (hN : 0 < N) (σ : Fin N → ℤ) : Equiv.Perm (aux_sym_10374 (g + 1) N) where
  toFun c := (c.1, Function.update c.2 0 (auxDef_9539 hN (((c.2 0 : ℕ) : ℤ) - σ (c.1 0))))
  invFun c := (c.1, Function.update c.2 0 (auxDef_9539 hN (((c.2 0 : ℕ) : ℤ) + σ (c.1 0))))
  left_inv c := by
    simp only [Function.update_self, Function.update_idem]
    rw [aux_eq_lem_8659, sub_add_cancel, aux_eq_lem_5184, Function.update_eq_self]
  right_inv c := by
    simp only [Function.update_self, Function.update_idem]
    rw [aux_eq_lem_12650, add_sub_cancel_right, aux_eq_lem_5184, Function.update_eq_self]

private lemma aux_eq_lem_674 {N : ℕ} (hN : 0 < N) (σ : Fin N → ℤ) (c : aux_sym_10374 (g + 1) N) :
    (auxDef_1640 hN σ c).1 = c.1 := rfl

private lemma aux_lem_23441 {N : ℕ} (hN : 0 < N) (σ : Fin N → ℤ) (c : aux_sym_10374 (g + 1) N) :
    (auxDef_1640 hN σ c).2 =
      Function.update c.2 0 (auxDef_9539 hN (((c.2 0 : ℕ) : ℤ) - σ (c.1 0))) := rfl

private lemma matrix_eq_of_complex_lem_2 (v : Fin (g + 1) → ℂ) (c : ℂ) :
    v ⬝ᵥ (Matrix.single 0 0 c *ᵥ v) = c * v 0 ^ 2 := by
  simp [dotProduct, mulVec, Matrix.single_apply, ite_and, Finset.sum_ite_eq]
  ring

private lemma matrix_complex_lem_44 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (z : Fin (g + 1) → ℂ) (k : ℤ)
    (α : Fin (g + 1) → ℝ) (n : Fin (g + 1) → ℤ) :
    aux_sym_8395 (τ + Matrix.single 0 0 (k : ℂ)) z (fun j => n j + α j) =
      exp (-(Real.pi * I * k * α 0 * (1 + α 0))) *
        aux_sym_8395 τ (fun j => z j + (Pi.single 0 ((k : ℂ) / 2 + k * α 0) : Fin (g + 1) → ℂ) j) (fun j => n j + α j) := by
  obtain ⟨t, ht⟩ := Int.even_mul_pred_self (n 0)
  have ht' : ((n 0 : ℤ) : ℂ) * ((n 0 : ℂ) - 1) = t + t := by exact_mod_cast ht
  unfold aux_sym_8395
  rw [← Complex.exp_add, add_mulVec, dotProduct_add, matrix_eq_of_complex_lem_2]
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

private lemma matrix_complex_of_multiset_lem (s : Multiset (Fin (g + 1))) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ)
    (k : ℤ) (α : Fin (g + 1) → ℝ) (z : Fin (g + 1) → ℂ) :
    matrixComplexMultisetDef_5 s (τ + Matrix.single 0 0 (k : ℂ)) α z =
      exp (-(Real.pi * I * k * α 0 * (1 + α 0))) *
        matrixComplexMultisetDef_5 s τ α (fun j => z j + (Pi.single 0 ((k : ℂ) / 2 + k * α 0) : Fin (g + 1) → ℂ) j) := by
  unfold matrixComplexMultisetDef_5
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [matrix_complex_lem_44]
  ring

private lemma exp_eq_lem_80 {M : ℕ} (hM : 0 < M) (E : ℤ) :
    auxDef_11426 M ^ (E % (8 * M ^ 2 : ℕ)).toNat = exp (2 * Real.pi * I / (8 * M ^ 2) * E) := by
  have hD : ((8 * M ^ 2 : ℕ) : ℤ) ≠ 0 := by positivity
  have hk : (((E % (8 * M ^ 2 : ℕ)).toNat : ℕ) : ℤ) = E % (8 * M ^ 2 : ℕ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hD)
  have h_step_22929 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  generalize hn : (E % (8 * M ^ 2 : ℕ)).toNat = n at hk ⊢
  have hE : (E : ℂ) = (n : ℂ) + ((8 * M ^ 2 : ℕ) : ℂ) * ((E / (8 * M ^ 2 : ℕ) : ℤ) : ℂ) := by
    have h := Int.emod_add_mul_ediv E (8 * M ^ 2 : ℕ)
    rw [← hk] at h
    exact_mod_cast h.symm
  rw [auxDef_11426, ← Complex.exp_nat_mul, hE]
  have h : 2 * (Real.pi : ℂ) * I / (8 * M ^ 2) * ((n : ℂ) + ((8 * M ^ 2 : ℕ) : ℂ) * ((E / (8 * M ^ 2 : ℕ) : ℤ) : ℂ)) =
      n * (2 * Real.pi * I / (8 * M ^ 2)) + ((E / (8 * M ^ 2 : ℕ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    push_cast
    field_simp
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private def auxDef_5641 (M h : ℕ) (k : ℤ) (c : aux_sym_10374 (g + 1) M) : ℕ :=
  ((4 * k * ((c.1 0 : ℕ) : ℤ) * (M + ((c.1 0 : ℕ) : ℤ)) +
    8 * M * ((c.1 0 : ℕ) : ℤ) * ((((c.2 0 : ℕ) : ℤ) - (k * ((c.1 0 : ℕ) : ℤ) + k * h)) / M)) %
      (8 * M ^ 2 : ℕ)).toNat

private lemma matrix_complex_eq_of_multiset_lem {M h : ℕ} (hM : 0 < M) (hh : M = 2 * h) (k : ℤ)
    (s : Multiset (Fin (g + 1))) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (c : aux_sym_10374 (g + 1) M) :
    matrixComplexMultisetDef_6 s M τ 0 c = auxDef_11426 M ^ auxDef_5641 M h k c *
      matrixComplexMultisetDef_6 s M (τ + Matrix.single 0 0 (k : ℂ)) 0
        (auxDef_1640 hM (fun a => k * ((a : ℕ) : ℤ) + k * (h : ℤ)) c) := by
  set a₀ : ℤ := ((c.1 0 : ℕ) : ℤ) with ha₀
  set b₀ : ℤ := ((c.2 0 : ℕ) : ℤ) with hb₀
  set q₀ : ℤ := (b₀ - (k * a₀ + k * h)) / M with hq₀
  have h_step_22929 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h_step_29749 : (M : ℂ) = 2 * h := by exact_mod_cast hh
  have h_step_15177 : (h : ℂ) ≠ 0 := by
    have : h ≠ 0 := by omega
    exact_mod_cast this
  have h_step_13128 : ((c.1 0 : ℕ) : ℂ) = (a₀ : ℂ) := by simp [ha₀]
  have h_step_35629 : ((c.2 0 : ℕ) : ℂ) = (b₀ : ℂ) := by simp [hb₀]
  have hr : ((auxDef_9539 hM (b₀ - (k * a₀ + k * h)) : ℕ) : ℂ) = b₀ - (k * a₀ + k * h) - M * q₀ := by
    have h1 := aux_eq_lem_14316 hM (b₀ - (k * a₀ + k * h))
    have h2 := Int.emod_add_mul_ediv (b₀ - (k * a₀ + k * h)) M
    have h3 : ((auxDef_9539 hM (b₀ - (k * a₀ + k * h)) : ℕ) : ℤ) = b₀ - (k * a₀ + k * h) - M * q₀ := by
      rw [h1, hq₀]
      linarith
    exact_mod_cast h3
  have hz : (fun j => ((0 : Fin (g + 1) → ℂ) j +
      (((auxDef_1640 hM (fun a => k * ((a : ℕ) : ℤ) + k * (h : ℤ)) c).2 j : ℕ) : ℂ) / M) +
        (Pi.single 0 ((k : ℂ) / 2 + k * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ)) : Fin (g + 1) → ℂ) j) =
      fun j => ((0 : Fin (g + 1) → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) + ((Pi.single 0 (-q₀) : Fin (g + 1) → ℤ) j : ℂ) := by
    funext j
    by_cases hj : j = 0
    · subst hj
      rw [aux_lem_23441, Function.update_self, hr]
      simp only [Pi.zero_apply, Pi.single_eq_same, zero_add]
      push_cast
      simp only [h_step_13128, h_step_35629]
      rw [h_step_29749]
      field_simp
      ring
    · rw [aux_lem_23441, Function.update_of_ne hj]
      simp [Pi.single_eq_of_ne hj]
  have h_step_7688 : matrixComplexMultisetDef_6 s M (τ + Matrix.single 0 0 (k : ℂ)) 0
      (auxDef_1640 hM (fun a => k * ((a : ℕ) : ℤ) + k * (h : ℤ)) c) =
      exp (-(Real.pi * I * k * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * (1 + ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ)))) *
        (exp (2 * Real.pi * I * ∑ j, ((((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) * ((Pi.single 0 (-q₀) : Fin (g + 1) → ℤ) j : ℂ)) *
          matrixComplexMultisetDef_6 s M τ 0 c) := by
    rw [matrixComplexMultisetDef_6, aux_eq_lem_674, matrix_complex_of_multiset_lem, hz, complex_exp_of_matrix_lem_16]
    rfl
  rw [h_step_7688, auxDef_5641, exp_eq_lem_80 hM, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add]
  convert (one_mul (matrixComplexMultisetDef_6 s M τ 0 c)).symm using 2
  convert Complex.exp_zero using 2
  rw [Finset.sum_eq_single (0 : Fin (g + 1)) (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp only [Pi.single_eq_same]
  push_cast
  simp only [h_step_13128]
  field_simp
  ring

private lemma eq_of_complex_lem_1052 (x : optionDef_95 g → ℂ) (t : ℂ) (p : auxDef_8359 g) :
    matrixDef_67 (x + Pi.single (some p) t) = matrixDef_67 x + t • matrixComplexDef_129 p := by
  simp only [matrixDef_67, matrixComplexSumDef_14, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

private def auxDef_939 : auxDef_8359 (g + 1) := ⟨(0, 0), le_rfl⟩

private lemma matrix_complex_eq_lem_30 (k : ℤ) :
    ((k : ℂ) / 2) • matrixComplexDef_129 (auxDef_939 (g := g)) = Matrix.single 0 0 (k : ℂ) := by
  ext i j
  simp only [matrixComplexDef_129, auxDef_939, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply,
    smul_eq_mul]
  split_ifs <;> ring

private lemma matrix_complex_lem_22 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : AuxNs1421 τ) (k : ℤ) :
    AuxNs1421 (τ + Matrix.single 0 0 (k : ℂ)) := by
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

theorem matrix_complex_eq_lem_13 {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (k : ℤ) :
    ∃ Γ : AuxStruct158 (g + 1) M, ∀ τ, Γ.act τ = τ + Matrix.single 0 0 (k : ℂ) := by
  obtain ⟨q, hq⟩ := h4
  have hh : M = 2 * (2 * q) := by omega
  have aux_sym_2439 : 0 < q := by omega
  have hM2 : M / 2 = 2 * q := by omega
  have h_step_35330 : M / 4 = q := by omega
  refine ⟨{
    map := fun x => x + Pi.single (some auxDef_939) ((k : ℂ) / 2)
    contDiffOn := (contDiff_id.add contDiff_const).contDiffOn
    mapsTo := fun x hx => by
      change AuxNs1421 (matrixDef_67 x) at hx
      change AuxNs1421 (matrixDef_67 (x + Pi.single (some auxDef_939) ((k : ℂ) / 2)))
      rw [eq_of_complex_lem_1052, matrix_complex_eq_lem_30]
      exact matrix_complex_lem_22 hx k
    surjOn := fun y hy => by
      change AuxNs1421 (matrixDef_67 y) at hy
      refine ⟨y + Pi.single (some auxDef_939) (((-k : ℤ) : ℂ) / 2), ?_, ?_⟩
      · change AuxNs1421 (matrixDef_67 (y + Pi.single (some auxDef_939) (((-k : ℤ) : ℂ) / 2)))
        rw [eq_of_complex_lem_1052, matrix_complex_eq_lem_30]
        exact matrix_complex_lem_22 hy (-k)
      · change y + Pi.single (some auxDef_939) (((-k : ℤ) : ℂ) / 2) +
          Pi.single (some auxDef_939) ((k : ℂ) / 2) = y
        rw [add_assoc, ← Pi.single_add]
        push_cast
        rw [neg_div, neg_add_cancel, Pi.single_zero, add_zero]
    act := fun τ => τ + Matrix.single 0 0 (k : ℂ)
    factor := fun _ => 1
    fld_2967 := fun x => by
      rw [eq_of_complex_lem_1052, matrix_complex_eq_lem_30]
    map_none := fun x => by simp
    aux_sym_4023 := fun _ _ => one_ne_zero
    perm := auxDef_1640 hM (fun a => k * ((a : ℕ) : ℤ) + k * ((2 * q : ℕ) : ℤ))
    fld_424 := auxDef_1640 two_pos (fun s => k * ((s : ℕ) : ℤ))
    exponent := auxDef_5641 M (2 * q) k
    fld_377 := 0
    fld_849 := 0
    fld_809 := fun a s ha j => by
      refine ⟨(ha j).1, ?_⟩
      rw [aux_lem_23441, aux_lem_23441]
      by_cases hj : j = 0
      · subst hj
        rw [Function.update_self, Function.update_self, hM2, h_step_35330]
        have ha0 := (ha 0).1
        have aux_sym_989 := (ha 0).2
        rw [hM2, h_step_35330] at ha0 aux_sym_989
        have h_step_27332 : ((a.1 0 : ℕ) : ℤ) % (2 * q) = ((s.1 0 : ℕ) : ℤ) * q := by exact_mod_cast ha0
        have h_step_1158 : ((a.2 0 : ℕ) : ℤ) % (2 * q) = ((s.2 0 : ℕ) : ℤ) * q := by exact_mod_cast aux_sym_989
        apply Nat.cast_injective (R := ℤ)
        push_cast
        rw [aux_eq_lem_14316, aux_eq_lem_14316]
        have hdvd : (2 * (q : ℤ)) ∣ (M : ℤ) := ⟨2, by rw [hq]; push_cast; ring⟩
        rw [Int.emod_emod_of_dvd _ hdvd]
        have hA := Int.emod_add_mul_ediv ((a.1 0 : ℕ) : ℤ) (2 * q)
        have hB := Int.emod_add_mul_ediv ((a.2 0 : ℕ) : ℤ) (2 * q)
        rw [h_step_27332] at hA
        rw [h_step_1158] at hB
        have e : ((a.2 0 : ℕ) : ℤ) - (k * ((a.1 0 : ℕ) : ℤ) + k * (2 * q)) =
            q * (((s.2 0 : ℕ) : ℤ) - k * ((s.1 0 : ℕ) : ℤ)) +
              2 * q * (((a.2 0 : ℕ) : ℤ) / (2 * q) - k * (((a.1 0 : ℕ) : ℤ) / (2 * q)) - k) := by
          linear_combination -hB + k * hA
        rw [e, Int.add_mul_emod_self_left, show (2 * (q : ℤ)) = q * 2 by ring,
          Int.mul_emod_mul_of_pos _ _ (by exact_mod_cast aux_sym_2439), mul_comm]
        norm_num
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact (ha j).2
    fld_1841 := fun a b hab j => by
      refine ⟨(hab j).1, ?_⟩
      rw [aux_lem_23441, aux_lem_23441]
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
        rw [aux_eq_lem_14316, aux_eq_lem_14316, Int.emod_emod_of_dvd _ hdvd,
          Int.emod_emod_of_dvd _ hdvd]
        exact h3
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact (hab j).2
    aux_sym_3965 := fun τ _ a => by
      rw [matrixComplexDef_138, matrixComplexDef_138, eq_of_matrix_complex_lem_196, eq_of_matrix_complex_lem_196,
        matrix_complex_eq_of_multiset_lem hM hh k 0 τ a, mul_one]
    aux_sym_10466 := fun τ _ E => by
      have hA : (Matrix.of fun i j => matrixComplexMultisetDef_6 {j} M τ 0 (E i)) = Matrix.of fun i j =>
          auxDef_11426 M ^ auxDef_5641 M (2 * q) k (E i) *
            matrixComplexMultisetDef_6 {j} M (τ + Matrix.single 0 0 (k : ℂ)) 0
              (auxDef_1640 hM (fun a => k * ((a : ℕ) : ℤ) + k * ((2 * q : ℕ) : ℤ)) (E i)) := by
        ext i j
        exact matrix_complex_eq_of_multiset_lem hM hh k {j} τ (E i)
      simp only [matrixDetComplexDef_47]
      rw [hA]
      refine (Matrix.det_mul_column (fun i => auxDef_11426 M ^ auxDef_5641 M (2 * q) k (E i))
        (Matrix.of fun i j => matrixComplexMultisetDef_6 {j} M (τ + Matrix.single 0 0 (k : ℂ)) 0
          (auxDef_1640 hM (fun a => k * ((a : ℕ) : ℤ) + k * ((2 * q : ℕ) : ℤ)) (E i)))).trans ?_
      rw [Finset.prod_pow_eq_pow_sum, zero_add, one_pow, mul_one]
      rfl
    det_linear_map_fld := fun x => by
      rw [fderiv_add_const, fderiv_fun_id]
      simp }, fun _ => rfl⟩

end aux_sym_5167.aux_sym_6953
