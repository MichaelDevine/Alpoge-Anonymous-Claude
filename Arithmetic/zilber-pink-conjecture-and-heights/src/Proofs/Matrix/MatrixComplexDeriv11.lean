module
public import Proofs.Matrix.MatrixComplexFinsetEq2
public import Proofs.Matrix.MatrixComplexDerivEq
public import Proofs.Matrix.MatrixComplexExp7
public import Proofs.Matrix.MatrixComplexExp6
public import Proofs.Matrix.MatrixDetLinearMap12

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

def auxDef_1168 (M : ℕ) [NeZero M] : Equiv.Perm (aux_sym_10374 (g + 1) M) where
  toFun c := (Function.update c.1 0 (-c.2 0), Function.update c.2 0 (c.1 0))
  invFun c := (Function.update c.1 0 (c.2 0), Function.update c.2 0 (-c.1 0))
  left_inv c := by simp
  right_inv c := by simp

private lemma aux_lem_1958 {M : ℕ} [NeZero M] (x : Fin M) :
    (((-x : Fin M) : ℕ) : ℤ) ≡ -((x : ℕ) : ℤ) [ZMOD M] := by
  rw [Fin.val_neg', Int.natCast_mod]
  have hx : (x : ℕ) ≤ M := x.isLt.le
  refine (Int.mod_modEq _ _).trans ((Int.modEq_iff_dvd).2 ⟨-1, ?_⟩)
  push_cast [hx]
  ring

private lemma aux_eq_lem_4288 {M : ℕ} {x y : Fin M} (h : ((x : ℕ) : ℤ) ≡ ((y : ℕ) : ℤ) [ZMOD M]) : x = y := by
  have hx := x.isLt
  have hy := y.isLt
  unfold Int.ModEq at h
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
  exact Fin.ext (by exact_mod_cast h)

private lemma aux_eq_lem_12873 (x : Fin 2) : -x = x := by
  fin_cases x <;> rfl

private lemma aux_eq_lem_6942 {M x y s : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (hs : s < 2)
    (hxy : (x : ℤ) ≡ -(y : ℤ) [ZMOD M]) (hy : y % (M / 2) = s * (M / 4)) : x % (M / 2) = s * (M / 4) := by
  obtain ⟨m, rfl⟩ := h4
  have h2 : 4 * m / 2 = 2 * m := by omega
  have h_step_6129 : 4 * m / 4 = m := by omega
  rw [h2, h_step_6129] at hy ⊢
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

private lemma aux_eq_lem_1056 {M x y : ℕ} (h2 : 2 ∣ M) (hxy : (x : ℤ) ≡ -(y : ℤ) [ZMOD M]) :
    x % 2 = y % 2 := by
  have hx2 : (x : ℤ) ≡ -(y : ℤ) [ZMOD 2] := Int.ModEq.of_dvd (by exact_mod_cast h2) hxy
  have hneg : -(y : ℤ) ≡ (y : ℤ) [ZMOD 2] := (Int.modEq_iff_dvd).2 ⟨y, by ring⟩
  have := hx2.trans hneg
  unfold Int.ModEq at this
  omega

theorem aux_lem_27448 {M : ℕ} [NeZero M] (h4 : 4 ∣ M) {c : aux_sym_10374 (g + 1) M}
    {s : aux_sym_10374 (g + 1) 2} (h : auxDef_11568 c s) : auxDef_11568 (auxDef_1168 M c) (auxDef_1168 2 s) := by
  intro j
  by_cases hj : j = 0
  · subst hj
    refine ⟨?_, ?_⟩
    · simp only [auxDef_1168, Equiv.coe_fn_mk, Function.update_self, aux_eq_lem_12873]
      exact aux_eq_lem_6942 (NeZero.pos M) h4 (s.2 0).isLt (aux_lem_1958 _) (h 0).2
    · simpa [auxDef_1168] using (h 0).1
  · simpa [auxDef_1168, Function.update_of_ne hj] using h j

theorem aux_lem_1100 {M : ℕ} [NeZero M] (h2 : 2 ∣ M) {c c' : aux_sym_10374 (g + 1) M}
    (h : auxDef_4810 c c') : auxDef_4810 (auxDef_1168 M c) (auxDef_1168 M c') := by
  intro j
  by_cases hj : j = 0
  · subst hj
    refine ⟨?_, ?_⟩
    · simp only [auxDef_1168, Equiv.coe_fn_mk, Function.update_self]
      rw [aux_eq_lem_1056 h2 (aux_lem_1958 _), aux_eq_lem_1056 h2 (aux_lem_1958 _)]
      exact (h 0).2
    · simpa [auxDef_1168] using (h 0).1
  · simpa [auxDef_1168, Function.update_of_ne hj] using h j

private lemma complex_lem_333 (M a b k : ℕ) [NeZero M] :
    auxDef_11426 M ^ (8 * a * b + 8 * M * k) =
      cexp (2 * Real.pi * I * (((a : ℝ) / M : ℝ) : ℂ) * (((b : ℝ) / M : ℝ) : ℂ)) * cexp (2 * Real.pi * I / M) ^ k := by
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [auxDef_11426, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

private lemma eq_of_matrix_complex_lem_257 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (t : ℂ) (v : Fin (g + 1) → ℂ) :
    matrixComplexDef_208 τ (t • v) = t • matrixComplexDef_208 τ v := by
  funext i
  simp only [matrixComplexDef_208, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private def auxDef_433 {M : ℕ} (c : aux_sym_10374 (g + 1) M) : Fin (g + 1) → ℤ :=
  Function.update (fun j => ((c.1 j : ℕ) : ℤ)) 0 (-((c.2 0 : ℕ) : ℤ))

private def auxDef_10339 {M : ℕ} (c : aux_sym_10374 (g + 1) M) : Fin (g + 1) → ℤ :=
  Function.update (fun j => ((c.2 j : ℕ) : ℤ)) 0 ((c.1 0 : ℕ) : ℤ)

private lemma complex_of_matrix_lem_70 {M : ℕ} [NeZero M]
    {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : AuxNs1421 τ) (c : aux_sym_10374 (g + 1) M)
    (ζ : Fin (g + 1) → ℂ) :
    matrixComplexMultisetDef_5 0 τ (fun j => ((c.1 j : ℕ) : ℝ) / M) (fun j => ζ j + ((c.2 j : ℕ) : ℂ) / M) =
      matrixComplexDef_68 τ * cexp (-Real.pi * I * ζ 0 ^ 2 / τ 0 0) *
        cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)) *
        matrixComplexMultisetDef_5 0 (matrixComplexDef_99 τ) (fun j => (auxDef_433 c j : ℝ) / M)
          (fun j => matrixComplexDef_208 τ ζ j + (auxDef_10339 c j : ℂ) / M) := by
  have h := of_matrix_complex_lem_100 hτ (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => ((c.2 j : ℕ) : ℝ) / M) ζ
  have e1 : (fun j => ζ j + ((c.2 j : ℕ) : ℂ) / M) = fun j => ζ j + ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
    funext j
    push_cast
    ring
  have e2 : Function.update (fun j => ((c.1 j : ℕ) : ℝ) / M) 0 (-(((c.2 0 : ℕ) : ℝ) / M)) =
      fun j => (auxDef_433 c j : ℝ) / M := by
    funext j
    by_cases hj : j = 0
    · subst hj
      simp [auxDef_433, neg_div]
    · simp [auxDef_433, Function.update_of_ne hj]
  have aux_sym_7858 : (fun j => matrixComplexDef_208 τ ζ j +
      ((Function.update (fun j => ((c.2 j : ℕ) : ℝ) / M) 0 (((c.1 0 : ℕ) : ℝ) / M) j : ℝ) : ℂ)) =
      fun j => matrixComplexDef_208 τ ζ j + (auxDef_10339 c j : ℂ) / M := by
    funext j
    by_cases hj : j = 0
    · subst hj
      simp [auxDef_10339]
    · simp [auxDef_10339, Function.update_of_ne hj]
  rw [e1, h, e2, aux_sym_7858]

private lemma aux_eq_lem_5235 {M : ℕ} [NeZero M] (c : aux_sym_10374 (g + 1) M)
    (c' : aux_sym_10374 (g + 1) M)
    (h : ∀ j, ((c'.1 j : ℕ) : ℤ) ≡ auxDef_433 c j [ZMOD M] ∧ ((c'.2 j : ℕ) : ℤ) ≡ auxDef_10339 c j [ZMOD M]) :
    c' = auxDef_1168 M c := by
  refine Prod.ext (funext fun j => aux_eq_lem_4288 ?_) (funext fun j => aux_eq_lem_4288 ?_)
  · refine (h j).1.trans ?_
    by_cases hj : j = 0
    · subst hj
      simpa [auxDef_433, auxDef_1168] using (aux_lem_1958 (c.2 0)).symm
    · simp [auxDef_433, auxDef_1168, Function.update_of_ne hj]
  · refine (h j).2.trans ?_
    by_cases hj : j = 0
    · subst hj
      simp [auxDef_10339, auxDef_1168]
    · simp [auxDef_10339, auxDef_1168, Function.update_of_ne hj]

private lemma aux_lem_24135 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : AuxNs1421 τ) :
    AuxNs1421 (matrixComplexDef_99 τ) := by
  have h_step_31128 : τ 0 0 ≠ 0 := by
    intro h0
    have := hτ.2.diag_pos (i := 0)
    simp [h0] at this
  rw [← eq_of_matrix_complex_lem_295 h_step_31128]
  exact of_matrix_complex_lem_95 aux_mem_lem_713 hτ

private lemma complex_deriv_of_matrix_lem_21 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (v : Fin (g + 1) → ℂ) :
    HasDerivAt (fun t : ℂ => cexp (-Real.pi * I * (t • v) 0 ^ 2 / τ 0 0)) 0 0 := by
  have h := ((((hasDerivAt_id (0 : ℂ)).mul_const (v 0)).pow 2).const_mul (-Real.pi * I)).div_const (τ 0 0) |>.cexp
  convert h using 1
  · funext t
    simp [mul_assoc]
  · simp

theorem matrix_complex_eq_lem_50 {M : ℕ} [NeZero M] :
    ∃ e : aux_sym_10374 (g + 1) M → ℕ, ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, AuxNs1421 τ → ∀ c,
      matrixComplexMultisetDef_6 0 M τ 0 c =
        auxDef_11426 M ^ e c * matrixComplexDef_68 τ * matrixComplexMultisetDef_6 0 M (matrixComplexDef_99 τ) 0 (auxDef_1168 M c) ∧
      ∀ j, matrixComplexMultisetDef_6 {j} M τ 0 c = auxDef_11426 M ^ e c * matrixComplexDef_68 τ *
        ∑ k, matrixComplexDef_208 τ (Pi.single j 1) k * matrixComplexMultisetDef_6 {k} M (matrixComplexDef_99 τ) 0 (auxDef_1168 M c) := by
  have hx := fun c : aux_sym_10374 (g + 1) M =>
    matrix_complex_exists_lem_7 (NeZero.pos M) (auxDef_433 c) (auxDef_10339 c)
  choose c' k hcong heq using hx
  have hc' : ∀ c, c' c = auxDef_1168 M c := fun c => aux_eq_lem_5235 c (c' c) (hcong c)
  refine ⟨fun c => 8 * (c.1 0 : ℕ) * (c.2 0 : ℕ) + 8 * M * k c, fun τ hτ c => ⟨?_, fun j => ?_⟩⟩
  · have h := complex_of_matrix_lem_70 hτ c 0
    have aux_sym_6589 : matrixComplexDef_208 τ 0 = 0 := by
      funext i
      simp [matrixComplexDef_208]
    rw [aux_sym_6589, heq c 0 (matrixComplexDef_99 τ) 0, hc'] at h
    rw [matrixComplexMultisetDef_6, h, complex_lem_333, matrixComplexMultisetDef_6]
    simp
    ring
  · have hτ' := aux_lem_24135 hτ
    have hf := complex_deriv_of_matrix_lem_17 0 hτ (fun i => ((c.1 i : ℕ) : ℝ) / M)
      (fun i => ((c.2 i : ℕ) : ℂ) / M) (Pi.single j 1) 0
    have hH := complex_deriv_of_matrix_lem_17 0 hτ' (fun i => (auxDef_433 c i : ℝ) / M)
      (fun i => (auxDef_10339 c i : ℂ) / M) (matrixComplexDef_208 τ (Pi.single j 1)) 0
    have hh := ((complex_deriv_of_matrix_lem_21 τ (Pi.single j 1)).mul hH).const_mul (matrixComplexDef_68 τ *
      cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)))
    have h_step_55675 : (fun t : ℂ => matrixComplexMultisetDef_5 0 τ (fun i => ((c.1 i : ℕ) : ℝ) / M)
        ((fun i => ((c.2 i : ℕ) : ℂ) / M) + t • Pi.single j 1)) = fun t => matrixComplexDef_68 τ *
          cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)) *
          (cexp (-Real.pi * I * (t • (Pi.single j 1 : Fin (g + 1) → ℂ)) 0 ^ 2 / τ 0 0) *
            matrixComplexMultisetDef_5 0 (matrixComplexDef_99 τ) (fun i => (auxDef_433 c i : ℝ) / M)
              ((fun i => (auxDef_10339 c i : ℂ) / M) + t • matrixComplexDef_208 τ (Pi.single j 1))) := by
      funext t
      have h := complex_of_matrix_lem_70 hτ c (t • Pi.single j 1)
      have e1 : (fun i => ((c.2 i : ℕ) : ℂ) / M) + t • Pi.single j 1 =
          fun i => (t • (Pi.single j 1 : Fin (g + 1) → ℂ)) i + ((c.2 i : ℕ) : ℂ) / M := by
        funext i
        simp only [Pi.add_apply]
        ring
      have e2 : (fun i => (auxDef_10339 c i : ℂ) / M) + t • matrixComplexDef_208 τ (Pi.single j 1) =
          fun i => matrixComplexDef_208 τ (t • Pi.single j 1) i + (auxDef_10339 c i : ℂ) / M := by
        funext i
        rw [eq_of_matrix_complex_lem_257]
        simp only [Pi.add_apply]
        ring
      rw [e1, e2, h]
      ring
    rw [h_step_55675] at hf
    have hd := hf.unique hh
    simp only [smul_eq_mul, zero_mul, Pi.smul_apply, zero_smul, add_zero, Multiset.cons_zero, Pi.single_apply,
      ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_pow two_ne_zero, neg_mul, zero_div,
      mul_zero, Complex.exp_zero] at hd
    have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hs : ∀ (a : ℂ) (u v : Fin (g + 1) → ℂ), ∑ x, u x * (a * v x) = a * ∑ x, u x * v x := fun a u v => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hk : ∀ x, matrixComplexMultisetDef_5 {x} (matrixComplexDef_99 τ) (fun i => (auxDef_433 c i : ℝ) / M)
        (fun i => (auxDef_10339 c i : ℂ) / M) =
          cexp (2 * Real.pi * I / M) ^ k c * matrixComplexMultisetDef_6 {x} M (matrixComplexDef_99 τ) 0 (auxDef_1168 M c) :=
      fun x => by
        rw [← hc', ← heq]
        simp
    have hl : matrixComplexMultisetDef_6 {j} M τ 0 c = matrixComplexMultisetDef_5 {j} τ (fun i => ((c.1 i : ℕ) : ℝ) / M)
        (fun i => ((c.2 i : ℕ) : ℂ) / M) := by
      simp [matrixComplexMultisetDef_6]
    rw [zero_add, mul_left_comm] at hd
    rw [hl, mul_left_cancel₀ h2 hd]
    simp only [hk, hs]
    rw [complex_lem_333]
    push_cast
    ring

end aux_sym_5167.aux_sym_6953
