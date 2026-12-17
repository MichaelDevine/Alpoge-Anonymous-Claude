import Mathlib
import Proofs.Derivation.DerivationMvpolyPoly28
import Proofs.Matrix.MatrixLinearMapComplex18
import Proofs.Topology.ComplexFilterDistLt
import Proofs.Matrix.MatrixComplexAnalytic5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.I.AuxNs4471

open Metric Filter Topology
open scoped MatrixGroups

noncomputable section

def aux_sym_5055 {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) (α : ℂ → Fin n → ℂ) : ℂ → ℂ :=
  fun u => AuxNs3026 θ (α u i) (α u k)

def aux_sym_10258 (g : SL(2, ℤ)) : ℝ :=
  |((g 0 0 : ℤ) : ℝ)| + |((g 0 1 : ℤ) : ℝ)| + |((g 1 0 : ℤ) : ℝ)| + |((g 1 1 : ℤ) : ℝ)|

theorem aux_le_lem_6664 (g : SL(2, ℤ)) : 0 ≤ aux_sym_10258 g := by unfold aux_sym_10258; positivity

theorem complex_norm_le_lem_84 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z w : ℂ, ‖AuxNs5395 θ z w‖ ≤ K * (1 + ‖z‖) ^ 2 * (1 + ‖w‖) ^ 2 := by
  set T : ℝ := ∑ m : Fin 3, ∑ j : Fin 3, ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖ with hT
  have aux_sym_4786 : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨6 * T, by positivity, fun z w => ?_⟩
  have h_step_18726 := norm_nonneg z
  have hw0 := norm_nonneg w
  have aux_sym_6589 : ∀ m : Fin 3, ‖(![z ^ 2, -2 * z, 1] : Fin 3 → ℂ) m‖ ≤ 2 * (1 + ‖z‖) ^ 2 := by
    intro m
    fin_cases m
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, norm_pow]; nlinarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, norm_mul, norm_neg,
        Complex.norm_ofNat]; nlinarith
    · simp only [Fin.reduceFinMk, Matrix.cons_val, norm_one]; nlinarith
  have h_step_7003 : ∀ j : Fin 3, ‖complexSumDef_48 θ ![z ^ 2, -2 * z, 1] j‖ ≤ 2 * (1 + ‖z‖) ^ 2 * T := by
    intro j
    calc ‖complexSumDef_48 θ ![z ^ 2, -2 * z, 1] j‖
        ≤ ∑ m : Fin 3, ‖(![z ^ 2, -2 * z, 1] : Fin 3 → ℂ) m * ((θ (Pi.single m 1) j : ℚ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m : Fin 3, 2 * (1 + ‖z‖) ^ 2 * ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖ := by
          gcongr with m
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (aux_sym_6589 m) (norm_nonneg _)
      _ = 2 * (1 + ‖z‖) ^ 2 * ∑ m : Fin 3, ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖ := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (1 + ‖z‖) ^ 2 * T := by
          gcongr
          exact Finset.sum_le_sum fun m _ =>
            Finset.single_le_sum (f := fun j => ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  set p := complexSumDef_48 θ ![z ^ 2, -2 * z, 1] with hp
  have e : AuxNs5395 θ z w = p 0 + p 1 * w + p 2 * w ^ 2 := rfl
  rw [e]
  have h0 := h_step_7003 0
  have h1 := h_step_7003 1
  have h2 := h_step_7003 2
  have hA : 0 ≤ 2 * (1 + ‖z‖) ^ 2 * T := by positivity
  calc ‖p 0 + p 1 * w + p 2 * w ^ 2‖ ≤ ‖p 0‖ + ‖p 1‖ * ‖w‖ + ‖p 2‖ * ‖w‖ ^ 2 := by
        calc _ ≤ ‖p 0 + p 1 * w‖ + ‖p 2 * w ^ 2‖ := norm_add_le _ _
          _ ≤ ‖p 0‖ + ‖p 1 * w‖ + ‖p 2 * w ^ 2‖ := by gcongr; exact norm_add_le _ _
          _ = _ := by rw [norm_mul, norm_mul, norm_pow]
    _ ≤ 2 * (1 + ‖z‖) ^ 2 * T + 2 * (1 + ‖z‖) ^ 2 * T * ‖w‖ +
          2 * (1 + ‖z‖) ^ 2 * T * ‖w‖ ^ 2 := by gcongr
    _ ≤ 6 * T * (1 + ‖z‖) ^ 2 * (1 + ‖w‖) ^ 2 := by
        have hx : 1 + ‖w‖ + ‖w‖ ^ 2 ≤ 3 * (1 + ‖w‖) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hx hA]

theorem complex_norm_le_lem_68 (g : SL(2, ℤ)) (z : ℂ) :
    (1 + ‖aux_sym_1354 g z‖) * ‖(g 1 0 : ℂ) * z + (g 1 1 : ℂ)‖ ≤ aux_sym_10258 g * (1 + ‖z‖) := by
  set D := (g 1 0 : ℂ) * z + (g 1 1 : ℂ) with hD
  set N := (g 0 0 : ℂ) * z + (g 0 1 : ℂ) with hN
  have hm : aux_sym_1354 g z = N / D := rfl
  have h1 : ‖aux_sym_1354 g z‖ * ‖D‖ ≤ ‖N‖ := by
    rw [hm, norm_div]
    rcases eq_or_ne ‖D‖ 0 with h | h
    · rw [h]; simp
    · rw [div_mul_cancel₀ _ h]
  have h_step_16038 : ‖N‖ ≤ |((g 0 0 : ℤ) : ℝ)| * ‖z‖ + |((g 0 1 : ℤ) : ℝ)| := by
    calc ‖N‖ ≤ ‖(g 0 0 : ℂ) * z‖ + ‖((g 0 1 : ℤ) : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  have h_step_46571 : ‖D‖ ≤ |((g 1 0 : ℤ) : ℝ)| * ‖z‖ + |((g 1 1 : ℤ) : ℝ)| := by
    calc ‖D‖ ≤ ‖(g 1 0 : ℂ) * z‖ + ‖((g 1 1 : ℤ) : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  have a1 := abs_nonneg ((g 0 0 : ℤ) : ℝ)
  have a2 := abs_nonneg ((g 0 1 : ℤ) : ℝ)
  have a3 := abs_nonneg ((g 1 0 : ℤ) : ℝ)
  have aux_sym_6438 := abs_nonneg ((g 1 1 : ℤ) : ℝ)
  have hz := norm_nonneg z
  unfold aux_sym_10258
  nlinarith

theorem norm_le_of_complex_lem_71 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) {K : ℝ} (h_step_12842 : 0 ≤ K)
    (hK : ∀ z w : ℂ, ‖AuxNs5395 θ z w‖ ≤ K * (1 + ‖z‖) ^ 2 * (1 + ‖w‖) ^ 2) (g h : SL(2, ℤ))
    {z w : ℂ} (hz : z ∈ AuxNs14) (hw : w ∈ AuxNs14) :
    ‖AuxNs3026 θ (aux_sym_1354 g z) (aux_sym_1354 h w)‖ ≤
      K ^ 6 * (aux_sym_10258 g * (1 + ‖z‖)) ^ 12 * (aux_sym_10258 h * (1 + ‖w‖)) ^ 12 * ‖complexDef_647 z‖ * ‖complexDef_647 w‖ := by
  set Dg := (g 1 0 : ℂ) * z + (g 1 1 : ℂ)
  set aux_sym_5554 := (h 1 0 : ℂ) * w + (h 1 1 : ℂ)
  have e : ‖AuxNs3026 θ (aux_sym_1354 g z) (aux_sym_1354 h w)‖ =
      (‖AuxNs5395 θ (aux_sym_1354 g z) (aux_sym_1354 h w)‖ ^ 6 * ‖Dg‖ ^ 12 * ‖aux_sym_5554‖ ^ 12) * ‖complexDef_647 z‖ * ‖complexDef_647 w‖ := by
    simp only [AuxNs3026, AuxNs4069.complex_eq_lem_100 g hz, AuxNs4069.complex_eq_lem_100 h hw, norm_mul,
      norm_pow]
    ring
  have e2 : ‖AuxNs5395 θ (aux_sym_1354 g z) (aux_sym_1354 h w)‖ ^ 6 * ‖Dg‖ ^ 12 * ‖aux_sym_5554‖ ^ 12 ≤
      K ^ 6 * (aux_sym_10258 g * (1 + ‖z‖)) ^ 12 * (aux_sym_10258 h * (1 + ‖w‖)) ^ 12 := by
    have h1 := hK (aux_sym_1354 g z) (aux_sym_1354 h w)
    have h2 := complex_norm_le_lem_68 g z
    have h3 := complex_norm_le_lem_68 h w
    calc ‖AuxNs5395 θ (aux_sym_1354 g z) (aux_sym_1354 h w)‖ ^ 6 * ‖Dg‖ ^ 12 * ‖aux_sym_5554‖ ^ 12
        ≤ (K * (1 + ‖aux_sym_1354 g z‖) ^ 2 * (1 + ‖aux_sym_1354 h w‖) ^ 2) ^ 6 * ‖Dg‖ ^ 12 * ‖aux_sym_5554‖ ^ 12 := by
          gcongr
      _ = K ^ 6 * ((1 + ‖aux_sym_1354 g z‖) * ‖Dg‖) ^ 12 * ((1 + ‖aux_sym_1354 h w‖) * ‖aux_sym_5554‖) ^ 12 := by ring
      _ ≤ _ := by gcongr
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e2 (norm_nonneg _)) (norm_nonneg _)

theorem norm_exp_le_lem_42 {n : ℕ} (P : AuxStruct203 n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ AuxNs14, ∀ j : Fin n,
      ‖complexDef_647 (P.β u j)‖ ≤ C * Real.exp (-2 * Real.pi * ((P.e j : ℝ) * u.im)) := by
  obtain ⟨C, hC⟩ := aux_sym_1422.J.aux_lem_6848.2.2.1 P.aux_sym_3129 P.fld_2935
  refine ⟨max C 0, le_max_right _ _, fun u hu j => ?_⟩
  have hb := aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 P hu j
  have aux_sym_6739 := aux_sym_1422.P.AuxNs1651.of_complex_lem_466 P hu j
  have hφ := P.complex_dist_fld j (aux_sym_2758 u) (aux_sym_1422.P.AuxNs1651.complex_dist_mem_lem_9 hu)
  let τ : UpperHalfPlane := ⟨P.β u j, hb⟩
  have hΔ : complexDef_647 (P.β u j) = ModularForm.discriminant τ := by
    simp only [complexDef_647]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hb]
  have h1 := hC τ aux_sym_6739
  have hIm : (P.e j : ℝ) * u.im ≤ (P.β u j).im := by
    simp only [AuxStruct203.β, Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, add_zero]
    linarith [P.fld_2935]
  rw [hΔ]
  calc ‖ModularForm.discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im) := h1
    _ ≤ max C 0 * Real.exp (-2 * Real.pi * τ.im) := by gcongr; exact le_max_left _ _
    _ ≤ max C 0 * Real.exp (-2 * Real.pi * ((P.e j : ℝ) * u.im)) := by
        apply mul_le_mul_of_nonneg_left _ (le_max_right C 0)
        apply Real.exp_le_exp.mpr
        have hτ : τ.im = (P.β u j).im := rfl
        rw [hτ]
        nlinarith [Real.pi_pos]

theorem norm_le_of_complex_lem_12 {n : ℕ} (P : AuxStruct203 n) {u : ℂ} (hu : u ∈ AuxNs14) (j : Fin n) :
    ‖P.β u j‖ ≤ (P.e j : ℝ) * ‖u‖ + |P.B| := by
  have h := P.bound j (aux_sym_2758 u) (aux_sym_1422.P.AuxNs1651.complex_dist_mem_lem_9 hu)
  calc ‖P.β u j‖ ≤ ‖(P.e j : ℂ) * u‖ + ‖P.φ j (aux_sym_2758 u)‖ := norm_add_le _ _
    _ ≤ (P.e j : ℝ) * ‖u‖ + |P.B| := by
        rw [norm_mul, Complex.norm_natCast]
        gcongr
        exact h.trans (le_abs_self _)


theorem norm_exp_le_lem_28 {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) (γ : Fin n → SL(2, ℤ))
    (P : AuxStruct203 n) :
    ∃ K : ℝ, (∀ u ∈ AuxNs14, |u.re| ≤ 1 → ‖aux_sym_5055 θ i k (complexDef_44 γ P) u‖ ≤ K) ∧
      (1 ≤ P.e i → ∀ u ∈ AuxNs14, |u.re| ≤ 1 →
        ‖aux_sym_5055 θ i k (complexDef_44 γ P) u‖ ≤ K * Real.exp (-u.im)) := by
  obtain ⟨K1, h_step_44823, hK1⟩ := complex_norm_le_lem_84 θ
  obtain ⟨C, aux_sym_9176, hC⟩ := norm_exp_le_lem_42 P
  have h_step_26368 := aux_le_lem_6664 (γ i)
  have h_step_48636 := aux_le_lem_6664 (γ k)
  set Q : ℝ := K1 ^ 6 * aux_sym_10258 (γ i) ^ 12 * aux_sym_10258 (γ k) ^ 12 * C ^ 2 with hQ
  have h_step_17208 : 0 ≤ Q := by positivity
  set B' : ℝ := |P.B| with hB'
  have hB0 : 0 ≤ B' := abs_nonneg _
  set E : ℝ := (P.e i : ℝ) + (P.e k : ℝ) with hE
  set A : ℝ := 1 + B' + E with hA
  have aux_sym_5070 : (0 : ℝ) ≤ P.e i := Nat.cast_nonneg _
  have h_step_44514 : (0 : ℝ) ≤ P.e k := Nat.cast_nonneg _
  have h_step_37854 : 0 ≤ A := by positivity
  set K' : ℝ := Q * A ^ 24 * (Nat.factorial 24 : ℝ) * Real.exp 1 with hK'
  have h_step_21553 : 0 ≤ K' := by positivity
  set K0 : ℝ := Q * (1 + B') ^ 24 with hK0
  clear_value Q B' E A K' K0
  have base : ∀ u ∈ AuxNs14, ‖aux_sym_5055 θ i k (complexDef_44 γ P) u‖ ≤
      Q * ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 * Real.exp (-2 * Real.pi * (E * u.im)) := by
    intro u hu
    have hb := norm_le_of_complex_lem_71 θ h_step_44823 hK1 (γ i) (γ k) (aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 P hu i)
      (aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 P hu k)
    have hdi := hC u hu i
    have hdk := hC u hu k
    have e1 : aux_sym_5055 θ i k (complexDef_44 γ P) u = AuxNs3026 θ (aux_sym_1354 (γ i) (P.β u i)) (aux_sym_1354 (γ k) (P.β u k)) := rfl
    rw [e1]
    refine hb.trans ?_
    have aux_sym_4200 : Real.exp (-2 * Real.pi * (E * u.im)) =
        Real.exp (-2 * Real.pi * ((P.e i : ℝ) * u.im)) *
          Real.exp (-2 * Real.pi * ((P.e k : ℝ) * u.im)) := by
      rw [← Real.exp_add]; congr 1; rw [hE]; ring
    rw [aux_sym_4200]
    have hX : 0 ≤ K1 ^ 6 * (aux_sym_10258 (γ i) * (1 + ‖P.β u i‖)) ^ 12 *
        (aux_sym_10258 (γ k) * (1 + ‖P.β u k‖)) ^ 12 := by positivity
    calc K1 ^ 6 * (aux_sym_10258 (γ i) * (1 + ‖P.β u i‖)) ^ 12 * (aux_sym_10258 (γ k) * (1 + ‖P.β u k‖)) ^ 12 *
          ‖complexDef_647 (P.β u i)‖ * ‖complexDef_647 (P.β u k)‖
        ≤ K1 ^ 6 * (aux_sym_10258 (γ i) * (1 + ‖P.β u i‖)) ^ 12 * (aux_sym_10258 (γ k) * (1 + ‖P.β u k‖)) ^ 12 *
          (C * Real.exp (-2 * Real.pi * ((P.e i : ℝ) * u.im))) *
          (C * Real.exp (-2 * Real.pi * ((P.e k : ℝ) * u.im))) := by
          rw [mul_assoc _ ‖complexDef_647 (P.β u i)‖, mul_assoc _ (C * _)]
          apply mul_le_mul_of_nonneg_left _ hX
          exact mul_le_mul hdi hdk (norm_nonneg _) (by positivity)
      _ = _ := by rw [hQ]; ring
  have key : ∀ u ∈ AuxNs14, |u.re| ≤ 1 →
      (P.e i + P.e k = 0 → ‖aux_sym_5055 θ i k (complexDef_44 γ P) u‖ ≤ K0) ∧
        (1 ≤ P.e i + P.e k → ‖aux_sym_5055 θ i k (complexDef_44 γ P) u‖ ≤ K' * Real.exp (-u.im)) := by
    intro u hu aux_sym_8919
    have hy : 0 < u.im := hu
    have h_step_13830 : ‖u‖ ≤ 1 + u.im := by
      have h1 := Complex.norm_le_abs_re_add_abs_im u
      rw [abs_of_pos hy] at h1
      exact h1.trans (by linarith only [aux_sym_8919])
    have aux_sym_6026 := norm_le_of_complex_lem_12 P hu i
    have h_step_2843 := norm_le_of_complex_lem_12 P hu k
    rw [← hB'] at aux_sym_6026 h_step_2843
    have hu0 := norm_nonneg u
    have hb := base u hu
    constructor
    · intro h0
      have h1 : P.e i = 0 := by omega
      have h2 : P.e k = 0 := by omega
      have h_step_4308 : E = 0 := by rw [hE, h1, h2]; simp
      rw [h1] at aux_sym_6026
      rw [h2] at h_step_2843
      simp only [Nat.cast_zero, zero_mul, zero_add] at aux_sym_6026 h_step_2843
      rw [h_step_4308, zero_mul, mul_zero, Real.exp_zero, mul_one] at hb
      refine hb.trans ?_
      rw [hK0]
      apply mul_le_mul_of_nonneg_left _ h_step_17208
      calc ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 ≤ ((1 + B') * (1 + B')) ^ 12 := by
            apply pow_le_pow_left₀ (by positivity)
            exact mul_le_mul (by linarith only [aux_sym_6026]) (by linarith only [h_step_2843]) (by positivity)
              (by positivity)
        _ = (1 + B') ^ 24 := by ring
    · intro h1
      have aux_sym_4735 : 1 ≤ E := by
        rw [hE]; exact_mod_cast h1
      have hpi := Real.pi_gt_three
      have hfi : 1 + ‖P.β u i‖ ≤ A * (1 + u.im) := by
        rw [hA, hE]
        nlinarith only [aux_sym_6026, h_step_13830, aux_sym_5070, h_step_44514, hB0, hy, mul_nonneg hB0 hy.le, mul_nonneg h_step_44514 hy.le,
          mul_nonneg aux_sym_5070 hy.le]
      have h_step_40333 : 1 + ‖P.β u k‖ ≤ A * (1 + u.im) := by
        rw [hA, hE]
        nlinarith only [h_step_2843, h_step_13830, aux_sym_5070, h_step_44514, hB0, hy, mul_nonneg hB0 hy.le, mul_nonneg h_step_44514 hy.le,
          mul_nonneg aux_sym_5070 hy.le]
      have aux_sym_5406 : ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 ≤ A ^ 24 * (1 + u.im) ^ 24 := by
        calc ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 ≤
              ((A * (1 + u.im)) * (A * (1 + u.im))) ^ 12 := by
              apply pow_le_pow_left₀ (by positivity)
              exact mul_le_mul hfi h_step_40333 (by positivity) (by positivity)
          _ = A ^ 24 * (1 + u.im) ^ 24 := by ring
      have h_step_2298 : Real.exp (-2 * Real.pi * (E * u.im)) ≤ Real.exp (-2 * Real.pi * u.im) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [aux_sym_4735, mul_pos Real.pi_pos hy]
      have hfac : (1 + u.im) ^ 24 ≤ (Nat.factorial 24 : ℝ) * Real.exp (1 + u.im) := by
        have := Real.pow_div_factorial_le_exp (x := 1 + u.im) (by linarith only [hy]) 24
        rw [div_le_iff₀ (by positivity)] at this
        rw [mul_comm]; exact this
      have hlast : Real.exp (1 + u.im) * Real.exp (-2 * Real.pi * u.im) ≤
          Real.exp 1 * Real.exp (-u.im) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [hpi, hy]
      refine hb.trans ?_
      calc Q * ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 * Real.exp (-2 * Real.pi * (E * u.im))
          ≤ Q * (A ^ 24 * ((Nat.factorial 24 : ℝ) * Real.exp (1 + u.im))) *
              Real.exp (-2 * Real.pi * u.im) := by
            apply mul_le_mul _ h_step_2298 (by positivity) (by positivity)
            apply mul_le_mul_of_nonneg_left _ h_step_17208
            exact aux_sym_5406.trans (mul_le_mul_of_nonneg_left hfac (by positivity))
        _ = Q * A ^ 24 * (Nat.factorial 24 : ℝ) *
              (Real.exp (1 + u.im) * Real.exp (-2 * Real.pi * u.im)) := by ring
        _ ≤ Q * A ^ 24 * (Nat.factorial 24 : ℝ) * (Real.exp 1 * Real.exp (-u.im)) :=
            mul_le_mul_of_nonneg_left hlast (by positivity)
        _ = K' * Real.exp (-u.im) := by rw [hK']; ring
  refine ⟨max K0 K', fun u hu aux_sym_8919 => ?_, fun h1 u hu aux_sym_8919 => ?_⟩
  · rcases Nat.eq_zero_or_pos (P.e i + P.e k) with h | h
    · exact ((key u hu aux_sym_8919).1 h).trans (le_max_left _ _)
    · have := (key u hu aux_sym_8919).2 h
      have hex : Real.exp (-u.im) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have : 0 < u.im := hu; linarith only [this]
      calc _ ≤ K' * Real.exp (-u.im) := this
        _ ≤ K' * 1 := mul_le_mul_of_nonneg_left hex h_step_21553
        _ ≤ max K0 K' := by rw [mul_one]; exact le_max_right _ _
  · have := (key u hu aux_sym_8919).2 (by omega)
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end

end aux_sym_1422.I.AuxNs4471
