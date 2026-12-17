import Proofs.Matrix.MatrixComplexEventually6
import Proofs.Matrix.MatrixDetComplex85
import Proofs.MvPolynomial.MvpolyMatrixComplex62
import Proofs.Matrix.MatrixComplexFilterEq4
import Proofs.Matrix.MatrixSubmoduleLinearMapLe12

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.aux_sym_3388
open aux_sym_6671 aux_sym_6671.AuxStruct54 K K.P Filter Matrix

theorem norm_le_lem_51 (D : AuxStruct54) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : aux_sym_3583 D.n ℝ, ∀ i j, |D.aux_sym_6532 y i j| ≤ K * (1 + ‖y‖) ^ 2 := by
  obtain ⟨C, C0, hC⟩ := aux_sym_6671.aux_sym_298.aux_sym_3719.norm_le_lem_266 D.L
  set f := LinearMap.toContinuousLinearMap (aux_sym_9261 D.L ℝ).mulVecLin
  refine ⟨‖f‖ * (1 + 2 * C ^ 2), by positivity, fun y i j => ?_⟩
  set e : aux_sym_3583 D.n ℝ := Pi.single j 1
  have he : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
    by_cases hk : k = j
    · subst hk; simp [e]
    · simp [e, Pi.single_apply, hk]
  have aux_sym_8790 : D.aux_sym_6532 y *ᵥ e = -(f (e + (2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e)))) := by
    have aux_sym_7538 : ∀ v, f v = aux_sym_9261 D.L ℝ *ᵥ v := fun v => by simp [f]
    rw [aux_sym_7538, AuxStruct54.aux_sym_6532, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  set w : aux_sym_3583 D.n ℝ := e + (2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e))
  have hw : ‖w‖ ≤ 1 + 2 * C ^ 2 * ‖y‖ ^ 2 := by
    have a1 := hC y e
    have a2 := hC y (ad D.L ℝ y *ᵥ e)
    calc ‖w‖ ≤ ‖e‖ + ‖(2 : ℝ) • (ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e))‖ := norm_add_le _ _
      _ = ‖e‖ + 2 * ‖ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e)‖ := by rw [norm_smul]; norm_num
      _ ≤ 1 + 2 * (C * ‖y‖ * (C * ‖y‖ * 1)) := by
          gcongr
          calc ‖ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ e)‖ ≤ C * ‖y‖ * ‖ad D.L ℝ y *ᵥ e‖ := a2
            _ ≤ C * ‖y‖ * (C * ‖y‖ * 1) := by
                gcongr
                exact a1.trans (by gcongr)
      _ = 1 + 2 * C ^ 2 * ‖y‖ ^ 2 := by ring
  have m1 : D.aux_sym_6532 y i j = (D.aux_sym_6532 y *ᵥ e) i := by simp [e, mulVec_single_one]
  calc |D.aux_sym_6532 y i j| = ‖(D.aux_sym_6532 y *ᵥ e) i‖ := by rw [m1, Real.norm_eq_abs]
    _ ≤ ‖D.aux_sym_6532 y *ᵥ e‖ := norm_le_pi_norm _ i
    _ = ‖f w‖ := by rw [aux_sym_8790, norm_neg]
    _ ≤ ‖f‖ * ‖w‖ := f.le_opNorm w
    _ ≤ ‖f‖ * (1 + 2 * C ^ 2 * ‖y‖ ^ 2) := by gcongr
    _ ≤ ‖f‖ * (1 + 2 * C ^ 2) * (1 + ‖y‖) ^ 2 :=         by
        have q : (1 + 2 * C ^ 2) * (1 + ‖y‖) ^ 2         - (1 + 2 * C ^ 2 * ‖y‖ ^ 2) =
            2 * ‖y‖ + ‖y‖ ^ 2 + 2 * C ^ 2 + 4 * (C       ^ 2 * ‖y‖) := by ring
        have aux_sym_1323 : (0 : ℝ) ≤ C ^ 2 * ‖y‖ := by positivity
        have aux_sym_1492 : 1 + 2 * C ^ 2 * ‖y‖ ^ 2 ≤ (1 +    2 * C ^ 2) * (1 + ‖y‖) ^ 2 := by
          nlinarith [norm_nonneg y, sq_nonneg ‖y‖,       sq_nonneg C]
        exact (mul_le_mul_of_nonneg_left aux_sym_1492 (norm_nonneg f)).trans (le_of_eq (by ring))

theorem aux_eq_lem_16221 {R : ℕ} (j : ℕ) : A 1 (A j R) = A (j + 1) R := by
  unfold A; rw [← Function.iterate_add_apply, Nat.add_comm]

theorem aux_lem_16446 {F : ℕ → ℕ} (g : AuxStruct114 F) : auxDef_3535 (aux_sym_8270 F) := by
  intro D R b h l
  have := aux_sym_1728.aux_sym_10768 AuxNs366.aux_lem_6265 h.1
  have : aux_sym_4596 (aux_sym_10768 h.1) D 0 := ⟨h⟩
  have B : aux_sym_6058 (A 200 R) := (aux_sym_10768 h.1).aux_sym_8675 200
  have aux_sym_966 : A 1 (A 200 R) ≤ b := (aux_eq_lem_16221 200).trans_le ((aux_le_lem_3118 g R (j := 201) (i := 0) (k := 99)).trans (aux_le_lem_3286 g l))
  have d : aux_sym_6662 (A 200 R) fun u : ℝ => (∀ y ∈ D.X, (∀ x, ‖x‖ ^ 2 ≤ u * (1 + ‖y‖) ^ 2 * (x ⬝ᵥ D.aux_sym_6532 y *ᵥ x)) ∧
      (∀ i j, |D.aux_sym_6532 y i j| ≤ u * (1 + ‖y‖) ^ 2) ∧ ∀ a, N.AuxNs120 D a → ∀ i j, |a i j| ≤ u * ((1 + ‖a *ᵥ y‖) * (1 + ‖y‖))) ∧
      ‖D.y₀‖ ≤ u ∧ ∀ x : aux_sym_3583 D.n ℝ, ad D.L ℝ x ^ 3 = 0 → ‖x‖ ≤ u * ‖D.pm D.y₀ *ᵥ aux_sym_135 x‖ := aux_lem_13881 (aux_sym_10768 h.1) 200
  obtain ⟨K1, -, h1⟩ := aux_sym_6671.aux_sym_4730.aux_sym_5800.low D
  obtain ⟨K2, -, h2⟩ := norm_le_lem_51 D
  obtain ⟨aux_sym_5953, -, h3⟩ := aux_sym_6671.aux_sym_4730.aux_sym_5800.aux_sym_6188 D
  obtain ⟨aux_sym_2402, -, h5⟩ := aux_sym_6671.Z.aux_sym_4567.norm_eq_zero_lem_3 (D := D)
  refine aux_lem_25851 B d ?_ aux_sym_966
  filter_upwards [eventually_ge_atTop K1, eventually_ge_atTop K2, eventually_ge_atTop aux_sym_5953, eventually_ge_atTop ‖D.y₀‖,
    eventually_ge_atTop aux_sym_2402] with u u1 aux_sym_8753 aux_sym_10939 u4 h_step_45198
  refine ⟨fun y hy => ⟨fun x => ?_, fun i j => (h2 y i j).trans (by gcongr), fun a ha i j => ?_⟩, u4, fun x hx => ?_⟩
  · exact (h1 y hy x).trans (mul_le_mul_of_nonneg_right (by gcongr) (aux_sym_6671.aux_sym_4730.aux_sym_5800.aux_sym_4426 hy x))
  · exact (h3 a ha y hy i j).trans (mul_le_mul_of_nonneg_right aux_sym_10939 (by positivity))
  · exact (h5 x hx).trans (mul_le_mul_of_nonneg_right h_step_45198 (norm_nonneg _))

end aux_sym_4729.aux_sym_3388
