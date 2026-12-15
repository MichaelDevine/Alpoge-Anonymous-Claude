import Proofs.PolynomialRings.ProjectiveVarietiesMatrixLinearNs100
import Proofs.MatrixLinear.OptimalSubvarietiesSubmoduleCardAbs
import Proofs.CoreArithmetic.OptimalSubvarietiesPolynomialRingsStruct232

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.ProjectiveVarieties
open Matrix Complex MvPolynomial Filter Topology
open MatrixLinearNs2372 OptimalSubvarieties MatrixLinearNs2372.MatrixLinearNs1854.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def PolynomialRingsNs1866 {m n : Type} (A : Matrix m n ℝ) : Prop := ∃ B : Matrix m n ℤ, B.map (Int.cast : ℤ → ℝ) = A
section
variable {m n o : Type} {A B : Matrix m n ℝ}
theorem PolynomialRingsNs1866.add (h : PolynomialRingsNs1866 A) (h' : PolynomialRingsNs1866 B) : PolynomialRingsNs1866 (A + B) :=
  let ⟨a, e⟩ := h; let ⟨b, e'⟩ := h'; ⟨a + b, by rw [← e, ← e']; ext; simp⟩
theorem PolynomialRingsNs1866.smul (h : PolynomialRingsNs1866 A) (k : ℤ) : PolynomialRingsNs1866 ((k : ℝ) • A) := let ⟨a, e⟩ := h; ⟨k • a, by rw [← e]; ext; simp⟩
theorem PolynomialRingsNs1866.mul [Fintype n] {C : Matrix n o ℝ} (h : PolynomialRingsNs1866 A) (h' : PolynomialRingsNs1866 C) : PolynomialRingsNs1866 (A * C) :=
  let ⟨a, e⟩ := h; let ⟨b, e'⟩ := h'; ⟨a * b, by rw [← e, ← e']; exact Matrix.map_mul (f := Int.castRingHom ℝ)⟩
theorem PolynomialRingsNs1866.mvpoly_poly_eq_lem_4 (h : PolynomialRingsNs1866 A) : PolynomialRingsNs1866 Aᵀ := let ⟨a, e⟩ := h; ⟨aᵀ, e ▸ rfl⟩
theorem PolynomialRingsNs1866.core_arithmetic_prop_lem_8 {ι : Type} [Fintype ι] (k : ι → ℤ) (C : ι → Matrix m n ℤ) :
    PolynomialRingsNs1866 (∑ i, (k i : ℝ) • (C i).map (Int.cast : ℤ → ℝ)) := ⟨∑ i, k i • C i, by ext; simp [Matrix.sum_apply]⟩
theorem PolynomialRingsNs1866.matrixLinearDef_962 {a b : MatrixLinearNs2262 g r ℝ} (h : PolynomialRingsNs1866 a) (h' : PolynomialRingsNs1866 b) : PolynomialRingsNs1866 (matrixLinearDef_962 a b) := by
  have j : PolynomialRingsNs1866 (J (Fin g) ℝ) := ⟨_, Matrix.map_J _ (Int.castRingHom ℝ)⟩
  simpa [OptimalSubvarieties.matrixLinearDef_962, sub_eq_add_neg] using ((h'.mvpoly_poly_eq_lem_4.mul j).mul h).add (((h.mvpoly_poly_eq_lem_4.mul j).mul h').smul (-1))
end

def PolynomialRingsNs644 (q Y : ℕ) (T : ArtinGaloisNs1088 (g + r)) : Prop := T ∈ absDef_574 g r ∧ (∃ t : AbelianHeightsNs14 g ℤ, PolynomialRingsNs660 t ∧ MatrixLinearNs1854.MatrixLinearNs946 ⊤ t (tau_2 T) ∧
  |(t * t).trace| ≤ Y) ∧ PolynomialRingsNs1866 ((q : ℝ) • polynomial_rings_eq_lem_2610 T) ∧ ∃ s, matrixLinearDef_1370 T = matrixMatrixDef_14 s ∧ PolynomialRingsNs1866 ((q : ℝ) • s)

theorem core_arithmetic_lt_lem_510 {N : ℕ} {z : ℂ} (n : ℤ) (h : N * z = n) : ex z ^ N = 1 := by
  rw [ex, ← exp_nat_mul, mul_left_comm, h, mul_comm, exp_int_mul_two_pi_mul_I]

theorem combinatorics_graph_eq_lem_2566 (τ : ArtinGaloisNs1088 g) : OptimalSubvarieties.IsArtinGaloisLePred46 τ = MatrixLinearNs1854.IsArtinGaloisLePred46 τ := funext fun y => by unfold OptimalSubvarieties.IsArtinGaloisLePred46 MatrixLinearNs1854.IsArtinGaloisLePred46; rfl

variable (f : MatrixLinearNs1854.Frame)
include f

theorem PolynomialRingsNs644.arithmeticAction (sqrtNormIntegralDef : IsMatrixLinearIffPred122) (core_arithmetic_le_lem_1308 : IsMatrixLinearIffPred138) {q Y : ℕ} {T : ArtinGaloisNs1088 (g + r)} (h : PolynomialRingsNs644 q Y T) {γ : IsMultiplicativeSpectrumPoint (g + r)} (i : MatrixLinearNs1276 γ) :
    PolynomialRingsNs644 (2 * q) Y (arithmeticAction γ.1 T) := by
  obtain ⟨hT, ⟨t, t1, t2, matrix_linear_le_lem_2088⟩, core_arithmetic_eq_lem_15176, s, s1, s2⟩ := h
  obtain ⟨-, γ₀, b, c, -, e⟩ := (sqrtNormIntegralDef g r).2.2.1 γ i
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ := polynomial_rings_mem_lem_434 f core_arithmetic_le_lem_1308 (polynomial_rings_eq_lem_670 sqrtNormIntegralDef i e) e hT
  have surjDef_24 : PolynomialRingsNs1866 (submoduleMatrixMatrixDef_2 (b.map Int.cast)) := ⟨b, by ext; simp [submoduleMatrixMatrixDef_2]⟩
  have artinGaloisDef_98 := (show PolynomialRingsNs1866 (matrixMatrixDef_80 γ₀.1) from ⟨_, rfl⟩).mul core_arithmetic_eq_lem_15176
  refine ⟨a1, ⟨γ₀.1 * t * γ₀⁻¹.1, matrix_iff_lem_6.1 (by rw [matrix_eq_lem_2440, matrix_eq_lem_2440]; exact matrix_linear_eq_lem_10682 γ₀ (matrix_iff_lem_6.2 t1)),
    a2 ▸ matrix_linear_prop_lem_784 f.hL2 (γ := γ₀) (h_step_hyp_27536 := ⊤) (fun _ => Iff.rfl) hT.2 t2, ?_⟩, ?_,
    s + (submoduleMatrixMatrixDef_2 ((2 : ℚ)⁻¹ • c.map Int.cast) + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 (b.map Int.cast)) (matrixMatrixDef_80 γ₀.1 * polynomial_rings_eq_lem_2610 T)),
    polynomial_rings_le_lem_1128.trans (by rw [s1]; exact (Matrix.map_add _ ofReal_add _ _).symm), ?_⟩
  · rwa [mul_assoc, ← mul_assoc γ₀⁻¹.1, ← mul_assoc γ₀⁻¹.1, core_arithmetic_eq_lem_44, one_mul, ← mul_assoc, trace_mul_comm,
      ← mul_assoc, ← mul_assoc, core_arithmetic_eq_lem_44, one_mul]
  · convert (artinGaloisDef_98.add (surjDef_24.smul q)).smul 2 using 1
    rw [a3, Matrix.mul_smul]
    push_cast
    module
  · convert (s2.smul 2).add (((show PolynomialRingsNs1866 _ from ⟨c, rfl⟩).smul q).add (surjDef_24.matrixLinearDef_962 artinGaloisDef_98)) using 1
    generalize submoduleMatrixMatrixDef_2 (b.map Int.cast) = y
    ext
    simp [submoduleMatrixMatrixDef_2, matrixLinearDef_962]
    ring

theorem PolynomialRingsNs644.coreArithmeticDef_72 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {M q R : ℕ} (G : CoreArithmeticNs1418.CoreArithmeticNs3170 g (M * q) R) (H : CoreArithmeticNs1418.PolynomialRingsNs1464 g (M * q) R) {T : ArtinGaloisNs1088 (g + r)}
    (h : PolynomialRingsNs644 q R T) : ∃ (k : MatrixLinearNs1854.AlgClosureLoc10) (s : ℂ), (FiniteDimensional ℚ k ∧ Module.finrank ℚ k ≤ CoreArithmeticNs1418.E 9 R) ∧ s ≠ 0 ∧
      ∀ i, s * OptimalSubvarieties.co M T i ∈ k ∧ IsIntegral ℤ (s * OptimalSubvarieties.co M T i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * OptimalSubvarieties.co M T i)‖ ≤ Real.exp (CoreArithmeticNs1418.E 17 R) := by
  obtain ⟨hT, ⟨t, t1, t2, matrix_linear_le_lem_2088⟩, ⟨v, core_arithmetic_eq_lem_15176⟩, S, s1, S', s2⟩ := h
  obtain ⟨k, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, -, s, s0, hs⟩ := finrank_exists_of_abs_lem_2 f G H hT.2 t1 t2 matrix_linear_le_lem_2088
  refine ⟨k, s, ⟨core_arithmetic_le_lem_4728.2.1, core_arithmetic_le_lem_2850⟩, s0, fun i => ?_⟩
  have hM := G.polynomial_rings_prop_lem_952.1
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero_iff.1 hM.ne').1
  have q0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero_iff.1 hM.ne').2
  have d1 := MatrixLinearNs1854.core_arithmetic_prop_lem_3652.val_fld_3866 f.val_fld_5668 f.val_fld_4032 (MatrixLinearNs1854.core_arithmetic_prop_lem_3652.hD1 f.val_fld_5668)
  obtain ⟨m, hm⟩ : ∃ m : Fin r → ℤ, ∀ j, OptimalSubvarieties.suppCoeffDef i.1 j = m j :=
    ⟨fun j => i.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0, fun j => by cases i.1 <;> simp [OptimalSubvarieties.suppCoeffDef]⟩
  obtain ⟨c, ζ, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := shift d1 hM hT.2 fun a => (i.2 a : ℕ) * q + M * (v *ᵥ m) a
  have e1 : (polynomial_rings_eq_lem_2610 T *ᵥ fun j => (OptimalSubvarieties.suppCoeffDef i.1 j : ℝ)) = fun a => ((v *ᵥ m) a : ℝ) / q := funext fun a => by
    have : ∀ j, (v a j : ℝ) = q * polynomial_rings_eq_lem_2610 T a j := fun j => congrFun (congrFun core_arithmetic_eq_lem_15176 a) j
    rw [eq_div_iff q0]
    simp only [mulVec, dotProduct, hm, Int.cast_sum, Int.cast_mul, this, Finset.sum_mul, Rat.cast_intCast]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : OptimalSubvarieties.IsArtinGaloisLePred46 (tau_2 T) ((fun a => ((i.2 a : ℕ) : ℝ) / M) + fun a => ((v *ᵥ m) a : ℝ) / q) =
      ζ * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * q) (tau_2 T) c := by
    refine Eq.trans ?_ ((((d1 g).2 _ hT.2).2 _).trans matrix_linear_ne_zero_lem_38)
    rw [combinatorics_graph_eq_lem_2566]
    refine congrArg (MatrixLinearNs1854.IsArtinGaloisLePred46 (tau_2 T)) (funext fun a => ?_)
    rw [Pi.add_apply]
    generalize (v *ᵥ m) a = y
    push_cast
    field_simp
  obtain ⟨ξ, x1, core_arithmetic_le_lem_5742⟩ : ∃ ξ : ℂ, ξ ^ (8 * (M * q) ^ 2) = 1 ∧ OptimalSubvarieties.co M T i = ξ * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (M * q) (tau_2 T) c := by
    rw [(((mvpoly_poly_eq_lem_1986 g r).1 T hT).2.2.2 M i).1, e1, convex_measure_eq_lem_120, OptimalSubvarieties.core_arithmetic_le_lem_36, e2]
    refine ⟨_, ?_, (mul_right_comm _ _ _).trans (mul_assoc _ _ _).symm⟩
    rw [mul_pow, mul_pow, matrix_linear_mem_lem_1776, core_arithmetic_lt_lem_510 (-(4 * (M * q) * ((fun a => ((i.2 a : ℕ) : ℤ)) ⬝ᵥ J (Fin g) ℤ *ᵥ v *ᵥ m))),
      core_arithmetic_lt_lem_510 (4 * M ^ 2 * q * (m ⬝ᵥ S' *ᵥ m)), one_mul, one_mul]
    · have : ∀ a b, (S' a b : ℂ) = q * matrixLinearDef_1370 T a b := fun a b => by
        have h : (S' a b : ℝ) = q * S a b := congrFun (congrFun s2 a) b
        rw [s1]
        exact (show (S' a b : ℂ) = q * (S a b : ℝ) by exact_mod_cast h)
      have matrix_linear_eq_lem_9940 : ((m ⬝ᵥ S' *ᵥ m : ℤ) : ℂ) = q * ((fun j => (OptimalSubvarieties.suppCoeffDef i.1 j : ℂ)) ⬝ᵥ matrixLinearDef_1370 T *ᵥ fun j => (OptimalSubvarieties.suppCoeffDef i.1 j : ℂ)) := by
        simp only [mulVec, dotProduct, hm, Int.cast_sum, Int.cast_mul, this, Finset.mul_sum, Rat.cast_intCast]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [Int.cast_mul, matrix_linear_eq_lem_9940]
      push_cast
      ring
    · generalize v *ᵥ m = y
      rw [show ((fun a => ((i.2 a : ℕ) : ℝ) / M) ⬝ᵥ J (Fin g) ℝ *ᵥ fun a => (y a : ℝ) / q) =
        ((fun a => ((i.2 a : ℕ) : ℤ)) ⬝ᵥ J (Fin g) ℤ *ᵥ y : ℤ) / (M * q) by
        rw [← Matrix.map_J _ (Int.castRingHom ℝ)]
        simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp; ring]
      have MatrixLinearNs328 : (M : ℂ) ≠ 0 := by exact_mod_cast M0
      have witt_subspace_eq_lem_336 : (q : ℂ) ≠ 0 := by exact_mod_cast q0
      generalize ((fun a => ((i.2 a : ℕ) : ℤ)) ⬝ᵥ J (Fin g) ℤ *ᵥ y) = Z
      push_cast
      field_simp
      try ring
  have p : 0 < 8 * (M * q) ^ 2 := by positivity
  rw [core_arithmetic_le_lem_5742, mul_left_comm]
  refine ⟨mul_mem (MatrixLinearNs1854.linear_recurrence_mem_of_coeff_val_lem hM core_arithmetic_le_lem_4728.2.2.1 x1) (hs c).1, (IsIntegral.of_pow p (x1 ▸ isIntegral_one)).mul (hs c).2.1,
    fun σ => ?_⟩
  rw [map_mul, norm_mul, norm_eq_one_of_pow_eq_one (show σ ξ ^ _ = 1 by rw [← map_pow, x1, map_one]) p.ne', one_mul]
  exact (hs c).2.2 σ

theorem polynomial_rings_exists_lem_222 (l : coreArithmeticDef_1042) {𝔩 h_step_hyp_27536 : Lie (g + r)} {b : MatrixLinearNs2262 g r ℚ} {c : MatrixLinearNs1734 r ℚ} (hc : c.IsSymm) (val_lt_lem_128 : CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 1 b c) h_step_hyp_27536 𝔩)
    (w : IsConvexMeasureLtPred g r ∈ h_step_hyp_27536) {T₀} (h : OptimalSubvarieties.ConvexMeasureNs1540 𝔩 T₀) : (∀ S ∈ core_arithmetic_eq_lem_192 h_step_hyp_27536, S.IsSymm) ∧ (∀ T, OptimalSubvarieties.ConvexMeasureNs1540 𝔩 T → ∃ τ v s, s.IsSymm ∧
      (MatrixLinearNs2372.ConvexMeasureNs1540 (tensorLiouvilleDef_20 h_step_hyp_27536) τ ∧ v ∈ submoduleMatrixSubmoduleDef ℝ (submoduleAbsDef_2 h_step_hyp_27536) ∧ s ∈ submoduleMatrixSubmoduleDef ℂ (core_arithmetic_eq_lem_192 h_step_hyp_27536)) ∧
      T = IsConvexMeasureExistsPred2 τ (v + submoduleMatrixMatrixDef_2 b) (s + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) v))) ∧ ∀ τ v s, s.IsSymm →
      MatrixLinearNs2372.ConvexMeasureNs1540 (tensorLiouvilleDef_20 h_step_hyp_27536) τ ∧ v ∈ submoduleMatrixSubmoduleDef ℝ (submoduleAbsDef_2 h_step_hyp_27536) ∧ s ∈ submoduleMatrixSubmoduleDef ℂ (core_arithmetic_eq_lem_192 h_step_hyp_27536) →
      OptimalSubvarieties.ConvexMeasureNs1540 𝔩 (IsConvexMeasureExistsPred2 τ (v + submoduleMatrixMatrixDef_2 b) (s + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) v))) := by
  have polynomialRingsDef_1072 : IsMatrixLinearMemPred2 (combinatorics_graph_eq_lem_20 1 b c) := (((l.val_fld_346 g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
  have u := SymplecticGroup.symplectic_det polynomialRingsDef_1072.1
  have e : ∀ τ ∈ absDef_314 g, ∀ v s, s.IsSymm → artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 b c) (IsConvexMeasureExistsPred2 τ v s) =
      IsConvexMeasureExistsPred2 τ (v + submoduleMatrixMatrixDef_2 b) (s + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) v)) := fun τ h v s hs => by
    rw [((l.val_fld_1226 g r).2.1 τ h v s hs).2.2.2.2 1 (one_mem _) b c hc, ((f.hL2 g).2.2.1 τ).1,
      show toR (1 : AbelianHeightsNs14 g ℚ) = 1 from Matrix.map_one _ (by simp) (by simp), Matrix.one_mul]
  generalize combinatorics_graph_eq_lem_20 1 b c = α at *
  have pq' := (l.val_fld_1450 g r α polynomialRingsDef_1072).1
  have k := fun T (h : OptimalSubvarieties.ConvexMeasureNs1540 𝔩 T) => (((l.val_fld_1450 g r _ pq').2.2.2 𝔩 h_step_hyp_27536 fun A => by
    rw [val_lt_lem_128, nonsing_inv_nonsing_inv _ u, ← mul_assoc, mul_nonsing_inv_cancel_left _ _ u,
      mul_nonsing_inv_cancel_right _ _ u]).2.2 T h.1).2.1 h
  obtain ⟨det_eq_lem_342, -, eq, -⟩ := (l.val_fld_4914 g r _ h.1).2.2.1 h_step_hyp_27536 (k _ h).2.1 (h_step_hyp_27536.le_normalizer w)
  have linear_recurrence_eq_lem_500 := fun T (h : T ∈ absDef_574 g r) => ((l.val_fld_4914 g r T h).2.1 _ _ _ det_eq_lem_342).1
  simp only [← eq w] at linear_recurrence_eq_lem_500
  refine ⟨det_eq_lem_342.2.1, fun T hT => ?_, fun τ v s hs a => ?_⟩
  · have m := (k T hT).1
    obtain ⟨a1, a2, -⟩ := (l.val_fld_1226 g r).1 _ m
    refine ⟨_, _, _, a2, (linear_recurrence_eq_lem_500 _ m).1 (k T hT), ?_⟩
    rw [← e (tau_2 (artinGaloisDef_1512 α⁻¹ T)) m.2 _ _ a2, a1,
      ← ((l.val_fld_5166 g r T hT.1).2.2.2 _ pq').2.2 α polynomialRingsDef_1072, mul_nonsing_inv _ u, ((f.hL2 _).2.2.1 T).1]
  · obtain ⟨m, a1, a2, a3, -⟩ := (l.val_fld_1226 g r).2.1 τ a.1.1 v s hs
    exact e τ a.1.1 v s hs ▸ (((l.val_fld_1450 g r α polynomialRingsDef_1072).2.2.2 _ _ val_lt_lem_128).2.2 _ m).2.1 ((linear_recurrence_eq_lem_500 _ m).2 (by rwa [a1, a2, a3]))

end ArtinGaloisNs298.ProjectiveVarieties
