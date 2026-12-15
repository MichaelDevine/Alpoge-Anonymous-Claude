import Proofs.CombinatoricsGraph.MatrixLinearNs184Mono

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace MatrixLinearNs184
namespace M
open Polynomial MatrixLinearNs184.AbelianHeightsNs16 Filter Topology Height
open scoped Classical

variable {K : Type} [Field K] {de : ℕ}

theorem abelian_heights_prop_of_matrix_lem_6 (M : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    (mvpolyPolyMatrixDef_76 M i).IsHomogeneous 1 := by
  unfold mvpolyPolyMatrixDef_76
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X _ _

theorem mvpoly_poly_prop_lem_216 (M : Matrix (Fin 2) (Fin 2) K) {P : MvPolynomial (Fin 2) K}
    (hP : P.IsHomogeneous de) : (MvPolynomial.bind₁ (mvpolyPolyMatrixDef_76 M) P).IsHomogeneous de := by
  have := hP.aeval (mvpolyPolyMatrixDef_76 M) (abelian_heights_prop_of_matrix_lem_6 M)
  rwa [one_mul] at this

theorem abelian_heights_prop_lem_306 (u : GL (Fin 2) K) (f : AbelianHeightsNs180 K de) (i : Fin 2) :
    (mvpolyPolyMvpolyDef_282 u f.F f.G i).IsHomogeneous de :=
  ((mvpoly_poly_prop_lem_216 _ f.val_fld_2882).C_mul _).add ((mvpoly_poly_prop_lem_216 _ f.val_fld_970).C_mul _)

theorem mvpoly_poly_matrix_eq_lem_68 {Ω : Type*} [CommRing Ω] [Algebra K Ω] (M : Matrix (Fin 2) (Fin 2) K)
    (P : MvPolynomial (Fin 2) K) (v : Fin 2 → Ω) :
    MvPolynomial.aeval v (MvPolynomial.bind₁ (mvpolyPolyMatrixDef_76 M) P) =
      MvPolynomial.aeval (((algebraMap K Ω).mapMatrix M).mulVec v) P := by
  have hw : (fun i => MvPolynomial.aeval v (mvpolyPolyMatrixDef_76 M i)) =
      ((algebraMap K Ω).mapMatrix M).mulVec v := by
    funext i
    simp [mvpolyPolyMatrixDef_76, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [MvPolynomial.aeval_bind₁, hw]

theorem mvpoly_poly_eq_lem_1808 (M : Matrix (Fin 2) (Fin 2) K) (P : MvPolynomial (Fin 2) K)
    (w : Fin 2 → K) :
    MvPolynomial.eval w (MvPolynomial.bind₁ (mvpolyPolyMatrixDef_76 M) P) = MvPolynomial.eval (M.mulVec w) P := by
  have hw : (fun i => MvPolynomial.eval₂Hom (RingHom.id K) w (mvpolyPolyMatrixDef_76 M i)) = M.mulVec w := by
    funext i
    simp [mvpolyPolyMatrixDef_76, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change MvPolynomial.eval₂Hom (RingHom.id K) w (MvPolynomial.bind₁ (mvpolyPolyMatrixDef_76 M) P) =
    MvPolynomial.eval₂Hom (RingHom.id K) (M.mulVec w) P
  rw [MvPolynomial.eval₂Hom_bind₁, hw]

theorem mvpoly_poly_matrix_eq_lem_6 (u : GL (Fin 2) K) (f : AbelianHeightsNs180 K de) (w : Fin 2 → K) (i : Fin 2) :
    MvPolynomial.eval w (mvpolyPolyMvpolyDef_282 u f.F f.G i) =
      (u : Matrix (Fin 2) (Fin 2) K).mulVec
        (f.arithmeticAction (((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).mulVec w)) i := by
  simp [mvpolyPolyMvpolyDef_282, mvpoly_poly_eq_lem_1808, AbelianHeightsNs180.arithmeticAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem mvpoly_poly_matrix_eq_lem_2 (u : GL (Fin 2) K) (f : AbelianHeightsNs180 K de) (v : Fin 2 → AlgebraicClosure K)
    (i : Fin 2) :
    MvPolynomial.aeval v (mvpolyPolyMvpolyDef_282 u f.F f.G i) =
      ((algebraMap K (AlgebraicClosure K)).mapMatrix (u : Matrix (Fin 2) (Fin 2) K)).mulVec
        ![MvPolynomial.aeval (((algebraMap K (AlgebraicClosure K)).mapMatrix
            ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).mulVec v) f.F,
          MvPolynomial.aeval (((algebraMap K (AlgebraicClosure K)).mapMatrix
            ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).mulVec v) f.G] i := by
  rw [mvpolyPolyMvpolyDef_282, map_add, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
    mvpoly_poly_matrix_eq_lem_68, mvpoly_poly_matrix_eq_lem_68]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem abelian_heights_ne_zero_of_matrix_lem_4 {Ω : Type*} [Field Ω] (A B : Matrix (Fin 2) (Fin 2) Ω) (h : B * A = 1)
    (z : Fin 2 → Ω) (hz : z ≠ 0) : A.mulVec z ≠ 0 := by
  intro h0
  apply hz
  rw [← Matrix.one_mulVec z, ← h, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]

theorem abelian_heights_ne_zero_of_matrix_lem {Ω : Type*} [Field Ω] (A B : Matrix (Fin 2) (Fin 2) Ω) (h : B * A = 1)
    (z : Fin 2 → Ω) (hz : z ≠ 0) : A.mulVec z 0 ≠ 0 ∨ A.mulVec z 1 ≠ 0 := by
  by_contra hc
  simp only [not_or, ne_eq, not_not] at hc
  apply abelian_heights_ne_zero_of_matrix_lem_4 A B h z hz
  funext i
  fin_cases i
  · simpa using hc.1
  · simpa using hc.2

theorem mvpoly_poly_ne_zero_lem_250 (u : GL (Fin 2) K) (f : AbelianHeightsNs180 K de) (v : Fin 2 → AlgebraicClosure K)
    (core_arithmetic_eq_lem_15176 : v ≠ 0) : MvPolynomial.aeval v (mvpolyPolyMvpolyDef_282 u f.F f.G 0) ≠ 0 ∨
      MvPolynomial.aeval v (mvpolyPolyMvpolyDef_282 u f.F f.G 1) ≠ 0 := by
  rw [mvpoly_poly_matrix_eq_lem_2, mvpoly_poly_matrix_eq_lem_2]
  apply abelian_heights_ne_zero_of_matrix_lem _ ((algebraMap K (AlgebraicClosure K)).mapMatrix
    ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) (by rw [← map_mul, Units.inv_mul, map_one])
  intro h0
  have hw := abelian_heights_ne_zero_of_matrix_lem_4 ((algebraMap K (AlgebraicClosure K)).mapMatrix
    ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K))
    ((algebraMap K (AlgebraicClosure K)).mapMatrix (u : Matrix (Fin 2) (Fin 2) K))
    (by rw [← map_mul, Units.mul_inv, map_one]) v core_arithmetic_eq_lem_15176
  rcases f.matrix_linear_eq_zero_lem_812 _ hw with h | h
  · exact h (by simpa using congrFun h0 0)
  · exact h (by simpa using congrFun h0 1)

def conj (f : AbelianHeightsNs180 K de) (u : GL (Fin 2) K) : AbelianHeightsNs180 K de where
  F := mvpolyPolyMvpolyDef_282 u f.F f.G 0
  G := mvpolyPolyMvpolyDef_282 u f.F f.G 1
  val_fld_2882 := abelian_heights_prop_lem_306 u f 0
  val_fld_970 := abelian_heights_prop_lem_306 u f 1
  matrix_linear_eq_zero_lem_812 v core_arithmetic_eq_lem_15176 := mvpoly_poly_ne_zero_lem_250 u f v core_arithmetic_eq_lem_15176

theorem matrix_eq_lem_2412 (f : AbelianHeightsNs180 K de) (u : GL (Fin 2) K) (w : Fin 2 → K) :
    (conj f u).arithmeticAction w = (u : Matrix (Fin 2) (Fin 2) K).mulVec
      (f.arithmeticAction (((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).mulVec w)) := by
  funext i
  fin_cases i
  · exact mvpoly_poly_matrix_eq_lem_6 u f w 0
  · exact mvpoly_poly_matrix_eq_lem_6 u f w 1

theorem matrix_eq_lem_322 (f : AbelianHeightsNs180 K de) (u : GL (Fin 2) K) (v : Fin 2 → K) :
    (conj f u).arithmeticAction ((u : Matrix (Fin 2) (Fin 2) K).mulVec v) =
      (u : Matrix (Fin 2) (Fin 2) K).mulVec (f.arithmeticAction v) := by
  rw [matrix_eq_lem_2412, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

theorem matrix_eq_lem_638 (f : AbelianHeightsNs180 K de) (u : GL (Fin 2) K) (v : Fin 2 → K) (n : ℕ) :
    (conj f u).arithmeticAction^[n] ((u : Matrix (Fin 2) (Fin 2) K).mulVec v) =
      (u : Matrix (Fin 2) (Fin 2) K).mulVec (f.arithmeticAction^[n] v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, matrix_eq_lem_322, ← Function.iterate_succ_apply' f.arithmeticAction]

theorem abelian_heights_eq_lem_3170 [Infinite K] (f : AbelianHeightsNs180 K de) (u u' : GL (Fin 2) K) :
    mvpolyPolyMvpolyDef_282 u' (conj f u).F (conj f u).G = mvpolyPolyMvpolyDef_282 (u' * u) f.F f.G := by
  funext i
  apply MvPolynomial.funext
  intro w
  rw [mvpoly_poly_matrix_eq_lem_6 u' (conj f u) w i, mvpoly_poly_matrix_eq_lem_6 (u' * u) f w i]
  simp only [matrix_eq_lem_2412, Matrix.mulVec_mulVec, mul_inv_rev, Units.val_mul]

section NF
variable [NumberField K]

theorem abelian_heights_eq_lem_2588 (f : AbelianHeightsNs180 K de) (u : GL (Fin 2) K) : size (conj f u) = size f := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hi : (⨅ w : GL (Fin 2) K, logHeightMvpolyPolyDef de (mvpolyPolyMvpolyDef_282 w (conj f u).F (conj f u).G)) =
      ⨅ w : GL (Fin 2) K, logHeightMvpolyPolyDef de (mvpolyPolyMvpolyDef_282 w f.F f.G) := by
    simp_rw [abelian_heights_eq_lem_3170]
    exact (Equiv.mulRight u).iInf_comp (g := fun w => logHeightMvpolyPolyDef de (mvpolyPolyMvpolyDef_282 w f.F f.G))
  unfold size
  rw [hi]

theorem finrank_eq_lem_350 (f : AbelianHeightsNs180 K de) (u : GL (Fin 2) K) :
    matrix_linear_le_lem_4 (conj f u) = Module.finrank ℚ K + logHeightMvpolyPolyDef de (mvpolyPolyMvpolyDef_282 u f.F f.G) := by
  have : (![(conj f u).F, (conj f u).G] : Fin 2 → MvPolynomial (Fin 2) K) = mvpolyPolyMvpolyDef_282 u f.F f.G := by
    funext i; fin_cases i <;> rfl
  unfold matrix_linear_le_lem_4
  rw [this]

theorem log_height_log_le_of_matrix_lem (A : Matrix (Fin 2) (Fin 2) K) (x : Fin 2 → K) :
    logHeight (A.mulVec x) ≤ (totalWeight K : ℝ) * Real.log (Nat.card (Fin 2)) +
      logHeight (fun p : Fin 2 × Fin 2 => A p.1 p.2) + logHeight x :=
  logHeight_linearMap_apply_le (fun p : Fin 2 × Fin 2 => A p.1 p.2) x

theorem log_height_abs_le_of_matrix_lem (A B : Matrix (Fin 2) (Fin 2) K) (hBA : B * A = 1) :
    ∃ C : ℝ, ∀ x : Fin 2 → K, |logHeight (A.mulVec x) - logHeight x| ≤ C := by
  refine ⟨(totalWeight K : ℝ) * Real.log (Nat.card (Fin 2)) +
    logHeight (fun p : Fin 2 × Fin 2 => A p.1 p.2) +
    logHeight (fun p : Fin 2 × Fin 2 => B p.1 p.2), fun x => ?_⟩
  have h1 := log_height_log_le_of_matrix_lem A x
  have h2 := log_height_log_le_of_matrix_lem B (A.mulVec x)
  rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] at h2
  have n1 := logHeight_nonneg (fun p : Fin 2 × Fin 2 => A p.1 p.2)
  have polynomial_rings_not_lem_24 := logHeight_nonneg (fun p : Fin 2 × Fin 2 => B p.1 p.2)
  rw [abs_sub_le_iff]
  constructor <;> linarith

end NF

theorem abelian_heights_eq_lem_886 (hM3 : AbelianHeightsNs16.LinearRecurrenceNs110) : AbelianHeightsNs16.MatrixLinearNs2616 := by
  intro de hde K _ _ f u
  refine ⟨conj f u, finrank_eq_lem_350 f u, abelian_heights_eq_lem_2588 f u, fun v => ⟨matrix_eq_lem_322 f u v, fun abs_sum_le_lem_246 => ?_⟩⟩
  obtain ⟨C, -, hC⟩ := hM3 de hde
  have ht := (hC K f v abs_sum_le_lem_246).1
  obtain ⟨B, hB⟩ := log_height_abs_le_of_matrix_lem (u : Matrix (Fin 2) (Fin 2) K)
    ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) (Units.inv_mul u)
  have h_lt_hyp_1444 : (1 : ℝ) < de := by
    have : 1 < de := by omega
    exact_mod_cast this
  have deriv_coeff_nat_deg_le_lem_6 : Tendsto (fun n : ℕ => (de : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt h_lt_hyp_1444
  have h0 : Tendsto (fun n : ℕ =>
      logHeight ((u : Matrix (Fin 2) (Fin 2) K).mulVec (f.arithmeticAction^[n] v)) / (de : ℝ) ^ n -
        logHeight (f.arithmeticAction^[n] v) / (de : ℝ) ^ n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) ((tendsto_const_nhds : Tendsto (fun _ : ℕ => B) atTop (𝓝 B)).div_atTop deriv_coeff_nat_deg_le_lem_6)
    have hp : (0 : ℝ) < (de : ℝ) ^ n := pow_pos (by linarith) n
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (hB _) hp.le
  have h2 := ht.add h0
  rw [add_zero] at h2
  have h3 : Tendsto (fun n : ℕ => logHeight ((conj f u).arithmeticAction^[n]
      ((u : Matrix (Fin 2) (Fin 2) K).mulVec v)) / (de : ℝ) ^ n) atTop (𝓝 (core_arithmetic_eq_lem_15176 f v)) := by
    refine h2.congr (fun n => ?_)
    rw [matrix_eq_lem_638]
    ring
  exact h3.limUnder_eq

theorem abelian_heights_eq_lem_1062 : AbelianHeightsNs16.MatrixLinearNs14 → AbelianHeightsNs16.LinearRecurrenceNs110 → AbelianHeightsNs16.MatrixLinearNs2616 := fun _ h => abelian_heights_eq_lem_886 h

end M
end MatrixLinearNs184
