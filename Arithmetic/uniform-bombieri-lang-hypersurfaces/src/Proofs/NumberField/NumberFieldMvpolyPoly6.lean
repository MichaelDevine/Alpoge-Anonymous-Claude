import Proofs.MvPolynomial.MvpolyPolyRingHomEq17

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AuxNs604
namespace M
open Polynomial AuxNs604.AuxStruct23 Filter Topology Height
open scoped Classical

variable {K : Type} [Field K] {de : ℕ}

theorem of_matrix_lem_54 (M : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    (mvpolyDef_183 M i).IsHomogeneous 1 := by
  unfold mvpolyDef_183
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => MvPolynomial.isHomogeneous_C_mul_X _ _

theorem mvpoly_of_matrix_lem (M : Matrix (Fin 2) (Fin 2) K) {P : MvPolynomial (Fin 2) K}
    (hP : P.IsHomogeneous de) : (MvPolynomial.bind₁ (mvpolyDef_183 M) P).IsHomogeneous de := by
  have := hP.aeval (mvpolyDef_183 M) (of_matrix_lem_54 M)
  rwa [one_mul] at this

theorem aux_lem_13325 (u : GL (Fin 2) K) (f : AuxNs2124 K de) (i : Fin 2) :
    (mvpolyMatrixDef_16 u f.F f.G i).IsHomogeneous de :=
  ((mvpoly_of_matrix_lem _ f.fld_1286).C_mul _).add ((mvpoly_of_matrix_lem _ f.fld_449).C_mul _)

theorem mvpoly_matrix_lem_15 {Ω : Type*} [CommRing Ω] [Algebra K Ω] (M : Matrix (Fin 2) (Fin 2) K)
    (P : MvPolynomial (Fin 2) K) (v : Fin 2 → Ω) :
    MvPolynomial.aeval v (MvPolynomial.bind₁ (mvpolyDef_183 M) P) =
      MvPolynomial.aeval (((algebraMap K Ω).mapMatrix M).mulVec v) P := by
  have hw : (fun i => MvPolynomial.aeval v (mvpolyDef_183 M i)) =
      ((algebraMap K Ω).mapMatrix M).mulVec v := by
    funext i
    simp [mvpolyDef_183, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [MvPolynomial.aeval_bind₁, hw]

theorem mvpoly_matrix_eq_lem_15 (M : Matrix (Fin 2) (Fin 2) K) (P : MvPolynomial (Fin 2) K)
    (w : Fin 2 → K) :
    MvPolynomial.eval w (MvPolynomial.bind₁ (mvpolyDef_183 M) P) = MvPolynomial.eval (M.mulVec w) P := by
  have hw : (fun i => MvPolynomial.eval₂Hom (RingHom.id K) w (mvpolyDef_183 M i)) = M.mulVec w := by
    funext i
    simp [mvpolyDef_183, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change MvPolynomial.eval₂Hom (RingHom.id K) w (MvPolynomial.bind₁ (mvpolyDef_183 M) P) =
    MvPolynomial.eval₂Hom (RingHom.id K) (M.mulVec w) P
  rw [MvPolynomial.eval₂Hom_bind₁, hw]

theorem mvpoly_matrix_lem_2 (u : GL (Fin 2) K) (f : AuxNs2124 K de) (w : Fin 2 → K) (i : Fin 2) :
    MvPolynomial.eval w (mvpolyMatrixDef_16 u f.F f.G i) =
      (u : Matrix (Fin 2) (Fin 2) K).mulVec
        (f.aux_sym_47 (((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).mulVec w)) i := by
  simp [mvpolyMatrixDef_16, mvpoly_matrix_eq_lem_15, AuxNs2124.aux_sym_47, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem mvpoly_matrix_lem (u : GL (Fin 2) K) (f : AuxNs2124 K de) (v : Fin 2 → AlgebraicClosure K)
    (i : Fin 2) :
    MvPolynomial.aeval v (mvpolyMatrixDef_16 u f.F f.G i) =
      ((algebraMap K (AlgebraicClosure K)).mapMatrix (u : Matrix (Fin 2) (Fin 2) K)).mulVec
        ![MvPolynomial.aeval (((algebraMap K (AlgebraicClosure K)).mapMatrix
            ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).mulVec v) f.F,
          MvPolynomial.aeval (((algebraMap K (AlgebraicClosure K)).mapMatrix
            ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).mulVec v) f.G] i := by
  rw [mvpolyMatrixDef_16, map_add, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
    mvpoly_matrix_lem_15, mvpoly_matrix_lem_15]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem matrix_ne_zero_lem_7 {Ω : Type*} [Field Ω] (A B : Matrix (Fin 2) (Fin 2) Ω) (h : B * A = 1)
    (z : Fin 2 → Ω) (hz : z ≠ 0) : A.mulVec z ≠ 0 := by
  intro h0
  apply hz
  rw [← Matrix.one_mulVec z, ← h, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]

theorem aux_lem_16109 {Ω : Type*} [Field Ω] (A B : Matrix (Fin 2) (Fin 2) Ω) (h : B * A = 1)
    (z : Fin 2 → Ω) (hz : z ≠ 0) : A.mulVec z 0 ≠ 0 ∨ A.mulVec z 1 ≠ 0 := by
  by_contra hc
  simp only [not_or, ne_eq, not_not] at hc
  apply matrix_ne_zero_lem_7 A B h z hz
  funext i
  fin_cases i
  · simpa using hc.1
  · simpa using hc.2

theorem mvpoly_aeval_ne_zero_lem_38 (u : GL (Fin 2) K) (f : AuxNs2124 K de) (v : Fin 2 → AlgebraicClosure K)
    (aux_sym_6589 : v ≠ 0) : MvPolynomial.aeval v (mvpolyMatrixDef_16 u f.F f.G 0) ≠ 0 ∨
      MvPolynomial.aeval v (mvpolyMatrixDef_16 u f.F f.G 1) ≠ 0 := by
  rw [mvpoly_matrix_lem, mvpoly_matrix_lem]
  apply aux_lem_16109 _ ((algebraMap K (AlgebraicClosure K)).mapMatrix
    ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) (by rw [← map_mul, Units.inv_mul, map_one])
  intro h0
  have hw := matrix_ne_zero_lem_7 ((algebraMap K (AlgebraicClosure K)).mapMatrix
    ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K))
    ((algebraMap K (AlgebraicClosure K)).mapMatrix (u : Matrix (Fin 2) (Fin 2) K))
    (by rw [← map_mul, Units.mul_inv, map_one]) v aux_sym_6589
  rcases f.aux_sym_5360 _ hw with h | h
  · exact h (by simpa using congrFun h0 0)
  · exact h (by simpa using congrFun h0 1)

def conj (f : AuxNs2124 K de) (u : GL (Fin 2) K) : AuxNs2124 K de where
  F := mvpolyMatrixDef_16 u f.F f.G 0
  G := mvpolyMatrixDef_16 u f.F f.G 1
  fld_1286 := aux_lem_13325 u f 0
  fld_449 := aux_lem_13325 u f 1
  aux_sym_5360 v aux_sym_6589 := mvpoly_aeval_ne_zero_lem_38 u f v aux_sym_6589

theorem aux_eq_lem_13278 (f : AuxNs2124 K de) (u : GL (Fin 2) K) (w : Fin 2 → K) :
    (conj f u).aux_sym_47 w = (u : Matrix (Fin 2) (Fin 2) K).mulVec
      (f.aux_sym_47 (((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).mulVec w)) := by
  funext i
  fin_cases i
  · exact mvpoly_matrix_lem_2 u f w 0
  · exact mvpoly_matrix_lem_2 u f w 1

theorem matrix_lem_13 (f : AuxNs2124 K de) (u : GL (Fin 2) K) (v : Fin 2 → K) :
    (conj f u).aux_sym_47 ((u : Matrix (Fin 2) (Fin 2) K).mulVec v) =
      (u : Matrix (Fin 2) (Fin 2) K).mulVec (f.aux_sym_47 v) := by
  rw [aux_eq_lem_13278, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

theorem matrix_lem_30 (f : AuxNs2124 K de) (u : GL (Fin 2) K) (v : Fin 2 → K) (n : ℕ) :
    (conj f u).aux_sym_47^[n] ((u : Matrix (Fin 2) (Fin 2) K).mulVec v) =
      (u : Matrix (Fin 2) (Fin 2) K).mulVec (f.aux_sym_47^[n] v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, matrix_lem_13, ← Function.iterate_succ_apply' f.aux_sym_47]

theorem aux_eq_lem_16240 [Infinite K] (f : AuxNs2124 K de) (u u' : GL (Fin 2) K) :
    mvpolyMatrixDef_16 u' (conj f u).F (conj f u).G = mvpolyMatrixDef_16 (u' * u) f.F f.G := by
  funext i
  apply MvPolynomial.funext
  intro w
  rw [mvpoly_matrix_lem_2 u' (conj f u) w i, mvpoly_matrix_lem_2 (u' * u) f w i]
  simp only [aux_eq_lem_13278, Matrix.mulVec_mulVec, mul_inv_rev, Units.val_mul]

section NF
variable [NumberField K]

theorem aux_eq_lem_13491 (f : AuxNs2124 K de) (u : GL (Fin 2) K) : size (conj f u) = size f := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hi : (⨅ w : GL (Fin 2) K, mvpolyDef_161 de (mvpolyMatrixDef_16 w (conj f u).F (conj f u).G)) =
      ⨅ w : GL (Fin 2) K, mvpolyDef_161 de (mvpolyMatrixDef_16 w f.F f.G) := by
    simp_rw [aux_eq_lem_16240]
    exact (Equiv.mulRight u).iInf_comp (g := fun w => mvpolyDef_161 de (mvpolyMatrixDef_16 w f.F f.G))
  unfold size
  rw [hi]

theorem finrank_eq_lem_91 (f : AuxNs2124 K de) (u : GL (Fin 2) K) :
    aux_decl_53 (conj f u) = Module.finrank ℚ K + mvpolyDef_161 de (mvpolyMatrixDef_16 u f.F f.G) := by
  have : (![(conj f u).F, (conj f u).G] : Fin 2 → MvPolynomial (Fin 2) K) = mvpolyMatrixDef_16 u f.F f.G := by
    funext i; fin_cases i <;> rfl
  unfold aux_decl_53
  rw [this]

theorem matrix_log_le_lem (A : Matrix (Fin 2) (Fin 2) K) (x : Fin 2 → K) :
    logHeight (A.mulVec x) ≤ (totalWeight K : ℝ) * Real.log (Nat.card (Fin 2)) +
      logHeight (fun p : Fin 2 × Fin 2 => A p.1 p.2) + logHeight x :=
  logHeight_linearMap_apply_le (fun p : Fin 2 × Fin 2 => A p.1 p.2) x

theorem matrix_le_lem (A B : Matrix (Fin 2) (Fin 2) K) (hBA : B * A = 1) :
    ∃ C : ℝ, ∀ x : Fin 2 → K, |logHeight (A.mulVec x) - logHeight x| ≤ C := by
  refine ⟨(totalWeight K : ℝ) * Real.log (Nat.card (Fin 2)) +
    logHeight (fun p : Fin 2 × Fin 2 => A p.1 p.2) +
    logHeight (fun p : Fin 2 × Fin 2 => B p.1 p.2), fun x => ?_⟩
  have h1 := matrix_log_le_lem A x
  have h2 := matrix_log_le_lem B (A.mulVec x)
  rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] at h2
  have n1 := logHeight_nonneg (fun p : Fin 2 × Fin 2 => A p.1 p.2)
  have aux_sym_6544 := logHeight_nonneg (fun p : Fin 2 × Fin 2 => B p.1 p.2)
  rw [abs_sub_le_iff]
  constructor <;> linarith

end NF

theorem aux_lem_8871 (hM3 : AuxStruct23.aux_sym_7414) : AuxStruct23.aux_sym_9823 := by
  intro de hde K _ _ f u
  refine ⟨conj f u, finrank_eq_lem_91 f u, aux_eq_lem_13491 f u, fun v => ⟨matrix_lem_13 f u v, fun aux_sym_10642 => ?_⟩⟩
  obtain ⟨C, -, hC⟩ := hM3 de hde
  have ht := (hC K f v aux_sym_10642).1
  obtain ⟨B, hB⟩ := matrix_le_lem (u : Matrix (Fin 2) (Fin 2) K)
    ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) (Units.inv_mul u)
  have h_step_35206 : (1 : ℝ) < de := by
    have : 1 < de := by omega
    exact_mod_cast this
  have aux_sym_5406 : Tendsto (fun n : ℕ => (de : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt h_step_35206
  have h0 : Tendsto (fun n : ℕ =>
      logHeight ((u : Matrix (Fin 2) (Fin 2) K).mulVec (f.aux_sym_47^[n] v)) / (de : ℝ) ^ n -
        logHeight (f.aux_sym_47^[n] v) / (de : ℝ) ^ n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) ((tendsto_const_nhds : Tendsto (fun _ : ℕ => B) atTop (𝓝 B)).div_atTop aux_sym_5406)
    have hp : (0 : ℝ) < (de : ℝ) ^ n := pow_pos (by linarith) n
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (hB _) hp.le
  have h2 := ht.add h0
  rw [add_zero] at h2
  have h3 : Tendsto (fun n : ℕ => logHeight ((conj f u).aux_sym_47^[n]
      ((u : Matrix (Fin 2) (Fin 2) K).mulVec v)) / (de : ℝ) ^ n) atTop (𝓝 (aux_sym_6589 f v)) := by
    refine h2.congr (fun n => ?_)
    rw [matrix_lem_30]
    ring
  exact h3.limUnder_eq

theorem aux_lem_10836 : AuxStruct23.aux_sym_67 → AuxStruct23.aux_sym_7414 → AuxStruct23.aux_sym_9823 := fun _ h => aux_lem_8871 h

end M
end AuxNs604
