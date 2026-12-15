import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearNs1490
import Proofs.MatrixLinear.LMatrixLinearEqPart2
import Proofs.ComplexAnalytic.LComplexAnalyticExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs2232
open Matrix PureShimura.L
open NormedSpace (exp)
section
variable {n n' : ℕ} {V : Submodule ℝ (IsPolynomialRingsEqPred490 n ℝ)} {A : CoreArithmeticNs1920 n ℝ} {y : IsPolynomialRingsEqPred490 n ℝ}
open scoped Matrix.Norms.Operator in
theorem matrix_sum_prod_eq_lem (A : CoreArithmeticNs1920 n ℝ) (y : IsPolynomialRingsEqPred490 n ℝ) :
    HasSum (fun k : ℕ => ((k + 1).factorial : ℝ)⁻¹ • A ^ k *ᵥ A *ᵥ y) (exp A *ᵥ y - y) := by
  have := (hasSum_nat_add_iff' 1).2 ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map (mulVec.addMonoidHomLeft y)
    (continuous_id.matrix_mulVec continuous_const))
  simp [pow_succ, smul_mulVec, mulVec.addMonoidHomLeft] at this ⊢
  exact this
variable (h : ∀ v ∈ V, A *ᵥ v ∈ V) (e : A *ᵥ y ∈ V)
include h e
theorem submodule_lt_lem_10 (k : ℕ) : A ^ k *ᵥ A *ᵥ y ∈ V := by
  induction k with
  | zero => rwa [pow_zero, one_mulVec]
  | succ k i => rw [pow_succ', ← mulVec_mulVec]; exact h _ i
theorem polynomial_rings_le_lem_380 : exp A *ᵥ y - y ∈ V := V.closed_of_finiteDimensional.mem_of_tendsto (matrix_sum_prod_eq_lem A y).tendsto_sum_nat
  (.of_forall fun _ => sum_mem fun k _ => V.smul_mem _ (submodule_lt_lem_10 h e k))
theorem linear_recurrence_eq_lem_504 {α : Matrix (Fin n') (Fin n) ℝ} {A' : CoreArithmeticNs1920 n' ℝ} {y' : IsPolynomialRingsEqPred490 n' ℝ} (a : ∀ v ∈ V, α *ᵥ A *ᵥ v = A' *ᵥ α *ᵥ v)
    (b : α *ᵥ A *ᵥ y = A' *ᵥ y') : α *ᵥ (exp A *ᵥ y - y) = exp A' *ᵥ y' - y' := by
  have k : ∀ k : ℕ, α *ᵥ A ^ k *ᵥ A *ᵥ y = A' ^ k *ᵥ A' *ᵥ y' := fun k => by
    induction k with
    | zero => rwa [pow_zero, pow_zero, one_mulVec, one_mulVec]
    | succ k i => rw [pow_succ', pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, a _ (submodule_lt_lem_10 h e k), i]
  refine ((matrix_sum_prod_eq_lem A y).map α.mulVecLin (continuous_const.matrix_mulVec continuous_id)).unique ?_
  simpa only [Function.comp_def, mulVecLin_apply, mulVec_smul, k] using matrix_sum_prod_eq_lem A' y'
end
variable {D : PolynomialRingsNs280} {x y Y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n}
theorem matrix_linear_exists_of_submodule_lem_46 {V : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)} (h : y ∈ D.X) (s : Lie.Sub D.L V) (hV : ∀ x ∈ V, ad D.L ℝ y *ᵥ x ∈ V)
    (a : x ∈ D.X) (m : x - y ∈ V) : ∃ Y ∈ V, MatrixLinearNs2128 D.L y Y ∧ x = exp (ad D.L ℝ Y) *ᵥ y := by
  have hp := matrix_linear_mem_lem_2604 h
  rw [← matrix_linear_iff_lem_1008 h, (closed_eq_lem_2 hp).1] at a
  obtain ⟨b, coreArithmeticDef_2492, rfl⟩ := a
  replace m := (matrix_linear_iff_of_submodule_lem_54 hp coreArithmeticDef_2492 s hV).1 m
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 hp) (coreArithmeticDef_2492.1.sym hp)
  obtain ⟨t, t1, o, k⟩ := spec hp coreArithmeticDef_2492.1 c
  replace k : b = CoreArithmeticNs1650 D.L y (fun a : t => c.E a *ᵥ y) Subtype.val := k
  have := o.sum_eq_lem_20 hp Subtype.val (fun a => Real.log ((1 + a.1) / (1 - a.1))) fun a => by
    have := matrix_linear_lt_lem_284 (matrix_linear_eq_lem_5762 hp) coreArithmeticDef_2492.2 (a := 1 - a.1) (by
      rw [sub_mulVec, one_mulVec, c.matrix_linear_lt_lem_158, sub_smul, one_smul]) (t1 _ a.2).2
    rw [Real.exp_log (div_pos (add_pos one_pos (t1 _ a.2).1) this), mul_div_cancel₀ _ this.ne']
  rw [← k] at this
  refine ⟨_, sum_mem fun a _ => V.smul_mem _ ?_, matrix_linear_eq_lem_6326 hp _, ((cont_iff_lem coreArithmeticDef_2492).2 this).symm⟩
  have cm : c.E a * ad D.L ℝ b = ad D.L ℝ b * c.E a := by
    have := (Commute.all (fun x => by classical exact if x = a.1 then (1 : ℝ) else 0) id).map c.F
    rwa [c.id] at this
  have e1 : c.E a *ᵥ y ∈ V := by
    rw [← V.smul_mem_iff (t1 _ a.2).1.ne', ← c.matrix_linear_lt_lem_158, mulVec_mulVec, ← cm, ← mulVec_mulVec, matrix_eq_lem_1910]
    exact c.artin_galois_exists_of_submodule_lem (s b m) _ _ (neg_mem (hV b m))
  refine V.smul_mem _ (s _ e1 _ ?_)
  rw [matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact add_mem e1 (V.smul_mem _ (hV _ (hV _ e1)))
theorem matrix_linear_mem_lem_278 (h : D.ArtinGaloisNs1668 U y) (m : Y ∈ matrixLinearDef_666 U) : ad D.L ℝ Y *ᵥ y ∈ matrixLinearDef_666 U := by
  rw [matrix_eq_lem_1910]; exact neg_mem (matrix_linear_mem_of_submodule_lem_232 h.2.2 Y m)
theorem matrix_linear_mem_lem_928 (h : D.ArtinGaloisNs1668 U y) (m : Y ∈ matrixLinearDef_666 U) : exp (ad D.L ℝ Y) *ᵥ y ∈ D.submoduleAbsDef U y :=
  ⟨cont_mem_lem_18 Y h.1, polynomial_rings_le_lem_380 (matrix_linear_iff_lem_510 h.2.1 Y m) (matrix_linear_mem_lem_278 h m)⟩
theorem matrix_mem_lem_164 : IsMatrixLinearIffPred136 := fun _ _ _ h _ => ⟨fun m => let ⟨Y, a, _, b⟩ := matrix_linear_exists_of_submodule_lem_46 h.1 (matrix_linear_iff_lem_510 h.2.1) (matrix_linear_mem_of_submodule_lem_232 h.2.2) m.1 m.2; ⟨Y, a, b⟩,
  fun ⟨_, a, b⟩ => b ▸ matrix_linear_mem_lem_928 h a⟩
theorem matrix_linear_mem_of_matrix_lem_70 {n n' : ℕ} {U : MatrixLinearNs1520 n} {A B : Matrix (Fin n') (Fin n) ℝ} (h : ∀ x ∈ U, A *ᵥ matrix_linear_prop_of_prime_lem_26 x = B *ᵥ matrix_linear_prop_of_prime_lem_26 x) :
    ∀ x ∈ matrixLinearDef_666 U, A *ᵥ x = B *ᵥ x := (submodule_iff_lem_198 (W := LinearMap.eqLocus A.mulVecLin B.mulVecLin)).2 h
theorem core_arithmetic_eq_lem_24986 : IsMatrixLinearMemPred18 := by
  intro D D' U α y y₁ ⟨h, h₁, r⟩ x m
  obtain ⟨Y, a, rfl⟩ := (matrix_mem_lem_164 D U y h.1 x).1 m
  rw [linear_recurrence_eq_lem_504 (A' := ad D'.L ℝ (submoduleMatrixMatrixDef_2 α *ᵥ Y)) (y' := y₁) (matrix_linear_iff_lem_510 h.1.2.1 Y a) (matrix_linear_mem_lem_278 h.1 a) (fun v c => ?_) ?_, add_sub_cancel]
  · exact cont_mem_lem_18 _ h₁
  · rw [matrix_eq_lem_1910, matrix_eq_lem_1910 (submoduleMatrixMatrixDef_2 α *ᵥ Y), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
    refine congrArg _ (matrix_linear_mem_of_matrix_lem_70 (fun w d => ?_) Y a)
    rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_eq_lem_1592, (r w d).2]
  · rw [mulVec_mulVec, mulVec_mulVec]
    refine matrix_linear_mem_of_matrix_lem_70 (fun z c => ?_) v c
    rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_eq_lem_1910, matrix_eq_lem_1910 (submoduleMatrixMatrixDef_2 α *ᵥ Y), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
    refine congrArg _ (matrix_linear_mem_of_matrix_lem_70 (fun w d => ?_) Y a)
    rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_6016, matrix_eq_lem_1592, matrix_eq_lem_1592, matrix_eq_lem_1592, matrix_linear_eq_lem_6016, (r z c).1 w d]

end PureShimura.MatrixLinearNs806.MatrixLinearNs2232
