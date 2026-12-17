import Proofs.MvPolynomial.MvpolyPolyMatrixDefs2
import Proofs.Matrix.MatrixSubmoduleLinearMapEq34
import Proofs.Matrix.MatrixDetFinrankEqZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.aux_sym_8566
open Matrix aux_sym_6671.L
open NormedSpace (exp)
section
variable {n n' : ℕ} {V : Submodule ℝ (aux_sym_3583 n ℝ)} {A : aux_sym_5046 n ℝ} {y : aux_sym_3583 n ℝ}
open scoped Matrix.Norms.Operator in
theorem aux_lem_12981 (A : aux_sym_5046 n ℝ) (y : aux_sym_3583 n ℝ) :
    HasSum (fun k : ℕ => ((k + 1).factorial : ℝ)⁻¹ • A ^ k *ᵥ A *ᵥ y) (exp A *ᵥ y - y) := by
  have := (hasSum_nat_add_iff' 1).2 ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map (mulVec.addMonoidHomLeft y)
    (continuous_id.matrix_mulVec continuous_const))
  simp [pow_succ, smul_mulVec, mulVec.addMonoidHomLeft] at this ⊢
  exact this
variable (h : ∀ v ∈ V, A *ᵥ v ∈ V) (e : A *ᵥ y ∈ V)
include h e
theorem aux_sym_7336 (k : ℕ) : A ^ k *ᵥ A *ᵥ y ∈ V := by
  induction k with
  | zero => rwa [pow_zero, one_mulVec]
  | succ k i => rw [pow_succ', ← mulVec_mulVec]; exact h _ i
theorem aux_lem_6415 : exp A *ᵥ y - y ∈ V := V.closed_of_finiteDimensional.mem_of_tendsto (aux_lem_12981 A y).tendsto_sum_nat
  (.of_forall fun _ => sum_mem fun k _ => V.smul_mem _ (aux_sym_7336 h e k))
theorem aux_eq_lem_8174 {α : Matrix (Fin n') (Fin n) ℝ} {A' : aux_sym_5046 n' ℝ} {y' : aux_sym_3583 n' ℝ} (a : ∀ v ∈ V, α *ᵥ A *ᵥ v = A' *ᵥ α *ᵥ v)
    (b : α *ᵥ A *ᵥ y = A' *ᵥ y') : α *ᵥ (exp A *ᵥ y - y) = exp A' *ᵥ y' - y' := by
  have k : ∀ k : ℕ, α *ᵥ A ^ k *ᵥ A *ᵥ y = A' ^ k *ᵥ A' *ᵥ y' := fun k => by
    induction k with
    | zero => rwa [pow_zero, pow_zero, one_mulVec, one_mulVec]
    | succ k i => rw [pow_succ', pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, a _ (aux_sym_7336 h e k), i]
  refine ((aux_lem_12981 A y).map α.mulVecLin (continuous_const.matrix_mulVec continuous_id)).unique ?_
  simpa only [Function.comp_def, mulVecLin_apply, mulVec_smul, k] using aux_lem_12981 A' y'
end
variable {D : AuxStruct54} {x y Y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n}
theorem exp_eq_of_submodule_lem {V : Submodule ℝ (aux_sym_3583 D.n ℝ)} (h : y ∈ D.X) (s : Lie.Sub D.L V) (hV : ∀ x ∈ V, ad D.L ℝ y *ᵥ x ∈ V)
    (a : x ∈ D.X) (m : x - y ∈ V) : ∃ Y ∈ V, aux_sym_8204 D.L y Y ∧ x = exp (ad D.L ℝ Y) *ᵥ y := by
  have hp := aux_sym_10142 h
  rw [← aux_eq_lem_12938 h, (aux_lem_2630 hp).1] at a
  obtain ⟨b, aux_sym_9404, rfl⟩ := a
  replace m := (iff_of_submodule_lem_19 hp aux_sym_9404 s hV).1 m
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 hp) (aux_sym_9404.1.sym hp)
  obtain ⟨t, t1, o, k⟩ := spec hp aux_sym_9404.1 c
  replace k : b = aux_sym_4240 D.L y (fun a : t => c.E a *ᵥ y) Subtype.val := k
  have := o.aux_sym_110 hp Subtype.val (fun a => Real.log ((1 + a.1) / (1 - a.1))) fun a => by
    have := aux_lt_lem_806 (aux_lem_13689 hp) aux_sym_9404.2 (a := 1 - a.1) (by
      rw [sub_mulVec, one_mulVec, c.aux_eq_lem_5794, sub_smul, one_smul]) (t1 _ a.2).2
    rw [Real.exp_log (div_pos (add_pos one_pos (t1 _ a.2).1) this), mul_div_cancel₀ _ this.ne']
  rw [← k] at this
  refine ⟨_, sum_mem fun a _ => V.smul_mem _ ?_, aux_lem_14953 hp _, ((aux_iff_lem_883 aux_sym_9404).2 this).symm⟩
  have cm : c.E a * ad D.L ℝ b = ad D.L ℝ b * c.E a := by
    have := (Commute.all (fun x => by classical exact if x = a.1 then (1 : ℝ) else 0) id).map c.F
    rwa [c.id] at this
  have e1 : c.E a *ᵥ y ∈ V := by
    rw [← V.smul_mem_iff (t1 _ a.2).1.ne', ← c.aux_eq_lem_5794, mulVec_mulVec, ← cm, ← mulVec_mulVec, aux_eq_lem_10312]
    exact c.aux_sym_472 (s b m) _ _ (neg_mem (hV b m))
  refine V.smul_mem _ (s _ e1 _ ?_)
  rw [aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact add_mem e1 (V.smul_mem _ (hV _ (hV _ e1)))
theorem aux_mem_lem_300 (h : D.aux_sym_5787 U y) (m : Y ∈ aux_sym_4713 U) : ad D.L ℝ Y *ᵥ y ∈ aux_sym_4713 U := by
  rw [aux_eq_lem_10312]; exact neg_mem (aux_sym_10238 h.2.2 Y m)
theorem exp_mem_lem_5 (h : D.aux_sym_5787 U y) (m : Y ∈ aux_sym_4713 U) : exp (ad D.L ℝ Y) *ᵥ y ∈ D.aux_sym_179 U y :=
  ⟨exp_mem_lem_9 Y h.1, aux_lem_6415 (aux_lem_13239 h.2.1 Y m) (aux_mem_lem_300 h m)⟩
theorem aux_lem_19315 : normExpDef_9 := fun _ _ _ h _ => ⟨fun m => let ⟨Y, a, _, b⟩ := exp_eq_of_submodule_lem h.1 (aux_lem_13239 h.2.1) (aux_sym_10238 h.2.2) m.1 m.2; ⟨Y, a, b⟩,
  fun ⟨_, a, b⟩ => b ▸ exp_mem_lem_5 h a⟩
theorem eq_of_matrix_lem_865 {n n' : ℕ} {U : aux_sym_5898 n} {A B : Matrix (Fin n') (Fin n) ℝ} (h : ∀ x ∈ U, A *ᵥ aux_sym_8218 x = B *ᵥ aux_sym_8218 x) :
    ∀ x ∈ aux_sym_4713 U, A *ᵥ x = B *ᵥ x := (aux_lem_31391 (W := LinearMap.eqLocus A.mulVecLin B.mulVecLin)).2 h
theorem aux_sym_10676 : auxDef_3783 := by
  intro D D' U α y y₁ ⟨h, h₁, r⟩ x m
  obtain ⟨Y, a, rfl⟩ := (aux_lem_19315 D U y h.1 x).1 m
  rw [aux_eq_lem_8174 (A' := ad D'.L ℝ (aux_sym_4062 α *ᵥ Y)) (y' := y₁) (aux_lem_13239 h.1.2.1 Y a) (aux_mem_lem_300 h.1 a) (fun v c => ?_) ?_, add_sub_cancel]
  · exact exp_mem_lem_9 _ h₁
  · rw [aux_eq_lem_10312, aux_eq_lem_10312 (aux_sym_4062 α *ᵥ Y), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
    refine congrArg _ (eq_of_matrix_lem_865 (fun w d => ?_) Y a)
    rw [← mulVec_mulVec, ← mulVec_mulVec, eq_of_matrix_lem_481, (r w d).2]
  · rw [mulVec_mulVec, mulVec_mulVec]
    refine eq_of_matrix_lem_865 (fun z c => ?_) v c
    rw [← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_10312, aux_eq_lem_10312 (aux_sym_4062 α *ᵥ Y), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
    refine congrArg _ (eq_of_matrix_lem_865 (fun w d => ?_) Y a)
    rw [← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_7051, eq_of_matrix_lem_481, eq_of_matrix_lem_481, eq_of_matrix_lem_481, aux_eq_lem_7051, (r z c).1 w d]

end aux_sym_6671.aux_sym_2902.aux_sym_8566
