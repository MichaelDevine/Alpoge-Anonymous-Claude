module

public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyIff

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

section Descent

variable {σ : Type} (K : Subfield ℂ)

private theorem matrix_linear_mem_of_mvpoly_poly_lem_48 {f : MvPolynomial σ ℂ →ₗ[ℂ] ℂ} (hf : ∀ m, f (monomial m 1) ∈ K)
    {P : MvPolynomial σ ℂ} (hP : ∀ m, P.coeff m ∈ K) : f P ∈ K := by
  rw [P.as_sum, map_sum]
  refine K.sum_mem fun m _ => ?_
  have : monomial m (P.coeff m) = P.coeff m • monomial m (1 : ℂ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul]
  exact K.mul_mem (hP m) (hf m)

open Classical in
private def submoduleDef_42 {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W) (x : ℂ) (β : Fin n) :
    K :=
  if hx : x ∈ W then w.repr ⟨x, hx⟩ β else 0

private theorem matrix_linear_eq_zero_of_submodule_lem_22 {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (β : Fin n) : submoduleDef_42 K w 0 β = 0 := by
  simp only [submoduleDef_42, W.zero_mem, dite_true]
  have : (⟨0, W.zero_mem⟩ : W) = 0 := rfl
  rw [this, map_zero, Finsupp.zero_apply]

private theorem sum_eq_of_submodule_lem_16 {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W) {x : ℂ}
    (hx : x ∈ W) : ∑ β, (w β : ℂ) * (submoduleDef_42 K w x β : ℂ) = x := by
  have h := congrArg (fun y : W => (y : ℂ)) (w.sum_repr ⟨x, hx⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  conv_rhs => rw [← h]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [submoduleDef_42, hx, dite_true]
  rw [mul_comm]
  rfl

private def mvpolyPolyMvpolyDef_122 {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (P : MvPolynomial σ ℂ) (β : Fin n) : MvPolynomial σ ℂ :=
  ∑ m ∈ P.support, monomial m (submoduleDef_42 K w (P.coeff m) β : ℂ)

private theorem coeff_eq_of_mvpoly_poly_lem_408 {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (P : MvPolynomial σ ℂ) (β : Fin n) (m : σ →₀ ℕ) :
    (mvpolyPolyMvpolyDef_122 K w P β).coeff m = submoduleDef_42 K w (P.coeff m) β := by
  classical
  rw [mvpolyPolyMvpolyDef_122, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, matrix_linear_eq_zero_of_submodule_lem_22]; rfl

private theorem sum_eq_of_mvpoly_poly_lem_54 {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    {P : MvPolynomial σ ℂ} (hP : ∀ m, P.coeff m ∈ W) :
    ∑ β, (w β : ℂ) • mvpolyPolyMvpolyDef_122 K w P β = P := by
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_sum]
  simp only [coeff_smul, smul_eq_mul, coeff_eq_of_mvpoly_poly_lem_408]
  exact sum_eq_of_submodule_lem_16 K w (hP m)

private theorem mvpoly_poly_coeff_ne_zero_lem_24 {ι : Type}
    (ℓ : ι → (MvPolynomial σ ℂ × MvPolynomial σ ℂ) →ₗ[ℂ] ℂ)
    (hℓ : ∀ i m, ℓ i (monomial m 1, 0) ∈ K ∧ ℓ i (0, monomial m 1) ∈ K)
    (lam : (MvPolynomial σ ℂ × MvPolynomial σ ℂ) →ₗ[ℂ] ℂ) {A B : MvPolynomial σ ℂ}
    (hAB : ∀ i, ℓ i (A, B) = 0) (val_fld_4140 : lam (A, B) ≠ 0) :
    ∃ A' B' : MvPolynomial σ ℂ, (∀ m, A'.coeff m ∈ K) ∧ (∀ m, B'.coeff m ∈ K) ∧
      (∀ m, A'.coeff m ≠ 0 → A.coeff m ≠ 0) ∧ (∀ m, B'.coeff m ≠ 0 → B.coeff m ≠ 0) ∧
      (∀ i, ℓ i (A', B') = 0) ∧ lam (A', B') ≠ 0 := by
  classical
  let S : Finset ℂ := A.support.image A.coeff ∪ B.support.image B.coeff
  let W : Submodule K ℂ := Submodule.span K (S : Set ℂ)
  have hW : ∀ (P : MvPolynomial σ ℂ), (P = A ∨ P = B) → ∀ m, P.coeff m ∈ W := by
    intro P hP m
    by_cases hm : m ∈ P.support
    · refine Submodule.subset_span ?_
      rcases hP with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)
    · rw [notMem_support_iff.mp hm]; exact W.zero_mem
  let w := Module.finBasis K W
  have hind : LinearIndependent K (fun β => (w β : ℂ)) :=
    w.linearIndependent.map' W.subtype W.ker_subtype
  have hsum : ∀ f : (MvPolynomial σ ℂ × MvPolynomial σ ℂ) →ₗ[ℂ] ℂ,
      f (A, B) = ∑ β, (w β : ℂ) * f (mvpolyPolyMvpolyDef_122 K w A β, mvpolyPolyMvpolyDef_122 K w B β) := by
    intro f
    have hA := sum_eq_of_mvpoly_poly_lem_54 K w (hW A (Or.inl rfl))
    have hB := sum_eq_of_mvpoly_poly_lem_54 K w (hW B (Or.inr rfl))
    have : (A, B) = ∑ β, (w β : ℂ) • (mvpolyPolyMvpolyDef_122 K w A β, mvpolyPolyMvpolyDef_122 K w B β) := by
      ext1
      · rw [Prod.fst_sum]; simp only [Prod.smul_fst]; exact hA.symm
      · rw [Prod.snd_sum]; simp only [Prod.smul_snd]; exact hB.symm
    conv_lhs => rw [this]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  have h_coeff_hyp_20 : ∀ (P : MvPolynomial σ ℂ) β m, (mvpolyPolyMvpolyDef_122 K w P β).coeff m ∈ K := by
    intro P β m
    rw [coeff_eq_of_mvpoly_poly_lem_408]
    exact (submoduleDef_42 K w (P.coeff m) β).2
  have zmodDef_48 : ∀ i β, ℓ i (mvpolyPolyMvpolyDef_122 K w A β, mvpolyPolyMvpolyDef_122 K w B β) ∈ K := by
    intro i β
    have hsplit : ℓ i (mvpolyPolyMvpolyDef_122 K w A β, mvpolyPolyMvpolyDef_122 K w B β) =
        (ℓ i ∘ₗ LinearMap.inl ℂ _ _) (mvpolyPolyMvpolyDef_122 K w A β) +
          (ℓ i ∘ₗ LinearMap.inr ℂ _ _) (mvpolyPolyMvpolyDef_122 K w B β) := by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit]
    exact K.add_mem (matrix_linear_mem_of_mvpoly_poly_lem_48 K (fun m => (hℓ i m).1) (h_coeff_hyp_20 A β))
      (matrix_linear_mem_of_mvpoly_poly_lem_48 K (fun m => (hℓ i m).2) (h_coeff_hyp_20 B β))
  have h_exists_hyp_20 : ∀ i β, ℓ i (mvpolyPolyMvpolyDef_122 K w A β, mvpolyPolyMvpolyDef_122 K w B β) = 0 := by
    intro i
    have hz : ∑ β, (⟨ℓ i (mvpolyPolyMvpolyDef_122 K w A β, mvpolyPolyMvpolyDef_122 K w B β), zmodDef_48 i β⟩ : K) •
        (w β : ℂ) = 0 := by
      rw [← hAB i, hsum (ℓ i)]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Subfield.smul_def, smul_eq_mul, mul_comm]
    have h0 := Fintype.linearIndependent_iff.mp hind _ hz
    intro β
    exact congrArg Subtype.val (h0 β)
  obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum lam ▸ val_fld_4140)
  refine ⟨mvpolyPolyMvpolyDef_122 K w A β, mvpolyPolyMvpolyDef_122 K w B β, h_coeff_hyp_20 A β, h_coeff_hyp_20 B β, ?_, ?_,
    fun i => h_exists_hyp_20 i β, right_ne_zero_of_mul hβ⟩
  · intro m hm h
    rw [coeff_eq_of_mvpoly_poly_lem_408, h, matrix_linear_eq_zero_of_submodule_lem_22] at hm
    exact hm rfl
  · intro m hm h
    rw [coeff_eq_of_mvpoly_poly_lem_408, h, matrix_linear_eq_zero_of_submodule_lem_22] at hm
    exact hm rfl

end Descent

theorem matrix_linear_prop_lem_1926 (h : IsMvpolyPolyIffPred38 g M) :
    IsMvpolyPolyMatrixExistsPred44 g M := by
  intro hM τ _ I b A B d e hA hB coreArithmeticDef_2274 z hz _
  obtain ⟨ι, ℓ, hℓ, hiff⟩ := h hM I b
  let lam : (MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ ×
      MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) →ₗ[ℂ] ℂ :=
    (MvPolynomial.aeval (matrixDef_232 M τ z)).toLinearMap ∘ₗ LinearMap.snd ℂ _ _
  have val_fld_4140 : ∀ P Q, lam (P, Q) = eval (matrixDef_232 M τ z) Q := by
    intro P Q
    simp [lam]
  obtain ⟨A', B', h_step_hyp_56142, h_inj_hyp_182, h_step_hyp_51084, h_val_hyp_114, h_exists_hyp_20, coeff_ne_zero_of_val_lem⟩ :=
    mvpoly_poly_coeff_ne_zero_lem_24 (mvpolyPolyDef_190 M) ℓ hℓ lam ((hiff A B).mp coreArithmeticDef_2274)
      (by rw [val_fld_4140]; exact hz)
  refine ⟨A', B', h_step_hyp_56142, h_inj_hyp_182, ⟨fun m hm => hA.1 (h_step_hyp_51084 m hm), fun m hm => hA.2 (h_step_hyp_51084 m hm)⟩,
    ⟨fun m hm => hB.1 (h_val_hyp_114 m hm), fun m hm => hB.2 (h_val_hyp_114 m hm)⟩, (hiff A' B').mpr h_exists_hyp_20, ?_⟩
  rwa [val_fld_4140] at coeff_ne_zero_of_val_lem


section Linear

variable {σ : Type}

private theorem supp_coeff_mem_of_mvpoly_poly_lem_24 (f : (σ →₀ ℕ) → ℂ) (P : MvPolynomial σ ℂ) {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : ∑ m ∈ P.support, P.coeff m * f m = ∑ m ∈ s, P.coeff m * f m :=
  Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul]

private def mvpolyPolyDef_980 (f : (σ →₀ ℕ) → ℂ) : MvPolynomial σ ℂ →ₗ[ℂ] ℂ where
  toFun P := ∑ m ∈ P.support, P.coeff m * f m
  map_add' P Q := by
    classical
    rw [supp_coeff_mem_of_mvpoly_poly_lem_24 f (P + Q) (support_add (p := P) (q := Q)),
      supp_coeff_mem_of_mvpoly_poly_lem_24 f P Finset.subset_union_left, supp_coeff_mem_of_mvpoly_poly_lem_24 f Q Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (P + Q).coeff m = P.coeff m + Q.coeff m from by simp, add_mul]
  map_smul' r P := by
    rw [supp_coeff_mem_of_mvpoly_poly_lem_24 f (r • P) (support_smul (a := r) (f := P)), RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_smul, smul_eq_mul, mul_assoc]

private theorem supp_coeff_mem_of_mvpoly_poly_lem_94 (f : (σ →₀ ℕ) → ℂ) (P : MvPolynomial σ ℂ) :
    mvpolyPolyDef_980 f P = ∑ m ∈ P.support, P.coeff m * f m := rfl

private theorem matrix_linear_eq_lem_12754 (f : (σ →₀ ℕ) → ℂ) (m : σ →₀ ℕ) :
    mvpolyPolyDef_980 f (monomial m 1) = f m := by
  classical
  rw [supp_coeff_mem_of_mvpoly_poly_lem_94, supp_coeff_mem_of_mvpoly_poly_lem_24 f _ (support_monomial_subset (s := m) (a := (1 : ℂ))),
    Finset.sum_singleton]
  simp

private theorem matrix_linear_exists_of_mvpoly_poly_lem_88 {f : (σ →₀ ℕ) → ℂ} {P : MvPolynomial σ ℂ}
    (h : mvpolyPolyDef_980 f P ≠ 0) : ∃ m, f m ≠ 0 := by
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨m, right_ne_zero_of_mul hm⟩

private theorem supp_coeff_mem_of_mvpoly_poly_lem_8 (x : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval x P = ∑ m ∈ P.support, P.coeff m * eval x (monomial m 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← smul_eval, smul_monomial, smul_eq_mul, mul_one]

end Linear


section ConvexMeasureNs280

private def mvpolyPolyMatrixDef_42 {R : Type} [CommRing R] (I : Option (Fin g) → CoreArithmeticNs3768 g M) :
    Matrix (Option (Fin g)) (Option (Fin g)) (MvPolynomial (MatrixStruct6 g M) R) :=
  Matrix.of fun s t => t.elim (X (Sum.inl (Sum.inr (I s)))) fun j => X (Sum.inr (I s, j))

private def mvpolyPolyDef_1092 {R : Type} [CommRing R] (I : Option (Fin g) → CoreArithmeticNs3768 g M)
    (b : CoreArithmeticNs3768 g M) : MvPolynomial (MatrixStruct6 g M) R :=
  X (Sum.inl (Sum.inl b)) ^ 2 * X (Sum.inl (Sum.inr (I none))) ^ (g + 1)

private theorem mvpoly_poly_coeff_mem_lem_60 {τ : Type} (K : Subfield ℂ) (P : MvPolynomial τ K)
    (m : τ →₀ ℕ) : (MvPolynomial.map K.subtype P).coeff m ∈ K := by
  rw [coeff_map]
  exact (P.coeff m).2

private theorem mvpoly_poly_prop_lem_198 (K : Subfield ℂ) (I : Option (Fin g) → CoreArithmeticNs3768 g M) :
    MvPolynomial.map K.subtype (mvpolyPolyMatrixDef_42 (R := K) I).det = (mvpolyPolyMatrixDef_42 (R := ℂ) I).det := by
  rw [RingHom.map_det]
  congr 1
  ext s t
  cases t <;> simp [mvpolyPolyMatrixDef_42]

private theorem mvpoly_poly_prop_lem_60 (K : Subfield ℂ) (I : Option (Fin g) → CoreArithmeticNs3768 g M)
    (b : CoreArithmeticNs3768 g M) :
    MvPolynomial.map K.subtype (mvpolyPolyDef_1092 (R := K) I b) = mvpolyPolyDef_1092 (R := ℂ) I b := by
  simp [mvpolyPolyDef_1092]

private theorem matrix_linear_prop_of_matrix_lem_194 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → CoreArithmeticNs3768 g M) :
    eval (matrixDef_202 M τ z) (mvpolyPolyMatrixDef_42 (R := ℂ) I).det * (2 * Real.pi * Complex.I) ^ g =
      matrixDef_878 M τ z I := by
  have h_ne_zero_hyp_818 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  let v : Option (Fin g) → ℂ := fun t => t.elim 1 fun _ => 2 * Real.pi * Complex.I
  have core_arithmetic_eq_lem_15176 : ∏ t, v t = (2 * Real.pi * Complex.I) ^ g := by
    rw [Fintype.prod_option]
    simp [v]
  rw [RingHom.map_det, ← core_arithmetic_eq_lem_15176, mul_comm, ← Matrix.det_mul_row]
  unfold matrixDef_878
  congr 1
  ext s t
  cases t with
  | none => simp [v, mvpolyPolyMatrixDef_42, matrixDef_202, matrixDef_232]
  | some j =>
    simp only [v, mvpolyPolyMatrixDef_42, matrixDef_202, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Option.elim, eval_X, Sum.elim_inr, matrixDef_652]
    rw [mul_div_cancel₀ _ h_ne_zero_hyp_818]

end ConvexMeasureNs280

theorem matrix_linear_eq_lem_11642 : IsPolynomialRingsEqPred366 := by
  intro g M matrix_linear_eq_lem_5150 h_step_hyp_7594 huniq hM I b
  let K := mvpolyPolyDef_190 M
  let D : MvPolynomial (MatrixStruct6 g M) ℂ := (mvpolyPolyMatrixDef_42 (R := ℂ) I).det
  let Y : MvPolynomial (MatrixStruct6 g M) ℂ := mvpolyPolyDef_1092 (R := ℂ) I b
  let core_arithmetic_eq_lem_22754 : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ →ₗ[ℂ]
      MvPolynomial (MatrixStruct6 g M) ℂ := (rename Sum.inl).toLinearMap
  let h_mvpoly_poly_hyp_136 : (MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ ×
      MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) →ₗ[ℂ]
        MvPolynomial (MatrixStruct6 g M) ℂ :=
    LinearMap.mulRight ℂ D ∘ₗ core_arithmetic_eq_lem_22754 ∘ₗ LinearMap.snd ℂ _ _ -
      LinearMap.mulRight ℂ Y ∘ₗ core_arithmetic_eq_lem_22754 ∘ₗ LinearMap.fst ℂ _ _
  have hQ : ∀ A B, h_mvpoly_poly_hyp_136 (A, B) = rename Sum.inl B * D - rename Sum.inl A * Y := fun _ _ => rfl
  let ℓ : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) →
      (MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ ×
        MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) →ₗ[ℂ] ℂ := fun MatrixLinearOneNs2 =>
    mvpolyPolyDef_980 (fun m => matrixDef_720 m MatrixLinearOneNs2.1 MatrixLinearOneNs2.2) ∘ₗ h_mvpoly_poly_hyp_136
  have hℓ : ∀ MatrixLinearOneNs2 A B, ℓ MatrixLinearOneNs2 (A, B) = mvpolyPolyDef_1172 (h_mvpoly_poly_hyp_136 (A, B)) MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 := fun _ _ _ => rfl
  have h_step_hyp_18768 : ∀ (MatrixLinearOneNs2 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ)) m, mvpolyPolyDef_980 (fun m => matrixDef_720 m MatrixLinearOneNs2.1 MatrixLinearOneNs2.2)
      (monomial m 1) ∈ K := fun MatrixLinearOneNs2 m => by
    rw [matrix_linear_eq_lem_12754]; exact (h_step_hyp_7594 hM m MatrixLinearOneNs2.1 MatrixLinearOneNs2.2).1
  refine ⟨_, ℓ, fun MatrixLinearOneNs2 m => ⟨?_, ?_⟩, fun A B => ?_⟩
  · show mvpolyPolyDef_980 _ (h_mvpoly_poly_hyp_136 (monomial m 1, 0)) ∈ K
    have : h_mvpoly_poly_hyp_136 (monomial m 1, 0) = MvPolynomial.map K.subtype
        (-(rename Sum.inl (monomial m 1) * mvpolyPolyDef_1092 (R := K) I b)) := by
      simp [hQ, Y, map_rename, mvpoly_poly_prop_lem_60]
    rw [this]
    exact matrix_linear_mem_of_mvpoly_poly_lem_48 K (h_step_hyp_18768 MatrixLinearOneNs2) (mvpoly_poly_coeff_mem_lem_60 K _)
  · show mvpolyPolyDef_980 _ (h_mvpoly_poly_hyp_136 (0, monomial m 1)) ∈ K
    have : h_mvpoly_poly_hyp_136 (0, monomial m 1) = MvPolynomial.map K.subtype
        (rename Sum.inl (monomial m 1) * (mvpolyPolyMatrixDef_42 (R := K) I).det) := by
      simp [hQ, D, map_rename, mvpoly_poly_prop_lem_198]
    rw [this]
    exact matrix_linear_mem_of_mvpoly_poly_lem_48 K (h_step_hyp_18768 MatrixLinearOneNs2) (mvpoly_poly_coeff_mem_lem_60 K _)
  have h_ne_zero_hyp_818 : (2 * Real.pi * Complex.I) ^ g ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero)
  have heval : ∀ τ z, eval (matrixDef_202 M τ z) (h_mvpoly_poly_hyp_136 (A, B)) * (2 * Real.pi * Complex.I) ^ g =
      eval (matrixDef_232 M τ z) B * matrixDef_878 M τ z I -
        (2 * Real.pi * Complex.I) ^ g * eval (matrixDef_232 M τ z) A * matrixDef_668 M τ b ^ 2 *
          matrixDef_362 M τ z (I none) ^ (g + 1) := by
    intro τ z
    rw [← matrix_linear_prop_of_matrix_lem_194 τ z I, hQ]
    have h_eq_hyp_9790 : ∀ P : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ,
        eval (matrixDef_202 M τ z) (rename Sum.inl P) = eval (matrixDef_232 M τ z) P := by
      intro P
      rw [eval_rename]
      rfl
    rw [map_sub, map_mul, map_mul, h_eq_hyp_9790, h_eq_hyp_9790]
    simp only [D, Y, mvpolyPolyDef_1092, map_mul, map_pow, eval_X, matrixDef_202, Sum.elim_inl, matrixDef_232,
      Sum.elim_inr]
    ring
  have h_iff_hyp_26 : IsMvpolyPolyPropPred54 M I b A B ↔ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∀ z : Fin g → ℂ, eval (matrixDef_202 M τ z) (h_mvpoly_poly_hyp_136 (A, B)) = 0 := by
    refine forall_congr' fun τ => forall_congr' fun _ => forall_congr' fun z => ?_
    have hz := heval τ z
    constructor
    · intro h
      rw [h, sub_self] at hz
      exact (mul_eq_zero.mp hz).resolve_right h_ne_zero_hyp_818
    · intro h
      rw [h, zero_mul] at hz
      exact (sub_eq_zero.mp hz.symm)
  rw [h_iff_hyp_26]
  constructor
  · intro coreArithmeticDef_2274
    have h0 := huniq (M ^ 2) (fun MatrixLinearOneNs2 => ℓ MatrixLinearOneNs2 (A, B)) (pow_pos hM 2) (fun MatrixLinearOneNs2 hAv => ?_)
      (fun τ z hτ => by
        have := matrix_linear_eq_lem_5150 hM (h_mvpoly_poly_hyp_136 (A, B)) τ z hτ
        rw [coreArithmeticDef_2274 τ hτ z] at this
        exact this)
    · exact fun MatrixLinearOneNs2 => congrFun h0 MatrixLinearOneNs2
    · obtain ⟨m, hm⟩ := matrix_linear_exists_of_mvpoly_poly_lem_88 hAv
      exact (h_step_hyp_7594 hM m MatrixLinearOneNs2.1 MatrixLinearOneNs2.2).2 hm
  · intro h0 τ hτ z
    have h := (matrix_linear_eq_lem_5150 hM (h_mvpoly_poly_hyp_136 (A, B)) τ z hτ).2
    have hz : ∀ MatrixLinearOneNs2 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
        mvpolyPolyDef_1172 (h_mvpoly_poly_hyp_136 (A, B)) MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 * matrixDef_388 MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 τ z = 0 := by
      intro MatrixLinearOneNs2
      rw [← hℓ, h0 MatrixLinearOneNs2, zero_mul]
    simp only [hz] at h
    exact h.unique hasSum_zero

theorem matrix_linear_prop_lem_1298 (matrix_linear_eq_lem_5150 : IsMvpolyPolyMatrixLtPred6 g M)
    (h_step_hyp_7594 : IsMatrixNeZeroPred14 g M) (huniq : IsMatrixHasSumNormNeZeroPred g) :
    IsMvpolyPolyMatrixExistsPred44 g M :=
  matrix_linear_prop_lem_1926 (matrix_linear_eq_lem_11642 g M matrix_linear_eq_lem_5150 h_step_hyp_7594 huniq)

end Arithmetic2.AbelianHeights
