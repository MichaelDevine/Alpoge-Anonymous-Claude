module

public import Proofs.MvPolynomial.MvpolyLinearMapComplex6

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

section Descent

variable {σ : Type} (K : Subfield ℂ)

private theorem mem_of_mvpoly_linear_map_lem_4 {f : MvPolynomial σ ℂ →ₗ[ℂ] ℂ} (hf : ∀ m, f (monomial m 1) ∈ K)
    {P : MvPolynomial σ ℂ} (hP : ∀ m, P.coeff m ∈ K) : f P ∈ K := by
  rw [P.as_sum, map_sum]
  refine K.sum_mem fun m _ => ?_
  have : monomial m (P.coeff m) = P.coeff m • monomial m (1 : ℂ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul]
  exact K.mul_mem (hP m) (hf m)

open Classical in
private def submoduleComplexDef_2 {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W) (x : ℂ) (β : Fin n) :
    K :=
  if hx : x ∈ W then w.repr ⟨x, hx⟩ β else 0

private theorem eq_zero_of_submodule_complex_lem_3 {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (β : Fin n) : submoduleComplexDef_2 K w 0 β = 0 := by
  simp only [submoduleComplexDef_2, W.zero_mem, dite_true]
  have : (⟨0, W.zero_mem⟩ : W) = 0 := rfl
  rw [this, map_zero, Finsupp.zero_apply]

private theorem complex_sum_eq_of_submodule_lem_4 {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W) {x : ℂ}
    (hx : x ∈ W) : ∑ β, (w β : ℂ) * (submoduleComplexDef_2 K w x β : ℂ) = x := by
  have h := congrArg (fun y : W => (y : ℂ)) (w.sum_repr ⟨x, hx⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  conv_rhs => rw [← h]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [submoduleComplexDef_2, hx, dite_true]
  rw [mul_comm]
  rfl

private def mvpolySubmoduleComplexDef_2 {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (P : MvPolynomial σ ℂ) (β : Fin n) : MvPolynomial σ ℂ :=
  ∑ m ∈ P.support, monomial m (submoduleComplexDef_2 K w (P.coeff m) β : ℂ)

private theorem coeff_eq_of_mvpoly_submodule_lem {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (P : MvPolynomial σ ℂ) (β : Fin n) (m : σ →₀ ℕ) :
    (mvpolySubmoduleComplexDef_2 K w P β).coeff m = submoduleComplexDef_2 K w (P.coeff m) β := by
  classical
  rw [mvpolySubmoduleComplexDef_2, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, eq_zero_of_submodule_complex_lem_3]; rfl

private theorem complex_sum_eq_of_mvpoly_lem {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    {P : MvPolynomial σ ℂ} (hP : ∀ m, P.coeff m ∈ W) :
    ∑ β, (w β : ℂ) • mvpolySubmoduleComplexDef_2 K w P β = P := by
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_sum]
  simp only [coeff_smul, smul_eq_mul, coeff_eq_of_mvpoly_submodule_lem]
  exact complex_sum_eq_of_submodule_lem_4 K w (hP m)

private theorem mvpoly_complex_ne_zero_of_linear_map_lem {ι : Type}
    (ℓ : ι → (MvPolynomial σ ℂ × MvPolynomial σ ℂ) →ₗ[ℂ] ℂ)
    (hℓ : ∀ i m, ℓ i (monomial m 1, 0) ∈ K ∧ ℓ i (0, monomial m 1) ∈ K)
    (lam : (MvPolynomial σ ℂ × MvPolynomial σ ℂ) →ₗ[ℂ] ℂ) {A B : MvPolynomial σ ℂ}
    (hAB : ∀ i, ℓ i (A, B) = 0) (aux_sym_6910 : lam (A, B) ≠ 0) :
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
      f (A, B) = ∑ β, (w β : ℂ) * f (mvpolySubmoduleComplexDef_2 K w A β, mvpolySubmoduleComplexDef_2 K w B β) := by
    intro f
    have hA := complex_sum_eq_of_mvpoly_lem K w (hW A (Or.inl rfl))
    have hB := complex_sum_eq_of_mvpoly_lem K w (hW B (Or.inr rfl))
    have : (A, B) = ∑ β, (w β : ℂ) • (mvpolySubmoduleComplexDef_2 K w A β, mvpolySubmoduleComplexDef_2 K w B β) := by
      ext1
      · rw [Prod.fst_sum]; simp only [Prod.smul_fst]; exact hA.symm
      · rw [Prod.snd_sum]; simp only [Prod.smul_snd]; exact hB.symm
    conv_lhs => rw [this]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  have h_step_12688 : ∀ (P : MvPolynomial σ ℂ) β m, (mvpolySubmoduleComplexDef_2 K w P β).coeff m ∈ K := by
    intro P β m
    rw [coeff_eq_of_mvpoly_submodule_lem]
    exact (submoduleComplexDef_2 K w (P.coeff m) β).2
  have aux_sym_1515 : ∀ i β, ℓ i (mvpolySubmoduleComplexDef_2 K w A β, mvpolySubmoduleComplexDef_2 K w B β) ∈ K := by
    intro i β
    have hsplit : ℓ i (mvpolySubmoduleComplexDef_2 K w A β, mvpolySubmoduleComplexDef_2 K w B β) =
        (ℓ i ∘ₗ LinearMap.inl ℂ _ _) (mvpolySubmoduleComplexDef_2 K w A β) +
          (ℓ i ∘ₗ LinearMap.inr ℂ _ _) (mvpolySubmoduleComplexDef_2 K w B β) := by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit]
    exact K.add_mem (mem_of_mvpoly_linear_map_lem_4 K (fun m => (hℓ i m).1) (h_step_12688 A β))
      (mem_of_mvpoly_linear_map_lem_4 K (fun m => (hℓ i m).2) (h_step_12688 B β))
  have h_step_2799 : ∀ i β, ℓ i (mvpolySubmoduleComplexDef_2 K w A β, mvpolySubmoduleComplexDef_2 K w B β) = 0 := by
    intro i
    have hz : ∑ β, (⟨ℓ i (mvpolySubmoduleComplexDef_2 K w A β, mvpolySubmoduleComplexDef_2 K w B β), aux_sym_1515 i β⟩ : K) •
        (w β : ℂ) = 0 := by
      rw [← hAB i, hsum (ℓ i)]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Subfield.smul_def, smul_eq_mul, mul_comm]
    have h0 := Fintype.linearIndependent_iff.mp hind _ hz
    intro β
    exact congrArg Subtype.val (h0 β)
  obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum lam ▸ aux_sym_6910)
  refine ⟨mvpolySubmoduleComplexDef_2 K w A β, mvpolySubmoduleComplexDef_2 K w B β, h_step_12688 A β, h_step_12688 B β, ?_, ?_,
    fun i => h_step_2799 i β, right_ne_zero_of_mul hβ⟩
  · intro m hm h
    rw [coeff_eq_of_mvpoly_submodule_lem, h, eq_zero_of_submodule_complex_lem_3] at hm
    exact hm rfl
  · intro m hm h
    rw [coeff_eq_of_mvpoly_submodule_lem, h, eq_zero_of_submodule_complex_lem_3] at hm
    exact hm rfl

end Descent

theorem aux_lem_25394 (h : mvpolyLinearMapComplexDef_8 g M) :
    mvpolyMatrixComplexDef_16 g M := by
  intro hM τ _ I b A B d e hA hB aux_sym_8526 z hz _
  obtain ⟨ι, ℓ, hℓ, hiff⟩ := h hM I b
  let lam : (MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ ×
      MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) →ₗ[ℂ] ℂ :=
    (MvPolynomial.aeval (matrixComplexDef_45 M τ z)).toLinearMap ∘ₗ LinearMap.snd ℂ _ _
  have aux_sym_6910 : ∀ P Q, lam (P, Q) = eval (matrixComplexDef_45 M τ z) Q := by
    intro P Q
    simp [lam]
  obtain ⟨A', B', h_step_49704, h_step_31197, h_step_45236, h_step_19327, h_step_2799, aux_sym_8036⟩ :=
    mvpoly_complex_ne_zero_of_linear_map_lem (subfieldComplexDef M) ℓ hℓ lam ((hiff A B).mp aux_sym_8526)
      (by rw [aux_sym_6910]; exact hz)
  refine ⟨A', B', h_step_49704, h_step_31197, ⟨fun m hm => hA.1 (h_step_45236 m hm), fun m hm => hA.2 (h_step_45236 m hm)⟩,
    ⟨fun m hm => hB.1 (h_step_19327 m hm), fun m hm => hB.2 (h_step_19327 m hm)⟩, (hiff A' B').mpr h_step_2799, ?_⟩
  rwa [aux_sym_6910] at aux_sym_8036


section Linear

variable {σ : Type}

private theorem coeff_sum_eq_of_mvpoly_lem_11 (f : (σ →₀ ℕ) → ℂ) (P : MvPolynomial σ ℂ) {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : ∑ m ∈ P.support, P.coeff m * f m = ∑ m ∈ s, P.coeff m * f m :=
  Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul]

private def mvpolyLinearMapRingHomDef (f : (σ →₀ ℕ) → ℂ) : MvPolynomial σ ℂ →ₗ[ℂ] ℂ where
  toFun P := ∑ m ∈ P.support, P.coeff m * f m
  map_add' P Q := by
    classical
    rw [coeff_sum_eq_of_mvpoly_lem_11 f (P + Q) (support_add (p := P) (q := Q)),
      coeff_sum_eq_of_mvpoly_lem_11 f P Finset.subset_union_left, coeff_sum_eq_of_mvpoly_lem_11 f Q Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (P + Q).coeff m = P.coeff m + Q.coeff m from by simp, add_mul]
  map_smul' r P := by
    rw [coeff_sum_eq_of_mvpoly_lem_11 f (r • P) (support_smul (a := r) (f := P)), RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_smul, smul_eq_mul, mul_assoc]

private theorem coeff_sum_eq_of_mvpoly_lem_40 (f : (σ →₀ ℕ) → ℂ) (P : MvPolynomial σ ℂ) :
    mvpolyLinearMapRingHomDef f P = ∑ m ∈ P.support, P.coeff m * f m := rfl

private theorem eq_of_complex_lem_1022 (f : (σ →₀ ℕ) → ℂ) (m : σ →₀ ℕ) :
    mvpolyLinearMapRingHomDef f (monomial m 1) = f m := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_40, coeff_sum_eq_of_mvpoly_lem_11 f _ (support_monomial_subset (s := m) (a := (1 : ℂ))),
    Finset.sum_singleton]
  simp

private theorem ne_zero_of_mvpoly_complex_lem_9 {f : (σ →₀ ℕ) → ℂ} {P : MvPolynomial σ ℂ}
    (h : mvpolyLinearMapRingHomDef f P ≠ 0) : ∃ m, f m ≠ 0 := by
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨m, right_ne_zero_of_mul hm⟩

private theorem coeff_eval_eq_of_mvpoly_lem (x : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval x P = ∑ m ∈ P.support, P.coeff m * eval x (monomial m 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← smul_eval, smul_monomial, smul_eq_mul, mul_one]

end Linear


section AuxNs1114

private def mvpolyMatrixOptionDef {R : Type} [CommRing R] (I : Option (Fin g) → aux_sym_10374 g M) :
    Matrix (Option (Fin g)) (Option (Fin g)) (MvPolynomial (auxDef_912 g M) R) :=
  Matrix.of fun s t => t.elim (X (Sum.inl (Sum.inr (I s)))) fun j => X (Sum.inr (I s, j))

private def mvpolyDef_255 {R : Type} [CommRing R] (I : Option (Fin g) → aux_sym_10374 g M)
    (b : aux_sym_10374 g M) : MvPolynomial (auxDef_912 g M) R :=
  X (Sum.inl (Sum.inl b)) ^ 2 * X (Sum.inl (Sum.inr (I none))) ^ (g + 1)

private theorem mvpoly_coeff_mem_of_subfield_lem {τ : Type} (K : Subfield ℂ) (P : MvPolynomial τ K)
    (m : τ →₀ ℕ) : (MvPolynomial.map K.subtype P).coeff m ∈ K := by
  rw [coeff_map]
  exact (P.coeff m).2

private theorem mvpoly_det_eq_of_subfield_lem (K : Subfield ℂ) (I : Option (Fin g) → aux_sym_10374 g M) :
    MvPolynomial.map K.subtype (mvpolyMatrixOptionDef (R := K) I).det = (mvpolyMatrixOptionDef (R := ℂ) I).det := by
  rw [RingHom.map_det]
  congr 1
  ext s t
  cases t <;> simp [mvpolyMatrixOptionDef]

private theorem mvpoly_complex_eq_of_subfield_lem (K : Subfield ℂ) (I : Option (Fin g) → aux_sym_10374 g M)
    (b : aux_sym_10374 g M) :
    MvPolynomial.map K.subtype (mvpolyDef_255 (R := K) I b) = mvpolyDef_255 (R := ℂ) I b := by
  simp [mvpolyDef_255]

private theorem det_complex_of_matrix_lem_14 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → aux_sym_10374 g M) :
    eval (matrixComplexDef_38 M τ z) (mvpolyMatrixOptionDef (R := ℂ) I).det * (2 * Real.pi * Complex.I) ^ g =
      matrixDetComplexDef_71 M τ z I := by
  have h_step_23083 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  let v : Option (Fin g) → ℂ := fun t => t.elim 1 fun _ => 2 * Real.pi * Complex.I
  have aux_sym_6589 : ∏ t, v t = (2 * Real.pi * Complex.I) ^ g := by
    rw [Fintype.prod_option]
    simp [v]
  rw [RingHom.map_det, ← aux_sym_6589, mul_comm, ← Matrix.det_mul_row]
  unfold matrixDetComplexDef_71
  congr 1
  ext s t
  cases t with
  | none => simp [v, mvpolyMatrixOptionDef, matrixComplexDef_38, matrixComplexDef_45]
  | some j =>
    simp only [v, mvpolyMatrixOptionDef, matrixComplexDef_38, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Option.elim, eval_X, Sum.elim_inr, matrixComplexDerivDef_23]
    rw [mul_div_cancel₀ _ h_step_23083]

end AuxNs1114

theorem aux_lem_27629 : auxDef_3571 := by
  intro g M aux_sym_4200 h_step_6662 huniq hM I b
  let K := subfieldComplexDef M
  let D : MvPolynomial (auxDef_912 g M) ℂ := (mvpolyMatrixOptionDef (R := ℂ) I).det
  let Y : MvPolynomial (auxDef_912 g M) ℂ := mvpolyDef_255 (R := ℂ) I b
  let aux_sym_9758 : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ →ₗ[ℂ]
      MvPolynomial (auxDef_912 g M) ℂ := (rename Sum.inl).toLinearMap
  let h_step_45704 : (MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ ×
      MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) →ₗ[ℂ]
        MvPolynomial (auxDef_912 g M) ℂ :=
    LinearMap.mulRight ℂ D ∘ₗ aux_sym_9758 ∘ₗ LinearMap.snd ℂ _ _ -
      LinearMap.mulRight ℂ Y ∘ₗ aux_sym_9758 ∘ₗ LinearMap.fst ℂ _ _
  have hQ : ∀ A B, h_step_45704 (A, B) = rename Sum.inl B * D - rename Sum.inl A * Y := fun _ _ => rfl
  let ℓ : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) →
      (MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ ×
        MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) →ₗ[ℂ] ℂ := fun aux_sym_3574 =>
    mvpolyLinearMapRingHomDef (fun m => matrixComplexSumDef_15 m aux_sym_3574.1 aux_sym_3574.2) ∘ₗ h_step_45704
  have hℓ : ∀ aux_sym_3574 A B, ℓ aux_sym_3574 (A, B) = mvpolyMatrixComplexDef_41 (h_step_45704 (A, B)) aux_sym_3574.1 aux_sym_3574.2 := fun _ _ _ => rfl
  have h_step_16576 : ∀ (aux_sym_3574 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ)) m, mvpolyLinearMapRingHomDef (fun m => matrixComplexSumDef_15 m aux_sym_3574.1 aux_sym_3574.2)
      (monomial m 1) ∈ K := fun aux_sym_3574 m => by
    rw [eq_of_complex_lem_1022]; exact (h_step_6662 hM m aux_sym_3574.1 aux_sym_3574.2).1
  refine ⟨_, ℓ, fun aux_sym_3574 m => ⟨?_, ?_⟩, fun A B => ?_⟩
  · show mvpolyLinearMapRingHomDef _ (h_step_45704 (monomial m 1, 0)) ∈ K
    have : h_step_45704 (monomial m 1, 0) = MvPolynomial.map K.subtype
        (-(rename Sum.inl (monomial m 1) * mvpolyDef_255 (R := K) I b)) := by
      simp [hQ, Y, map_rename, mvpoly_complex_eq_of_subfield_lem]
    rw [this]
    exact mem_of_mvpoly_linear_map_lem_4 K (h_step_16576 aux_sym_3574) (mvpoly_coeff_mem_of_subfield_lem K _)
  · show mvpolyLinearMapRingHomDef _ (h_step_45704 (0, monomial m 1)) ∈ K
    have : h_step_45704 (0, monomial m 1) = MvPolynomial.map K.subtype
        (rename Sum.inl (monomial m 1) * (mvpolyMatrixOptionDef (R := K) I).det) := by
      simp [hQ, D, map_rename, mvpoly_det_eq_of_subfield_lem]
    rw [this]
    exact mem_of_mvpoly_linear_map_lem_4 K (h_step_16576 aux_sym_3574) (mvpoly_coeff_mem_of_subfield_lem K _)
  have h_step_23083 : (2 * Real.pi * Complex.I) ^ g ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero)
  have heval : ∀ τ z, eval (matrixComplexDef_38 M τ z) (h_step_45704 (A, B)) * (2 * Real.pi * Complex.I) ^ g =
      eval (matrixComplexDef_45 M τ z) B * matrixDetComplexDef_71 M τ z I -
        (2 * Real.pi * Complex.I) ^ g * eval (matrixComplexDef_45 M τ z) A * matrixComplexDef_138 M τ b ^ 2 *
          aux_sym_3667 M τ z (I none) ^ (g + 1) := by
    intro τ z
    rw [← det_complex_of_matrix_lem_14 τ z I, hQ]
    have h_step_55918 : ∀ P : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ,
        eval (matrixComplexDef_38 M τ z) (rename Sum.inl P) = eval (matrixComplexDef_45 M τ z) P := by
      intro P
      rw [eval_rename]
      rfl
    rw [map_sub, map_mul, map_mul, h_step_55918, h_step_55918]
    simp only [D, Y, mvpolyDef_255, map_mul, map_pow, eval_X, matrixComplexDef_38, Sum.elim_inl, matrixComplexDef_45,
      Sum.elim_inr]
    ring
  have h_step_12991 : mvpolyMatrixComplexDef_6 M I b A B ↔ ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      ∀ z : Fin g → ℂ, eval (matrixComplexDef_38 M τ z) (h_step_45704 (A, B)) = 0 := by
    refine forall_congr' fun τ => forall_congr' fun _ => forall_congr' fun z => ?_
    have hz := heval τ z
    constructor
    · intro h
      rw [h, sub_self] at hz
      exact (mul_eq_zero.mp hz).resolve_right h_step_23083
    · intro h
      rw [h, zero_mul] at hz
      exact (sub_eq_zero.mp hz.symm)
  rw [h_step_12991]
  constructor
  · intro aux_sym_8526
    have h0 := huniq (M ^ 2) (fun aux_sym_3574 => ℓ aux_sym_3574 (A, B)) (pow_pos hM 2) (fun aux_sym_3574 hAv => ?_)
      (fun τ z hτ => by
        have := aux_sym_4200 hM (h_step_45704 (A, B)) τ z hτ
        rw [aux_sym_8526 τ hτ z] at this
        exact this)
    · exact fun aux_sym_3574 => congrFun h0 aux_sym_3574
    · obtain ⟨m, hm⟩ := ne_zero_of_mvpoly_complex_lem_9 hAv
      exact (h_step_6662 hM m aux_sym_3574.1 aux_sym_3574.2).2 hm
  · intro h0 τ hτ z
    have h := (aux_sym_4200 hM (h_step_45704 (A, B)) τ z hτ).2
    have hz : ∀ aux_sym_3574 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
        mvpolyMatrixComplexDef_41 (h_step_45704 (A, B)) aux_sym_3574.1 aux_sym_3574.2 * matrixComplexExpDef_10 aux_sym_3574.1 aux_sym_3574.2 τ z = 0 := by
      intro aux_sym_3574
      rw [← hℓ, h0 aux_sym_3574, zero_mul]
    simp only [hz] at h
    exact h.unique hasSum_zero

theorem aux_lem_17858 (aux_sym_4200 : mvpolyMatrixComplexDef_18 g M)
    (h_step_6662 : matrixDef_301 g M) (huniq : matrixComplexNormDef_13 g) :
    mvpolyMatrixComplexDef_16 g M :=
  aux_lem_25394 (aux_lem_27629 g M aux_sym_4200 h_step_6662 huniq)

end aux_sym_5167.aux_sym_6953
