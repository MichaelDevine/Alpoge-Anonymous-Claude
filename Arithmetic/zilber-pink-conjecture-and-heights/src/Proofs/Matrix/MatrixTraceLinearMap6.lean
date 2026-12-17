import Proofs.Matrix.MatrixDetTrace3
import Proofs.Matrix.MatrixSubmoduleLinearMap28

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix Complex aux_sym_9078 aux_sym_9078.AuxNs6879
open scoped Kronecker
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def aux_sym_5049 {R : Type} (Y : Matrix ι ι R) : Matrix (ι × ι) Unit R := Matrix.of fun p _ => Y p.1 p.2
theorem matrix_eq_lem_63 {R : Type} [CommRing R] (X Y : Matrix ι ι R) : (X ⊗ₖ (1 : Matrix ι ι R)) * aux_sym_5049 Y = aux_sym_5049 (X * Y) := by
  ext ⟨i, j⟩ u; simp [aux_sym_5049, mul_apply, Fintype.sum_prod_type, one_apply]
omit [DecidableEq ι] in
theorem trace_eq_of_matrix_lem_10 (X Y : Matrix ι ι ℚ) : ((aux_sym_5049 Xᵀ)ᵀ * aux_sym_5049 Y).trace = (X * Y).trace := by
  simp only [trace, diag, aux_sym_5049, mul_apply, Fintype.sum_prod_type_right, transpose_apply, of_apply, Fintype.sum_unique]
theorem aux_sym_8905 (O : Subring (Matrix ι ι ℤ)) {N : ℕ} (hN : 0 < N) (h : ∀ x, N • x ∈ O) :
    ∃ (n : ℕ) (B : Matrix (ι × ι) (Fin n) ℚ) (B' : Matrix (Fin n) (ι × ι) ℚ), aux_sym_10136 B ∧ B * B' = 1 ∧ B' * B = 1 ∧
      (∀ w ∈ O, aux_sym_10136 (B' * (aux_sym_7081 w ⊗ₖ (1 : Matrix ι ι ℚ)) * B)) ∧
      (∀ z : Matrix (Fin n) Unit ℚ, aux_sym_10136 z → ∃ w ∈ O, B * z = aux_sym_5049 (aux_sym_7081 w)) ∧ aux_sym_10136 (B' * aux_sym_5049 1) := by
  let cur : (ι × ι → ℤ) →ₗ[ℤ] Matrix ι ι ℤ :=
    { toFun x := Matrix.of fun i j => x (i, j), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  obtain ⟨n, B, C, a, b, m⟩ := aux_sym_5846 ((AddSubgroup.toIntSubmodule O.toAddSubgroup).comap cur) N fun x => h (cur x)
  replace m : ∀ x, cur x ∈ O ↔ ∃ y, B *ᵥ y = x := m
  have aux_sym_3759 : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have b' : ((N : ℚ)⁻¹ • aux_sym_7081 C) * aux_sym_7081 B = 1 := by
    rw [Matrix.smul_mul, ← aux_lem_29046, b, eq_of_matrix_lem_325, matrix_eq_lem_14, inv_smul_smul₀ aux_sym_3759]
  have key : ∀ (μ : Type) (X : Matrix (ι × ι) μ ℤ), (∀ j, cur (fun p => X p j) ∈ O) → aux_sym_10136 (((N : ℚ)⁻¹ • aux_sym_7081 C) * aux_sym_7081 X) :=
    fun μ X hX => by
      choose y hy using fun j => (m _).1 (hX j)
      have : X = B * (Matrix.of y)ᵀ := by ext p j; exact (congrFun (hy j) p).symm
      rw [this, aux_lem_29046, ← Matrix.mul_assoc, b', Matrix.one_mul]; exact of_matrix_lem_47 _
  refine ⟨n, aux_sym_7081 B, (N : ℚ)⁻¹ • aux_sym_7081 C, of_matrix_lem_47 _, ?_, b', fun w hw => ?_, fun z hz => ?_, ?_⟩
  · rw [Matrix.mul_smul, ← aux_lem_29046, a, eq_of_matrix_lem_325, matrix_eq_lem_14, inv_smul_smul₀ aux_sym_3759]
  · have : aux_sym_7081 w ⊗ₖ (1 : Matrix ι ι ℚ) = aux_sym_7081 (w ⊗ₖ (1 : Matrix ι ι ℤ)) := by ext p q; simp [aux_sym_7081, one_apply]
    rw [this, Matrix.mul_assoc, ← aux_lem_29046]
    refine key _ _ fun j => ?_
    have e : cur (fun p => ((w ⊗ₖ (1 : Matrix ι ι ℤ)) * B) p j) = w * cur fun         p => B p j := by
      ext r s; exact congrFun (congrFun (matrix_eq_lem_63 w (cur fun p => B p j)) (r, s))      ()
    rw [e]
    exact O.mul_mem hw ((m _).2 ⟨Pi.single j 1, by ext p; simp⟩)
  · obtain ⟨z, rfl⟩ := hz.ex
    exact ⟨_, (m _).2 ⟨fun i => z i (), rfl⟩, by rw [← aux_lem_29046]; rfl⟩
  · rw [← matrix_eq_lem_14]; exact key Unit (aux_sym_5049 1) fun _ => O.one_mem

theorem aux_lem_31773 {G : ℕ} (f : aux_sym_6975 G ≃ ι) {Q : Matrix ι (aux_sym_6975 G) ℚ} {Q' : Matrix (aux_sym_6975 G) ι ℚ} (h2 : Q' * Q = 1) {Ω : Matrix ι ι ℚ}
    (h_step_54887 : Ω.submatrix f f = J (Fin G) ℚ) (h : Qᵀ * Ω * Q = J (Fin G) ℚ) :
    ∃ α ∈ symplecticGroup (Fin G) ℚ, ∀ X : Matrix ι ι ℚ, α * X.submatrix f f * α⁻¹ = Q' * X * Q := by
  have a : Q'.submatrix id f * Q.submatrix f id = 1 := by rw [submatrix_mul_equiv, h2]; rfl
  have b : (Q.submatrix f id)ᵀ * J (Fin G) ℚ * Q.submatrix f id = J (Fin G) ℚ := by
    nth_rw 1 [← h_step_54887]
    rw [transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, h]; rfl
  refine ⟨Q'.submatrix id f, SymplecticGroup.mem_iff'.2 ?_, fun X => ?_⟩
  · nth_rw 1 [← b]
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, mul_eq_one_comm.1 a, transpose_one, one_mul, mul_one]
  · rw [inv_eq_right_inv a, submatrix_mul_equiv, submatrix_mul_equiv]; rfl
end
variable {g : ℕ}
abbrev aux_sym_7328 (g : ℕ) := aux_sym_6975 g × auxDef_2202
abbrev aux_sym_11009 (g : ℕ) := Fintype.card (Fin g × aux_sym_7328 g)
def aux_sym_2 (g : ℕ) : Fin (aux_sym_11009 g) ≃ Fin g × aux_sym_7328 g := (Fintype.equivFin _).symm

theorem aux_lem_12047 (O : Subring (AuxNs196 g ℤ)) {N : ℕ} (hN : 0 < N) (h : ∀ x, N • x ∈ O) :
    ∃ α ∈ symplecticGroup (Fin (aux_sym_11009 g)) ℚ,
      (∀ w ∈ O, J (Fin g) ℤ * wᵀ * -J (Fin g) ℤ ∈ O → aux_sym_10136 (α * aux_decl_102 (aux_sym_2758 (aux_sym_2 g)) ℚ (aux_sym_345 w) * α⁻¹)) ∧
      (∀ Y, aux_sym_10136 (α * aux_decl_102 (aux_sym_2758 (aux_sym_2 g)) ℚ Y * α⁻¹) → ∃ w ∈ O, aux_sym_345 w = Y) ∧
      ∀ A : AuxNs196 g ℤ, ∃ A' : AuxNs196 (aux_sym_11009 g) ℤ, ∀ Y, (aux_sym_345 A' * (α * aux_decl_102 (aux_sym_2758 (aux_sym_2 g)) ℚ Y * α⁻¹)).trace = (aux_sym_345 A * Y).trace := by
  obtain ⟨n, B, B', z, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ := aux_sym_8905 O hN h
  have aux_sym_4226 : ∀ {μ : Type} (X : Matrix (aux_sym_6975 g × aux_sym_6975 g) μ ℚ), B * (B' * X) = X := fun X => by
    rw [← Matrix.mul_assoc, aux_sym_8407, Matrix.one_mul]
  obtain ⟨y₀, aux_sym_7089, h_step_40029⟩ : ∃ y₀ : Matrix (Fin n) Unit ℚ, aux_sym_10136 y₀ ∧ B * y₀ = aux_sym_5049 (1 : AuxNs196 g ℚ) := ⟨_, aux_sym_7089, aux_sym_4226 _⟩
  have aux_sym_3940 : ∀ {μ : Type} (X : Matrix (aux_sym_6975 g × aux_sym_6975 g) μ ℚ), B'ᵀ * (Bᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← transpose_mul, aux_sym_8407, transpose_one, Matrix.one_mul]
  have km : ∀ {μ : Type} (X Y : AuxNs196 g ℚ) (Z : Matrix (aux_sym_6975 g × aux_sym_6975 g) μ ℚ), (X ⊗ₖ (1 : AuxNs196 g ℚ)) * ((Y ⊗ₖ (1 : AuxNs196 g ℚ)) * Z) =
      ((X * Y) ⊗ₖ (1 : AuxNs196 g ℚ)) * Z := fun X Y Z => by rw [← Matrix.mul_assoc, ← mul_kronecker_mul, mul_one]
  obtain ⟨G, Q, Q', aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, p, i, zp, aux_sym_2279, aux_sym_4065, -⟩ := aux_sym_4294 (Bᵀ * (J (Fin g) ℚ ⊗ₖ (1 : AuxNs196 g ℚ)) * B)
    (B' * ((-J (Fin g) ℚ) ⊗ₖ (1 : AuxNs196 g ℚ)) * B'ᵀ) ((z.aux_sym_79.mul ((show aux_sym_10136 (J (Fin g) ℚ) by rw [← aux_eq_lem_6975]; exact of_matrix_lem_47 _).aux_sym_6806 matrix_lem_66)).mul z)
    (by
      have : (-J (Fin g) ℚ) ⊗ₖ (1 : AuxNs196 g ℚ) = -(J (Fin g) ℚ ⊗ₖ (1 : AuxNs196 g ℚ)) := by ext i j; simp
      rw [transpose_mul, transpose_mul, transpose_transpose, aux_sym_1691, J_transpose, transpose_one, this, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc])
    (by simp only [Matrix.mul_assoc, aux_sym_3940, km, neg_mul, J_squared, neg_neg, one_kronecker_one, Matrix.one_mul, aux_sym_6691])
  have r : ∀ (C : Matrix (Fin n) (aux_sym_6975 g × aux_sym_6975 g) ℚ) (R : Matrix (aux_sym_6975 G) (Fin n × auxDef_2202) ℚ)
      (X : Matrix (aux_sym_6975 g × aux_sym_6975 g) (aux_sym_6975 g × aux_sym_6975 g) ℚ),
      R * (C ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)) * (X ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)) * ((B ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)) * Q) =
        R * ((C * X * B) ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)) * Q := fun C R X => by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc R, Matrix.mul_assoc R, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, mul_one]
  obtain rfl : G = aux_sym_11009 g := by
    have t1 := trace_mul_comm Q Q'
    have t2 := trace_mul_comm B B'
    rw [aux_sym_1323, aux_sym_1492, trace_one, trace_one, Nat.cast_inj] at t1
    rw [aux_sym_8407, aux_sym_6691, trace_one, trace_one, Nat.cast_inj] at t2
    simp only [aux_sym_11009, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at t1 t2 ⊢
    rw [← t2] at t1; nlinarith
  have d : ∀ Y : AuxNs196 g ℚ, ((Y ⊗ₖ (1 : AuxNs196 g ℚ)) ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)).submatrix
      ((aux_sym_2758 (aux_sym_2 g)).trans (Equiv.prodAssoc _ _ _).symm) ((aux_sym_2758 (aux_sym_2 g)).trans (Equiv.prodAssoc _ _ _).symm) =
        aux_decl_102 (aux_sym_2758 (aux_sym_2 g)) ℚ Y := fun Y => by
    rw [aux_lem_13434, ← one_kronecker_one (m := aux_sym_6975 g) (n := auxDef_2202)]; ext a b; exact mul_assoc _ _ _
  obtain ⟨α, a1, a2⟩ := aux_lem_31773 ((aux_sym_2758 (aux_sym_2 g)).trans (Equiv.prodAssoc _ _ _).symm) (Q := (B ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)) * Q)
    (Q' := Q' * (B' ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ))) (by
      have := r B' Q' 1
      rwa [one_kronecker_one, Matrix.mul_one, Matrix.mul_one, aux_sym_6691, one_kronecker_one, Matrix.mul_one, aux_sym_1492] at this)
    ((d _).trans (aux_eq_lem_10050 _ _)) (by rw [transpose_mul, aux_sym_1691, transpose_one, r, aux_sym_4257])
  have a3 : ∀ Y, α * aux_decl_102 (aux_sym_2758 (aux_sym_2 g)) ℚ Y * α⁻¹ = Q' * ((B' * (Y ⊗ₖ (1 : AuxNs196 g ℚ)) * B) ⊗ₖ (1 : Matrix auxDef_2202 auxDef_2202 ℚ)) * Q :=
    fun Y => by rw [← d, a2, r]
  have aux_sym_6438 : ∀ Y : AuxNs196 g ℚ, B * (p * (α * aux_decl_102 (aux_sym_2758 (aux_sym_2 g)) ℚ Y * α⁻¹) * i * y₀) = aux_sym_5049 Y := fun Y => by
    rw [a3, aux_sym_4065]; simp only [Matrix.mul_assoc, aux_sym_4226, h_step_40029, matrix_eq_lem_63, mul_one]
  refine ⟨α, a1, fun w aux_sym_3055 aux_sym_2416 => ?_, fun Y y => ?_, fun A => ?_⟩
  · rw [a3]
    refine aux_sym_9620 _ (aux_sym_5404 w aux_sym_3055) ?_
    have := (aux_sym_5404 _ aux_sym_2416).aux_sym_79
    rw [aux_lem_29046, aux_lem_29046, eq_of_matrix_lem_561, aux_eq_lem_6975, show aux_sym_7081 wᵀ = (aux_sym_345 w)ᵀ from rfl] at this
    simpa only [transpose_mul, aux_sym_1691, transpose_one, transpose_neg, J_transpose, neg_neg, transpose_transpose,
      Matrix.mul_assoc, aux_sym_4226, km] using this
  · obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := aux_sym_9087 _ (((zp.mul y).mul aux_sym_2279).mul aux_sym_7089)
    rw [aux_sym_6438] at aux_sym_2416
    exact ⟨w, aux_sym_3055, by ext a b; exact (congrFun (congrFun aux_sym_2416 (a, b)) ()).symm⟩
  · have aux_sym_5491 : aux_sym_10136 (aux_sym_5049 (aux_sym_345 A)ᵀ)ᵀ := fun _ _ => of_matrix_lem_47 A _ _
    obtain ⟨A', e⟩ := ((aux_sym_2279.mul aux_sym_7089).mul (aux_sym_5491.mul (z.mul zp))).ex
    refine ⟨A', fun Y => ?_⟩
    rw [← trace_eq_of_matrix_lem_10 (aux_sym_345 A), ← aux_sym_6438 Y, show aux_sym_345 A' = _ from e, Matrix.mul_assoc (i * _), trace_mul_comm]
    simp only [Matrix.mul_assoc]

end aux_sym_6671.aux_sym_4958
