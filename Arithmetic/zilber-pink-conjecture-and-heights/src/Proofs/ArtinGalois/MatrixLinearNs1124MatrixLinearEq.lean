import Proofs.ArtinGalois.MatrixLinearNs1124DetNeZero

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.MatrixLinearNs1124
open Matrix Polynomial Module

variable {ι k K F : Type} [Fintype ι] [DecidableEq ι] [Field k] [Field K] [Field F] [Algebra F K] {c : ι → Matrix ι ι ℤ}
  {U : Submodule F (ι → F)}
theorem matrix_linear_eq_of_matrix_lem_1196 {ω : Matrix ι ι F} (a : ∀ x, ω * matrixSumDef_6 c F x = matrixSumDef_6 c F x * ω) (x) :
    ω.map (algebraMap F K) * matrixSumDef_6 c K x = matrixSumDef_6 c K x * ω.map (algebraMap F K) :=
  combinatorics_graph_le_lem_722 (K := F) (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulLeft K (ω.map _) ∘ₗ matrixDef_60 c K) (LinearMap.mulRight K (ω.map _) ∘ₗ matrixDef_60 c K))
    (fun x _ => show _ * matrixSumDef_6 c K _ = matrixSumDef_6 c K _ * _ by
      simpa only [Matrix.map_mul, matrix_sum_eq_lem_132] using congrArg (Matrix.map · (algebraMap F K)) (a x)) (linear_recurrence_mem_lem_66.2 fun _ => trivial)
theorem abs_le_lem_346 (h : ⊤ ≤ IsSubmoduleAbsMatrixExistsPred {ω | ∀ x, ω * matrixSumDef_6 c F x = matrixSumDef_6 c F x * ω} U) : ⊤ ≤ IsSubmoduleAbsMatrixExistsPred {ω | ∀ x, ω * matrixSumDef_6 c K x = matrixSumDef_6 c K x * ω} (ex K U) := by
  refine fun v _ => combinatorics_graph_le_lem_722 (K := F) (U := ⊤) (fun x a => ?_) (linear_recurrence_mem_lem_66.2 fun _ => trivial)
  exact submodule_le_lem_180 (W := ((IsSubmoduleAbsMatrixExistsPred {ω | ∀ x, ω * matrixSumDef_6 c K x = matrixSumDef_6 c K x * ω} (ex K U)).restrictScalars F).comap ((Algebra.linearMap F K).compLeft ι))
    (fun ω a x b => Submodule.subset_span ⟨_, matrix_linear_eq_of_matrix_lem_1196 a, _, norm_abs_le_of_exp_lem b, matrix_ne_zero_lem_2 _ ω x⟩) (h a)
theorem abelian_heights_prop_lem_462 {A : Matrix ι ι K} (h : ∀ x ∈ U, A *ᵥ (algebraMap F K ∘ x) ∈ ex K U) : ∀ x ∈ ex K U, A *ᵥ x ∈ ex K U :=
  combinatorics_graph_le_lem_722 (W := (ex K U).comap A.mulVecLin) h
theorem MatrixLinearNs1928.matrix_linear_mem_of_mvpoly_poly_lem_134 (h : MatrixLinearNs1928 c) [CharZero k] [CharZero K] [Algebra K k] [IsAlgClosed k] [IsGalois K k]
    (sp : ⊤ ≤ IsSubmoduleAbsMatrixExistsPred {ω | ∀ x, ω * matrixSumDef_6 c F x = matrixSumDef_6 c F x * ω} U) (sub : ∀ x ∈ U, ∀ y ∈ U, matrixSumDef_6 c F x *ᵥ y ∈ U) {ω : Matrix ι ι F}
    (cm : ∀ x, ω * matrixSumDef_6 c F x = matrixSumDef_6 c F x * ω) {m : F[X]} (m1 : m.Separable) (log_sum_prod_exists_lem : aeval ω m = 0)
    (prod_mem_of_submodule_lem_12 : ∀ (μ : k) (v : ι → k), v ≠ 0 → (ω.map (algebraMap F K)).map (algebraMap K k) *ᵥ v = μ • v → ∀ f : K[X], f.Monic →
      f.natDegree ≤ finrank F U → ∀ α, aeval α f = 0 → ∃ p : K[X], aeval μ p = α)
    (a : ι → K) (s : (minpoly K (matrixSumDef_6 c K a)).Separable) (st : ∀ x ∈ U, matrixSumDef_6 c K a *ᵥ (algebraMap F K ∘ x) ∈ ex K U) :
    ∃ y y', (∃ s : Finset ℤ, aeval (matrixSumDef_6 c K y) (∏ i ∈ s, (X - C i : ℤ[X])) = 0) ∧
      (∃ s : Finset ℤ, aeval (matrixSumDef_6 c K y') (∏ i ∈ s, (X - C i : ℤ[X])) = 0) ∧ matrixSumDef_6 c K y *ᵥ a = 0 ∧
      (∀ b b', matrixSumDef_6 c K y *ᵥ b = 0 → matrixSumDef_6 c K y *ᵥ b' = 0 → matrixSumDef_6 c K b *ᵥ b' = 0) ∧ ∀ b, matrixSumDef_6 c K a *ᵥ b = 0 ↔ matrixSumDef_6 c K y' *ᵥ b = 0 := by
  have q := fun a (st : ∀ x ∈ ex K U, matrixSumDef_6 c K a *ᵥ x ∈ ex K U) (s : WittSubspaceNs628 ((matrixSumDef_6 c K a).map (algebraMap K k))) =>
    (poly_deriv_ne_zero_of_inf_place_finrank_lem (abs_le_lem_346 sp) (fun _ c => c a) st).elim fun f hf => h.mvpoly_poly_submodule_exists_lem_6 (matrix_linear_eq_of_matrix_lem_1196 cm)
      (artin_galois_eq_of_separable_lem ((m1.map (f := algebraMap F K)).map (f := algebraMap K k)) (by
        rw [← poly_eq_lem_54, ← poly_eq_lem_54, log_sum_prod_exists_lem, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)])) s hf.2.2
      fun μ α v v0 e => prod_mem_of_submodule_lem_12 μ v v0 e f hf.1 (hf.2.1.trans_le (finrank_le_of_submodule_lem_30 U)) α
  obtain ⟨x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306⟩ := h.artin_galois_exists_of_submodule_matrix_lem (k := k) (abs_le_lem_346 sp) (fun _ => id) (fun x p => abelian_heights_prop_lem_462 fun y r => by
    rw [h.alt]
    exact neg_mem (abelian_heights_prop_lem_462 (fun x p => by rw [← matrix_sum_eq_lem_132, ← matrix_ne_zero_lem_2]; exact norm_abs_le_of_exp_lem (sub y r x p)) x p)) (linear_recurrence_eq_of_matrix_separable_lem (RingHom.id _) s) (abelian_heights_prop_lem_462 st)
  obtain ⟨y, h1, h2⟩ := q x x1 core_arithmetic_le_lem_5916
  obtain ⟨y', h3, h4⟩ := q a (abelian_heights_prop_lem_462 st) (linear_recurrence_eq_of_matrix_separable_lem _ s)
  exact ⟨y, y', h1, h3, (h2 a).1 core_arithmetic_le_lem_5742, fun b b' c c' => core_arithmetic_le_lem_306 b b' ((h2 b).2 c) ((h2 b').2 c'), h4⟩

end PureShimura.MatrixLinearNs1124
