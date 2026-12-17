import Proofs.Galois.GaloisIntermediateFieldPolyEq8

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_6671.aux_sym_4354
open Matrix Polynomial Module

variable {ι k K F : Type} [Fintype ι] [DecidableEq ι] [Field k] [Field K] [Field F] [Algebra F K] {c : ι → Matrix ι ι ℤ}
  {U : Submodule F (ι → F)}
theorem eq_of_matrix_lem_791 {ω : Matrix ι ι F} (a : ∀ x, ω * aux_sym_2498 c F x = aux_sym_2498 c F x * ω) (x) :
    ω.map (algebraMap F K) * aux_sym_2498 c K x = aux_sym_2498 c K x * ω.map (algebraMap F K) :=
  aux_lem_7908 (K := F) (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulLeft K (ω.map _) ∘ₗ matrixLinearMapDef_3 c K) (LinearMap.mulRight K (ω.map _) ∘ₗ matrixLinearMapDef_3 c K))
    (fun x _ => show _ * aux_sym_2498 c K _ = aux_sym_2498 c K _ * _ by
      simpa only [Matrix.map_mul, aux_eq_lem_10227] using congrArg (Matrix.map · (algebraMap F K)) (a x)) (linear_map_iff_lem_8.2 fun _ => trivial)
theorem aux_le_lem_1534 (h : ⊤ ≤ aux_sym_3361 {ω | ∀ x, ω * aux_sym_2498 c F x = aux_sym_2498 c F x * ω} U) : ⊤ ≤ aux_sym_3361 {ω | ∀ x, ω * aux_sym_2498 c K x = aux_sym_2498 c K x * ω} (ex K U) := by
  refine fun v _ => aux_lem_7908 (K := F) (U := ⊤) (fun x a => ?_) (linear_map_iff_lem_8.2 fun _ => trivial)
  exact le_of_submodule_lem_47 (W := ((aux_sym_3361 {ω | ∀ x, ω * aux_sym_2498 c K x = aux_sym_2498 c K x * ω} (ex K U)).restrictScalars F).comap ((Algebra.linearMap F K).compLeft ι))
    (fun ω a x b => Submodule.subset_span ⟨_, eq_of_matrix_lem_791 a, _, aux_mem_lem_1857 b, aux_eq_lem_724 _ ω x⟩) (h a)
theorem aux_lem_20909 {A : Matrix ι ι K} (h : ∀ x ∈ U, A *ᵥ (algebraMap F K ∘ x) ∈ ex K U) : ∀ x ∈ ex K U, A *ᵥ x ∈ ex K U :=
  aux_lem_7908 (W := (ex K U).comap A.mulVecLin) h
theorem aux_sym_7591.aux_sym_7269 (h : aux_sym_7591 c) [CharZero k] [CharZero K] [Algebra K k] [IsAlgClosed k] [IsGalois K k]
    (sp : ⊤ ≤ aux_sym_3361 {ω | ∀ x, ω * aux_sym_2498 c F x = aux_sym_2498 c F x * ω} U) (sub : ∀ x ∈ U, ∀ y ∈ U, aux_sym_2498 c F x *ᵥ y ∈ U) {ω : Matrix ι ι F}
    (cm : ∀ x, ω * aux_sym_2498 c F x = aux_sym_2498 c F x * ω) {m : F[X]} (m1 : m.Separable) (aux_sym_1112 : aeval ω m = 0)
    (aux_sym_9828 : ∀ (μ : k) (v : ι → k), v ≠ 0 → (ω.map (algebraMap F K)).map (algebraMap K k) *ᵥ v = μ • v → ∀ f : K[X], f.Monic →
      f.natDegree ≤ finrank F U → ∀ α, aeval α f = 0 → ∃ p : K[X], aeval μ p = α)
    (a : ι → K) (s : (minpoly K (aux_sym_2498 c K a)).Separable) (st : ∀ x ∈ U, aux_sym_2498 c K a *ᵥ (algebraMap F K ∘ x) ∈ ex K U) :
    ∃ y y', (∃ s : Finset ℤ, aeval (aux_sym_2498 c K y) (∏ i ∈ s, (X - C i : ℤ[X])) = 0) ∧
      (∃ s : Finset ℤ, aeval (aux_sym_2498 c K y') (∏ i ∈ s, (X - C i : ℤ[X])) = 0) ∧ aux_sym_2498 c K y *ᵥ a = 0 ∧
      (∀ b b', aux_sym_2498 c K y *ᵥ b = 0 → aux_sym_2498 c K y *ᵥ b' = 0 → aux_sym_2498 c K b *ᵥ b' = 0) ∧ ∀ b, aux_sym_2498 c K a *ᵥ b = 0 ↔ aux_sym_2498 c K y' *ᵥ b = 0 := by
  have q := fun a (st : ∀ x ∈ ex K U, aux_sym_2498 c K a *ᵥ x ∈ ex K U) (s : aux_sym_5784 ((aux_sym_2498 c K a).map (algebraMap K k))) =>
    (aux_decl_558 (aux_le_lem_1534 sp) (fun _ c => c a) st).elim fun f hf => h.aux_sym_2720 (eq_of_matrix_lem_791 cm)
      (aux_lem_3347 ((m1.map (f := algebraMap F K)).map (f := algebraMap K k)) (by
        rw [← aeval_eq_of_poly_lem_10, ← aeval_eq_of_poly_lem_10, aux_sym_1112, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)])) s hf.2.2
      fun μ α v v0 e => aux_sym_9828 μ v v0 e f hf.1 (hf.2.1.trans_le (finrank_le_of_submodule_lem_14 U)) α
  obtain ⟨x, x1, aux_sym_9368, aux_sym_9616, aux_sym_647⟩ := h.aux_sym_2099 (k := k) (aux_le_lem_1534 sp) (fun _ => id) (fun x p => aux_lem_20909 fun y r => by
    rw [h.alt]
    exact neg_mem (aux_lem_20909 (fun x p => by rw [← aux_eq_lem_10227, ← aux_eq_lem_724]; exact aux_mem_lem_1857 (sub y r x p)) x p)) (of_matrix_ring_hom_lem_7 (RingHom.id _) s) (aux_lem_20909 st)
  obtain ⟨y, h1, h2⟩ := q x x1 aux_sym_9616
  obtain ⟨y', h3, h4⟩ := q a (aux_lem_20909 st) (of_matrix_ring_hom_lem_7 _ s)
  exact ⟨y, y', h1, h3, (h2 a).1 aux_sym_9368, fun b b' c c' => aux_sym_647 b b' ((h2 b).2 c) ((h2 b').2 c'), h4⟩

end aux_sym_6671.aux_sym_4354
