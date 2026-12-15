import Proofs.ArtinGalois.LinearRecurrenceNs8MatrixPred2

noncomputable section

namespace Arithmetic2.Parshin.LinearRecurrenceNs8

namespace CoreArithmeticNs3292

open Filter

variable {K : Type} [Field K] {A : Subfield K}

theorem core_arithmetic_eq_of_matrix_lem_858 {r : ℕ} (M : ∀ τ : ConvexMeasureNs42 K, Matrix (Fin r) (Fin r) τ.k)
    (p : ∀ τ : ConvexMeasureNs42 K, Fin r → τ.k) (c : Fin r) (hM : ∀ i j, WittSubspaceNs1056 A fun τ => M τ i j)
    (hp : ∀ i, WittSubspaceNs1056 A fun τ => p τ i) (i j : Fin r) :
    WittSubspaceNs1056 A fun τ => (M τ).updateCol c (p τ) i j := by
  by_cases h : j = c
  · subst h
    simpa [Matrix.updateCol_self] using hp i
  · simpa [Matrix.updateCol_ne h] using hM i j

variable (hA : ArtinGaloisStruct118 A) (hm : ArtinGaloisStruct200 A) {J : Type} [Fintype J] {r : ℕ}
  (M : ∀ τ : ConvexMeasureNs42 K, Matrix (Fin r) J τ.k) (ω : ConvexMeasureNs42 K → J → ℝ)
  (hM : ∀ i j, WittSubspaceNs1056 A fun τ => M τ i j) (hω : ∀ j, CombinatoricsGraphNs4 A fun τ => ω τ j)
include hA hm hM hω

theorem det_prod_eq_lem : CombinatoricsGraphNs4 A fun τ => detProdDef τ.v (M τ) (ω τ) :=
  hm.sup (Fin r → J) (fun σ τ => τ.v ((M τ).submatrix id σ).det * ∏ j, ω τ (σ j)) fun σ =>
    hm.mul _ _ (hm.atom _ (hA.det r (fun τ => (M τ).submatrix id σ) fun i j => hM i (σ j)))
      (hm.prod (Fin r) Finset.univ (fun j τ => ω τ (σ j)) fun j _ => hω (σ j))

omit hA in
theorem core_arithmetic_eq_lem_16778 : CombinatoricsGraphNs4 A fun τ => top τ.v (M τ) (ω τ) :=
  hm.sup (Fin r × J) (fun q τ => τ.v (M τ q.1 q.2) * ω τ q.2) fun q =>
    hm.mul _ _ (hm.atom _ (hM q.1 q.2)) (hω q.2)

theorem core_arithmetic_eq_lem_5018 : CombinatoricsGraphNs4 A fun τ => coreArithmeticDef_98 τ.v (M τ) (ω τ) :=
  hm.mul _ _ (hm.pow _ r (hm.max _ _ hm.one (core_arithmetic_eq_lem_16778 hm M ω hM hω)))
    (hm.max _ _ hm.one (hm.inv _ (det_prod_eq_lem hA hm M ω hM hω)))

theorem core_arithmetic_eq_lem_16548 (p : ∀ τ : ConvexMeasureNs42 K, Fin r → τ.k) (hp : ∀ i, WittSubspaceNs1056 A fun τ => p τ i) :
    CombinatoricsGraphNs4 A fun τ => val_lt_lem_294 τ.v (M τ) (ω τ) (p τ) := by
  have hs : CombinatoricsGraphNs4 A fun τ => ⨆ x : (Fin r → J) × Fin r,
      τ.v (((M τ).submatrix id x.1).updateCol x.2 (p τ)).det *
        ∏ j ∈ Finset.univ.erase x.2, ω τ (x.1 j) :=
    hm.sup ((Fin r → J) × Fin r) (fun x τ => τ.v (((M τ).submatrix id x.1).updateCol x.2 (p τ)).det *
        ∏ j ∈ Finset.univ.erase x.2, ω τ (x.1 j)) fun x =>
      hm.mul _ _ (hm.atom _ (hA.det r _ (core_arithmetic_eq_of_matrix_lem_858 (fun τ => (M τ).submatrix id x.1) p x.2
          (fun i j => hM i (x.1 j)) hp)))
        (hm.prod (Fin r) _ (fun j τ => ω τ (x.1 j)) fun j _ => hω (x.1 j))
  exact hm.congr _ _ (hm.mul _ _ hs (hm.inv _ (det_prod_eq_lem hA hm M ω hM hω)))
    (Eventually.of_forall fun τ => (div_eq_mul_inv _ _).symm)

end CoreArithmeticNs3292

open CoreArithmeticNs3292 in
theorem core_arithmetic_eq_lem_5706 : IsArtinGaloisEqPred1502 := fun hA hm K _ _ _ A _ M ω hM hω =>
  ⟨det_prod_eq_lem (hA K A) (hm K A) M ω hM hω, core_arithmetic_eq_lem_5018 (hA K A) (hm K A) M ω hM hω,
    fun p hp => core_arithmetic_eq_lem_16548 (hA K A) (hm K A) M ω hM hω p hp⟩

end Arithmetic2.Parshin.LinearRecurrenceNs8
