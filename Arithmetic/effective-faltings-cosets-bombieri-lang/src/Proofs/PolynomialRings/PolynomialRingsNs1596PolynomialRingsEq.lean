module
public import Proofs.PolynomialRings.PolynomialRingsNs1596CoeffLeMvpoly
public import Proofs.ArtinGalois.Bounded2ArtinGaloisMem
public import Proofs.WittSubspace.PolynomialRingsNs264CoreArithmetic2072

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1596

open AbcStatement MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_8 {σ A F : Type} [CommRing A] [CommRing F] [Algebra ℚ A] [Algebra ℚ F]
    (φ : A →ₐ[ℚ] F) (y : σ → A) (p : MvPolynomial σ ℤ) :
    aeval (fun i => φ (y i)) p = φ (aeval y p) :=
  (comp_aeval_apply y φ.toRingHom.toIntAlgHom p).symm

private theorem mvpoly_poly_exists_lem_72 {σ K : Type} [CommRing K] [Algebra ℚ K] {S : Subalgebra ℚ K} (y : σ → S)
    (p : MvPolynomial σ ℤ) : ((aeval y p : S) : K) = aeval (fun i => (y i : K)) p :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_8 S.val y p).symm

private theorem polynomial_rings_ne_zero_lem_170 {A F : Type} [CommRing A] [Field F] [Algebra ℚ A] [Algebra ℚ F]
    (φ : A →ₐ[ℚ] F) {a b : A} (hab : a * b = 1) : φ a ≠ 0 := by
  intro h
  have := congrArg φ hab
  rw [map_mul, h, zero_mul, map_one] at this
  exact zero_ne_one this

theorem artin_galois_prop_of_inj_lem_4 (P : Pair) {N : ℕ} {f : Fin N → P.K} (U : P.PolynomialRingsNs1768 f) {F : Type}
    [CommRing F] [Algebra ℚ F] (φ : U.A →ₐ[ℚ] F) :
    Specialises P.x fun i => φ ⟨P.x i, U.matrix_linear_mem_lem_1556 i⟩ := by
  intro p hp
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_8 φ (fun i => (⟨P.x i, U.matrix_linear_mem_lem_1556 i⟩ : U.A)) p]
  have h0 : aeval (fun i => (⟨P.x i, U.matrix_linear_mem_lem_1556 i⟩ : U.A)) p = 0 := by
    apply Subtype.val_injective
    rw [mvpoly_poly_exists_lem_72]
    exact hp
  rw [h0, map_zero]

private theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 {σ K : Type} [Field K] [CharZero K] {y : σ → K}
    (hy : AlgebraicIndependent ℚ y) {H : MvPolynomial σ ℤ} (hH : H ≠ 0) : aeval y H ≠ 0 := by
  rw [← aeval_map_algebraMap ℚ]
  intro h
  refine hH (map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _) ?_)
  exact hy (by rw [h, map_zero, map_zero])

theorem polynomial_rings_exists_lem_312 (P : Pair) {N : ℕ} (f : Fin N → P.K) {n : ℕ}
    (T : Fin n → Fin (P.M + 1))
    (hT : AlgebraicIndependent ℚ (P.x ∘ T)) (e : ℕ) {q : P.K} (hq : q ≠ 0) :
    ∃ (U : P.PolynomialRingsNs1768 f) (h_mem_hyp_3974 : q ∈ U.A), ∀ (F : Type) [Field F] [Algebra ℚ F] (φ : U.A →ₐ[ℚ] F),
      φ ⟨q, h_mem_hyp_3974⟩ ≠ 0 ∧ ¬ Exceptional e fun i => φ ⟨P.x (T i), U.matrix_linear_mem_lem_1556 (T i)⟩ := by
  classical
  set S := {H : MvPolynomial (Fin n) ℤ | Bounded2 e H}
  have hS : S.Finite := mvpoly_poly_abs_finite_lem_2 (Fin n) e
  set v : MvPolynomial (Fin n) ℤ → P.K := fun H => aeval (P.x ∘ T) H
  set G : Set P.K := {q, q⁻¹} ∪ Set.range f ∪ v '' S ∪ (fun H => (v H)⁻¹) '' S
  have hG : G.Finite :=
    (((Set.toFinite _).union (Set.finite_range f)).union (hS.image v)).union (hS.image _)
  obtain ⟨g, -, hle⟩ := Arithmetic2.V.Bounded2.artin_galois_eq_lem_3214 P (Algebra.adjoin ℚ G) ⟨hG.toFinset, by simp⟩
  have mem : ∀ a ∈ G, a ∈ P.matrixLinearDef_4 g := fun a ha => hle (Algebra.subset_adjoin ha)
  refine ⟨Pair.PolynomialRingsNs1768.mvpolyPolyDef_1048 P g fun i => mem _ (by simp [G]), mem q (by simp [G]),
    fun F _ _ φ => ⟨?_, ?_⟩⟩
  · exact polynomial_rings_ne_zero_lem_170 φ (b := ⟨q⁻¹, mem _ (by simp [G])⟩) (Subtype.ext (mul_inv_cancel₀ hq))
  · rintro ⟨H, h_ne_zero_hyp_280, h_mem_hyp_2294, hH⟩
    have h_mem_hyp_70 : v H ∈ P.matrixLinearDef_4 g := mem _ (Or.inl (Or.inr ⟨H, h_mem_hyp_2294, rfl⟩))
    have h_mem_hyp_1786 : (v H)⁻¹ ∈ P.matrixLinearDef_4 g := mem _ (Or.inr ⟨H, h_mem_hyp_2294, rfl⟩)
    have hy : aeval (fun i => (⟨P.x (T i), P.mvpoly_poly_mem_lem_84 g (T i)⟩ : P.matrixLinearDef_4 g)) H = ⟨v H, h_mem_hyp_70⟩ := by
      apply Subtype.val_injective
      rw [mvpoly_poly_exists_lem_72]
      rfl
    refine polynomial_rings_ne_zero_lem_170 φ (a := ⟨v H, h_mem_hyp_70⟩) (b := ⟨(v H)⁻¹, h_mem_hyp_1786⟩)
      (Subtype.ext (mul_inv_cancel₀ (polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 hT h_ne_zero_hyp_280))) ?_
    exact (congrArg φ hy.symm).trans ((polynomial_rings_eq_of_mvpoly_poly_lem_8 φ _ H).symm.trans hH)

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1596
