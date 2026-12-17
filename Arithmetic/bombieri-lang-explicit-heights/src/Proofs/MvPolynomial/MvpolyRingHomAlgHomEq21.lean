module
public import Proofs.MvPolynomial.MvpolyFinsetCoeffLe5
public import Proofs.IntermediateField.IntermediateFieldMvpolySubalgebraMem
public import Proofs.NumberField.NumberFieldPlaceMvpoly90

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs4735

open aux_sym_4157 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

private theorem aeval_eq_of_mvpoly_alg_hom_lem {σ A F : Type} [CommRing A] [CommRing F] [Algebra ℚ A] [Algebra ℚ F]
    (φ : A →ₐ[ℚ] F) (y : σ → A) (p : MvPolynomial σ ℤ) :
    aeval (fun i => φ (y i)) p = φ (aeval y p) :=
  (comp_aeval_apply y φ.toRingHom.toIntAlgHom p).symm

private theorem aeval_eq_lem_38 {σ K : Type} [CommRing K] [Algebra ℚ K] {S : Subalgebra ℚ K} (y : σ → S)
    (p : MvPolynomial σ ℤ) : ((aeval y p : S) : K) = aeval (fun i => (y i : K)) p :=
  (aeval_eq_of_mvpoly_alg_hom_lem S.val y p).symm

private theorem ne_zero_of_alg_hom_lem_7 {A F : Type} [CommRing A] [Field F] [Algebra ℚ A] [Algebra ℚ F]
    (φ : A →ₐ[ℚ] F) {a b : A} (hab : a * b = 1) : φ a ≠ 0 := by
  intro h
  have := congrArg φ hab
  rw [map_mul, h, zero_mul, map_one] at this
  exact zero_ne_one this

theorem aux_sym_1130 (P : Pair) {N : ℕ} {f : Fin N → P.K} (U : P.AuxNs5284 f) {F : Type}
    [CommRing F] [Algebra ℚ F] (φ : U.A →ₐ[ℚ] F) :
    AuxNs3351 P.x fun i => φ ⟨P.x i, U.aux_sym_6316 i⟩ := by
  intro p hp
  rw [aeval_eq_of_mvpoly_alg_hom_lem φ (fun i => (⟨P.x i, U.aux_sym_6316 i⟩ : U.A)) p]
  have h0 : aeval (fun i => (⟨P.x i, U.aux_sym_6316 i⟩ : U.A)) p = 0 := by
    apply Subtype.val_injective
    rw [aeval_eq_lem_38]
    exact hp
  rw [h0, map_zero]

private theorem aeval_ne_zero_lem_27 {σ K : Type} [Field K] [CharZero K] {y : σ → K}
    (hy : AlgebraicIndependent ℚ y) {H : MvPolynomial σ ℤ} (hH : H ≠ 0) : aeval y H ≠ 0 := by
  rw [← aeval_map_algebraMap ℚ]
  intro h
  refine hH (map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _) ?_)
  exact hy (by rw [h, map_zero, map_zero])

theorem alg_hom_ne_zero_lem_18 (P : Pair) {N : ℕ} (f : Fin N → P.K) {n : ℕ}
    (T : Fin n → Fin (P.M + 1))
    (hT : AlgebraicIndependent ℚ (P.x ∘ T)) (e : ℕ) {q : P.K} (hq : q ≠ 0) :
    ∃ (U : P.AuxNs5284 f) (h_step_51167 : q ∈ U.A), ∀ (F : Type) [Field F] [Algebra ℚ F] (φ : U.A →ₐ[ℚ] F),
      φ ⟨q, h_step_51167⟩ ≠ 0 ∧ ¬ aux_sym_6190 e fun i => φ ⟨P.x (T i), U.aux_sym_6316 (T i)⟩ := by
  classical
  set S := {H : MvPolynomial (Fin n) ℤ | aux_sym_388 e H}
  have hS : S.Finite := mvpoly_lem_199 (Fin n) e
  set v : MvPolynomial (Fin n) ℤ → P.K := fun H => aeval (P.x ∘ T) H
  set G : Set P.K := {q, q⁻¹} ∪ Set.range f ∪ v '' S ∪ (fun H => (v H)⁻¹) '' S
  have hG : G.Finite :=
    (((Set.toFinite _).union (Set.finite_range f)).union (hS.image v)).union (hS.image _)
  obtain ⟨g, -, hle⟩ := aux_sym_5167.V.aux_sym_388.aux_lem_10545 P (Algebra.adjoin ℚ G) ⟨hG.toFinset, by simp⟩
  have mem : ∀ a ∈ G, a ∈ P.aux_decl_45 g := fun a ha => hle (Algebra.subset_adjoin ha)
  refine ⟨Pair.AuxNs5284.mvpolyDef_247 P g fun i => mem _ (by simp [G]), mem q (by simp [G]),
    fun F _ _ φ => ⟨?_, ?_⟩⟩
  · exact ne_zero_of_alg_hom_lem_7 φ (b := ⟨q⁻¹, mem _ (by simp [G])⟩) (Subtype.ext (mul_inv_cancel₀ hq))
  · rintro ⟨H, h_step_8519, h_step_29811, hH⟩
    have h_step_738 : v H ∈ P.aux_decl_45 g := mem _ (Or.inl (Or.inr ⟨H, h_step_29811, rfl⟩))
    have h_step_22248 : (v H)⁻¹ ∈ P.aux_decl_45 g := mem _ (Or.inr ⟨H, h_step_29811, rfl⟩)
    have hy : aeval (fun i => (⟨P.x (T i), P.mem_of_mvpoly_lem_30 g (T i)⟩ : P.aux_decl_45 g)) H = ⟨v H, h_step_738⟩ := by
      apply Subtype.val_injective
      rw [aeval_eq_lem_38]
      rfl
    refine ne_zero_of_alg_hom_lem_7 φ (a := ⟨v H, h_step_738⟩) (b := ⟨(v H)⁻¹, h_step_22248⟩)
      (Subtype.ext (mul_inv_cancel₀ (aeval_ne_zero_lem_27 hT h_step_8519))) ?_
    exact (congrArg φ hy.symm).trans ((aeval_eq_of_mvpoly_alg_hom_lem φ _ H).symm.trans hH)

end aux_sym_5167.AuxNs890.AuxNs4735
