import Proofs.WittSubspace.PointBoundsMvpolyPolyInf

noncomputable section
namespace Arithmetic2.PointBounds
open Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open MvPolynomial AbcStatement Height Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Fintype (card)
open Arithmetic2.RelativeForm (ArtinGaloisNs1958 IsMatrixDerivSumEqZeroPred height_2)
variable {F : Type} [Field F]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (h : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem mvpoly_poly_le_lem_90 {σ : Type} (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1386 {γ ι : Type} (c : γ → F) (x : ι → F) (f : MvPolynomial ι ℤ) :
    Arithmetic2.V.abelianHeightsDef_36 c x (rename Sum.inr f) = aeval x f := by
  rw [Arithmetic2.V.abelianHeightsDef_36, coe_eval₂Hom, eval₂_rename, Sum.elim_comp_inr, aeval_def, algebraMap_int_eq]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1372 {γ ι : Type} (c : γ → F) (f : MvPolynomial ι ℤ) :
    subst c (rename Sum.inr f) = map (algebraMap ℤ F) f := by
  rw [subst, aeval_rename, Sum.elim_comp_inr]
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, map_X]

private theorem matrix_det_eq_of_mvpoly_poly_lem_12 {γ σ : Type} {r : ℕ} (c : γ → F) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (x : σ ⊕ Fin r → F) :
    aeval x (matrixDetDerivDef fun i => subst c (rename Sum.inr (ρ i))) =
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det := by
  rw [matrixDetDerivDef, AlgHom.map_det]
  congr 1
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, polynomial_rings_eq_of_mvpoly_poly_lem_1372, pderiv_map,
    aeval_map_algebraMap]

private theorem deriv_eq_of_mvpoly_poly_lem_72 {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι) (f : MvPolynomial ι ℤ) :
    Arithmetic2.V.abelianHeightsDef_36 c x (pderiv (Sum.inr l) (rename Sum.inr f)) = aeval x (pderiv l f) := by
  rw [pderiv_rename Sum.inr_injective, polynomial_rings_eq_of_mvpoly_poly_lem_1386]

private def mvpolyPolyDef_1074 (σ : Type) [Fintype σ] {r : ℕ} (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) : PolynomialRingsNs116 σ r where
  γ := Empty
  c := Empty.elim
  s := card σ
  e := (Fintype.equivFin σ).symm.toEmbedding
  R := fun _ => 0
  ρ := fun i => rename Sum.inr (ρ i)

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_180 {σ : Type} [Fintype σ] {r : ℕ} (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (i : σ) :
    i ∈ Finset.univ.map (mvpolyPolyDef_1074 σ ρ).e :=
  Finset.mem_map.2 ⟨Fintype.equivFin σ i, Finset.mem_univ _, (Fintype.equivFin σ).symm_apply_apply i⟩

theorem polynomial_rings_eq_lem_2542 : MvpolyPolyMatrixStruct30 := by
  intro F _ _ σ _ _ r g ρ x v hρ hx core_arithmetic_eq_lem_15176
  obtain ⟨witt_subspace_eq_zero_lem_174, h_step_hyp_5298, h_sum_hyp_218, htan⟩ := core_arithmetic_eq_lem_15176
  have : IsEmpty (mvpolyPolyDef_1074 σ ρ).γ := inferInstanceAs (IsEmpty Empty)
  have tangent : ∀ s, IsMatrixDerivSumEqZeroPred (mvpolyPolyDef_1074 σ ρ) Empty.elim x (v s) := fun s i => by
    rw [← htan s i]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
    exact congrArg (v s l * ·) (deriv_eq_of_mvpoly_poly_lem_72 _ x l (ρ i))
  refine ⟨mvpolyPolyDef_1074 σ ρ, Empty.elim, Matrix.of fun k => v ((mvpolyPolyDef_1074 σ ρ).e k),
    ⟨Fintype.card_eq_zero.trans_le (Nat.zero_le g), fun _ => mvpoly_poly_le_lem_90 g, fun i => polynomial_rings_prop_of_mvpoly_poly_lem_1020 Sum.inr_injective (hρ i)⟩,
    ⟨hx, fun i => (polynomial_rings_eq_of_mvpoly_poly_lem_1386 _ x (ρ i)).trans (witt_subspace_eq_zero_lem_174 i), ?_, ?_, h_sum_hyp_218, tangent, ?_, ?_⟩,
    rfl, by simp only [height_2, Fintype.sum_empty, add_zero], fun i => rfl⟩
  · exact (matrix_det_eq_of_mvpoly_poly_lem_12 _ ρ x).trans_ne h_step_hyp_5298
  · refine ⟨fun i hi => absurd (polynomial_rings_mem_of_mvpoly_poly_lem_180 ρ i) hi, fun w hw _ => funext fun l => hw l ?_⟩
    exact polynomial_rings_mem_of_mvpoly_poly_lem_180 ρ l
  · intro i j
    simp only [Matrix.of_apply, h_sum_hyp_218, (mvpolyPolyDef_1074 σ ρ).e.injective.eq_iff]
  · exact fun k => ⟨tangent _, fun i hi => absurd (polynomial_rings_mem_of_mvpoly_poly_lem_180 ρ i) hi⟩

end Arithmetic2.PointBounds
