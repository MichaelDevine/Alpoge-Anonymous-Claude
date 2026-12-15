module
public import Proofs.MatrixLinear.ExplicitInequalitiesSpecialise

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.ExplicitInequalities

open MvPolynomial Matrix Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256

private theorem mvpoly_poly_le_lem_296 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem matrix_linear_le_of_mvpoly_poly_lem_20 {σ R : Type} [CommRing R] {g : ℕ} {t : ℤ}
    (ht : 0 ≤ t ∧ t ≤ g) {P : MvPolynomial σ R} (hP : P.totalDegree ≤ g) :
    ∑ d : Fin (2 * g + 1),
      (if t ≤ (d : ℕ) then homogeneousComponent (((d : ℕ) : ℤ) - t).toNat P else 0) = P := by
  ext s
  simp only [coeff_sum, apply_ite (fun p : MvPolynomial σ R ↦ p.coeff s)]
  by_cases hs : P.coeff s = 0
  · rw [hs]
    exact Finset.sum_eq_zero fun d _ ↦ by split_ifs <;> simp [coeff_homogeneousComponent, hs]
  have IsPolyCoeffNatDegLePred6 : s.degree ≤ g := (le_totalDegree (mem_support_iff.2 hs)).trans hP
  rw [Finset.sum_eq_single ⟨s.degree + t.toNat, by omega⟩]
  · have h₁ : t ≤ ((s.degree + t.toNat : ℕ) : ℤ) := by omega
    have h₂ : s.degree = (((s.degree + t.toNat : ℕ) : ℤ) - t).toNat := by omega
    simp only [coeff_homogeneousComponent]
    split_ifs
    rfl
  · intro d _ hd
    split_ifs with h₁
    · rw [coeff_homogeneousComponent, ite_eq_right_iff]
      exact fun h₂ ↦ absurd (Fin.ext (by simp only; omega)) hd
    · simp
  · simp

private def mvpolyPolyMatrixDef_114 {c ι : Type} {b m : ℕ} (g : ℕ) (t : Fin b → ℤ)
    (A : Matrix (Fin b) (Fin m) (MvPolynomial (c ⊕ ι) ℤ)) :
    Matrix (Fin b) (Fin (m * (2 * g + 1))) (MvPolynomial (c ⊕ ι) ℤ) :=
  Matrix.of fun l i ↦
    if t l ≤ ((finProdFinEquiv.symm i).2 : ℕ) then
      weightedHomogeneousComponent (Sum.elim (fun _ ↦ 1) fun _ ↦ 0)
        ((((finProdFinEquiv.symm i).2 : ℕ) : ℤ) - t l).toNat (A l (finProdFinEquiv.symm i).1)
    else 0

theorem matrix_linear_eq_lem_1188 : IsMatrixLinearEqPred1040 := by
  intro hSC c ι B _ _ _ w g b m tb U A val_prod_le_lem_4 hU hA h_mem_hyp_3324
  set A' := A.map (specialise c w)
  set D := (mvpolyPolyMatrixDef_114 g tb A).map (specialise c w)
  have hD : ∀ l i, D l i = mvpolyPolyMvpolyDef_268 tb ((finProdFinEquiv.symm i).2 : ℕ)
      (fun k ↦ A' k (finProdFinEquiv.symm i).1) l := by
    intro l i
    simp only [D, A', mvpolyPolyMatrixDef_114, mvpolyPolyMvpolyDef_268, Matrix.map_apply, Matrix.of_apply]
    split_ifs
    · exact (hSC c ι B w _ _).1
    · exact map_zero _
  have hcol : ∀ j, (fun k ↦ A' k j) ∈ U :=
    fun j ↦ (h_mem_hyp_3324 _).2 ⟨Pi.single j 1, by rw [mulVec_single_one]; rfl⟩
  refine ⟨m * (2 * g + 1), fun i ↦ ((finProdFinEquiv.symm i).2 : ℕ), D, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨mvpolyPolyMatrixDef_114 g tb A, ⟨?_, fun l i ↦ ?_⟩, rfl⟩
    · have := hA.1
      simp only [Fintype.card_fin] at this ⊢
      nlinarith
    · simp only [mvpolyPolyMatrixDef_114, Matrix.of_apply]
      split_ifs
      · exact mvpoly_poly_le_lem_296 (by nlinarith) ((hSC c ι B w _ _).2.2 g (hA.2 l _))
      · exact ⟨by simp, by simp⟩
  · intro l i coeff_ne_zero_of_val_lem
    rw [hD, mvpolyPolyMvpolyDef_268] at coeff_ne_zero_of_val_lem ⊢
    split_ifs at coeff_ne_zero_of_val_lem ⊢ with h
    · refine ⟨_, ?_, homogeneousComponent_isHomogeneous _ _⟩
      dsimp only
      omega
    · exact absurd rfl coeff_ne_zero_of_val_lem
  · exact fun l ↦ ⟨(val_prod_le_lem_4 l).1, (val_prod_le_lem_4 l).2.trans (by push_cast; nlinarith)⟩
  · intro i
    have := (finProdFinEquiv.symm i).2.isLt
    exact ⟨by positivity, by push_cast; nlinarith⟩
  · intro v
    rw [h_mem_hyp_3324]
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨fun i ↦ z (finProdFinEquiv.symm i).1, funext fun l ↦ ?_⟩
      simp only [mulVec, dotProduct, hD]
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Equiv.symm_apply_apply, ← Finset.sum_mul, mvpolyPolyMvpolyDef_268]
      rw [matrix_linear_le_of_mvpoly_poly_lem_20 (P := A' l j) (val_prod_le_lem_4 l)
        (((hSC c ι B w 0 (A l j)).2.1).trans (hA.2 l j).1)]
    · rintro ⟨z, rfl⟩
      have hsum : D *ᵥ z = ∑ i, z i • fun l ↦ D l i := by
        funext l
        simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [← h_mem_hyp_3324, hsum]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      simp only [hD]
      exact hU _ (hcol _) _

end Arithmetic2.AbelianHeights.ExplicitInequalities
