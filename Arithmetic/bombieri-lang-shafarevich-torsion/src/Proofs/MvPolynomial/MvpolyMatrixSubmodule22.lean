module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule39

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs3439

open MvPolynomial Matrix aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876

private theorem aux_lem_27466 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem sum_le_of_mvpoly_lem_3 {σ R : Type} [CommRing R] {g : ℕ} {t : ℤ}
    (ht : 0 ≤ t ∧ t ≤ g) {P : MvPolynomial σ R} (hP : P.totalDegree ≤ g) :
    ∑ d : Fin (2 * g + 1),
      (if t ≤ (d : ℕ) then homogeneousComponent (((d : ℕ) : ℤ) - t).toNat P else 0) = P := by
  ext s
  simp only [coeff_sum, apply_ite (fun p : MvPolynomial σ R ↦ p.coeff s)]
  by_cases hs : P.coeff s = 0
  · rw [hs]
    exact Finset.sum_eq_zero fun d _ ↦ by split_ifs <;> simp [coeff_homogeneousComponent, hs]
  have aux_sym_8921 : s.degree ≤ g := (le_totalDegree (mem_support_iff.2 hs)).trans hP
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

private def mvpolyMatrixDef_22 {c ι : Type} {b m : ℕ} (g : ℕ) (t : Fin b → ℤ)
    (A : Matrix (Fin b) (Fin m) (MvPolynomial (c ⊕ ι) ℤ)) :
    Matrix (Fin b) (Fin (m * (2 * g + 1))) (MvPolynomial (c ⊕ ι) ℤ) :=
  Matrix.of fun l i ↦
    if t l ≤ ((finProdFinEquiv.symm i).2 : ℕ) then
      weightedHomogeneousComponent (Sum.elim (fun _ ↦ 1) fun _ ↦ 0)
        ((((finProdFinEquiv.symm i).2 : ℕ) : ℤ) - t l).toNat (A l (finProdFinEquiv.symm i).1)
    else 0

theorem aux_lem_2854 : auxDef_7552 := by
  intro hSC c ι B _ _ _ w g b m tb U A aux_sym_8993 hU hA h_step_43301
  set A' := A.map (aux_sym_9076 c w)
  set D := (mvpolyMatrixDef_22 g tb A).map (aux_sym_9076 c w)
  have hD : ∀ l i, D l i = mvpolyDef_212 tb ((finProdFinEquiv.symm i).2 : ℕ)
      (fun k ↦ A' k (finProdFinEquiv.symm i).1) l := by
    intro l i
    simp only [D, A', mvpolyMatrixDef_22, mvpolyDef_212, Matrix.map_apply, Matrix.of_apply]
    split_ifs
    · exact (hSC c ι B w _ _).1
    · exact map_zero _
  have hcol : ∀ j, (fun k ↦ A' k j) ∈ U :=
    fun j ↦ (h_step_43301 _).2 ⟨Pi.single j 1, by rw [mulVec_single_one]; rfl⟩
  refine ⟨m * (2 * g + 1), fun i ↦ ((finProdFinEquiv.symm i).2 : ℕ), D, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨mvpolyMatrixDef_22 g tb A, ⟨?_, fun l i ↦ ?_⟩, rfl⟩
    · have := hA.1
      simp only [Fintype.card_fin] at this ⊢
      nlinarith
    · simp only [mvpolyMatrixDef_22, Matrix.of_apply]
      split_ifs
      · exact aux_lem_27466 (by nlinarith) ((hSC c ι B w _ _).2.2 g (hA.2 l _))
      · exact ⟨by simp, by simp⟩
  · intro l i aux_sym_8036
    rw [hD, mvpolyDef_212] at aux_sym_8036 ⊢
    split_ifs at aux_sym_8036 ⊢ with h
    · refine ⟨_, ?_, homogeneousComponent_isHomogeneous _ _⟩
      dsimp only
      omega
    · exact absurd rfl aux_sym_8036
  · exact fun l ↦ ⟨(aux_sym_8993 l).1, (aux_sym_8993 l).2.trans (by push_cast; nlinarith)⟩
  · intro i
    have := (finProdFinEquiv.symm i).2.isLt
    exact ⟨by positivity, by push_cast; nlinarith⟩
  · intro v
    rw [h_step_43301]
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨fun i ↦ z (finProdFinEquiv.symm i).1, funext fun l ↦ ?_⟩
      simp only [mulVec, dotProduct, hD]
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Equiv.symm_apply_apply, ← Finset.sum_mul, mvpolyDef_212]
      rw [sum_le_of_mvpoly_lem_3 (P := A' l j) (aux_sym_8993 l)
        (((hSC c ι B w 0 (A l j)).2.1).trans (hA.2 l j).1)]
    · rintro ⟨z, rfl⟩
      have hsum : D *ᵥ z = ∑ i, z i • fun l ↦ D l i := by
        funext l
        simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [← h_step_43301, hsum]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      simp only [hD]
      exact hU _ (hcol _) _

end aux_sym_5167.aux_sym_6953.AuxNs3439
