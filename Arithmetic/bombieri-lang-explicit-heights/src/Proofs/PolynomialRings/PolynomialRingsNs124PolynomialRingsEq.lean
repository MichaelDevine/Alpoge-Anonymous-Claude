import Proofs.ArtinGalois.PolynomialRingsNs124ArtinGaloisLt

noncomputable section

namespace Arithmetic2.SearchHeights.PolynomialRingsNs124

open MvPolynomial V.SchemeSetting

theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {σ B B' : Type} [CommRing B] [CommRing B'] [Algebra ℤ B] [Algebra ℤ B'] (φ : B →+* B')
    (v : σ → B) (P : MvPolynomial σ ℤ) : φ (aeval v P) = aeval (φ ∘ v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

variable {N : ℕ} {η : ℕ → ℂ} {T : List ℕ}

theorem schemes_curves_eq_lem_28 (p : SearchProcedure) (x : ℕ → matrixLinearDef_1236 N η) : ((p.val x : matrixLinearDef_1236 N η) : ℂ) = p.val fun k => (x k : ℂ) :=
  (artin_galois_eq_lem_8756 (matrixLinearDef_1236 N η).val.toRingHom x p).symm

theorem polynomial_rings_eq_lem_3126 (hT : ∀ i ∈ T, i < N) {i : ℕ} (hi : i < N) :
    (fun k => ((computable_eq_lem_6 (IsArtinGaloisLtPred4 N η i) (core_arithmetic_eq_lem_25240 N η T) k : matrixLinearDef_1236 N η) : ℂ)) = computable_eq_lem_6 (η i) (IsCoreArithmeticExistsPred22 T η) := by
  funext k
  cases k with
  | zero => exact artin_galois_eq_zero_lem_740 N η hi
  | succ k => exact abs_eq_lem_1266 N η T hT k

theorem polynomial_rings_prop_lem_610 (h : IsMvpolyPolyDerivIffPred) (hT : ∀ i ∈ T, i < N) {Q : List SearchProcedure} (hQ : ArtinGaloisNs14 N T Q η) {i : ℕ}
    (hi : i < N) : IsAlgebraic (WittSubspaceNs1056 N η T) (IsArtinGaloisLtPred4 N η i) := by
  rcases hQ i hi with h_mem_hyp_4128 | ⟨h0, h1⟩
  · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem h_mem_hyp_4128
    have hm : IsArtinGaloisLtPred4 N η T[l] ∈ WittSubspaceNs1056 N η T := Algebra.subset_adjoin ⟨⟨l, hl⟩, rfl⟩
    exact isAlgebraic_algebraMap (⟨_, hm⟩ : WittSubspaceNs1056 N η T)
  obtain ⟨E, hE⟩ : ∃ E, E = (Q.getD i []).val (X : ℕ → MvPolynomial ℕ ℤ) := ⟨_, rfl⟩
  have zmodDef_48 : ∀ x : ℕ → matrixLinearDef_1236 N η, (Q.getD i []).val x = aeval x E := fun x => by
    rw [hE]; exact (h _ []).2.2.2.2.2.1 _ x
  have h_step_hyp_24076 : ∀ x : ℕ → matrixLinearDef_1236 N η, ((Q.getD i []).tendsto_exists_lem 0).val x = aeval x (pderiv 0 E) := fun x => by
    rw [mvpoly_poly_deriv_eq_lem_174 h, hE]
  let vA : ℕ → Polynomial (WittSubspaceNs1056 N η T) := computable_eq_lem_6 Polynomial.X fun k => Polynomial.C ⟨core_arithmetic_eq_lem_25240 N η T k, mvpoly_poly_abs_mem_lem_10 N η T k⟩
  let vK : ℕ → Polynomial (matrixLinearDef_1236 N η) := computable_eq_lem_6 Polynomial.X fun k => Polynomial.C (core_arithmetic_eq_lem_25240 N η T k)
  have mvpoly_poly_coeff_eq_lem_106 : Polynomial.map (algebraMap (WittSubspaceNs1056 N η T) (matrixLinearDef_1236 N η)) (aeval vA E) = aeval vK E := by
    have : ⇑(Polynomial.mapRingHom (algebraMap (WittSubspaceNs1056 N η T) (matrixLinearDef_1236 N η))) ∘ vA = vK := by
      funext k
      cases k with
      | zero => simp [vA, vK]
      | succ k => simp [vA, vK]
    rw [← Polynomial.coe_mapRingHom, polynomial_rings_eq_of_mvpoly_poly_lem_142, this]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ z (P : MvPolynomial ℕ ℤ), Polynomial.eval z (aeval vK P) = aeval (computable_eq_lem_6 z (core_arithmetic_eq_lem_25240 N η T)) P := by
    intro z P
    have : ⇑(Polynomial.evalRingHom z) ∘ vK = computable_eq_lem_6 z (core_arithmetic_eq_lem_25240 N η T) := by
      funext k
      cases k <;> simp [vK]
    rw [← Polynomial.coe_evalRingHom, polynomial_rings_eq_of_mvpoly_poly_lem_142, this]
  have diff_deriv_eq_lem_12 : Polynomial.derivative (aeval vK E) = aeval vK (pderiv 0 E) := by
    have := deriv_eq_of_mvpoly_poly_lem_214 (Polynomial.derivative' : Derivation (matrixLinearDef_1236 N η) _ _) vK {0} ?_ E
    · simpa [vK] using this
    · intro k hk
      cases k with
      | zero => simp at hk
      | succ k => simp [vK]
  have hK : aeval vK E ≠ 0 := by
    intro h_deriv_hyp_28
    have := congrArg (Polynomial.eval (IsArtinGaloisLtPred4 N η i)) (congrArg Polynomial.derivative h_deriv_hyp_28)
    rw [diff_deriv_eq_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12, Polynomial.derivative_zero, Polynomial.eval_zero, ← h_step_hyp_24076] at this
    apply h1
    rw [← polynomial_rings_eq_lem_3126 hT hi, ← schemes_curves_eq_lem_28, this, ZeroMemClass.coe_zero]
  have hp0 : aeval vA E ≠ 0 := fun hp => hK (by rw [← mvpoly_poly_coeff_eq_lem_106, hp, Polynomial.map_zero])
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (aeval vA E).eval₂ (algebraMap (WittSubspaceNs1056 N η T) (matrixLinearDef_1236 N η)) (IsArtinGaloisLtPred4 N η i) = 0 := by
    rw [← Polynomial.eval_map, mvpoly_poly_coeff_eq_lem_106, matrix_linear_eq_of_mvpoly_poly_lem_12, ← zmodDef_48]
    have : (((Q.getD i []).val (computable_eq_lem_6 (IsArtinGaloisLtPred4 N η i) (core_arithmetic_eq_lem_25240 N η T)) : matrixLinearDef_1236 N η) : ℂ) = 0 := by
      rw [schemes_curves_eq_lem_28, polynomial_rings_eq_lem_3126 hT hi]
      exact h0
    exact_mod_cast this
  exact ⟨aeval vA E, hp0, witt_subspace_prop_of_mvpoly_poly_lem_138⟩

theorem polynomial_rings_prop_lem_792 (h : IsMvpolyPolyDerivIffPred) (hT : ∀ i ∈ T, i < N) {Q : List SearchProcedure} (hQ : ArtinGaloisNs14 N T Q η)
    (y : matrixLinearDef_1236 N η) : IsAlgebraic (WittSubspaceNs1056 N η T) y ∧ CoreArithmeticNs42 N η T y := by
  have hy : y ∈ IntermediateField.adjoin ℚ (Set.range fun i : Fin N => IsArtinGaloisLtPred4 N η i) := by
    rw [artin_galois_eq_lem_7776]
    exact IntermediateField.mem_top
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨polynomial_rings_prop_lem_610 h hT hQ i.2, ⟨1, by simp, mvpoly_poly_eq_lem_1760 _ _⟩⟩
  | algebraMap q =>
    have hm : algebraMap ℚ (matrixLinearDef_1236 N η) q ∈ WittSubspaceNs1056 N η T := Subalgebra.algebraMap_mem _ q
    exact ⟨isAlgebraic_algebraMap (⟨_, hm⟩ : WittSubspaceNs1056 N η T), artin_galois_eq_lem_6044 hm⟩
  | add y z _ _ hy hz => exact ⟨hy.1.add hz.1, hy.2.add hz.2⟩
  | inv y _ hy => exact ⟨IsAlgebraic.inv_iff.mpr hy.1, hy.2.core_arithmetic_eq_lem_90 hy.1⟩
  | mul y z _ _ hy hz => exact ⟨hy.1.mul hz.1, hy.2.mul hz.2⟩

theorem polynomial_rings_prop_lem_1000 (h : IsMvpolyPolyDerivIffPred) (hT : ∀ i ∈ T, i < N) (hgen : ArtinGaloisNs1996 T η) {Q : List SearchProcedure}
    (hQ : ArtinGaloisNs14 N T Q η) : IsTranscendenceBasis ℚ (schemesCurvesDef_850 N η T) := by
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
    ⟨?_, ⟨fun y => (polynomial_rings_prop_lem_792 h hT hQ y).1⟩⟩
  refine AlgebraicIndependent.of_comp (matrixLinearDef_1236 N η).val ?_
  have : ((matrixLinearDef_1236 N η).val ∘ schemesCurvesDef_850 N η T) = fun l => η (T.get l) := by
    funext l
    exact artin_galois_eq_zero_lem_740 N η (hT _ (List.get_mem T l))
  rw [this]
  exact hgen

theorem CoreArithmeticStruct82 (h : IsMvpolyPolyDerivIffPred) (hT : ∀ i ∈ T, i < N) {Q : List SearchProcedure} (hQ : ArtinGaloisNs14 N T Q η) {k : ℕ}
    (y : Fin k → matrixLinearDef_1236 N η) : ∃ D : MvPolynomial ℕ ℤ, aeval (core_arithmetic_eq_lem_25240 N η T) D ≠ 0 ∧ ∀ j, ArtinGaloisNs2000 N η T D (y j) := by
  choose D hD hP using fun j => (polynomial_rings_prop_lem_792 h hT hQ (y j)).2
  refine ⟨∏ j, D j, by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hD j, fun j => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact (hP j).core_arithmetic_eq_lem_72 (by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hD i)

end Arithmetic2.SearchHeights.PolynomialRingsNs124
