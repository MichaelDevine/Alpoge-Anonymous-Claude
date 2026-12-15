import Proofs.PolynomialRings.ProjectiveVarietiesWittSubspaceNs76
import Proofs.PolynomialRings.SmoothHypersurfacesPolynomialRingsEqPart10

set_option autoImplicit false
noncomputable section
open MvPolynomial Module
namespace ProjectiveVarieties
theorem PolynomialRingsNs2336.polynomial_rings_eq_lem_682 {s n d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : IsMatrixSumEqPred s n d → A) : map f (sumDef_518 x) = sumDef_518 fun α => f (x α) := by
  simp only [sumDef_518, map_sum, map_monomial]
theorem PolynomialRingsNs2336.IsCoreArithmeticEqPred2 (artin_galois_le_lem_2234 : IsCoeffEqPred10) {s n d : ℕ} {K Ω F L : Type} [Field K] [Field Ω] [Field F] [Field L] (j : K →+* Ω) (f : F →+* L) (x : IsMatrixSumEqPred s n d → K) (y : IsMatrixSumEqPred s n d → F) (g : GL (Fin n) Ω)
    (A : Subring Ω) (ψ : A →+* L) (m1 : ∀ a b, g.val a b ∈ A) (log_sum_prod_exists_lem : ∀ a b, (g⁻¹).val a b ∈ A) (h : ∀ α, ∃ m : j (x α) ∈ A, ψ ⟨_, m⟩ = f (y α)) :
    ∃ (G : GL (Fin n) L) (z : (ConvexMeasureNs106 s n →₀ ℕ) → A), ∀ α, (z α : Ω) = (matrixSumMatrixDef_20 g.val (map j (sumDef_518 x))).coeff α ∧ (matrixSumMatrixDef_20 G.val (map f (sumDef_518 y))).coeff α = ψ (z α) ∧ (α ∉ IsMatrixSumEqPred s n d → z α = 0) := by
  obtain ⟨G, hG⟩ := SmoothHypersurfaces.PolynomialRingsNs1852.matrixLinearDef_900 A g m1 log_sum_prod_exists_lem
  choose m hm using h
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : IsMatrixSumEqPred s n d → A, ∀ α, v α = ⟨_, m α⟩ := ⟨_, fun _ => rfl⟩
  have a1 : map A.subtype (sumDef_518 v) = map j (sumDef_518 x) := by
    rw [PolynomialRingsNs2336.polynomial_rings_eq_lem_682 A.subtype v, PolynomialRingsNs2336.polynomial_rings_eq_lem_682 j x]
    exact congrArg sumDef_518 (funext fun α => congrArg Subtype.val (core_arithmetic_eq_lem_15176 α))
  have a2 : map ψ (sumDef_518 v) = map f (sumDef_518 y) := by
    rw [PolynomialRingsNs2336.polynomial_rings_eq_lem_682 ψ v, PolynomialRingsNs2336.polynomial_rings_eq_lem_682 f y]
    exact congrArg sumDef_518 (funext fun α => (congrArg ψ (core_arithmetic_eq_lem_15176 α)).trans (hm α))
  have e1 := ((artin_galois_le_lem_2234 s n A (sumDef_518 v)).2.2.2.2.2.1 _ A.subtype).1 G.val
  have e2 := ((artin_galois_le_lem_2234 s n A (sumDef_518 v)).2.2.2.2.2.1 _ ψ).1 G.val
  have matrix_linear_eq_lem_662 : (matrixSumMatrixDef_20 G.val (sumDef_518 v)).support ⊆ IsMatrixSumEqPred s n d := ((artin_galois_le_lem_2234 s n A (sumDef_518 v)).2.2.2.1 d ((artin_galois_le_lem_2234 s n A 0).2.2.2.2.1 d v).1).1 G.val
  obtain ⟨G', matrix_linear_eq_lem_9940⟩ : ∃ G' : GL (Fin n) L, G.val.map ψ = G'.val := ⟨Matrix.GeneralLinearGroup.map ψ G, rfl⟩
  rw [hG, a1] at e1
  rw [matrix_linear_eq_lem_9940, a2] at e2
  generalize matrixSumMatrixDef_20 G.val (sumDef_518 v) = P at e1 e2 matrix_linear_eq_lem_662
  refine ⟨G', fun α => P.coeff α, fun α => ?_⟩
  rw [← e1, ← e2]
  exact ⟨(coeff_map A.subtype P α).symm, coeff_map ψ P α, fun a => notMem_support_iff.1 fun q => a (matrix_linear_eq_lem_662 q)⟩
attribute [local irreducible] IsMatrixSumEqPred matrixSumMatrixDef_20 sumDef_518 in
theorem SchemesCurvesNs490 : IsCoeffEqPred10 → SmoothHypersurfaces.CoreArithmeticNs48 → SmoothHypersurfaces.LogHeightFinrankLogStruct → SmoothHypersurfaces.IsMvpolyPolyFinrankExistsPred40 → ArtinGaloisNs1770 := by
  intro artin_galois_le_lem_2234 sp sh sr s n d p K _ _ x τ g Q u₀ w gen hw hQ
  obtain ⟨u, r₀, u0, h⟩ := sp K (AlgebraicClosure K) (IsMatrixSumEqPred s n d) (Fin p ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ IsMatrixSumEqPred s n d) x
    (Sum.elim (fun a => algebraMap K _ (τ a)) (Sum.elim (fun q => g.val q.1 q.2) (Sum.elim (fun q => (g⁻¹).val q.1 q.2) fun α => algebraMap K _ (aeval τ (Q α).leadingCoeff)⁻¹))) gen
  refine ⟨u, u0, fun r => ?_⟩
  choose c hc using fun α => sr p (r * r₀) (Q α)
  refine ⟨r * r₀ + 1 + ∑ α ∈ IsMatrixSumEqPred s n d, c α, fun F _ _ y H hr H1 hy n0 sz => ?_⟩
  rw [map_mul] at n0
  obtain ⟨L, _, _, _, A, ψ, fr, matrix_linear_ne_zero_lem_350, hP⟩ := h F y hy (left_ne_zero_of_mul n0)
  have fL : finrank ℚ L ≤ r * r₀ := by
    rw [← finrank_mul_finrank ℚ F L, hr]
    exact Nat.mul_le_mul_left _ fr
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Subtype.forall] at matrix_linear_ne_zero_lem_350
  obtain ⟨G, z, hz⟩ := PolynomialRingsNs2336.IsCoreArithmeticEqPred2 artin_galois_le_lem_2234 (algebraMap K (AlgebraicClosure K)) (algebraMap F L) x y g A ψ matrix_linear_ne_zero_lem_350.2.1 matrix_linear_ne_zero_lem_350.2.2.1 fun α => by
    have := hP (X α)
    rwa [aeval_X, aeval_X] at this
  refine ⟨L, inferInstance, inferInstance, inferInstance, G, fL.trans ((Nat.le_succ _).trans (Nat.le_add_right _ _)), fun α => ?_⟩
  rw [(hz α).2.1]
  by_cases a : α ∈ IsMatrixSumEqPred s n d
  · have k := SmoothHypersurfaces.PolynomialRingsNs1852.matrix_linear_prop_of_matrix_lem (algebraMap K (AlgebraicClosure K)) (algebraMap F L) ψ hw (right_ne_zero_of_mul n0) matrix_linear_ne_zero_lem_350.1 hP (z α) (hQ α).1 (matrix_linear_ne_zero_lem_350.2.2.2 α a) (by
      rw [(hz α).1]
      exact (hQ α).2)
    exact SmoothHypersurfaces.PolynomialRingsNs1852.up (hc α L (fun i => algebraMap F L (aeval y (w i) / aeval y u₀)) (ψ (z α)) H fL H1 (fun i => ((sh F _).2.2 L H).1.2 (sz i)) k.1 k.2)
      (SmoothHypersurfaces.PolynomialRingsNs1852.mono H1 ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) a).trans (Nat.le_add_left _ (r * r₀ + 1))))
  · rw [(hz α).2.2 a, map_zero]
    exact SmoothHypersurfaces.PolynomialRingsNs1852.up SmoothHypersurfaces.PolynomialRingsNs1852.mvpoly_poly_eq_lem_20 (SmoothHypersurfaces.PolynomialRingsNs1852.mvpoly_poly_eq_lem H1 ((Nat.le_add_left 1 (r * r₀)).trans (Nat.le_add_right _ (∑ α ∈ IsMatrixSumEqPred s n d, c α))))
end ProjectiveVarieties
