import Proofs.ArtinGalois.SmoothHypersurfacesDefsPolynomialRingsNs10
import Proofs.PolynomialRings.PolynomialRingsNs1852MatrixLinear900

set_option autoImplicit false
noncomputable section
open MvPolynomial Module
namespace SmoothHypersurfaces
theorem PolynomialRingsNs1852.polynomial_rings_eq_lem_682 {n d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : mvpolyPolyMatrixDef_40 n d → A) : map f (mvpolyPolySumDef_66 x) = mvpolyPolySumDef_66 fun α => f (x α) := by
  simp only [mvpolyPolySumDef_66, map_sum, map_monomial]
theorem PolynomialRingsNs1852.hom {n d : ℕ} {A : Type} [CommRing A] (x : mvpolyPolyMatrixDef_40 n d → A) : (mvpolyPolySumDef_66 x).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun α _ => isHomogeneous_monomial _ (PolynomialRingsNs1852.deg_ne_lem.1 α.2)
theorem PolynomialRingsNs1852.IsCoreArithmeticEqPred2 (artin_galois_le_lem_2234 : IsMvpolyPolyEqPred100) {n d : ℕ} {K Ω F L : Type} [Field K] [Field Ω] [Field F] [Field L] (j : K →+* Ω) (f : F →+* L) (x : mvpolyPolyMatrixDef_40 n d → K) (y : mvpolyPolyMatrixDef_40 n d → F) (g : GL (Fin n) Ω)
    (A : Subring Ω) (ψ : A →+* L) (m1 : ∀ a b, g.val a b ∈ A) (log_sum_prod_exists_lem : ∀ a b, (g⁻¹).val a b ∈ A) (h : ∀ α, ∃ m : j (x α) ∈ A, ψ ⟨_, m⟩ = f (y α)) :
    ∃ (G : GL (Fin n) L) (z : ConvexMeasureNs88 n → A), ∀ α, (z α : Ω) = (subst g.val (map j (mvpolyPolySumDef_66 x))).coeff α ∧ (subst G.val (map f (mvpolyPolySumDef_66 y))).coeff α = ψ (z α) ∧ (α ∉ mvpolyPolyMatrixDef_40 n d → z α = 0) := by
  obtain ⟨G, hG⟩ := PolynomialRingsNs1852.matrixLinearDef_900 A g m1 log_sum_prod_exists_lem
  choose m hm using h
  have e1 := ((artin_galois_le_lem_2234 n A (mvpolyPolySumDef_66 fun α => ⟨_, m α⟩)).2.2.2.2.2.1 _ A.subtype).1 G.val
  have e2 := ((artin_galois_le_lem_2234 n A (mvpolyPolySumDef_66 fun α => ⟨_, m α⟩)).2.2.2.2.2.1 _ ψ).1 G.val
  rw [hG, PolynomialRingsNs1852.polynomial_rings_eq_lem_682] at e1
  rw [PolynomialRingsNs1852.polynomial_rings_eq_lem_682, funext hm] at e2
  have matrix_linear_eq_lem_9940 : (Matrix.GeneralLinearGroup.map ψ G).val = G.val.map ψ := rfl
  refine ⟨Matrix.GeneralLinearGroup.map ψ G, fun α => (subst G.val (mvpolyPolySumDef_66 fun α => (⟨_, m α⟩ : A))).coeff α, fun α => ⟨?_, ?_, fun a => ?_⟩⟩
  · rw [PolynomialRingsNs1852.polynomial_rings_eq_lem_682]
    exact (coeff_map A.subtype _ α).symm.trans (congrArg (·.coeff α) e1)
  · rw [matrix_linear_eq_lem_9940, PolynomialRingsNs1852.polynomial_rings_eq_lem_682, ← e2, coeff_map]
  · exact ((artin_galois_le_lem_2234 n A _).2.2.1 G.val d (PolynomialRingsNs1852.hom _)).coeff_eq_zero (mt PolynomialRingsNs1852.deg_ne_lem.2 a)
theorem PolynomialRingsNs1852.up {L : Type} [Field L] {H H' : ℝ} {x : L} (h : PolynomialRingsNs10 H x) (l : H ≤ H') : PolynomialRingsNs10 H' x :=
  ⟨h.1.imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩, fun ι => (h.2 ι).trans l⟩
theorem PolynomialRingsNs1852.mvpoly_poly_eq_lem_20 {L : Type} [Field L] : PolynomialRingsNs10 (1 : ℕ) (0 : L) :=
  ⟨⟨1, one_pos, le_rfl, by rw [mul_zero]; exact isIntegral_zero⟩, fun ι => by rw [map_zero, norm_zero]; exact Nat.cast_nonneg _⟩
theorem SchemesCurvesNs490 : IsMvpolyPolyEqPred100 → CoreArithmeticNs48 → LogHeightFinrankLogStruct → IsMvpolyPolyFinrankExistsPred40 → ArtinGaloisNs1770 := by
  intro artin_galois_le_lem_2234 sp sh sr n d p K _ _ x τ g Q u₀ w gen hw hQ
  obtain ⟨u, r₀, u0, h⟩ := sp K (AlgebraicClosure K) (mvpolyPolyMatrixDef_40 n d) (Fin p ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ mvpolyPolyMatrixDef_40 n d) x
    (Sum.elim (fun a => algebraMap K _ (τ a)) (Sum.elim (fun q => g.val q.1 q.2) (Sum.elim (fun q => (g⁻¹).val q.1 q.2) fun α => algebraMap K _ (aeval τ (Q α).leadingCoeff)⁻¹))) gen
  generalize algebraMap K (AlgebraicClosure K) = j at hQ h
  refine ⟨u, u0, fun r => ?_⟩
  choose c hc using fun α => sr p (r * r₀) (Q α)
  refine ⟨r * r₀ + 1 + ∑ α ∈ mvpolyPolyMatrixDef_40 n d, c α, fun F _ _ y H hr H1 hy n0 sz => ?_⟩
  rw [map_mul] at n0
  obtain ⟨L, _, _, _, A, ψ, fr, matrix_linear_ne_zero_lem_350, hP⟩ := h F y hy (left_ne_zero_of_mul n0)
  have fL : finrank ℚ L ≤ r * r₀ := by
    rw [← finrank_mul_finrank ℚ F L, hr]
    exact Nat.mul_le_mul_left _ fr
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Subtype.forall] at matrix_linear_ne_zero_lem_350
  obtain ⟨G, z, hz⟩ := PolynomialRingsNs1852.IsCoreArithmeticEqPred2 artin_galois_le_lem_2234 j (algebraMap F L) x y g A ψ matrix_linear_ne_zero_lem_350.2.1 matrix_linear_ne_zero_lem_350.2.2.1 fun α => by
    have := hP (X α)
    rwa [aeval_X, aeval_X] at this
  refine ⟨L, inferInstance, inferInstance, inferInstance, G, fL.trans ((Nat.le_succ _).trans (Nat.le_add_right _ _)), fun α => ?_⟩
  rw [(hz α).2.1]
  by_cases a : α ∈ mvpolyPolyMatrixDef_40 n d
  · have k := PolynomialRingsNs1852.matrix_linear_prop_of_matrix_lem j (algebraMap F L) ψ hw (right_ne_zero_of_mul n0) matrix_linear_ne_zero_lem_350.1 hP (z α) (hQ α).1 (matrix_linear_ne_zero_lem_350.2.2.2 α a) (by
      rw [(hz α).1]
      exact (hQ α).2)
    exact PolynomialRingsNs1852.up (hc α L (fun i => algebraMap F L (aeval y (w i) / aeval y u₀)) (ψ (z α)) H fL H1 (fun i => ((sh F _).2.2 L H).1.2 (sz i)) k.1 k.2)
      (PolynomialRingsNs1852.mono H1 ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) a).trans (Nat.le_add_left _ (r * r₀ + 1))))
  · rw [(hz α).2.2 a, map_zero]
    exact PolynomialRingsNs1852.up PolynomialRingsNs1852.mvpoly_poly_eq_lem_20 (PolynomialRingsNs1852.mvpoly_poly_eq_lem H1 ((Nat.le_add_left 1 (r * r₀)).trans (Nat.le_add_right _ (∑ α ∈ mvpolyPolyMatrixDef_40 n d, c α))))
end SmoothHypersurfaces
