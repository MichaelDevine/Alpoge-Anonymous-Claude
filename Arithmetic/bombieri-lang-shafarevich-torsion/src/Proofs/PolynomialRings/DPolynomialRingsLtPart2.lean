import Proofs.CoreArithmetic.DCoreArithmeticStruct316

set_option autoImplicit false
noncomputable section
open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties.D
attribute [local irreducible] IsMatrixSumEqPred matrixSumMatrixDef_20 sumDef_518 polyIdealPrimeDef

theorem polynomial_rings_lt_lem_56 : CoreArithmeticStruct316 → IsIdealExistsPred20 → IsArtinGaloisExistsPred118 → IsMvpolyPolyExistsPred192 → ∀ a b, 0 < a → IsMvpolyPolyCoeffExistsPred2 a b → CoreArithmeticNs3902.PolynomialRingsNs100 a b := by
  classical
  intro o up combinatorics_graph_eq_lem_5482 absDef_436 a b a0 mvpolyPolyDef_182 N n d K _ _ T fg
  obtain ⟨D, up⟩ := up N d
  choose c hc using fun s => combinatorics_graph_eq_lem_5482 a b a0 mvpolyPolyDef_182 s N n D K T fg
  have cl : ∀ s (z : PolynomialRingsNs1434 s N (AlgebraicClosure K)), ∃ c' : Finset (PolynomialRingsNs1434 s N K), ∀ F, IsArtinGaloisExistsPred546 n D a b T F → ∀ h : GL (Fin N) (AlgebraicClosure K),
      matrixSumMatrixDef_20 h.val (map (algebraMap K _) F) = z → ∃ (u : Kˣ) (γ : GL (Fin N) K), C (u : K) * matrixSumMatrixDef_20 γ.val F ∈ c' := fun s z => by
    by_cases ex : ∃ F, IsArtinGaloisExistsPred546 n D a b T F ∧ ∃ h : GL (Fin N) (AlgebraicClosure K), matrixSumMatrixDef_20 h.val (map (algebraMap K _) F) = z
    · obtain ⟨F₀, f₀, h₀, e₀⟩ := ex
      refine (absDef_436 s N n D a b K (AlgebraicClosure K) T F₀ a0 (o.val_fld_1660 K fg) f₀).imp fun c' q F f h e => q F f ⟨h₀ * h⁻¹, ?_⟩
      rw [Units.val_mul, ← (o.matrixSumMatrixDef_20 s N _ _).2.1, e₀, ← e, (o.matrixSumMatrixDef_20 s N _ _).2.1, ← Units.val_mul, mul_inv_cancel, Units.val_one, (o.matrixSumMatrixDef_20 s N _ _).1]
    · exact ⟨∅, fun F f h e => (ex ⟨F, f, h, e⟩).elim⟩
  choose c' hc' using cl
  refine ⟨insert ⊥ ((Finset.range (mvpolyPolyMatrixDef_40 N D).card).biUnion fun s => (c s).biUnion fun z => (c' s z).image (polyIdealPrimeDef D)), fun I h ln matrix_linear_le_lem_2338 => ?_⟩
  obtain ⟨h', matrixLinearDef_1292⟩ := up n a b K I h
  rcases o.val_fld_4302 N n D a b K I a0 h' ln with rfl | ⟨s, hs, F, polynomial_rings_eq_lem_2166, rfl⟩
  · exact ⟨1, Finset.mem_insert.2 (.inl (o.move N K ⊥ 1).1)⟩
  have e : ∀ (u : Kˣ) (g : GL (Fin N) K), polyIdealPrimeDef D (C (u : K) * matrixSumMatrixDef_20 g.val F) = move g (polyIdealPrimeDef D F) := fun u g =>
    (((o.val_fld_1050 s N n D a b K _).1 (((o.val_fld_1050 s N n D a b K F).1 polynomial_rings_eq_lem_2166).1 g).1).2.1 u).2.trans (((o.val_fld_1050 s N n D a b K F).1 polynomial_rings_eq_lem_2166).1 g).2
  have f : IsArtinGaloisExistsPred546 n D a b T F := ⟨polynomial_rings_eq_lem_2166, fun O hO => by
    obtain ⟨g, m⟩ := matrixLinearDef_1292 O (matrix_linear_le_lem_2338 O hO)
    have ge := (((o.val_fld_1050 s N n D a b K F).1 polynomial_rings_eq_lem_2166).1 g).1
    obtain ⟨u, p⟩ := ((o.val_fld_288 s N n D a b K O _ ge.matrix_linear_eq_zero_lem_420).1 ge.ne).1
    exact ⟨u, g, p, by rwa [e]⟩⟩
  obtain ⟨k, m⟩ := hc s F f
  obtain ⟨u, γ, w⟩ := hc' s _ F f k rfl
  exact ⟨γ, Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨s, Finset.mem_range.2 hs, Finset.mem_biUnion.2 ⟨_, m, Finset.mem_image.2 ⟨_, w, e u γ⟩⟩⟩)⟩

end ProjectiveVarieties.D
