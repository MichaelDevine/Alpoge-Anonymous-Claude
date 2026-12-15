import Proofs.PolynomialRings.UniformBoundsCoreArithmeticNs812
import Proofs.MatrixLinear.MatrixLinearNs682ProdLe6
import Proofs.MatrixLinear.MatrixLinearNs2870MatrixLinear8
set_option autoImplicit false

open Set MatrixLinearNs2160.MatrixLinearNs718.J

namespace UniformBounds.ArtinGaloisNs2382

theorem artin_galois_eq_lem_9700 (artin_galois_mem_lem_1100 : UniformBounds.IsMatrixLinearEqPred1546) (ch : UniformBounds.IsPolynomialRingsExistsPred436) : UniformBounds.IsPolynomialRingsExistsPred192 := by
  intro F K _ _ _ _ fg κ _ _ y D polynomial_rings_iff_lem_218 m m0 a a0 n g hg
  obtain ⟨Z₀, IsConvexMeasureExistsPred82⟩ := id fg
  obtain ⟨M, x, b, X, u, h1, h2, h3⟩ := MatrixLinearNs2870.matrixLinearDef_8 (F := F) (α := (l : ℕ) × (Fin l → K) × (κ → K) × (Fin l → ℤ))
    (fun O _ _ _ s => MatrixLinearNs682.val_prod_le_lem_6 O s) (fun u => CoreArithmeticNs812 (Option.elim · 1 u.2.1) a 1 u.2.1 u.2.2.1 u.2.2.2 ∧ IsDerivExistsPred14 D u.2.2.1 ≠ 0)
    (fun u => range u.2.1 ∪ range fun j => g j / matrixLinearDef_900 D u.2.1 u.2.2.1 ^ m) (fun _ => (finite_range _).union (finite_range _)) (fun O o => by
      obtain ⟨v, core_arithmetic_eq_lem_15176, k⟩ := MatrixLinearNs2870.matrix_linear_mem_of_val_lem_10 O (IsDerivExistsPred14 D) g fun j => artin_galois_mem_lem_1100 F K fg κ y D polynomial_rings_iff_lem_218 m m0 _ (submodule_iff_lem_30.1 (hg j)) O o
      obtain ⟨l, e, h, δ, c, matrix_linear_le_lem_604, ideal_zmod_eventually_lem, q⟩ := ch F K fg κ y D polynomial_rings_iff_lem_218 O o a a0 v core_arithmetic_eq_lem_15176
      exact ⟨⟨l, e, h, δ⟩, ⟨c, ideal_zmod_eventually_lem⟩, union_subset (range_subset_iff.2 matrix_linear_le_lem_604) (range_subset_iff.2 (k _ q))⟩)
    ((finite_range y).union Z₀.finite_toSet)
  obtain ⟨L, hL⟩ := Finite.exists_le fun i => (u i).1
  choose e e1 e2 matrix_linear_eq_lem_9940 using fun i => MatrixLinearNs2870.IsWittSubspaceLtPred2 (hL i) (u i).2.1
  choose δ hδ using fun i => matrix_linear_eq_lem_9940 i (u i).2.2.2
  refine ⟨M, x, (insert_subset_insert subset_union_left).trans h1, top_le_iff.1 (IsConvexMeasureExistsPred82.ge.trans (IntermediateField.adjoin.mono _ _ _
    ((subset_union_right.trans (subset_insert _ _)).trans h1))), b, L, X, e, fun i => (u i).2.2.1, δ, fun i => ?_, h3⟩
  obtain ⟨⟨c, ideal_zmod_eventually_lem⟩, x0, t⟩ := h2 i
  refine ⟨⟨⟨x0, fun j => ?_⟩, ⟨mul_one (X i) ▸ t 1 (.inl rfl), fun j => t _ (insert_subset_insert subset_union_left (e1 i j))⟩,
    c.mon.1.trans (hδ i), fun r => ?_⟩, ideal_zmod_eventually_lem, fun j => ?_⟩
  · rcases e1 i j with z | ⟨r, z⟩
    · exact z ▸ one_ne_zero
    · exact z ▸ c.ne.2 r
  · obtain ⟨A, hA⟩ := c.mon.2 r
    exact (matrix_linear_eq_lem_9940 i A).imp fun _ z => hA.trans z
  · rw [mul_div_assoc, matrixLinearDef_900, e2]
    exact t _ (.inr (.inr ⟨j, rfl⟩))

end UniformBounds.ArtinGaloisNs2382
