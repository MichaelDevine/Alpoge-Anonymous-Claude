import Proofs.ComplexAnalytic.GCoreArithmeticNs1836
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq
import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix Complex MvPolynomial
open MatrixLinearNs2372 (ConvexMeasureNs1122 ConvexMeasureNs412 IsMvpolyPolyMatrixExistsPred142 artinGaloisDef_934 ex)
namespace WittSubspaceNs26
open MatrixLinearNs2372.F

theorem polynomial_rings_exists_lem_576 (p2 : BinaryPolynomial) {A κ : Type} [Fintype κ] {X W : Set A} {θ : A → κ → ℂ} {𝒯} (mvpolyPolyDef_182 : ArtinGaloisNs80 X θ 𝒯)
    {𝒞 : Set (Set A)} (w : MatrixLinearNs2372.F.Subvariety X (polynomial_rings_iff_lem_218 θ) W) (c : 𝒞.Countable) (cl : ∀ Z ∈ 𝒞, MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 θ) Z)
    (s : W ⊆ ⋃₀ 𝒞) : ∃ Z ∈ 𝒞, W ⊆ Z := by
  by_contra ne
  have core_arithmetic_eq_lem_9530 : W ⊆ X := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  have : ∀ Z : 𝒞, ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ z ∈ Z.1, eval (θ z) P = 0) ∧
      ∃ v ∈ W, eval (θ v) P ≠ 0 := fun Z => by
    obtain ⟨v, a, b⟩ := Set.not_subset.1 fun h => ne ⟨Z, Z.2, h⟩
    obtain ⟨T, hT, e⟩ := cl Z Z.2
    by_contra z
    refine b (e.symm.subset ⟨core_arithmetic_eq_lem_9530 a, fun f hf => by_contra fun h => ?_⟩)
    obtain ⟨k, P, hP, -, rfl⟩ := hT hf
    exact z ⟨k, P, hP, fun u hu => (e.subset hu).2 _ hf, v, a, h⟩
  choose k P hP z v core_arithmetic_eq_lem_15176 nz using this
  have := c.to_subtype
  obtain ⟨p, hp, l⟩ := (p2 A κ X θ 𝒯 mvpolyPolyDef_182).1 W _ w (Set.countable_range fun q : 𝒞 × (κ →₀ ℕ) => (P q.1).coeff q.2)
  obtain ⟨Z, a, b⟩ := s hp
  exact nz ⟨Z, a⟩ ((l (core_arithmetic_eq_lem_15176 ⟨Z, a⟩)).2 _ ⟨_, _, hP ⟨Z, a⟩, fun m => ⟨(_, m), rfl⟩, rfl⟩ (z _ p b))

theorem matrix_linear_eq_lem_10468 (p2 : BinaryPolynomial) (lv : F.CanonicalHeights) (val_fld_3436 : F.MatrixLinearNs2856) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (alg : ArtinGaloisStruct436) : G.IsComplexAnalyticExistsPred82 := by
  classical
  intro D M κ _ θ 𝒯 m0 abelian_heights_eq_lem_2914 b
  have schemesCurvesDef_666 := fun U y o => (alg D M κ θ 𝒯 m0 abelian_heights_eq_lem_2914 b U y o).1
  refine ⟨⟨by rintro _ ⟨U, y, o, rfl⟩; exact schemesCurvesDef_666 U y o, fun W w => ?_⟩, fun W 𝒞 w => polynomial_rings_exists_lem_576 p2 b.model w⟩
  have core_arithmetic_eq_lem_9530 : W ⊆ D.X := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  obtain ⟨y₁, h₁⟩ := w.2.1
  have ex : ∃ m, ∃ U y, D.ArtinGaloisNs1668 U y ∧ W ⊆ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y) ∧ D.finrankDef_12 U y = m :=
    ⟨_, ⊤, y₁, ⟨core_arithmetic_eq_lem_9530 h₁, fun _ _ _ _ => trivial, fun _ _ => L.matrix_linear_mem_lem_2534⟩, fun v h => polynomial_rings_mem_lem_546 _ _ ⟨core_arithmetic_eq_lem_9530 h, L.matrix_linear_mem_lem_2534⟩, rfl⟩
  obtain ⟨U, y, o, s, e⟩ := Nat.find_spec ex
  refine ⟨_, ⟨⟨U, y, o, rfl⟩, s⟩, ?_⟩
  rintro _ ⟨⟨U', y', o', rfl⟩, s'⟩
  have : Countable (CoreArithmeticNs1920 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (matrixLinearDef_768 D.n) := Units.val_injective.countable
  have k : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ x ∈ D.submoduleAbsDef U y ∩ arithmeticAction γ '' D.submoduleAbsDef U' y', ∃ V ≤ U, D.ArtinGaloisNs1668 V x ∧
      D.submoduleAbsDef U y ∩ arithmeticAction γ '' D.submoduleAbsDef U' y' = D.submoduleAbsDef V x := fun γ h x hx => by
    obtain ⟨t1, t2, -⟩ := mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 (((lv D M).1 γ).1 h).1 o'
    rw [t2] at hx ⊢
    refine ⟨_, inf_le_left, L.matrix_linear_mem_lem_2098 ((val_fld_3436 D U y o).1 x hx.1).1 ((val_fld_3436 D _ _ t1).1 x hx.2).1, ?_⟩
    rw [← closed_eq_lem_28 hx.1.2, ← closed_eq_lem_28 hx.2.2]
    exact Set.ext fun v => ⟨fun a => ⟨a.1.1, L.submodule_eq_lem_226.ge ⟨a.1.2, a.2.2⟩⟩,
      fun a => ⟨⟨a.1, (L.submodule_eq_lem_226.le a.2).1⟩, a.1, (L.submodule_eq_lem_226.le a.2).2⟩⟩
  obtain ⟨_, ⟨γ, ⟨h, x, hx⟩, rfl⟩, c⟩ := polynomial_rings_exists_lem_576 p2 b.model w ((Set.to_countable
    {γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M | (D.submoduleAbsDef U y ∩ arithmeticAction γ '' D.submoduleAbsDef U' y').Nonempty}).image
      fun γ => abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y ∩ arithmeticAction γ '' D.submoduleAbsDef U' y')) (by
    rintro _ ⟨γ, ⟨h, x, hx⟩, rfl⟩
    obtain ⟨V, -, a, d⟩ := k γ h x hx
    simp only [d]; exact (schemesCurvesDef_666 V x a).1) fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨δ, a, x, hx, rfl⟩ := s core_arithmetic_eq_lem_15176
    obtain ⟨δ', a', x', hx', f⟩ := s' core_arithmetic_eq_lem_15176
    have m : x ∈ D.submoduleAbsDef U y ∩ arithmeticAction (δ⁻¹ * δ') '' D.submoduleAbsDef U' y' :=
      ⟨hx, x', hx', by rw [core_arithmetic_eq_lem_24950, ← f, ← core_arithmetic_eq_lem_24950, inv_mul_cancel, core_arithmetic_eq_lem_248]⟩
    exact ⟨_, ⟨δ⁻¹ * δ', ⟨mul_mem (inv_mem a) a', x, m⟩, rfl⟩, δ, a, x, m, rfl⟩
  obtain ⟨V, le, a, d⟩ := k γ h x hx
  obtain ⟨h_step_hyp_9448, em⟩ := (val_fld_3436 D U y o).1 x hx.1
  simp only [d] at c
  have q := ((val_fld_3436 D V x a).2.1 U h_step_hyp_9448 fun v h => ⟨h.1, submodule_iff_lem_134 le h.2⟩).2
    (by rw [em, e]; exact Nat.find_min' ex ⟨V, x, a, c, rfl⟩)
  rw [closed_eq_lem_28 hx.1.2, ← d] at q
  rintro _ ⟨δ, a, v, core_arithmetic_eq_lem_15176, rfl⟩
  obtain ⟨u, hu, rfl⟩ := (q.symm.subset core_arithmetic_eq_lem_15176).2
  exact ⟨δ * γ, mul_mem a h, u, hu, (core_arithmetic_eq_lem_24950 _ _ _).symm⟩
end WittSubspaceNs26

end PureShimura
