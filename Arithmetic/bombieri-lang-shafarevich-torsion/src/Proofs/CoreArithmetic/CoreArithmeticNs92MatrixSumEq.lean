import Proofs.MatrixLinear.CanonicalHeightsSubmodule172
set_option autoImplicit false

namespace CanonicalHeights.P.CoreArithmeticNs92
open Matrix
variable {ι κ : Type} (δ : Q →+* Q) {x x' y y' z : ι → Q}
theorem IsMatrixSumEqPred2 (h : ConvexMeasureNs1122 x y) : ConvexMeasureNs1122 y x := by
  obtain ⟨c, a, e⟩ := h
  exact ⟨c⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem mvpoly_poly_eq_lem_4 (h : ConvexMeasureNs1122 x y) (h' : ConvexMeasureNs1122 y z) : ConvexMeasureNs1122 x z := by
  obtain ⟨c, a, e⟩ := h
  obtain ⟨c', a', e'⟩ := h'
  exact ⟨c * c', mul_ne_zero a a', by rw [e, e', smul_smul]⟩
theorem witt_subspace_eq_lem_6 (h : ConvexMeasureNs1122 x y) : ConvexMeasureNs1122 (δ ∘ x) (δ ∘ y) := by
  obtain ⟨c, a, rfl⟩ := h
  exact ⟨δ c, (_root_.map_ne_zero δ).2 a, funext fun i => δ.map_mul c (y i)⟩
theorem matrix_linear_eq_lem_120 [Fintype κ] (M : Matrix ι κ Q) (h : ∀ i j, δ (M i j) = M i j) (v : κ → Q) : M *ᵥ (δ ∘ v) = δ ∘ (M *ᵥ v) := funext fun i => by
  show ∑ j, M i j * δ (v j) = δ (∑ j, M i j * v j)
  rw [_root_.map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [δ.map_mul, h]
theorem mvpolyPolyDef_182 (e : ℕ) (x : ι → Q) : prod_eq_lem_2 e (δ ∘ x) = δ ∘ prod_eq_lem_2 e x := funext fun w => (_root_.map_prod δ (fun s => x (w s)) Finset.univ).symm
theorem core_arithmetic_eq_lem_17194 (x : ι → Q) (y : κ → Q) : sum_iff_lem_44 (δ ∘ x) (δ ∘ y) = δ ∘ sum_iff_lem_44 x y := funext fun p => (δ.map_mul (x p.1) (y p.2)).symm
theorem convexMeasureDef_42 [Fintype ι] (L : CoreArithmeticNs1810 ι) (h : ConvexMeasureNs1122 x x') (h' : ConvexMeasureNs1122 y y') : ConvexMeasureNs1122 (schemes_curves_eq_lem_2 L x y) (schemes_curves_eq_lem_2 L x' y') := by
  obtain ⟨c, a, rfl⟩ := h
  obtain ⟨c', a', rfl⟩ := h'
  refine ⟨c * c * (c' * c'), mul_ne_zero (mul_ne_zero a a) (mul_ne_zero a' a'), Eq.trans (congrArg (L *ᵥ ·) (funext fun p => ?_)) (mulVec_smul L _ _)⟩
  simp only [sum_iff_lem_44, prod_eq_lem_2, Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul]
  ring
theorem mkPlacedTensor (h : ConvexMeasureNs1122 (sum_iff_lem_44 x y) (sum_iff_lem_44 x' y')) (x0 : x ≠ 0) (sumDef_200 : y ≠ 0) : ConvexMeasureNs1122 x x' := by
  obtain ⟨c, -, e⟩ := h
  obtain ⟨j, hj⟩ := Function.ne_iff.1 sumDef_200
  have q : x = (c * y' j / y j) • x' := funext fun i => by
    have w : x i * y j = c * (x' i * y' j) := congrFun e (i, j)
    show x i = c * y' j / y j * x' i
    rw [div_mul_eq_mul_div, eq_div_iff hj, w]
    ring
  exact ⟨_, fun a => x0 (by rw [q, a, zero_smul]), q⟩
end CanonicalHeights.P.CoreArithmeticNs92

open CanonicalHeights.P.CoreArithmeticNs92 in
theorem CanonicalHeights.P.galois_mem_lem_4 (finrankDef_12 : CanonicalHeights.ArtinGaloisStruct8) : CanonicalHeights.CoreArithmeticNs4000 := by
  intro ι T D _ _ _ k R β x ξ τ m γ hγ
  obtain ⟨L₀, G, q, -⟩ := finrankDef_12 ι T D k R β x ξ τ m
  obtain ⟨L, hL, matrix_linear_eq_lem_2250⟩ : ∃ L : CanonicalHeights.CoreArithmeticNs1810 ι, (∀ i j, L i j ∈ k) ∧ CanonicalHeights.MatrixLinearStruct4 x L := by
    obtain ⟨c, coreArithmeticDef_926, hx⟩ := q.exact
    exact ⟨c • L₀, fun i j => k.mul_mem coreArithmeticDef_926 (q.prop_fld_1972 i j), m.ext _ hx⟩
  have nz : ∀ (δ : Q →+* Q) a, δ ∘ x a ≠ 0 := fun δ a z => matrix_linear_eq_lem_2250.ne a (funext fun i => (_root_.map_eq_zero δ).1 (congrFun z i))
  have ex : ∀ δ : Q →+* Q, (∀ z ∈ k, δ z = z) → ∀ a, ∃ b, ConvexMeasureNs1122 (δ ∘ x a) (x b) := fun δ h a => (q.cut _ (nz δ a)).1 (by
    rw [mvpolyPolyDef_182, matrix_linear_eq_lem_120 δ G fun i j => h _ (q.prop_fld_1500 i j), (q.cut _ (matrix_linear_eq_lem_2250.ne a)).2 ⟨a, 1, one_ne_zero, (one_smul _ _).symm⟩]
    exact funext fun _ => δ.map_zero)
  choose ρ hρ using ex γ.toRingHom hγ
  choose σ hσ using ex γ.symm.toRingHom fun z a => γ.injective ((γ.apply_symm_apply z).trans (hγ z a).symm)
  have l : ∀ a, σ (ρ a) = a := fun a => m.inj _ _ (CanonicalHeights.P.CoreArithmeticNs92.mvpoly_poly_eq_lem_4 (IsMatrixSumEqPred2 (hσ _)) (by
    have := witt_subspace_eq_lem_6 γ.symm.toRingHom (IsMatrixSumEqPred2 (hρ a))
    rwa [show γ.symm.toRingHom ∘ γ.toRingHom ∘ x a = x a from funext fun i => γ.symm_apply_apply _] at this))
  have r : ∀ a, ρ (σ a) = a := fun a => m.inj _ _ (CanonicalHeights.P.CoreArithmeticNs92.mvpoly_poly_eq_lem_4 (IsMatrixSumEqPred2 (hρ _)) (by
    have := witt_subspace_eq_lem_6 γ.toRingHom (IsMatrixSumEqPred2 (hσ a))
    rwa [show γ.toRingHom ∘ γ.symm.toRingHom ∘ x a = x a from funext fun i => γ.apply_symm_apply _] at this))
  have ad : ∀ a b, ρ (a + b) = ρ a + ρ b := fun a b => m.inj _ _ (CanonicalHeights.P.CoreArithmeticNs92.mvpoly_poly_eq_lem_4 (IsMatrixSumEqPred2 (hρ _)) (mkPlacedTensor (y' := x (ρ a - ρ b)) (by
    have := convexMeasureDef_42 L (hρ a) (hρ b)
    rw [schemes_curves_eq_lem_2, mvpolyPolyDef_182, mvpolyPolyDef_182, core_arithmetic_eq_lem_17194, matrix_linear_eq_lem_120 γ.toRingHom L fun i j => hγ _ (hL i j)] at this
    rw [core_arithmetic_eq_lem_17194]
    exact CanonicalHeights.P.CoreArithmeticNs92.mvpoly_poly_eq_lem_4 (IsMatrixSumEqPred2 (witt_subspace_eq_lem_6 _ (matrix_linear_eq_lem_2250.add a b))) (CanonicalHeights.P.CoreArithmeticNs92.mvpoly_poly_eq_lem_4 this (matrix_linear_eq_lem_2250.add _ _))) (nz γ.toRingHom (a + b)) (nz γ.toRingHom (a - b))))
  exact ⟨⟨⟨ρ, σ, l, r⟩, ad⟩, fun a => IsMatrixSumEqPred2 (hρ a)⟩
