import Proofs.ArtinGalois.UniformBoundsSurjExistsPred12
import Proofs.PolynomialRings.PolynomialRingsNs176SumEq4
set_option autoImplicit false

open MvPolynomial Set IntermediateField GT

namespace UniformBounds.ArtinGaloisNs2382

theorem artin_galois_prop_lem_2504 (val_iff_lem_160 : UniformBounds.IsValExistsPred78) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (sub : UniformBounds.IsMatrixLinearEqPred912) (mvpoly_poly_le_of_submodule_lem : UniformBounds.IsSurjExistsPred12) {k Ω R L ι ν μ : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Field Ω] [Field R] [Field L] [Finite ι] [Finite ν] [Finite μ] [Algebra k Ω] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
    [Algebra Ω R] [Algebra R L] [Algebra k R] [IsScalarTower Ω R L] [IsScalarTower k R L] [IsScalarTower k Ω R]
    (c : ι → Ω) (top : adjoin k (range c) = ⊤) (ξ : ν → L) (e : μ → ν) (η : μ → R) (coreArithmeticDef_1846 : adjoin Ω (range η) = ⊤)
    (hη : ∀ m, algebraMap R L (η m) = ξ (e m)) :
    ∃ s : MvPolynomial ι k, aeval c s ≠ 0 ∧ ∀ (c' : ι → k) (L' : Type) [Field L'] [Algebra k L'] (val_fld_48 : ν → L'), aeval c' s ≠ 0 →
      (∀ Q : MvPolynomial (ι ⊕ ν) k, aeval (Sum.elim (algebraMap Ω L ∘ c) ξ) Q = 0 → aeval (Sum.elim (algebraMap k L' ∘ c') val_fld_48) Q = 0) →
      (∀ x : ν → k, (∀ Q : MvPolynomial (ι ⊕ ν) k, aeval (Sum.elim (algebraMap Ω L ∘ c) ξ) Q = 0 → aeval (Sum.elim c' x) Q = 0) →
        ∀ P : MvPolynomial ν k, aeval val_fld_48 P = 0 → aeval x P = 0) → GeneralType k (adjoin k (range (val_fld_48 ∘ e))) → GeneralType Ω R := by
  classical
  obtain ⟨Y, hY⟩ := PolynomialRingsNs176.matrix_linear_eq_of_mvpoly_poly_lem η coreArithmeticDef_1846
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := PolynomialRingsNs176.matrix_linear_eq_of_mvpoly_poly_lem c top
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite Z
  obtain ⟨s, s0, h⟩ := PolynomialRingsNs176.pre c top ξ e η hη (Subtype.val : Y → μ) hY.1
  refine ⟨s, s0, fun c' L' _ _ val_fld_48 s1 spec matrix_linear_nonempty_lem_12 gt => ?_⟩
  obtain ⟨h0, h1, h2⟩ := h c' L' val_fld_48 s1 spec matrix_linear_nonempty_lem_12
  by_cases eq : ∀ i, c i = algebraMap k Ω (c' i)
  · obtain ⟨j, hj⟩ := PolynomialRingsNs176.lift (val_fld_48 ∘ e) η (h1 eq)
    exact sub k Ω R _ j gt (PolynomialRingsNs176.artin_galois_prop_of_abs_lem coreArithmeticDef_1846) (PolynomialRingsNs176.mvpoly_poly_exists_of_ideal_prime_lem hY _ fun o => subset_adjoin _ _ (hj _))
  obtain ⟨A, a, coreArithmeticDef_1330, matrix_eq_lem_2602, a0, ia, hA⟩ := PolynomialRingsNs176.polynomial_rings_prop_lem_22 c c' h0 (not_forall.1 eq)
  obtain ⟨h_step_hyp_54108, t, i, d₀, abelianHeightsDef_64, va⟩ := val_iff_lem_160 k Ω (PolynomialRingsNs176.artin_galois_prop_of_abs_lem top) Z _ A a IsConvexMeasureExistsPred82 coreArithmeticDef_1330 matrix_eq_lem_2602 a0 ia
  obtain ⟨O, lt, hO, N, U⟩ := h2 h_step_hyp_54108 (fun x => abelianHeightsDef_64 (A.algebraMap_mem x)) (hA h_step_hyp_54108 abelianHeightsDef_64 va)
  have d : IsMvpolyPolyValNeZeroPred k O (Sum.elim (algebraMap Ω R ∘ t) fun j : Y => η j) (.inl i) :=
    ⟨PolynomialRingsNs176.ArtinGaloisStruct2 d₀.1 hY, lt _ d₀.2.1, U Z t i d₀.2.2⟩
  have artinGaloisDef_1580 : ArtinGaloisNs k R := PolynomialRingsNs176.polynomial_rings_eq_lem_4816 (PolynomialRingsNs176.artin_galois_prop_of_abs_lem top) (PolynomialRingsNs176.artin_galois_prop_of_abs_lem coreArithmeticDef_1846)
  obtain ⟨IsConvexMeasureLePred102, artinGaloisDef_1218, -, -, -, matrixLinearDef_666⟩ := val_abs_ne_zero_lem_4 k R artinGaloisDef_1580 (Z ⊕ Y) O _ _ d
  obtain ⟨S, _, _, φ, mvpoly_poly_ideal_mem_lem_34, lo, hc, ev⟩ := PolynomialRingsNs176.tensor_liouville_le_lem_2 (σ := μ) IsConvexMeasureLePred102.2
  obtain ⟨IsCoreArithmeticEqPred1338, coeffSumDef_6⟩ := matrixLinearDef_666 S φ (fun o => φ ⟨_, artinGaloisDef_1218 o.1⟩) mvpoly_poly_ideal_mem_lem_34 lo hc fun o => ⟨_, rfl⟩
  obtain ⟨j, hj⟩ := PolynomialRingsNs176.lift (val_fld_48 ∘ e) (fun m => φ ⟨η m, hO m⟩) fun P => (ev η hO P).trans (N P)
  refine mvpoly_poly_le_of_submodule_lem k Ω R S Z Y t _ i O φ (fun o => φ ⟨_, artinGaloisDef_1218 (.inl o.1)⟩) artinGaloisDef_1580 d₀.1 d mvpoly_poly_ideal_mem_lem_34 lo hc (fun o => ⟨_, rfl⟩)
    (sub k _ S _ j gt (PolynomialRingsNs176.polynomial_rings_mem_lem_422 IsCoreArithmeticEqPred1338) (PolynomialRingsNs176.mvpoly_poly_exists_of_ideal_prime_lem coeffSumDef_6 _ ?_))
  rintro ⟨o | o, n⟩
  · have m : φ ⟨_, artinGaloisDef_1218 (.inl o)⟩ ∈ adjoin k (range fun o : {j // j ≠ i} => φ ⟨_, artinGaloisDef_1218 (.inl o.1)⟩) :=
      subset_adjoin k _ ⟨⟨o, fun z => n (congrArg _ z)⟩, rfl⟩
    exact IntermediateField.algebraMap_mem _ (⟨_, m⟩ : adjoin k (range fun o : {j // j ≠ i} => φ ⟨_, artinGaloisDef_1218 (.inl o.1)⟩))
  · exact subset_adjoin _ _ (hj o)

theorem artin_galois_eq_lem_2556 (val_iff_lem_160 : UniformBounds.IsValExistsPred78) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (sub : UniformBounds.IsMatrixLinearEqPred912) (mvpoly_poly_le_of_submodule_lem : UniformBounds.IsSurjExistsPred12) : UniformBounds.IsArtinGaloisExistsPred78 := by
  intro k _ _ _ L ι ν μ _ _ _ _ _ c ξ e
  obtain ⟨_, _, -⟩ := PolynomialRingsNs176.absDef_436 (adjoin k (range c)) (adjoin (adjoin k (range c)) (range (ξ ∘ e)))
  obtain ⟨s, s0, h⟩ := artin_galois_prop_lem_2504 val_iff_lem_160 val_abs_ne_zero_lem_4 sub mvpoly_poly_le_of_submodule_lem (k := k) (L := L) _ (PolynomialRingsNs176.gen c) ξ e _
    (PolynomialRingsNs176.gen (k := adjoin k (range c)) (ξ ∘ e)) fun _ => rfl
  have mem : ∀ {σ M : Type} [Field M] [Algebra k M] (y : σ → M) (P : MvPolynomial σ k), P ∈ ArtinGaloisNs3042.polyIdealPrimeDef k y ↔ aeval y P = 0 :=
    fun _ _ => RingHom.mem_ker
  refine ⟨s, fun z => s0 ?_, fun c' L' _ _ val_fld_48 s1 spec matrix_linear_nonempty_lem_12 gt => h c' L' val_fld_48 (fun z => s1 ((mem _ _).2 z))
    (fun Q z => (mem _ Q).1 (spec ((mem _ Q).2 z)))
    (fun x hx P z => (mem _ P).1 (matrix_linear_nonempty_lem_12 x (fun Q m => (mem _ Q).2 (hx Q ((mem _ Q).1 m))) ((mem _ P).2 z))) gt⟩
  rw [← _root_.map_eq_zero (algebraMap (adjoin k (range c)) L), ← aeval_algebraMap_apply]
  exact (mem _ _).1 z

end UniformBounds.ArtinGaloisNs2382
