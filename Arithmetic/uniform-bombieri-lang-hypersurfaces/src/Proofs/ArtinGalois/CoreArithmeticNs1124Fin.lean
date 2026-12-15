import Proofs.MatrixLinear.UniformBoundsDerivDvd
import Proofs.PolynomialRings.MatrixLinearNs176ExistsMvpolyPoly
import Proofs.PolynomialRings.CoreArithmeticNs768PolynomialRings1956
import Proofs.ArtinGalois.CoreArithmeticNs1124ArtinGaloisEq

set_option autoImplicit false
noncomputable section
namespace UniformBounds.CoreArithmeticNs1124
open IntermediateField Set Filter GT
open UniformBounds.MatrixLinearNs176 (matrix_linear_eq_of_mvpoly_poly_lem ArtinGaloisStruct2)
variable {k F L K : Type} [Field k] [CharZero k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K]

theorem fin (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsFinrankExistsPred134) (artin_galois_exists_lem_598 : IsTotDegExistsPred4) [FiniteDimensional k F] [Algebra K L] [IsScalarTower k K L] (f : ArtinGaloisNs k K) (h : adjoin F (range (algebraMap K L)) = ⊤)
    (e : Algebra.trdeg F L = Algebra.trdeg k K) (g : GeneralType F L) : GeneralType k K := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨t, b⟩ := matrix_linear_eq_of_mvpoly_poly_lem f
  obtain ⟨D, hD, -⟩ := (matrixLinearDef_1116 F L g.1 t _ (ArtinGaloisStruct2 (j := IsScalarTower.toAlgHom k K L) h e b)).1
  obtain ⟨m, m0, a, a0, G⟩ := (matrix_linear_mem_of_mvpoly_poly_lem_134 F L g.1 t _ D hD t (algebraMap K L ∘ Subtype.val)).1 g
  obtain ⟨al, θ, χ, p, q⟩ := deriv_val_exists_of_mvpoly_poly_lem k h
  refine artin_galois_exists_lem_598 k K L t Empty t (algebraMap K L ∘ Subtype.val) (fun i => (D i).restrictScalars k) Subtype.val m (fun _ => Empty.elim) a ⟨artin_galois_eq_lem_9000 g.1, b.algebraMap_comp, hD.dual⟩
    b.isAlgebraic_field al m0 a0 (fun _ => ⟨θ, χ, p, fun O o _ => q O o⟩) fun O o => ?_
  have u : ht (algebraMap K L ∘ Empty.elim) O = 1 := max_eq_left (Finset.sup_le fun i _ => i.elim)
  simp only [u, Finset.prod_const_one, mul_one]
  exact G O ⟨o.1, matrix_linear_mem_lem_1994 o.2⟩

theorem artin_galois_eq_lem_1214 (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsFinrankExistsPred134) (artin_galois_exists_lem_598 : IsTotDegExistsPred4) (polynomial_rings_eq_lem_3206 : IsMatrixLinearEqPred1966) (j : K →ₐ[k] L) (IsArtinGaloisExistsPred252 : ArtinGaloisNs k F) (f : ArtinGaloisNs k K) (fr : WittSubspaceNs64 F j) (g : GeneralType F L) : GeneralType k K := by
  obtain ⟨t, b⟩ := matrix_linear_eq_of_mvpoly_poly_lem IsArtinGaloisExistsPred252
  obtain ⟨F₁, n, s, s1, s2, _⟩ := linear_recurrence_le_lem IsArtinGaloisExistsPred252 b
  obtain ⟨u, c⟩ := matrix_linear_eq_of_mvpoly_poly_lem f
  obtain ⟨W, j₀, -, a1, a2, a3⟩ := core_arithmetic_prop_lem_12 j c (ArtinGaloisStruct2 fr.1 fr.2 c).1 F₁
  have := charZero_of_injective_algebraMap (algebraMap k F₁).injective
  have h : adjoin F (range (algebraMap W L)) = ⊤ := top_le_iff.1 (fr.1.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun a => ⟨j₀ a, a1 a⟩)))
  exact polynomial_rings_eq_lem_3206 k F₁ W K j₀ n s s1 s2 f ⟨a2, a3⟩ (fin (k := F₁) (F := F) (L := L) (K := W) matrixLinearDef_1116 matrix_linear_mem_of_mvpoly_poly_lem_134 artin_galois_exists_lem_598 (artin_galois_eq_lem_10114 a2 f) h (fr.2.trans a3.symm) g)

theorem artin_galois_eq_lem_5734 : UniformBounds.IsMatrixLinearEqPred290 := by
  intro model cert matrixLinearDef_1116 matrix_linear_mem_of_mvpoly_poly_lem_134 artin_galois_exists_lem_598 polynomial_rings_eq_lem_3206 k F L _ _ _ _ _ _ _ _ K _ _ j f fr g
  classical
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨u, c⟩ := matrix_linear_eq_of_mvpoly_poly_lem f
  have y := ArtinGaloisStruct2 fr.1 fr.2 c
  obtain ⟨D, hD, -⟩ := (matrixLinearDef_1116 F L g.1 u _ y).1
  obtain ⟨M, x, θ, e, N, finrankDef_12⟩ := model F L g.1 u _ D hD g
  obtain ⟨T, hT⟩ := id f
  obtain ⟨S, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := ((eventually_all.2 fun i => abs_mem_lem_212 k (a := x i) (fr.1.ge trivial)).and ((abs_mem_lem_212 k (a := θ) (fr.1.ge trivial)).and
    (((eventually_all_finset T).2 fun t _ => abs_mem_lem_212 k (a := j t) (finrankDef_12.top.ge trivial)).and (matrix_linear_eq_lem_5474 k finrankDef_12.cert)))).exists
  have IsCoreArithmeticEqPred1338 := artin_galois_eq_lem_2464 (F := k) S
  generalize adjoin k (S : Set F) = F₀ at s1 s2 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180 IsCoreArithmeticEqPred1338
  obtain ⟨W, j₀, a0, a1, a2, a3⟩ := core_arithmetic_prop_lem_12 j c y.1 F₀
  obtain ⟨x, rfl⟩ : ∃ x₀ : Fin M → W, W.val ∘ x₀ = x := ⟨fun i => ⟨x i, a0.le (s1 i)⟩, rfl⟩
  obtain ⟨θ, rfl⟩ : ∃ val_fld_6330 : W, val_fld_6330.1 = θ := ⟨⟨θ, a0.le s2⟩, rfl⟩
  have := charZero_of_injective_algebraMap (algebraMap k F₀).injective
  have y₀ := ArtinGaloisStruct2 a2 a3 c
  have f₀ := artin_galois_eq_lem_10114 a2 f
  obtain ⟨D₀, h₀, -⟩ := (matrixLinearDef_1116 F₀ W f₀ u _ y₀).1
  have r := CoreArithmeticNs768.tensor_liouville_le_lem_2 y₀ h₀.dual (D' := fun a => (D a).restrictScalars F₀) fun a b => (congrArg (D a) (a1 b)).trans (hD.dual a b)
  refine artin_galois_eq_lem_1214 (F := F₀) matrixLinearDef_1116 matrix_linear_mem_of_mvpoly_poly_lem_134 artin_galois_exists_lem_598 polynomial_rings_eq_lem_3206 j₀ IsCoreArithmeticEqPred1338 f ⟨a2, a3⟩ (cert F₀ W f₀ u _ D₀ h₀ M x θ e N ⟨fun a h => ?_,
    artin_galois_eq_lem_4390 W x (a0.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 (gen j hT _ witt_subspace_eq_lem_2272)))), fun z => finrankDef_12.ne (congrArg Subtype.val z), finrankDef_12.pos, pull W witt_subspace_eq_lem_3180 fun J => ?_⟩).1
  · obtain ⟨i, hi⟩ := finrankDef_12.mem (a := a.1) (h.imp (congrArg Subtype.val) fun ⟨i, hi⟩ => ⟨i, (a1 _).symm.trans (congrArg Subtype.val hi)⟩)
    exact ⟨i, Subtype.ext hi⟩
  · unfold deriv_dvd_lem
    rw [AlgHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
    cases a with
    | none => rfl
    | some a => exact (r a (x (J b))).symm
end UniformBounds.CoreArithmeticNs1124
