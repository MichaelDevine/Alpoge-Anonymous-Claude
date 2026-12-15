import Proofs.WittSubspace.MixedShimuraArtinGaloisDvd
import Proofs.PolynomialRings.MPolynomialRingsIff

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura.M
open MvPolynomial PureShimura MixedShimura.T MixedShimura.L CoreArithmeticNs3622
open Finsupp (degree mapDomain)
open MatrixLinearNs2372 (ConvexMeasureNs1122 ArtinGaloisNs1088)
open MatrixLinearNs2372.F (Closed2 IsMvpolyPolyCoeffExistsPred32 polynomial_rings_iff_lem_218)
open OptimalSubvarieties (Over schemes_curves_iff_lem mvpoly_poly_mem_lem_214 mvpoly_poly_eq_lem_490 matrix_linear_eq_lem_13820 polynomialRingsDef_528 co)
open OptimalSubvarieties.C (polynomial_rings_prop_of_mvpoly_poly_lem_910 witt_subspace_prop_lem_50 mvpolyPolyDef_182 supp_iff_lem_56 IsSuppAbsLePred supp_abs_ne_lem)
variable {g r M : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r}
theorem _root_.WittSubspaceNs918.polynomial_rings_eq_lem_1796 {inf_place_fld_8 : ℕ} (a : CoreArithmeticStruct268) : WittSubspaceNs918.IsArtinGaloisIffPred40 inf_place_fld_8 := fun _ _ _ _ _ D _ _ _ _ _ _ b =>
  ⟨(artin_galois_exists_lem_240 _ _ _ _ _ _ _ _ _ _ D.model b.model).1, fun x u z v => ⟨fun p =>
    let ⟨p1, p2⟩ := polynomial_rings_eq_lem_4870 p (polynomial_rings_ne_zero_lem_20 (D.model.ne _ v.1) (b.model.ne _ v.2))
    let ⟨γ, c, T, t, e⟩ := (D.sep _ u.1 _ v.1).1 p1
    let ⟨δ, d, e'⟩ := (b.sep _ u.2 _ v.2).1 p2
    ⟨γ, c, δ, d, (T, x.2), (polynomial_rings_iff_lem_172 a D.symm u).2 ⟨t, rfl⟩, Prod.ext e e'⟩, fun ⟨γ, c, δ, d, y, t, e⟩ =>
    polynomial_rings_mem_lem_270 ((D.sep _ u.1 _ v.1).2 ⟨γ, c, y.1, t.1, congrArg Prod.fst e⟩) ((b.sep _ u.2 _ v.2).2
      ⟨δ, d, (congrArg Prod.snd e).trans (congrArg (arithmeticAction δ) ((polynomial_rings_iff_lem_172 a D.symm u).1 t).2)⟩)⟩⟩
theorem _root_.WittSubspaceNs918.polynomial_rings_eq_lem_5372 {inf_place_fld_8 : ℕ} (lb : WittSubspaceNs918.MatrixLinearNs380 inf_place_fld_8) (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) : WittSubspaceNs918.IsWittSubspaceIffPred12 inf_place_fld_8 := fun g => ArtinGaloisNs298.PolynomialRingsNs256.mono (lb.good g) fun M _ ⟨c, 𝒮, hg⟩ r 𝔲 D _ B κ _ θ 𝒯 b => by
  have coreArithmeticDef_2492 := a.b.val_fld_5832 g r M c 𝒮 hg
  obtain ⟨_, m⟩ := (a.b.val_fld_2890 g r M c 𝒮 hg).1
  obtain ⟨N, hN⟩ := OptimalSubvarieties.C.deg_abs_exists_lem D
  have mm : ∀ {γ δ}, OptimalSubvarieties.MatrixLinearNs1276 γ → δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3 → ∀ p ∈ B.X r, matrix_linear_eq_lem_120 γ δ p ∈ B.X r := fun u v p h =>
    ⟨OptimalSubvarieties.polynomial_rings_mem_lem_578 a.G a.l u h.1, AbelianHeightsNs16.polynomial_rings_mem_lem_578 x.lv v h.2⟩
  have fwd : ∀ {γ δ}, OptimalSubvarieties.MatrixLinearNs1276 γ → δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3 → ∀ f ∈ polynomial_rings_iff_lem_218 (CoreArithmeticNs3622.artin_galois_exists_lem_240 D.θ θ), ∃ f' ∈ polynomial_rings_iff_lem_218 (CoreArithmeticNs3622.artin_galois_exists_lem_240 D.θ θ), ∀ p ∈ B.X r,
      f p = 0 ↔ f' (matrix_linear_eq_lem_120 γ δ p) = 0 := by
    rintro γ δ u v _ ⟨n, P, hP, -, rfl⟩
    obtain ⟨c, ι, h⟩ := mono a coreArithmeticDef_2492 D u
    obtain ⟨G, g1, g2⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 x b (AbelianHeightsNs16.matrix_linear_iff_lem_886 x.lv (AbelianHeightsNs16.polynomial_rings_eq_lem_90 x.lv v))
    refine ⟨_, ⟨_, bind₁ (fun i => C (c i.1) * rename (ι i.1, ·) (G i.2)) P,
      hP.aeval _ fun i => (g1 i.2).rename_isHomogeneous.C_mul _, fun _ => trivial, rfl⟩, fun p w => ?_⟩
    refine (polynomial_rings_prop_of_diff_lem hP (polynomial_rings_mem_lem_270 (h _ w.1) (g2 _ w.2))).symm.trans (Eq.congr_left ((matrix_linear_eq_lem_13820 _ _ _).trans
      (congrArg (eval · P) (funext fun i => ?_))).symm)
    rw [map_mul, eval_C, submoduleDef_184, mul_assoc]
    exact congrArg _ ((witt_subspace_eq_lem_2414 (g1 i.2) _ _ _).trans (by rw [pow_one]; rfl))
  refine ⟨(artin_galois_exists_lem_240 _ _ _ _ _ _ _ _ _ _ m b.model).1, fun K => ⟨fun W => ⟨fun h => ⟨polynomial_rings_prop_of_matrix_det_lem_6 (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2)
    (φ' := fun p => D.θ p.1) (ψ' := fun p => θ p.2) (fun i => monomial (D.α i) 1) .X (fun _ => witt_subspace_prop_lem_50 K _) (mvpoly_poly_mem_lem_214 K)
      (fun p w => ⟨⟨supp_abs_ne_lem coreArithmeticDef_2492 w.1, b.model.ne _ w.2⟩, fun t t0 => ⟨?_, polynomial_rings_eq_lem_1472 _ t0⟩⟩) h, fun p w z u => ?_⟩, fun ⟨h, st⟩ =>
      finrank_exists_of_card_abs_lem a D Prod.fst (ψ := fun p => θ p.2) (fun p w => ⟨w.1, b.model.ne _ w.2⟩) (fun p w T u =>
        ⟨(T, p.2), st p w ((polynomial_rings_iff_lem_172 a D.symm ((mvpoly_poly_mem_lem_44.1 h).1 w)).2 ⟨u, rfl⟩), rfl, rfl⟩) h⟩, fun p w => ?_⟩, fun γ u δ v =>
    ⟨fun p z h => ⟨h.1, h.2 ▸ mm u v p h.1⟩, fun p h => ⟨_, h, rfl⟩, fun p h => ⟨_, mm (OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l u) (inv_mem v) p h, by
      simpa only [inv_inv] using (norm_exists_lem_180 a (OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l u) δ⁻¹ h).symm⟩, fun f h => (fwd u v f h).imp fun f' y =>
        ⟨y.1, fun p z h => h.2 ▸ y.2 p h.1⟩, fun f h => (fwd (OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l u) (inv_mem v) f h).imp fun f' y =>
        ⟨y.1, fun p z h => by rw [h.2, y.2 _ (mm u v p h.1), norm_exists_lem_180 a u δ h.1]⟩⟩⟩
  · simp only [supp_iff_lem_56, one_mul]
    exact OptimalSubvarieties.C.matrix_linear_prop_of_deg_lem hN ⟨t, t0, rfl⟩
  · obtain ⟨s, h⟩ := mvpoly_poly_mem_lem_44.1 h
    obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := (polynomial_rings_iff_lem_172 a D.symm (s w)).1 u
    exact h z ⟨u1.1, core_arithmetic_eq_lem_20322 ▸ (s w).2⟩ fun f y e => (OptimalSubvarieties.convex_measure_eq_zero_lem_1000 y (polynomial_rings_mem_lem_270 ((D.sep _ (s w).1 _ u1.1).2 (OptimalSubvarieties.artin_galois_mem_lem_1248 _ u1))
      ⟨1, one_ne_zero, by rw [core_arithmetic_eq_lem_20322, one_smul]⟩)).2 (e p w)
  · have e1 : OptimalSubvarieties.artinGaloisDef_56 K (CoreArithmeticNs3622.artin_galois_exists_lem_240 D.θ θ p) = _ := polynomial_rings_eq_lem_3244 a.k.hRK (D.model.ne _ w.1) (b.model.ne _ w.2)
    have e2 : OptimalSubvarieties.artinGaloisDef_56 K (CoreArithmeticNs3622.artin_galois_exists_lem_240 (co M) θ p) = _ := polynomial_rings_eq_lem_3244 a.k.hRK (supp_abs_ne_lem coreArithmeticDef_2492 w.1) (b.model.ne _ w.2)
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, -, core_arithmetic_exists_lem_1208⟩ := ((a.b.val_fld_6416 g r M c 𝒮 hg 𝔲 D).2.1 (polynomialRingsDef_528 K (θ p.2))).2.2 _ w.1
    rw [e1, e2, add_assoc]
    refine ⟨Nat.add_le_add_left witt_subspace_eq_lem_336 _, Nat.add_le_add_left core_arithmetic_exists_lem_182 _, fun s => congrArg _ (core_arithmetic_exists_lem_1208 fun T u => ⟨u.1, ?_⟩)⟩
    rintro _ ⟨n, P, hP, o, rfl⟩
    exact polynomial_rings_eq_zero_of_mvpoly_poly_lem_150 (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2) (q := (T, p.2)) (s ((polynomial_rings_iff_lem_172 a D.symm w).2 ⟨u, rfl⟩)) rfl
      (polynomial_rings_ne_zero_lem_20 (supp_abs_ne_lem coreArithmeticDef_2492 u.1) (b.model.ne _ w.2)) hP o
end MixedShimura.M
end
