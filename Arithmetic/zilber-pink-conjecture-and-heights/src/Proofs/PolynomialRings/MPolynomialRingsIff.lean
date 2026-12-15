import Proofs.PolynomialRings.MMvpolyPolyMem
import Proofs.ArtinGalois.MixedShimuraArtinGaloisEqPart2
import Proofs.MatrixLinear.LMatrixLinearEq
import Proofs.MatrixLinear.AbelianHeightsNs16LogSuppCoeff
import Proofs.CoreArithmetic.PMatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace MixedShimura.M
open MvPolynomial PureShimura MixedShimura.T MixedShimura.L CoreArithmeticNs3622
open Finsupp (degree mapDomain)
open MatrixLinearNs2372 (ConvexMeasureNs1122 ArtinGaloisNs1088)
open MatrixLinearNs2372.F (Closed2 IsMvpolyPolyCoeffExistsPred32 polynomial_rings_iff_lem_218)
open OptimalSubvarieties (Over schemes_curves_iff_lem mvpoly_poly_mem_lem_214 mvpoly_poly_eq_lem_490 matrix_linear_eq_lem_13820 polynomialRingsDef_528 co)
open OptimalSubvarieties.C (polynomial_rings_prop_of_mvpoly_poly_lem_910 witt_subspace_prop_lem_50 mvpolyPolyDef_182 supp_iff_lem_56 IsSuppAbsLePred supp_abs_ne_lem)
variable {g r M : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r}

theorem polynomial_rings_iff_lem_172 (a : CoreArithmeticStruct268) (IsMatrixSumEqPred2 : ∀ S ∈ 𝔲, S.IsSymm) {x z : B.P r} (h : x ∈ B.X r) :
    z ∈ submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲, ⊥) x ↔ z.1 ∈ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲) x.1 ∧ z.2 = x.2 := and_congr_right fun w => by
  obtain ⟨S, -, e⟩ := (OptimalSubvarieties.C.abs_exists_lem_138 a.l IsMatrixSumEqPred2 h.1).le w
  have matrix_linear_eq_lem_9940 : OptimalSubvarieties.tau_2 z.1 = OptimalSubvarieties.tau_2 x.1 := by rw [e]; ext i j; simp [OptimalSubvarieties.tau_2, OptimalSubvarieties.IsMatrixCoeffMatrixEqZeroPred]
  refine ⟨fun u => funext fun i => ?_, fun e => ?_⟩
  · exact (matrix_linear_exists_lem_1056 i).symm.trans ((congrFun (sub_eq_zero.1 (submodule_eq_zero_lem_6.le u.2)) _).trans (matrix_linear_exists_lem_1056 i))
  · rw [show B.IsMatrixLinearLePred z = B.IsMatrixLinearLePred x from congrArg₂ (MatrixLinearNs806.card_abs_prod_le_lem B.e) (congrArg B.π matrix_linear_eq_lem_9940) e]; exact ⟨matrix_linear_mem_lem_328 h, by simp⟩
theorem polynomial_rings_eq_lem_1796 (a : CoreArithmeticStruct268) : IsArtinGaloisIffPred40 := fun _ => ⟨1, one_pos, fun _ _ _ _ _ D _ _ _ _ _ _ b =>
  ⟨(artin_galois_exists_lem_240 _ _ _ _ _ _ _ _ _ _ D.model b.model).1, fun x u z v => ⟨fun p =>
    let ⟨p1, p2⟩ := polynomial_rings_eq_lem_4870 p (polynomial_rings_ne_zero_lem_20 (D.model.ne _ v.1) (b.model.ne _ v.2))
    let ⟨γ, c, T, t, e⟩ := (D.sep _ u.1 _ v.1).1 p1
    let ⟨δ, d, e'⟩ := (b.sep _ u.2 _ v.2).1 p2
    ⟨γ, c, δ, d, (T, x.2), (polynomial_rings_iff_lem_172 a D.symm u).2 ⟨t, rfl⟩, Prod.ext e e'⟩, fun ⟨γ, c, δ, d, y, t, e⟩ =>
    polynomial_rings_mem_lem_270 ((D.sep _ u.1 _ v.1).2 ⟨γ, c, y.1, t.1, congrArg Prod.fst e⟩) ((b.sep _ u.2 _ v.2).2
      ⟨δ, d, (congrArg Prod.snd e).trans (congrArg (arithmeticAction δ) ((polynomial_rings_iff_lem_172 a D.symm u).1 t).2)⟩)⟩⟩⟩

theorem finrank_exists_of_card_abs_lem {A ι : Type} {X W : Set A} {K : Subfield ℂ} (a : CoreArithmeticStruct268) (D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) (t : A → ArtinGaloisNs1088 (g + r)) {ψ : A → ι → ℂ}
    (ht : ∀ p ∈ X, t p ∈ OptimalSubvarieties.absDef_574 g r ∧ ψ p ≠ 0) (st : ∀ p ∈ W, ∀ T ∈ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲) (t p), ∃ q ∈ W, t q = T ∧ ψ q = ψ p)
    (c : Closed2 X (IsMvpolyPolyCoeffExistsPred32 (fun p => submoduleDef_184 (co M (t p)) (ψ p)) K) W) :
    Closed2 X (IsMvpolyPolyCoeffExistsPred32 (fun p => submoduleDef_184 (D.θ (t p)) (ψ p)) K) W := by
  classical
  obtain ⟨s, c⟩ := mvpoly_poly_mem_lem_44.1 c
  refine polyDef_2 (fun p m => ⟨D.model.ne _ (ht p m).1, (ht p m).2⟩) s fun p m u v u0 v0 h => c p m ?_
  rintro _ ⟨n, P, hP, o, rfl⟩ z
  refine (prod_iff_lem_20 _ _).trans ((Finset.sum_fiberwise_of_maps_to (fun d => Finset.mem_image_of_mem fun d =>
    IsSuppAbsLePred 𝔲 (mapDomain Prod.fst d)) _).symm.trans (Finset.sum_eq_zero fun f supp_coeff_eq_lem_2 => ?_))
  obtain ⟨δ, e, n0, hj⟩ := D.gen _ (ht p m).1 ((P.support.filter fun d => IsSuppAbsLePred 𝔲 (mapDomain Prod.fst d) = f).image (mapDomain Prod.fst)) (by
    simp only [Finset.forall_mem_image, Finset.mem_filter]
    exact fun d u d' u' => OptimalSubvarieties.C.matrix_linear_eq_of_deg_lem_4 (by rw [mvpoly_poly_supp_mem_lem_66, mvpoly_poly_supp_mem_lem_66, mvpoly_poly_tot_deg_le_lem_192 hP u.1, mvpoly_poly_tot_deg_le_lem_192 hP u'.1]) (u.2.trans u'.2.symm))
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 (D.model.ne _ (ht p m).1)).nonempty
  choose! j hj using hj
  have e1 : ∀ q (u v : ℂ), eval (Sum.elim (u • D.θ (t q)) (v • ψ q)) (∑ d ∈ P.support with IsSuppAbsLePred 𝔲 (mapDomain Prod.fst d) = f,
      C (P.coeff d) * (∏ i, .X (.inl (j (mapDomain Prod.fst d) i))) * rename Sum.inr (monomial (mapDomain Prod.snd d) 1)) =
      u ^ e * v ^ n * mvpolyPolyDef_182 (co M (t q)) δ * ∑ d ∈ P.support with IsSuppAbsLePred 𝔲 (mapDomain Prod.fst d) = f,
        P.coeff d * mvpolyPolyDef_182 (submoduleDef_184 (co M (t q)) (ψ q)) d := fun q u v => by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d w => ?_
    have : ∏ i, D.θ (t q) (j (mapDomain Prod.fst d) i) = mvpolyPolyDef_182 (co M (t q)) (mapDomain Prod.fst d) * mvpolyPolyDef_182 (co M (t q)) δ := by
      rw [← OptimalSubvarieties.C.matrix_linear_eq_lem_2014, hj _ (Finset.mem_image_of_mem _ w), OptimalSubvarieties.C.abs_sum_prod_mem_lem_2]; rfl
    rw [map_mul, map_mul, eval_C, map_prod, eval_rename, supp_iff_lem_56, Sum.elim_comp_inr, OptimalSubvarieties.C.deg_abs_eq_lem_8, mvpoly_poly_supp_mem_lem_66,
      mvpoly_poly_tot_deg_le_lem_192 hP (Finset.mem_filter.1 w).1, polynomial_rings_eq_lem_2510]
    simp only [eval_X, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const, this]
    ring
  refine (mul_eq_zero.1 ((e1 p u v).symm.trans (h _ (mvpoly_poly_coeff_mem_lem_88 fun d _ => ((mvpoly_poly_eq_lem_490 (o d)).mul (mvpoly_poly_prod_iff_lem fun _ _ => mvpoly_poly_mem_lem_214 _ _)).mul
    (polynomial_rings_prop_of_mvpoly_poly_lem_910 (witt_subspace_prop_lem_50 K _) _)) fun q w u v _ _ => (e1 q u v).trans (mul_eq_zero_of_right _ (OptimalSubvarieties.C.mvpoly_poly_weighted_homog_eq_lem_6 _ _ _ (fun S => ?_) f supp_coeff_eq_lem_2))))).resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ u0) (pow_ne_zero _ v0)) (OptimalSubvarieties.C.supp_deg_iff_lem.2 n0))
  have m := (ht q (s w)).1
  obtain ⟨q', w', e1, e2⟩ := st q w _ ((OptimalSubvarieties.C.abs_exists_lem_138 a.l D.symm m).ge ⟨_, S.toAdd.2, rfl⟩)
  refine .trans ?_ ((prod_iff_lem_20 _ _).symm.trans (z q' w'))
  beta_reduce
  rw [e1, e2]
  exact Finset.sum_congr rfl fun d _ => by
    rw [polynomial_rings_eq_lem_2510, polynomial_rings_eq_lem_2510, OptimalSubvarieties.C.matrix_linear_eq_lem_7250 a.l a.b.hB1 m (OptimalSubvarieties.C.submodule_abs_eq_lem_4 D.symm S.toAdd.2), mul_assoc, mul_assoc (MatrixLinearNs2372.ex _), mul_comm (_ * _)]; rfl

theorem matrix_linear_prop_of_mvpoly_poly_lem_16 (x : CoreArithmeticStruct38) {D : PolynomialRingsNs280} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯} (b : D.Base M θ 𝒯) {δ : matrixLinearDef_768 D.n} (d : δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1) :
    ∃ G : κ → MvPolynomial κ ℂ, (∀ j, (G j).IsHomogeneous 1) ∧ ∀ y ∈ D.X, ConvexMeasureNs1122 (θ y) fun j => eval (θ (arithmeticAction δ y)) (G j) := by
  obtain ⟨k, -, matrixLinearDef_580⟩ := b.full
  choose G g1 g2 using fun j => (matrixLinearDef_580 1 _).1 (((CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_1398 x.cone x.norm_exists_lem_134 x.lv D).2.2 _ _ _ (AbelianHeightsNs16.polynomial_rings_eq_lem_90 x.lv (inv_mem d))).2.1 M
    ((matrixLinearDef_580 1 fun y => θ y j).2 ⟨.X j, isHomogeneous_X ℂ j, fun _ _ => (eval_X j).symm⟩))
  exact ⟨G, g1, fun y u => ⟨_, inv_ne_zero (pow_ne_zero (k * 1) (((AbelianHeightsNs16.abelian_heights_le_lem_14 x.lv x.cone x.matrix_linear_prop_lem_1014 D).2 _ le_rfl).mvpoly_poly_matrix_exists_lem_12 ⟨_, inv_mem d⟩
    (AbelianHeightsNs16.polynomial_rings_mem_lem_578 x.lv d u))), funext fun j => by rw [← g2 j _ (AbelianHeightsNs16.polynomial_rings_mem_lem_578 x.lv d u), CombinatoricsGraphNs1064.idealIdealDef, AbelianHeightsNs16.matrix_linear_eq_lem_4446]; exact div_eq_inv_mul _ _⟩⟩
theorem mono (a : CoreArithmeticStruct268) {𝒯} (b : OptimalSubvarieties.DetStruct g r M 𝒯) (D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) {γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r)} (h : OptimalSubvarieties.MatrixLinearNs1276 γ) :
    ∃ (c : Fin D.n → ℂ) (ι : Fin D.n → Fin D.n), ∀ T ∈ OptimalSubvarieties.absDef_574 g r, ConvexMeasureNs1122 (D.θ T) fun i => c i * D.θ (MatrixLinearNs2372.arithmeticAction γ.1 T) (ι i) := by
  obtain ⟨N, hN⟩ := OptimalSubvarieties.C.deg_abs_exists_lem D
  obtain ⟨e, e0, m⟩ := b.mono
  obtain ⟨π, ζ, h1, h2, h3⟩ := m γ h
  choose ι hι using D.perm (π none)
  refine ⟨fun i => (mvpolyPolyDef_182 ζ (D.α i))⁻¹, ι, fun T hT => ?_⟩
  obtain ⟨s, -, hs⟩ := h3 T hT
  refine ⟨s ^ N, pow_ne_zero _ fun z => supp_abs_ne_lem b (OptimalSubvarieties.polynomial_rings_mem_lem_578 a.G a.l h hT) (funext fun i => by
    simpa [z] using hs (i.1, (π i.1).symm i.2)), funext fun i => ?_⟩
  rw [inv_mul_eq_iff_eq_mul₀ (OptimalSubvarieties.C.supp_deg_iff_lem.2 fun k _ z => by simpa [z, e0.ne'] using h1 k)]
  change mvpolyPolyDef_182 _ _ = _ * (_ * mvpolyPolyDef_182 _ _)
  rw [hι, OptimalSubvarieties.C.matrix_linear_eq_lem_2352, ← hN i, ← OptimalSubvarieties.C.deg_abs_eq_lem_8, ← OptimalSubvarieties.C.deg_eq_lem_64]
  congr 1
  funext k
  rw [← h2 k.1]
  exact (hs k).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)

theorem polynomial_rings_eq_lem_5372 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) : IsWittSubspaceIffPred12 := fun g => OptimalSubvarieties.ConvexMeasureNs412.mono (a.b.val_fld_284 g) fun M _ ⟨c, 𝒮, hg⟩ r 𝔲 D _ B κ _ θ 𝒯 b => by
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
