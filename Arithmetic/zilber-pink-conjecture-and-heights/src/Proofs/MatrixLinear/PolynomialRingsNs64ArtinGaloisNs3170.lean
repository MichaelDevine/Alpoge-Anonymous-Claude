import Proofs.PolynomialRings.PolynomialRingsNs64CoreArithmeticEq
import Proofs.MatrixLinear.PureShimuraAbsLe2318

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.PolynomialRingsNs64
open PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622 MixedShimura.T MixedShimura.J MvPolynomial Filter Topology Metric Matrix
open MatrixLinearNs2372 (ConvexMeasureNs1122 ComplexAnalyticNs154)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open OptimalSubvarieties (MatrixLinearNs1276 co subsetEqualIndicator complexAnalyticDef_96)
open OptimalSubvarieties.N (matrix_linear_eq_lem_3008 mvpoly_poly_eq_lem_74 witt_subspace_mem_lem_272 artin_galois_subset_lem_16)
open OptimalSubvarieties.C (matrix_linear_eq_lem_12252)
open OptimalSubvarieties.MatrixLinearNs1036 (box IsSubmoduleAbsExistsPred36)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M b c e N : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ}

def ArtinGaloisNs3170 (b : ℕ) (p : B.P r) : Prop := ArtinGaloisNs298.IsAbsLePred72 p.1 ∧ PureShimuraBounds.ConvexMeasureNs1340 B.D b p.2
def matrixLinearDef_510 (l : B.L r) : Set (B.P r) := {z | ConvexMeasureNs1540 l z}
theorem matrix_linear_subset_lem_66 {l : B.L r} : matrixLinearDef_510 l ⊆ B.X r := fun _ h => MixedShimura.L.matrix_linear_mem_lem_1662 h.1.1 h.2.1

theorem matrix_linear_iff_of_submodule_lem_24 {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {y v} (o : D.ArtinGaloisNs1668 U y) (h : D.MatrixLinearNs80 U N v) :
    LinearMap.range (v.map (Int.cast : ℤ → ℚ)).mulVecLin = U := by
  have m : ∀ a, v.map (Int.cast : ℤ → ℚ) *ᵥ a ∈ U := WittSubspaceNs26.submodule_mem_lem_114 (W := U.comap (v.map (Int.cast : ℤ → ℚ)).mulVecLin)
    fun a => by rw [Submodule.mem_comap, mulVecLin_apply, ← WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974]; exact (h.2 a).1
  refine le_antisymm (by rintro _ ⟨a, rfl⟩; exact m a) fun a ha => ⟨(N : ℚ)⁻¹ • a, ?_⟩
  have z := WittSubspaceNs26.matrix_linear_eq_zero_lem_812 o (sub_mem (U.smul_mem (N : ℚ) ha) (m a)) fun w hw => by
    have := WittSubspaceNs26.submodule_mem_lem_114 (W := LinearMap.ker ((Matrix.toLinearMap₂' ℚ (matrix_linear_mem_lem_2370 D.L ℚ)).flip w ∘ₗ
      ((N : ℚ) • LinearMap.id - (v.map (Int.cast : ℤ → ℚ)).mulVecLin))) (fun a => by
        have := (h.2 a).2 w hw
        rw [WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974] at this
        exact (Matrix.toLinearMap₂'_apply' _ _ _).trans this) a
    exact (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans this
  rw [map_smul, mulVecLin_apply, ← sub_eq_zero.1 z, inv_smul_smul₀ (Nat.cast_ne_zero.2 h.1.ne')]

theorem abs_sum_le_of_matrix_det_lem (x : CoreArithmeticStruct38) (ms : IsSubmoduleAbsExistsPred36 g r e) {b' : ℕ} (matrix_linear_exists_lem_470 : ∀ y : B.P r, ArtinGaloisNs3170 b y → PureShimuraBounds.ConvexMeasureNs1340 B.E b' (B.IsMatrixLinearLePred y)) (artin_galois_le_lem_820 : PureShimuraBounds.MatrixLinearNs1524 B.E b' c) (N : ℕ) :
    ∃ 𝒩 : Finset (Set (B.P r)), 𝒩.card ≤ (N + 2) ^ ((2 + e) * ((g + r + (g + r)) * (g + r + (g + r)) * ((g + r + (g + r)) * (g + r + (g + r)))) +
      (2 * c + 2) * (B.E.n * B.E.n)) ∧ ∀ l y, ArtinGaloisNs3170 b y → ConvexMeasureNs1540 l y → MatrixLinearNs466 l N → matrixLinearDef_510 l ∈ 𝒩 := by
  classical
  refine ⟨(box (g + r) ((N + 2) ^ e) ×ˢ Fintype.piFinset fun _ : Fin B.E.n × Fin B.E.n => Finset.Icc (-((c * N ^ 2 : ℕ) : ℤ)) (c * N ^ 2 : ℕ)).image
    fun t => {z | z.1 ∈ OptimalSubvarieties.MatrixLinearNs1036.matrix_linear_prop_of_mvpoly_poly_lem_2 t.1 ∧ B.E.ConvexMeasureNs1540 (LinearMap.range ((of fun i j => t.2 (i, j)).map (Int.cast : ℤ → ℚ)).mulVecLin) (B.IsMatrixLinearLePred z)},
    Finset.card_image_le.trans ?_, fun l y q ad ⟨s, N', s1, s2⟩ => ?_⟩
  · rw [Finset.card_product, pow_add, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, pow_mul _ (2 * c + 2),
      Fintype.card_prod, Fintype.card_fin]
    refine Nat.mul_le_mul (ArtinGaloisNs298.S.core_arithmetic_prop_lem_852 _ _ _) (Nat.pow_le_pow_left ?_ _)
    have := ArtinGaloisNs298.S.tensorPower (2 * c) N 2
    have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (N.le_add_right 2) 2)
    rw [mul_assoc] at *
    omega
  obtain ⟨h, h1, h2⟩ := ms _ _ N q.1 ad.1 s
  have n := L.abelian_heights_eq_lem_404 ad.2
  obtain ⟨v, p⟩ := ((x.core_arithmetic_le_lem_6338 _ _ _ n).2.1 N').1 s2
  have dt : OptimalSubvarieties.N.matrix_linear_eq_lem_14106 (fun x => (h x.1 x.2.1 x.2.2 : ℂ)) = OptimalSubvarieties.core_arithmetic_le_lem l.1 := (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans h2.symm
  refine Finset.mem_image.2 ⟨(fun x => h x.1 x.2.1 x.2.2, fun x => v x.1 x.2), Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun x =>
    Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast h1 x.1 x.2.1 x.2.2)), Fintype.mem_piFinset.2 fun x => Finset.mem_Icc.2 (abs_le.1
      ((artin_galois_le_lem_820 _ _ _ _ (matrix_linear_exists_lem_470 y q) n p _ _).trans (by exact_mod_cast Nat.mul_le_mul_left c (Nat.pow_le_pow_left s1 2))))⟩,
    Set.ext fun z => and_congr ?_ (iff_of_eq (congrArg (B.E.ConvexMeasureNs1540 · (B.IsMatrixLinearLePred z)) (matrix_linear_iff_of_submodule_lem_24 n p)))⟩
  rw [OptimalSubvarieties.MatrixLinearNs1036.matrix_linear_prop_of_mvpoly_poly_lem_2, dt]
  exact ⟨fun u => ⟨u.1, ad.1.2.1, u.2⟩, fun u => ⟨u.1, u.2.2⟩⟩

def CoreArithmeticNs100 (Θ : B.P r → κ → ℂ) (b K : ℕ) : Prop := ∀ (l : B.L r) V (T : Finset (B.P r)), CoreArithmeticNs1418.PolynomialRingsNs2300 (B.X r) Θ Set.univ b V →
  (∀ p ∈ T, ArtinGaloisNs298.IsAbsLePred72 p.1 ∧ PureShimuraBounds.ConvexMeasureNs1340 B.D b p.2 ∧ ConvexMeasureNs1540 l p ∧ p ∈ V) → K < T.card →
    ∃ x : ℂ → B.P r, ArtinGaloisNs2220 x ∧ x 0 ∈ T ∧ ∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ ConvexMeasureNs1540 l (x t)
def matrix_norm_sum_eq_lem (D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) (θ : IsPolynomialRingsEqPred490 B.D.n ℝ → κ → ℂ) {w : ℕ} (c₀ : Fin D.n × κ) (j : Fin w → Fin D.n × κ) (s : Fin w → ℂ)
    (Z : OptimalSubvarieties.CoreArithmeticStepNs2 g r M 𝔲) (z : B.P r) : Prop := z.1 ∈ Z.CoreArithmeticNs16 ∩ Z.Z ∧ artin_galois_exists_lem_240 D.θ θ z c₀ ≠ 0 ∧ linear_recurrence_le_lem (artin_galois_exists_lem_240 D.θ θ) c₀ z ∘ j = s

variable (a : CoreArithmeticStruct268) (x₀ : CoreArithmeticStruct38) {c₁ : ℝ} {𝒯} (hg : OptimalSubvarieties.CoreArithmeticNs3170 g M c₁ 𝒯) {h_step_hyp_59978} (hb : B.D.Base M θ h_step_hyp_59978)
include a hb
theorem card_le_of_mvpoly_poly_lem_20 (x₀ : CoreArithmeticStruct38) (core_arithmetic_le_lem_1308 : IsAnalyticEventuallyPred) {K : ℕ} (cn : CoreArithmeticNs100 (artin_galois_exists_lem_240 (co (r := r) M) θ) b K) {W : B.P r → Prop} (h : PolynomialRingsNs2010 (B.X r) (artin_galois_exists_lem_240 (co M) θ) b W) (l : B.L r)
    (matrix_linear_le_lem_368 : {z ∈ matrixLinearDef_510 l | W z}.Countable) (T : Finset (B.P r)) (hT : ∀ p ∈ T, ArtinGaloisNs3170 b p ∧ ConvexMeasureNs1540 l p ∧ W p) : T.card ≤ K := by
  obtain ⟨P, ι, _, U, h1, h2, h3⟩ := h
  refine not_lt.1 fun k => ?_
  have m := fun p o => (h3 p (matrix_linear_subset_lem_66 (hT p o).2.1)).1 (hT p o).2.2
  obtain ⟨x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := cn l _ T h1.core_arithmetic_prop_lem_2 (fun p o => ⟨(hT p o).1.1, (hT p o).1.2, (hT p o).2.1, matrix_linear_subset_lem_66 (hT p o).2.1, (m p o).1⟩) k
  obtain ⟨y, core_arithmetic_le_lem_1694, -, y2, -⟩ := polynomial_rings_exists_lem_758 x₀ core_arithmetic_le_lem_1308 x1 (P := fun z => z ∈ matrixLinearDef_510 l ∧ W z) (by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos, eventually_all.2 fun k => (h2 k).ev
      (fun i => (OptimalSubvarieties.N.artin_galois_eq_lem_3802 a.b x1.1 M i.1).mul (polynomial_rings_eq_lem_5254 x1 hb i.2)) (matrix_linear_mem_lem_678 x1) ((m _ core_arithmetic_le_lem_5742).2 k)] with t t1 t2
    exact ⟨(core_arithmetic_le_lem_5916 t t1).2, (h3 _ (core_arithmetic_le_lem_5916 t t1).1.1).2 ⟨(core_arithmetic_le_lem_5916 t t1).1.2, t2⟩⟩)
  obtain ⟨t, t1, t2⟩ := core_arithmetic_le_lem_1694.2.2.2
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  exact t2 (polynomial_rings_eq_lem_1026 x₀ (matrix_linear_mem_lem_678 core_arithmetic_le_lem_1694 t t1) (matrix_linear_mem_lem_678 core_arithmetic_le_lem_1694 0 z0) (funext fun i => (matrix_linear_le_lem_368.image fun z => diff_deriv_eq_lem z i).isTotallyDisconnected _
    (Set.image_subset_iff.2 fun t w => ⟨_, y2 t w, rfl⟩) ((convex_ball _ _).isPreconnected.image _ (polynomial_rings_mem_lem_400 core_arithmetic_le_lem_1694 i).continuousOn)
    ⟨t, t1, rfl⟩ ⟨0, z0, rfl⟩))
include hg
theorem complex_analytic_prop_lem_50 {γ δ} (u : γ ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M) (v : δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 M) {z : B.P r} (m : z ∈ B.X r) (m' : matrix_linear_eq_lem_120 γ δ z ∈ B.X r) :
    ConvexMeasureNs1122 (artin_galois_exists_lem_240 (co M) θ z) (artin_galois_exists_lem_240 (co M) θ (matrix_linear_eq_lem_120 γ δ z)) :=
  polynomial_rings_mem_lem_270 ((((a.b.val_fld_5832 g r M _ _ hg).mem _).1 u).2 _ m.1) ((hb.sep _ m.2 _ m'.2).2 ⟨δ, v, rfl⟩)
section
variable {D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲} {w : ℕ} (c₀ : Fin D.n × κ) (j : Fin w → Fin D.n × κ) (s : Fin w → ℂ) {Z : OptimalSubvarieties.CoreArithmeticStepNs2 g r M 𝔲}
  (d1 : ∀ i, (D.α i).degree < b) (d2 : ∀ i, (Z.β' i).degree < b)
include d1 d2
theorem matrix_linear_ne_zero_lem_588 : PolynomialRingsNs2010 (B.X r) (artin_galois_exists_lem_240 (co M) θ) b (matrix_norm_sum_eq_lem D θ c₀ j s Z) := by
  have n : ∀ z ∈ B.X r, co M z.1 ≠ 0 ∧ θ z.2 ≠ 0 := fun z m => ⟨OptimalSubvarieties.C.supp_abs_ne_lem (a.b.val_fld_5832 g r M _ _ hg) m.1, hb.model.ne _ m.2⟩
  refine ⟨fun z => ∀ o, Sum.elim (fun i z => artin_galois_exists_lem_240 D.θ θ z (j i) = s i * artin_galois_exists_lem_240 D.θ θ z c₀)
      (fun i (z : B.P r) => OptimalSubvarieties.prod_eq_lem_2 Z.β (co M z.1) i = OptimalSubvarieties.prod_eq_lem_2 Z.β' (co M z.1) i) o z, _, inferInstance,
    Sum.elim (fun (_ : Unit) z => artin_galois_exists_lem_240 D.θ θ z c₀ = 0) (Sum.elim (fun i z => OptimalSubvarieties.prod_eq_lem_2 Z.β (co M z.1) i = 0)
      fun i z => OptimalSubvarieties.prod_eq_lem_2 Z.β' (co M z.1) i = 0), PolynomialRingsNs988.all ?_, ?_, fun z m => ?_⟩
  · rintro (i | i)
    · refine (polyDef_2 n (isHomogeneous_monomial 1 (D.hom (j i).1 c₀.1).1) ((isHomogeneous_monomial 1 rfl).C_mul (s i)) (d1 c₀.1)
        (j i).2 c₀.2).congr fun z _ => ?_
      rw [map_mul, eval_C, ← mvpoly_poly_eq_lem_74, ← mvpoly_poly_eq_lem_74, mul_assoc]; rfl
    · refine (polynomial_rings_eq_lem_2040 n (isHomogeneous_monomial 1 (Z.deg i)) (isHomogeneous_monomial 1 rfl) (d2 i)).congr fun z _ => ?_
      rw [← mvpoly_poly_eq_lem_74, ← mvpoly_poly_eq_lem_74]; rfl
  · rintro (i | i | i)
    · refine (polyDef_2 n (isHomogeneous_monomial 1 rfl) (isHomogeneous_zero _ _ _) (d1 c₀.1) c₀.2 c₀.2).congr fun z _ => ?_
      rw [map_zero, zero_mul, ← mvpoly_poly_eq_lem_74]; rfl
    · refine (polynomial_rings_eq_lem_2040 n (isHomogeneous_monomial 1 (Z.deg i)) (isHomogeneous_zero _ _ _) (d2 i)).congr fun z _ => ?_
      rw [map_zero, ← mvpoly_poly_eq_lem_74]; rfl
    · refine (polynomial_rings_eq_lem_2040 n (isHomogeneous_monomial 1 rfl) (isHomogeneous_zero _ _ _) (d2 i)).congr fun z _ => ?_
      rw [map_zero, ← mvpoly_poly_eq_lem_74]; rfl
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨⟨a1, a2⟩, a3, polynomial_rings_le_lem_1128⟩ => ⟨⟨fun i => (div_eq_iff a3).1 (congrFun polynomial_rings_le_lem_1128 i), congrFun a2.2⟩, fun _ => a3, fun i => (a1.2 i).1,
    fun i => (a1.2 i).2⟩, fun ⟨⟨a1, a2⟩, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ => ⟨⟨⟨m.1, fun i => ⟨polynomial_rings_le_lem_1128 i, polynomial_rings_le_lem_1056 i⟩⟩, m.1, funext a2⟩, a3 (),
      funext fun i => (div_eq_iff (a3 ())).2 (a1 i)⟩⟩
theorem matrix_linear_prop_of_abs_lem_14 {S : Set (B.P r)} (core_arithmetic_eq_lem_17984 : S ⊆ B.X r)
    (hc : (linear_recurrence_le_lem (artin_galois_exists_lem_240 D.θ θ) c₀ '' {τ ∈ S | artin_galois_exists_lem_240 D.θ θ τ c₀ ≠ 0 ∧ linear_recurrence_le_lem (artin_galois_exists_lem_240 D.θ θ) c₀ τ ∘ j = s}).Countable) :
    {z ∈ S | matrix_norm_sum_eq_lem D θ c₀ j s Z z}.Countable := by
  refine (hc.biUnion (t := fun x _ => {T ∈ B.X r | matrix_norm_sum_eq_lem D θ c₀ j s Z T ∧ linear_recurrence_le_lem (artin_galois_exists_lem_240 D.θ θ) c₀ T = x}) fun x _ => ?a).mono ?b
  case b => exact fun T h => Set.mem_iUnion₂.2 ⟨_, ⟨T, ⟨h.1, h.2.2⟩, rfl⟩, core_arithmetic_eq_lem_17984 h.1, h.2, rfl⟩
  rcases Set.eq_empty_or_nonempty {T ∈ B.X r | matrix_norm_sum_eq_lem D θ c₀ j s Z T ∧ linear_recurrence_le_lem (artin_galois_exists_lem_240 D.θ θ) c₀ T = x} with e | ⟨T₁, a0, a1, rfl⟩
  · rw [e]; exact Set.countable_empty
  have := mvpoly_poly_card_le_lem_4 (B := B) (r := r)
  refine ((Set.countable_univ (α := MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r) × matrixLinearDef_768 B.D.n)).image2 ((a.b.val_fld_2866 g r M _ _ hg 𝔲 D).2 Z T₁.1 a1.1.1).2.1
    fun γ T => matrix_linear_eq_lem_120 γ.1 γ.2 (T, T₁.2)).mono fun T ⟨a3, a2, e⟩ => ?_
  obtain ⟨p1, p2⟩ := MixedShimura.M.polynomial_rings_eq_lem_4870 (u := D.θ T₁.1) (u' := D.θ T.1) (v := θ T₁.2) (v' := θ T.2) ⟨artin_galois_exists_lem_240 D.θ θ T c₀ / artin_galois_exists_lem_240 D.θ θ T₁ c₀,
    div_ne_zero a2.2.1 a1.2.1, funext fun k => ((div_eq_iff a2.2.1).1 (congrFun e k)).trans (by
      simp only [linear_recurrence_le_lem, Pi.smul_apply, smul_eq_mul, artin_galois_exists_lem_240, submoduleDef_184]; ring)⟩ (Function.ne_iff.2 ⟨c₀, a2.2.1⟩)
  obtain ⟨γ, mvpoly_poly_eq_lem_1986, T', polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (D.sep _ a0.1 _ a3.1).1 p1
  obtain ⟨δ, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := (hb.sep _ a0.2 _ a3.2).1 p2
  obtain rfl : T = matrix_linear_eq_lem_120 γ δ (T', T₁.2) := Prod.ext polynomial_rings_eq_lem_3516 core_arithmetic_le_lem_4402
  exact ⟨(γ, δ), trivial, T', ⟨polynomial_rings_eq_lem_4406, (((matrix_linear_ne_zero_lem_588 a hg hb c₀ j s d1 d2).matrix_linear_eq_of_matrix_lem_4 (z := (T', T₁.2)) ⟨polynomial_rings_eq_lem_4406.1, a0.2⟩ a3
    (complex_analytic_prop_lem_50 a hg hb mvpoly_poly_eq_lem_1986 polynomial_rings_exists_lem_690 ⟨polynomial_rings_eq_lem_4406.1, a0.2⟩ a3)).2 a2).1.2⟩, rfl⟩
end

variable (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (h3 : 3 ∣ M) (red : ∀ z ∈ B.X r, ∃ γ, MatrixLinearNs1276 γ ∧ ∃ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, ArtinGaloisNs3170 b (matrix_linear_eq_lem_120 γ δ z))
  {G : Finset (MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r) × matrixLinearDef_768 B.D.n)} (hG : ∀ γ, MatrixLinearNs1276 γ → ∀ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ t ∈ G, MatrixLinearNs1276 t.1 ∧ t.2 ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3 ∧
    t.1⁻¹ * γ ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M ∧ t.2⁻¹ * δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 M) {𝒩 : Finset (Set (B.P r))} (h_mem_hyp_2676 : ∀ l y, ArtinGaloisNs3170 b y → ConvexMeasureNs1540 l y → MatrixLinearNs466 l N → matrixLinearDef_510 l ∈ 𝒩)
include x₀ poly_exists_lem_24 l1 red hG h_mem_hyp_2676
theorem norm_integral_eq_of_measurable_lem {S : Set (B.P r)} (h : CoreArithmeticNs2664 M S N) {q : B.P r} (hq : q ∈ S) : ∃ t ∈ G, ∃ l y, MatrixLinearNs1276 t.1 ∧ t.2 ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ matrixLinearDef_510 l ∈ 𝒩 ∧ ArtinGaloisNs3170 b y ∧
    ConvexMeasureNs1540 l y ∧ ConvexMeasureNs1122 (artin_galois_exists_lem_240 (co M) θ q) (artin_galois_exists_lem_240 (co M) θ (matrix_linear_eq_lem_120 t.1⁻¹ t.2⁻¹ y)) ∧ S = CoreArithmeticNs3622.abelian_heights_le_lem_94 M (matrix_linear_eq_lem_120 t.1⁻¹ t.2⁻¹ '' matrixLinearDef_510 l) := by
  have L := (l1 g r B).2
  have wd : ∀ l x, ConvexMeasureNs1540 l x → submoduleAbsDef l x = matrixLinearDef_510 l := fun l x h => Set.ext ((L l x).1 h).2
  have mm : ∀ {γ δ}, γ ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M → δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 M → ∀ p ∈ B.X r, matrix_linear_eq_lem_120 γ δ p ∈ B.X r := fun u v p h =>
    ⟨OptimalSubvarieties.polynomial_rings_mem_lem_578 a.G a.l (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u) h.1, AbelianHeightsNs16.polynomial_rings_mem_lem_578 x₀.lv v h.2⟩
  obtain ⟨l, x, a₀, z, rfl⟩ := h
  rw [wd l x a₀] at hq ⊢
  obtain ⟨ε, e1, ε', e2, x, ad, rfl⟩ := hq
  obtain ⟨γ, i, δ, d, coreArithmeticDef_224⟩ := red x (matrix_linear_subset_lem_66 ad)
  obtain ⟨_, -, -, -, t⟩ := (poly_exists_lem_24 g r B).1 γ i δ d
  obtain ⟨l', -, -, t1, t2⟩ := t l
  obtain ⟨-, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, -⟩ := t2 x ((L l x).1 ad).1
  rw [wd l x ad, wd l' _ (matrix_linear_le_lem_2088 ad)] at matrix_linear_lt_lem_352
  obtain ⟨t, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, h_lt_hyp_1872⟩ := hG γ i δ d
  refine ⟨t, u1, l', matrix_linear_eq_lem_120 γ δ x, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, h_mem_hyp_2676 _ _ coreArithmeticDef_224 (matrix_linear_le_lem_2088 ad) (t1 N z), coreArithmeticDef_224, matrix_linear_le_lem_2088 ad, ?_, ?_⟩
  · rw [← submodule_eq_lem_418 a i (OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l core_arithmetic_eq_lem_20322) _ _ (matrix_linear_subset_lem_66 ad)]
    exact matrix_linear_eq_lem_12252 (matrix_linear_eq_lem_3008 (complex_analytic_prop_lem_50 a hg hb e1 e2 (matrix_linear_subset_lem_66 ad) (mm e1 e2 _ (matrix_linear_subset_lem_66 ad)))) (complex_analytic_prop_lem_50 a hg hb u4 h_lt_hyp_1872 (matrix_linear_subset_lem_66 ad) (mm u4 h_lt_hyp_1872 _ (matrix_linear_subset_lem_66 ad)))
  · rw [← matrix_linear_lt_lem_352, Set.image_image, Set.image_congr fun y (h : y ∈ matrixLinearDef_510 l) => (submodule_eq_lem_418 a i (OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l core_arithmetic_eq_lem_20322) _ _ (matrix_linear_subset_lem_66 h)).symm]
    refine Set.Subset.antisymm ((matrix_linear_subset_lem_24 fun y hy => ?_).trans (matrix_linear_eq_lem_8302 a ?_)) ((matrix_linear_subset_lem_24 ?_).trans (matrix_linear_eq_lem_8302 a matrix_linear_subset_lem_66))
    · exact ⟨_, inv_mem u4, _, inv_mem h_lt_hyp_1872, _, ⟨y, hy, rfl⟩, (norm_exists_lem_180 a (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u4) _ (matrix_linear_subset_lem_66 hy)).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact mm u4 h_lt_hyp_1872 _ (matrix_linear_subset_lem_66 hy)
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, u4, _, h_lt_hyp_1872, y, hy, rfl⟩

theorem card_ncard_abs_le_lem_2 : {S : Set (B.P r) | PolynomialRingsNs272 M 𝔲 S ∧ CoreArithmeticNs2664 M S N}.ncard ≤ G.card * 𝒩.card := by
  classical
  rw [← Finset.card_product]
  refine le_trans (Set.ncard_le_ncard (fun S h => ?_) (Finset.finite_toSet _)) ((Set.ncard_coe_finset _).trans_le
    (Finset.card_image_le (f := fun x => CoreArithmeticNs3622.abelian_heights_le_lem_94 M (matrix_linear_eq_lem_120 x.1.1⁻¹ x.1.2⁻¹ '' x.2))))
  obtain ⟨l, T, ad, -, e⟩ := id h.2
  obtain ⟨t, a1, l, -, -, -, a2, -, -, -, a3⟩ := norm_integral_eq_of_measurable_lem a x₀ hg hb poly_exists_lem_24 l1 red hG h_mem_hyp_2676 h.2
    (e.ge (artin_galois_mem_lem_1248 (((((l1 g r B).2 l T).1 ad).2 T).2 ad)))
  exact Finset.mem_image.2 ⟨(t, matrixLinearDef_510 l), Finset.mem_product.2 ⟨a1, a2⟩, a3.symm⟩

theorem card_le_of_deg_abs_lem (core_arithmetic_le_lem_1308 : IsAnalyticEventuallyPred) {K w : ℕ} (cn : CoreArithmeticNs100 (artin_galois_exists_lem_240 (co (r := r) M) θ) b K) (D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) (d1 : ∀ i, (D.α i).degree < b) (d3 : 1 < b)
    {S : Set (B.P r)} (cl : MatrixLinearNs2372.F.Closed2 (B.X r) (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 D.θ θ)) S) (h : CoreArithmeticNs2664 M S N) (c₀ : Fin D.n × κ) (j : Fin w → Fin D.n × κ)
    (s : Fin w → ℂ) (hc : (linear_recurrence_le_lem (artin_galois_exists_lem_240 D.θ θ) c₀ '' {τ ∈ S | artin_galois_exists_lem_240 D.θ θ τ c₀ ≠ 0 ∧ linear_recurrence_le_lem (artin_galois_exists_lem_240 D.θ θ) c₀ τ ∘ j = s}).Countable)
    (Q : Finset (B.P r)) (h1 : ∀ p ∈ Q, p ∈ S ∧ artin_galois_exists_lem_240 D.θ θ p c₀ ≠ 0 ∧ linear_recurrence_le_lem (artin_galois_exists_lem_240 D.θ θ) c₀ p ∘ j = s)
    (h2 : ∀ p ∈ Q, ∀ q ∈ Q, ConvexMeasureNs1122 (artin_galois_exists_lem_240 D.θ θ p) (artin_galois_exists_lem_240 D.θ θ q) → p = q) :
    Q.card ≤ K * (Fintype.card (complexAnalyticDef_96 r → MatrixLinearNs2372.MatrixLinearNs1568 g M) * (G.card * 𝒩.card)) := by
  classical
  have coreArithmeticDef_2492 := a.b.val_fld_5832 g r M _ _ hg
  choose Z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 using OptimalSubvarieties.C.deg_ne_zero_lem (g := g) (M := M) D.symm
  have d2 : ∀ o i, ((Z o).β' i).degree < b := fun o i => (matrix_linear_mem_lem_1776 o i).trans_lt d3
  obtain ⟨n, hn⟩ := OptimalSubvarieties.C.deg_abs_exists_lem D
  have key : ∀ p : Q, ∃ o, ∃ t ∈ G, ∃ l y, MatrixLinearNs1276 t.1 ∧ t.2 ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ matrixLinearDef_510 l ∈ 𝒩 ∧ ArtinGaloisNs3170 b y ∧ ConvexMeasureNs1540 l y ∧
      S = CoreArithmeticNs3622.abelian_heights_le_lem_94 M (matrix_linear_eq_lem_120 t.1⁻¹ t.2⁻¹ '' matrixLinearDef_510 l) ∧ matrix_norm_sum_eq_lem D θ c₀ j s (Z o) (matrix_linear_eq_lem_120 t.1⁻¹ t.2⁻¹ y) ∧
        ConvexMeasureNs1122 (artin_galois_exists_lem_240 D.θ θ p) (artin_galois_exists_lem_240 D.θ θ (matrix_linear_eq_lem_120 t.1⁻¹ t.2⁻¹ y)) := fun ⟨p, hp⟩ => by
    obtain ⟨a1, a2, a3⟩ := h1 p hp
    have m := artin_galois_subset_lem_16 cl a1
    choose o ho using (coreArithmeticDef_2492.off p.1 m.1).2
    obtain ⟨polynomial_rings_eq_lem_3516, -, -, _, -, polynomial_rings_exists_lem_690⟩ := (a.b.val_fld_2866 g r M _ _ hg 𝔲 D).2 _ p.1 (matrix_linear_ne_zero_lem_38 o p.1 m.1 ho)
    obtain ⟨-, -, -, polynomial_rings_not_lem_24⟩ := ((a.l.val_fld_3830 g r).2.2 p.1 m.1).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ : ∃ q ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) p.1, q ∈ (Z o).Z :=
      ⟨_, polynomial_rings_not_lem_24.ge ⟨_, (polynomial_rings_exists_lem_690.self_of_nhdsWithin m.1).1, rfl⟩, (polynomial_rings_exists_lem_690.self_of_nhdsWithin m.1).2⟩
    have matrix_linear_eq_lem_11610 : ConvexMeasureNs1122 (artin_galois_exists_lem_240 D.θ θ p) (artin_galois_exists_lem_240 D.θ θ (q, p.2)) :=
      polynomial_rings_mem_lem_270 ((D.sep _ m.1 q witt_subspace_eq_lem_336.1).2 (OptimalSubvarieties.artin_galois_mem_lem_1248 _ witt_subspace_eq_lem_336)) ⟨1, one_ne_zero, (one_smul _ _).symm⟩
    obtain ⟨t, ht, l, y, i, d, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50, h_eventually_hyp_96⟩ := norm_integral_eq_of_measurable_lem a x₀ hg hb poly_exists_lem_24 l1 red hG h_mem_hyp_2676 h (witt_subspace_mem_lem_272 cl a1 (b := (q, p.2)) ⟨witt_subspace_eq_lem_336.1, m.2⟩ matrix_linear_eq_lem_11610)
    have m' : matrix_linear_eq_lem_120 t.1⁻¹ t.2⁻¹ y ∈ B.X r := artin_galois_subset_lem_16 cl (h_eventually_hyp_96.ge (artin_galois_mem_lem_1248 ⟨y, h_val_hyp_172, rfl⟩))
    obtain ⟨h_eq_hyp_5448, h_step_hyp_39538⟩ := MixedShimura.M.polynomial_rings_eq_lem_4870 IsWittSubspaceLtPred50 (polynomial_rings_ne_zero_lem_20 (OptimalSubvarieties.C.supp_abs_ne_lem coreArithmeticDef_2492 m'.1) (hb.model.ne _ m'.2))
    refine ⟨o, t, ht, l, y, i, d, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, h_eventually_hyp_96, ((matrix_linear_ne_zero_lem_588 a hg hb c₀ j s d1 (d2 o)).matrix_linear_eq_of_matrix_lem_4 (z := (q, p.2)) ⟨witt_subspace_eq_lem_336.1, m.2⟩ m' IsWittSubspaceLtPred50).1
      ⟨⟨polynomial_rings_eq_lem_3516 witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩, ?_⟩, matrix_linear_eq_lem_12252 matrix_linear_eq_lem_11610 (polynomial_rings_mem_lem_270 (OptimalSubvarieties.C.matrix_linear_prop_of_deg_lem hn h_eq_hyp_5448) h_step_hyp_39538)⟩
    obtain ⟨t, t0, e⟩ := matrix_linear_eq_lem_11610
    refine ⟨by rw [e]; exact mul_ne_zero t0 a2, Eq.trans (funext fun k => ?_) a3⟩
    simp only [Function.comp, linear_recurrence_le_lem, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ t0]
  choose o t linear_recurrence_eq_lem_486 l y linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372 core_arithmetic_le_of_matrix_zmod_lem core_arithmetic_eq_lem_21820 core_arithmetic_eq_lem_17608 core_arithmetic_eq_lem_2572 using key
  rw [← Fintype.card_coe Q, ← Finset.card_univ (α := Q), ← Finset.card_univ (α := complexAnalyticDef_96 r → MatrixLinearNs2372.MatrixLinearNs1568 g M), ← Finset.card_product,
    ← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun p => (o p, t p, matrixLinearDef_510 (l p))) (fun p _ => Finset.mem_product.2
    ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨linear_recurrence_eq_lem_486 p, linear_recurrence_eq_lem_844 p⟩⟩) K fun x _ => not_lt.1 fun hC => ?_
  obtain ⟨p₁, U, hC, hU⟩ : ∃ (p₁ : Q) (U : Finset Q), K < U.card ∧ ∀ p ∈ U, o p = o p₁ ∧ t p = t p₁ ∧ matrixLinearDef_510 (l p) = matrixLinearDef_510 (l p₁) := by
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hC)
    exact ⟨p₁, _, hC, fun p hp => by
      simpa only [Prod.mk.injEq] using (Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp₁).2.symm⟩
  have i := OptimalSubvarieties.matrix_linear_eq_lem_3084 a.l (linear_recurrence_eq_lem_500 p₁)
  have matrix_linear_le_lem_368 := (matrix_linear_prop_of_abs_lem_14 a hg hb c₀ j s d1 (d2 (o p₁)) (artin_galois_subset_lem_16 cl) hc).image (matrix_linear_eq_lem_120 (B := B) (t p₁).1⁻¹⁻¹ (t p₁).2⁻¹⁻¹)
  replace matrix_linear_le_lem_368 : {z ∈ matrixLinearDef_510 (l p₁) | matrix_norm_sum_eq_lem D θ c₀ j s (Z (o p₁)) (matrix_linear_eq_lem_120 (t p₁).1⁻¹ (t p₁).2⁻¹ z)}.Countable := by
    refine matrix_linear_le_lem_368.mono fun z u => ?_
    exact ⟨_, ⟨(core_arithmetic_eq_lem_21820 p₁).ge (artin_galois_mem_lem_1248 ⟨z, u.1, rfl⟩), u.2⟩, norm_exists_lem_180 a i _ (matrix_linear_subset_lem_66 u.1)⟩
  have := card_le_of_mvpoly_poly_lem_20 a hb x₀ core_arithmetic_le_lem_1308 cn ((matrix_linear_ne_zero_lem_588 a hg hb c₀ j s d1 (d2 (o p₁))).pull (mvpolyPolyDef_42 a x₀ hg.polynomial_rings_prop_lem_952.1 (dvd_trans ⟨2, rfl⟩ hg.polynomial_rings_prop_lem_952.2.1) hb i
    (inv_mem (linear_recurrence_eq_lem_320 p₁)))) (l p₁) matrix_linear_le_lem_368 (U.image y)
    (Finset.forall_mem_image.2 fun p hp => ⟨linear_recurrence_eq_lem_372 p, (hU p hp).2.2.le (core_arithmetic_le_of_matrix_zmod_lem p), by rw [← (hU p hp).1, ← (hU p hp).2.1]; exact core_arithmetic_eq_lem_17608 p⟩)
  rw [Finset.card_image_of_injOn fun p hp p' hp' e => Subtype.ext (h2 _ p.2 _ p'.2 (matrix_linear_eq_lem_12252 (core_arithmetic_eq_lem_2572 p) (by
    rw [e, (hU p hp).2.1, ← (hU p' hp').2.1]; exact matrix_linear_eq_lem_3008 (core_arithmetic_eq_lem_2572 p'))))] at this
  omega
end MixedShimuraBounds.PolynomialRingsNs64
