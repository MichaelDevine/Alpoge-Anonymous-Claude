import Proofs.MatrixLinear.LMatrixLinearEq
import Proofs.CoreArithmetic.MatrixLinearNs1610MatrixLinear962
import Proofs.MatrixLinear.MatrixLinearNs812NormExists136
import Proofs.MatrixLinear.ArtinGaloisNs1838Abs12

set_option autoImplicit false
noncomputable section
namespace MixedShimura.ConvexMeasureNs386
open Matrix PureShimura Filter Topology MixedShimura.L
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} (a : CoreArithmeticStruct268)
include a
section
open MatrixLinearNs2372 (ArtinGaloisNs1088 IsMultiplicativeSpectrumPoint CoreArithmeticNs3204 combinatoricsGraphDef_32 CombinatoricsGraphNs10)
open OptimalSubvarieties
variable {K : Set (ArtinGaloisNs1088 (g + r))} (s : K ⊆ absDef_574 g r) (k : IsCompact K)
include s k
theorem abs_exists_lem_60 (N : ℕ) : {𝔨 | MatrixLinearNs466 𝔨 N ∧ ∃ T ∈ K, ConvexMeasureNs1540 𝔨 T}.Finite := by
  obtain ⟨c, G, c0, hG⟩ := (a.G.f.val_fld_578 g).2.2.2.1 (tau_2 '' K) (Set.image_subset_iff.2 fun T m => (s m).2)
    (k.image (continuous_id.matrix_submatrix _ _))
  obtain ⟨𝒩, f, h⟩ := (a.l.val_fld_1900 g r).2.1 c N c0
  refine k.induction_on (p := fun K => {𝔨 | MatrixLinearNs466 𝔨 N ∧ ∃ T ∈ K, ConvexMeasureNs1540 𝔨 T}.Finite) (by simp)
    (fun _ _ u v => v.subset fun _ ⟨i, T, m, j⟩ => ⟨i, T, u m, j⟩)
    (fun _ _ u v => (u.union v).subset fun _ ⟨i, T, m, j⟩ => m.imp (fun m => ⟨i, T, m, j⟩) fun m => ⟨i, T, m, j⟩) fun T₀ m => ?_
  choose δ hδ prop_fld_1140 using fun γ => ArtinGaloisNs1838.sum_ne_zero_of_abs_lem a.G.f.val_fld_4024 a.l.val_fld_388 a.l.val_fld_346 a.l.val_fld_1226 γ (s m)
  refine ⟨_, (((G.eventually_all.2 fun γ _ => prop_fld_1140 γ).filter_mono (nhdsWithin_mono _ s)).and self_mem_nhdsWithin),
    (G.finite_toSet.biUnion fun γ _ => f.biUnion (t := fun 𝔫 => {𝔨 | CoreArithmeticNs3204 (combinatoricsGraphDef_32 (δ γ).1) 𝔨 𝔫}) fun 𝔫 _ => Set.Subsingleton.finite
      fun 𝔨 h h_step_hyp_25170 h' => LieSubalgebra.ext _ _ fun A => (h A).trans (h' A).symm).subset fun 𝔨 ⟨i, T, ⟨u, v⟩, j⟩ => ?_⟩
  obtain ⟨γ, g1, g2⟩ := hG _ ⟨T, v, rfl⟩
  obtain ⟨𝔫, e⟩ := matrix_linear_exists_lem_996 a.G (δ γ) 𝔨
  obtain ⟨t, -, t'⟩ := matrix_linear_dvd_lem_14 a.G a.l (hδ γ) e
  exact Set.mem_biUnion g1 (Set.mem_biUnion ((h 𝔫 _ (u γ g1 c g2) (t N i)).1 ((t' T j.1).2.1 j)) e)
theorem abs_exists_lem_34 {𝔩 : MatrixLinearNs2372.Lie (g + r)} {T : ArtinGaloisNs1088 (g + r)} (n : ArtinGaloisNs1668 𝔩 T) :
    {Z | (∃ γ, MatrixLinearNs1276 γ ∧ Z = MatrixLinearNs2372.arithmeticAction γ.1 '' submoduleAbsDef 𝔩 T) ∧ (Z ∩ K).Nonempty}.Finite := by
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -, polynomial_rings_eq_lem_3516⟩ := a.l.val_fld_366 g r g r
  obtain ⟨𝔭, p, q⟩ := (a.l.val_fld_3830 g r).2.1
  have m := (q T n.1).1.tensor_liouville_le_lem_206 a.l n
  have le : 𝔩 ≤ 𝔭 ⊓ 𝔩.normalizer := le_inf (fun A u => (p A).2 (n.2.1 A u)) 𝔩.le_normalizer
  obtain ⟨𝔥, h⟩ := polynomial_rings_eq_lem_3516 _ 𝔩 _ m.2.1 le inf_le_right le_rfl
  obtain ⟨N, z⟩ := (a.l.val_fld_1900 _ _).1 𝔥
  have h' : ∀ X ∈ submoduleAbsDef 𝔩 T, ConvexMeasureNs1540 𝔥 (zmodDef_96 T X) := fun X u => (h _).2 ⟨T, X, rfl, m, m.artin_galois_iff_lem_678.1 (submodule_exists_lem_20 le T u), u⟩
  refine ((abs_exists_lem_60 a (K := zmodDef_96 T '' K) (Set.image_subset_iff.2 fun X u => (mvpoly_poly_eq_lem_1986 T X).1.2 ⟨n.1, s u⟩) (k.image
    ((continuous_const.matrix_fromBlocks continuous_const continuous_const continuous_id).matrix_reindex _ _)) N).image
      fun 𝔪 => {X | ConvexMeasureNs1540 𝔪 (zmodDef_96 T X)}).subset ?_
  rintro _ ⟨⟨γ, u, rfl⟩, X, v, v'⟩
  obtain ⟨δ, d, -, d'⟩ := polynomial_rings_eq_lem_4406 1 γ (fun _ => one_mulVec _) u
  simp only [core_arithmetic_eq_lem_248] at d'
  obtain ⟨𝔪, e⟩ := matrix_linear_exists_lem_996 a.G δ 𝔥
  obtain ⟨t, -, t'⟩ := matrix_linear_dvd_lem_14 a.G a.l d e
  have w : ∀ X ∈ MatrixLinearNs2372.arithmeticAction γ.1 '' submoduleAbsDef 𝔩 T, ConvexMeasureNs1540 𝔪 (zmodDef_96 T X) := Set.forall_mem_image.2 fun X u =>
    d' T n.1 X u.1 ▸ (t' _ (h' X u).1).2.1 (h' X u)
  refine ⟨𝔪, ⟨t N z, _, ⟨X, v', rfl⟩, w X v⟩, Set.ext fun X => ⟨fun u => ?_, w X⟩⟩
  have i := h' T (matrix_linear_mem_lem_1500 𝔩 n.1)
  obtain ⟨Y, j, e⟩ := (t' _ i.1).2.2.1.ge (((t' _ i.1).2.1 i).artin_galois_iff_lem_678.2 u)
  obtain ⟨T₁, T₂, rfl, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := (h _).1 (i.artin_galois_iff_lem_678.1 j)
  rw [d' _ mvpolyPolyDef_950.1 _ core_arithmetic_eq_lem_9840.1] at e
  obtain ⟨rfl, -, -, rfl⟩ := fromBlocks_inj.1 ((reindex _ _).injective e)
  exact ⟨_, prop_fld_68, rfl⟩
end
open CoreArithmeticNs3622
theorem cont_eq_lem_84 (B : CoreArithmeticNs3622 g) : ContinuousOn B.IsMatrixLinearLePred (B.X r) := by
  obtain ⟨b, -, s⟩ := MatrixLinearNs806.MatrixLinearNs812.matrix_linear_exists_lem_520 B.sum_prod_eq_lem_184
  obtain ⟨l, hl⟩ := (MatrixLinearNs806.MatrixLinearNs812.core_arithmetic_le_lem_14 ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 s.toArtinGaloisFramesNs.lin_indep_inj_eq_lem_2)
  refine (MatrixLinearNs806.MatrixLinearNs1610.coreArithmeticDef_2656 ℝ B.e).continuous_of_finiteDimensional.comp_continuousOn (.prodMk (.congr
    (((2 : ℝ)⁻¹ • l).continuous_of_finiteDimensional.comp_continuousOn ((a.G.f.val_fld_574 g).2.2.1.comp (f := fun z : B.P r => OptimalSubvarieties.tau_2 z.1)
      (continuous_fst.matrix_submatrix _ _).continuousOn fun z m => m.1.2)) fun z m => ?_) continuousOn_snd)
  simp [s.artinGaloisDef_132 (OptimalSubvarieties.tau_2 z.1) m.1.2, ← LinearMap.comp_apply l, hl]

theorem core_arithmetic_eq_lem_11252 (y : CoreArithmeticStruct38) (t : IsComplexAnalyticExistsPred34) : IsCompactClosedAbsExistsPred := fun g r B M l x _ n K s k => by
  have c := (cont_eq_lem_84 a B).mono s
  refine ⟨((abs_exists_lem_34 a (K := Prod.fst '' K) (Set.image_subset_iff.2 fun z m => (s m).1) (k.image continuous_fst) n.1).image2
    (fun Z Z' => {z | z.1 ∈ Z ∧ B.IsMatrixLinearLePred z ∈ Z'}) ((y.compact_subset_lem _ _ _ n.2).1 _ (Set.image_subset_iff.2 fun z m => matrix_linear_mem_lem_328 (s m))
      (k.image_of_continuousOn c))).subset ?_, ?_⟩
  · rintro _ ⟨⟨γ, u, δ, v, rfl⟩, z, w, w'⟩
    replace u := OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u
    replace v := (((y.lv _ M).1 δ).1 v).1
    obtain ⟨η, e1, -, e2, -⟩ := (t g r B).1 γ u 1 (one_mem _)
    have i : ∀ (D : PolynomialRingsNs280) γ, γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1 ↔ PureShimura.IsMatrixLinearEqPred634 D.L D.y₀ γ := fun D γ => ((y.lv D 1).1 γ).trans (and_iff_left fun _ _ => one_dvd _)
    have matrix_linear_eq_lem_9940 := (i _ _).1 (mul_mem ((i _ _).2 ((MatrixLinearNs806.MatrixLinearNs1610.core_arithmetic_iff_lem_870 B.card_prod_le_lem_40 1 δ).2 ⟨(i _ _).1 (one_mem _), v⟩)) ((i _ _).2 e1))
    have o : ∀ {n} (u : IsPolynomialRingsEqPred490 n ℝ), arithmeticAction 1 u = u := fun u => (congrArg (· *ᵥ u) PureShimura.L.matrix_eq_lem_1670).trans (one_mulVec u)
    have mu : ∀ γ δ (u : IsPolynomialRingsEqPred490 B.E.n ℝ), arithmeticAction (γ * δ) u = arithmeticAction γ (arithmeticAction δ u) := fun γ δ u =>
      (congrArg (· *ᵥ u) (PureShimura.L.matrix_eq_lem_940 γ δ)).trans (mulVec_mulVec _ _ _).symm
    have matrix_linear_eq_lem_662 : ∀ z ∈ B.X r, B.IsMatrixLinearLePred (matrix_linear_eq_lem_120 γ δ z) = arithmeticAction (MatrixLinearNs806.MatrixLinearNs1610.mvpoly_poly_eq_lem_28 B.e 1 δ * η) (B.IsMatrixLinearLePred z) := fun z m => by
      rw [mu, ← (e2 z m).2]
      exact ((MatrixLinearNs806.MatrixLinearNs1610.core_arithmetic_iff_lem_100 1 δ _ _).trans (congrArg₂ _ (o _) (congrArg _ (o _)))).symm
    generalize MatrixLinearNs806.MatrixLinearNs1610.mvpoly_poly_eq_lem_28 B.e 1 δ * η = η at matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
    have j : ∀ z ∈ matrix_linear_eq_lem_120 γ δ '' submoduleAbsDef l x, z.1 ∈ MatrixLinearNs2372.arithmeticAction γ.1 '' OptimalSubvarieties.submoduleAbsDef l.1 x.1 ∧ B.IsMatrixLinearLePred z ∈ arithmeticAction η '' B.E.submoduleAbsDef l.2 (B.IsMatrixLinearLePred x) :=
      Set.forall_mem_image.2 fun z m => ⟨⟨_, m.1, rfl⟩, _, m.2, (matrix_linear_eq_lem_662 z (matrix_linear_mem_lem_1662 m.1.1 m.2.1)).symm⟩
    refine ⟨_, ⟨⟨γ, u, rfl⟩, _, (j z w).1, z, w', rfl⟩, _, ⟨⟨η, matrix_linear_eq_lem_9940, rfl⟩, _, (j z w).2, z, w', rfl⟩,
      Set.ext fun z => ⟨fun ⟨⟨T, p, e⟩, q, p', e'⟩ => ?_, j z⟩⟩
    obtain ⟨b, m, f⟩ := v.2.ge ((B.card_prod_le_lem_40.2.1 _ _).1 (e'.subst (motive := (· ∈ B.E.X)) (matrix_linear_eq_lem_9940.2.le ⟨q, p'.1, rfl⟩))).2
    obtain rfl : matrix_linear_eq_lem_120 γ δ (T, b) = z := Prod.ext e f
    replace e' := congrArg (arithmeticAction η⁻¹) (e'.trans (matrix_linear_eq_lem_662 _ ⟨p.1, m⟩))
    rw [← mu, ← mu, inv_mul_cancel, o, o] at e'
    exact ⟨_, ⟨p, e' ▸ p'⟩, rfl⟩
  · convert (isClosed_closure.preimage continuous_fst (t := closure (OptimalSubvarieties.submoduleAbsDef l.1 x.1))).inter
      ((c.sub (continuousOn_const (c := B.IsMatrixLinearLePred x))).preimage_isClosed_of_isClosed k.isClosed (matrixLinearDef_666 l.2).closed_of_finiteDimensional) using 1
    exact Set.ext fun z => ⟨fun u => ⟨subset_closure u.1.1, u.2, u.1.2.2⟩,
      fun u => ⟨⟨(a.l.val_fld_546 g r _ _ n.1).2.2.1 _ (s u.2.1).1 u.1, matrix_linear_mem_lem_328 (s u.2.1), u.2.2⟩, u.2.1⟩⟩
end MixedShimura.ConvexMeasureNs386
