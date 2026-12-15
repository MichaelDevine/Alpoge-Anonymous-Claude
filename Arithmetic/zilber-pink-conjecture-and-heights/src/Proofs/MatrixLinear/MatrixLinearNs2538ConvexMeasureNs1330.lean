import Proofs.MatrixLinear.PureShimuraSubmoduleSubmodule14
import Proofs.MatrixLinear.AbelianHeightsNs16PolynomialRingsMem
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearNs1490

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2538
open Matrix Set PureShimura.AbelianHeightsNs16
open CoreArithmeticNs192.PolynomialRingsNs1144 (linear_recurrence_iff_lem_94 core_arithmetic_subset_lem_24 GeneralPosition)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 ArtinGaloisStruct628 IsAbsExistsPred300)

structure ConvexMeasureNs1330 : Prop where
  n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10
  linear_recurrence_eq_lem_486 : MatrixLinearNs2372.F.CoreArithmeticNs124
  linear_recurrence_eq_lem_500 : MatrixLinearNs2372.F.CoreArithmeticNs234
  tensorKronecker : MatrixLinearNs2372.F.ArtinGaloisStruct496
  linear_recurrence_eq_lem_320 : MatrixLinearNs2372.F.PolynomialRingsNs1298
  p2 : MatrixLinearNs2372.F.BinaryPolynomial
  core_arithmetic_ne_zero_lem_70 : MatrixLinearNs2372.F.MatrixLinearNs1854
  matrix_linear_le_lem_512 : MatrixLinearNs2372.F.CoreArithmeticNs1156
  matrix_linear_eq_lem_10522 : MatrixLinearNs2372.F.ArtinGaloisNs2836
  tr : MatrixLinearNs2372.F.ArtinGaloisNs3102
  artinGaloisDef_260 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448
  a2 : MatrixLinearNs2372.F.IsAbsExistsPred170
  lv : F.CanonicalHeights
  core_arithmetic_le_lem_6338 : F.MatrixLinearNs992
  val_fld_3436 : F.MatrixLinearNs2856
  val_fld_3346 : F.PolynomialRingsNs1912
  val_fld_5530 : F.ArtinGaloisNs2432
  complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336
  abs_subset_lem : F.IsAbsMemPred16
  t0 : F.IsAbsIffPred14
  ch : N.PolynomialRingsMapsNs
  poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2
  al : ArtinGaloisStruct436
  matrixDef_896 : MvpolyPolyCoeffStruct26
  re : IsArtinGaloisExistsPred504
  artin_galois_le_lem_820 : IsAbsExistsPred70
  spec : InjStruct50
  primeDef_258 : IsMatrixLinearLtPred70
  ho : IsAnalyticContNormExistsPred
  mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred14
  fr : IsMatrixLinearExistsPred404
  polynomial_rings_iff_lem_218 : MvpolyPolyCoeffStruct60
  sp : IsPolynomialRingsExistsPred454
  nu : CoreArithmeticNs938
  polynomial_rings_eq_lem_6206 : MatrixLinearNs806.IsMatrixLinearIffPred40
  matrix_linear_le_lem_2338 : MatrixLinearNs806.IsMatrixLinearExistsPred296
  prod_mem_of_submodule_lem_12 : MatrixLinearNs806.IsMvpolyPolyExistsPred266

section
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {PolynomialRingsNs272 : Set A → Prop} {V W S : Set A} (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (n : ArtinGaloisStruct628 X 𝓕)
theorem matrix_linear_le_lem_542 (s : PolynomialRingsNs272 S) (l : W ⊆ S) : MatrixLinearNs2372.F.defect X 𝓕 PolynomialRingsNs272 W ≤ MatrixLinearNs2372.F.dim X 𝓕 S - MatrixLinearNs2372.F.dim X 𝓕 W :=
  sub_le_sub_right (Int.ofNat_le.2 (Nat.sInf_le (Exists.intro S ⟨s, l, rfl⟩))) _
include n1 n
theorem matrix_linear_le_lem_2452 (l : W ⊆ V) : MatrixLinearNs2372.F.dim X 𝓕 W ≤ MatrixLinearNs2372.F.dim X 𝓕 V := (n1 _ _ _ n).2.2.2.1 _ _ l
theorem tot_deg_eq_of_mvpoly_poly_lem_16 (a : MatrixLinearNs2372.F.Subvariety X 𝓕 W) (b : MatrixLinearNs2372.F.Subvariety X 𝓕 V) (l : W ⊆ V) (d : MatrixLinearNs2372.F.dim X 𝓕 V ≤ MatrixLinearNs2372.F.dim X 𝓕 W) :
    W = V := by_contra fun z => d.not_gt (((n1 _ _ _ n).2.2.2.2 W a).2 V b (l.ssubset_of_ne z))
theorem abelian_heights_eq_zero_of_mvpoly_poly_lem_4 (h : IsLeast {S | PolynomialRingsNs272 S ∧ W ⊆ S} S) : MatrixLinearNs2372.F.defect X 𝓕 PolynomialRingsNs272 W = MatrixLinearNs2372.F.dim X 𝓕 S - MatrixLinearNs2372.F.dim X 𝓕 W :=
  congrArg (fun m : ℕ => (m : ℤ) - _) (IsLeast.csInf_eq ⟨⟨S, h.1.1, h.1.2, rfl⟩, fun _ ⟨_, a, b, e⟩ => e ▸ matrix_linear_le_lem_2452 n1 n (h.2 ⟨a, b⟩)⟩)
theorem matrix_linear_exists_lem_1428 (w : MatrixLinearNs2372.F.Subvariety X 𝓕 W) (l : W ⊆ V) :
    ∃ Y, MatrixLinearNs2372.F.Optimal X 𝓕 PolynomialRingsNs272 V Y ∧ W ⊆ Y ∧ MatrixLinearNs2372.F.defect X 𝓕 PolynomialRingsNs272 Y ≤ MatrixLinearNs2372.F.defect X 𝓕 PolynomialRingsNs272 W := by
  obtain ⟨Y, ⟨a, b, c, d⟩, e⟩ := Nat.sSup_mem (s := MatrixLinearNs2372.F.dim X 𝓕 '' {Y | MatrixLinearNs2372.F.Subvariety X 𝓕 Y ∧ Y ⊆ V ∧ W ⊆ Y ∧
    MatrixLinearNs2372.F.defect X 𝓕 PolynomialRingsNs272 Y ≤ MatrixLinearNs2372.F.defect X 𝓕 PolynomialRingsNs272 W}) ⟨_, W, ⟨w, l, subset_rfl, le_rfl⟩, rfl⟩
    ⟨_, forall_mem_image.2 fun Y y => matrix_linear_le_lem_2452 n1 n y.2.1⟩
  refine ⟨Y, ⟨a, b, fun Z z u v => d.trans_lt (not_le.1 fun t => ?_)⟩, c, d⟩
  exact (((n1 _ _ _ n).2.2.2.2 Y a).2 Z z u).not_ge (e ▸ le_csSup ⟨_, forall_mem_image.2 fun Y y => matrix_linear_le_lem_2452 n1 n y.2.1⟩
    ⟨Z, ⟨z, v, c.trans u.1, t⟩, rfl⟩)
theorem IsTensorLiouvilleLtPred (v : MatrixLinearNs2372.F.Subvariety X 𝓕 V) (f : {W | MatrixLinearNs2372.F.Optimal X 𝓕 PolynomialRingsNs272 V W}.Finite) : ∃ Z, MatrixLinearNs2372.F.Closed2 X 𝓕 Z ∧ ¬ V ⊆ Z ∧
    ∀ W, MatrixLinearNs2372.F.Subvariety X 𝓕 W → W ⊆ V → ¬ W ⊆ Z → MatrixLinearNs2372.F.defect X 𝓕 PolynomialRingsNs272 V ≤ MatrixLinearNs2372.F.defect X 𝓕 PolynomialRingsNs272 W := by
  obtain ⟨a, b⟩ := (n1 _ _ _ n).2.2.1 _ (f.inter_of_left {W | W ≠ V}) fun _ u => u.1.1.1
  refine ⟨_, a, fun u => ?_, fun W w l z => ?_⟩
  · obtain ⟨Y, y, u⟩ := b V v u
    exact y.2 (y.1.2.1.antisymm u)
  · obtain ⟨Y, y, c, d⟩ := matrix_linear_exists_lem_1428 n1 n (PolynomialRingsNs272 := PolynomialRingsNs272) w l
    exact (by_contra fun t => z (subset_sUnion_of_subset _ _ c ⟨y, t⟩) : Y = V) ▸ d
end

structure ConvexMeasureSitesNs (D : PolynomialRingsNs280) (Γ : Subgroup (matrixLinearDef_768 D.n)) (𝓕 : Set (IsPolynomialRingsEqPred490 D.n ℝ → ℂ)) : Prop where
  ar : SchemesCurvesGaloisNs D.L D.y₀ Γ
  g1 : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1
  e : Closed2 D.L D.y₀ Γ = MatrixLinearNs2372.F.Closed2 D.X 𝓕
  cl : ∀ W, MatrixLinearNs2372.F.Closed2 D.X 𝓕 W ↔ MatrixLinearNs2372.F.Closed2 D.X D.IsNormAbsExistsPred8 W ∧ abelian_heights_le_lem_94 Γ W = W
  n : ArtinGaloisStruct628 D.X 𝓕
  gen : GeneralPosition D.X 𝓕
  mvpoly_poly_le_of_submodule_lem : ∀ U y, D.ArtinGaloisNs1668 U y → MatrixLinearNs2372.F.Subvariety D.X 𝓕 (abelian_heights_le_lem_94 Γ (D.submoduleAbsDef U y)) ∧ MatrixLinearNs2372.F.dim D.X 𝓕 (abelian_heights_le_lem_94 Γ (D.submoduleAbsDef U y)) = D.finrankDef_12 U y

variable {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {𝓕 𝓕' : Set (IsPolynomialRingsEqPred490 D.n ℝ → ℂ)} {V W S : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {p : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n}
theorem ConvexMeasureSitesNs.congr (h : ConvexMeasureSitesNs D Γ 𝓕) (c : ∀ W, MatrixLinearNs2372.F.Closed2 D.X 𝓕' W ↔ MatrixLinearNs2372.F.Closed2 D.X D.IsNormAbsExistsPred8 W ∧ abelian_heights_le_lem_94 Γ W = W) : ConvexMeasureSitesNs D Γ 𝓕' := by
  have e : MatrixLinearNs2372.F.Closed2 D.X 𝓕 = MatrixLinearNs2372.F.Closed2 D.X 𝓕' := funext fun W => propext ((h.cl W).trans (c W).symm)
  obtain ⟨a, b, d, -, ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩, g, l⟩ := h
  unfold MatrixLinearNs2372.F.chains_2 MatrixLinearNs2372.F.Subvariety at polynomial_rings_le_lem_1608
  unfold GeneralPosition MatrixLinearNs2372.F.Subvariety at g
  unfold MatrixLinearNs2372.F.dim MatrixLinearNs2372.F.chains_2 MatrixLinearNs2372.F.Subvariety at l
  rw [e] at d n1 polynomial_rings_not_lem_24 convexMeasureDef_106 polynomial_rings_le_lem_1608 g l
  exact ⟨a, b, d, c, ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩, g, l⟩
theorem polynomial_rings_prop_lem_952 (v : ConvexMeasureNs1330) (ar : SchemesCurvesGaloisNs D.L D.y₀ Γ) : ConvexMeasureSitesNs D Γ (matrixMatrixDef_114 D Γ) := by
  obtain ⟨r, θ, 𝒯, B⟩ := v.poly_prop_of_coeff_lem_4 D 3 three_pos dvd_rfl
  obtain ⟨Λ, g1, core_arithmetic_le_lem_1308, le, core_arithmetic_eq_lem_11026, nm, c, c', n0, n, gen, sp, e⟩ := matrix_linear_eq_lem_7804 v.n1 v.tensorKronecker v.p2 v.lv v.matrixDef_896 v.primeDef_258 v.ho v.mvpolyPolyIdealDef_138 v.polynomial_rings_iff_lem_218 v.sp B ar
  refine ⟨ar, g1, e, (v.mvpolyPolyIdealDef_138 D Γ g1).2.1, ⟨(c'.cl _).2 ⟨n.empty, CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_subset_lem_26⟩, fun Y Z y z => (c'.cl _).2
    ⟨n.union _ _ ((c'.cl _).1 y).1 ((c'.cl _).1 z).1, by rw [CoreArithmeticNs192.PolynomialRingsNs1144.abs_eq_lem_250, ((c'.cl _).1 y).2, ((c'.cl _).1 z).2]⟩,
    fun 𝒞 a b => n.wf 𝒞 a fun Y y => ((c'.cl _).1 (b Y y)).1, ?_⟩, fun V w 𝒵 a b u => ?_, fun U y u => ?_⟩
  · rw [CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_eq_lem_6090 c'.cl v.n1 n c'.act c'.polynomial_rings_eq_lem_4466 (CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_subset_lem_18 c'.act subset_rfl)]
    exact n.bdd
  · obtain ⟨Y, y, rfl⟩ := CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_exists_lem_490 c'.cl v.n1 n c'.act c'.polynomial_rings_eq_lem_4466 w
    obtain ⟨Z, z, l⟩ := gen Y y 𝒵 a (fun Z z => ((c'.cl _).1 (b Z z)).1)
      ((CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_subset_lem_70 c'.act (core_arithmetic_subset_lem_24 y.1)).trans u)
    exact ⟨Z, z, (CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_subset_lem_8 l).trans ((c'.cl _).1 (b Z z)).2.le⟩
  · have a := c'.core_arithmetic_prop_lem_12 (sp U y u)
    have b := CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_eq_lem_4272 c'.cl v.n1 n c'.act c'.polynomial_rings_eq_lem_4466 (sp U y u)
    rw [← CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_eq_lem_4272 c.cl v.n1 n c.act c.polynomial_rings_eq_lem_4466 (sp U y u), matrix_linear_le_lem_1054, matrix_linear_le_lem_1054, matrix_linear_eq_lem_8302 le, matrix_linear_eq_lem_8302 core_arithmetic_eq_lem_11026,
      (v.al D 3 _ θ 𝒯 three_pos dvd_rfl B U y u).2] at b
    rw [matrix_linear_le_lem_1054, matrix_linear_eq_lem_8302 le] at a
    exact ⟨a, b⟩
theorem artin_galois_eq_lem_3910 (lv : F.CanonicalHeights) (f : IsNcardAbsEqZeroPred D 1 Γ) : SchemesCurvesGaloisNs D.L D.y₀ Γ := by
  have := f.2
  refine ⟨fun _ g => polynomial_rings_eq_lem_90 lv (f.1 g), _, finite_range fun a : D.core_arithmetic_eq_of_matrix_lem_476 1 ⧸ Γ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 1) => a.out.1, fun γ g => ?_⟩
  obtain ⟨ρ, e⟩ := QuotientGroup.mk_out_eq_mul (Γ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 1)) ⟨γ, matrix_linear_iff_lem_886 lv g⟩
  exact ⟨_, ⟨_, congrArg Subtype.val e⟩, by simpa using Γ.inv_mem ρ.2⟩
theorem norm_abs_le_lem_8 (v : ConvexMeasureNs1330) {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) : ConvexMeasureSitesNs D (D.core_arithmetic_eq_of_matrix_lem_476 3) (polynomial_rings_iff_lem_218 θ) :=
  (polynomial_rings_prop_lem_952 v (artin_galois_eq_lem_3910 v.lv ((v.primeDef_258 D).1 3 three_pos))).congr (v.matrixDef_896 D 3 _ θ 𝒯 three_pos dvd_rfl B)

instance : Countable (MatrixLinearNs1520 D.n) := Function.Surjective.countable
  (f := fun s : Finset (IsPolynomialRingsEqPred490 D.n ℚ) => Submodule.span ℚ (s : Set (IsPolynomialRingsEqPred490 D.n ℚ))) fun U => IsNoetherian.noetherian U
theorem matrix_linear_subset_lem_24 (l : W ⊆ V) : abelian_heights_le_lem_94 Γ W ⊆ abelian_heights_le_lem_94 Γ V := fun _ ⟨γ, g, x, u, e⟩ => ⟨γ, g, x, l u, e⟩
theorem polynomial_rings_eq_lem_3604 {γ} (g : γ ∈ Γ) (W : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : abelian_heights_le_lem_94 Γ (arithmeticAction γ '' W) = abelian_heights_le_lem_94 Γ W := Subset.antisymm
  (by rintro _ ⟨δ, d, _, ⟨x, u, rfl⟩, rfl⟩; exact ⟨_, mul_mem d g, x, u, (core_arithmetic_eq_lem_24950 _ _ x).symm⟩)
  (by rintro _ ⟨δ, d, x, u, rfl⟩; exact ⟨_, mul_mem d (inv_mem g), _, ⟨x, u, rfl⟩, by rw [core_arithmetic_eq_lem_24950, matrix_linear_eq_lem_4446]⟩)
theorem submodule_eq_zero_lem_6 {n : ℕ} : matrixLinearDef_666 (⊥ : MatrixLinearNs1520 n) = ⊥ := eq_bot_iff.2 (L.submodule_iff_lem_198.2 fun x u => by
  rw [(Submodule.mem_bot ℚ).1 u]; exact funext fun _ => Rat.cast_zero)
theorem submodule_eq_zero_lem_40 (u : p ∈ D.X) : D.ArtinGaloisNs1668 ⊥ p ∧ D.submoduleAbsDef ⊥ p = {p} ∧ D.finrankDef_12 ⊥ p = 0 :=
  ⟨⟨u, fun _ _ _ v => by rw [(Submodule.mem_bot ℚ).1 v, mulVec_zero]; rfl, fun x v => by
    rw [(Submodule.mem_bot ℝ).1 (submodule_eq_zero_lem_6.le (L.submodule_iff_lem_144 v)), mulVec_zero]; exact zero_mem _⟩,
  Set.ext fun x => ⟨fun a => sub_eq_zero.1 (submodule_eq_zero_lem_6.le a.2), fun a => by rw [show x = p from a]; exact ⟨u, by simp⟩⟩,
  by rw [PolynomialRingsNs280.finrankDef_12, submodule_eq_zero_lem_6, bot_inf_eq, finrank_bot]⟩
theorem finrank_submodule_le_lem_26 {U' : MatrixLinearNs1520 D.n} (l : U ≤ U') : D.finrankDef_12 U p ≤ D.finrankDef_12 U' p :=
  Nat.div_le_div_right (Submodule.finrank_mono (inf_le_inf_right _ (L.matrix_linear_iff_lem_238.2 l)))
theorem matrix_linear_le_lem_1848 (h : D.ConvexMeasureNs1540 U p) : D.submoduleDef_14 p ≤ U := sInf_le h.2
theorem polynomial_rings_eq_lem_6584 (h : D.ConvexMeasureNs1540 U p) : WittSubspaceNs904 D.L D.y₀ Γ (abelian_heights_le_lem_94 Γ (D.submoduleAbsDef U p)) :=
  ⟨U, h.2.1, ⟨p, h.1, h.2.2⟩, congrArg (abelian_heights_le_lem_94 Γ) (matrix_linear_exists_lem_634 h).2.symm⟩
theorem matrix_linear_mem_lem_198 : absDef_2 D.L D.y₀ Γ = fun U y => abelian_heights_le_lem_94 Γ (D.submoduleAbsDef U y) := funext fun _ => funext fun _ => Set.ext fun _ =>
  ⟨fun ⟨γ, g, x, a, b, e⟩ => ⟨γ, g, x, ⟨a, b⟩, e⟩, fun ⟨γ, g, x, a, e⟩ => ⟨γ, g, x, a.1, a.2, e⟩⟩

namespace ConvexMeasureSitesNs
variable (h : ConvexMeasureSitesNs D Γ 𝓕)
include h
theorem core_arithmetic_eq_lem_90 (w : MatrixLinearNs2372.F.Closed2 D.X 𝓕 W) {γ} (g : γ ∈ Γ) (u : p ∈ W) : arithmeticAction γ p ∈ W := artin_galois_eq_lem_3646.1 ((h.cl W).1 w).2 γ g p u
theorem matrix_linear_eq_zero_lem_1048 (w : MatrixLinearNs2372.F.Closed2 D.X 𝓕 W) (l : V ⊆ W) : abelian_heights_le_lem_94 Γ V ⊆ W := (matrix_linear_subset_lem_24 l).trans ((h.cl W).1 w).2.le
theorem IsConvexMeasureExistsPred2 (u : p ∈ D.X) : MatrixLinearNs2372.F.Subvariety D.X 𝓕 (abelian_heights_le_lem_94 Γ {p}) ∧ MatrixLinearNs2372.F.dim D.X 𝓕 (abelian_heights_le_lem_94 Γ {p}) = 0 := by
  have := h.mvpoly_poly_le_of_submodule_lem ⊥ p (submodule_eq_zero_lem_40 u).1
  rwa [(submodule_eq_zero_lem_40 u).2.1, (submodule_eq_zero_lem_40 u).2.2] at this
theorem opt (zp : ZilberPink) : MatrixLinearNs2372.F.IsAbsEqPred30 D.X 𝓕 (WittSubspaceNs904 D.L D.y₀ Γ) := by
  have := (zp D.n D.L D.y₀ Γ D.mem h.ar).2.1
  unfold Optimal defect dim chains_2 Subvariety at this
  rw [h.e] at this
  exact this
variable (v : ConvexMeasureNs1330)
include v
theorem matrix_linear_eq_lem_274 (s : WittSubspaceNs904 D.L D.y₀ Γ S) (u : p ∈ S) : ∃ U, D.ConvexMeasureNs1540 U p ∧ S = abelian_heights_le_lem_94 Γ (D.submoduleAbsDef U p) := by
  obtain ⟨U, a, -, rfl⟩ := s
  obtain ⟨γ, g, x, t, rfl⟩ := u
  obtain ⟨U', a', e⟩ := matrix_linear_exists_lem_714 v.lv (h.g1 g) a
  have b : D.ConvexMeasureNs1540 U' (arithmeticAction γ x) := let k := e.le ⟨x, t, rfl⟩; ⟨k.1, a', k.2⟩
  exact ⟨U', b, by rw [← (matrix_linear_exists_lem_634 b).2, ← e, polynomial_rings_eq_lem_3604 g]; rfl⟩
theorem submodule_lt_lem (u : p ∈ D.X) : IsLeast {S | WittSubspaceNs904 D.L D.y₀ Γ S ∧ p ∈ S} (abelian_heights_le_lem_94 Γ (D.submoduleAbsDef (D.submoduleDef_14 p) p)) :=
  ⟨⟨polynomial_rings_eq_lem_6584 (L.matrix_linear_eq_lem_13516 u), polynomial_rings_mem_lem_546 _ _ (matrix_linear_mem_lem_1500 (L.abelian_heights_eq_lem_404 (L.matrix_linear_eq_lem_13516 u)))⟩, fun _ s =>
    let ⟨_, a, e⟩ := h.matrix_linear_eq_lem_274 v s.1 s.2; e ▸ matrix_linear_subset_lem_24 fun _ t => ⟨t.1, L.matrix_linear_iff_lem_238.2 (matrix_linear_le_lem_1848 a) t.2⟩⟩
theorem snd : IsAbsExistsPred300 D.X 𝓕 (WittSubspaceNs904 D.L D.y₀ Γ) := CoreArithmeticNs192.PolynomialRingsNs1144.submodule_lt_lem h.gen
  ((countable_range fun U => abelian_heights_le_lem_94 Γ (IsAbsExistsPred6 D.L D.y₀ U)).mono fun _ h => h.imp fun _ e => e.2.2.symm)
  (fun _ s => let ⟨_, _, ⟨_, b⟩, e⟩ := id s; let ⟨U, a, e⟩ := h.matrix_linear_eq_lem_274 v s (e.ge (polynomial_rings_mem_lem_546 _ _ b)); e ▸ (h.mvpoly_poly_le_of_submodule_lem U _ (L.abelian_heights_eq_lem_404 a)).1)
  fun _ u => ⟨_, h.submodule_lt_lem v u⟩
theorem matrix_linear_le_lem_1994 (s : WittSubspaceNs904 D.L D.y₀ Γ S) (u : p ∈ S) : D.sd p ≤ MatrixLinearNs2372.F.dim D.X 𝓕 S := by
  obtain ⟨U, a, rfl⟩ := h.matrix_linear_eq_lem_274 v s u
  exact (finrank_submodule_le_lem_26 (matrix_linear_le_lem_1848 a)).trans (h.mvpoly_poly_le_of_submodule_lem U p (L.abelian_heights_eq_lem_404 a)).2.ge
theorem IsTensorLiouvilleLtPred (zp : ZilberPink) (w : MatrixLinearNs2372.F.Subvariety D.X 𝓕 V) : ∃ Z, MatrixLinearNs2372.F.Closed2 D.X 𝓕 Z ∧ ¬ V ⊆ Z ∧
    ∀ p ∈ V, p ∉ Z → MatrixLinearNs2372.F.defect D.X 𝓕 (WittSubspaceNs904 D.L D.y₀ Γ) V ≤ D.sd p := by
  obtain ⟨Z, a, b, c⟩ := MatrixLinearNs2538.IsTensorLiouvilleLtPred v.n1 h.n w (h.opt zp V w)
  refine ⟨Z, a, b, fun p u z => ?_⟩
  have x := core_arithmetic_subset_lem_24 w.1 u
  have k := h.mvpoly_poly_le_of_submodule_lem _ p (L.abelian_heights_eq_lem_404 (L.matrix_linear_eq_lem_13516 x))
  have := (c _ (h.IsConvexMeasureExistsPred2 x).1 (h.matrix_linear_eq_zero_lem_1048 w.1 (singleton_subset_iff.2 u)) fun t => z (t (polynomial_rings_mem_lem_546 _ _ rfl))).trans
    (matrix_linear_le_lem_542 (h.submodule_lt_lem v x).1.1 (h.matrix_linear_eq_zero_lem_1048 k.1.1 (singleton_subset_iff.2 (h.submodule_lt_lem v x).1.2)))
  rw [k.2, (h.IsConvexMeasureExistsPred2 x).2] at this
  simpa [PolynomialRingsNs280.sd] using this
end ConvexMeasureSitesNs

end PureShimura.MatrixLinearNs2538
