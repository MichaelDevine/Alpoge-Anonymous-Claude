import Proofs.CoreArithmetic.MatrixLinearNs6MatrixExistsPred248
import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268
import Proofs.TensorLiouville.OptimalSubvarietiesPolynomialRingsMem

set_option autoImplicit false
noncomputable section
namespace MixedShimura.MatrixLinearNs6.Eq
open Matrix Complex PureShimura
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 IsMultiplicativeSpectrumPoint combinatoricsGraphDef_32 PolynomialRingsNs660)
open OptimalSubvarieties (absDef_574 linearRecurrenceDef core_arithmetic_le_lem toC subsetEqualIndicator MatrixLinearNs2262 MatrixLinearNs1734 matrix_linear_eq_lem_9940 core_arithmetic_eq_lem_17920)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {D : SchemesCurvesNs262 n} {ρ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ} {T : ArtinGaloisNs1088 (g + r)} {μ μ' : IsPolynomialRingsEqPred490 n ℂ}

theorem sum_eq_lem_798 (K : Type) [Field K] [CharZero K] (x : IsPolynomialRingsEqPred490 n ℚ) : artinGaloisDef_56 ρ K (fun i => (x i : K)) = (ρ x).map Rat.cast := by
  rw [show ρ x = ∑ i, x i • ρ (Pi.single i 1) from (congrArg ρ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul])]
  ext i j
  simp [artinGaloisDef_56, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem matrix_eq_lem_460 (A B : AbelianHeightsNs14 (g + r) ℚ) : toC (A * B) = toC A * toC B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem matrix_eq_lem_346 {p} {γ : CoreArithmeticNs1920 n ℤ} (h : MatrixLinearNs2008 ρ ℚ p (γ.map Int.cast)) (μ : IsPolynomialRingsEqPred490 n ℂ) :
    artinGaloisDef_56 ρ ℂ (γ.map Int.cast *ᵥ μ) * toC p = toC p * artinGaloisDef_56 ρ ℂ μ := by
  have q : ∀ x, artinGaloisDef_56 ρ ℚ x = ρ x := fun x => sum_eq_lem_798 ℚ x
  have k : ∀ x : IsPolynomialRingsEqPred490 n ℚ, artinGaloisDef_56 ρ ℂ (γ.map Int.cast *ᵥ fun i => (x i : ℂ)) * toC p = toC p * artinGaloisDef_56 ρ ℂ fun i => (x i : ℂ) := fun x => by
    rw [show (γ.map Int.cast *ᵥ fun i => (x i : ℂ)) = fun i => (((γ.map (Int.cast : ℤ → ℚ) *ᵥ x) i : ℚ) : ℂ) from
      funext fun i => by simp [mulVec, dotProduct], sum_eq_lem_798, sum_eq_lem_798]
    have := congrArg toC (h.2.2 x)
    rwa [q, q, matrix_eq_lem_460, matrix_eq_lem_460] at this
  rw [pi_eq_sum_univ' μ]
  simp only [mulVec_sum, map_sum, Matrix.sum_mul, Matrix.mul_sum, mulVec_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [show (Pi.single i 1 : IsPolynomialRingsEqPred490 n ℂ) = fun j => (((Pi.single i 1 : IsPolynomialRingsEqPred490 n ℚ) j : ℚ) : ℂ) from funext fun j => by
    simp only [Pi.single_apply]; split_ifs <;> simp]
  exact k _
theorem combinatorics_graph_iff_lem_90 {U : Set (IsPolynomialRingsEqPred490 n ℚ)} {𝔥 : MatrixLinearNs2372.Lie (g + r)} (h : (𝔥 : Set (AbelianHeightsNs14 (g + r) ℚ)) = ρ '' U) :
    core_arithmetic_le_lem 𝔥 = (OptimalSubvarieties.submoduleDef_192 ℂ U).map (artinGaloisDef_56 ρ ℂ) := by
  rw [OptimalSubvarieties.submoduleDef_192, Submodule.map_span, OptimalSubvarieties.core_arithmetic_le_lem, h, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun x _ => (sum_eq_lem_798 ℂ x).symm)
theorem core_arithmetic_le_lem_2850 : (2 * I : ℂ) ≠ 0 := by simp
variable (a : CoreArithmeticStruct268)
include a
theorem matrix_linear_prop_lem_1776 {β : IsMultiplicativeSpectrumPoint (g + r)} (i : OptimalSubvarieties.MatrixLinearNs1276 β) {γ : CoreArithmeticNs1920 n ℤ} (h : MatrixLinearNs2008 ρ ℚ (combinatoricsGraphDef_32 β.1) (γ.map Int.cast)) (u : ArtinGaloisNs1958 ρ T μ) :
    ArtinGaloisNs1958 ρ (MatrixLinearNs2372.arithmeticAction β.1 T) (γ.map Int.cast *ᵥ μ) := by
  have d : IsUnit (toC (combinatoricsGraphDef_32 β.1)).det := isUnit_det_of_right_inverse (B := toC (combinatoricsGraphDef_32 β⁻¹.1)) (by
    rw [← matrix_eq_lem_460, ← OptimalSubvarieties.matrix_eq_lem_772, mul_inv_cancel]; simp [toC, combinatoricsGraphDef_32])
  refine ⟨OptimalSubvarieties.polynomial_rings_mem_lem_578 a.G a.l i u.1, ?_⟩
  rw [(a.G.f.val_fld_4024 (g + r)).1, ((a.l.val_fld_5166 g r T u.1).2.2.2 _ ((a.l.val_fld_346 g r).2.2.1 β i).1).2.1, u.2, Matrix.mul_smul, Matrix.smul_mul,
    ← matrix_eq_lem_346 h, mul_nonsing_inv_cancel_right _ _ d]
theorem matrix_linear_exists_lem_204 (IsMatrixSumEqPred2 : ∀ S ∈ 𝔲, S.IsSymm) (hT : T ∈ absDef_574 g r) (sp : PolynomialRingsNs660 (OptimalSubvarieties.matrixMatrixDef_14 (MatrixLinearNs2372.artinGaloisDef_132 (OptimalSubvarieties.tau_2 T)))) {Y} (y : Y ∈ core_arithmetic_le_lem (subsetEqualIndicator g 𝔲)) :
    Y * OptimalSubvarieties.matrixLinearDef_1292 T - OptimalSubvarieties.matrixLinearDef_1292 T * Y = (2 * I) • Y ∧ ∃ T' ∈ absDef_574 g r, OptimalSubvarieties.matrixLinearDef_1292 T' = OptimalSubvarieties.matrixLinearDef_1292 T + Y := by
  obtain ⟨a1, -, a3, -⟩ := a.l.val_fld_388 g r
  have z : ∀ t (S S' : MatrixLinearNs1734 r ℂ), linearRecurrenceDef 0 0 (0 : MatrixLinearNs2262 g r ℂ) S + t • linearRecurrenceDef 0 0 (0 : MatrixLinearNs2262 g r ℂ) S' = linearRecurrenceDef 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using (a1 ℂ 0 0 t 0 0 0 0 S S').1
  have z0 : linearRecurrenceDef 0 0 (0 : MatrixLinearNs2262 g r ℂ) 0 = 0 := by simpa using z 1 0 0
  obtain ⟨S, mvpoly_poly_eq_lem_1986, rfl⟩ : ∃ S : MatrixLinearNs1734 r ℂ, S.IsSymm ∧ Y = linearRecurrenceDef 0 0 0 S := by
    induction y using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := (a3 𝔲 A).1 hA
      refine ⟨_, (IsMatrixSumEqPred2 S hS).map Rat.cast, Matrix.ext fun i j => ?_⟩
      obtain ⟨i | i | i, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j <;>
        simp [toC, linearRecurrenceDef, core_arithmetic_eq_lem_17920]
    | zero => exact ⟨0, isSymm_zero, z0.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨S, a, rfl⟩, S', b, rfl⟩ := And.intro hx hy
      exact ⟨_, a.add b, by simpa using z 1 S S'⟩
    | smul t x _ hx =>
      obtain ⟨S, a, rfl⟩ := hx
      exact ⟨_, a.smul t, by simpa [z0] using z t 0 S⟩
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -⟩ := (a.l.val_fld_1226 g r).2.1 (OptimalSubvarieties.tau_2 T) hT.2 (OptimalSubvarieties.polynomial_rings_eq_lem_2610 T) _ (((a.l.val_fld_1226 g r).1 T hT).2.1.add (mvpoly_poly_eq_lem_1986.smul (-I / 2)))
  have k := fun c a v S' => (a1 ℂ c 0 1 a 0 v 0 S' S).1
  simp only [one_smul, mul_zero, smul_zero, add_zero] at k
  refine ⟨?_, _, c1, ?_⟩
  · have := z (2 * I) 0 S
    rw [z0, zero_add, zero_add] at this
    rw [(a.l.val_fld_5166 g r T hT).2.2.1, (a1 ℂ 0 I 0 0 _ 0 _ S _).2.2.2.2 (by simp [PolynomialRingsNs660]) sp, this]
    simp only [OptimalSubvarieties.matrixLinearDef_962, Matrix.zero_mul, Matrix.mul_zero, mul_zero, sub_self, smul_zero, zero_smul, add_zero, sub_zero, zero_add, transpose_zero]
  · rw [(a.l.val_fld_5166 g r _ c1).2.2.1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, (a.l.val_fld_5166 g r T hT).2.2.1, k, smul_add, smul_smul,
      show 2 * I * (-I / 2) = 1 by linear_combination (-1 : ℂ) * I_sq, one_smul, add_sub_right_comm]

theorem mvpoly_poly_exists_lem_76 (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (pt : IsPolynomialRingsExistsPred100) : IsMvpolyPolyCardExistsPred32 := fun n g r 𝔲 D ρ T₀ μ₀ P h₀ M _ _ Γ _ im => by
  obtain ⟨inj, polynomial_rings_eq_lem_3886, matrix_linear_le_of_matrix_lem_2, -⟩ := complexAnalyticDef_134 n g r 𝔲 D ρ P ℂ
  have matrix_exists_lem_118 : ∀ 𝔥 : MatrixLinearNs2372.Lie (g + r), (∀ A ∈ 𝔥, OptimalSubvarieties.IsTensorLiouvilleExistsPred10 A) → ∀ U : MatrixLinearNs1520 n, (∀ x, x ∈ U ↔ ρ x ∈ 𝔥) → (𝔥 : Set (AbelianHeightsNs14 (g + r) ℚ)) = ρ '' U :=
    fun 𝔥 p U e => Set.ext fun A => ⟨fun m => let ⟨x, u⟩ := (P.IsMatrixLinearLePred72 A).1 (p A m); ⟨x, (e x).2 (u ▸ m), u⟩, fun ⟨x, u, v⟩ => v ▸ (e x).1 u⟩
  have u0 := matrix_exists_lem_118 _ (((a.l.val_fld_3830 g r).2.2 _ h₀.1).2.2.2.2.2 𝔲 P.u.1).2.1.2.1 _ P.u.2
  have IsSubmoduleAbsExistsPred82 := fun T μ (h : ArtinGaloisNs1958 ρ T μ) Y => matrix_linear_exists_lem_204 (Y := Y) a P.u.1 h.1 (by
    obtain ⟨c, b, v, S, u, -, e⟩ := (polynomial_rings_eq_lem_3886 _).1 ⟨_, (map_smul _ _ _).trans h.2.symm⟩
    rw [(a.l.val_fld_5166 g r T h.1).2.2.1] at e
    rwa [((((a.l.val_fld_388 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1).1 e).2.1])
  have st : ∀ T μ, ArtinGaloisNs1958 ρ T μ → ∀ s ∈ OptimalSubvarieties.submoduleDef_192 ℂ (D.u : Set (IsPolynomialRingsEqPred490 n ℚ)), ∀ γ : CoreArithmeticNs1920 n ℂ, (γ * (1 + ad D.L ℂ s)) *ᵥ μ = γ *ᵥ (μ + s) :=
    fun T μ h s m γ => by
      rw [← mulVec_mulVec, add_mulVec, one_mulVec, show ad D.L ℂ s *ᵥ μ = s from inj (smul_right_injective _ core_arithmetic_le_lem_2850 (by
        show (2 * I) • _ = (2 * I) • _
        rw [matrix_linear_le_of_matrix_lem_2, smul_sub, ← Matrix.mul_smul, ← Matrix.smul_mul, ← h.2]
        exact (IsSubmoduleAbsExistsPred82 T μ h _ ((combinatorics_graph_iff_lem_90 u0).ge ⟨s, m, rfl⟩)).1))]
  have e1 : ∀ T μ μ', ArtinGaloisNs1958 ρ T μ → (Eqv D Γ μ μ' ↔ ∃ T' ∈ MatrixLinearNs2372.abelian_heights_le_lem_94 (OptimalSubvarieties.artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲) T), ArtinGaloisNs1958 ρ T' μ') := fun T μ μ' h => by
    constructor
    · rintro ⟨γ, m, s, m', rfl⟩
      obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := im.1 γ m
      have y := Submodule.smul_mem _ (2 * I) ((combinatorics_graph_iff_lem_90 u0).ge ⟨s, m', rfl⟩)
      obtain ⟨T₁, t1, t2⟩ := (IsSubmoduleAbsExistsPred82 T μ h _ y).2
      rw [st T μ h s m']
      exact ⟨_, ⟨β, mvpoly_poly_eq_lem_1986, T₁, ⟨t1, by rwa [t2, add_sub_cancel_left]⟩, rfl⟩,
        matrix_linear_prop_lem_1776 a (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l mvpoly_poly_eq_lem_1986) polynomial_rings_eq_lem_4406 ⟨t1, by rw [t2, h.2, map_add, smul_add]⟩⟩
    · rintro ⟨_, ⟨β, m, T₁, w, rfl⟩, h'⟩
      obtain ⟨γ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := im.2 β m
      obtain ⟨s, m', e⟩ := (combinatorics_graph_iff_lem_90 u0).le (Submodule.smul_mem _ (2 * I)⁻¹ w.2)
      refine ⟨γ, mvpoly_poly_eq_lem_1986, s, m', ?_⟩
      rw [st T μ h s m']
      exact inj (smul_right_injective _ core_arithmetic_le_lem_2850 (h'.2.symm.trans (matrix_linear_prop_lem_1776 a (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l m) polynomial_rings_eq_lem_4406
        ⟨w.1, by rw [map_add, smul_add, ← h.2, e, smul_inv_smul₀ core_arithmetic_le_lem_2850, add_sub_cancel]⟩).2))
  have matrixLinearDef_510 : ∀ (𝔥 : MatrixLinearNs2372.Lie (g + r)) (U : MatrixLinearNs1520 n), (𝔥 : Set (AbelianHeightsNs14 (g + r) ℚ)) = ρ '' U → (∀ μ ∈ IsAbsExistsPred6 D μ₀ U, ∃ T, ArtinGaloisNs1958 ρ T μ ∧ OptimalSubvarieties.ConvexMeasureNs1540 𝔥 T) ∧
      ∀ T, OptimalSubvarieties.ConvexMeasureNs1540 𝔥 T → ∃ μ ∈ IsAbsExistsPred6 D μ₀ U, ArtinGaloisNs1958 ρ T μ := fun 𝔥 U e => ⟨fun μ m =>
    (((pt n g r 𝔲 D ρ T₀ μ₀ P h₀).2 μ).1 m.1).imp fun T h => ⟨h, h.1, fun A u => (P.IsMatrixLinearLePred72 A).2 ((e.le u).imp fun _ v => v.2),
      h.2 ▸ Submodule.smul_mem _ _ ((combinatorics_graph_iff_lem_90 e).ge ⟨μ, m.2, rfl⟩)⟩, fun T h => by
    obtain ⟨μ, m, v⟩ := (combinatorics_graph_iff_lem_90 e).le (Submodule.smul_mem _ (2 * I)⁻¹ h.2.2)
    have : ArtinGaloisNs1958 ρ T μ := ⟨h.1, by rw [v, smul_inv_smul₀ core_arithmetic_le_lem_2850]⟩
    exact ⟨μ, ⟨((pt n g r 𝔲 D ρ T₀ μ₀ P h₀).2 μ).2 ⟨T, this⟩, m⟩, this⟩⟩
  have e2 : ∀ (𝔥 : MatrixLinearNs2372.Lie (g + r)) (U : MatrixLinearNs1520 n), (𝔥 : Set (AbelianHeightsNs14 (g + r) ℚ)) = ρ '' U → ∀ T, OptimalSubvarieties.ConvexMeasureNs1540 𝔥 T → subsetEqualIndicator g 𝔲 ≤ 𝔥 →
      OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Γ) (IsAbsExistsPred6 D μ₀ U) = {μ | ∃ T' ∈ MatrixLinearNs2372.abelian_heights_le_lem_94 (OptimalSubvarieties.artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef 𝔥 T), ArtinGaloisNs1958 ρ T' μ} := fun 𝔥 U e T h u =>
    Set.ext fun μ' => ⟨fun ⟨μ, m, v⟩ => let ⟨T₁, t1, t2⟩ := (matrixLinearDef_510 𝔥 U e).1 μ m
      ((e1 T₁ μ μ' t1).1 v).imp fun _ w => ⟨OptimalSubvarieties.matrix_linear_subset_lem_24 _ ((OptimalSubvarieties.submodule_exists_lem_20 u _).trans (h.closed_eq_lem_28 t2).le) w.1, w.2⟩,
      fun ⟨T', ⟨β, m, T₁, w, v⟩, h'⟩ => let ⟨μ, t1, t2⟩ := (matrixLinearDef_510 𝔥 U e).2 T₁ (h.artin_galois_iff_lem_678.1 w)
        ⟨μ, t1, (e1 T₁ μ μ' t2).2 ⟨T', ⟨β, m, T₁, OptimalSubvarieties.matrix_linear_mem_lem_1500 _ w.1, v⟩, h'⟩⟩⟩
  refine ⟨e1, fun S' => ⟨?_, ?_⟩⟩
  · rintro ⟨U, s, u, ⟨μ, m⟩, rfl⟩
    obtain ⟨𝔥, e⟩ : ∃ 𝔥 : MatrixLinearNs2372.Lie (g + r), (𝔥 : Set (AbelianHeightsNs14 (g + r) ℚ)) = ρ '' U := ⟨⟨U.map ρ, by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨_, s x hx y hy, P.matrix_linear_le_of_matrix_lem_2 x y⟩⟩, rfl⟩
    obtain ⟨T, -, h⟩ := (matrixLinearDef_510 𝔥 U e).1 μ m
    have le : subsetEqualIndicator g 𝔲 ≤ 𝔥 := fun A v => e.ge (Set.image_mono u (u0.le v))
    exact ⟨𝔥, T, h, le, e2 𝔥 U e T h le⟩
  · rintro ⟨𝔥, T, h, u, rfl⟩
    have e := matrix_exists_lem_118 𝔥 h.2.1 (𝔥.toSubmodule.comap ρ) fun _ => Iff.rfl
    exact ⟨_, fun x m y m' => show ρ _ ∈ 𝔥 from P.matrix_linear_le_of_matrix_lem_2 x y ▸ 𝔥.lie_mem m m', fun x m => u ((P.u.2 x).1 m),
      ((matrixLinearDef_510 𝔥 _ e).2 T h).imp fun _ v => v.1, (e2 𝔥 _ e T h u).symm⟩

end MixedShimura.MatrixLinearNs6.Eq
