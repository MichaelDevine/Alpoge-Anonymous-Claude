import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq
import Proofs.ArtinGalois.ArtinGaloisNs3152SchemesCurvesEq
import Proofs.MatrixLinear.HeightDiffDerivSum
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticStruct224
import Proofs.MatrixLinear.ParshinCoreArithmeticNs2644

noncomputable section

namespace Arithmetic2.Parshin

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical

structure ArtinGaloisNs206 : Prop where
  polynomial_rings_mem_of_has_deriv_deriv_lem : LinearRecurrenceNs64
  val_fld_1726 : DegStruct10
  model : CoreArithmeticNs3288
  form : IsContMatrixAbsExistsPred2
  matrix_linear_dvd_of_ideal_prime_lem : SubmoduleStruct74
  val_fld_6612 : ArtinGaloisNs3152.ArtinGaloisStruct384
  tree : ArtinGaloisNs3152.IsArtinGaloisIffPred70
  conn : IsMvpolyPolyAbsNeZeroPred
  nodal : IsMatrixLinearExistsPred186
  schemes_curves_eq_lem_248 : IsMatrixLinearExistsPred14
  insert : CombinatoricsGraphNs342.IsArtinGaloisExistsPred14
  refined : CombinatoricsGraphNs342.CardStruct80
  family : CoreArithmeticStruct224
  combinatoricsGraphDef_454 : IsLinIndepSubmoduleExistsPred6
  pairing : MatrixLinearStruct8
  val_fld_194 : IsMatrixLinearEqZeroPred38
  val_fld_3892 : CoreArithmeticNs3874
  val_fld_3044 : IsMatrixLinearEqPred1982
  positivity : Positivity
  height : Height.IsMatrixLinearExistsPred100
  sign : Height.IsMatrixLinearLePred2
  loc : CoreArithmeticNs2030
  connect : ArtinGaloisNs3152.IsArtinGaloisEqPred
  approx : ArtinGaloisNs3152.ConvexMeasureNs14
  val_fld_4818 : ArtinGaloisNs3152.ArtinGaloisStruct266
  val_fld_3684 : ArtinGaloisNs3152.IsArtinGaloisIffPred66
  val_fld_1418 : ArtinGaloisNs3152.IsArtinGaloisNePred14
  val_fld_6114 : ArtinGaloisNs3152.IsArtinGaloisEqPred1668
  val_fld_2446 : ArtinGaloisNs3152.IsArtinGaloisIffPred86
  val_fld_790 : ArtinGaloisNs3152.IsInjExistsPred24
  val_fld_356 : ArtinGaloisNs3152.IsSubmoduleEqPred18
  val_fld_2976 : ArtinGaloisNs3152.ArtinGaloisStruct524
  matrix_linear_eq_lem_8932 : MatrixLinearNs2608.MatrixLinearNs758
  val_fld_3582 : MatrixLinearNs2608.IsLinIndepMemPred
  val_fld_562 : MatrixLinearNs2608.IsMatrixLinearNeZeroPred24
  val_fld_554 : Height.IsSumFrequentlyPred
  val_fld_1892 : Height.FinrankSubmoduleStruct6
  mvpolyPolyDef_784 : Height.IsMatrixLinearExistsPred602
  val_fld_4356 : MatrixLinearNs86.IsMatrixLinearIffPred34
  val_fld_5272 : MatrixLinearNs86.IsMatrixLePred12
  val_fld_278 : IsMatrixLinearExistsPred354
  val_fld_6152 : ArtinGaloisNs3152.IsSumEqPred12
  val_fld_880 : ArtinGaloisNs3152.ArtinGaloisStruct454

def WittSubspaceNs1120 (K : Type) [Field K] : Type := {S : Finset K // ∃ s ∈ S, s ≠ 0}

abbrev ArtinGaloisNs28 (K : Type) [Field K] : Type := WittSubspaceNs1120 K →₀ ℚ

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]

def IsSubmoduleIffPred {ι : Type} [Fintype ι] (s : ι → K) : ArtinGaloisNs28 K :=
  if h : ∃ a ∈ Finset.univ.image s, a ≠ 0 then Finsupp.single ⟨_, h⟩ 1 else 0

def GeneralPosition (D : ArtinGaloisNs28 K) (V : ValuationSubring K) (u : K) : Prop := ∃ (n : ℕ) (m : WittSubspaceNs1120 K →₀ ℤ), 0 < n ∧
  (∀ S, (m S : ℚ) = n * D S) ∧ V.valuation u ^ n = m.prod fun S k => S.1.sup V.valuation ^ k

variable (L Ω) in
def Over (V : ValuationSubring K) : Prop := ∀ c : L, IsAbelianHeightsLePred24 Ω c ∈ V

variable (L Ω) in
def EffectiveForm (D : ArtinGaloisNs28 K) : Prop := ∃ s : K, s ≠ 0 ∧ ∀ V, Over L Ω V → ∀ u, GeneralPosition D V u → s / u ∈ V

variable (K) in
def convex_measure_eq_lem_120 (t : Ω) : ArtinGaloisNs28 K := IsSubmoduleIffPred ![1, algebraMap Ω K t]

section CoreArithmeticNs2430

variable {ι : Type} [Fintype ι] (s : ι → F)

def low (P : Place Ω F) : ℤ := sInf {n | ∃ i, s i ≠ 0 ∧ P.nat_deg_exists_lem (s i) = n}

variable (Ω) in
def matrix_eq_of_mvpoly_poly_lem_14 : SchemesCurvesNs8 Ω F := .wittCoeffWittDef fun P => -low s P

def core_arithmetic_eq_lem_236 (P : Place Ω F) (b : Valuation Ω ℝ≥0) : ℝ≥0 := Finset.univ.sup fun i => b (P.val (s i / P.polynomial_rings_exists_lem_18 ^ low s P))

variable (L) in
def affineHeight (t : Ω) (P : Place Ω F) : ℝ := -integrable_integral_eq_of_tendsto_lem fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (core_arithmetic_eq_lem_236 s P b.1)

def IsAbsExistsPred84 (n : ℕ) (b : Valuation Ω ℝ≥0) (φ : F) : ℝ≥0 := sInf {r | ∃ c : Ω, c ≠ 0 ∧ b c = r ∧
  ∀ V : ValuationSubring F, (∀ a, b a ≤ 1 → algebraMap Ω F a ∈ V) → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n)}

end CoreArithmeticNs2430

variable (L) (t : Ω) (x : K) (B : ArtinGaloisNs28 K →ₗ[ℚ] ArtinGaloisNs28 K →ₗ[ℚ] ℝ)

structure IsMvpolyPolyFinrankExistsPred92 [Algebra F K] (y : F) {ι : Type} [Fintype ι] (s : ι → F) : Prop where
  fibre : finrank Ω⟮y⟯ F * B (convex_measure_eq_lem_120 K t) (IsSubmoduleIffPred (algebraMap F K ∘ s)) = (matrix_eq_of_mvpoly_poly_lem_14 Ω s).deg_ne_lem
  convexMeasureDef_638 : ∀ (κ : Type) [Fintype κ] (s' : κ → F), s' ≠ 0 → ∃ Z : Finset (ι → L), 0 ∉ Z ∧ ∀ l : ι → L,
    (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) → ∀ σ, σ = ∑ i, IsAbelianHeightsLePred24 Ω (l i) * s i → σ ≠ 0 ∧
      ConvexMeasureNs18 (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (IsAbsExistsPred84 s 1 b.1 σ)) ∧
      finrank Ω⟮y⟯ F * B (IsSubmoduleIffPred (algebraMap F K ∘ s')) (IsSubmoduleIffPred (algebraMap F K ∘ s)) =
        (core_arithmetic_eq_lem_300 Ω σ + matrix_eq_of_mvpoly_poly_lem_14 Ω s).sum (fun P k => k * affineHeight L s' t P) +
          submoduleDef_186 (fun b : ArtinGaloisDefsNs6 L t => IsAbsExistsPred84 s 1 b.1) σ * (matrix_eq_of_mvpoly_poly_lem_14 Ω s').deg_ne_lem
  prop_fld_1088 : ∀ a : ℝ, (∀ P, a ≤ affineHeight L s t P) → ∀ D, EffectiveForm L Ω D → a * B (convex_measure_eq_lem_120 K t) D ≤ B (IsSubmoduleIffPred (algebraMap F K ∘ s)) D
  volume : 0 < (matrix_eq_of_mvpoly_poly_lem_14 Ω s).deg_ne_lem → ∃ c : ℝ, ∀ n : ℕ, MatrixLinearLocalNs (fun b : ArtinGaloisDefsNs6 L t => IsAbsExistsPred84 s n b.1) (matrixDef_200 Ω (n • matrix_eq_of_mvpoly_poly_lem_14 Ω s)) ∧
    submoduleDef_78 (fun b : ArtinGaloisDefsNs6 L t => IsAbsExistsPred84 s n b.1) (matrixDef_200 Ω (n • matrix_eq_of_mvpoly_poly_lem_14 Ω s)) ≤
      n ^ 2 / 2 * (finrank Ω⟮y⟯ F * B (IsSubmoduleIffPred (algebraMap F K ∘ s)) (IsSubmoduleIffPred (algebraMap F K ∘ s))) + c * (n + 1)

structure ArtinGaloisStruct472 : Prop where
  symm : ∀ D D', B D D' = B D' D
  core_arithmetic_eq_lem_8186 : ∀ (S : WittSubspaceNs1120 K) D, EffectiveForm L Ω D → 0 ≤ B (Finsupp.single S 1) D
  polynomial_rings_mem_of_has_deriv_deriv_lem : ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K] [MatrixLinearNs232 Ω F] (y : F),
    algebraMap F K y = x → ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → IsMvpolyPolyFinrankExistsPred92 L t B y s

section Bundle

variable {W : Type} [AddCommGroup W] [Module K W] {ρ : ℕ} (G : Finset W) (e : Basis (Fin ρ) K W)

def polynomial_rings_ne_zero_of_matrix_abs_lem (V : ValuationSubring K) : Submodule V W := Submodule.span V (G : Set W)

def CombinatoricsGraphNs888 (V : ValuationSubring K) (i : Fin ρ) (u : K) : Prop :=
  ∃ w ∈ polynomial_rings_ne_zero_of_matrix_abs_lem G V, (∀ j, i < j → e.repr w j = 0) ∧ e.repr w i = u

variable (Ω)

def WittSubspaceWeightNs2 (M : Fin ρ → ArtinGaloisNs28 K) : Prop := ∀ V, Over L Ω V → ∀ i u, GeneralPosition (M i) V u → CombinatoricsGraphNs888 G e V i u

def CoreArithmeticNs908 (M : Fin ρ → ArtinGaloisNs28 K) : Prop :=
  WittSubspaceWeightNs2 L Ω G e M ∧ ∀ V, Over L Ω V → ∀ i u u', GeneralPosition (M i) V u → CombinatoricsGraphNs888 G e V i u' → u' / u ∈ V

variable {Ω}

def CoreArithmeticNs198 (D : ArtinGaloisNs28 K) : Prop := ∀ w : W, w ≠ 0 → ∀ m : ℕ, 0 < m → ∀ s : K, s ≠ 0 → ¬∀ V, Over L Ω V → ∃ c u : K,
  c ≠ 0 ∧ GeneralPosition D V u ∧ (u / c) • w ∈ polynomial_rings_ne_zero_of_matrix_abs_lem G V ∧ s * c ^ m ∈ V ∧ s * c ^ m * algebraMap Ω K t ∈ V ∧ s * c ^ m * x ∈ V

end Bundle

def IsArtinGaloisPropPred84 (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K], Ω → K → Prop) :
    Prop := ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (t : Ω) (x : K),
  CoreArithmeticValuesNs L t → CoreArithmeticValuesNs Ω x → p L Ω K t x

def IsArtinGaloisExistsPred288 : Prop := IsArtinGaloisPropPred84 fun L _ K _ _ _ _ _ t x => ∃ B : ArtinGaloisNs28 K →ₗ[ℚ] ArtinGaloisNs28 K →ₗ[ℚ] ℝ, ArtinGaloisStruct472 L t x B

def IsSubmoduleExistsPred50 : Prop := IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W] (ρ : ℕ)
  (G : Finset W) (e : Basis (Fin ρ) K W), Submodule.span K (G : Set W) = ⊤ → ∃ M, CoreArithmeticNs908 L Ω G e M

def IsSumLePred102 : Prop := IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ t x => ∀ B, ArtinGaloisStruct472 L t x B → ∀ (W : Type) [AddCommGroup W]
  [Module K W] (ρ : ℕ) (G : Finset W) (e e' : Basis (Fin ρ) K W) (M M' : Fin ρ → ArtinGaloisNs28 K) (D H : ArtinGaloisNs28 K),
  CoreArithmeticNs908 L Ω G e M → WittSubspaceWeightNs2 L Ω G e' M' → (∀ i, 0 ≤ B H (M' i - D)) → (∀ E, EffectiveForm L Ω E → 0 ≤ B H E) → 0 < B H H →
  CoreArithmeticNs198 L t x G D → 3 * (∑ i, B (M i - D) (M i - D)) * B H H ≤ B H (∑ i, (M i - D)) ^ 2

end Arithmetic2.Parshin
