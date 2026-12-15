module
public import Proofs.PolynomialRings.CurveReductionPlaneModel
public import Proofs.MatrixLinear.CurveReductionSubmodulePrimeSpectrum
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs3080

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open NumberField IsDedekindDomain Module ArtinGaloisNs1868.V ArtinGaloisNs2170

structure WittSubspaceNs820 {F : Type} [Field F] [NumberField F] (K k L : Type) [Field K] [Field k] [Field L] [Algebra F L]
    [Algebra K L] [Algebra k L] (l : HeightOneSpectrum (𝓞 F)) : Type 1 where
  matrixLinearDef_232 : Type
  val_fld_3638 : Type
  [wittSubspaceDef_410 : Field matrixLinearDef_232]
  [val_fld_4116 : Field val_fld_3638]
  [algebra : Algebra matrixLinearDef_232 val_fld_3638]
  [isAlgClosed : IsAlgClosed matrixLinearDef_232]
  [fn : CoreArithmeticNs2252 matrixLinearDef_232 val_fld_3638]
  reduction : MatrixLinearNs112 k L matrixLinearDef_232 val_fld_3638
  liesOver : reduction.LiesOver2 l
  good : reduction.ArtinGaloisNs2934 K
  coord : K
  isPrimitive : reduction.ArtinGaloisNs92 (algebraMap K L coord)

attribute [instance] WittSubspaceNs820.wittSubspaceDef_410 WittSubspaceNs820.val_fld_4116 WittSubspaceNs820.algebra WittSubspaceNs820.isAlgClosed WittSubspaceNs820.fn

def WittSubspaceNs820.submodule_eq_lem_8 {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L] [Algebra F K]
    [Algebra F k] [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L] [IsScalarTower F k L]
    {l : HeightOneSpectrum (𝓞 F)} (r : WittSubspaceNs820 K k L l) (x : K) (n : ℕ) : Submodule (𝓞 F) K where
  carrier := {h | r.reduction.ArtinGaloisNs3080 F x r.coord n h}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' := fun h h' => ⟨add_mem h.1 h'.1, by rw [add_div, map_add]; exact add_mem h.2 h'.2⟩
  smul_mem' := fun a h hh => by
    rw [← algebraMap_smul F a]
    refine ⟨Submodule.smul_mem _ _ hh.1, ?_⟩
    rw [smul_div_assoc, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact mul_mem ((r.liesOver _).2 (l.valuation_le_one a)) hh.2

structure SchemesCurvesNs262 (g d : ℕ) : Type 1 where
  F : Type
  K : Type
  L : Type
  [val_fld_1700 : Field F]
  [numberField : NumberField F]
  [kappa3 : Field K]
  [val_fld_5136 : Field L]
  [val_fld_92 : Algebra F K]
  [val_fld_4286 : Algebra F L]
  [val_fld_360 : Algebra K L]
  [val_fld_6332 : Algebra (AlgebraicClosure F) L]
  [val_fld_6224 : IsScalarTower F K L]
  [val_fld_5426 : IsScalarTower F (AlgebraicClosure F) L]
  [isPushout : Algebra.IsPushout F K (AlgebraicClosure F) L]
  [fn : CoreArithmeticNs2252 (AlgebraicClosure F) L]
  finrank_eq : finrank ℚ F = d
  finrank_mem_lem_8 : genus (AlgebraicClosure F) L = g
  x : K
  transcendental : Transcendental F x
  S : Finset (HeightOneSpectrum (𝓞 F))
  place : ∀ l ∉ S, WittSubspaceNs820 K (AlgebraicClosure F) L l

attribute [instance] SchemesCurvesNs262.val_fld_1700 SchemesCurvesNs262.numberField SchemesCurvesNs262.kappa3 SchemesCurvesNs262.val_fld_5136 SchemesCurvesNs262.val_fld_92 SchemesCurvesNs262.val_fld_4286
  SchemesCurvesNs262.val_fld_360 SchemesCurvesNs262.val_fld_6332 SchemesCurvesNs262.val_fld_6224 SchemesCurvesNs262.val_fld_5426 SchemesCurvesNs262.isPushout SchemesCurvesNs262.fn

abbrev abelianHeightsDef_646 (g d : ℕ) : ℕ := (d + 1) * (7 * (g - 1))

namespace SchemesCurvesNs262

variable {g d : ℕ} (X : SchemesCurvesNs262 g d)

abbrev convex_measure_eq_lem_122 : Type := AlgebraicClosure X.F

abbrev SchemesCurvesStruct118 (n : ℕ) : Submodule X.F X.K := submoduleDef_2 X.F X.convex_measure_eq_lem_122 X.L X.x n

abbrev submodule_eq_lem_8 (l : HeightOneSpectrum (𝓞 X.F)) (hl : l ∉ X.S) (n : ℕ) : Submodule (𝓞 X.F) X.K :=
  (X.place l hl).submodule_eq_lem_8 X.x n

abbrev size : ℝ := conductorSize X.F X.S

def IsIdealLePred8 (c : ℕ) : Prop := ∀ l ∉ X.S, ∀ i : ℕ, 0 < i → i ≤ c → (i : 𝓞 X.F) ∉ l.asIdeal

structure CoreArithmeticNs10 (J : ℝ) (e : Fin (abelianHeightsDef_646 g d) → X.K) : Prop where
  span_eq : Submodule.span X.F (Set.range e) = X.SchemesCurvesStruct118 4
  val_fld_3600 : CombinatoricsGraphNs914 X.F (8 * g - 8) e J

structure CoreArithmeticNs26 (J : ℝ) (e : Fin (abelianHeightsDef_646 g d) → X.K) : Prop extends X.CoreArithmeticNs10 J e where
  prop_fld_2080 : ∀ l (hl : l ∉ X.S), submodulePrimeSpectrumDef l e = X.submodule_eq_lem_8 l hl 4

def CoreArithmeticNs76 (B : ℝ) : Prop :=
  ∃ (Λ Λ' : Submodule (𝓞 X.F) X.K) (N N' : InfinitePlace X.F → X.K → ℝ) (n' : ℕ)
    (f : Fin (7 * (g - 1)) → X.K) (lam : Fin (7 * (g - 1)) → ℝ) (f' : Fin n' → X.K) (h_step_hyp_60558 : Fin n' → ℝ),
    ArtinGaloisNs2306 (X.SchemesCurvesStruct118 4) Λ N (Real.exp B) f lam ∧
    ArtinGaloisNs2306 (X.SchemesCurvesStruct118 (4 * (8 * g - 8))) Λ' N' (Real.exp B) f' h_step_hyp_60558 ∧
    (∀ l (hl : l ∉ X.S), Λ ≤ X.submodule_eq_lem_8 l hl 4 ∧
      ∀ s ∈ X.submodule_eq_lem_8 l hl 4, ∃ a : 𝓞 X.F, a ∉ l.asIdeal ∧ a • s ∈ Λ) ∧
    (∀ s : Fin (8 * g - 8) → X.K, (∀ i, s i ∈ Λ) → ∏ i, s i ∈ Λ') ∧
    (∀ v, ∀ s ∈ X.SchemesCurvesStruct118 4, 0 ≤ N v s) ∧
    (∀ v (s : Fin (8 * g - 8) → X.K), (∀ i, s i ∈ X.SchemesCurvesStruct118 4) → N' v (∏ i, s i) ≤ Real.exp B * ∏ i, N v (s i)) ∧
    (∀ a, lam a ≤ Real.exp B) ∧ ∀ a, Real.exp (-B) ≤ h_step_hyp_60558 a

end SchemesCurvesNs262

def WittSubspaceNs10 : Prop :=
  ∀ g d : ℕ, 2 ≤ g → ∀ δ > (0 : ℝ), ∃ c : ℕ, ∃ ρ > (0 : ℝ), ∀ X : SchemesCurvesNs262 g d, X.IsIdealLePred8 c →
    ∀ (J : ℝ) (e : Fin (abelianHeightsDef_646 g d) → X.K), X.CoreArithmeticNs26 J e → X.size ≤ ρ * J → X.CoreArithmeticNs76 (δ * J)

end Arithmetic2.CurveReduction
