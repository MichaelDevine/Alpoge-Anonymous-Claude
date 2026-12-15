module
public import Proofs.CoreArithmetic.CurveReductionMvpolyPolyNat
public import Proofs.WittSubspace.CurveReductionWittSubspaceNs614

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

def wittSubspaceDef_912 {F : Type} [Field F] (x u : F) (m n : ℕ) : F := x * u ^ m / u ^ n

def IsAbsNePred26 {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) (u : F) (a : ι → F) (m n : ι → ι → ℕ) : Prop :=
  ∀ i j, i ≠ j → w (wittSubspaceDef_912 (a j - a i) u (m i j) (n i j)) ≤ 1 ∧
    w (u / wittSubspaceDef_912 (a j - a i) u (m i j) (n i j)) ≤ 1

variable {s : ArtinGaloisNs502} {d : ℕ} {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
  {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} {ψ φ : Type}

open Classical in
def CoreArithmeticNs2900.tensorLiouvilleDef_6 (c : CoreArithmeticNs2900 s ψ φ) {R : Type} [CommRing R] (q abs_eq_lem_636 : R) (f : φ) : CoreArithmeticStruct444 s.σ.g → R
  | .inl i => if i = c.coreArithmeticDef_946 then q ^ (8 * (8 * s.σ.g - 8) * c.ε f) else abs_eq_lem_636 ^ (c.A * c.ε f)
  | .inr true => 1
  | .inr false => 0

def ArtinGaloisNs502.cardDef_106 (s : ArtinGaloisNs502) : ℝ :=
  IsCoeffNormSumLePred s.logSumDef_4 * 2 ^ (s.σ.coreArithmeticDef_362 * s.β.d) *
    (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.coreArithmeticDef_362 * s.β.d + Fintype.card (CoreArithmeticStruct444 s.σ.g) * s.coreArithmeticDef_822) + (s.β.r + 2)

namespace ArtinGaloisNs1470

variable (C : ArtinGaloisNs1470 la X e)

structure WittSubspaceNs784 (lam : CoreArithmeticStruct508 s.σ.g → ℝ) (B : ℝ) (R A U q : ℕ) : Prop where
  core_arithmetic_le_lem_5134 : 2 ≤ U
  prime_zmod_le_lem_6 : 2 ≤ q
  small : ∀ l ∈ X.S, FinitePlace.mk l (U : X.F) < 1 ∧ ∀ i j, i ≠ j →
    |Real.log (FinitePlace.mk l (C.a j - C.a i))| ≤ R * |Real.log (FinitePlace.mk l (U : X.F))|
  abs_le_lem_2164 : ∀ (v : InfinitePlace X.F) i j, i ≠ j → |Real.log (v (C.a j - C.a i))| ≤ R * Real.log U
  pow_le : (q : ℝ) ^ (8 * (8 * s.σ.g - 8)) ≤ Real.exp B
  exp_le_lem_62 : ∀ i, lam i ≤ (q : ℝ) ^ A
  wittSubspaceDef_534 : B / (32 * (8 * s.σ.g - 8 : ℕ)) ≤ Real.log q - 2 * Real.log U

structure ArtinGaloisNs3190 (c : CoreArithmeticNs2900 s ψ φ) (lam : CoreArithmeticStruct508 s.σ.g → ℝ) (B : ℝ) where
  U : ℕ
  q : ℕ
  prime_spectrum_fld : HeightOneSpectrum (𝓞 X.F) → ψ ⊕ φ
  inf_place_fld_6 : InfinitePlace X.F → φ
  core_arithmetic_le_lem_5134 : 2 ≤ U
  prime_zmod_le_lem_6 : 2 ≤ q
  pow_le : (q : ℝ) ^ (8 * (8 * s.σ.g - 8)) ≤ Real.exp B
  exp_le_lem_62 : ∀ i, lam i ≤ (q : ℝ) ^ c.A
  wittSubspaceDef_534 : B / (32 * (8 * s.σ.g - 8 : ℕ)) ≤ Real.log q - 2 * Real.log U
  exp_le_fld_18 : lam c.coreArithmeticDef_946 ≤ Real.exp (-B)
  good : ∀ l ∉ X.S, ∃ p, prime_spectrum_fld l = .inl p ∧ C.pair l = (c.first p, c.second p)
  used : ∀ p, ∃ l ∉ X.S, C.pair l = (c.first p, c.second p)
  schemes_curves_prop_lem_1272 : ∀ l ∈ X.S, ∃ f, prime_spectrum_fld l = .inr f ∧ c.ε f = 0 ∧ c.val_fld_848 f = C.infPlaceFinPlacePrimeSpectrumDef l ∧
    IsAbsNePred26 (FinitePlace.mk l).1 (U : X.F) C.a (c.raise f) (c.lower f)
  infinite : ∀ v, c.ε (inf_place_fld_6 v) = 1 ∧ c.val_fld_848 (inf_place_fld_6 v) = C.cardInfPlaceDef v ∧
    IsAbsNePred26 v.1 (U : X.F)⁻¹ C.a (c.raise (inf_place_fld_6 v)) (c.lower (inf_place_fld_6 v))

structure WittSubspaceNs (c : CoreArithmeticNs2900 s ψ φ) (f : CoreArithmeticStruct508 s.σ.g → X.K) (U q : ℕ) (t : CoreArithmeticNs2456 s ψ φ X.F) : Prop where
  schemes_curves_eq_lem_1610 : C.ArtinGaloisNs766 f t.base
  U_eq : t.base.U = U
  prop_fld_1044 : t.base.prop_fld_1488 = (U : X.F)⁻¹
  ideal_eq_lem_78 : t.base.q = q
  prop_fld_1574 : t.base.abs_eq_lem_636 = (q : X.F)⁻¹
  canonical : ∀ i η, (t.classes.table i η).WittSubspaceNs614 (C.matrixDef_10 η)
    fun j => c.tensorLiouvilleDef_6 (q : X.F) (q : X.F)⁻¹ i j • C.artin_galois_prop_lem_426 f η j
  core_arithmetic_eq_lem_1154 : ∀ i j k, t.part i j k = wittSubspaceDef_912 (C.a k - C.a j) (t.small c i) (c.raise i j k) (c.lower i j k)
  prop_fld_1514 : ∀ i j k, t.prop_fld_1516 i j k = t.small c i / t.part i j k
  pair : ∀ p, ∀ l ∉ X.S, C.pair l = (c.first p, c.second p) → ∀ z ∈ t.core_arithmetic_le_lem_12 c (.inl p), FinitePlace.mk l z ≤ 1

end ArtinGaloisNs1470

end Arithmetic2.CurveReduction
