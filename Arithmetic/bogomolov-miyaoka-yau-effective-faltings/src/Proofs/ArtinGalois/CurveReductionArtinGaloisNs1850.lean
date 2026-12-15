module
public import Proofs.CoreArithmetic.CurveReductionCardProdNe
public import Proofs.WittSubspace.CurveReductionWittSubspaceNs614

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

@[ext] structure ArtinGaloisNs1850 (s : ArtinGaloisNs502) where
  infinite : Bool
  good : Bool
  lines : Set s.CoreArithmeticStruct60
  line : Fin (coreArithmeticDef_1262 s.σ.g 4) → s.CoreArithmeticStruct60
  polynomialRingsDef_1234 : Fin (coreArithmeticDef_1262 s.σ.g 4) → CoreArithmeticStruct444 s.σ.g → Fin s.coreArithmeticDef_822
  deriv_supp_norm_eq_zero_lem : Fin (coreArithmeticDef_1262 s.σ.g 4) → Fin (coreArithmeticDef_1262 s.σ.g 4) → CoreArithmeticStruct444 s.σ.g → Fin s.coreArithmeticDef_822
  index : Fin (coreArithmeticDef_1262 s.σ.g 4) → Fin (s.logSumDef_4 + 1)
  core_arithmetic_eq_lem_3954 : ∀ l, line l ∈ lines
  prop_fld_1144 : ∀ l c i, (deriv_supp_norm_eq_zero_lem l c i : ℕ) = polynomialRingsDef_1234 l i + if i = s.coreArithmeticDef_560 c then 1 else 0

namespace ArtinGaloisNs1850

variable {s : ArtinGaloisNs502}

instance : Finite (ArtinGaloisNs1850 s) :=
  Finite.of_injective (fun t : ArtinGaloisNs1850 s => (t.infinite, t.good, t.lines, t.line, t.polynomialRingsDef_1234, t.deriv_supp_norm_eq_zero_lem, t.index))
    fun t t' h => by
      simp only [Prod.mk.injEq] at h
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
      exact ArtinGaloisNs1850.ext h₁ h₂ h₃ h₄ h₅ h₆ h₇

def combinatoricsGraphDef_18 (t : ArtinGaloisNs1850 s) : ℕ := if t.infinite then 1 else 0

def tensorLiouvilleDef_6 {R : Type} [CommRing R] (t : ArtinGaloisNs1850 s) (A : ℕ) (tendsto_eq_lem_514 : CoreArithmeticStruct508 s.σ.g → R) (abs_eq_lem_636 : R) :
    CoreArithmeticStruct444 s.σ.g → R
  | .inl i => if t.infinite then (if i.1.1 = 4 then tendsto_eq_lem_514 i else abs_eq_lem_636 ^ A) else 1
  | .inr true => 1
  | .inr false => if t.good then 1 else 0

def combinatoricsGraphDef (Λ : Set (ArtinGaloisNs1850 s)) (A : ℕ) (pivot : Fin (coreArithmeticDef_1262 s.σ.g 4)) : CoreArithmeticNs3926 s Λ where
  lines f := f.1.lines
  ε f := f.1.combinatoricsGraphDef_18
  card_le_lem_534 f := by unfold combinatoricsGraphDef_18; split_ifs <;> simp
  A := A
  pivot := pivot
  line f := f.1.line
  core_arithmetic_eq_lem_3954 f := f.1.core_arithmetic_eq_lem_3954
  polynomialRingsDef_1234 f := f.1.polynomialRingsDef_1234
  deriv_supp_norm_eq_zero_lem f := f.1.deriv_supp_norm_eq_zero_lem
  prop_fld_1144 f := f.1.prop_fld_1144
  index f l := f.1.index l

end ArtinGaloisNs1850

namespace ArtinGaloisNs1470

variable {s : ArtinGaloisNs502} {d : ℕ} {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
  {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} (C : ArtinGaloisNs1470 la X e) (f : CoreArithmeticStruct508 s.σ.g → X.K) (t : ArtinGaloisNs1850 s)
  (sc : CoreArithmeticStruct444 s.σ.g → X.F)

def primeSpectrumMatrixCoeffDef : Matrix (Fin (coreArithmeticDef_1262 s.σ.g 4)) (Fin (coreArithmeticDef_1262 s.σ.g 4)) X.F := Matrix.of fun l a =>
  ((C.matrixDef_10 (t.line l)).artinGaloisDef_116 (∏ c, (sc c • C.artin_galois_prop_lem_426 f (t.line l) c) ^ (t.deriv_supp_norm_eq_zero_lem l a c : ℕ))).coeff (t.index l)

variable (z : X.F) (pivot : Fin (coreArithmeticDef_1262 s.σ.g 4))

structure ArtinGaloisNs290 (l : HeightOneSpectrum (𝓞 X.F)) : Prop where
  finite : t.infinite = false
  mem : ∀ η ∈ t.lines, ∀ c, sc c • C.artin_galois_prop_lem_426 f η c ∈ (C.matrixDef_10 η).valPrimeDef l
  inverse : ∃ N, N * C.primeSpectrumMatrixCoeffDef f t sc = 1 ∧ ∀ j, l.valuation X.F (z * sc (s.coreArithmeticDef_560 pivot) * N pivot j) ≤ 1

structure InfPlaceStruct (v : InfinitePlace X.F) (B : ℝ) : Prop where
  infinite : t.infinite = true
  norm_le : ∀ η ∈ t.lines, ∀ c, (C.matrixDef_10 η).matrixMatrixDef_2 v s.logSumDef_4 (sc c • C.artin_galois_prop_lem_426 f η c) ≤ (s.β.r + 2) ^ s.β.r
  inverse : ∃ N, N * C.primeSpectrumMatrixCoeffDef f t sc = 1 ∧ ∀ j, v (z * sc (s.coreArithmeticDef_560 pivot) * N pivot j) ≤ B

end ArtinGaloisNs1470

variable {hT : CoreArithmeticStruct80} {s : ArtinGaloisNs502} {d : ℕ} {Ω : Type}

structure ArtinGaloisNs2524 (V : ArtinGaloisNs388 hT s d Ω) (pivot : Fin (coreArithmeticDef_1262 s.σ.g 4)) (A : ℕ) (c δ : ℝ) (o : Ω) where
  q : ℕ
  U : ℕ
  t : CoreArithmeticStruct508 s.σ.g → (V.X o).F
  prime_spectrum_fld_2 : HeightOneSpectrum (𝓞 (V.X o).F) → ArtinGaloisNs1850 s
  inf_place_fld_4 : InfinitePlace (V.X o).F → ArtinGaloisNs1850 s
  q_pos : 0 < q
  val_fld_1548 : 0 < U
  convex_measure_ne_zero_lem_172 : ∀ i, t i ≠ 0
  log_eventually_lem_2 : Real.log q ≤ c * V.J o
  log_le_lem_702 : Real.log U ≤ c * V.J o
  prop_fld_1630 : ∀ i, ht (t i) ≤ c * V.J o
  log_le_fld_80 : δ * V.J o / 8 ≤ Real.log q
  matrix_linear_le_lem_1096 : ∀ (v : InfinitePlace (V.X o).F) a,
    v (t ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩ * (q : (V.X o).F)⁻¹ ^ 8) ≤ 2
  prop_fld_998 : ∀ l, (V.C o).ArtinGaloisNs290 (V.f o) (prime_spectrum_fld_2 l)
    ((prime_spectrum_fld_2 l).tensorLiouvilleDef_6 A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) U pivot l
  prop_fld_1232 : ∀ v, (V.C o).InfPlaceStruct (V.f o) (inf_place_fld_4 v)
    ((inf_place_fld_4 v).tensorLiouvilleDef_6 A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) (U * (q : (V.X o).F) ^ 8) pivot v
    (Real.exp (c * (V.X o).size))

namespace ArtinGaloisNs2524

variable {V : ArtinGaloisNs388 hT s d Ω} {pivot : Fin (coreArithmeticDef_1262 s.σ.g 4)} {A : ℕ} {c δ : ℝ} {o : Ω}
  (h : ArtinGaloisNs2524 V pivot A c δ o)

def IsConvexMeasureExistsPred58 : Set (ArtinGaloisNs1850 s) := Set.range h.prime_spectrum_fld_2 ∪ Set.range h.inf_place_fld_4

abbrev tensorLiouvilleDef_6 (t : ArtinGaloisNs1850 s) : CoreArithmeticStruct444 s.σ.g → (V.X o).F :=
  t.tensorLiouvilleDef_6 A (fun i => (h.t i)⁻¹) (h.q : (V.X o).F)⁻¹

structure ArtinGaloisNs138 {Λ : Set (ArtinGaloisNs1850 s)} (D : CoreArithmeticNs970 s Λ (V.X o).F) : Prop where
  prop_fld_1488 : D.base.prop_fld_1488 = (h.U : (V.X o).F)⁻¹
  abs_eq_lem_636 : D.base.abs_eq_lem_636 = (h.q : (V.X o).F)⁻¹
  table : ∀ f η, (D.classes.table f η).WittSubspaceNs614 ((V.C o).matrixDef_10 η)
    fun i => h.tensorLiouvilleDef_6 f.1 i • (V.C o).artin_galois_prop_lem_426 (V.f o) η i
  θ : ∀ f a, D.θ f a =
    if f.1.infinite then h.t ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩ * (h.q : (V.X o).F)⁻¹ ^ 8 else 1
  M : ∀ f N, N * (V.C o).primeSpectrumMatrixCoeffDef (V.f o) f.1 (h.tensorLiouvilleDef_6 f.1) = 1 → ∀ j, D.M f j =
    h.U * (h.q : (V.X o).F) ^ (8 * f.1.combinatoricsGraphDef_18) * h.tensorLiouvilleDef_6 f.1 (s.coreArithmeticDef_560 pivot) * N pivot j

end ArtinGaloisNs2524

end Arithmetic2.CurveReduction
