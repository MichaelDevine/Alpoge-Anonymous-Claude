import Proofs.SchemesCurves.VPolynomialRingsEq
import Proofs.ArtinGalois.VSubmodule132
import Proofs.ArtinGalois.VCoeffLe152
import Proofs.ArtinGalois.VArtinGaloisIffPart2

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L]

def gen (R : Subring K) (s : Set L) : Subring L := Subring.closure (algebraMap K L '' R ∪ s)

instance (R : Subring K) (s : Set L) : Algebra R (gen R s) := (((algebraMap K L).comp R.subtype).codRestrict (gen R s)
  fun a => Subring.subset_closure (.inl ⟨a, a.2, rfl⟩)).toAlgebra

def convexMeasureDef_748 {R : Subring K} {s t : Set L} (h : gen R s ≤ gen R t) : gen R s →ₐ[R] gen R t :=
  { Subring.inclusion h with commutes' := fun _ => rfl }

def tendsto_eq_lem_112 (R : Subring K) (φ : L) : Subring L := (integralClosure (gen R {φ}) L).toSubring

def IsMatrixLinearNeZeroPred60 (C : Subring L) (x : L) : Prop := x ≠ 0 ∧ x ∈ C ∧ x⁻¹ ∈ C

def WittSubspaceWeightNs2 (W : ValuationSubring K) (U : ValuationSubring L) : Prop := ∀ a, algebraMap K L a ∈ U ↔ a ∈ W

variable (K) in
def ConvexMeasureNs1152 (U : ValuationSubring L) (x : L) : Prop := x ∈ U ∧ ∀ a : K, 1 ≤ U.valuation (x - algebraMap K L a)

def IsAbsExistsPred14 (S : Set L) : ValuationSubring L := if h : ∃ U : ValuationSubring L, (U : Set L) = S then h.choose else ⊤

variable (W : ValuationSubring K)

variable (L) in
@[ext] structure Comp2 : Type where
  V : ValuationSubring L
  above : WittSubspaceWeightNs2 W V
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ∃ x, ConvexMeasureNs1152 K V x

namespace Comp2
variable {W} (V : Comp2 L W)

abbrev PolynomialRingsStruct14 : Type := ResidueField V.V

def IsTensorLiouvilleEqPred10 : W →+* V.V := ((algebraMap K L).comp W.subtype).codRestrict V.V fun a => (V.above a).2 a.2

instance : IsLocalHom V.IsTensorLiouvilleEqPred10 := ⟨fun a h => by
  obtain ⟨u, hu⟩ := h.exists_right_inv
  have e : algebraMap K L a * u = 1 := congrArg Subtype.val hu
  have a0 : (a : K) ≠ 0 := fun z => by simp [z] at e
  have : algebraMap K L (a : K)⁻¹ ∈ V.V := by rw [map_inv₀, ← eq_inv_of_mul_eq_one_right e]; exact u.2
  exact .of_mul_eq_one ⟨_, (V.above _).1 this⟩ (Subtype.ext (mul_inv_cancel₀ a0))⟩

instance : Algebra (ResidueField W) V.PolynomialRingsStruct14 := (ResidueField.map V.IsTensorLiouvilleEqPred10).toAlgebra

def zmodZmodDef (x : L) : V.PolynomialRingsStruct14 := if h : x ∈ V.V then residue V.V ⟨x, h⟩ else 0

def g : ℤ := genus (ResidueField W) V.PolynomialRingsStruct14

end Comp2

variable (L) in
abbrev MatrixLinearNs118 : Type := Σ V : Comp2 L W, CoreArithmeticNs226 (ResidueField W) V.PolynomialRingsStruct14

def tot_deg_sum_prod_exists_lem (f : L) : Set (Comp2 L W) := {V | ConvexMeasureNs1152 K V.V f}

def SchemesCurvesStruct118 (Q : CoreArithmeticNs226 K L) : ValuationSubring L := IsAbsExistsPred14 {x | Q.1 x ≤ 1 ∧ Q.ev x ∈ W}

def core_arithmetic_eq_lem_236 (f : L) (U : ValuationSubring L) : Subring L := Subring.closure {x | ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U ∧
  ∃ s ∈ tendsto_eq_lem_112 W.toSubring φ, U.valuation s = 1 ∧ s * x ∈ tendsto_eq_lem_112 W.toSubring φ}

variable {W}

def MatrixLinearNs118.ring (b : MatrixLinearNs118 L W) : ValuationSubring L := IsAbsExistsPred14 {x | x ∈ b.1.V ∧ b.2.1 (b.1.zmodZmodDef x) ≤ 1}

def MatrixLinearNs118.core_arithmetic_eq_lem_236 (b : MatrixLinearNs118 L W) (f : L) : Subring L := CoreArithmeticNs50.core_arithmetic_eq_lem_236 W f b.ring

variable (W) in
structure ArtinGaloisNs3152 (f : L) {m : ℕ} (Q : Fin m → CoreArithmeticNs226 K L) : Type where
  N : Finset (MatrixLinearNs118 L W)
  core_arithmetic_eq_lem_14220 : Fin m → MatrixLinearNs118 L W
  tr : Transcendental K f
  on : ∀ b ∈ N, b.1 ∈ tot_deg_sum_prod_exists_lem W f
  prop_fld_576 : ∀ j, (core_arithmetic_eq_lem_14220 j).1 ∈ tot_deg_sum_prod_exists_lem W f
  pair : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ b'.core_arithmetic_eq_lem_236 f = b.core_arithmetic_eq_lem_236 f
  off : ∀ j, core_arithmetic_eq_lem_14220 j ∉ N
  inj : Function.Injective core_arithmetic_eq_lem_14220
  centre : ∀ j, (core_arithmetic_eq_lem_14220 j).core_arithmetic_eq_lem_236 f = core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W (Q j))
  count : 2 * (genus K L : ℤ) - 2 ≤ ∑ᶠ V ∈ tot_deg_sum_prod_exists_lem W f, (2 * V.g - 2) + N.card

namespace ArtinGaloisNs3152
variable {f : L} {m : ℕ} {Q : Fin m → CoreArithmeticNs226 K L} (ν : ArtinGaloisNs3152 W f Q)

def convexMeasureDef_14 (V : Comp2 L W) : ℤ := (ν.N.filter fun b => b.1 = V).card

def mvpolyPolyDef_276 (V : Comp2 L W) : ℤ := ν.convexMeasureDef_14 V + (Finset.univ.filter fun j => (ν.core_arithmetic_eq_lem_14220 j).1 = V).card

def IsStable : Prop := ∀ V ∈ tot_deg_sum_prod_exists_lem W f, 0 < 2 * V.g - 2 + ν.mvpolyPolyDef_276 V

def ConvexMeasureAlgebraNs : Prop := (∀ b, b ∈ ν.N ∨ b ∈ Set.range ν.core_arithmetic_eq_lem_14220 → ∃ a : K, W.valuation a = 1 ∧
  b.2.nat_deg_exists_lem (b.1.zmodZmodDef (f - algebraMap K L a)) = 1) ∧ ∀ b : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f → |b.2.nat_deg_exists_lem (b.1.zmodZmodDef f)| ≤ 1

end ArtinGaloisNs3152

variable (W) in
structure MatrixLinearNs1722 (f : L) : Type where
  t : Subring L → L
  D : CoreArithmeticNs1746 K L
  E : ∀ V : Comp2 L W, CoreArithmeticNs1746 (ResidueField W) V.PolynomialRingsStruct14
  unit : ∀ b : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f → b.1.V.valuation (t (b.core_arithmetic_eq_lem_236 f)) = 1
  generic : ∀ Q, D Q = -Q.nat_deg_exists_lem (t (core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W Q)))
  closed : ∀ b : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f → E b.1 b.2 = -b.2.nat_deg_exists_lem (b.1.zmodZmodDef (t (b.core_arithmetic_eq_lem_236 f)))

def MatrixLinearNs1722.IsPolynomialRingsExistsPred340 {f : L} (c : MatrixLinearNs1722 W f) (y : ∀ V : Comp2 L W, V.PolynomialRingsStruct14) : Prop := (∀ V ∈ tot_deg_sum_prod_exists_lem W f, y V ∈ matrixDef_200 (c.E V)) ∧
  ∀ b b' : MatrixLinearNs118 L W, b.1 ∈ tot_deg_sum_prod_exists_lem W f → b'.1 ∈ tot_deg_sum_prod_exists_lem W f → b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f →
    b.2.ev (y b.1 / b.1.zmodZmodDef (c.t (b.core_arithmetic_eq_lem_236 f))) = b'.2.ev (y b'.1 / b'.1.zmodZmodDef (c.t (b'.core_arithmetic_eq_lem_236 f)))

def mvpoly_poly_tot_deg_le_lem (G : K[X][Y]) : K[X][Y] := G.sum fun n a => monomial n (derivative a)

def deriv_sum_eq_of_diff_lem_2 (G : K[X][Y]) : K[X][Y] := mvpoly_poly_tot_deg_le_lem (mvpoly_poly_tot_deg_le_lem G) * derivative (derivative G) - mvpoly_poly_tot_deg_le_lem (derivative G) ^ 2

variable (K L) in
structure ComplexAnalyticNs64 (m : ℕ) : Type where
  φ : L
  z : L
  G : K[X][Y]
  h : K[X][Y]
  core_arithmetic_eq_lem_14220 : Option (Fin m)

namespace ComplexAnalyticNs64
variable {m : ℕ} (c : ComplexAnalyticNs64 K L m) (R : Subring K) (Q : Fin m → CoreArithmeticNs226 K L)

def val (p : K[X][Y]) : L := aevalAeval c.φ c.z p

abbrev ring : Subring L := gen R {c.φ, c.z, (c.val c.h)⁻¹}

def coeff_tot_deg_le_of_abs_lem : L := c.core_arithmetic_eq_lem_14220.elim 1 fun j => c.φ - algebraMap K L ((Q j).ev c.φ)

def log_eq_lem_2 (d : Derivation K L L) : L := d c.φ / (c.val (derivative c.G) * c.coeff_tot_deg_le_of_abs_lem Q)

structure CoreArithmeticNs3170 : Prop where
  tr : Transcendental K c.φ
  monic : c.G.Monic
  degree : c.G.natDegree = finrank K⟮c.φ⟯ L
  root : c.val c.G = 0
  top : K⟮c.φ, c.z⟯ = ⊤
  coeff : ∀ i j, (c.G.coeff i).coeff j ∈ R ∧ (c.h.coeff i).coeff j ∈ R
  ne : c.val c.h ≠ 0
  nodal : ∃ p ∈ ({mvpoly_poly_tot_deg_le_lem c.G, derivative c.G, deriv_sum_eq_of_diff_lem_2 c.G} : Set K[X][Y]), IsMatrixLinearNeZeroPred60 (c.ring R) (c.val p)
  off : ∀ j, c.core_arithmetic_eq_lem_14220 ≠ some j → 1 < (Q j).1 c.φ ∨ (Q j).1 (c.val c.h) < 1
  point : ∀ j, c.core_arithmetic_eq_lem_14220 = some j → IsMatrixLinearNeZeroPred60 (c.ring R) (c.val (derivative c.G)) ∧
    (∀ y ∈ ({c.φ, c.z, (c.val c.h)⁻¹} : Set L), (Q j).1 y ≤ 1 ∧ (Q j).ev y ∈ R) ∧
    (c.z - algebraMap K L ((Q j).ev c.z)) / c.coeff_tot_deg_le_of_abs_lem Q ∈ c.ring R

def IsSmooth : Prop := ∃ α ∈ c.ring R, ∃ β ∈ c.ring R, α * c.val (mvpoly_poly_tot_deg_le_lem c.G) + β * c.val (derivative c.G) = 1

end ComplexAnalyticNs64

def ArtinGaloisNs544 (R : Subring K) {n : ℕ} (e : Fin n → L) (y : L) : Prop := ∃ a : Fin n → K, (∀ i, a i ∈ R) ∧ y = ∑ i, a i • e i

def IsMatrixLinearEqPred782 (φ y : L) (p : K[X]) : Prop := (Algebra.trace K⟮φ⟯ L y : L) = aeval φ p

variable (K L) in
structure SchemesCurvesNs262 (m : ℕ) : Type where
  n : ℕ
  e : Fin n → L
  f : L
  η : L
  artin_galois_iff_of_mvpoly_poly_lem_72 : Bool → Finset (ComplexAnalyticNs64 K L m)

namespace SchemesCurvesNs262
variable {m : ℕ} (Δ : SchemesCurvesNs262 K L m) (R : Subring K) (Q : Fin m → CoreArithmeticNs226 K L)

def φ (b : Bool) : L := if b then Δ.f⁻¹ else Δ.f

def u (b : Bool) : L := if b then Δ.η * Δ.f ^ 2 else Δ.η

abbrev ring (b : Bool) : Subring L := gen R (Set.range fun i => Δ.e i / Δ.u b)

structure CoreArithmeticNs3170 (d : Derivation K L L) (k : ℕ) : Prop where
  tr : Transcendental K Δ.f
  indep : LinearIndependent K Δ.e
  span : ∀ C, SchemesCurvesNs732 d C → Submodule.span K (Set.range Δ.e) = matrixDef_200 (k • (C + ∑ j, IsConvexMeasureExistsPred2 (Q j)))
  mem : ∀ b, ArtinGaloisNs544 R Δ.e (Δ.u b) ∧ Δ.φ b ∈ Δ.ring R b
  integral : ∀ b i, Δ.e i / Δ.u b ∈ tendsto_eq_lem_112 R (Δ.φ b)
  normal : ∀ b, tendsto_eq_lem_112 (⊤ : Subring K) (Δ.φ b) ≤ Δ.ring ⊤ b
  artin_galois_eq_lem_7100 : ∀ b, ∀ c ∈ Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b, c.φ = Δ.φ b ∧ c.CoreArithmeticNs3170 R Q ∧ c.z ∈ Δ.ring R b ∧ (∀ i, Δ.e i / Δ.u b ∈ c.ring R) ∧
    IsMatrixLinearNeZeroPred60 (c.ring R) (Δ.u b / c.log_eq_lem_2 Q d ^ k)
  cover : ∀ b, ∃ β : ComplexAnalyticNs64 K L m → L, (∀ c, β c ∈ Δ.ring R b) ∧ ∑ c ∈ Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b, β c * c.val c.h = 1
  discr : ∀ b, ∃ (β : Fin (finrank K⟮Δ.φ b⟯ L) → L) (p : Matrix _ _ K[X]) (i : ℕ), (∀ a, β a ∈ Δ.ring R b) ∧
    (∀ a a', IsMatrixLinearEqPred782 (Δ.φ b) (β a * β a') (p a a')) ∧ IsMatrixLinearNeZeroPred60 R (p.det.coeff i)
  dual : ∃ (γ : Fin Δ.n → L) (p : Fin Δ.n → Fin Δ.n → K[X]) (i : Fin Δ.n → ℕ), (∀ a, γ a ∈ Δ.ring R false) ∧
    (∀ a a', IsMatrixLinearEqPred782 Δ.f (Δ.e a / Δ.η * γ a') (p a a')) ∧ IsMatrixLinearNeZeroPred60 R (Matrix.of fun a a' => (p a a').coeff (i a')).det

end SchemesCurvesNs262

def mvpoly_poly_finrank_eq_zero_lem {F ι : Type} [Field F] (ρ : ι → F) (j : ι) : Subring F :=
  Subring.closure (Set.range (Rat.cast : ℚ → F) ∪ Set.range fun i => ρ i / ρ j)

structure MatrixLinearNs52 {m : ℕ} (Q : Fin m → CoreArithmeticNs226 K L) (d : Derivation K L L) (k : ℕ) : Type where
  n : ℕ
  ρ : Fin n → K
  J : Finset (Fin n)
  Δ : Fin n → SchemesCurvesNs262 K L m
  r : Fin n → K
  ne : ∀ j ∈ J, ρ j ≠ 0 ∧ r j ≠ 0
  cover : ∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → ∃ j ∈ J, mvpoly_poly_finrank_eq_zero_lem ρ j ≤ W.toSubring
  good : ∀ j ∈ J, (Δ j).CoreArithmeticNs3170 (mvpoly_poly_finrank_eq_zero_lem ρ j) Q d k
  glue : ∀ j ∈ J, ∀ j' ∈ J, r j' / r j ∈ mvpoly_poly_finrank_eq_zero_lem ρ j ∧
    (∀ i, ArtinGaloisNs544 (mvpoly_poly_finrank_eq_zero_lem ρ j) (Δ j).e ((r j' / r j) • (Δ j').e i)) ∧
      ∀ b, ArtinGaloisNs544 (mvpoly_poly_finrank_eq_zero_lem ρ j) (Δ j).e ((r j' / r j) • (Δ j').u b)

end Arithmetic2.CoreArithmeticNs50
