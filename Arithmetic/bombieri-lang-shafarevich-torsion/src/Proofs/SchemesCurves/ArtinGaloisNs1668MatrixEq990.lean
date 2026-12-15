import Proofs.SchemesCurves.TorsionPointsIntegralExists

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.ArtinGaloisNs1668
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open CoreArithmeticNs2522 (SchemesCurvesNs684 ConvexMeasureNs60 IsInjEqPred4)

section
variable {α β κ : Type}

theorem matrix_eq_lem_990 [Fintype β] (n : ℕ+) (x : Matrix α β CoreArithmeticNs2548) (y : Matrix β κ CoreArithmeticNs2548) : matrix_linear_exists_lem_470 n (x * y) = matrix_linear_exists_lem_470 n x * matrix_linear_exists_lem_470 n y :=
  Matrix.map_mul (f := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp CoreArithmeticNs2548.subtype)

theorem matrix_zmod_eq_lem_28 (n : ℕ+) (a : Matrix α β ℤ) : matrix_linear_exists_lem_470 n (IsAbsPropPred2 CoreArithmeticNs2548 a) = IsAbsPropPred2 (ZMod n) a := by
  ext i j
  exact map_intCast ((Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp CoreArithmeticNs2548.subtype) _

theorem matrix_eq_lem_2808 [Fintype β] [DecidableEq β] {x y : Matrix α β CoreArithmeticNs2548} (h : ∀ n p, matrix_linear_exists_lem_470 n x *ᵥ p = matrix_linear_exists_lem_470 n y *ᵥ p) : x = y := by
  ext i j n
  exact congrFun (congrFun (Matrix.ext_iff_mulVec.2 (h n)) i) j

theorem schemes_curves_eq_of_matrix_lem_28 (R : Type) [Ring R] [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) :
    (IsAbsPropPred2 R a *ᵥ fun i => (m i : R)) = fun i => ((a *ᵥ m) i : R) := by
  funext i
  simp [mulVec, dotProduct]

theorem schemes_curves_eq_of_matrix_lem_2 [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) (n : ℕ+) :
    (fun i => (((IsAbsPropPred2 ℝ a *ᵥ fun i => (((m i / n : ℚ)) : ℝ)) i : ℝ) : ℂ)) = fun i => ((((a *ᵥ m) i / n : ℚ)) : ℂ) := by
  funext i
  simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

end

variable {K : Ground} {A B : AbelianVariety K} {g g' : ℕ} {e : Algebraic2 →+* ℂ}

def ad (P : CoreArithmeticNs1034 A) : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred A) := Additive.ofMul P

theorem inj : Function.Injective (SchemesCurvesGaloisNs4.ArtinGaloisNs1088.map (IsIntegralExistsPred A) e rfl : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred A) →+ _) :=
  SchemesCurvesNs36.inj_prop_lem_106 (CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 (IsIntegralExistsPred A)) e rfl

variable {Φ : MatrixLinearNs718 A g} {Φ' : MatrixLinearNs718 B g'} {F : SchemesCurvesNs684 (IsIntegralExistsPred A) e g} {F' : SchemesCurvesNs684 (IsIntegralExistsPred B) e g'}
  {φ : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred A) →+ SchemesCurvesGaloisNs4.CoreArithmeticNs1034 (IsIntegralExistsPred B)} {a : Matrix (ConvexMeasureNs60 g') (ConvexMeasureNs60 g) ℤ}

theorem zmod_eq_lem_808 (h : CoreArithmeticNs918 F F' φ a)
    (t : ∀ (n : ℕ+) (m : ConvexMeasureNs60 g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom)
    (t' : ∀ (n : ℕ+) (m : ConvexMeasureNs60 g' → ℤ), Φ'.t n (ofAdd fun i => (m i : ZMod n)) = (F'.torsion fun i => m i / n).hom)
    (n : ℕ+) (p : ConvexMeasureNs60 g → ZMod n) :
    φ (ad (Φ.t n (ofAdd p))) = ad (Φ'.t n (ofAdd (IsAbsPropPred2 (ZMod n) a *ᵥ p))) := by
  choose m hm using fun i => ZMod.intCast_surjective (p i)
  obtain rfl : (fun i => (m i : ZMod n)) = p := funext hm
  have k : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n := inj (e := e) (by
    rw [h _ (fun i => ((m i / n : ℚ) : ℝ)) ((F.map_torsion _).trans (by simp only [Complex.ofReal_ratCast])),
      F'.map_torsion, schemes_curves_eq_of_matrix_lem_2])
  exact (congrArg (fun P => φ (ad P)) (t n m)).trans (k.trans (congrArg ad ((congrArg (fun q => Φ'.t n (ofAdd q))
    (schemes_curves_eq_of_matrix_lem_28 (ZMod n) a m)).trans (t' n _))).symm)

theorem schemes_curves_eq_lem_2 (Φ : MatrixLinearNs718 A g) (s : CoreArithmeticNs92 K) (n : ℕ+) (p) :
    galois_mem_lem_4 s • ad (Φ.t n (ofAdd p)) = ad (Φ.t n (ofAdd (matrix_linear_exists_lem_470 n (Φ.L.ρ s) *ᵥ p))) := Φ.law s n p

end TorsionPoints.P.ArtinGaloisNs1668

open TorsionPoints.P.ArtinGaloisNs1668 Matrix Multiplicative in
theorem TorsionPoints.P.matrix_linear_prop_lem_2132 (_ : TorsionPoints.IsPolynomialRingsExistsPred32) (lin : TorsionPoints.SumStruct4) : TorsionPoints.IsIdealPrimeSumFrequentlyPred := by
  intro K _ A B e g g' Φ Φ' ⟨F, j, _, t⟩ ⟨F', j', _, t'⟩ s a ha
  obtain ⟨l₁, l₂⟩ := lin K A B e g g' F F'
  obtain ⟨φ, p, r⟩ := l₁ a (by rw [← j, ← j']; exact ha.1)
  obtain ⟨a', c, r'⟩ := l₂ _ (SchemesCurvesNs36.SchemesCurvesNs582.schemes_curves_prop_lem_1668 p (galois_mem_lem_4 s))
  refine ⟨a', ⟨by rw [j, j']; exact c, fun x hx => ?_⟩, matrix_eq_lem_2808 fun n q => ?_⟩
  · obtain rfl := Subgroup.mem_bot.1 hx
    simp
  · have h1 := zmod_eq_lem_808 r' t t' n (matrix_linear_exists_lem_470 n (Φ.L.ρ s) *ᵥ q)
    rw [← schemes_curves_eq_lem_2 Φ s n q] at h1
    change galois_mem_lem_4 s • φ ((galois_mem_lem_4 s)⁻¹ • galois_mem_lem_4 s • ad (Φ.t n (ofAdd q))) = _ at h1
    rw [inv_smul_smul, zmod_eq_lem_808 r t t', schemes_curves_eq_lem_2] at h1
    have k := (Φ'.IsMatrixMatrixExistsPred12 n).1 h1
    rw [matrix_eq_lem_990, matrix_eq_lem_990, matrix_zmod_eq_lem_28, matrix_zmod_eq_lem_28, ← mulVec_mulVec, ← mulVec_mulVec]
    exact k
