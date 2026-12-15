import Proofs.MatrixLinear.ArtinGaloisNs214WittSubspaceNs76

noncomputable section

namespace Arithmetic2.ArtinGaloisNs214.WittSubspaceNs904

open CoreArithmeticNs3662 MatrixLinearNs86
open scoped Classical

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

def deriv_dvd_lem (D : Derivation k F F) {r : ℕ} (e : Fin r → F) : F := (Matrix.of fun i l : Fin r => D^[i] (e l)).det

def wt (n r : ℕ) : ℕ := n * r + r.choose 2

variable (X : Frame k F)

def PolynomialRingsNs2168 (n : ℤ) (y : Place k F) (q : F) : Prop := y.suppSumProdDef (1 - n * X.K y) q

def mvpolyPolyDef_276 (n : ℕ) : Set (Place k F) :=
  {y | ∃ (r : ℕ) (e : Fin r → F), IsSubmodulePropPred k e (X.R n 0) ∧ PolynomialRingsNs2168 X (wt n r) y (deriv_dvd_lem X.D e)}

def matrix_linear_nonempty_lem_12 (T : Finset (Place k F)) : SchemesCurvesNs8 k F := ∑ y ∈ T, Finsupp.single y 1

def core_arithmetic_eq_lem_5498 (S : Set (Place k F)) : Set F := {q | q ≠ 0 ∧ ∃ T : Finset (Place k F), ↑T ⊆ S ∧ X.R 3 (-matrix_linear_nonempty_lem_12 T) = k ∙ q}

def tensorLiouvilleDef_8 (S : Set (Place k F)) : Set k := {c | ∃ q ∈ core_arithmetic_eq_lem_5498 X S, ∃ q' ∈ core_arithmetic_eq_lem_5498 X S, ∃ y ∈ S, ∃ y' ∈ S,
  ¬PolynomialRingsNs2168 X 3 y q' ∧ ¬PolynomialRingsNs2168 X 3 y' q ∧ c = y.val (q / q') * y'.val (q' / q)}

variable {k' F' : Type} [Field k'] [Field F'] [Algebra k' F']

structure CoreArithmeticNs2200 (X' : Frame k' F') (i : k →+* k') (j : F →+* F') (π : Place k F → Place k' F') (u : F') : Prop where
  ne : u ≠ 0
  inj : Function.Injective π
  comm : ∀ a, j (algebraMap k F a) = algebraMap k' F' (i a)
  deriv_sum_eq_of_coeff_lem : ∀ f, X'.D (j f) = u * j (X.D f)
  on : ∀ P, X'.K (π P) + (π P).nat_deg_exists_lem u = X.K P ∧ ∀ f, (π P).nat_deg_exists_lem (j f) = P.nat_deg_exists_lem f
  off : ∀ P', P' ∉ Set.range π → X'.K P' + P'.nat_deg_exists_lem u = 0 ∧ ∀ f, P'.nat_deg_exists_lem (j f) = 0
  val : ∀ P f, P.suppSumProdDef 0 f → (π P).val (j f) = i (P.val f)
  forms : ∀ (n : ℤ) E, X'.R n (Finsupp.mapDomain π E) = .span k' ((fun q => u ^ n * j q) '' X.R n E)
  indep : ∀ (r : ℕ) (v : Fin r → F), LinearIndependent k v → LinearIndependent k' (j ∘ v)

end

def IsWittSubspacePropPred34 (p : ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (_ : Frame k F) (_ : Frame k' F') (_ : k →+* k'), (Place k F → Place k' F') → Prop) : Prop :=
  ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] [Field k'] [Field F'] [Algebra k' F']
    [MatrixLinearNs232 k' F'] (X : Frame k F) (X' : Frame k' F') (i : k →+* k') (j : F →+* F') (π : Place k F → Place k' F')
    (u : F'), CoreArithmeticNs2200 X X' i j π u → p k F k' F' X X' i π

def ArtinGaloisNs2940 (k₀ k F : Type) [Field k₀] [Field k] [Field F] [Algebra k₀ k] [Algebra k F] : Prop :=
  ∃ (F₀ : Type) (_ : Field F₀) (_ : Algebra k₀ F₀) (_ : MatrixLinearNs232 k₀ F₀) (j : F₀ →+* F), MatrixLinearNs2546 (algebraMap k₀ k) j

end Arithmetic2.ArtinGaloisNs214.WittSubspaceNs904
