import Proofs.SchemesCurves.MatrixLinearNs1040SchemesCurvesStruct252

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.Log2.MatrixLinearNs1040

variable {k K : Type} [Field k] [Field K] [Algebra k K]

structure MatrixLinearNs708 {s : ℕ} (Y₀ Y : ArtinGaloisNs80 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d n : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) : Prop where
  trdeg : HasTrdeg k K n
  homogeneous : ∀ l, (g l).IsHomogeneous d
  smooth : ∀ b, Algebra.Smooth k (Y.artin_galois_eq_lem_7100 b)
  artin_galois_le_lem_702 : ∀ b, Y₀.artin_galois_eq_lem_7100 (b₀ b) ≤ Y.artin_galois_eq_lem_7100 b
  mvpoly_poly_exists_of_ideal_prime_lem_4 : ∀ b (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), IsMvpolyPolyPropPred60 Y₀ Y g d (b₀ b) b q z a l

abbrev submoduleMvpolyPolyDef_4 {s : ℕ} (Y₀ Y : ArtinGaloisNs80 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) :
    Submodule (Y.artin_galois_eq_lem_7100 b) (SchemesCurvesStruct252 k K) :=
  submoduleSubmoduleDef_18 Y b (submoduleMvpolyPolyDef_6 Y₀ Y g d (b₀ b) b)

abbrev formsOn {s : ℕ} (Y₀ Y : ArtinGaloisNs80 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) :
    Submodule (Y.artin_galois_eq_lem_7100 b) (Module.Dual K (SchemesCurvesStruct252 k K)) :=
  submoduleSubmoduleDef_20 Y b (submoduleMvpolyPolyDef_4 Y₀ Y g d b₀ b)

structure CoreArithmeticNs244 {s : ℕ} (Y₀ Y : ArtinGaloisNs80 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)) where
  R : ℕ
  P : ℕ
  S : ℕ
  e : ℕ
  kf : ℕ
  eB : ℕ
  ν : Fin R → SchemesCurvesStruct252 k K
  ω : Fin P → Module.Dual K (SchemesCurvesStruct252 k K)
  β : Fin S → K
  σ : Fin R → Fin (Y.M + 1) → MvPolynomial (Fin (Y.M + 1)) k
  θ : Fin R → Fin P → MvPolynomial (Fin (Y.M + 1)) k
  u : Fin P → MvPolynomial (Fin (Y.M + 1)) k
  B : Fin S → MvPolynomial (Fin (Y.M + 1)) k
  abs_le_lem_1178 : 1 ≤ e
  prop_fld_208 : 1 ≤ eB
  prop_fld_148 : ∀ i l, (σ i l).IsHomogeneous e
  prop_fld_2088 : ∀ i a, (θ i a).IsHomogeneous (e + kf)
  prop_fld_74 : ∀ a, (u a).IsHomogeneous (kf + 1)
  prop_fld_2096 : ∀ l, (B l).IsHomogeneous eB
  prop_fld_384 : ∀ i l, aeval Y.x (σ i l) = primeDef_18 (ν i) (Y.x l)
  prop_fld_322 : ∀ i a, aeval Y.x (θ i a) = ω a (ν i)
  abelian_heights_ne_zero_lem_56 : ∀ a, aeval Y.x (u a) = ω a (0, 1)
  prop_fld_1806 : ∀ l, aeval Y.x (B l) = β l
  prop_fld_1682 : ∀ b, submoduleMvpolyPolyDef_4 Y₀ Y g d b₀ b =
    Submodule.span (Y.artin_galois_eq_lem_7100 b) (Set.range fun i => (Y.x b ^ (e - 1))⁻¹ • ν i)
  prop_fld_1230 : ∀ b, formsOn Y₀ Y g d b₀ b =
    Submodule.span (Y.artin_galois_eq_lem_7100 b) (Set.range fun a => (Y.x b ^ (kf + 1))⁻¹ • ω a)
  prop_fld_1502 : ∀ b, submoduleMvpolyPolyDef_6 Y₀ Y g d (b₀ b) b =
    Submodule.span (Y.artin_galois_eq_lem_7100 b) (Set.range fun l => (Y.x b ^ eB)⁻¹ • β l)
  polynomial_rings_prop_lem_2038 : ∀ i l, ∃ A : Fin S → MvPolynomial (Fin (Y.M + 1)) k,
    (∀ l', (A l').IsHomogeneous (e - 1)) ∧
      aeval Y.x (∑ j, σ i j * pderiv j (B l)) = aeval Y.x (∑ l', A l' * B l')

end Arithmetic2.Hyperbolic.Log2.MatrixLinearNs1040
