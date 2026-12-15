import Proofs.ConvexMeasure.MatrixLinearNs370AlgClosureLoc6
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646
import Proofs.WittSubspace.Arithmetic2ArtinGaloisPart2
import Proofs.MatrixLinear.MatrixLinearNs1650SubmodulePrimeAbs
import Proofs.ConvexMeasure.ConvexMeasureNs1770Abs456
import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFramesPart2
import Proofs.CoreArithmetic.Arithmetic2CardLePred122
import Proofs.PolynomialRings.Arithmetic2PolynomialRings1122Part2
import Proofs.MatrixLinear.WittSubspaceNs1048ArtinGaloisNe
import Proofs.PolynomialRings.PolynomialRingsNs1436SubmoduleIff
import Proofs.AbelianHeights.AbcStatementNaturalRadicalPart2
import Proofs.PolynomialRings.PlacedTensorLiouvilleCoprimeExistsPred4

section

noncomputable section

namespace ExplicitBounds.MatrixLinearNs2016

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField

def wittSubspaceDef_212 (d : ℕ) : ℕ := 16 * (d + 1) ^ 3

def wittSubspaceDef_982 (d : ℕ) : ℕ := 16 * (d + 2) ^ 5

def wittSubspaceDef_344 (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5

def wittSubspaceDef_782 (k : ℕ) : ℕ :=
  32 * (k + 1) ^ 2 * (wittSubspaceDef_344 k k + wittSubspaceDef_982 k + wittSubspaceDef_212 k)

def IsWittSubspaceLePred76 (k : ℕ) : ℝ := 1 / (20 * (k : ℝ) ^ 2)

theorem witt_subspace_le_lem_140 (k : ℕ) : k ^ 2 ≤ wittSubspaceDef_782 k := by
  have : 0 < wittSubspaceDef_212 k := by unfold wittSubspaceDef_212; positivity
  calc k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ k) 2
    _ ≤ wittSubspaceDef_782 k := by unfold wittSubspaceDef_782; nlinarith

structure PolyStruct4 (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) : Prop where
  finrank_eq : Module.finrank ℚ F = d
  monic : f.Monic
  natDegree_eq : f.natDegree = d
  aeval_eq_zero : Polynomial.aeval θ f = 0
  linearIndependent : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))
  coeff_sum_eq_zero_of_nat_deg_lem_2 : ∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ
  ne_zero : Δ ≠ 0
  prop_fld_2354 : Arithmetic2.artinGaloisDef Δ ≤ wittSubspaceDef_212 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F
  prop_fld_1480 : ∀ i, Arithmetic2.artinGaloisDef (f.coeff i) ≤ wittSubspaceDef_212 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F
  witt_subspace_le_of_inf_place_exp_lem_6 : Real.log (max 1 (house (θ : F))) ≤ wittSubspaceDef_212 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F
  supp_sum_mem_lem_2 : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)
  matrix_linear_prop_of_poly_finrank_lem :
    ∀ x a, Arithmetic2.artinGaloisDef (co x a) ≤ Real.log (max 1 (house (x : F))) + wittSubspaceDef_212 d *
        Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F

def mvpolyPolyDef_10 {R σ : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) :
    MvPolynomial σ R :=
  ∑ m ∈ P.support, monomial m (P.coeff m * Δ ^ (e - m.sum fun _ t => t))

def mvpolyPolyMvpolyDef_238 {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type}
    (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ) (z : ι → 𝓞 F) (u : ℕ → ι) (j : ℕ) :
    MvPolynomial (ι × Fin d) ℤ :=
  C (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) * rename (fun a => (u j, a)) Nf

def IsMvpolyPolyPropPred214 (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (n s k : ℕ) (ρ' : κ → MvPolynomial ι ℤ) (τ' : ι → ℝ) (γ' : ℕ → ℝ)
    (u' : ℕ → MvPolynomial ι ℤ) (g : ℕ → ℕ) (z' : ι → ℤ) : Prop :=
  ∀ G ∈ Arithmetic2.null (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k
      (fun i => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ' i)) τ' γ'
      (fun j _ => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (u' j)) ^ g j) s,
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z') G = 0

def IsWittMvpolyPropPred2 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] (n s k : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ Arithmetic2.null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) n k
      (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
        (fun l => threeSiteGhzOrWittVar p (fun _ : ι × Fin d => n) (MatrixLinearNs370.AlgClosureLoc6 p) (l, q.2)) (ρ q.1))
      (fun q => τ q.1) γ (fun j _ => (∏ i, IsPolynomialRingsExistsPred102 p _ _ (X (u j, i))) ^ g j) s,
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end ExplicitBounds.MatrixLinearNs2016
