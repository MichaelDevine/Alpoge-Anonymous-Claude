import Proofs.ConvexMeasure.MatrixLinearNs370AlgClosureLoc6
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646
import Proofs.PolynomialRings.DDefsArtinGaloisNs1316
import Proofs.WittSubspace.Arithmetic2ArtinGaloisPart2
import Proofs.MatrixLinear.MatrixLinearNs1650SubmodulePrimeAbs
import Proofs.ConvexMeasure.ConvexMeasureNs1770Abs456

noncomputable section
namespace ExplicitBounds.Curves
open NumberField Polynomial PlacedTensorLiouville Arithmetic2.D PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section
variable {R : Type} [CommRing R]

def mvpolyPolyMvpolyDef_114 (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 5) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 5), 2]).toRingHom (MvPolynomial.X 1)

def mvpolyPolyMvpolyDef_274 (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![mvpolyPolyMvpolyDef_114 G,
    MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]

end

structure MvpolyPolyStruct242 {R : Type} [CommRing R] (a N : ℕ) (G : (MvPolynomial (Fin 2) R)[X]) :
    Prop where
  monic : G.Monic
  natDegree_eq : G.natDegree = N
  prop_fld_1454 : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

structure PolynomialRingsStruct34 {K : Type} [Field K] (a N : ℕ) (G : (ArtinGaloisNs1316 K)[X]) (α β : K)
    (lam : ArtinGaloisNs1316 K) : Prop where
  one_le : 1 ≤ a
  two_le : 2 ≤ N
  val_fld_6656 : PolynomialRingsNs232 a N G
  val_fld_3352 : lam.IsHomogeneous (a - 1)
  irreducible : Irreducible G
  prop_fld_2050 : ∀ h : ArtinGaloisNs1316 K, h ∣ tensor_liouville_le_lem_2 G (derivative G) →
    h ∣ tensor_liouville_le_lem_2 G (mvpolyPolyDerivDef_68 G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def polynomialRingsDef_200 (a N : ℕ) : ℕ := 8 * a * N ^ 2

def polynomialRingsDef_894 (a N : ℕ) : ℕ := polynomialRingsDef_200 a N * (a * N + 2) + 2 * a * (N - 1)

def polynomialRingsDef_564 (a N : ℕ) : ℕ := polynomialRingsDef_894 a N + 100 * a ^ 2 * N ^ 4 + 5

def polynomialRingsDef_340 (a N d : ℕ) : ℕ := 2 * (d + 1) * polynomialRingsDef_564 a N

def polynomialRingsDef_428 (a : ℕ) : Fin 5 → ℝ := ![1, a, 1, 1, 1]

abbrev wittPrimeDef_14 : Fin 5 → ℕ := fun _ => 2

def wittPrimeDef_8 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K :=
  WittVector.constantCoeff

def IsWittMvpolyPolyLtPred8 : Prop :=
  ∀ (a N p : ℕ) [Fact p.Prime], polynomialRingsDef_564 a N < p →
  ∀ (G : (MvPolynomial (Fin 2) (WittVector p (AlgClosureLoc6 p)))[X]) (m0 : WittVector p (AlgClosureLoc6 p))
    (ζ : Fin 5 → WittVector p (AlgClosureLoc6 p)) (α β : AlgClosureLoc6 p) (lam : ArtinGaloisNs1316 (AlgClosureLoc6 p)),
    MvpolyPolyStruct242 a N G →
    PolynomialRingsStruct34 a N (G.map (MvPolynomial.map wittPrimeDef_8)) α β lam →
    MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (G.map (MvPolynomial.map wittPrimeDef_8))
      (derivative (G.map (MvPolynomial.map wittPrimeDef_8)))) ≠ 0 →
    MvPolynomial.eval ![wittPrimeDef_8 (ζ 0), wittPrimeDef_8 (ζ 2)]
      (tensor_liouville_le_lem_2 (G.map (MvPolynomial.map wittPrimeDef_8))
        (derivative (G.map (MvPolynomial.map wittPrimeDef_8)))) ≠ 0 →
    wittPrimeDef_8 (ζ 0) ≠ 0 → wittPrimeDef_8 m0 ≠ 0 →
    (∀ q, MvPolynomial.eval ζ (mvpolyPolyMvpolyDef_274 G m0 q) = 0) →
    ∃ P : CoreArithmeticNs16 (AlgClosureLoc6 p) wittPrimeDef_14, P ∈ IsSubmoduleAbsLePred p wittPrimeDef_14 (AlgClosureLoc6 p) 1 (polynomialRingsDef_564 a N) ∧
      P ∈ IsSubmoduleAbsLePred p wittPrimeDef_14 (AlgClosureLoc6 p) (polynomialRingsDef_428 a) (polynomialRingsDef_894 a N) ∧
      P ∈ (Submodule.span (AlgClosureLoc6 p)
            {IsPolynomialRingsExistsPred102 p wittPrimeDef_14 (AlgClosureLoc6 p) (MvPolynomial.X 0) ^ (polynomialRingsDef_894 a N + 1)} ⊔
          Arithmetic2.submoduleAbsDef_20 p (AlgClosureLoc6 p) 2 (polynomialRingsDef_564 a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (threeSiteGhzOrWittVar p wittPrimeDef_14 (AlgClosureLoc6 p))
              (mvpolyPolyMvpolyDef_274 G m0 q))) *
        IsSubmoduleAbsLePred p wittPrimeDef_14 (AlgClosureLoc6 p) 1 (polynomialRingsDef_564 a N) ∧
      ev (AlgClosureLoc6 p) wittPrimeDef_14 ζ P ≠ 0

def IsWittMvpolyPolyExistsPred34 : Prop :=
  ∀ (a N d k p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (σ : Fin d → (R →+* WittVector p (AlgClosureLoc6 p)))
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (z : Fin 5 → R) (h_step_hyp_50668 : ℝ), 0 ≤ h_step_hyp_50668 →
    2 * d * polynomialRingsDef_564 a N ≤ k →
    (∀ i, ∃ P : CoreArithmeticNs16 (AlgClosureLoc6 p) wittPrimeDef_14, P ∈ IsSubmoduleAbsLePred p wittPrimeDef_14 (AlgClosureLoc6 p) 1 (polynomialRingsDef_564 a N) ∧
      P ∈ IsSubmoduleAbsLePred p wittPrimeDef_14 (AlgClosureLoc6 p) (polynomialRingsDef_428 a) (polynomialRingsDef_894 a N) ∧
      P ∈ (Submodule.span (AlgClosureLoc6 p)
            {IsPolynomialRingsExistsPred102 p wittPrimeDef_14 (AlgClosureLoc6 p) (MvPolynomial.X 0) ^ (polynomialRingsDef_894 a N + 1)} ⊔
          Arithmetic2.submoduleAbsDef_20 p (AlgClosureLoc6 p) 2 (polynomialRingsDef_564 a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (threeSiteGhzOrWittVar p wittPrimeDef_14 (AlgClosureLoc6 p))
              (mvpolyPolyMvpolyDef_274 (G.map (MvPolynomial.map (σ i))) (σ i m0) q))) *
        IsSubmoduleAbsLePred p wittPrimeDef_14 (AlgClosureLoc6 p) 1 (polynomialRingsDef_564 a N) ∧
      ev (AlgClosureLoc6 p) wittPrimeDef_14 (fun l => σ i (z l)) P ≠ 0) →
    ∃ ArtinGaloisNs636 ∈ Arithmetic2.null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (AlgClosureLoc6 p) 2 k
        (fun q => MvPolynomial.eval₂ ((WittVector.map MvPolynomial.C).comp (σ q.2))
          (fun l => threeSiteGhzOrWittVar p (fun _ : Fin 5 × Fin d => 2) (AlgClosureLoc6 p) (l, q.2)) (mvpolyPolyMvpolyDef_274 G m0 q.1))
        (fun q => (fun l => h_step_hyp_50668 * polynomialRingsDef_428 a l) q.1) (fun _ => d * polynomialRingsDef_894 a N * h_step_hyp_50668)
        (fun j _ => (∏ i, IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.X ((fun _ : ℕ => (0 : Fin 5)) j, i))) ^
          (fun _ : ℕ => polynomialRingsDef_894 a N + 1) j) 1,
      ev (AlgClosureLoc6 p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) ArtinGaloisNs636 ≠ 0

def IsMvpolyPolyDiscrExistsPred2 (cont_deriv_norm_eq_lem_4 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F), Data2 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((cont_deriv_norm_eq_lem_4 a N d * (J₀ + Q + 1) : ℕ) : ℝ) *
        (1 + suppCoeffSumDef G + AbcStatement.ht α + AbcStatement.ht β + hP_2 lam +
          Real.log |(discr F : ℝ)|) < AbcStatement.ht t →
    ∃ (J : ℝ) (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (h_step_hyp_50668 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ h_step_hyp_50668 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ h_step_hyp_50668 * polynomialRingsDef_428 a l * J ∧
        h_step_hyp_50668 * polynomialRingsDef_428 a l ≤ 1 / 5) ∧
      (∀ i, (mvpolyPolyMvpolyDef_274 ArtinGaloisNs1534 m0 i).totalDegree ≤ polynomialRingsDef_340 a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((mvpolyPolyMvpolyDef_274 ArtinGaloisNs1534 m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (mvpolyPolyMvpolyDef_274 ArtinGaloisNs1534 m0 i) = 0) ∧
      Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * polynomialRingsDef_894 a N * h_step_hyp_50668 : ℝ) + 1 / polynomialRingsDef_340 a N d ≤
        (polynomialRingsDef_894 a N + 1 : ℕ) * (Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ Arithmetic2.artinGaloisDef M ≤ polynomialRingsDef_340 a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (AlgClosureLoc6 p)), ¬ (p : ℤ) ∣ M →
        polynomialRingsDef_340 a N d < p →
        ∃ (α' β' : AlgClosureLoc6 p) (h_step_hyp_60558 : ArtinGaloisNs1316 (AlgClosureLoc6 p)),
          MvpolyPolyStruct242 a N (ArtinGaloisNs1534.map (MvPolynomial.map σ)) ∧
          PolynomialRingsStruct34 a N ((ArtinGaloisNs1534.map (MvPolynomial.map σ)).map (MvPolynomial.map wittPrimeDef_8))
            α' β' h_step_hyp_60558 ∧
          MvPolynomial.eval ![0, 1]
            (tensor_liouville_le_lem_2 ((ArtinGaloisNs1534.map (MvPolynomial.map σ)).map (MvPolynomial.map wittPrimeDef_8))
              (derivative ((ArtinGaloisNs1534.map (MvPolynomial.map σ)).map (MvPolynomial.map wittPrimeDef_8))))
                ≠ 0 ∧
          MvPolynomial.eval ![wittPrimeDef_8 (σ (z 0)), wittPrimeDef_8 (σ (z 2))]
            (tensor_liouville_le_lem_2 ((ArtinGaloisNs1534.map (MvPolynomial.map σ)).map (MvPolynomial.map wittPrimeDef_8))
              (derivative ((ArtinGaloisNs1534.map (MvPolynomial.map σ)).map (MvPolynomial.map wittPrimeDef_8))))
                ≠ 0 ∧
          wittPrimeDef_8 (σ (z 0)) ≠ 0 ∧ wittPrimeDef_8 (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l))
            (mvpolyPolyMvpolyDef_274 (ArtinGaloisNs1534.map (MvPolynomial.map σ)) (σ m0) q) = 0

def IsMvpolyPolyNatDegExistsPred (cS : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N m a : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → 3 ≤ a * (N - 1) →
    (m = a * N ∨ m + 1 = a * N) → ∀ f : F[X], Squarefree f → f.natDegree = m →
      ∃ (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F), Data2 a N G α β lam ∧
        suppCoeffSumDef G + AbcStatement.ht α + AbcStatement.ht β + hP_2 lam ≤
          cS N m * (1 + hU_2 f) ∧
        ∀ s t : F, s ^ N = f.eval t → G.eval₂ (MvPolynomial.eval ![1, t]) s = 0

def IsMvpolyPolyExistsPred214 (matrixDef_390 : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 4 ≤ N → ∀ G : MvPolynomial (Fin 3) F,
    Smooth2 N G →
    ∃ (G' : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F), Data2 1 N G' α β lam ∧
      suppCoeffSumDef G' + AbcStatement.ht α + AbcStatement.ht β + hP_2 lam ≤
        matrixDef_390 N * (1 + hP_2 G) ∧
      ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
        AbcStatement.ht (P j / P i) ≤ matrixDef_390 N * (1 + hP_2 G) ∨
        ∃ s t : F, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧
          AbcStatement.ht (P j / P i) ≤ matrixDef_390 N * (1 + hP_2 G + AbcStatement.ht t)

end ExplicitBounds.Curves
