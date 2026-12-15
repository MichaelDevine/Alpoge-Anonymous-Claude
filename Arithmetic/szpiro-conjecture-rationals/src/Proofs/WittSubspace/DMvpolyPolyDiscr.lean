import Proofs.PolynomialRings.DConvexMeasureNs1494

noncomputable section
namespace Arithmetic2.D
open NumberField Polynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

def mvpolyPolyDiscrDef {F : Type} [Field F] [NumberField F] (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F) : ℝ :=
  1 + suppCoeffSumDef G + AbcStatement.ht α + AbcStatement.ht β + hP_2 lam + Real.log |(discr F : ℝ)|

abbrev wittMvpolyPolyDef_48 {F : Type} [Field F] [NumberField F] (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (ArtinGaloisNs1316 F)[X] :=
  ArtinGaloisNs1534.map (MvPolynomial.map (algebraMap (𝓞 F) F))

abbrev wittMvpolyDef_10 {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (AlgClosureLoc6 p))
    (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (ArtinGaloisNs1316 (AlgClosureLoc6 p))[X] :=
  (ArtinGaloisNs1534.map (MvPolynomial.map σ)).map (MvPolynomial.map wittPrimeDef_28)

def CombinatoricsGraphShiftNs (c1 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F), Data2 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    1 ≤ d ∧ 1 ≤ mvpolyPolyDiscrDef G α β lam ∧ 1 + Real.log |(discr F : ℝ)| ≤ mvpolyPolyDiscrDef G α β lam ∧
    (AbcStatement.ht t ≤ c1 a N d * mvpolyPolyDiscrDef G α β lam ∨
     ∃ (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_mvpoly_poly_hyp_52 : MvPolynomial (Fin 2) (𝓞 F)) (m0 : 𝓞 F)
       (z : Fin 5 → 𝓞 F),
      PolynomialRingsBoxNs2 a N ArtinGaloisNs1534 ∧ Data2 a N (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (α₁ : F) (β₁ : F) (h_mvpoly_poly_hyp_52.map (algebraMap (𝓞 F) F)) ∧
      (∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F))) ≤ c1 a N d * mvpolyPolyDiscrDef G α β lam) ∧
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ c1 a N d * mvpolyPolyDiscrDef G α β lam ∧
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ c1 a N d * mvpolyPolyDiscrDef G α β lam ∧
      (∀ m, Real.log (max 1 (house ((h_mvpoly_poly_hyp_52.coeff m : 𝓞 F) : F))) ≤ c1 a N d * mvpolyPolyDiscrDef G α β lam) ∧
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ c1 a N d * mvpolyPolyDiscrDef G α β lam ∧
      (∀ i, (rho ArtinGaloisNs1534 m0 i).totalDegree ≤ polynomialRingsDef_92 a N d ∧
        (∀ m, Real.log (max 1 (house (((rho ArtinGaloisNs1534 m0 i).coeff m : 𝓞 F) : F))) ≤ c1 a N d * mvpolyPolyDiscrDef G α β lam) ∧
        MvPolynomial.eval z (rho ArtinGaloisNs1534 m0 i) = 0) ∧
      (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (AbcStatement.ht t + c1 a N d * mvpolyPolyDiscrDef G α β lam)) ∧
      (d : ℝ) * (AbcStatement.ht t - c1 a N d * mvpolyPolyDiscrDef G α β lam) ≤ artinGaloisDef (Algebra.norm ℤ (z 0)) ∧
      artinGaloisDef (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (AbcStatement.ht t + c1 a N d * mvpolyPolyDiscrDef G α β lam) ∧
      m0 ≠ 0 ∧ z 0 ≠ 0 ∧
      MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 ∧
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0)

def IsFinrankMatrixLogExistsPred : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) (𝓞 F)) (l : ℝ), 0 ≤ l →
    (∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l) →
    ∃ E : ℤ, E ≠ 0 ∧ artinGaloisDef E ≤ (d : ℝ) * (m + n) * (l + Real.log (m + n + 1)) ∧
      ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), (E : K) ≠ 0 →
        (A.map (algebraMap (𝓞 F) F)).rank ≤ (A.map φ).rank

def IsMvpolyPolyFinrankNeZeroPred12 (matrix_linear_eq_lem_12938 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_mvpoly_poly_hyp_52 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    PolynomialRingsBoxNs2 a N ArtinGaloisNs1534 → Data2 a N (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (α₁ : F) (β₁ : F) (h_mvpoly_poly_hyp_52.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
    (∀ m, Real.log (max 1 (house ((h_mvpoly_poly_hyp_52.coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ artinGaloisDef E ≤ matrix_linear_eq_lem_12938 a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (AlgClosureLoc6 p)), ¬ (p : ℤ) ∣ E → polynomialRingsDef_92 a N d < p →
        DerivIrredStruct a N (wittMvpolyDef_10 σ ArtinGaloisNs1534) (wittPrimeDef_28 (σ α₁)) (wittPrimeDef_28 (σ β₁)) (h_mvpoly_poly_hyp_52.map (wittPrimeDef_28.comp σ))

def IsMvpolyPolyFinrankNeZeroPred8 (combinatoricsGraphDef_290 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (E₃ : ℤ) (Λ L : ℝ), 0 ≤ Λ → 0 ≤ L → E₃ ≠ 0 →
    PolynomialRingsBoxNs2 a N ArtinGaloisNs1534 → (∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ Λ →
    Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ L → Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ L →
    m0 ≠ 0 → z 0 ≠ 0 →
    MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 →
    MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 →
    (∀ q, MvPolynomial.eval z (rho ArtinGaloisNs1534 m0 q) = 0) →
    ∃ E : ℤ, E ≠ 0 ∧ E₃ ∣ E ∧ artinGaloisDef E ≤ artinGaloisDef E₃ + combinatoricsGraphDef_290 a N d * (1 + Λ) + 2 * d * (a * N ^ 2 + 1) * L ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (AlgClosureLoc6 p)), ¬ (p : ℤ) ∣ E →
        PolynomialRingsBoxNs2 a N (ArtinGaloisNs1534.map (MvPolynomial.map σ)) ∧
        MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (wittMvpolyDef_10 σ ArtinGaloisNs1534) (derivative (wittMvpolyDef_10 σ ArtinGaloisNs1534))) ≠ 0 ∧
        MvPolynomial.eval ![wittPrimeDef_28 (σ (z 0)), wittPrimeDef_28 (σ (z 2))] (tensor_liouville_le_lem_2 (wittMvpolyDef_10 σ ArtinGaloisNs1534) (derivative (wittMvpolyDef_10 σ ArtinGaloisNs1534))) ≠ 0 ∧
        wittPrimeDef_28 (σ (z 0)) ≠ 0 ∧ wittPrimeDef_28 (σ m0) ≠ 0 ∧
        ∀ q, MvPolynomial.eval (fun l => σ (z l)) (rho (ArtinGaloisNs1534.map (MvPolynomial.map σ)) (σ m0) q) = 0


def mvpolyPolyMvpolyDef_360 {R : Type} [CommRing R] (G H : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 2) R :=
  Algebra.norm (MvPolynomial (Fin 2) R) (AdjoinRoot.mk G H)

def MvpolyPolyStruct186 : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G H : (MvPolynomial (Fin 2) R)[X]), G.Monic →
    MvPolynomial.map φ (mvpolyPolyMvpolyDef_360 G H) = mvpolyPolyMvpolyDef_360 (G.map (MvPolynomial.map φ)) (H.map (MvPolynomial.map φ))

def IsMvpolyPolyFinrankLePred8 (cr : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G H : (MvPolynomial (Fin 2) (𝓞 F))[X]) (L : ℝ), 0 ≤ L → PolynomialRingsBoxNs2 a N G → H.natDegree ≤ N →
    (∀ i, (H.coeff i).totalDegree ≤ a * N) →
    (∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
    (∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
    ∀ m, Real.log (max 1 (house (((mvpolyPolyMvpolyDef_360 G H).coeff m : 𝓞 F) : F))) ≤ cr a N d * (1 + L)

def deriv_coeff_nat_deg_le_lem_2 {K : Type} [Field K] (u : K[X][X]) : K[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def derivDef_68 {K : Type} [Field K] (G u : K[X][X]) : K[X][X] := derivative G * deriv_coeff_nat_deg_le_lem_2 u - deriv_coeff_nat_deg_le_lem_2 G * derivative u

def DerivIrredStruct2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (G u : K[X][X]), G.Monic → Irreducible G →
    G ∣ derivative G * derivDef_68 G u - u * derivDef_68 G (derivative G) → ∃ c : K, G ∣ u - C (C c) * derivative G

def IsMvpolyPolyFinrankNeZeroPred (ci : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_mvpoly_poly_hyp_52 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    PolynomialRingsBoxNs2 a N ArtinGaloisNs1534 → Data2 a N (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (α₁ : F) (β₁ : F) (h_mvpoly_poly_hyp_52.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ artinGaloisDef E ≤ ci a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (AlgClosureLoc6 p)), ¬ (p : ℤ) ∣ E → polynomialRingsDef_92 a N d < p →
        Irreducible (wittMvpolyDef_10 σ ArtinGaloisNs1534)

def IsMvpolyPolyFinrankNeZeroPred10 (cg : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_mvpoly_poly_hyp_52 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    PolynomialRingsBoxNs2 a N ArtinGaloisNs1534 → Data2 a N (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (α₁ : F) (β₁ : F) (h_mvpoly_poly_hyp_52.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
    (∀ m, Real.log (max 1 (house ((h_mvpoly_poly_hyp_52.coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ artinGaloisDef E ≤ cg a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (AlgClosureLoc6 p)), ¬ (p : ℤ) ∣ E → polynomialRingsDef_92 a N d < p →
        ∀ h : ArtinGaloisNs1316 (AlgClosureLoc6 p), h ∣ tensor_liouville_le_lem_2 (wittMvpolyDef_10 σ ArtinGaloisNs1534) (derivative (wittMvpolyDef_10 σ ArtinGaloisNs1534)) →
          h ∣ tensor_liouville_le_lem_2 (wittMvpolyDef_10 σ ArtinGaloisNs1534) (mvpolyPolyDerivDef_68 (wittMvpolyDef_10 σ ArtinGaloisNs1534) (wittPrimeDef_28 (σ α₁)) (wittPrimeDef_28 (σ β₁)) (h_mvpoly_poly_hyp_52.map (wittPrimeDef_28.comp σ))) →
          h.totalDegree + 2 * N < a * N * (N - 1)

def IsMvpolyPolyFinrankExistsPred46 (cm : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (ArtinGaloisNs1316 F)[X]) (α β : F) (lam : ArtinGaloisNs1316 F), Data2 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    AbcStatement.ht t ≤ cm a N d * mvpolyPolyDiscrDef G α β lam ∨
    ∃ (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_mvpoly_poly_hyp_52 : MvPolynomial (Fin 2) (𝓞 F)) (s' t' : F),
      PolynomialRingsBoxNs2 a N ArtinGaloisNs1534 ∧ Data2 a N (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (α₁ : F) (β₁ : F) (h_mvpoly_poly_hyp_52.map (algebraMap (𝓞 F) F)) ∧
      (∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F))) ≤ cm a N d * mvpolyPolyDiscrDef G α β lam) ∧
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ cm a N d * mvpolyPolyDiscrDef G α β lam ∧
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ cm a N d * mvpolyPolyDiscrDef G α β lam ∧
      (∀ m, Real.log (max 1 (house ((h_mvpoly_poly_hyp_52.coeff m : 𝓞 F) : F))) ≤ cm a N d * mvpolyPolyDiscrDef G α β lam) ∧
      MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 ∧
      MvPolynomial.eval ![1, t'] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 ∧
      (wittMvpolyPolyDef_48 ArtinGaloisNs1534).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧
      AbcStatement.ht t ≤ AbcStatement.ht t' + cm a N d * mvpolyPolyDiscrDef G α β lam ∧
      AbcStatement.ht t' ≤ AbcStatement.ht t + cm a N d * mvpolyPolyDiscrDef G α β lam ∧
      ∀ w : InfinitePlace F, w t' ≤ 2

def IsMvpolyPolyFinrankNeZeroPred4 (matrix_linear_prop_of_prime_lem_26 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (ArtinGaloisNs1534 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s' t' : F) (Λ : ℝ), 0 ≤ Λ → 1 ≤ a → 2 ≤ N → PolynomialRingsBoxNs2 a N ArtinGaloisNs1534 →
    (∀ i m, Real.log (max 1 (house (((ArtinGaloisNs1534.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    MvPolynomial.eval ![0, 1] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 →
    MvPolynomial.eval ![1, t'] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0 →
    (wittMvpolyPolyDef_48 ArtinGaloisNs1534).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 → (∀ w : InfinitePlace F, w t' ≤ 2) →
    ∃ (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F),
      (∀ i, (rho ArtinGaloisNs1534 m0 i).totalDegree ≤ polynomialRingsDef_92 a N d ∧
        (∀ m, Real.log (max 1 (house (((rho ArtinGaloisNs1534 m0 i).coeff m : 𝓞 F) : F))) ≤
          matrix_linear_prop_of_prime_lem_26 a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
        MvPolynomial.eval z (rho ArtinGaloisNs1534 m0 i) = 0) ∧
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ matrix_linear_prop_of_prime_lem_26 a N d * (1 + Λ + Real.log |(discr F : ℝ)|) ∧
      (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤
        wt a l * (AbcStatement.ht t' + matrix_linear_prop_of_prime_lem_26 a N d * (1 + Λ + Real.log |(discr F : ℝ)|))) ∧
      (d : ℝ) * (AbcStatement.ht t' - matrix_linear_prop_of_prime_lem_26 a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ≤ artinGaloisDef (Algebra.norm ℤ (z 0)) ∧
      artinGaloisDef (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (AbcStatement.ht t' + matrix_linear_prop_of_prime_lem_26 a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
      m0 ≠ 0 ∧ z 0 ≠ 0 ∧
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (tensor_liouville_le_lem_2 (wittMvpolyPolyDef_48 ArtinGaloisNs1534) (derivative (wittMvpolyPolyDef_48 ArtinGaloisNs1534))) ≠ 0

def wittSubspaceDef_410 (c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := (c1 a N d + 1) * (matrix_linear_eq_lem_12938 a N d + combinatoricsGraphDef_290 a N d + 1) * (4 * polynomial_rings_ne_zero_lem_12 a N + 4)

def IsWittSubspaceLePred172 (c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ), 1 ≤ a → 2 ≤ N → 1 ≤ d → ∀ (X h lx lE : ℝ), 1 ≤ X →
    ((wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d * (J₀ + Q + 1) : ℕ) : ℝ) * X < h →
    (d : ℝ) * (h - c1 a N d * X) ≤ lx → lx ≤ (d : ℝ) * (h + c1 a N d * X) →
    lE ≤ (matrix_linear_eq_lem_12938 a N d : ℝ) * (1 + c1 a N d * X) + combinatoricsGraphDef_290 a N d * (1 + c1 a N d * X) +
      2 * d * (a * N ^ 2 + 1) * (h + c1 a N d * X) →
    0 < (10 * max a d : ℕ) * h ∧ (J₀ : ℝ) ≤ (10 * max a d : ℕ) * h ∧ (Q : ℝ) * X ≤ (10 * max a d : ℕ) * h ∧
    (Q : ℝ) * (c1 a N d * X) ≤ (10 * max a d : ℕ) * h ∧
    0 ≤ (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * ((10 * max a d : ℕ) * h) = h + c1 a N d * X ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ≤ 1 / 5 ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * a ≤ 1 / 5 ∧
    lx ≤ (10 * max a d : ℕ) * h / 5 ∧
    (d * polynomial_rings_ne_zero_lem_12 a N * ((h + c1 a N d * X) / ((10 * max a d : ℕ) * h)) : ℝ) + 1 / polynomialRingsDef_92 a N d ≤
      (polynomial_rings_ne_zero_lem_12 a N + 1 : ℕ) * (lx / ((10 * max a d : ℕ) * h)) ∧
    lE ≤ polynomialRingsDef_92 a N d * ((10 * max a d : ℕ) * h)


theorem witt_subspace_prop_lem_674 {cm matrix_linear_prop_of_prime_lem_26 cr cg ci c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 : ℕ → ℕ → ℕ → ℕ} (hm : IsMvpolyPolyFinrankExistsPred46 cm) (hq : IsMvpolyPolyFinrankNeZeroPred4 matrix_linear_prop_of_prime_lem_26) (hr : MvpolyPolyStruct186)
    (hs : IsMvpolyPolyFinrankLePred8 cr)
    (h_eq_hyp_8490 : IsMvpolyPolyFinrankExistsPred46 cm → IsMvpolyPolyFinrankNeZeroPred4 matrix_linear_prop_of_prime_lem_26 → CombinatoricsGraphShiftNs c1) (h2 : IsFinrankMatrixLogExistsPred) (hk : DerivIrredStruct2)
    (hg : IsFinrankMatrixLogExistsPred → MvpolyPolyStruct186 → IsMvpolyPolyFinrankLePred8 cr → IsMvpolyPolyFinrankNeZeroPred10 cg) (hw : NatDegStruct38)
    (hi : IsFinrankMatrixLogExistsPred → MvpolyPolyStruct186 → IsMvpolyPolyFinrankLePred8 cr → DerivIrredStruct2 → NatDegStruct38 → IsMvpolyPolyFinrankNeZeroPred ci)
    (h_eq_hyp_9622 : IsMvpolyPolyFinrankNeZeroPred10 cg → IsMvpolyPolyFinrankNeZeroPred ci → IsMvpolyPolyFinrankNeZeroPred12 matrix_linear_eq_lem_12938) (h4 : IsWittSubspaceLePred172 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290)
    (h_step_hyp_6076 : MvpolyPolyStruct186 → IsMvpolyPolyFinrankLePred8 cr → IsMvpolyPolyFinrankNeZeroPred8 combinatoricsGraphDef_290) :
    IsMvpolyPolyDiscrExistsPred8 (wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290) := by
  have h1 := h_eq_hyp_8490 hm hq
  have h3 := h_eq_hyp_9622 (hg h2 hr hs) (hi h2 hr hs hk hw)
  have h5 := h_step_hyp_6076 hr hs
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst h_eq_hyp_6070
  obtain ⟨core_arithmetic_eq_lem_3242, hX1, hXD, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := h1 a N d F hd G α β lam hD s t hst
  have h_step_hyp_33912 : ((wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d * (J₀ + Q + 1) : ℕ) : ℝ) * mvpolyPolyDiscrDef G α β lam < AbcStatement.ht t := h_eq_hyp_6070
  have h_le_hyp_2026 : c1 a N d ≤ wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d * (J₀ + Q + 1) := by
    unfold wittSubspaceDef_410
    calc c1 a N d ≤ c1 a N d + 1 := Nat.le_succ _
      _ ≤ (c1 a N d + 1) * ((matrix_linear_eq_lem_12938 a N d + combinatoricsGraphDef_290 a N d + 1) * (4 * polynomial_rings_ne_zero_lem_12 a N + 4) * (J₀ + Q + 1)) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  have hcR : (c1 a N d : ℝ) * mvpolyPolyDiscrDef G α β lam ≤ ((wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d * (J₀ + Q + 1) : ℕ) : ℝ) * mvpolyPolyDiscrDef G α β lam :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_2026) (by linarith)
  rcases polynomial_rings_eq_of_mvpoly_poly_lem_560 with h_step_hyp_47216 | ⟨ArtinGaloisNs1534, α₁, β₁, h_mvpoly_poly_hyp_52, m0, z, h_step_hyp_46990, h_mem_hyp_750, polyCoeffSumDef_2, h_step_hyp_51656, h_step_hyp_44044, polynomial_rings_eq_lem_148, abs_eq_lem_1044, h_step_hyp_45502, hz, hlo, mvpoly_poly_ideal_exists_lem_42, hm0, h_step_hyp_21172,
    matrix_linear_le_lem_662, hxz⟩
  · exfalso
    linarith
  have hΛ : 0 ≤ (c1 a N d : ℝ) * mvpolyPolyDiscrDef G α β lam := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hL : 0 ≤ AbcStatement.ht t + c1 a N d * mvpolyPolyDiscrDef G α β lam := by linarith
  obtain ⟨E₃, val_fld_2138, h_step_hyp_24206, h_step_hyp_33070⟩ := h3 a N d F hd ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52 _ hΛ h_step_hyp_46990 h_mem_hyp_750 matrix_linear_le_lem_662 polyCoeffSumDef_2 h_step_hyp_51656 h_step_hyp_44044 polynomial_rings_eq_lem_148
  have h_log_hyp_186 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ AbcStatement.ht t + c1 a N d * mvpolyPolyDiscrDef G α β lam := by
    simpa [wt] using hz 0
  have h_log_hyp_204 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ AbcStatement.ht t + c1 a N d * mvpolyPolyDiscrDef G α β lam := by
    simpa [wt] using hz 2
  obtain ⟨E, h_step_hyp_4904, h_step_hyp_13068, h_step_hyp_4140, h_eq_hyp_6414⟩ := h5 a N d F hd ArtinGaloisNs1534 m0 z E₃ _ _ hΛ hL val_fld_2138 h_step_hyp_46990 polyCoeffSumDef_2 abs_eq_lem_1044 h_log_hyp_186 h_log_hyp_204 hm0 h_step_hyp_21172 matrix_linear_le_lem_662 hxz
    (fun q => (h_step_hyp_45502 q).2.2)
  obtain ⟨h_lt_hyp_600, h_lt_hyp_1466, h_le_hyp_3318, matrix_linear_eq_lem_12664, h_le_hyp_8702, h_step_hyp_53892, h_log_hyp_144, h_step_hyp_2296, h_step_hyp_15620, h_finrank_eq_hyp_24, h_step_hyp_20816⟩ :=
    h4 a N d J₀ Q hD.a1 hD.N2 core_arithmetic_eq_lem_3242 (mvpolyPolyDiscrDef G α β lam) (AbcStatement.ht t) (artinGaloisDef (Algebra.norm ℤ (z 0))) (artinGaloisDef E) hX1 h_step_hyp_33912 hlo mvpoly_poly_ideal_exists_lem_42
      (by linarith)
  generalize ((10 * max a d : ℕ) : ℝ) * AbcStatement.ht t = J at *
  generalize (AbcStatement.ht t + c1 a N d * mvpolyPolyDiscrDef G α β lam) / J = τ at *
  refine ⟨J, ArtinGaloisNs1534, m0, z, τ, E, h_lt_hyp_1466, ?_, h_le_hyp_8702, ?_, ?_, h_step_hyp_15620, h_finrank_eq_hyp_24, h_step_hyp_4904, h_step_hyp_20816, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)) h_le_hyp_3318
  · intro l
    constructor
    · calc Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (AbcStatement.ht t + c1 a N d * mvpolyPolyDiscrDef G α β lam) := hz l
        _ = _ := by linear_combination (-(wt a l)) * h_step_hyp_53892
    · fin_cases l <;> simp [wt] <;> linarith
  · intro i
    refine ⟨(h_step_hyp_45502 i).1, fun m => ?_, (h_step_hyp_45502 i).2.2⟩
    exact le_trans (mul_le_mul_of_nonneg_left ((h_step_hyp_45502 i).2.1 m) (Nat.cast_nonneg Q)) matrix_linear_eq_lem_12664
  · intro p _ σ h_not_hyp_164 hkp
    obtain ⟨h_eq_zero_hyp_70, h_step_hyp_50438, h_ne_zero_hyp_486, hx', hm', h_sum_hyp_324⟩ := h_eq_hyp_6414 p σ h_not_hyp_164
    have hp3 : ¬ (p : ℤ) ∣ E₃ := fun h => h_not_hyp_164 (dvd_trans h h_step_hyp_13068)
    exact ⟨_, _, _, h_eq_zero_hyp_70, h_step_hyp_33070 p σ hp3 hkp, h_step_hyp_50438, h_ne_zero_hyp_486, hx', hm', h_sum_hyp_324⟩

end Arithmetic2.D
