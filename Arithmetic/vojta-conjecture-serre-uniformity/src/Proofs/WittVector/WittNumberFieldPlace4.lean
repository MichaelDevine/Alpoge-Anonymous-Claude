import Proofs.Polynomial.PolyPrimeNorm

noncomputable section
namespace aux_sym_5167.D
open NumberField Polynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

def numberFieldLogDef_18 {F : Type} [Field F] [NumberField F] (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F) : ℝ :=
  1 + coeffSumDef G + aux_sym_4157.ht α + aux_sym_4157.ht β + mvpolyCoeffSumDef lam + Real.log |(discr F : ℝ)|

abbrev numberFieldMvpolyAlgHomDef_10 {F : Type} [Field F] [NumberField F] (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (AuxStruct153 F)[X] :=
  aux_sym_5294.map (MvPolynomial.map (algebraMap (𝓞 F) F))

abbrev wittNumberFieldMvpolyDef_8 {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (aux_sym_7932 p))
    (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (AuxStruct153 (aux_sym_7932 p))[X] :=
  (aux_sym_5294.map (MvPolynomial.map σ)).map (MvPolynomial.map aux_decl_983)

def AuxNs3742 (c1 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F), AuxStruct29 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    1 ≤ d ∧ 1 ≤ numberFieldLogDef_18 G α β lam ∧ 1 + Real.log |(discr F : ℝ)| ≤ numberFieldLogDef_18 G α β lam ∧
    (aux_sym_4157.ht t ≤ c1 a N d * numberFieldLogDef_18 G α β lam ∨
     ∃ (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_step_20242 : MvPolynomial (Fin 2) (𝓞 F)) (m0 : 𝓞 F)
       (z : Fin 5 → 𝓞 F),
      AuxNs6769 a N aux_sym_5294 ∧ AuxStruct29 a N (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (α₁ : F) (β₁ : F) (h_step_20242.map (algebraMap (𝓞 F) F)) ∧
      (∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ c1 a N d * numberFieldLogDef_18 G α β lam) ∧
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ c1 a N d * numberFieldLogDef_18 G α β lam ∧
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ c1 a N d * numberFieldLogDef_18 G α β lam ∧
      (∀ m, Real.log (max 1 (house ((h_step_20242.coeff m : 𝓞 F) : F))) ≤ c1 a N d * numberFieldLogDef_18 G α β lam) ∧
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ c1 a N d * numberFieldLogDef_18 G α β lam ∧
      (∀ i, (aux_sym_7793 aux_sym_5294 m0 i).totalDegree ≤ aux_sym_825 a N d ∧
        (∀ m, Real.log (max 1 (house (((aux_sym_7793 aux_sym_5294 m0 i).coeff m : 𝓞 F) : F))) ≤ c1 a N d * numberFieldLogDef_18 G α β lam) ∧
        MvPolynomial.eval z (aux_sym_7793 aux_sym_5294 m0 i) = 0) ∧
      (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (aux_sym_4157.ht t + c1 a N d * numberFieldLogDef_18 G α β lam)) ∧
      (d : ℝ) * (aux_sym_4157.ht t - c1 a N d * numberFieldLogDef_18 G α β lam) ≤ aux_sym_17 (Algebra.norm ℤ (z 0)) ∧
      aux_sym_17 (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (aux_sym_4157.ht t + c1 a N d * numberFieldLogDef_18 G α β lam) ∧
      m0 ≠ 0 ∧ z 0 ≠ 0 ∧
      MvPolynomial.eval ![0, 1] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 ∧
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0)

def numberFieldMatrixFinrankDef : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) (𝓞 F)) (l : ℝ), 0 ≤ l →
    (∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l) →
    ∃ E : ℤ, E ≠ 0 ∧ aux_sym_17 E ≤ (d : ℝ) * (m + n) * (l + Real.log (m + n + 1)) ∧
      ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), (E : K) ≠ 0 →
        (A.map (algebraMap (𝓞 F) F)).rank ≤ (A.map φ).rank

def wittNumberFieldMvpolyDef_21 (aux_sym_10146 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_step_20242 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    AuxNs6769 a N aux_sym_5294 → AuxStruct29 a N (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (α₁ : F) (β₁ : F) (h_step_20242.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
    (∀ m, Real.log (max 1 (house ((h_step_20242.coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ aux_sym_17 E ≤ aux_sym_10146 a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (aux_sym_7932 p)), ¬ (p : ℤ) ∣ E → aux_sym_825 a N d < p →
        MvpolyStruct3 a N (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) (aux_decl_983 (σ α₁)) (aux_decl_983 (σ β₁)) (h_step_20242.map (aux_decl_983.comp σ))

def numberFieldDef_182 (aux_sym_4544 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (E₃ : ℤ) (Λ L : ℝ), 0 ≤ Λ → 0 ≤ L → E₃ ≠ 0 →
    AuxNs6769 a N aux_sym_5294 → (∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ Λ →
    Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ L → Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ L →
    m0 ≠ 0 → z 0 ≠ 0 →
    MvPolynomial.eval ![0, 1] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 →
    MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 →
    (∀ q, MvPolynomial.eval z (aux_sym_7793 aux_sym_5294 m0 q) = 0) →
    ∃ E : ℤ, E ≠ 0 ∧ E₃ ∣ E ∧ aux_sym_17 E ≤ aux_sym_17 E₃ + aux_sym_4544 a N d * (1 + Λ) + 2 * d * (a * N ^ 2 + 1) * L ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (aux_sym_7932 p)), ¬ (p : ℤ) ∣ E →
        AuxNs6769 a N (aux_sym_5294.map (MvPolynomial.map σ)) ∧
        MvPolynomial.eval ![0, 1] (aux_sym_81 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) (derivative (wittNumberFieldMvpolyDef_8 σ aux_sym_5294))) ≠ 0 ∧
        MvPolynomial.eval ![aux_decl_983 (σ (z 0)), aux_decl_983 (σ (z 2))] (aux_sym_81 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) (derivative (wittNumberFieldMvpolyDef_8 σ aux_sym_5294))) ≠ 0 ∧
        aux_decl_983 (σ (z 0)) ≠ 0 ∧ aux_decl_983 (σ m0) ≠ 0 ∧
        ∀ q, MvPolynomial.eval (fun l => σ (z l)) (aux_sym_7793 (aux_sym_5294.map (MvPolynomial.map σ)) (σ m0) q) = 0


def mvpolyNormDef_2 {R : Type} [CommRing R] (G H : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 2) R :=
  Algebra.norm (MvPolynomial (Fin 2) R) (AdjoinRoot.mk G H)

def mvpolyPolyRingHomDef_10 : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G H : (MvPolynomial (Fin 2) R)[X]), G.Monic →
    MvPolynomial.map φ (mvpolyNormDef_2 G H) = mvpolyNormDef_2 (G.map (MvPolynomial.map φ)) (H.map (MvPolynomial.map φ))

def numberFieldMvpolyPolyDef_12 (cr : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G H : (MvPolynomial (Fin 2) (𝓞 F))[X]) (L : ℝ), 0 ≤ L → AuxNs6769 a N G → H.natDegree ≤ N →
    (∀ i, (H.coeff i).totalDegree ≤ a * N) →
    (∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
    (∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
    ∀ m, Real.log (max 1 (house (((mvpolyNormDef_2 G H).coeff m : 𝓞 F) : F))) ≤ cr a N d * (1 + L)

def aux_sym_3391 {K : Type} [Field K] (u : K[X][X]) : K[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def aux_decl_696 {K : Type} [Field K] (G u : K[X][X]) : K[X][X] := derivative G * aux_sym_3391 u - aux_sym_3391 G * derivative u

def polyDef_212 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (G u : K[X][X]), G.Monic → Irreducible G →
    G ∣ derivative G * aux_decl_696 G u - u * aux_decl_696 G (derivative G) → ∃ c : K, G ∣ u - C (C c) * derivative G

def wittNumberFieldMvpolyDef (ci : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_step_20242 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    AuxNs6769 a N aux_sym_5294 → AuxStruct29 a N (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (α₁ : F) (β₁ : F) (h_step_20242.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ aux_sym_17 E ≤ ci a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (aux_sym_7932 p)), ¬ (p : ℤ) ∣ E → aux_sym_825 a N d < p →
        Irreducible (wittNumberFieldMvpolyDef_8 σ aux_sym_5294)

def wittNumberFieldMvpolyDef_18 (cg : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_step_20242 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    AuxNs6769 a N aux_sym_5294 → AuxStruct29 a N (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (α₁ : F) (β₁ : F) (h_step_20242.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
    (∀ m, Real.log (max 1 (house ((h_step_20242.coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ aux_sym_17 E ≤ cg a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (aux_sym_7932 p)), ¬ (p : ℤ) ∣ E → aux_sym_825 a N d < p →
        ∀ h : AuxStruct153 (aux_sym_7932 p), h ∣ aux_sym_81 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) (derivative (wittNumberFieldMvpolyDef_8 σ aux_sym_5294)) →
          h ∣ aux_sym_81 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) (aux_sym_9992 (wittNumberFieldMvpolyDef_8 σ aux_sym_5294) (aux_decl_983 (σ α₁)) (aux_decl_983 (σ β₁)) (h_step_20242.map (aux_decl_983.comp σ))) →
          h.totalDegree + 2 * N < a * N * (N - 1)

def numberFieldPlaceMvpolyDef_15 (cm : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F), AuxStruct29 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    aux_sym_4157.ht t ≤ cm a N d * numberFieldLogDef_18 G α β lam ∨
    ∃ (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_step_20242 : MvPolynomial (Fin 2) (𝓞 F)) (s' t' : F),
      AuxNs6769 a N aux_sym_5294 ∧ AuxStruct29 a N (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (α₁ : F) (β₁ : F) (h_step_20242.map (algebraMap (𝓞 F) F)) ∧
      (∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ cm a N d * numberFieldLogDef_18 G α β lam) ∧
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ cm a N d * numberFieldLogDef_18 G α β lam ∧
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ cm a N d * numberFieldLogDef_18 G α β lam ∧
      (∀ m, Real.log (max 1 (house ((h_step_20242.coeff m : 𝓞 F) : F))) ≤ cm a N d * numberFieldLogDef_18 G α β lam) ∧
      MvPolynomial.eval ![0, 1] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 ∧
      MvPolynomial.eval ![1, t'] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 ∧
      (numberFieldMvpolyAlgHomDef_10 aux_sym_5294).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧
      aux_sym_4157.ht t ≤ aux_sym_4157.ht t' + cm a N d * numberFieldLogDef_18 G α β lam ∧
      aux_sym_4157.ht t' ≤ aux_sym_4157.ht t + cm a N d * numberFieldLogDef_18 G α β lam ∧
      ∀ w : InfinitePlace F, w t' ≤ 2

def numberFieldPlaceMvpolyDef_20 (aux_sym_8218 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s' t' : F) (Λ : ℝ), 0 ≤ Λ → 1 ≤ a → 2 ≤ N → AuxNs6769 a N aux_sym_5294 →
    (∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    MvPolynomial.eval ![0, 1] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 →
    MvPolynomial.eval ![1, t'] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 →
    (numberFieldMvpolyAlgHomDef_10 aux_sym_5294).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 → (∀ w : InfinitePlace F, w t' ≤ 2) →
    ∃ (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F),
      (∀ i, (aux_sym_7793 aux_sym_5294 m0 i).totalDegree ≤ aux_sym_825 a N d ∧
        (∀ m, Real.log (max 1 (house (((aux_sym_7793 aux_sym_5294 m0 i).coeff m : 𝓞 F) : F))) ≤
          aux_sym_8218 a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
        MvPolynomial.eval z (aux_sym_7793 aux_sym_5294 m0 i) = 0) ∧
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ aux_sym_8218 a N d * (1 + Λ + Real.log |(discr F : ℝ)|) ∧
      (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤
        wt a l * (aux_sym_4157.ht t' + aux_sym_8218 a N d * (1 + Λ + Real.log |(discr F : ℝ)|))) ∧
      (d : ℝ) * (aux_sym_4157.ht t' - aux_sym_8218 a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ≤ aux_sym_17 (Algebra.norm ℤ (z 0)) ∧
      aux_sym_17 (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (aux_sym_4157.ht t' + aux_sym_8218 a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
      m0 ≠ 0 ∧ z 0 ≠ 0 ∧
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0

def auxDef_4765 (c1 aux_sym_10146 aux_sym_4544 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := (c1 a N d + 1) * (aux_sym_10146 a N d + aux_sym_4544 a N d + 1) * (4 * aux_decl_457 a N + 4)

def auxDef_11619 (c1 aux_sym_10146 aux_sym_4544 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ), 1 ≤ a → 2 ≤ N → 1 ≤ d → ∀ (X h lx lE : ℝ), 1 ≤ X →
    ((auxDef_4765 c1 aux_sym_10146 aux_sym_4544 a N d * (J₀ + Q + 1) : ℕ) : ℝ) * X < h →
    (d : ℝ) * (h - c1 a N d * X) ≤ lx → lx ≤ (d : ℝ) * (h + c1 a N d * X) →
    lE ≤ (aux_sym_10146 a N d : ℝ) * (1 + c1 a N d * X) + aux_sym_4544 a N d * (1 + c1 a N d * X) +
      2 * d * (a * N ^ 2 + 1) * (h + c1 a N d * X) →
    0 < (10 * max a d : ℕ) * h ∧ (J₀ : ℝ) ≤ (10 * max a d : ℕ) * h ∧ (Q : ℝ) * X ≤ (10 * max a d : ℕ) * h ∧
    (Q : ℝ) * (c1 a N d * X) ≤ (10 * max a d : ℕ) * h ∧
    0 ≤ (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * ((10 * max a d : ℕ) * h) = h + c1 a N d * X ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ≤ 1 / 5 ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * a ≤ 1 / 5 ∧
    lx ≤ (10 * max a d : ℕ) * h / 5 ∧
    (d * aux_decl_457 a N * ((h + c1 a N d * X) / ((10 * max a d : ℕ) * h)) : ℝ) + 1 / aux_sym_825 a N d ≤
      (aux_decl_457 a N + 1 : ℕ) * (lx / ((10 * max a d : ℕ) * h)) ∧
    lE ≤ aux_sym_825 a N d * ((10 * max a d : ℕ) * h)


theorem aux_lem_22041 {cm aux_sym_8218 cr cg ci c1 aux_sym_10146 aux_sym_4544 : ℕ → ℕ → ℕ → ℕ} (hm : numberFieldPlaceMvpolyDef_15 cm) (hq : numberFieldPlaceMvpolyDef_20 aux_sym_8218) (hr : mvpolyPolyRingHomDef_10)
    (hs : numberFieldMvpolyPolyDef_12 cr)
    (h_step_48525 : numberFieldPlaceMvpolyDef_15 cm → numberFieldPlaceMvpolyDef_20 aux_sym_8218 → AuxNs3742 c1) (h2 : numberFieldMatrixFinrankDef) (hk : polyDef_212)
    (hg : numberFieldMatrixFinrankDef → mvpolyPolyRingHomDef_10 → numberFieldMvpolyPolyDef_12 cr → wittNumberFieldMvpolyDef_18 cg) (hw : polyDef_215)
    (hi : numberFieldMatrixFinrankDef → mvpolyPolyRingHomDef_10 → numberFieldMvpolyPolyDef_12 cr → polyDef_212 → polyDef_215 → wittNumberFieldMvpolyDef ci)
    (h_step_54981 : wittNumberFieldMvpolyDef_18 cg → wittNumberFieldMvpolyDef ci → wittNumberFieldMvpolyDef_21 aux_sym_10146) (h4 : auxDef_11619 c1 aux_sym_10146 aux_sym_4544)
    (h_step_5302 : mvpolyPolyRingHomDef_10 → numberFieldMvpolyPolyDef_12 cr → numberFieldDef_182 aux_sym_4544) :
    wittNumberFieldMvpolyDef_13 (auxDef_4765 c1 aux_sym_10146 aux_sym_4544) := by
  have h1 := h_step_48525 hm hq
  have h3 := h_step_54981 (hg h2 hr hs) (hi h2 hr hs hk hw)
  have h5 := h_step_5302 hr hs
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst h_step_34892
  obtain ⟨aux_sym_1538, hX1, hXD, aux_sym_4595⟩ := h1 a N d F hd G α β lam hD s t hst
  have h_step_29876 : ((auxDef_4765 c1 aux_sym_10146 aux_sym_4544 a N d * (J₀ + Q + 1) : ℕ) : ℝ) * numberFieldLogDef_18 G α β lam < aux_sym_4157.ht t := h_step_34892
  have h_step_7475 : c1 a N d ≤ auxDef_4765 c1 aux_sym_10146 aux_sym_4544 a N d * (J₀ + Q + 1) := by
    unfold auxDef_4765
    calc c1 a N d ≤ c1 a N d + 1 := Nat.le_succ _
      _ ≤ (c1 a N d + 1) * ((aux_sym_10146 a N d + aux_sym_4544 a N d + 1) * (4 * aux_decl_457 a N + 4) * (J₀ + Q + 1)) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  have hcR : (c1 a N d : ℝ) * numberFieldLogDef_18 G α β lam ≤ ((auxDef_4765 c1 aux_sym_10146 aux_sym_4544 a N d * (J₀ + Q + 1) : ℕ) : ℝ) * numberFieldLogDef_18 G α β lam :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_7475) (by linarith)
  rcases aux_sym_4595 with h_step_41736 | ⟨aux_sym_5294, α₁, β₁, h_step_20242, m0, z, h_step_41516, h_step_9309, aux_sym_4071, h_step_45747, h_step_38914, aux_sym_446, aux_sym_7610, h_step_40165, hz, hlo, aux_sym_10764, hm0, h_step_18726,
    aux_sym_3145, hxz⟩
  · exfalso
    linarith
  have hΛ : 0 ≤ (c1 a N d : ℝ) * numberFieldLogDef_18 G α β lam := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hL : 0 ≤ aux_sym_4157.ht t + c1 a N d * numberFieldLogDef_18 G α β lam := by linarith
  obtain ⟨E₃, aux_sym_3652, h_step_21444, h_step_29144⟩ := h3 a N d F hd aux_sym_5294 α₁ β₁ h_step_20242 _ hΛ h_step_41516 h_step_9309 aux_sym_3145 aux_sym_4071 h_step_45747 h_step_38914 aux_sym_446
  have h_step_19906 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ aux_sym_4157.ht t + c1 a N d * numberFieldLogDef_18 G α β lam := by
    simpa [wt] using hz 0
  have h_step_21560 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ aux_sym_4157.ht t + c1 a N d * numberFieldLogDef_18 G α β lam := by
    simpa [wt] using hz 2
  obtain ⟨E, h_step_4308, h_step_11519, h_step_3645, h_step_36968⟩ := h5 a N d F hd aux_sym_5294 m0 z E₃ _ _ hΛ hL aux_sym_3652 h_step_41516 aux_sym_4071 aux_sym_7610 h_step_19906 h_step_21560 hm0 h_step_18726 aux_sym_3145 hxz
    (fun q => (h_step_40165 q).2.2)
  obtain ⟨h_step_15765, h_step_35628, h_step_12133, aux_sym_9943, h_step_31128, h_step_47702, h_step_14453, h_step_1968, h_step_13788, h_step_33369, h_step_18418⟩ :=
    h4 a N d J₀ Q hD.a1 hD.N2 aux_sym_1538 (numberFieldLogDef_18 G α β lam) (aux_sym_4157.ht t) (aux_sym_17 (Algebra.norm ℤ (z 0))) (aux_sym_17 E) hX1 h_step_29876 hlo aux_sym_10764
      (by linarith)
  generalize ((10 * max a d : ℕ) : ℝ) * aux_sym_4157.ht t = J at *
  generalize (aux_sym_4157.ht t + c1 a N d * numberFieldLogDef_18 G α β lam) / J = τ at *
  refine ⟨J, aux_sym_5294, m0, z, τ, E, h_step_35628, ?_, h_step_31128, ?_, ?_, h_step_13788, h_step_33369, h_step_4308, h_step_18418, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)) h_step_12133
  · intro l
    constructor
    · calc Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (aux_sym_4157.ht t + c1 a N d * numberFieldLogDef_18 G α β lam) := hz l
        _ = _ := by linear_combination (-(wt a l)) * h_step_47702
    · fin_cases l <;> simp [wt] <;> linarith
  · intro i
    refine ⟨(h_step_40165 i).1, fun m => ?_, (h_step_40165 i).2.2⟩
    exact le_trans (mul_le_mul_of_nonneg_left ((h_step_40165 i).2.1 m) (Nat.cast_nonneg Q)) aux_sym_9943
  · intro p _ σ h_step_41104 hkp
    obtain ⟨h_step_22821, h_step_44633, h_step_14128, hx', hm', h_step_49645⟩ := h_step_36968 p σ h_step_41104
    have hp3 : ¬ (p : ℤ) ∣ E₃ := fun h => h_step_41104 (dvd_trans h h_step_11519)
    exact ⟨_, _, _, h_step_22821, h_step_29144 p σ hp3 hkp, h_step_44633, h_step_14128, hx', hm', h_step_49645⟩

end aux_sym_5167.D
