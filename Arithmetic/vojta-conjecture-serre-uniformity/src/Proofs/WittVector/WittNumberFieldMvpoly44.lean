import Proofs.WittVector.WittNumberFieldMvpoly43
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly123
import Proofs.NumberField.NumberFieldFinrankLog39

noncomputable section
namespace aux_sym_5167.AuxNs4750.AuxNs3829
open NumberField Polynomial aux_sym_4249 IsDedekindDomain Module
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open D (aux_sym_7609)
open aux_sym_349 (aux_sym_2211)
open aux_sym_10058 (aux_sym_7889 aux_sym_4393 auxDef_7476)
open AuxNs5932 (aux_sym_4014 AuxStruct209 aux_sym_42)

def numberFieldFinrankIdealDef_3 {F : Type} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def AuxNs400 : Prop := ∀ (a N l : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X]) (s t : F),
  AuxStruct29 a N l G → Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → aux_sym_7609 G t s = 0 →
  ∃ (aux_sym_5294 : (𝓞 F)[X][X]) (j : ℕ) (s' : F), AuxNs38 a N aux_sym_5294 ∧ AuxStruct29 a N 0 (up aux_sym_5294) ∧
    Irreducible ((up aux_sym_5294).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) ∧
    aux_sym_5701 aux_sym_5294 (aux_sym_363 a N 1 ^ 3 * (auxDef_168 G + Real.log (l + 1) + aux_sym_7889 F)) ∧
    aux_sym_7609 (up aux_sym_5294) (t + j) s' = 0 ∧ j ≤ finrank ℚ F ∧ ∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ (t + j)‖

def AuxNs4832 : Prop := ∀ (m : ℕ) (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (t : F)
  (Y : ℝ), 1 ≤ m → (∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ t‖) → (∀ v ∉ S, v.valuation F t ≤ 1) →
  aux_sym_7889 F + numberFieldFinrankIdealDef_3 S ≤ Y →
  ∃ x w u1 aux_sym_8753 m0 : 𝓞 F, (x : F) = t * (w : F) ^ m ∧ x ≠ 0 ∧ w ≠ 0 ∧ m0 ≠ 0 ∧ m0 = u1 * x + aux_sym_8753 * w ∧
    aux_sym_2211 x ≤ aux_sym_4157.ht t + 10 * m * Y ∧ m * aux_sym_2211 w ≤ aux_sym_4157.ht t + 10 * m * Y ∧ aux_sym_2211 u1 ≤ aux_sym_4157.ht t + 10 * m * Y ∧
    aux_sym_2211 aux_sym_8753 ≤ aux_sym_4157.ht t + 10 * m * Y ∧ aux_sym_2211 m0 ≤ 10 * m * Y ∧ aux_sym_4157.ht t - 1 ≤ aux_sym_4393 x

def numberFieldPolyRingHomDef_3 : Prop := ∀ (n N : ℕ) (F : Type) [Field F] [NumberField F] (A B : (𝓞 F)[X]) (L : ℝ),
  A ≠ 0 → A.natDegree ≤ n → B.natDegree ≤ n → (∀ j, aux_sym_2211 (A.coeff j) ≤ L) → (∀ j, aux_sym_2211 (B.coeff j) ≤ L) →
  (∀ h : F[X], h ∣ A.map (algebraMap (𝓞 F) F) → h ∣ B.map (algebraMap (𝓞 F) F) → h.natDegree + N < A.natDegree) →
  ∃ E : 𝓞 F, E ≠ 0 ∧ aux_sym_2211 E ≤ 50 * (n + 1) ^ 2 * (1 + L) ∧ ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), φ E ≠ 0 →
    A.map φ ≠ 0 ∧ ∀ h : K[X], h ∣ A.map φ → h ∣ B.map φ → h.natDegree + N < (A.map φ).natDegree

def AuxNs4666 : Prop := ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (aux_sym_5294 : (𝓞 F)[X][X]) (Λ : ℝ),
  1 ≤ a → 2 ≤ N → AuxNs38 a N aux_sym_5294 → aux_sym_5701 aux_sym_5294 Λ →
  Irreducible ((up aux_sym_5294).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
  ∃ E : 𝓞 F, E ≠ 0 ∧ aux_sym_2211 E ≤ aux_sym_363 a N 1 ^ 10 * (1 + Λ) ∧ ∀ (p : ℕ) [Fact p.Prime] (φ : 𝓞 F →+* aux_sym_7932 p),
    φ E ≠ 0 → N < p → Irreducible (aux_sym_5294.map (mapRingHom φ))

def AuxNs6688 : Prop := ∀ (a N l : ℕ) (F : Type) [Field F] [NumberField F] (aux_sym_5294 : (𝓞 F)[X][X]) (m0 : 𝓞 F)
  (z : Fin 5 → 𝓞 F) (Λ L : ℝ), AuxNs38 a N aux_sym_5294 → AuxStruct29 a N l (up aux_sym_5294) →
  Irreducible ((up aux_sym_5294).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → aux_sym_5701 aux_sym_5294 Λ → Real.log (l + 1) ≤ Λ →
  aux_sym_2211 m0 ≤ Λ → aux_sym_2211 (z 0) ≤ L → 2 * N * aux_sym_2211 (z 2) ≤ L → z 0 ≠ 0 → z 2 ≠ 0 → m0 ≠ 0 →
  (aux_sym_2804 (up aux_sym_5294) (derivative (up aux_sym_5294))).eval ((z 0 : F) / (z 2 : F) ^ (2 * N)) ≠ 0 →
  (∀ q, MvPolynomial.eval z (aux_sym_7793 a N aux_sym_5294 m0 q) = 0) →
  ∃ M : 𝓞 F, M ≠ 0 ∧ aux_sym_2211 M ≤ aux_sym_363 a N 1 ^ 12 * (1 + Λ) + aux_sym_363 a N 1 * L ∧
    ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (aux_sym_7932 p)), IsUnit (σ M) → N < p →
      aux_sym_8606 a N l p (aux_sym_5294.map (mapRingHom σ)) (σ m0) fun i => σ (z i)

def AuxNs166 : Prop := ∀ (a N l Q : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X])
  (S : Finset (HeightOneSpectrum (𝓞 F))) (s t : F) (T : ℝ), 0 ≤ T →
    (∀ J, T ≤ J → auxDef_7476 F (Fin 5) (Fin 2) 2 1 (aux_sym_1615 a N) Q J) → AuxStruct29 a N l G →
    Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → aux_sym_7609 G t s = 0 →
    (∀ v ∉ S, v.valuation F t ≤ 1) →
    aux_sym_4157.ht t ≤ aux_sym_363 a N 1 ^ 18 * (Q + 1) * (auxDef_168 G + Real.log (l + 1) + aux_sym_7889 F + numberFieldFinrankIdealDef_3 S) + T

def AuxNs1290 : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* aux_sym_4014) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (Ω : Type) [Field Ω] [Algebra aux_sym_4014 Ω] (x y : Ω), G.totalDegree ≤ δ → (∀ m, aux_sym_4157.ht (G.coeff m) ≤ H) →
    AuxNs6245 (MvPolynomial.map i G) x y →
    ∃ (M : AuxNs5932.AuxNs400 K δ ((δ + 2) ^ 22 * (H + aux_sym_7889 K))) (C : AuxStruct209 Ω) (κ : ℕ) (a₀ : 𝓞 K), κ ≤ δ ∧
      a₀ ≠ 0 ∧ aux_sym_2211 a₀ ≤ (δ + 2) ^ 22 * (H + aux_sym_7889 K) ∧ C.t = x - κ * y ∧
      M.AuxNs4317 i C (algebraMap aux_sym_4014 Ω (i a₀) * y) ∧ aux_sym_953 M.g M.g.natDegree ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → aux_sym_42 (RingHom.id K) (P 0 - κ * P 1) (a₀ * P 1) M.g = 0

def AuxNs5662 : Prop := AuxNs5932.AuxNs6724 → AuxNs5932.numberFieldRingHomAlgHomDef_20 → AuxNs5932.numberFieldMvpolyRingHomDef_3 → AuxNs1290 →
  auxDef_85 → AuxNs3519 → AuxNs166 → numberFieldDef_30 → AuxNs1421

end aux_sym_5167.AuxNs4750.AuxNs3829
