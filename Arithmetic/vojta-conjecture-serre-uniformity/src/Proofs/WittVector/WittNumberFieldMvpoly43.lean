import Proofs.WittVector.WittNumberFieldMvpolyDefs

noncomputable section
namespace aux_sym_5167.AuxNs4750
open NumberField Polynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 IsDedekindDomain
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open D (aux_decl_560 aux_decl_983 aux_sym_825 aux_sym_7609)
open aux_sym_349 (aux_sym_2211)

def aux_sym_363 (a N d : ℕ) : ℝ := 30 * a * N ^ 2 * d

section
variable {F : Type} [Field F] [NumberField F]
def aux_sym_5701 (G : (𝓞 F)[X][X]) (Λ : ℝ) : Prop := ∀ i j, aux_sym_2211 ((G.coeff i).coeff j) ≤ Λ
abbrev up (G : (𝓞 F)[X][X]) : F[X][X] := G.map (mapRingHom (algebraMap (𝓞 F) F))
end

def AuxNs400 : Prop := ∀ (a N l d : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X]) (s t : F),
  Module.finrank ℚ F = d → AuxStruct29 a N l G → Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
  aux_sym_7609 G t s = 0 →
  ∃ (aux_sym_5294 : (𝓞 F)[X][X]) (l' j : ℕ) (s' : F), AuxNs38 a N aux_sym_5294 ∧ AuxStruct29 a N l' (up aux_sym_5294) ∧
    Irreducible ((up aux_sym_5294).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) ∧
    aux_sym_5701 aux_sym_5294 (aux_sym_363 a N d ^ 3 * (1 + auxDef_168 G)) ∧ Real.log (l' + 1) ≤ Real.log (l + 1) + aux_sym_363 a N d * (1 + auxDef_168 G) ∧
    aux_sym_7609 (up aux_sym_5294) (t + j) s' = 0 ∧ j ≤ d ∧ ∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ (t + j)‖

def AuxNs4832 : Prop := ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (t : F)
  (Y : ℝ), Module.finrank ℚ F = d → 1 ≤ m → (∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ t‖) → (∀ v ∉ S, v.valuation F t ≤ 1) →
  1 + Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) ≤ Y →
  ∃ x w u1 aux_sym_8753 m0 : 𝓞 F, (x : F) = t * (w : F) ^ m ∧ x ≠ 0 ∧ w ≠ 0 ∧ m0 ≠ 0 ∧ m0 = u1 * x + aux_sym_8753 * w ∧
    aux_sym_2211 x ≤ aux_sym_4157.ht t + (10 * m * d) ^ 3 * Y ∧ m * aux_sym_2211 w ≤ aux_sym_4157.ht t + (10 * m * d) ^ 3 * Y ∧
    aux_sym_2211 u1 ≤ aux_sym_4157.ht t + (10 * m * d) ^ 3 * Y ∧ aux_sym_2211 aux_sym_8753 ≤ aux_sym_4157.ht t + (10 * m * d) ^ 3 * Y ∧
    aux_sym_2211 m0 ≤ (10 * m * d) ^ 3 * Y ∧ d * (aux_sym_4157.ht t - 1) ≤ aux_sym_17 (Algebra.norm ℤ x)

def AuxNs6181 : Prop := ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (aux_sym_5294 : (𝓞 F)[X][X]) (s t : F)
  (x w u1 aux_sym_8753 m0 : 𝓞 F) (Λ L : ℝ), 1 ≤ a → 2 ≤ N → AuxNs38 a N aux_sym_5294 → aux_sym_5701 aux_sym_5294 Λ → aux_sym_7609 (up aux_sym_5294) t s = 0 →
  (x : F) = t * (w : F) ^ (2 * N) → m0 = u1 * x + aux_sym_8753 * w → aux_sym_2211 x ≤ L → 2 * N * aux_sym_2211 w ≤ L → aux_sym_2211 m0 ≤ Λ →
  ∃ y : 𝓞 F, aux_sym_2211 y ≤ a * L + Λ + aux_sym_363 a N 1 ∧ ∀ q, (aux_sym_7793 a N aux_sym_5294 m0 q).totalDegree ≤ 2 * a * N ^ 2 ∧
    (∀ μ, aux_sym_2211 ((aux_sym_7793 a N aux_sym_5294 m0 q).coeff μ) ≤ Λ + aux_sym_363 a N 1) ∧
    MvPolynomial.eval ![x, y, w, u1, aux_sym_8753] (aux_sym_7793 a N aux_sym_5294 m0 q) = 0

def AuxNs1095 : Prop := ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (aux_sym_5294 H : (𝓞 F)[X][X]) (Λ : ℝ),
  1 ≤ a → 2 ≤ N → AuxNs38 a N aux_sym_5294 → H.natDegree ≤ N → (∀ i, (H.coeff i).natDegree ≤ a * (N - i)) → aux_sym_5701 aux_sym_5294 Λ → aux_sym_5701 H Λ →
  (aux_sym_2804 aux_sym_5294 H).natDegree ≤ a * N ^ 2 ∧ ∀ j, aux_sym_2211 ((aux_sym_2804 aux_sym_5294 H).coeff j) ≤ aux_sym_363 a N 1 ^ 4 * (1 + Λ)

def AuxNs1919 : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (A : (𝓞 F)[X]) (t : F) (L : ℝ), A ≠ 0 →
  A.natDegree ≤ n → (∀ j, aux_sym_2211 (A.coeff j) ≤ L) → (A.map (algebraMap (𝓞 F) F)).eval t = 0 →
  aux_sym_4157.ht t ≤ 2 * (n + 1) * (1 + L)

def numberFieldPolyRingHomDef_3 : Prop := ∀ (n N d : ℕ) (F : Type) [Field F] [NumberField F] (A B : (𝓞 F)[X]) (L : ℝ),
  Module.finrank ℚ F = d → A ≠ 0 → A.natDegree ≤ n → B.natDegree ≤ n → (∀ j, aux_sym_2211 (A.coeff j) ≤ L) →
  (∀ j, aux_sym_2211 (B.coeff j) ≤ L) →
  (∀ h : F[X], h ∣ A.map (algebraMap (𝓞 F) F) → h ∣ B.map (algebraMap (𝓞 F) F) → h.natDegree + N < A.natDegree) →
  ∃ E : ℤ, E ≠ 0 ∧ aux_sym_17 E ≤ 50 * d * (n + 1) ^ 2 * (1 + L) ∧ ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), (E : K) ≠ 0 →
    A.map φ ≠ 0 ∧ ∀ h : K[X], h ∣ A.map φ → h ∣ B.map φ → h.natDegree + N < (A.map φ).natDegree

def AuxNs4666 : Prop := ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F] (aux_sym_5294 : (𝓞 F)[X][X]) (Λ : ℝ),
  Module.finrank ℚ F = d → 1 ≤ a → 2 ≤ N → AuxNs38 a N aux_sym_5294 → aux_sym_5701 aux_sym_5294 Λ →
  Irreducible ((up aux_sym_5294).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
  ∃ E : ℤ, E ≠ 0 ∧ aux_sym_17 E ≤ aux_sym_363 a N d ^ 10 * (1 + Λ) ∧ ∀ (p : ℕ) [Fact p.Prime] (φ : 𝓞 F →+* aux_sym_7932 p),
    ¬ (p : ℤ) ∣ E → N < p → Irreducible (aux_sym_5294.map (mapRingHom φ))

def AuxNs6688 : Prop := ∀ (a N l d : ℕ) (F : Type) [Field F] [NumberField F] (aux_sym_5294 : (𝓞 F)[X][X]) (m0 : 𝓞 F)
  (z : Fin 5 → 𝓞 F) (Λ L : ℝ), Module.finrank ℚ F = d → AuxNs38 a N aux_sym_5294 → AuxStruct29 a N l (up aux_sym_5294) →
  Irreducible ((up aux_sym_5294).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → aux_sym_5701 aux_sym_5294 Λ → Real.log (l + 1) ≤ Λ →
  aux_sym_2211 m0 ≤ Λ → aux_sym_2211 (z 0) ≤ L → 2 * N * aux_sym_2211 (z 2) ≤ L → z 0 ≠ 0 → z 2 ≠ 0 → m0 ≠ 0 →
  (aux_sym_2804 (up aux_sym_5294) (derivative (up aux_sym_5294))).eval ((z 0 : F) / (z 2 : F) ^ (2 * N)) ≠ 0 →
  (∀ q, MvPolynomial.eval z (aux_sym_7793 a N aux_sym_5294 m0 q) = 0) →
  ∃ M : ℤ, M ≠ 0 ∧ aux_sym_17 M ≤ aux_sym_363 a N d ^ 12 * (1 + Λ) + aux_sym_363 a N d * L ∧
    ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (aux_sym_7932 p)), ¬ (p : ℤ) ∣ M → N < p →
      aux_sym_8606 a N l p (aux_sym_5294.map (mapRingHom σ)) (σ m0) fun i => σ (z i)

def mvpolyPolyRingHomDef_16 : Prop := ∀ (a N : ℕ) (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G : R[X][X]) (m0 : R)
  (q : Fin 2), aux_sym_7793 a N (G.map (mapRingHom φ)) (φ m0) q = MvPolynomial.map φ (aux_sym_7793 a N G m0 q)

def AuxNs3337 : Prop := AuxNs1095 → numberFieldPolyRingHomDef_3 → AuxNs4666 → mvpolyPolyRingHomDef_16 → AuxNs6688

end aux_sym_5167.AuxNs4750
