import Proofs.NumberField.NumberFieldPlaceMvpoly88

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module MvPolynomial

def aux_decl_961 (r m : ℕ) : Finset (Fin r →₀ ℕ) := (Finset.Ico 1 m).biUnion fun k => Finset.finsuppAntidiag Finset.univ k
def low (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) := Ideal.span (Set.range X) ^ m
def numberFieldMvpolyExpDef_6 {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : ℝ :=
  ∑ μ ∈ η.support, house (η.coeff μ) * Real.exp (ℓ * μ.degree)
def mvpolyAevalDef_61 {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (Φ G : Fin r → MvPolynomial (Fin r) R) : Prop :=
  (∀ i, constantCoeff (Φ i) = 0 ∧ constantCoeff (G i) = 0) ∧
    ∀ η : MvPolynomial (Fin r) R, AuxNs6423 m (aeval Φ (aeval G η)) η ∧ AuxNs6423 m (aeval G (aeval Φ η)) η

def auxDef_10151 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m k : ℕ) (s : Fin r → 𝓞 F) (ℓ H T : ℝ), 0 < m → m ≤ k →
  (∀ x : 𝓞 F, auxDef_11231 m x → ∃ P, AuxNs6423 m (aux_sym_6628 s P) (C x) ∧ AuxNs3545 ℓ k P (Real.exp T * house (x : F) + Real.exp H)) →
  Nonempty (NumberFieldMatrixDetStruct (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) m ℓ H T)
def numberFieldFinrankDef_87 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Δ : 𝓞 F) (G : ℝ), Δ ≠ 0 →
  16 * finrank ℚ F * finrankExpDef F * house (Δ : F) ≤ G → ∃ b, traceFinrankDef_3 b G ∧ ∀ i, Δ ∣ b i
def numberFieldExpLogDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (θ : 𝓞 F),
  house (θ : F) ≤ Real.exp (3 * logDef_110 F) → ∃ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (v : ℤ) (ℓ : ℝ),
    r ≤ 9 * aux_decl_193 F ∧ i₁ ≠ i₂ ∧ s i₁ = θ + v ∧ (∀ i (u : ℤ), |u| ≤ K → s i ≠ u) ∧
    aux_decl_163 s ℓ (2 * 10 ^ 6 * aux_decl_193 F ^ 2 * (logDef_110 F + Real.log (K + 1)))

def auxDef_4191 : Prop := numberFieldExpDef_6 → numberFieldPlaceFinrankDef_44 → numberFieldExpDef_2 → numberFieldExpLogDef
def auxDef_8070 : Prop := numberFieldExpAevalDef → numberFieldFinrankExpDef_3 → numberFieldMvpolyIdealDef
def auxDef_3285 : Prop := numberFieldExpAevalDef → numberFieldFinrankExpDef_3 → numberFieldMvpolyExpDef_4
def auxDef_1237 : Prop := mvpolyIdealPrimeDef_3 → numberFieldMvpolyIdealDef_6
def auxDef_9205 : Prop := numberFieldMvpolyIdealDef_6 → numberFieldMvpolyDef_20
def auxDef_12745 : Prop := numberFieldExpAevalDef → numberFieldFinrankExpDef_3 → numberFieldMvpolyIdealDef → numberFieldMvpolyExpDef_4 → numberFieldMvpolyDef_20 → numberFieldExpDef_5
def auxDef_11925 : Prop := numberFieldExpAevalDef → numberFieldExpDef_7
def auxDef_3606 : Prop := numberFieldExpAevalDef → numberFieldExpDef_5 → numberFieldExpDef_7 → numberFieldExpDef_3
def auxDef_7347 : Prop := numberFieldExpLogDef → numberFieldExpAevalDef → numberFieldExpDef_3 → auxDef_10151 → numberFieldDef_203
def auxDef_9772 : Prop := numberFieldKaehlerDef → numberFieldMvpolyDef_9 → numberFieldDef_59
def auxDef_1632 : Prop := numberFieldKaehlerDef → AuxNs2682

end aux_sym_5167.aux_sym_10058
