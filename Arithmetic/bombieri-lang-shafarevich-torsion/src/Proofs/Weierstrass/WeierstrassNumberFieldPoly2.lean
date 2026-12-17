import Proofs.General.AuxModule52

namespace aux_sym_5167.AuxNs919

open NumberField IsDedekindDomain Module Polynomial Real aux_sym_4157

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  {S : Finset (HeightOneSpectrum (𝓞 F))} {ε : ℝ} {A m n : ℕ} {f : F[X]}

noncomputable def aux_sym_4393 (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def auxDef_11083 (D : ℕ) (ε : ℝ) (A : ℕ) : Prop := 0 ≤ ε ∧ ε ≤ A ∧ ∀ d ≤ D, aux_sym_6738 d ε A

def auxDef_2729 (N : ℕ) : ℕ := 2 * (N ^ N) ^ 2 * (N ^ N + 1)

noncomputable def aux_sym_7189 (F : Type) [Field F] [NumberField F] (D : ℕ) (ε : ℝ) (A : ℕ) (N : ℝ) : ℝ :=
  (1 + ε) * N + A * (1 + auxDef_2729 D * (log |(discr F : ℝ)| + finrank ℚ F * N))

def auxDef_11602 (m n D A : ℕ) : ℕ :=
  (2 * n + 2 * m * D) * (2 + A + A * auxDef_2729 D * D) + m * D ^ 2 * (D + 2 + 2 * D * auxDef_2729 D)

def auxDef_4984 (m n d A : ℕ) : ℕ := 2 ^ n * (n * auxDef_11602 m n (m * n.factorial * d) A + 1)

def polyLocalRingFinsetDef (n : ℕ) (f : F[X]) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ (a b c d u : F) (g : (v.valuation F).valuationSubring[X]), a * d - b * c ≠ 0 ∧
    g.map (ValuationSubring.subtype _) =
      C u * ∑ i ∈ Finset.range (n + 1), C (f.coeff i) * (C a * X + C b) ^ i * (C c * X + C d) ^ (n - i) ∧
    (g.map (IsLocalRing.residue _)).Separable ∧ n ≤ (g.map (IsLocalRing.residue _)).natDegree + 1

noncomputable def aux_decl_337 (m : ℕ) (f : F[X]) (t c : F) : F[X] :=
  C (t ^ (m * f.natDegree))⁻¹ * f.comp (C (t ^ m) * X + C c)

def polyCoeffDef_10 (m : ℕ) (f : F[X]) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ t c, t ≠ 0 ∧ (∀ i, v.valuation F ((aux_decl_337 m f t c).coeff i) ≤ 1) ∧
    v.valuation F (aux_decl_337 m f t c).discr = 1

def weierstrassDef_7 (W : WeierstrassCurve F) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, (∀ a ∈ [(C • W).a₁, (C • W).a₂, (C • W).a₃, (C • W).a₄, (C • W).a₆],
    v.valuation F a ≤ 1) ∧ v.valuation F (C • W).Δ = 1

def numberFieldPolyFinrankDef_38 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) (f : F[X]) (ε : ℝ) (A : ℕ) (x : Fin 4 → K),
  auxDef_11083 (n ^ 4 * finrank ℚ F) ε A → f.natDegree ≤ n → (∀ v ∉ S, polyLocalRingFinsetDef n f v) → Function.Injective x →
  (∀ i, aeval (x i) f = 0) → ht ((x 0 - x 2) * (x 1 - x 3) / ((x 0 - x 3) * (x 1 - x 2))) ≤
    aux_sym_7189 F (n ^ 4 * finrank ℚ F) ε A (aux_sym_4393 S)

def numberFieldPolyFinrankDef_10 (B : ℕ → ℕ → ℕ → ℕ) (P : ℕ → Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (f : F[X]), P (f.natDegree.factorial * finrank ℚ F) → m ≠ 0 →
  f.Monic → (∀ v ∉ S, polyCoeffDef_10 m f v) → ∃ t c, t ≠ 0 ∧ ∀ i, ht ((aux_decl_337 m f t c).coeff i) ≤
    B m f.natDegree (finrank ℚ F) * (1 + aux_sym_4393 S + log |(discr F : ℝ)|)

def weierstrassNumberFieldFinrankDef_15 (B : ℕ → ℕ) (P : ℕ → Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (S : Finset (HeightOneSpectrum (𝓞 F))) (W : WeierstrassCurve F), P (6 * finrank ℚ F) →
  (∀ v ∉ S, weierstrassDef_7 W v) → ∃ C : WeierstrassCurve.VariableChange F, (C • W).a₁ = 0 ∧ (C • W).a₃ = 0 ∧
    ∀ a ∈ [(C • W).a₂, (C • W).a₄, (C • W).a₆],
      ht a ≤ B (finrank ℚ F) * (1 + aux_sym_4393 S + log |(discr F : ℝ)|)

def weierstrassNumberFieldFinrankDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
  (W : WeierstrassCurve F) [W.IsElliptic] (ε : ℝ) (A : ℕ),
  (auxDef_11083 (6 * finrank ℚ F) ε A → (∀ v ∉ S, weierstrassDef_7 W v) →
    ht W.j ≤ 6 * aux_sym_7189 F (6 * finrank ℚ F) ε A (aux_sym_4393 S + log 2) + 10) ∧
  (auxDef_11083 (finrank ℚ F) ε A → W.twoTorsionPolynomial.toPoly.Splits → (∀ v ∉ S, v.valuation F W.j ≤ 1) →
    ht W.j ≤ 6 * ((1 + ε) * (aux_sym_4393 S + log 2) + A * (1 + log |(discr F : ℝ)|)) + 10)

def auxDef_255 : Prop := numberFieldPolyFinrankDef_38 ∧ weierstrassNumberFieldFinrankDef ∧
  (∀ ε A, numberFieldPolyFinrankDef_10 (auxDef_4984 · · · A) (auxDef_11083 · ε A) ∧
    weierstrassNumberFieldFinrankDef_15 (2 * auxDef_4984 2 3 · A) (auxDef_11083 · ε A)) ∧
  (computableDef_129 → ∃ B : ℕ → ℕ, Computable B ∧ numberFieldPolyFinrankDef_10 (fun m n d => B (m + n + d)) (fun _ => True) ∧
    weierstrassNumberFieldFinrankDef_15 B fun _ => True)

end aux_sym_5167.AuxNs919
