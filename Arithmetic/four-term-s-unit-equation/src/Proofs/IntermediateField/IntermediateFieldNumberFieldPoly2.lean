module
public import Proofs.NumberField.NumberFieldFinrankIdeal6

@[expose] public section

namespace AuxNs3019

open NumberField IsDedekindDomain Module Polynomial aux_sym_4157

def auxDef_426 {R : Type} [CommRing R] (n : ℕ) (f : R[X]) (x z : R) : R :=
  ∑ i ∈ Finset.range (n + 1), f.coeff i * x ^ i * z ^ (n - i)

noncomputable def polyDef_22 {R : Type} [CommRing R] (K : Type) [Field K] [Algebra R K]
    (n : ℕ) (f : R[X]) : ℕ :=
  (f.rootSet K).ncard + if f.natDegree < n then 1 else 0

def logDef_65 : Prop :=
  ∃ c : ℝ, ∀ A B x y : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    ∀ H : ℝ, |(A : ℝ)| ≤ H → |(B : ℝ)| ≤ H →
      Real.log (max |(x : ℝ)| 1) ≤ c * Real.log (max H 2)

def coeffDef_37 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ polyDef_22 ℂ n f →
    ∀ (H : ℝ) (m x y : ℤ), (∀ i, |(f.coeff i : ℝ)| ≤ H) → m ≠ 0 → auxDef_426 n f x y = m →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤ c * Real.log (max (max H |(m : ℝ)|) 2)

def polyPrimeComplexDef_4 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ polyDef_22 ℂ n f →
    ∀ (H : ℝ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ m u x y : ℤ, (∀ i, |(f.coeff i : ℝ)| ≤ H) →
      m ≠ 0 → u ≠ 0 → (∀ p ∈ u.natAbs.primeFactors, p ∈ S) → IsCoprime x y →
      auxDef_426 n f x y = m * u →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
        c * (Real.log (max (max H |(m : ℝ)|) 2) + ∑ p ∈ S, Real.log p)

def polyComplexEvalDef : Prop :=
  ∀ f : ℤ[X], 2 ≤ (f.rootSet ℂ).ncard →
    ∃ c : ℕ, ∀ (x y : ℤ) (m : ℕ), 2 ≤ |y| → f.eval x = y ^ m → m ≤ c

def auxDef_13843 : Prop := auxDef_122 → logDef_65

def auxDef_9057 : Prop := auxDef_122 → coeffDef_37

def auxDef_12997 : Prop := auxDef_122 → polyPrimeComplexDef_4

def auxDef_13384 : Prop := auxDef_122 → polyComplexEvalDef

section Field

variable {F : Type} [Field F] [NumberField F]

noncomputable def aux_decl_841 (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F

def AuxNs6231 (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  ∀ v ∉ S, v.valuation F x ≤ 1

def AuxNs3809 (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  x ≠ 0 ∧ ∀ v ∉ S, v.valuation F x = 1

def AuxNs6262 (S : Finset (HeightOneSpectrum (𝓞 F))) (r : ℕ) (z : F) : Prop :=
  ∀ v ∉ S, ∃ w : F, w ≠ 0 ∧ v.valuation F (z / w ^ r) = 1

def finsetDef_422 (S : Finset (HeightOneSpectrum (𝓞 F))) (x y z : F) : Prop :=
  ∀ v ∉ S, v.valuation F x = 1 ∨ v.valuation F y = 1 ∨ v.valuation F z = 1

noncomputable def polyFinsetCoeffDef_5 (f : F[X]) : ℝ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), ht (f.coeff i)

end Field

def numberFieldFinrankLogDef_107 (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a b u v : F), a ≠ 0 → b ≠ 0 →
      AuxNs3809 S u → AuxNs3809 S v → a * u + b * v = 1 →
      ht u ≤ c * (1 + ht a + ht b + Real.log |(discr F : ℝ)| + aux_decl_841 S)

def auxDef_4905 : Prop := ∀ d, ∃ c, numberFieldFinrankLogDef_107 d c

def auxDef_9674 : Prop := auxDef_12059 1 → auxDef_4905

def numberFieldPolyFinrankDef_61 (d k : ℕ) (M : Set ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.Monic → f.natDegree = k → Squarefree f → (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (x y : F), m ∈ M →
      AuxNs6231 S x → AuxNs6231 S y → y ^ m = f.eval x →
      ht x ≤ c * (1 + polyFinsetCoeffDef_5 f + Real.log |(discr F : ℝ)| + aux_decl_841 S)

def AuxNs3378 : Prop :=
  (∀ d k, 2 ≤ k → ∃ c, numberFieldPolyFinrankDef_61 d k {m | 3 ≤ m} c) ∧
    (∀ d k, 3 ≤ k → ∃ c, numberFieldPolyFinrankDef_61 d k {2} c)

def auxDef_5023 : Prop := auxDef_122 → AuxNs3378

def numberFieldPolyFinrankDef_22 (d n : ℕ) (ε c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.natDegree ≤ n → 3 ≤ polyDef_22 (AlgebraicClosure F) n f →
      (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (μ w x z : F), μ ≠ 0 → AuxNs3809 S w → z ≠ 0 →
      AuxNs6231 S x → AuxNs6231 S z → auxDef_426 n f x z = μ * w →
      ht (x / z) ≤ (1 + ε) * (aux_decl_841 S + ht μ) +
        c * (1 + polyFinsetCoeffDef_5 f + Real.log |(discr F : ℝ)|)

def auxDef_4333 : Prop := ∀ d n : ℕ, ∀ ε : ℝ, 3 ≤ n → 0 < ε → ∃ c, numberFieldPolyFinrankDef_22 d n ε c

def auxDef_514 : Prop := auxDef_122 → auxDef_4333

def numberFieldFinrankLogDef_26 (d : ℕ) (K : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a b c x y z : F) (p q r : ℕ),
      a ≠ 0 → b ≠ 0 → c ≠ 0 → x ≠ 0 → y ≠ 0 → z ≠ 0 → 0 < p → 0 < q → 0 < r →
      (1 : ℝ) / p + 1 / q + 1 / r < 1 →
      AuxNs6231 S x → AuxNs6231 S y → AuxNs6231 S z → finsetDef_422 S x y z →
      a * x ^ p + b * y ^ q = c * z ^ r →
      ht (a * x ^ p / (c * z ^ r)) ≤
        K * (1 + ht a + ht b + ht c + Real.log |(discr F : ℝ)| + aux_decl_841 S)

def auxDef_7823 : Prop := ∀ d, ∃ K, numberFieldFinrankLogDef_26 d K

def auxDef_12174 : Prop := auxDef_12059 (1 / 50) → auxDef_7823

def numberFieldLogFinsetDef_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (r : ℕ) (z : F),
    1 ≤ r → z ≠ 0 → AuxNs6262 S r z →
    ∃ k e : F, e ≠ 0 ∧ z = k * e ^ r ∧ IsIntegral ℤ k ∧
      ht k ≤ ((r : ℝ) - 1) * aux_decl_841 S + 2 * r * (1 + Real.log |(discr F : ℝ)|)

def intermediateFieldNumberFieldFinrankDef_58 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (ρ : L),
    IntermediateField.adjoin F ({ρ} : Set L) = ⊤ →
    Real.log |(discr L : ℝ)| ≤ finrank F L * Real.log |(discr F : ℝ)| +
      2 * finrank ℚ F * (finrank F L : ℝ) ^ 2 * ((finrank ℚ F * finrank F L + 1) * ht ρ + 1)

def auxDef_588 : Prop := ∀ (d : ℕ) (A : ℝ), aux_sym_6738 d 1 A → numberFieldFinrankLogDef_107 d (|A| + 5)

def numberFieldFinrankLogDef_44 (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a e₁ e₂ e₃ x y : F), a ≠ 0 →
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → IsIntegral ℤ e₃ → e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      AuxNs6231 S x → AuxNs6231 S y → y ^ 2 = a * ((x - e₁) * (x - e₂) * (x - e₃)) →
      ht x ≤ c * (1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + aux_decl_841 S)

def numberFieldFinrankLogDef_41 (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (e₁ e₂ e₃ x α₁ α₂ α₃ : F),
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → IsIntegral ℤ e₃ → e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      AuxNs6231 S α₁ → AuxNs6231 S α₂ → AuxNs6231 S α₃ →
      α₁ ^ 2 = x - e₁ → α₂ ^ 2 = x - e₂ → α₃ ^ 2 = x - e₃ →
      ht x ≤ c * (1 + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + aux_decl_841 S)

def auxDef_2114 : Prop := auxDef_4905 → ∀ d, ∃ c, numberFieldFinrankLogDef_41 d c

def auxDef_13221 : Prop :=
  numberFieldLogFinsetDef_3 → intermediateFieldNumberFieldFinrankDef_58 → (∀ d, ∃ c, numberFieldFinrankLogDef_41 d c) → ∀ d, ∃ c, numberFieldFinrankLogDef_44 d c

def auxDef_7224 : Prop :=
  numberFieldLogFinsetDef_3 → intermediateFieldNumberFieldFinrankDef_58 → (∀ d, ∃ c, numberFieldFinrankLogDef_44 d c) →
    ∀ d k, 3 ≤ k → ∃ c, numberFieldPolyFinrankDef_61 d k {2} c

def numberFieldFinrankLogDef_94 (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (e₁ e₂ x : F), 3 ≤ m →
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → e₁ ≠ e₂ → AuxNs6231 S x → x ≠ e₁ → x ≠ e₂ →
      AuxNs6262 S m (x - e₁) → AuxNs6262 S m (x - e₂) →
      ht x ≤ c * (1 + ht e₁ + ht e₂ + Real.log |(discr F : ℝ)| + aux_decl_841 S)

def auxDef_9393 : Prop := ∀ (d : ℕ) (A : ℝ), aux_sym_6738 d (1 / 4) A → numberFieldFinrankLogDef_94 d (20 * |A| + 100)

def auxDef_12086 : Prop :=
  intermediateFieldNumberFieldFinrankDef_58 → (∀ d, ∃ c, numberFieldFinrankLogDef_94 d c) →
    ∀ d k, 2 ≤ k → ∃ c, numberFieldPolyFinrankDef_61 d k {m | 3 ≤ m} c

def auxDef_813 : Prop := intermediateFieldNumberFieldFinrankDef_58 → auxDef_514

def auxDef_13470 : Prop := ∀ (d : ℕ) (A : ℝ), aux_sym_6738 d (1 / 50) A → numberFieldFinrankLogDef_26 d (1000 * |A| + 5000)

def auxDef_6970 : Prop := (∃ c, numberFieldPolyFinrankDef_61 1 3 {2} c) → logDef_65

def auxDef_3469 : Prop := (∀ n : ℕ, 3 ≤ n → ∃ c, numberFieldPolyFinrankDef_22 1 n 1 c) → coeffDef_37

def auxDef_5226 : Prop := (∀ n : ℕ, 3 ≤ n → ∃ c, numberFieldPolyFinrankDef_22 1 n 1 c) → polyPrimeComplexDef_4

def auxDef_10504 : Prop := intermediateFieldNumberFieldFinrankDef_58 → (∀ d, ∃ c, numberFieldFinrankLogDef_94 d c) → polyComplexEvalDef

theorem aux_lem_20722 (h : auxDef_588) : auxDef_9674 := fun hU d => by
  obtain ⟨A, hA⟩ := hU d
  exact ⟨_, h d A hA⟩

theorem aux_lem_25262 (h1 : numberFieldLogFinsetDef_3) (h2 : intermediateFieldNumberFieldFinrankDef_58) (h3 : auxDef_588)
    (h3a : auxDef_2114) (h4 : auxDef_13221) (h5 : auxDef_7224)
    (aux_sym_10106 : auxDef_9393) (h7 : auxDef_12086) : auxDef_5023 := fun hU =>
  ⟨h7 h2 (fun d => by
      obtain ⟨A, hA⟩ := hU (1 / 4) (by norm_num) d
      exact ⟨_, aux_sym_10106 d A hA⟩),
    h5 h1 h2 (h4 h1 h2 (h3a (aux_lem_20722 h3 (hU 1 one_pos))))⟩

theorem aux_lem_16285 (h1 : numberFieldLogFinsetDef_3) (h2 : intermediateFieldNumberFieldFinrankDef_58) (h3 : auxDef_588)
    (h3a : auxDef_2114) (h4 : auxDef_13221) (h5 : auxDef_7224)
    (aux_sym_10106 : auxDef_9393) (h7 : auxDef_12086) (h_step_21241 : auxDef_6970) :
    auxDef_13843 := fun hU =>
  h_step_21241 ((aux_lem_25262 h1 h2 h3 h3a h4 h5 aux_sym_10106 h7 hU).2 1 3 le_rfl)

theorem aux_lem_11397 (h2 : intermediateFieldNumberFieldFinrankDef_58) (h : auxDef_813) :
    auxDef_514 := h h2

theorem aux_lem_4810 (h2 : intermediateFieldNumberFieldFinrankDef_58) (h : auxDef_813) (hd : auxDef_3469) :
    auxDef_9057 := fun hU => hd (fun n hn => h h2 hU 1 n 1 hn one_pos)

theorem aux_lem_7062 (h2 : intermediateFieldNumberFieldFinrankDef_58) (h : auxDef_813)
    (hd : auxDef_5226) : auxDef_12997 := fun hU => hd (fun n hn => h h2 hU 1 n 1 hn one_pos)

theorem aux_lem_21474 (h2 : intermediateFieldNumberFieldFinrankDef_58) (aux_sym_10106 : auxDef_9393)
    (hd : auxDef_10504) : auxDef_13384 := fun hU => hd h2 (fun d => by
  obtain ⟨A, hA⟩ := hU (1 / 4) (by norm_num) d
  exact ⟨_, aux_sym_10106 d A hA⟩)

theorem aux_lem_23041 (h : auxDef_13470) : auxDef_12174 := fun hU d => by
  obtain ⟨A, hA⟩ := hU d
  exact ⟨_, h d A hA⟩

end AuxNs3019
