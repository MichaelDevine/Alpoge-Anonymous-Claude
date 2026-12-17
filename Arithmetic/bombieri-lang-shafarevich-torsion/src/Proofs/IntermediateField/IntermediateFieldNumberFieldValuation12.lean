module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank4
public import Proofs.General.AuxDefs20

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108
open AuxNs4886 Dual AuxNs4104 NumberField IsDedekindDomain Module Polynomial
open scoped NNReal ENNReal

abbrev aux_decl_563 : Type := IntermediateField ℚ aux_sym_7787

def auxDef_3593 (c : aux_sym_7787) (n : ℕ) : Prop := ∃ c', IsIntegral ℤ c' ∧ c * c' = n

variable {G g : ℕ}

def mvpolyCoeffDef_7 (L : aux_decl_563) (P : MvPolynomial (Fin G) aux_sym_7787) : Prop := ∀ d, P.coeff d ∈ L ∧ IsIntegral ℤ (P.coeff d)

abbrev aux_sym_636 (u₀ : Fin G → ℤ) : MvPolynomial (Fin G) aux_sym_7787 →+* aux_sym_7787 := MvPolynomial.eval fun i => u₀ i

structure aux_decl_540 (L : aux_decl_563) (δ n : ℕ) (u₀ : Fin G → ℤ) (l : MvPolynomial (Fin G) aux_sym_7787)
    (Φ : (MvPolynomial (Fin G) aux_sym_7787)[X]) : Prop where
  monic : Φ.Monic
  degree : Φ.natDegree ≤ δ
  aux_sym_545 : mvpolyCoeffDef_7 L l ∧ ∀ i, mvpolyCoeffDef_7 L (Φ.coeff i)
  leading : auxDef_3593 (aux_sym_636 u₀ l) n
  simple : ∃ a b r, (∀ i, mvpolyCoeffDef_7 L (coeff a i) ∧ mvpolyCoeffDef_7 L (coeff b i)) ∧ a * Φ + b * derivative Φ = C r ∧
    auxDef_3593 (aux_sym_636 u₀ r) n

variable [Algebra aux_sym_7787 ℂ]

abbrev aux_sym_363 (K : aux_decl_563) : K →+* ℂ := (algebraMap aux_sym_7787 ℂ).comp (algebraMap K aux_sym_7787)

def AuxNs5938 (σ : ℂ ≃+* ℂ) (L : aux_decl_563) : Prop := ∀ c, σ (aux_sym_363 L c) = aux_sym_363 L c

def auxDef_11208 {J : Type} (t : J → ℂ) (y : ℂ) : Prop :=
  IsAlgebraic (IntermediateField.adjoin aux_sym_7787 (Set.range t)) y

def valuationMvpolyComplexDef (s : aux_sym_3292) (w : Valuation ℂ ℝ≥0) {J : Type} (T : J → ℂ) : Prop :=
  ∀ P : MvPolynomial J aux_sym_7787, w (MvPolynomial.aeval T P) = P.support.sup fun d => s.v (P.coeff d)

def aux_sym_42 {F : Type} [Field F] (φ : F) (x : Fin g → F) (χ : F →+* ℂ) (D : Fin g → Derivation aux_sym_7787 ℂ ℂ) : ℂ :=
  χ φ * (Matrix.of fun k j => D k (χ (x j))).det

structure RingHomAlgHomComplexStruct (L : aux_decl_563) (m : ℕ) {J : Type} [Fintype J] (θ θ' : J → aux_sym_7787) : Prop where
  aux_sym_545 : ∀ j, θ j ∈ L ∧ IsIntegral ℤ (θ j) ∧ IsIntegral ℤ (m * θ' j)
  one : ∑ j, θ j * θ' j = 1
  zero : ∀ σ : ℂ ≃+* ℂ, ¬AuxNs5938 σ L → ∑ j, σ (algebraMap aux_sym_7787 ℂ (θ j)) * algebraMap aux_sym_7787 ℂ (θ' j) = 0

section
variable {W ι : Type} (p : W → ι → ℂ)

def auxDef_8468 (σ : ℂ ≃+* ℂ) (b b' : W) : Prop := ∃ κ : ℂ, (fun i => σ (p b i)) = κ • p b'

def aux_sym_309 (B : Subfield ℂ) (b : W) : Prop := ∀ i j, p b i / p b j ∈ B

def complexSumDef_61 [Add W] [Fintype ι] (n : ℕ) : Prop := ∃ (S : ι × ι → (ι × ι) × ι × ι → aux_sym_7787) (T : ι × ι → ι × ι → aux_sym_7787),
  (∀ a t, IsIntegral ℤ (S a t)) ∧ (∀ t a, IsIntegral ℤ (T t a)) ∧ ∀ b c, ∃ y : ι → ℂ,
    (∀ a : ι × ι, p (b + c) a.1 * y a.2 = ∑ t, S a t • (p b t.1.1 * p b t.1.2 * (p c t.2.1 * p c t.2.2))) ∧
    ∀ t : ι × ι, n * (p b t.1 ^ 2 * p c t.2 ^ 2) = ∑ a, T t a • (p (b + c) a.1 * y a.2)

def auxDef_230 (G : ℕ) : Prop := ∀ e : Option (Option (Fin G)) → ι, ∃ (P : MvPolynomial _ aux_sym_7787) (d : ℕ), P ≠ 0 ∧
  P.IsHomogeneous d ∧ ∀ b, MvPolynomial.aeval (p b ∘ e) P = 0

variable (f : Option (Fin G) → ι)

def aux_sym_177 (b : W) (i : ι) : ℂ := p b i / p b (f none)

def aux_decl_202 (b : W) (i : Fin G) : ℂ := aux_sym_177 p f b (f (some i))

def AuxNs1574 (L : aux_decl_563) (δ n : ℕ) (u₀ : Fin G → ℤ) (l : ι → MvPolynomial (Fin G) aux_sym_7787)
    (Φ : ι → (MvPolynomial (Fin G) aux_sym_7787)[X]) : Prop := ∀ i, aux_decl_540 L δ n u₀ (l i) (Φ i) ∧ ∀ b, p b (f none) ≠ 0 →
  (Φ i).eval₂ (MvPolynomial.aeval (aux_decl_202 p f b)).toRingHom (MvPolynomial.aeval (aux_decl_202 p f b) (l i) * aux_sym_177 p f b i) = 0
end

variable {K : aux_decl_563} (A : AuxNs6036 K)

variable {A} in
def auxDef_197 (σ : ℂ ≃+* ℂ) (P P' : A.aux_decl_252 (aux_sym_363 K)) : Prop := ∃ h, A.schemeRingHomDef_20 (σ : ℂ →+* ℂ) h P = P'

structure aux_sym_280 (L : aux_decl_563) (W ι : Type) [AddCommGroup W] [Fintype ι] (G δ n : ℕ) where
  p : W → ι → ℂ
  down : W →+ A.aux_decl_252 (aux_sym_363 K)
  up : A.aux_decl_252 (aux_sym_363 K) → W
  f : Option (Fin G) → ι
  le : K ≤ L
  ne : n ≠ 0
  aux_sym_6535 : ∀ b, p b ≠ 0
  down_up : ∀ a, down (up a) = a
  aux_sym_9975 : ∀ σ, AuxNs5938 σ L → ∀ b, ∃ b', auxDef_8468 p σ b b'
  fld_2228 : ∀ σ, AuxNs5938 σ L → ∀ b b' c c', auxDef_8468 p σ b b' → auxDef_8468 p σ c c' → auxDef_8468 p σ (b - c) (b' - c')
  fld_118 : ∀ σ, AuxNs5938 σ L → ∀ b b', auxDef_8468 p σ b b' → auxDef_197 σ (down b) (down b')
  fld_2371 : ∀ σ, AuxNs5938 σ L → ∀ a a', auxDef_197 σ a a' → auxDef_8468 p σ (up a) (up a')
  aux_sym_9801 : complexSumDef_61 p n
  dependent : auxDef_230 p G
  equations : ∃ u₀ l Φ, AuxNs1574 p f L δ n u₀ l Φ
  aux_sym_7162 : ∃ b χ, p b (f none) ≠ 0 ∧ AlgebraicIndependent aux_sym_7787 (aux_decl_202 p f b) ∧ auxDef_6025 (down b) χ

def intermediateFieldDerivationComplexDef_2 (φ : A.auxDef_212) (x : Fin g → A.auxDef_212) : Prop :=
  (∀ (P : A.aux_decl_252 (aux_sym_363 K)) χ, auxDef_6025 P χ →
    ∃ χ', auxDef_6025 (-P) χ' ∧ ∀ y, χ' y ∈ IntermediateField.adjoin aux_sym_7787 (Set.range χ)) ∧
  ∀ (P R : A.aux_decl_252 (aux_sym_363 K)) χ χ' (B : IntermediateField aux_sym_7787 ℂ), auxDef_6025 P χ → auxDef_6025 R χ' → (∀ y, χ' y ∈ B) →
    AlgebraicIndependent B (χ ∘ x) → ∃ ζ, auxDef_6025 (P + R) ζ ∧
      (∀ y, ζ y ∈ IntermediateField.adjoin aux_sym_7787 (Set.range χ ∪ Set.range χ')) ∧ ∀ D : Fin g → Derivation aux_sym_7787 ℂ ℂ,
        (∀ k y, D k (χ' y) = 0) → aux_sym_42 φ x ζ D = aux_sym_42 φ x χ D ∨ aux_sym_42 φ x ζ D = -aux_sym_42 φ x χ D

omit [Algebra aux_sym_7787 ℂ]

def auxDef_868 (c : ℕ → ℕ → ℕ) : Prop := ∀ (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K)
  (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ w ∉ S, A.algHomDef_122 w) → A.dim ≠ 0 →
    ∃ (_ : Algebra aux_sym_7787 ℂ) (L : aux_decl_563) (_ : NumberField L) (W ι : Type) (_ : AddCommGroup W) (_ : Fintype ι)
      (G δ n : ℕ), Nonempty (aux_sym_280 A L W ι G δ n) ∧ Fintype.card ι * δ ≤ c A.dim (finrank ℚ K) ∧
        max (Real.log n) (Real.log |(discr L : ℝ)|) ≤ c A.dim (finrank ℚ K) *
          (1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|)

end aux_sym_5167.aux_sym_6953.AuxNs108
