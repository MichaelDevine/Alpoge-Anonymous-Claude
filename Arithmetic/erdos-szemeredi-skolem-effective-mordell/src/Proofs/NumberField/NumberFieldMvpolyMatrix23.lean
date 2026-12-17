module
public import Proofs.NumberField.NumberFieldMatrixFinrank32
public import Proofs.NumberField.NumberFieldDerivationMvpoly18
public import Proofs.Derivation.DerivationMvpolyPolyDefs2
public import Proofs.MvPolynomial.MvpolyPolyMatrix65
public import Proofs.NumberField.NumberFieldMvpolyMatrix69

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open MvPolynomial aux_sym_5167.V.aux_sym_7037 NumberField Height Module Fintype Matrix AuxNs5683
open scoped Nat

variable {g M : ℕ}

abbrev auxDef_3815 (g M : ℕ) : Type := {e : aux_sym_10374 g M // ∀ j, Even (e.1 j : ℕ) ∧ Even (e.2 j : ℕ)}

def matrixComplexDef (τ : Matrix (Fin g) (Fin g) ℂ) (e : auxDef_3815 g M) (j : Fin g) : ℂ := matrixComplexMultisetDef_6 {j} M τ 0 e

def mvpolyMatrixComplexDef (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M × aux_sym_10374 g M)
    (P : MvPolynomial (Fin g) ℂ) : ℂ := ∑' n : (Fin g → ℤ) × (Fin g → ℤ),
  let u : Fin g → ℝ := fun j => n.1 j + ((c.1.1 j : ℕ) : ℝ) / M
  let u' : Fin g → ℝ := fun j => n.2 j + ((c.2.1 j : ℕ) : ℝ) / M
  eval (fun j => u j + Complex.I * u' j) P * aux_sym_8395 τ (fun j => ((c.1.2 j : ℕ) : ℂ) / M) u *
    aux_sym_8395 τ (fun j => ((c.2.2 j : ℕ) : ℂ) / M) u'

def mvpolyMatrixDetDef_12 (τ : Matrix (Fin g) (Fin g) ℂ) (q : (Fin g → auxDef_3815 g M) × Fin g) :
    MvPolynomial (Fin g) ℂ := ((Matrix.of fun i l => C (matrixComplexDef τ (q.1 i) l)).updateRow q.2 X).det

def matrixComplexProdDef (τ : Matrix (Fin g) (Fin g) ℂ) {s D : ℕ} (q : (Fin s → aux_sym_10374 g M × aux_sym_10374 g M) ×
    (Fin D → Fin s × (Fin g → auxDef_3815 g M) × Fin g)) : ℂ :=
  ∏ j, mvpolyMatrixComplexDef τ (q.1 j) (∏ i with (q.2 i).1 = j, mvpolyMatrixDetDef_12 τ (q.2 i).2)

def numberFieldMatrixRingHomDef_2 (M₀ : ℕ → ℕ → ℕ) (P : ∀ (g _ M : ℕ) (_ : Matrix (Fin g) (Fin g) ℂ) (L : Type) [Field L]
    [NumberField L], (L →+* ℂ) → (aux_sym_10374 g M → L) → Prop) : Prop :=
  ∀ g n, 2 ≤ g → 0 < M₀ g n ∧ ∀ M, 0 < M → M₀ g n ∣ M → ∀ τ, AuxNs1421 τ → ∀ (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : aux_sym_10374 g M → L), ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → P g n M τ L i y

variable (M₀ : ℕ → ℕ → ℕ) (G : ℕ → ℕ)

def AuxNs1032 : Prop := numberFieldMatrixRingHomDef_2 M₀ fun g n M τ _ _ _ _ _ => ∀ P : MvPolynomial (Fin g) ℂ, P ≠ 0 →
  P.totalDegree ≤ n → ∃ c : aux_sym_10374 g M × aux_sym_10374 g M, mvpolyMatrixComplexDef τ c P ≠ 0

def numberFieldFinrankRingHomDef_45 : Prop := numberFieldMatrixRingHomDef_2 M₀ fun g n M τ L _ _ i y => ∀ s D, s + D ≤ n →
  ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ) (w : _ → L'),
    i'.comp (algebraMap L L') = i ∧ ringHomComplexDef_4 i' (matrixComplexProdDef (M := M) (s := s) (D := D) τ) w ∧
      numberFieldFinrankDef_41 L w ≤ (D * (g + 1) + 2 * s + 1) * logHeight y + G (g + n + M) * finrank ℚ L

def finrankDef_10 : Prop := numberFieldMatrixRingHomDef_2 M₀ fun g n M τ L _ _ i y =>
  let D := fun E : Fin g → auxDef_3815 g M => matrixDetComplexDef_47 M τ (Subtype.val ∘ E)
  D ≠ 0 ∧ ∀ w : _ → L, ringHomComplexDef_4 i D w →
    (g + 2 - 1 / (n + 1 : ℝ)) * logHeight y ≤ logHeight w + G (g + n + M) * finrank ℚ L

def AuxNs80 : Prop := numberFieldMatrixRingHomDef_2 M₀ fun g n M τ L _ _ i y => ∀ (H : auxDef_3815 g M → Fin g → L)
  (Λ : Matrix (Fin g) (Fin g) ℂ), (∀ e, matrixComplexDef τ e = (i ∘ H e) ᵥ* Λ) → ∀ D ≤ 2 * g ^ 3,
    aux_sym_368 H D ((D - 1 / (n + 1 : ℝ)) * logHeight y - G (g + n + M) * finrank ℚ L)

def mvpolyOptionAevalDef_10 (s : ℕ) (R : aux_sym_10374 g M → auxDef_3815 g M → auxDef_3815 g M → aux_sym_10374 g M →
    MvPolynomial (Option (aux_sym_10374 g M)) ℤ) : Prop := ∀ a e e',
  (∀ c, aux_sym_388 s (R a e e' c) ∧ (R a e e' c).IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) 3) ∧
  ∀ τ, AuxNs1421 τ → let r := fun c => aeval (fun o : Option _ => o.elim (auxDef_11426 M) (matrixComplexDef_138 M τ)) (R a e e' c)
    ∑ c, r c * matrixComplexDef_138 M τ c = 0 ∧ ∀ j k, 2 ^ g * matrixComplexDef_138 M τ a ^ 2 *
      (matrixComplexDef τ e j * matrixComplexDef τ e' k + matrixComplexDef τ e k * matrixComplexDef τ e' j) = ∑ c, r c * matrixComplexMultisetDef_6 {j, k} M τ 0 c

def auxDef_7843 : Prop := ∀ g M, 0 < M → 2 ∣ M → ∃ R, mvpolyOptionAevalDef_10 (g := g) (M := M) (G (g + M)) R

def mvpolyOptionAevalDef_4 (T : AuxNs4691 g M) (R : aux_sym_10374 g M → auxDef_3815 g M → auxDef_3815 g M →
    aux_sym_10374 g M → MvPolynomial (Option (aux_sym_10374 g M)) ℤ)
    (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) : aux_sym_3661 T.cone g where
  E := auxDef_3815 g M
  D E := T.D (Subtype.val ∘ E)
  R a e e' c := aeval (fun o : Option _ => o.elim T.root fun b => X (.inl (T.aux_sym_7857.symm b))) (R (T.aux_sym_7857 a) e e' (T.aux_sym_7857 c))
  U := U

def auxDef_10646 (P : ∀ (g M _ : ℕ) (T : AuxNs4691 g M), aux_sym_3661 T.cone g → Prop) : Prop :=
  ∀ (g M s : ℕ) (T : AuxNs4691 g M) R U, auxDef_2144 g M → AuxNs2363 T s → mvpolyOptionAevalDef_10 s R →
    (∀ α, aux_sym_388 s (U α) ∧ ∃ n a : ℕ, n ∣ s ! ^ a ∧ T.cone.Δ α = n • U α) → P g M s T (mvpolyOptionAevalDef_4 T R U)

def auxDef_753 : Prop := auxDef_10646 fun _ _ s _ 𝓗 => 𝓗.AuxNs302 (G s)

def AuxNs2289 : Prop := auxDef_10646 fun _ _ _ _ 𝓗 => 𝓗.AuxNs263

def idealCardDef_4 : Prop := auxDef_10646 fun g M s T 𝓗 =>
  ∃ (N : ℕ) (F : AuxNs4083 T.cone.auxDef_10237 (auxDef_9557 g) g) (ι : 𝓗.E → F.fld_1262), T.N₀ ∣ N ∧ N ∣ (G s)! ∧
    F.aux_sym_8494 ∣ (G s)! ∧ F.rank ≤ G s ∧ F.aux_sym_4039 ≤ G s ∧ card F.fld_219 ≤ s ∧
    (∀ a, ∃ c, F.coord a = algHomDef_256 M c) ∧ Nonempty (T.aux_decl_738 N F) ∧
    derivationMatrixAlgHomDef_3 F ι (𝓗.aux_sym_2772 rfl (Ideal.Quotient.mk T.cone.I))

def auxDef_12289 : Prop := auxDef_10646 fun _ _ s _ 𝓗 => ∃ b ≤ G s, 𝓗.AuxNs4590 b (G s)

def AuxNs6889 : Prop := ∀ (g M : ℕ) (T : AuxNs4691 g M) (τ : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), AuxNs1421 τ → κ ≠ 0 →
  (∃ E, matrixDetComplexDef_47 M τ E ≠ 0) → ∃ x : T.cone.θ ⊕ T.cone.η → ℂ, (∀ P ∈ T.cone.I, aeval x P = 0) ∧
    (∀ a, x (.inl a) = κ * matrixComplexDef_138 M τ (T.aux_sym_7857 a)) ∧ aeval x T.root = auxDef_11426 M ∧
    (∀ f, aeval x (T.cone.W f) = T.c * κ ^ auxDef_4242 g * auxDef_8630 M τ (T.aux_sym_3847 f)) ∧
    (∀ E, aeval x (T.D E) = T.c * κ ^ (g + 2) * matrixDetComplexDef_47 M τ E) ∧ (∃ α, aeval x (T.cone.Δ α) ≠ 0) ∧
    ∀ v, aux_sym_3661.AuxNs410 T.cone x v → ∃ (μ : ℂ) (B : Matrix (Fin g) (Fin g) ℂ), B.IsSymm ∧
      ∀ a, v (.inl a) = μ * x (.inl a) + ∑ j, ∑ k, B j k * matrixComplexMultisetDef_6 {j, k} M τ 0 (T.aux_sym_7857 a)

def auxDef_11488 : Prop := auxDef_10646 fun g M s T 𝓗 => ∀ N, M₀ g N ∣ M → ∀ τ, AuxNs1421 τ → ∀ (L : Type) [Field L]
  [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L) a₀, ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
  y (T.aux_sym_7857 a₀) = 1 → ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (x : _ → L') (E₀ : _),
    𝓗.aux_sym_8606 N (G (s + N + finrank ℚ L)) (y ∘ T.aux_sym_7857) x a₀ E₀

def auxDef_4116 (M₁ : ℕ → ℕ) : Prop := ∀ g, 2 ≤ g → 0 < M₁ g ∧ ∀ M, 0 < M → M₁ g ∣ M →
  auxDef_2144 g M ∧ ∀ s₀, ∃ s, s₀ ≤ s ∧ s ≤ G (g + M + s₀) ∧ ∃ T : AuxNs4691 g M, AuxNs2363 T s

def auxDef_5529 (g n : ℕ) : ℕ := 100 * (g + 1) ^ 8 * (n + 1)

def auxDef_125 : Prop := AuxNs1032 M₀ ∧ ∀ G G', AuxNs156 1 G G' → numberFieldFinrankRingHomDef_45 M₀ G' ∧ finrankDef_10 M₀ G'
def AuxNs4169 : Prop := ∀ M₁ G G', Lift G G' → AuxNs1032 M₁ → numberFieldFinrankRingHomDef_45 M₁ G → finrankDef_10 M₁ G →
  AuxNs80 (fun g n => M₁ g (auxDef_5529 g n)) G'
def auxDef_8189 : Prop := ∀ G G', Lift G G' → auxDef_7843 G'
def auxDef_1746 : Prop := ∀ G G', Lift G G' → auxDef_753 G'
def AuxNs1337 : Prop := ∀ G G', Lift G G' → auxDef_3832 G → idealLocalizationRingHomDef G → idealCardDef_4 G'
def auxDef_7816 : Prop := AuxNs2540 → primeDef_123 → AuxNs6150 →
  ∀ G G', Lift G G' → auxDef_3832 G → idealCardDef_4 G → auxDef_12289 G'
def AuxNs2675 : Prop := AuxNs6889 → ∀ M₁ M₂ M₃ G G', Lift G G' →
  (auxDef_11085 M₁ fun g n M d => G (g + n + M) * d) → finrankDef_10 M₂ G → AuxNs80 M₃ G →
    auxDef_11488 (fun g n => M₁ g n * M₂ g n * M₃ g n) G'
def AuxNs1067 : Prop := matrixComplexDef_21 → AuxNs2289 → ∀ M₁ M₂ G G', Lift G G' → (∀ g n, 2 ≤ g → 0 < M₂ g n) →
  auxDef_4116 G M₁ → auxDef_7843 G → auxDef_753 G → auxDef_12289 G → auxDef_11488 M₂ G → AuxNs6557 G →
    numberFieldMatrixFinrankDef_2 (fun g n => M₁ (max g 2) * M₂ (max g 2) (aux_sym_2476 (max g 2) n)) fun g n M d => G' (g + n + M + d)

end aux_sym_5167.aux_sym_6953.AuxNs6656
