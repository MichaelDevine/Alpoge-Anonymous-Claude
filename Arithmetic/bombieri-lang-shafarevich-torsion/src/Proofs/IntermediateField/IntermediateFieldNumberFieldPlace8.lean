import Proofs.Galois.GaloisIntermediateFieldNumberField15

noncomputable section

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_956 NumberField Module Height

namespace aux_sym_5167.AuxNs5216

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def AuxNs4000.finsetAevalDef {Y : AuxNs400 k K} (Δ : AuxNs4000 Y) {F : Type} [Field F] [Algebra k F] (T : Finset F)
    (y : Fin (Y.M + 1) → F) : Prop := ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → ∀ j b, y b ≠ 0 → (∀ i, y i / y b ∈ O) →
  (∃ l, 1 ≤ O.valuation (aeval y (Δ.eqn j l) / y b ^ Δ.deg j)) ∨ ∃ x, O.valuation x < 1 ∧
    ∀ l, O.valuation (aeval y (Δ.eqn j l) / y b ^ Δ.deg j) ^ Δ.weight j ≤ O.valuation x ^ Δ.level

def intermediateFieldMvpolyFinsetDef_3 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : AuxNs400 k K)
  (Δ : AuxNs4000 Y) (p m e : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) (q : Fin (p + 1) → MvPolynomial (Fin (Y.M + 1)) k)
  (c : K), (⊤ : IntermediateField ℚ k).FG → Δ.algHomDef_213 m τ f → c ≠ 0 →
  (∀ i, (q i).IsHomogeneous e ∧ aeval Y.x (q i) = c * f i) →
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {v : Fin p → F | ∃ y, auxDef_6025 Y y ∧ aeval y G ≠ 0 ∧ Δ.finsetAevalDef T y ∧
          ∀ i, v i * aeval y (q 0) = aeval y (q i.succ)}.Finite

def intermediateFieldDef_24 : Prop := ∀ (k : Type) [Field k] [CharZero k] (V : ProjVarietyInternal k) (F : Type) [Field F]
  [Algebra k F] [FiniteDimensional k F], (⊤ : IntermediateField ℚ k).FG → ¬ V.mvpolyAevalDef_4 F →
    algHomDef_82 k V.auxDef_212

def intermediateFieldMvpolyAevalDef_9 : Prop := ∀ (k : Type) [Field k] [CharZero k] (V : ProjVarietyInternal k) (n : ℕ),
  0 < n → (⊤ : IntermediateField ℚ k).FG → algHomDef_167 k V.auxDef_212 n →
    ∃ (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ G ∉ V.ideal ∧
      ∀ (F : Type) [Field F] [Algebra k F], (⊤ : IntermediateField k F).FG →
        {x : Projectivization F (Fin (V.M + 1) → F) | V.aux_decl_954 x.rep ∧ aeval x.rep G ≠ 0}.Finite

def derivationAlgHomDef_35 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : AuxNs400 k K)
  (Δ : AuxNs4000 Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.algHomDef_213 m τ f →
  AlgebraicIndependent k τ ∧ (∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i)) ∧
  ∃ D : Fin p → Derivation k K K, (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧
    ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ (u : Fin p → K) (y : K),
      (∀ i, u i ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f)) ∧ aux_sym_343 D u ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, (f i / aux_sym_343 D u ^ m) ^ Δ.level / y ^ m ∈ O) ∧ (((∀ i, O.valuation (u i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧ (y = x ^ Δ.level ∨ ∃ j, Δ.aux_decl_540 O j x ∧ y = x ^ Δ.weight j))

def AuxNs4000.AuxNs168 {Y : AuxNs400 k K} (Δ : AuxNs4000 Y) {F : Type} [Field F] [NumberField F] (z : AuxStruct13 K F)
    (w : FinitePlace F) : Prop := ∀ j b l, aeval Y.x (Δ.eqn j l) ≠ 0 →
  (∀ i, Y.x i / Y.x b ∈ z.A ∧ w (z.val (Y.x i / Y.x b)) ≤ 1) →
  (∀ l', aeval Y.x (Δ.eqn j l') / aeval Y.x (Δ.eqn j l) ∈ z.A ∧
    w (z.val (aeval Y.x (Δ.eqn j l') / aeval Y.x (Δ.eqn j l))) ≤ 1) →
  aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j ∈ z.A → w (z.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j)) < 1 →
    w (z.val (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j)) ^ Δ.weight j *
      (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level ≤ 1

def finsetDef_360 {F : Type} [Field F] (z : AuxStruct13 K F) (G : Finset K) : Prop :=
  ∀ a ∈ G, a ∈ z.A ∨ (a⁻¹ ∈ z.A ∧ z.val a⁻¹ = 0)

def intermediateFieldNumberFieldPlaceDef_5 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : AuxNs400 k K)
  (Δ : AuxNs4000 Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.algHomDef_213 m τ f →
  ∃ (D : Fin p → Derivation k K K) (r : ℕ) (u : Fin r → Fin p → K) (G G₀ : Finset K) (S : Finset k) (C : ℝ),
    (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧ (∀ β, aux_sym_343 D (u β) ≠ 0 ∧ ∀ i, u β i ∈ G₀) ∧
    (∀ a ∈ G₀, a ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 K F) (T : Finset F), finsetDef_360 z G → (∀ a ∈ G₀, a ∈ z.A) →
      (∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.AuxNs168 z w) → ∃ a b, logHeight (fun i => z.val (f i)) ≤
        m * aux_sym_5267 (fun β => z.val (aux_sym_343 D (u β))) (fun β i => z.val (u β i)) a b +
          C * (finrank ℚ F + ∑ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) + ∑ c ∈ T, logHeight₁ c)

def numberFieldFinsetDef : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι] (g : ι → K) (G₀ : Finset K),
  (∀ a ∈ G₀, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range g)) a) → ∃ (h : MvPolynomial ι ℤ) (C : ℝ),
    aeval g h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 K F), (∀ i, g i ∈ z.A) → (aeval g h)⁻¹ ∈ z.A →
      ∀ a ∈ insert (aeval g h)⁻¹ (G₀ : Set K), a ∈ z.A →
        logHeight₁ (z.val a) ≤ C * (finrank ℚ F + ∑ i, logHeight₁ (z.val (g i)))

def AuxNs705 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : AuxNs400 k K)
  (Δ : AuxNs4000 Y) (p m r : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) (t : Fin r → k), (⊤ : IntermediateField ℚ k).FG →
  IsTranscendenceBasis ℚ t → Δ.algHomDef_213 m τ f → ∃ G G₀ : Finset K, (∀ i, f i / f 0 ∈ G₀) ∧ ∀ d, ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 K F) (T : Finset F), finrank ℚ F = d → finsetDef_360 z G →
      (∀ a ∈ G₀, a ∈ z.A) → (∀ q : ℚ, (q : K) ∈ z.A) → (∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.AuxNs168 z w) →
        ∀ a ∈ G₀, logHeight₁ (z.val a) ≤ C * (1 + Real.log |(discr F : ℝ)| +
          ∑ i, logHeight₁ (z.val (algebraMap k K (t i))) + ∑ c ∈ T, logHeight₁ c)

def AuxNs3083 {F E : Type} [Field F] [Field E] (π : AuxStruct13 F E) : Prop := ∀ a, a ∈ π.A ∨ (a⁻¹ ∈ π.A ∧ π.val a⁻¹ = 0)

def intermediateFieldMvpolyPolyDef_5 : Prop := ∀ (F E : Type) [Field F] [CharZero F] [Field E] [CharZero E] (r : ℕ) (t : Fin r → F)
  (θ : F) (P : Polynomial (MvPolynomial (Fin r) ℚ)) (t₀ : Fin r → ℚ) (aux_sym_10320 : E), AlgebraicIndependent ℚ t →
  IntermediateField.adjoin ℚ (insert θ (Set.range t)) = ⊤ → P.Monic → Irreducible P →
  P.eval₂ (aeval t : MvPolynomial (Fin r) ℚ →ₐ[ℚ] F).toRingHom θ = 0 →
  Polynomial.aeval aux_sym_10320 (P.map (eval t₀)) = 0 → Polynomial.aeval aux_sym_10320 (P.map (eval t₀)).derivative ≠ 0 →
    ∃ π : AuxStruct13 F E, AuxNs3083 π ∧ θ ∈ π.A ∧ π.val θ = aux_sym_10320 ∧ ∀ i, t i ∈ π.A ∧ π.val (t i) = t₀ i

def mvpolyLocalizationAlgHomDef_2 : Prop := ∀ (r : ℕ) (ι : Type) [Finite ι] (h : MvPolynomial (Fin r) ℚ) (C : ℝ), h ≠ 0 →
  {c : ι → FractionRing (MvPolynomial (Fin r) ℚ) | ∀ (a : ι → MvPolynomial (Fin r) ℚ) (b : MvPolynomial (Fin r) ℚ)
    (t₀ : Fin r → ℤ), (∀ i, c i * algebraMap _ _ b = algebraMap _ _ (a i)) → eval (fun j => (t₀ j : ℚ)) (h * b) ≠ 0 →
      ∀ i, logHeight₁ (eval (fun j => (t₀ j : ℚ)) (a i) / eval (fun j => (t₀ j : ℚ)) b) ≤
        C * (1 + ∑ j, logHeight₁ (t₀ j : ℚ))}.Finite

def intermediateFieldNumberFieldFinrankDef_42 : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [Finite ι] (r : ℕ) (t : Fin r → F)
  (C : ℕ → ℝ), (⊤ : IntermediateField ℚ F).FG → IsTranscendenceBasis ℚ t →
  {σ : ι → F | ∀ (E : Type) [Field E] [NumberField E] (π : AuxStruct13 F E), AuxNs3083 π → (∀ j, t j ∈ π.A) → (∀ i, σ i ∈ π.A) →
    ∀ i, logHeight₁ (π.val (σ i)) ≤
      C (finrank ℚ E) * (1 + Real.log |(discr E : ℝ)| + ∑ j, logHeight₁ (π.val (t j)))}.Finite

def auxDef_14194 : Prop := derivationDef_4 → auxDef_196 → derivationAlgHomDef_35

def auxDef_7117 : Prop := finsetDef_4 → auxDef_5635 → derivationAlgHomDef_35 → intermediateFieldNumberFieldPlaceDef_5

def AuxNs4994 : Prop := AuxNs100 → derivationAlgHomDef_35 → intermediateFieldNumberFieldPlaceDef_5 → numberFieldFinsetDef → AuxNs705

def auxDef_4392 : Prop := intermediateFieldMvpolyPolyDef_5 → mvpolyLocalizationAlgHomDef_2 → intermediateFieldNumberFieldFinrankDef_42

def auxDef_1675 : Prop :=
  auxDef_5635 → mvpolyAlgHomFinsetDef_2 → numberFieldFinsetDef → AuxNs705 → intermediateFieldNumberFieldFinrankDef_42 → intermediateFieldMvpolyFinsetDef_3

def auxDef_5552 : Prop := intermediateFieldMvpolyFinsetDef_3 → intermediateFieldDef_24

def auxDef_5337 : Prop := intermediateFieldMvpolyFinsetDef_3 → intermediateFieldMvpolyAevalDef_9

theorem aux_lem_9365 (frames : AuxNs100) (loc : derivationDef_4) (ev : auxDef_196) (aux_sym_1588 : finsetDef_4)
    (place : auxDef_5635) (point : mvpolyAlgHomFinsetDef_2) (alg : numberFieldFinsetDef) (above : intermediateFieldMvpolyPolyDef_5)
    (rat : mvpolyLocalizationAlgHomDef_2) (bound : auxDef_14194) (rel : auxDef_7117) (height : AuxNs4994)
    (aux_sym_4789 : auxDef_4392) (image : auxDef_1675) (dense : auxDef_5552)
    (lang : auxDef_5337) : intermediateFieldMvpolyFinsetDef_3 ∧ intermediateFieldDef_24 ∧ intermediateFieldMvpolyAevalDef_9 :=
  have h := image place point alg (height frames (bound loc ev) (rel aux_sym_1588 place (bound loc ev)) alg) (aux_sym_4789 above rat)
  ⟨h, dense h, lang h⟩

end aux_sym_5167.AuxNs5216
