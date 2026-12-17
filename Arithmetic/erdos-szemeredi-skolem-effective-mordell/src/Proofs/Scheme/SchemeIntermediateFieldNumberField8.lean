module
public import Proofs.IntermediateField.IntermediateFieldValuationLinIndep
public import Proofs.IntermediateField.IntermediateFieldNumberField4

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain AuxNs4886 Dual Matrix
open scoped NNReal ENNReal

def auxDef_6025 {K Ω : Type} [Field K] [Field Ω] {A : AuxNs6036 K} {i : K →+* Ω} (P : A.aux_decl_252 i)
    (χ : A.auxDef_212 →+* Ω) : Prop := (Additive.toMul P).left =
  Spec.map (CommRingCat.ofHom χ) ≫ A.toOver.left.fromSpecStalk (genericPoint A.toOver.left)

def ringHomAlgHomDef_72 {K : Type} [Field K] (A : AuxNs6036 K) (n : ℕ) (φ : A.auxDef_212 →ₐ[K] A.auxDef_212) : Prop :=
  ∃ P : A.aux_decl_252 (algebraMap K A.auxDef_212), auxDef_6025 P (RingHom.id _) ∧ auxDef_6025 (n • P) (φ : _ →+* _)

def ringHomAlgHomDef_2 {K F : Type} [Field K] [Field F] [Algebra aux_sym_7787 F] (A : AuxNs6036 K) (a : K →+* aux_sym_7787)
    (ψ : A.auxDef_212 →+* F) (g : ℕ) : Prop :=
  (∃ (Φ : Type) (_ : Field Φ) (_ : Algebra aux_sym_7787 Φ) (i₁ i₂ μ : F →ₐ[aux_sym_7787] Φ)
    (P Q : A.aux_decl_252 ((algebraMap aux_sym_7787 Φ).comp a)) (φ : Φ) (x : Fin (g + g) → Φ), ringHomAlgHomDef_68 i₁ i₂ ∧ AuxNs412 μ i₂ ∧
    auxDef_6025 P ((i₁ : F →+* Φ).comp ψ) ∧ auxDef_6025 Q ((i₂ : F →+* Φ).comp ψ) ∧
    auxDef_6025 (P + Q) ((μ : F →+* Φ).comp ψ) ∧ ringHomAlgHomComplexDef_11 φ x) ∧
  ∃ (ι : F →ₐ[aux_sym_7787] F) (P : A.aux_decl_252 ((algebraMap aux_sym_7787 F).comp a)), auxDef_6025 P ψ ∧
    auxDef_6025 (-P) ((ι : F →+* F).comp ψ)

def AuxNs395.auxDef_13857 {K F : Type} [Field K] [Field F] [Algebra aux_sym_7787 F] (G : AuxNs395 F) (A : AuxNs6036 K)
    (ψ : A.auxDef_212 →+* F) : Prop := ∀ (n : ℕ) φ (ν : F →ₐ[aux_sym_7787] F), ringHomAlgHomDef_72 A n φ → (∀ y, ν (ψ y) = ψ (φ y)) →
  G.pt ν = n • G.pt (AlgHom.id aux_sym_7787 F)

structure MatrixRingHomAlgHomStruct [Algebra aux_sym_7787 ℂ] {K E F : Type} [Field K] [Field E] [Field F] [Algebra aux_sym_7787 E] [Algebra aux_sym_7787 F]
    {g M : ℕ} {A : AuxNs6036 K} {a : K →+* aux_sym_7787} (u : (Fin g → ℂ) →+ A.aux_decl_252 ((algebraMap aux_sym_7787 ℂ).comp a))
    (τ : Matrix (Fin g) (Fin g) ℂ) (x : aux_sym_10374 g M → E) (ψ : A.auxDef_212 →+* F) (j : F →ₐ[aux_sym_7787] E) :
    Prop where
  closure : AuxNs3603 a ψ
  back : Nonempty (E →ₐ[aux_sym_7787] F)
  point : ∀ z ev, AuxNs1041 τ x z ev → auxDef_6025 (u z) (((ev.comp j : F →ₐ[aux_sym_7787] ℂ) : F →+* ℂ).comp ψ)

def aux_decl_999 : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] (A : AuxNs6036 K) (i : K →+* Ω),
  (∀ χ : A.auxDef_212 →+* Ω, χ.comp (algebraMap K _) = i → ∃! P : A.aux_decl_252 i, auxDef_6025 P χ) ∧
  (∀ (P : A.aux_decl_252 i) χ, auxDef_6025 P χ → χ.comp (algebraMap K _) = i ∧ ∀ χ', auxDef_6025 P χ' → χ' = χ) ∧
  (∀ P : A.aux_decl_252 i, (∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ O) → ∃ χ, auxDef_6025 P χ) ∧
  ∀ (Ω' : Type) [Field Ω'] (l : Ω →+* Ω') (i' : K →+* Ω') (h : l.comp i = i'), Function.Injective (A.schemeRingHomDef_20 l h) ∧
    ∀ (P : A.aux_decl_252 i) χ, auxDef_6025 P χ → auxDef_6025 (A.schemeRingHomDef_20 l h P) (l.comp χ)

def continuousDef_11 : Prop := ∀ (X : Type) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] [QuasiSober X]
  [T0Space X] [Nonempty X] (f : X → X), Continuous f → topologicalKrullDim X < ⊤ → (∀ x y, x ⤳ y → f x = f y → x = y) →
    ∃ (x : X) (m : ℕ), 0 < m ∧ f^[m] x = x ∧ ∀ y, y ⤳ x → y = x

def AuxNs1019 : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AuxNs6036 K) (𝒩 : AuxNs4412 A (𝓞 K))
  (w : HeightOneSpectrum (𝓞 K)) (z : 𝒩.left), (𝒩.hom z).asIdeal = w.asIdeal →
  (∀ y, y ⤳ z → 𝒩.hom y = 𝒩.hom z → y = z) → ∃ O : Subalgebra (𝓞 K) A.auxDef_212, 𝒩.aux_sym_5398 z = O ∧
    IsSmoothPlaceInternal K O ∧ ∀ c : K, algebraMap K _ c ∈ O ↔ w.valuation K c ≤ 1

def AuxNs5202 : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AuxNs6036 K) (𝒩 : AuxNs4412 A (𝓞 K))
  (w : HeightOneSpectrum (𝓞 K)) (n : ℕ), 0 < n → auxDef_7089 𝒩 → ∃ (z : 𝒩.left) (O : Subalgebra (𝓞 K) A.auxDef_212)
    (m : ℕ) (φ : A.auxDef_212 →ₐ[K] A.auxDef_212), 0 < m ∧ 𝒩.aux_sym_5398 z = O ∧ IsSmoothPlaceInternal K O ∧
      (∀ c : K, algebraMap K _ c ∈ O ↔ w.valuation K c ≤ 1) ∧ ringHomAlgHomDef_72 A (n ^ m) φ ∧ ∀ x, φ x ∈ O ↔ x ∈ O

def AuxNs6421 : Prop := numberFieldRingHomDef_7 fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : aux_sym_3292) w (O : Subalgebra (𝓞 L) K)
  (T : Fin g → K) (v : Valuation F ℝ≥0), s.AuxNs4698 a w → AuxStruct170 w O T → AuxNs146 L T →
    (∀ c, v (algebraMap aux_sym_7787 F c) = s.v c) → (∀ x, x ∈ O ↔ v (ψ x) ≤ 1) → AuxNs3083 s v ∧ AuxNs564 v (ψ ∘ T)

def valuationAlgHomSubalgebraDef : Prop := numberFieldRingHomDef_7 fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : aux_sym_3292) w (O : Subalgebra (𝓞 L) K)
  (T : Fin g → K) (φ : K →ₐ[L] K), s.AuxNs4698 a w → AuxStruct170 w O T → AuxNs146 L T → (∀ x, φ x ∈ O ↔ x ∈ O) →
    ∃ (ν : F →ₐ[aux_sym_7787] F) (v : Valuation F ℝ≥0) (j : ℕ), (∀ y, ν (ψ y) = ψ (φ y)) ∧ 0 < j ∧ aux_sym_6637 v (ν ^ j) = v ∧
      AuxNs3083 s v ∧ AuxNs564 v (ψ ∘ T) ∧ ∀ x, x ∈ O ↔ v (ψ x) ≤ 1

def AuxNs384 : Prop := matrixComplexDef_82 fun g M _ τ E _ _ x => ∀ (K : Type) [Field K] [NumberField K]
  (A : AuxNs6036 K) (a : K →+* aux_sym_7787) (m : ℕ) u, AuxNs1110 A a τ m u → m ∣ M →
    ∃ (F : Type) (_ : Field F) (_ : Algebra aux_sym_7787 F) (ψ : A.auxDef_212 →+* F) (j : F →ₐ[aux_sym_7787] E),
      MatrixRingHomAlgHomStruct (g := g) u τ x ψ j

def AuxNs6364 : Prop := ∀ [Algebra aux_sym_7787 ℂ] (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1904 τ →
  AuxNs1904 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ 0 0 τ))

def algHomDef_68 : Prop := matrixComplexDef_82 fun g _ _ _ E _ _ _ => 0 < g → ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra aux_sym_7787 Φ)
  (i₁ i₂ : E →ₐ[aux_sym_7787] Φ) (φ : Φ) (x : Fin (g + g) → Φ), ringHomAlgHomDef_68 i₁ i₂ ∧ ringHomAlgHomComplexDef_11 φ x

def numberFieldRingHomAlgHomDef_15 : Prop := matrixComplexDef_82 fun g _ _ τ E _ _ x => ∀ (K F : Type) [Field K] [NumberField K] [Field F]
  [Algebra aux_sym_7787 F] (A : AuxNs6036 K) (a : K →+* aux_sym_7787) u (ψ : A.auxDef_212 →+* F) (j : F →ₐ[aux_sym_7787] E), 0 < g →
    MatrixRingHomAlgHomStruct (a := a) u τ x ψ j → ringHomAlgHomDef_2 A a ψ g

def ringHomDef_132 : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra aux_sym_7787 F] (A : AuxNs6036 K) (a : K →+* aux_sym_7787)
  (ψ : A.auxDef_212 →+* F) (g : ℕ), AuxNs3603 a ψ → ringHomAlgHomDef_2 A a ψ g → ∃ G : AuxNs395 F, G.auxDef_13857 A ψ

def AuxNs440 : Prop := auxDef_14159 fun F _ _ G _ g => ∀ (φ : F) (x : Fin g → F) (Φ : Type) [Field Φ] [Algebra aux_sym_7787 Φ]
  (i₁ i₂ : F →ₐ[aux_sym_7787] Φ) (φ' : Φ) (x' : Fin (g + g) → Φ), AuxNs19 φ x → ringHomAlgHomDef_68 i₁ i₂ → ringHomAlgHomComplexDef_11 φ' x' →
    G.auxDef_262 φ x

def intermediateFieldNumberFieldDef_2 (P : ∀ (K : IntermediateField ℚ aux_sym_7787) [NumberField K] (A : AuxNs6036 K),
    AuxNs1953 K A.auxDef_212 A.dim → Prop) : Prop :=
  ∀ (K : IntermediateField ℚ aux_sym_7787) [NumberField K] (A : AuxNs6036 K) m, m.AuxNs315 → P K A m

def aux_decl_398 : Prop := intermediateFieldNumberFieldDef_2 fun K _ A m => ∃ (F : Type) (_ : Field F) (_ : Algebra aux_sym_7787 F)
  (ψ : A.auxDef_212 →+* F) (G : AuxNs395 F), AuxNs3603 (algebraMap K aux_sym_7787) ψ ∧
    AuxNs769 (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ G.auxDef_262 (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ G.auxDef_13857 A ψ

def auxDef_11312 : Prop := ∀ (F : Type) [Field F] [Algebra aux_sym_7787 F] (s : aux_sym_3292) (g : ℕ) (φ : F) (x : Fin g → F),
  (∀ v t, valuationNnrealDef_17 s v (aux_sym_198 aux_sym_7787 φ x) t → RegularOnInternal aux_sym_7787 {y | v y ≤ 1} (aux_sym_198 aux_sym_7787 φ x) → t ≤ 1) ∧
  (AuxNs769 φ x → ∃ n : ℕ, 0 < n ∧ ∀ s' : aux_sym_3292, s'.v n * valuationEnnrealNnrealDef s' φ x ≤ 1)

def AuxNs377 {K F : Type} [Field K] [Field F] [Algebra aux_sym_7787 F] {g : ℕ} (a : K →+* aux_sym_7787) (𝔞 : Set K) (φ : F)
    (x : Fin g → F) : Prop := ∀ c ∈ 𝔞, ∀ s : aux_sym_3292, s.v (a c) * valuationEnnrealNnrealDef s φ x ≤ 1

def ringHomAlgHomCoeffDef_2 : Prop := intermediateFieldNumberFieldDef_2 fun K _ A m => ∃ (F : Type) (_ : Field F) (_ : Algebra aux_sym_7787 F)
  (ψ : A.auxDef_212 →+* F), AuxNs3603 (algebraMap K aux_sym_7787) ψ ∧ AuxNs769 (ψ m.coeff) (fun j => ψ (m.coord j)) ∧
    ∀ 𝒩 : AuxNs4412 A (𝓞 K), auxDef_7089 𝒩 ∨ IsProper 𝒩.hom → AuxNs377 (algebraMap K aux_sym_7787)
      (𝒩.aux_decl_480 (m.kaehlerAlgHomCoeffDef K A.auxDef_212)) (ψ m.coeff) fun j => ψ (m.coord j)

def AuxNs4218 : Prop := numberFieldRingHomDef_7 fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : AuxNs1953 L K g),
  AuxNs769 (ψ m.coeff) (fun j => ψ (m.coord j)) → ∃ c ∈ smoothMultipliers_2 L (𝓞 L) (m.kaehlerAlgHomCoeffDef L K), c ≠ 0

def AuxNs5103 : Prop := numberFieldRingHomDef_7 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : AuxNs1953 L K g)
  (𝔞 : Submodule (𝓞 L) L) (H : ℝ), 𝔞 ≠ ⊥ → AuxNs377 a 𝔞 (ψ m.coeff) (fun j => ψ (m.coord j)) → auxDef_326 m H →
    auxDef_3860 m (𝔞 : Set L) H

def numberFieldDef_193 : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AuxNs1953 L K g)
  (𝔞 : Set L) (H : ℝ), auxDef_10208 m → (∃ c ∈ smoothMultipliers_2 L (𝓞 L) (m.kaehlerAlgHomCoeffDef L K), c ≠ 0) →
    smoothMultipliers_2 L (𝓞 L) (m.kaehlerAlgHomCoeffDef L K) ⊆ 𝔞 → auxDef_3860 m 𝔞 H → auxDef_326 m H

end aux_sym_5167.aux_sym_6953.AuxNs4104
