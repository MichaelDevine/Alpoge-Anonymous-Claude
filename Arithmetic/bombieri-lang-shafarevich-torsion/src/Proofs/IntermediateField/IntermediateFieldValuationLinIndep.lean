module
public import Proofs.General.AuxLemmas259

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual IntermediateField
open scoped NNReal ENNReal

variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra aux_sym_7787 F] [Algebra aux_sym_7787 E] [Algebra aux_sym_7787 Ω] {g : ℕ}

abbrev aux_sym_6637 (w : Valuation Ω ℝ≥0) (a : F →ₐ[aux_sym_7787] Ω) : Valuation F ℝ≥0 := w.comap (a : F →+* Ω)

def AuxNs412 (a : F →ₐ[aux_sym_7787] Ω) (b : E →ₐ[aux_sym_7787] Ω) : Prop := letI := (b : E →+* Ω).toAlgebra
  ∀ (n : ℕ) (x : Fin n → F), LinearIndependent aux_sym_7787 x → LinearIndependent E (a ∘ x)

def valuationAlgHomNnrealDef (s : aux_sym_3292) (w : Valuation Ω ℝ≥0) : Prop := (∀ c, w (algebraMap aux_sym_7787 Ω c) = s.v c) ∧ ∀ x, ∃ c, w x = s.v c

def valuationRingHomAlgHomDef_2 (b : E →ₐ[aux_sym_7787] Ω) (w : Valuation Ω ℝ≥0) (t : Fin g → Ω) : Prop := letI := (b : E →+* Ω).toAlgebra
  AuxNs4021 (aux_sym_6637 w b) w t

def aux_sym_311 (s : aux_sym_3292) (w : Valuation Ω ℝ≥0) (a : F →ₐ[aux_sym_7787] Ω) (b : E →ₐ[aux_sym_7787] Ω) : Prop := ∀ (n : ℕ) (x : Fin n → F),
  (∀ c : Fin n → aux_sym_7787, w (a (∑ i, c i • x i)) = Finset.univ.sup fun i => s.v (c i)) →
    ∀ e : Fin n → E, w (∑ i, a (x i) * b (e i)) = Finset.univ.sup fun i => w (b (e i))

def valuationNnrealDef_12 (s : aux_sym_3292) (g : ℕ) (v : Valuation F ℝ≥0) : Prop := ∃ T : Fin g → F, ValuationNnrealStruct s v T

def AuxNs5502 (w : Valuation Ω ℝ≥0) (K S : Set Ω) : Prop :=
  ∀ x ∈ K, w x ≤ 1 → ∃ a ∈ Subring.closure S, ∃ b ∈ Subring.closure S, w b = 1 ∧ x * b = a

def AuxNs2493 (s : aux_sym_3292) (v : Valuation F ℝ≥0) (K : Subfield F) (π : aux_sym_7787) : Prop :=
  algebraMap aux_sym_7787 F π ∈ K ∧ π ≠ 0 ∧ s.v π < 1 ∧ ∀ x ∈ K, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n

def auxDef_3499 (s : aux_sym_3292) (L : Subfield aux_sym_7787) : Prop := ∀ c, s.v c ≤ 1 → ∃ d ∈ L, s.v (c - d) < 1

structure AuxNs395 (F : Type) [Field F] [Algebra aux_sym_7787 F] where
  P : ∀ (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω], AddCommGrpCat.{0}
  map : ∀ {Ω Ω' : Type} [Field Ω] [Algebra aux_sym_7787 Ω] [Field Ω'] [Algebra aux_sym_7787 Ω'], (Ω →ₐ[aux_sym_7787] Ω') → P Ω →+ P Ω'
  pt : ∀ {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω], (F →ₐ[aux_sym_7787] Ω) → P Ω
  injective : ∀ {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (a b : F →ₐ[aux_sym_7787] Ω), pt a = pt b → a = b
  map_pt : ∀ {Ω Ω' : Type} [Field Ω] [Algebra aux_sym_7787 Ω] [Field Ω'] [Algebra aux_sym_7787 Ω'] (l : Ω →ₐ[aux_sym_7787] Ω')
    (a : F →ₐ[aux_sym_7787] Ω), map l (pt a) = pt (l.comp a)
  add : ∀ {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (a b : F →ₐ[aux_sym_7787] Ω), AuxNs412 a b →
    ∃ c, pt c = pt a + pt b ∧ AuxNs412 c b
  neg : ∃ ι : F →ₐ[aux_sym_7787] F, pt ι = -pt (AlgHom.id aux_sym_7787 F)

def auxDef_13617 (a b : F →ₐ[aux_sym_7787] Ω) (φ : F) (x : Fin g → F) : ⋀[Ω]^(g + g) Ω[Ω⁄aux_sym_7787] :=
  aux_sym_198 aux_sym_7787 (a φ * b φ) (Fin.append (a ∘ x) (b ∘ x))

def AuxNs395.algHomDef_268 (G : AuxNs395 F) (P : ∀ (Φ : Type) [Field Φ] [Algebra aux_sym_7787 Φ] (_ _ _ : F →ₐ[aux_sym_7787] Φ), Prop) : Prop :=
  ∀ (Φ : Type) [Field Φ] [Algebra aux_sym_7787 Φ] (a b c : F →ₐ[aux_sym_7787] Φ), ringHomAlgHomDef_68 a b → G.pt c = G.pt a + G.pt b → P Φ a b c

def AuxNs395.auxDef_262 (G : AuxNs395 F) (φ : F) (x : Fin g → F) : Prop := AuxNs146 aux_sym_7787 x ∧ φ ≠ 0 ∧
  G.algHomDef_268 fun _ _ _ a b c => auxDef_13617 c b φ x = auxDef_13617 a b φ x ∨ auxDef_13617 c b φ x = -auxDef_13617 a b φ x

def valuationAlgHomNnrealDef_10 (P : ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra aux_sym_7787 F] [Algebra aux_sym_7787 E] [Algebra aux_sym_7787 Ω],
    (F →ₐ[aux_sym_7787] Ω) → (E →ₐ[aux_sym_7787] Ω) → aux_sym_3292 → Valuation Ω ℝ≥0 → Prop) : Prop :=
  ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra aux_sym_7787 F] [Algebra aux_sym_7787 E] [Algebra aux_sym_7787 Ω] a b s w,
    valuationAlgHomNnrealDef s w → P F E Ω a b s w

def AuxNs4365 : Prop := ∀ (k F E Ω : Type) [Field k] [IsAlgClosed k] [Field F] [Field E] [Field Ω]
  [Algebra k F] [Algebra k E] [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω] (a : F →ₐ[k] Ω) (g : ℕ) (T : Fin g → F),
  Algebra.IsSeparable (adjoin k (Set.range T)) F → AlgebraicIndependent E (a ∘ T) →
    ∀ (n : ℕ) (x : Fin n → F), LinearIndependent k x → LinearIndependent E (a ∘ x)

def AuxNs4295 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra aux_sym_7787 F] [Algebra aux_sym_7787 E],
  (∀ (g : ℕ) (T : Fin g → F), AuxNs146 aux_sym_7787 T → ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra aux_sym_7787 Φ) (i₁ : F →ₐ[aux_sym_7787] Φ)
    (i₂ : E →ₐ[aux_sym_7787] Φ), ringHomAlgHomDef_68 i₁ i₂) ∧ ∀ (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (a : F →ₐ[aux_sym_7787] Ω)
  (b : E →ₐ[aux_sym_7787] Ω), (AuxNs412 a b → AuxNs412 b a) ∧
    (ringHomAlgHomDef_68 a b ↔ AuxNs412 a b ∧ adjoin aux_sym_7787 (Set.range a ∪ Set.range b) = ⊤) ∧
    ∀ (Φ : Type) [Field Φ] [Algebra aux_sym_7787 Φ] (i₁ : F →ₐ[aux_sym_7787] Φ) (i₂ : E →ₐ[aux_sym_7787] Φ), ringHomAlgHomDef_68 i₁ i₂ → AuxNs412 a b →
      ∃ l : Φ →ₐ[aux_sym_7787] Ω, l.comp i₁ = a ∧ l.comp i₂ = b

def AuxNs1545 : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] (v : Valuation F ℝ≥0) (y : F), AuxNs6535 E v y →
  ∀ x, v x ≤ 1 → ∃ a ∈ Subring.closure (insert y {z ∈ Set.range (algebraMap E F) | v z ≤ 1}),
    ∃ b ∈ Subring.closure (insert y {z ∈ Set.range (algebraMap E F) | v z ≤ 1}), v b = 1 ∧ x * b = a

def auxDef_6737 : Prop := valuationNnrealDef_25 fun F _ _ s v => (AuxNs3083 s v → valuationAlgHomNnrealDef s v) ∧ ∀ g, valuationNnrealDef_12 s g v →
  ∃ S : Finset F, (∀ x ∈ S, v x ≤ 1) ∧ AuxNs5502 v Set.univ (S ∪ algebraMap aux_sym_7787 F '' {c | s.v c ≤ 1})

def AuxNs6152 : Prop := valuationAlgHomNnrealDef_10 fun F _ _ _ _ _ _ _ _ a b s w => ∀ (g : ℕ) (T : Fin g → F),
  valuationNnrealDef_12 s g (aux_sym_6637 w a) → valuationRingHomAlgHomDef_2 b w (a ∘ T) → aux_sym_311 s w a b

def auxDef_4719 : Prop := valuationAlgHomNnrealDef_10 fun F _ _ _ _ _ _ _ _ a b s w => aux_sym_311 s w a b → aux_sym_311 s w b a ∧
  (∀ (g : ℕ) (T : Fin g → F), AuxNs4021 s.v (aux_sym_6637 w a) T → valuationRingHomAlgHomDef_2 b w (a ∘ T)) ∧
  ∀ g, valuationNnrealDef_12 s g (aux_sym_6637 w a) → AuxNs412 a b

def FreeRing : Prop := valuationAlgHomNnrealDef_10 fun _ _ _ _ _ _ _ _ _ a b s w => ∀ g, ringHomAlgHomDef_68 a b → valuationNnrealDef_12 s g (aux_sym_6637 w a) →
  aux_sym_311 s w a b → AuxNs5502 w Set.univ (a '' {x | w (a x) ≤ 1} ∪ b '' {x | w (b x) ≤ 1}) ∧
    (AuxNs3083 s (aux_sym_6637 w b) → AuxNs3083 s w)

def auxDef_5916 : Prop := valuationAlgHomNnrealDef_10 fun _ _ _ _ _ _ _ _ _ a b s w => ∀ g w', valuationAlgHomNnrealDef s w' → ringHomAlgHomDef_68 a b →
  valuationNnrealDef_12 s g (aux_sym_6637 w a) → aux_sym_311 s w a b → aux_sym_311 s w' a b → aux_sym_6637 w' a = aux_sym_6637 w a → aux_sym_6637 w' b = aux_sym_6637 w b → w' = w

def algHomDef_23 : Prop := ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra aux_sym_7787 F] [Algebra aux_sym_7787 E]
  [Algebra aux_sym_7787 Ω] (a : F →ₐ[aux_sym_7787] Ω) (b : E →ₐ[aux_sym_7787] Ω) s g v u, ringHomAlgHomDef_68 a b → valuationNnrealDef_12 s g v → valuationAlgHomNnrealDef s u →
    ∃ w, valuationAlgHomNnrealDef s w ∧ aux_sym_6637 w a = v ∧ aux_sym_6637 w b = u ∧ aux_sym_311 s w a b

def AuxNs1549 : Prop := valuationAlgHomNnrealDef_10 fun F E _ _ _ _ _ _ _ a b s w => ∀ (g g' : ℕ) (T : Fin g → F) (T' : Fin g' → E),
  ringHomAlgHomDef_68 a b → AuxNs3083 s w → ValuationNnrealStruct s (aux_sym_6637 w a) T → ValuationNnrealStruct s (aux_sym_6637 w b) T' →
    (aux_sym_311 s w a b ↔ AuxNs564 w (Fin.append (a ∘ T) (b ∘ T')))

def AuxNs4065 : Prop := valuationAlgHomNnrealDef_10 fun F E Ω _ _ _ _ _ _ b e s w => ∀ (g : ℕ) (Φ : Type) [Field Φ] [Algebra aux_sym_7787 Φ]
  (i₁ i₂ c : F →ₐ[aux_sym_7787] Φ) (l : Φ →ₐ[aux_sym_7787] Ω) (u : F →ₐ[aux_sym_7787] E), ringHomAlgHomDef_68 i₁ i₂ → l.comp i₁ = e.comp u →
  l.comp i₂ = b → valuationNnrealDef_12 s g (aux_sym_6637 w b) → valuationNnrealDef_12 s g (aux_sym_6637 w (l.comp c)) → aux_sym_311 s w b e →
    aux_sym_311 s (aux_sym_6637 w l) c i₁ → aux_sym_311 s w (l.comp c) e

def AuxNs132 : Prop := ∀ (F Φ : Type) [Field F] [Field Φ] [Algebra aux_sym_7787 F] [Algebra aux_sym_7787 Φ] (a b c : F →ₐ[aux_sym_7787] Φ)
  s (w : Valuation Φ ℝ≥0) (g : ℕ) (φ : F) (x : Fin g → F) (t₁ t₂ : ℝ≥0), ringHomAlgHomDef_68 a b → ringHomAlgHomDef_68 c b → AuxNs146 aux_sym_7787 x →
  φ ≠ 0 → auxDef_13617 c b φ x = auxDef_13617 a b φ x ∨ auxDef_13617 c b φ x = -auxDef_13617 a b φ x → AuxNs3083 s w → aux_sym_311 s w a b →
  valuationNnrealDef_17 s (aux_sym_6637 w a) (aux_sym_198 aux_sym_7787 φ x) t₁ → valuationNnrealDef_17 s (aux_sym_6637 w b) (aux_sym_198 aux_sym_7787 φ x) t₂ →
    ∃ t₃, valuationNnrealDef_17 s (aux_sym_6637 w c) (aux_sym_198 aux_sym_7787 φ x) t₃ ∧ t₁ ≤ t₃ ∧ (aux_sym_311 s w c b ↔ t₃ = t₁)

def AuxNs747 : Prop := valuationAlgHomNnrealDef_10 fun F E _ _ _ _ _ _ _ a b s w => ∀ (L : Subfield aux_sym_7787) (K₁ : Subfield F)
  (K₂ : Subfield E) (π π₂ : aux_sym_7787), aux_sym_311 s w a b → auxDef_3499 s L → π ∈ L → (∀ c ∈ L, algebraMap aux_sym_7787 F c ∈ K₁) →
  (∀ c ∈ L, algebraMap aux_sym_7787 E c ∈ K₂) → AuxNs2493 s (aux_sym_6637 w a) K₁ π → AuxNs2493 s (aux_sym_6637 w b) K₂ π₂ →
    AuxNs2493 s w (Subfield.closure (a '' K₁ ∪ b '' K₂)) π₂ ∧ AuxNs5502 w (Subfield.closure (a '' K₁ ∪ b '' K₂))
      (a '' {x ∈ K₁ | w (a x) ≤ 1} ∪ b '' {x ∈ K₂ | w (b x) ≤ 1})

def AuxNs354 : Prop := ∀ s : aux_sym_3292, ∃ L : Subfield aux_sym_7787, auxDef_3499 s L ∧ ∀ (F : Type) [Field F] [Algebra aux_sym_7787 F]
  (v : Valuation F ℝ≥0) K π, (∀ c, v (algebraMap aux_sym_7787 F c) = s.v c) → AuxNs2493 s v K π →
    AuxNs2493 s v (Subfield.closure (K ∪ algebraMap aux_sym_7787 F '' L)) π

def algHomSubfieldFinsetDef : Prop := valuationNnrealDef_25 fun F _ _ s v => ∀ v' (S : Finset F) (C : Finset aux_sym_7787), AuxNs3083 s v →
  AuxNs3083 s v' → ∃ (L : Subfield aux_sym_7787) (π : aux_sym_7787), auxDef_3499 s L ∧ π ∈ L ∧ (C : Set aux_sym_7787) ⊆ L ∧
    AuxNs2493 s v (Subfield.closure (S ∪ algebraMap aux_sym_7787 F '' L)) π ∧
    AuxNs2493 s v' (Subfield.closure (S ∪ algebraMap aux_sym_7787 F '' L)) π

def AuxNs4311 : Prop := valuationNnrealDef_25 fun F _ _ s v => ∀ (g : ℕ) (φ : F) (x : Fin g → F) (L : Subfield aux_sym_7787)
  (K : Subfield F) (π : aux_sym_7787) (t : ℝ≥0), auxDef_3499 s L → π ∈ L → (∀ c ∈ L, algebraMap aux_sym_7787 F c ∈ K) → AuxNs2493 s v K π →
  adjoin aux_sym_7787 (K : Set F) = ⊤ → φ ∈ K → (∀ i, x i ∈ K) → AuxNs146 aux_sym_7787 x → φ ≠ 0 → valuationNnrealDef_17 s v (aux_sym_198 aux_sym_7787 φ x) t →
    ∃ n : ℤ, t = s.v π ^ n

def auxDef_14159 (P : ∀ (F : Type) [Field F] [Algebra aux_sym_7787 F], AuxNs395 F → aux_sym_3292 → ℕ → Prop) : Prop :=
  ∀ (F : Type) [Field F] [Algebra aux_sym_7787 F] G s g, P F G s g

def auxDef_82 : Prop := auxDef_14159 fun F _ _ G _ g => ∀ (T : Fin g → F) (E Ψ : Type) [Field E] [Field Ψ]
  [Algebra aux_sym_7787 E] [Algebra aux_sym_7787 Ψ] (c : F →ₐ[aux_sym_7787] Ψ) (e : E →ₐ[aux_sym_7787] Ψ) (a : F →ₐ[aux_sym_7787] E), AuxNs146 aux_sym_7787 T →
  ringHomAlgHomDef_68 c e → ∃ τ : Ψ ≃ₐ[aux_sym_7787] Ψ, (∀ y, τ (e y) = e y) ∧ ringHomAlgHomDef_68 ((τ : Ψ →ₐ[aux_sym_7787] Ψ).comp c) e ∧
    G.pt ((τ : Ψ →ₐ[aux_sym_7787] Ψ).comp c) = G.pt c + G.pt (e.comp a)

def valuationNnrealDef_18 : Prop := auxDef_14159 fun F _ _ G s g => ∀ (φ : F) (x : Fin g → F) v v', G.auxDef_262 φ x →
  valuationEnnrealNnrealDef s φ x < ⊤ → valuationNnrealDef_12 s g v → valuationNnrealDef_12 s g v' → ∃ (𝒞 : Set (Valuation F ℝ≥0)) (N : Valuation F ℝ≥0 → ℝ≥0),
    v ∈ 𝒞 ∧ v' ∈ 𝒞 ∧ (∀ y ∈ 𝒞, valuationNnrealDef_17 s y (aux_sym_198 aux_sym_7787 φ x) (N y)) ∧ (∃ z ∈ 𝒞, ∀ y ∈ 𝒞, N y ≤ N z) ∧
    G.algHomDef_268 fun _ _ _ a b c => ∀ w, AuxNs3083 s w → aux_sym_311 s w a b → aux_sym_6637 w a ∈ 𝒞 → aux_sym_6637 w b ∈ 𝒞 → aux_sym_6637 w c ∈ 𝒞

def AuxNs792 : Prop := valuationNnrealDef_25 fun F _ _ s v => ∀ (g : ℕ) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] [IsAlgClosed Ω]
  (w : Valuation Ω ℝ≥0) (ι : v.valuationSubring →+* IsLocalRing.ResidueField w.valuationSubring), valuationNnrealDef_12 s g v →
  valuationAlgHomNnrealDef s w → (∀ x, ι x = 0 ↔ v x < 1) →
  (∀ c h h', ι ⟨algebraMap aux_sym_7787 F c, h⟩ = IsLocalRing.residue _ ⟨algebraMap aux_sym_7787 Ω c, h'⟩) →
    ∃ a : F →ₐ[aux_sym_7787] Ω, aux_sym_6637 w a = v ∧ ∀ x h h', ι ⟨x, h⟩ = IsLocalRing.residue _ ⟨a x, h'⟩

def AuxNs6310 : Prop := ∀ (F Φ : Type) [Field F] [Field Φ] [Algebra aux_sym_7787 F] [Algebra aux_sym_7787 Φ] (a b c : F →ₐ[aux_sym_7787] Φ) s
  (w : Valuation Φ ℝ≥0) (g : ℕ), ringHomAlgHomDef_68 a b → valuationAlgHomNnrealDef s w → aux_sym_311 s w a b → valuationNnrealDef_12 s g (aux_sym_6637 w a) →
  valuationNnrealDef_12 s g (aux_sym_6637 w c) → ¬aux_sym_311 s w c b → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra aux_sym_7787 Ω) (w₀ : Valuation Ω ℝ≥0)
    (l l' : Φ →ₐ[aux_sym_7787] Ω), valuationAlgHomNnrealDef s w₀ ∧ aux_sym_6637 w₀ l = w ∧ aux_sym_6637 w₀ l' = w ∧ l'.comp b = l.comp b ∧
      (∀ f, w (c f) ≤ 1 → w₀ (l' (c f) - l (c f)) < 1) ∧ ∃ f, valuationRingHomAlgHomDef_2 (l.comp a) w₀ ![l' (a f)]

def AuxNs373 : Prop := valuationNnrealDef_25 fun Ψ _ _ s W => ∀ (τ : Ψ ≃ₐ[aux_sym_7787] Ψ) (ρ δ : ℝ≥0), valuationAlgHomNnrealDef s W → ρ < 1 → 0 < δ →
  (∀ f, W (τ f - f) ≤ ρ * W f) → ∃ n₀, ∀ n ≥ n₀, ∀ f, W ((τ ^ s.p ^ n) f - f) ≤ δ * W f

def AuxNs395.AuxNs193 (G : AuxNs395 F) (s : aux_sym_3292) (g : ℕ) (w₀ : Valuation Ω ℝ≥0) (h : G.P Ω) : Prop :=
  ∃ (Ψ : Type) (_ : Field Ψ) (_ : Algebra aux_sym_7787 Ψ) (W : Valuation Ψ ℝ≥0) (c : F →ₐ[aux_sym_7787] Ψ) (e : Ω →ₐ[aux_sym_7787] Ψ)
    (τ : Ψ ≃ₐ[aux_sym_7787] Ψ) (ρ : ℝ≥0), valuationAlgHomNnrealDef s W ∧ aux_sym_6637 W e = w₀ ∧ aux_sym_311 s W c e ∧ valuationNnrealDef_12 s g (aux_sym_6637 W c) ∧
    (∀ y, τ (e y) = e y) ∧ G.pt ((τ : Ψ →ₐ[aux_sym_7787] Ψ).comp c) = G.pt c + G.map e h ∧ ρ < 1 ∧ ∀ f, W (τ f - f) ≤ ρ * W f

def AuxNs972 : Prop := auxDef_14159 fun F _ _ G s g => ∀ (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (w₀ : Valuation Ω ℝ≥0)
  (u u' : F →ₐ[aux_sym_7787] Ω) (x : Valuation F ℝ≥0), valuationAlgHomNnrealDef s w₀ → aux_sym_6637 w₀ u' = aux_sym_6637 w₀ u → valuationNnrealDef_12 s g (aux_sym_6637 w₀ u) →
  valuationNnrealDef_12 s g x → (∀ f, w₀ (u f) ≤ 1 → w₀ (u' f - u f) < 1) → (G.algHomDef_268 fun _ _ _ a b c => ∀ w, AuxNs3083 s w →
    aux_sym_311 s w a b → aux_sym_6637 w a = aux_sym_6637 w₀ u → aux_sym_6637 w b = x → aux_sym_311 s w c a ∧ valuationNnrealDef_12 s g (aux_sym_6637 w c)) →
      G.AuxNs193 s g w₀ (G.pt u' - G.pt u)

def AuxNs324 : Prop := auxDef_14159 fun F _ _ G s g => ∀ (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (w₀ : Valuation Ω ℝ≥0)
  (a a' : F →ₐ[aux_sym_7787] Ω) (ν : F →ₐ[aux_sym_7787] F) (m : ℕ) (η : Valuation F ℝ≥0), 0 < m →
  G.pt ν = s.p ^ m • G.pt (AlgHom.id aux_sym_7787 F) → aux_sym_6637 η ν = η → valuationNnrealDef_12 s g η → aux_sym_6637 w₀ a = η → aux_sym_6637 w₀ a' = η →
    G.AuxNs193 s g w₀ (G.pt a' - G.pt a) → ∀ f, ¬valuationRingHomAlgHomDef_2 a w₀ ![a' f]

def auxDef_50 : Prop := auxDef_14159 fun F _ _ G s g => ∀ (φ : F) (x : Fin g → F) (ν : F →ₐ[aux_sym_7787] F) (m : ℕ) η (t : ℝ≥0),
  G.auxDef_262 φ x → valuationEnnrealNnrealDef s φ x < ⊤ → 0 < m → G.pt ν = s.p ^ m • G.pt (AlgHom.id aux_sym_7787 F) → aux_sym_6637 η ν = η →
    valuationNnrealDef_17 s η (aux_sym_198 aux_sym_7787 φ x) t → valuationEnnrealNnrealDef s φ x ≤ t

def valuationAlgHomNnrealDef_23 : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] [FiniteDimensional E F]
  (u : Valuation E ℝ≥0), {v : Valuation F ℝ≥0 | v.comap (algebraMap E F) = u}.Finite

end aux_sym_5167.aux_sym_6953.AuxNs4104
