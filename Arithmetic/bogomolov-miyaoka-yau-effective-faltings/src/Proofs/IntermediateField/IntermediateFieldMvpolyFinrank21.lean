import Proofs.IntermediateField.IntermediateFieldValuationMvpoly43

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def AuxStruct2 : Prop := auxDef_1818 fun L Ω _ _ _ t => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (S : Finset Y),
  AuxNs1126 (fun b : aux_sym_3292 L t => aux_sym_156 b.1 (S : Set Y)) (.span Ω (S : Set Y)) ∧
  ∀ (b : aux_sym_3292 L t), ∀ φ ∈ Submodule.span Ω (S : Set Y), ∀ r, aux_sym_156 b.1 (S : Set Y) φ ≤ r ↔
    ∃ c : Y → Ω, (∀ s ∈ S, b.1 (c s) ≤ r) ∧ φ = ∑ s ∈ S, c s • s

def AuxNs404 : Prop := auxDef_1818 fun L Ω _ _ _ t => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (ν : aux_sym_3292 L t → Y → ℝ≥0)
  (U : Submodule Ω Y) (f : Y →ₗ[Ω] Y) (S : Finset Y), AuxNs1126 ν U → ∃ (ν' : aux_sym_3292 L t → Y → ℝ≥0) (U' : Submodule Ω Y),
    AuxNs1126 ν' U' ∧ (∀ φ ∈ U, f φ ∈ U' ∧ ∀ b, ν' b (f φ) ≤ ν b φ) ∧ AuxNs1608 ν' U' (S : Set Y) ∧
    ∀ b, ∀ ψ ∈ U', ν' b ψ ≤ 1 → ∃ φ ∈ U, ν b φ ≤ 1 ∧ ∃ c : Y → Ω, (∀ s ∈ S, b.1 (c s) ≤ 1) ∧ ψ = f φ + ∑ s ∈ S, c s • s

def AuxNs2911 : Prop := auxDef_1818 fun L Ω _ _ _ t => ∀ (J : Type) [Fintype J] (l : J → aux_sym_3292 L t → ℝ≥0), (∀ j, AuxNs32 (l j)) →
  AuxNs1126 (aux_decl_431 l) (⊤ : Submodule Ω (J → Ω)) ∧ aux_sym_2348 (aux_decl_431 l) (⊤ : Submodule Ω (J → Ω)) = -∑ j, aux_sym_181 fun b => aux_sym_6360 (l j b)

def finrankSubmoduleLinearMapDef_7 : Prop := auxDef_1818 fun L Ω _ _ _ t => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (ν : aux_sym_3292 L t → Y → ℝ≥0)
  (U : Submodule Ω Y) (u : Y →ₗ[Ω] Y), AuxNs1126 ν U → ∃ (h_step_20693 ν₂ : aux_sym_3292 L t → Y → ℝ≥0) (U₀ U₂ : Submodule Ω Y),
    AuxNs1126 h_step_20693 U₀ ∧ AuxNs1126 ν₂ U₂ ∧ finrank Ω U₀ + finrank Ω U₂ = 2 * finrank Ω U ∧
    aux_sym_2348 h_step_20693 U₀ + aux_sym_2348 ν₂ U₂ = 2 * aux_sym_2348 ν U ∧
    (∀ b, ∀ φ ∈ U₀, h_step_20693 b φ ≤ 1 → φ ∈ U ∧ ν b φ ≤ 1 ∧ u φ ∈ U ∧ ν b (u φ) ≤ 1) ∧
    ∀ b, ∀ φ ∈ U₂, ν₂ b φ ≤ 1 → ∃ ψ ∈ U, ∃ χ ∈ U, ν b ψ ≤ 1 ∧ ν b χ ≤ 1 ∧ φ = ψ + u χ

def finrankSubmoduleLinearMapDef : Prop := auxDef_1818 fun L Ω _ _ _ t => ∀ (Y Y' ι : Type) [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y']
  [Module Ω Y'] [Fintype ι] [LinearOrder ι] (ν : aux_sym_3292 L t → Y → ℝ≥0) (U : Submodule Ω Y) (p : ι → Y →ₗ[Ω] Y'),
  AuxNs1126 ν U → (∀ φ ∈ U, (∀ i, p i φ = 0) → φ = 0) → ∃ (ν' : ι → aux_sym_3292 L t → Y' → ℝ≥0) (U' : ι → Submodule Ω Y'),
    finrank Ω U = ∑ i, finrank Ω (U' i) ∧ aux_sym_2348 ν U = ∑ i, aux_sym_2348 (ν' i) (U' i) ∧ ∀ i, AuxNs1126 (ν' i) (U' i) ∧
    (∀ φ ∈ U, (∀ j, i < j → p j φ = 0) → p i φ ∈ U' i ∧ ∀ b, ν' i b (p i φ) ≤ ν b φ) ∧
    ∀ b, ∀ a ∈ U' i, ∃ φ ∈ U, (∀ j, i < j → p j φ = 0) ∧ p i φ = a ∧ ν b φ = ν' i b a

def auxDef_57 : Prop := auxDef_1818 fun L Ω _ _ _ t => ∀ φ : aux_sym_3292 L t → ℝ, AuxNs46 φ → 0 < aux_sym_181 φ →
  ∃ a : Ω, a ≠ 0 ∧ ∀ b, 0 ≤ aux_sym_6360 (b.1 a) + φ b

def algHomDef_178 : Prop := auxDef_1818 fun L Ω _ _ _ t => ∀ V : ValuationSubring Ω, (∀ c : L, algebraMap L Ω c ∈ V) →
  ∃ b : aux_sym_3292 L t, ∀ a, b.1 a ≤ 1 → a ∈ V

def auxDef_8943 : Prop := auxDef_1818 fun L Ω _ _ _ t => ∀ (ι : Type) [Fintype ι],
  (∀ Q : Finset (ι → L), 0 ∉ Q → ∃ l : ι → L, ∀ z ∈ Q, l ⬝ᵥ z ≠ 0) ∧
  (∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (a : ι → Y), a ≠ 0 → ∃ z : ι → L, z ≠ 0 ∧ ∀ l : ι → L, l ⬝ᵥ z ≠ 0 →
    ∑ i, algebraMap L Ω (l i) • a i ≠ 0) ∧ ∀ (a : ι → Ω) (l₀ : ι → L), ∑ i, algebraMap L Ω (l₀ i) * a i ≠ 0 →
    AuxNs1717 (fun b : aux_sym_3292 L t => b.1 (∑ i, algebraMap L Ω (l₀ i) * a i) = Finset.univ.sup fun i => b.1 (a i)) ∧
    ∃ Q : Finset (ι → L), 0 ∉ Q ∧ ∀ l₁ : ι → L, (∀ z ∈ Q, l₁ ⬝ᵥ z ≠ 0) → ∀ p : aux_sym_3292 L t → Prop, AuxNs1717 p →
      {c : L | ∃ b, ¬p b ∧
        b.1 (∑ i, algebraMap L Ω (l₀ i + c * l₁ i) * a i) ≠ Finset.univ.sup fun i => b.1 (a i)}.Finite

def submoduleNnrealDef : Prop := auxDef_6339 fun L Ω K _ _ _ _ _ t _ => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y]
  (Λ : ValuationSubring K → Set Y) (ν : aux_sym_3292 L t → Y → ℝ≥0) (U : Submodule Ω Y), AuxNs29 Λ ν U → 0 < aux_sym_2348 ν U →
    ∃ φ : Y, φ ≠ 0 ∧ ∀ V, Over L Ω V → φ ∈ Λ V

def auxDef_5332 : Prop := auxDef_6339 fun L Ω K _ _ _ _ _ _ x => ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K]
  [IsScalarTower Ω F K] (y : F), algebraMap F K y = x → ∀ T : Finset F, aux_sym_6166 T → ∃ (l : List F) (R : Finset F),
    AuxNs2755 Ω l ∧ aux_sym_6166 R ∧ aux_sym_7859 L Ω (listSumDef_10 K l) (aux_decl_224 K T + aux_decl_224 K R)

def AuxStruct11 : Prop := auxDef_6339 fun L Ω K _ _ _ _ _ _ _ => ∀ D : AuxNs190 K, AuxNs111 L Ω K D

def Sub : Prop := auxDef_6339 fun _ _ K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (A : Submodule K W), ∃ (G' : Finset W) (S : Finset K), aux_sym_6166 S ∧ ∀ V γ w,
    w ∈ aux_sym_208 V γ (G' : Set W) ↔ w ∈ A ∧ w ∈ aux_sym_208 V (γ * aux_decl_53 (aux_decl_224 K S) V) (G : Set W)

def submoduleFinsetDef_8 : Prop := auxDef_6339 fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (A : Submodule K W) (w : W),
  (Submodule.span K (G : Set W) = ⊤ → w ∉ A → ∃ M, AuxNs57 L Ω G A w M) ∧ 
    ∀ M w' M', AuxNs57 L Ω G A w M → AuxNs57 L Ω G A w' M' → A ⊔ K ∙ w = A ⊔ K ∙ w' → aux_sym_9993 L Ω M M'

def finsetDef_120 (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (p : ∀ (W σ : Type)
    [AddCommGroup W] [Module K W] [Fintype σ], aux_sym_1238 σ → Finset W → Basis σ K W → (σ → AuxNs190 K) → Prop) : Prop :=
  ∀ (W σ : Type) [AddCommGroup W] [Module K W] [Fintype σ] (o : aux_sym_1238 σ) (G : Finset W) (e : Basis σ K W)
    (M : σ → AuxNs190 K), AuxNs423 L Ω o G e M → p W σ o G e M

def AuxNs100 : Prop := auxDef_6339 fun L Ω K _ _ _ _ _ _ _ => finsetDef_120 L Ω K fun W σ _ _ _ o G e M => ∀ V,
  Over L Ω V → ∃ w : σ → W, (∀ i, w i ∈ aux_sym_208 V 1 (G : Set W) ∧ (∀ j, aux_sym_8865 o i j → e.repr (w i) j = 0) ∧
    V.valuation (e.repr (w i) i) = aux_decl_53 (M i) V) ∧ ∀ g ∈ aux_sym_208 V 1 (G : Set W), ∃ c : σ → K, (∀ i, c i ∈ V) ∧
      g = ∑ i, c i • w i

def AuxNs6717 : Prop := auxDef_6339 fun L Ω K _ _ _ _ _ _ _ => finsetDef_120 L Ω K fun _ _ _ _ _ o G e M => ∀ V,
  Over L Ω V → ∀ m D φ, auxDef_200 G e m D V φ → ∀ α, (∀ β, α ≺[o] β → φ.coeff β = 0) →
    V.valuation (φ.coeff α) ≤ aux_decl_53 (mono M α + D) V

def AuxNs5165 : Prop := auxDef_6339 fun L Ω K _ _ _ _ _ _ _ => finsetDef_120 L Ω K fun _ _ _ _ _ _ G e M => ∀ o' M',
  AuxNs423 L Ω o' G e M' → aux_sym_7859 L Ω (∑ i, M i) (∑ i, M' i)

def finsetCardSumDef : Prop := ∀ (σ : Type) [Fintype σ] (m : ℕ) (I : Finset (σ →₀ ℕ)), (∀ α, α ∈ I ↔ ∑ i, α i = m) →
  ∀ (b : σ → σ → ℝ) (ρ : ℝ), ρ = Fintype.card σ → ρ * (ρ + 1) * ∑ α ∈ I, ∑ i, ∑ j, α i * α j * b i j =
    I.card * (m * (m + ρ) * ∑ i, b i i + m * (m - 1) * ∑ i, ∑ j, b i j)

def finsetDef_51 : Prop := auxDef_6339 fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W), ∃ R : AuxNs190 K, ∀ (σ : Type) [Fintype σ] (e : Basis σ K W) m D φ, φ ≠ 0 →
    (∀ V, Over L Ω V → auxDef_200 G e m D V φ) → aux_sym_7037 L Ω (D + (m : ℚ) • R)

def auxDef_4178 : Prop := auxDef_6339 fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  (o : aux_sym_1238 (Fin 2)) (G : Finset W) (e : Basis (Fin 2) K W) M, AuxNs423 L Ω o G e M → ∀ m D φ, φ ≠ 0 →
    (∀ V, Over L Ω V → auxDef_200 G e m D V φ) → ∃ (w : Fin m → W) (N : Fin m → AuxNs190 K),
      (∀ i, AuxNs57 L Ω G ⊥ (w i) (N i)) ∧ aux_sym_7037 L Ω (∑ i, N i + D)

def AuxNs6470 : Prop := ∀ ρ : ℕ, (∃ o : aux_sym_1238 (Fin ρ), ∀ i j, aux_sym_8865 o i j ↔ i < j) ∧
  ∃ o : aux_sym_1238 (Fin ρ), ∀ i j, aux_sym_8865 o i j ↔ j < i

def aux_sym_280 : Prop := auxDef_6339 fun _ Ω K _ _ _ _ _ _ x => ∀ S : Finset K, ∃ F : IntermediateField Ω K,
  AuxNs699 Ω F ∧ x ∈ F ∧ ∀ s ∈ S, s ∈ F

def auxDef_3941 : Prop := Base → AuxNs2911 → AuxStruct2
def auxDef_2368 : Prop := Base → AuxStruct2 → AuxNs404
def auxDef_11825 : Prop := Base → AuxNs2911
def auxDef_2772 : Prop := Base → finrankSubmoduleLinearMapDef_7
def auxDef_3223 : Prop := Base → finrankSubmoduleLinearMapDef
def auxDef_1706 : Prop := Base → auxDef_57
def auxDef_12015 : Prop := Base → algHomDef_178
def auxDef_4051 : Prop := Base → auxDef_8943
def auxDef_8288 : Prop := Base → auxDef_57 → algHomDef_178 → submoduleNnrealDef
def auxDef_937 : Prop := auxDef_5332
def auxDef_12652 : Prop := AuxStruct11
def AuxNs6850 : Prop := Sub
def auxDef_10381 : Prop := Sub → submoduleFinsetDef_8
def AuxNs2438 : Prop := AuxNs100
def auxDef_4923 : Prop := AuxNs100 → AuxNs6717
def auxDef_7397 : Prop := AuxNs100 → AuxNs5165
def auxDef_12430 : Prop := finsetCardSumDef
def auxDef_13276 : Prop := finsetDef_51
def auxDef_7710 : Prop := submoduleFinsetDef_8 → AuxNs100 → auxDef_4178
def auxDef_13066 : Prop := AuxNs6470
def auxDef_10510 : Prop := Base → aux_sym_280

end aux_sym_5167.AuxNs6225.AuxNs4727
