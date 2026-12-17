import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank26

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def aux_sym_6058 : Prop := linearMapDef_71 fun L Ω K _ _ _ _ _ t _ B => ∀ P, 0 < B P P → 0 < B (aux_sym_347 K t) P → aux_sym_7037 L Ω P

def aux_sym_3661 : Prop := linearMapDef_71 fun _ _ K _ _ _ _ _ t _ B => ∀ D, B (aux_sym_347 K t) D = 0 → B D D ≤ 0

def submoduleLinearMapFinsetDef : Prop := auxDef_6339 fun L Ω K _ _ _ _ _ _ _ => ∀ (W W' : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] [AddCommGroup W'] [Module K W'] (G : Finset W) (A' : Submodule K W) (π : W →ₗ[K] W'),
  ∃ (G' : Finset W') (E : AuxNs190 K), (Submodule.span K (G : Set W) = ⊤ → Submodule.span K (G' : Set W') = A'.map π) ∧
    ∀ A, ∀ w ∈ A', ∀ M, A' ⊓ LinearMap.ker π ≤ A → A ≤ A' →
      (AuxNs57 L Ω G A w M ↔ AuxNs57 L Ω G' (A.map π) (π w) (M + E))

def AuxNs4099 : Prop := linearMapDef_71 fun L Ω K _ _ _ _ _ _ _ B => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (A : Submodule K W) (w w' : W) (M₁ M₂ N₁ N₂ : AuxNs190 K), AuxNs57 L Ω G A w M₁ →
  AuxNs57 L Ω G (A ⊔ K ∙ w) w' M₂ → AuxNs57 L Ω G A w' N₁ → AuxNs57 L Ω G (A ⊔ K ∙ w') w N₂ →
    aux_sym_7859 L Ω (M₁ + M₂) (N₁ + N₂) ∧ B M₁ M₁ + B M₂ M₂ = B N₁ N₁ + B N₂ N₂

def submoduleFinsetDef_2 : Prop := linearMapDef_71 fun L Ω K _ _ _ _ _ _ _ B => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (D : AuxNs190 K), Submodule.span K (G : Set W) = ⊤ → ∃ c ch, aux_sym_995 L Ω B G D c ch

def submoduleLinearMapFinsetDef_5 (p : ∀ (L Ω K W : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup W]
    [Module K W], Ω → K → (AuxNs190 K →ₗ[ℚ] AuxNs190 K →ₗ[ℚ] ℝ) → Finset W → AuxNs190 K → (Submodule K W → AuxNs190 K) →
    (Submodule K W → ℝ) → Prop) : Prop := linearMapDef_71 fun L Ω K _ _ _ _ _ t x B => ∀ (W : Type) [AddCommGroup W]
  [Module K W] [Module.Finite K W] (G : Finset W) D c ch, aux_sym_995 L Ω B G D c ch → p L Ω K W t x B G D c ch

def AuxNs206 : Prop := submoduleLinearMapFinsetDef_5 fun L Ω K W _ _ _ _ _ _ _ _ _ B _ _ c ch => ∀ A A' : Submodule K W, A ≤ A' →
  ∃ (r : ℕ) (G' : Finset (Fin r → K)) (D' : AuxNs190 K) (j : Submodule K (Fin r → K) → Submodule K W),
    aux_sym_995 L Ω B G' D' (fun C => c (j C) - c A) (fun C => ch (j C) - ch A) ∧ j ⊤ = A' ∧
    ∀ C, A ≤ j C ∧ j C ≤ A' ∧ finrank K (j C) = finrank K A + finrank K C

def sumDef_124 : Prop := submoduleLinearMapFinsetDef_5 fun L Ω K W _ _ _ _ _ _ _ _ _ B G D c ch => ∀ (ρ : ℕ) (o : aux_sym_1238 (Fin ρ))
  (e : Basis (Fin ρ) K W) M, (∀ i j, aux_sym_8865 o i j ↔ i < j) → AuxNs423 L Ω o G e M →
    aux_sym_9993 L Ω (c ⊤) (∑ i, (M i - D)) ∧ ch ⊤ = ∑ i, B (M i - D) (M i - D)

def aux_sym_86 : Prop := ∀ (K W : Type) [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
  (p : Submodule K W → W → Prop), (∀ A, A ≠ ⊤ → ∃ w, w ∉ A ∧ p A w) → ∀ ρ, finrank K W = ρ →
    ∃ e : Basis (Fin ρ) K W, ∀ i, p (.span K (e '' {j | j < i})) (e i)

def AuxNs1610 : Prop := linearMapDef_71 fun _ Ω K _ _ _ _ _ t x B => ∀ (D : AuxNs190 K) (l : aux_sym_3292 Ω x → ℝ≥0),
  (∀ (p : aux_sym_3292 Ω x) u, p.1.valuationSubring.valuation u = aux_decl_53 D p.1.valuationSubring → p.1 u = l p) →
    B (aux_sym_347 K t) D = -aux_sym_181 fun p => aux_sym_6360 (l p)

def AuxNs4317 : Prop := submoduleLinearMapFinsetDef_5 fun _ Ω K W _ _ _ _ _ _ _ t x B G D c _ => ∀ A : Submodule K W,
  B (aux_sym_347 K t) (c A) + finrank K A * B (aux_sym_347 K t) D = aux_sym_2348 (fun p : aux_sym_3292 Ω x => aux_sym_156 p.1 (G : Set W)) A

def aux_sym_270 : Prop := submoduleLinearMapFinsetDef_5 fun _ _ K W _ _ _ _ _ _ _ t _ B _ _ c _ => (∃ C : ℝ, ∀ A, B (aux_sym_347 K t) (c A) ≤ C) ∧
  ∀ A : Submodule K W, A ≠ ⊤ → ∀ ε : ℝ, 0 < ε → ∃ w, w ∉ A ∧
    B (aux_sym_347 K t) (c ⊤ - c A) ≤ aux_sym_332 A ⊤ * (B (aux_sym_347 K t) (c (A ⊔ K ∙ w) - c A) + ε)

def finsetCardSumDef_20 : Prop := linearMapDef_71 fun L Ω K _ _ _ _ _ t x B => finsetDef_120 L Ω K fun _ σ _ _ _ _ G e M => ∀ (μ : AuxNs190 K)
  (δ T : ℚ), ∑ i, M i = (Fintype.card σ : ℚ) • μ → (∀ i, 0 < B (aux_sym_347 K t) (M i - μ) + δ) → 0 ≤ δ → 0 ≤ T →
    2 * Fintype.card σ * (Fintype.card σ + 1) * δ * T < ∑ i, B (M i - μ) (M i - μ) → ∃ m : ℕ, 0 < m ∧ ∃ φ, φ ≠ 0 ∧
      ∀ V, Over L Ω V → auxDef_200 G e m ((m : ℚ) • (δ • aux_decl_224 K ({1, x} : Finset K) - T • aux_sym_347 K t - μ)) V φ

def finrankSubmoduleDef_6 : Prop := submoduleLinearMapFinsetDef_5 fun _ _ K W _ _ _ _ _ _ _ t _ B _ _ c ch => (∀ A : Submodule K W,
  finrank K W * B (aux_sym_347 K t) (c A) ≤ finrank K A * B (aux_sym_347 K t) (c ⊤)) → finrank K W * ch ⊤ ≤ B (c ⊤) (c ⊤)

def AuxNs20 : Prop := ∀ a b c u v C : ℝ, 0 < 3 * a + c → 0 < u → v < u → ∃ m k : ℕ, 0 < m ∧ k ≤ m ∧ ∃ s : ℝ,
  (s = 1 ∨ s = -1) ∧ (∀ j : ℕ, j ≤ k → C ≤ s * m * u + (2 * j - m) * v) ∧ C * (m + 1) * (k + 1) <
    ∑ j ∈ Finset.range (k + 1), (m ^ 2 * a + 2 * s * m * (2 * j - m) * b + (2 * j - m) ^ 2 * c)

def finsetDef_336 : Prop := linearMapDef_71 fun L Ω K _ _ _ _ _ t _ B => ∀ (W : Type) [AddCommGroup W] [Module K W]
  (o : aux_sym_1238 (Fin 2)) (G : Finset W) (e : Basis (Fin 2) K W) M, aux_sym_8865 o 0 1 → AuxNs423 L Ω o G e M → ∀ X,
  0 < B (aux_sym_347 K t) X → B (aux_sym_347 K t) (M 1 - M 0) < 2 * B (aux_sym_347 K t) X → 0 < 12 * B X X + B (M 1 - M 0) (M 1 - M 0) →
    ∃ m : ℕ, 0 < m ∧ ∃ X', (X' = X ∨ X' = -X) ∧ ∃ φ, φ ≠ 0 ∧
      ∀ V, Over L Ω V → auxDef_200 G e m ((m : ℚ) • (X' - (1 / 2 : ℚ) • (M 0 + M 1))) V φ

def finrankSubmoduleSumDef_2 : Prop := submoduleLinearMapFinsetDef_5 fun L Ω K W _ _ _ _ _ _ _ t _ B _ _ c ch => ∀ X, finrank K W = 2 → 0 < B (aux_sym_347 K t) X →
  B (c ⊤) (c ⊤) - 2 * ch ⊤ < 12 * B X X → ∃ m : ℕ, 0 < m ∧ ∃ l : Fin m → Submodule K W, (∀ i, finrank K (l i) = 1) ∧
    (aux_sym_7037 L Ω (∑ i, c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • c ⊤ - X)) ∨
      aux_sym_7037 L Ω (∑ i, c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • c ⊤ + X)))

def finrankSubmoduleDef_2 : Prop := submoduleLinearMapFinsetDef_5 fun L Ω K W _ _ _ _ _ _ _ t x B G D c _ => AuxNs397 L t x G D → ∀ (l : Submodule K W) P,
  finrank K l = 1 → aux_sym_7037 L Ω (c l - P) → 0 < B (aux_sym_347 K t) P → B P P ≤ 0

def auxDef_8915 : Prop := submoduleLinearMapFinsetDef_5 fun L Ω K W _ _ _ _ _ _ _ _ _ B G D c _ => ∀ (ρ : ℕ) (e : Basis (Fin ρ) K W) M H,
  AuxNs4698 L Ω G e M → (∀ i, 0 ≤ B H (M i - D)) → (∀ E, aux_sym_7037 L Ω E → 0 ≤ B H E) → ∀ A, B H (c A) ≤ B H (c ⊤)

def submoduleFinsetDef_13 : Prop := auxDef_6339 fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W] (ρ : ℕ)
  (G : Finset W) (e : Basis (Fin ρ) K W) (o : aux_sym_1238 (Fin ρ)) M, (∀ i j, aux_sym_8865 o i j ↔ i < j) →
    (AuxNs1675 L Ω G e M ↔ AuxNs423 L Ω o G e M) ∧ (AuxNs423 L Ω o G e M → Submodule.span K (G : Set W) = ⊤)

def auxDef_14100 : Prop := AuxNs6470 → auxDef_208 → aux_sym_6058
def auxDef_2967 : Prop := AuxNs781 → aux_sym_6058 → aux_sym_3661
def auxDef_829 : Prop := Sub → submoduleLinearMapFinsetDef
def auxDef_11157 : Prop := AuxNs6470 → submoduleLinearMapFinsetDef → AuxNs5165 → auxDef_251 → AuxNs4099
def auxDef_12180 : Prop := submoduleFinsetDef_8 → AuxNs4099 → submoduleFinsetDef_2
def auxDef_7701 : Prop := submoduleLinearMapFinsetDef → AuxNs206
def auxDef_9045 : Prop := sumDef_124
def auxDef_7706 : Prop := aux_sym_86
def auxDef_624 : Prop := Base → AuxNs3908 → AuxStruct11 → AuxNs1610
def auxDef_946 : Prop := Base → AuxStruct2 → submoduleFinsetDef_8 → AuxNs1610 → AuxNs4317
def auxDef_12201 : Prop := Base → AuxStruct2 → AuxNs4317 → aux_sym_270
def auxDef_14083 : Prop := AuxNs781 → finsetCardSumDef → auxDef_208 → finsetCardSumDef_20
def auxDef_2644 : Prop := AuxNs781 → AuxNs6470 → submoduleFinsetDef_8 → aux_sym_86 → sumDef_124 → aux_sym_270 → finsetDef_51 → finsetCardSumDef_20 → finrankSubmoduleDef_6
def auxDef_9069 : Prop := AuxNs20
def auxDef_12095 : Prop := AuxNs20 → auxDef_208 → finsetDef_336
def auxDef_12764 : Prop := AuxNs6470 → submoduleFinsetDef_8 → aux_sym_86 → sumDef_124 → aux_sym_270 → auxDef_4178 → finsetDef_336 → finrankSubmoduleSumDef_2
def auxDef_6438 : Prop := submoduleFinsetDef_8 → aux_sym_6058 → finrankSubmoduleDef_2
def auxDef_5055 : Prop := submoduleFinsetDef_8 → auxDef_8915
def auxDef_9713 : Prop := submoduleFinsetDef_13
def auxDef_1969 : Prop := AuxNs6470 → submoduleFinsetDef_8 → submoduleFinsetDef_13 → submoduleFinsetDef_5
def auxDef_7430 : Prop := auxDef_11553 → AuxNs781 → aux_sym_3661 → AuxNs6470 → submoduleFinsetDef_8 → submoduleFinsetDef_13 → submoduleFinsetDef_2 → AuxNs206 → sumDef_124 → aux_sym_270 →
  finrankSubmoduleDef_6 → finrankSubmoduleSumDef_2 → finrankSubmoduleDef_2 → auxDef_8915 → finsetSumDef_145

end aux_sym_5167.AuxNs6225.AuxNs4727
