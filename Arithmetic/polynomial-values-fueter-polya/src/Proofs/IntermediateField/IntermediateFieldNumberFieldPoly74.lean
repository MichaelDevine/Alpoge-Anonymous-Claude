module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler6

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420.aux_sym_8946
open NumberField Module Polynomial IntermediateField aux_sym_4157 AuxNs3019.AuxNs6255

def polyDef_103 : Prop := ∀ n, ∃ c : ℕ, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K), AuxNs6188 G t y → auxDef_682 G n →
    (aux_decl_252 k K).encard ≤ c * ((Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard + 1) ∧
      (G.IsPrimitive → {p : k × k | G.evalEval p.1 p.2 = 0}.encard ≤ (aux_decl_252 k K).encard + c) ∧ aux_sym_2928 k K ≤ c

def auxDef_520 (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], AuxNs699 k K →
  2 ≤ aux_sym_2928 k K → ∃ (G : k[X][X]) (t y : K), AuxNs6188 G t y ∧ auxDef_682 G (n (aux_sym_2928 k K))

def AuxNs6177 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ n, ∃ (N : ℕ) (C₁ : ℝ), ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K] (G : F₀[X][X])
    (t y : K), finrank ℚ F₀ = d → AuxNs699 F K → 2 ≤ aux_sym_2928 F K → AuxNs6188 (G.map (mapRingHom (algebraMap F₀ F))) t y →
    auxDef_682 G n → (Prod.fst '' {p : F₀ × F₀ | G.evalEval p.1 p.2 = 0 ∧
      C₁ * (1 + aux_decl_136 G + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) < ht p.1 + ht p.2}).encard ≤ N

def numberFieldFinrankAlgHomDef_30 (n : ℕ → ℕ) (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ g, 2 ≤ g → ∃ C₁ : ℝ, ∀ η > (0 : ℝ), ∃ N : ℕ,
  ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K]
    (G : F₀[X][X]) (t y : K) (T : Set (F₀ × F₀)) (H : ℝ), finrank ℚ F₀ = d → AuxNs699 F K → aux_sym_2928 F K = g →
    AuxNs6188 (G.map (mapRingHom (algebraMap F₀ F))) t y → auxDef_682 G (n g) → aux_decl_136 G ≤ H →
    (∀ p ∈ T, G.evalEval p.1 p.2 = 0 ∧ ht p.1 + ht p.2 ≤ H) → N < (Prod.fst '' T).encard →
      (∃ (G' : F₀[X][X]) (t' y' : K), AuxNs6188 (G'.map (mapRingHom (algebraMap F₀ F))) t' y' ∧ auxDef_682 G' (n g) ∧
        aux_decl_136 G' ≤ η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C) ∧
      ∃ p ∈ T, ht p.1 + ht p.2 ≤ C₁ * aux_decl_136 G + η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C

def AuxNs4628 : Prop :=
  (∀ d, ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (T : Set F) (H : ℝ), finrank ℚ F ≤ d → adjoin ℚ T = ⊤ →
    0 ≤ H → (∀ x ∈ T, ht x ≤ H) → Real.log |(discr F : ℝ)| ≤ c * (1 + H)) ∧
  (∀ (d : ℕ) (H : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    {x : F | ht x ≤ H}.encard ≤ B) ∧
  ∀ (F₀ F : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F) (x : F₀), ht (f x) = ht x

def auxDef_10909 : Prop := ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → aux_sym_5167.V.numberFieldFinrankFinsetDef_17 𝒟 err → AuxNs6177 𝒟 err

def auxDef_6024 (n : ℕ → ℕ) : Prop :=
  ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → aux_sym_5167.V.numberFieldFinrankFinsetDef_17 𝒟 err → numberFieldFinrankAlgHomDef_30 n 𝒟 err

def auxDef_2771 : Prop := polyDef_103 → AuxNs4628 → ∀ n, auxDef_520 n →
  (∀ d, AuxNs6177 {d} fun C L => C * (1 + L)) → (∀ d, numberFieldFinrankAlgHomDef_30 n {d} fun C L => C * (1 + L)) → numberFieldDef_7

def auxDef_13135 : Prop := polyDef_103 → ∀ n, auxDef_520 n →
  (AuxNs6177 Set.univ fun C L => C * (1 + L)) → (numberFieldFinrankAlgHomDef_30 n Set.univ fun C L => C * (1 + L)) → numberFieldPolyFinrankDef_18

def auxDef_11904 : Prop := AuxNs4628 → numberFieldPolyFinrankDef_18 → numberFieldAlgHomDef_24

def AuxNs5774 : Prop := polyDef_103 → AuxNs4628 → ∀ n, auxDef_520 n →
  (∀ d, AuxNs6177 {d} fun C L => L + C) → (∀ d, numberFieldFinrankAlgHomDef_30 n {d} fun C L => L + C) → auxDef_4572

def AuxNs527 : Prop := polyDef_103 → auxDef_4572 → numberFieldPolyFinrankDef_62

end aux_sym_5167.aux_sym_9420.aux_sym_8946
