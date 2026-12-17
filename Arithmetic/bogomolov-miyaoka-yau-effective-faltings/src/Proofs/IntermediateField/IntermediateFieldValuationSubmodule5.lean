import Proofs.Galois.GaloisIntermediateFieldValuation8

noncomputable section

namespace aux_sym_5167.AuxNs727.AuxNs266

open AuxNs6291 IntermediateField Module Set
open scoped NNReal

def AuxNs28 : Prop := ∀ m : ℕ, ∃ q : Fin m → ℝ≥0, (∀ i, q i ≠ 0) ∧ ∀ β : Fin m → ℤ, ∏ i, q i ^ β i = 1 → β = 0

def aux_sym_142 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [IsAlgClosed F] (m : ℕ) (x : Fin m → M)
  (v : Valuation M ℝ≥0), Algebra.IsAlgebraic (adjoin F (range x)) M → AuxNs1014 F v → (∀ i, x i ≠ 0) →
    (∀ β : Fin m → ℤ, ∏ i, v (x i) ^ β i = 1 → β = 0) → (∀ u, v u = 1 → ∃ c, v (u - algebraMap F M c) < 1) ∧
      ∀ u, u ≠ 0 → ∃ (e : ℕ) (β : Fin m → ℤ), 0 < e ∧ v u ^ e = ∏ i, v (x i) ^ β i

def AuxNs117 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (v : Valuation M ℝ≥0), AuxNs1014 F v →
  (∀ u, v u = 1 → ∃ c, v (u - algebraMap F M c) < 1) → ∀ (d : ℕ) (f : Fin d → M), LinearIndependent F f →
    ∃ g : Fin d → M, (∀ i, g i ∈ Submodule.span F (range f)) ∧ (∀ i, g i ≠ 0) ∧ Function.Injective fun i => v (g i)

def auxDef_4963 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [IsAlgClosed F] (m : ℕ) (x : Fin m → M),
  AuxStruct297 F x → ∃ X : Finset M, AuxNs6264 F X ∧ auxDef_13230 F m X

def auxDef_9559 : Prop := ∀ m d α : ℕ, (∀ p₀ : ℕ, ∃ p ≥ p₀, d * p ^ m ≤ α * (p + m).choose m) → m.factorial * d ≤ α

def auxDef_2210 : Prop := ∀ (r c : ℕ) (α β θ : ℝ), 0 ≤ α → 0 ≤ β → θ < α - (r + 1) * β → ∀ n₀ : ℕ, ∃ n ≥ n₀,
  θ * (n + c : ℕ) ^ (r + 1) <
    (r + 1).factorial * (α * (n + (r + 1)).choose (r + 1) - (n + c : ℕ) * (β * (n + c + r).choose r))

def auxDef_41 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (r : ℕ) (I : (Fin (r + 1) → Finset M) → ℕ),
  aux_decl_817 F I → ∀ A B, AuxNs6264 F A → AuxNs6264 F B → ∃ c : ℕ, ∀ n : ℕ, ∃ d : ℕ,
    AuxNs346 F (aux_sym_10526 F ((n + c) • (aux_decl_224 id A - aux_decl_224 id B))) d ∧ I (fun _ => A) * (n + (r + 1)).choose (r + 1) ≤
      d + (n + c) * (I (Fin.cons B fun _ => A) * (n + c + r).choose r)

def AuxNs5324 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (r : ℕ) (I : (Fin (r + 1) → Finset M) → ℕ),
  aux_decl_817 F I → ∀ X A B, AuxNs6264 F X → auxDef_13230 F (r + 1) X → AuxNs6264 F A → AuxNs6264 F B → ∀ θ : ℝ, 0 ≤ θ →
    θ < I (fun _ => A) - (r + 1) * (I (Fin.cons B fun _ => A) : ℝ) → ∀ n₀ : ℕ, ∃ n ≥ n₀,
      n • (aux_decl_224 id A - aux_decl_224 id B) ∈ aux_sym_7037 F ∧ ∃ A', AuxNs6264 F A' ∧ n • (aux_decl_224 id A - aux_decl_224 id B) + aux_decl_224 id X - aux_decl_224 id A' ∈ aux_sym_7037 F ∧
        ∀ A'', AuxNs6264 F A'' → aux_decl_224 id A'' = aux_decl_224 id A' → θ * n ^ (r + 1) ≤ I fun _ => A''

def auxDef_4827 : Prop := ∀ (G : Type) [AddCommGroup G] (C aux_sym_4167 : Set G) (r : ℕ) (I : (Fin (r + 1) → G) → ℝ),
  Inter C aux_sym_4167 I → ProdStruct C aux_sym_4167 I

def auxDef_51 : Prop := ∀ (G : Type) [AddCommGroup G] (C aux_sym_4167 : Set G) (r : ℕ) (I : (Fin (r + 1) → G) → ℝ),
  Inter C aux_sym_4167 I → Pair C aux_sym_4167 r fun A B => I (Fin.cons B fun _ => A)

def auxDef_5269 : Prop := ∀ (G : Type) [AddCommGroup G] (C aux_sym_4167 : Set G) (r : ℕ) (l : G → G → ℝ) (X : G), AuxNs1686 C aux_sym_4167 r l X →
  ∀ P ∈ C, ∀ N ∈ C, ∀ c : ℕ, 0 < c → c • (P - N) - X ∈ aux_sym_4167 → ∃ ω : ℝ, 0 < ω ∧
    (∀ η > 0, ∃ A ∈ C, ∃ k : ℕ, 0 < k ∧ k • (P - N) - A ∈ aux_sym_4167 ∧ (ω - η) * k ^ (r + 1) ≤ l A A) ∧
      ∀ A ∈ C, ∀ B ∈ C, ∀ k : ℕ, 0 < k → k • (P - N) - (A - B) ∈ aux_sym_4167 → l A A - (r + 1) * l A B ≤ ω * k ^ (r + 1)

def AuxNs4960 : Prop := ∀ r : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ (G : Type) [AddCommGroup G] (C aux_sym_4167 : Set G) (l : G → G → ℝ) (X : G),
  AuxNs1686 C aux_sym_4167 r l X → ∀ P ∈ C, ∀ N ∈ C, ∀ c : ℕ, 0 < c → c • (P - N) - X ∈ aux_sym_4167 →
    ∃ A ∈ C, ∃ k : ℕ, 0 < k ∧ k • (P - N) - A ∈ aux_sym_4167 ∧ k * (l A P - l A N) ≤ κ * l A A

def AuxNs411 : Prop := ∀ r : ℕ, ∃ τ : ℝ, 0 < τ ∧ ∀ (G : Type) [AddCommGroup G] (C aux_sym_4167 : Set G) (l : G → G → ℝ) (X : G),
  AuxNs1686 C aux_sym_4167 r l X → ∀ P ∈ C, ∀ N ∈ C, ∀ H ∈ C, ∀ c : ℕ, 0 < c → c • (P - N) - X ∈ aux_sym_4167 →
    (∀ A ∈ C, τ * l A H ≤ l A P - l A N) → ∃ n : ℕ, 0 < n ∧ n • (P - N - H) ∈ aux_sym_4167

def AuxNs450 : Prop := ∀ (G : Type) [AddCommGroup G] (C aux_sym_4167 : Set G) (r : ℕ) (l : G → G → ℝ) (X : G), AuxNs1686 C aux_sym_4167 r l X →
  ∀ P ∈ C, ∀ N ∈ C, ∀ H ∈ C, ∀ ε : ℝ, 0 < ε → (∀ A ∈ C, ε * l A H ≤ l A P - l A N) → ∃ n : ℕ, n • (P - N) - H ∈ aux_sym_4167

def AuxNs5669 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [CharZero F] [IsAlgClosed F] (r : ℕ)
  (x : Fin (r + 1) → M), AuxStruct297 F x → ∃ l X, AuxNs1686 (Cone F (M := M)) (aux_sym_7037 F) r l X ∧ ∀ φ ∈ Cone F (M := M),
    ∃ (η : Finset M → ℝ) (γ : ℝ), ringHomAlgHomFinsetDef_3 F η ∧ 0 < γ ∧ ∀ B, AuxNs6264 F B → l φ (aux_decl_224 id B) = γ * η B

def AuxNs29 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [CharZero F] [IsAlgClosed F],
  (⊤ : IntermediateField F M).FG → ∀ (P N H Z : Finset M) (ε : ℝ), 0 < ε → AuxNs6264 F H →
    (∀ η, ringHomAlgHomFinsetDef_3 F η → ε * η H ≤ η P - η N) → ∃ n : ℕ, n • (aux_decl_224 id P - aux_decl_224 id N) - aux_decl_224 id Z ∈ aux_sym_7037 F

def auxDef_13454 : Prop := auxDef_10038
def auxDef_10415 : Prop := AuxNs166
def auxDef_3311 : Prop := AuxNs6813.valuationAlgHomNnrealDef_20 → AuxNs166 → nnrealDef_79
def auxDef_4391 : Prop := AuxNs392
def auxDef_4497 : Prop := AuxNs188
def auxDef_2088 : Prop := ValuationNormNnrealStruct → finsetDef_302
def auxDef_1940 : Prop := AuxNs166 → AuxNs5498
def AuxNs6565 : Prop := AuxNs5498 → AuxNs57
def auxDef_563 : Prop := AuxNs57 → auxDef_12210
def auxDef_12166 : Prop := nnrealDef_79 → auxDef_5227
def AuxNs3760 : Prop := Lift
def auxDef_8783 : Prop := AuxNs5180
def AuxNs2262 : Prop := AuxNs5180 → AuxNs1824
def auxDef_10226 : Prop := AuxNs4592
def auxDef_8437 : Prop := Lift → AuxNs466
def auxDef_8495 : Prop := AuxNs5180 → AuxNs4592 → AuxNs466 → aux_sym_311
def auxDef_11919 : Prop := AuxNs1824 → AuxNs4592 → aux_sym_311 → Indep
def auxDef_6851 : Prop := Lift → auxDef_180
def auxDef_12469 : Prop := AuxNs2684
def auxDef_9323 : Prop := sumDef_166
def auxDef_2213 : Prop := AuxNs188 → AuxNs2684 → sumDef_166 → AuxNs1402
def auxDef_4669 : Prop := AuxNs6813.valuationAlgHomNnrealDef_20 → auxDef_10038 → AuxNs1889
def auxDef_593 : Prop := AuxNs5180 → algHomDef_9
def auxDef_11626 : Prop := AuxNs1889 → algHomDef_9 → valuationAlgHomNnrealDef_13
def auxDef_4688 : Prop := ValuationNormNnrealStruct → AuxNs2638 → finrankLogNnrealDef
def auxDef_5198 : Prop := galoisIntermediateFieldDef
def auxDef_5805 : Prop := subgroupDef_59
def auxDef_9759 : Prop := AuxNs3403
def AuxNs1440 : Prop := galoisIntermediateFieldDef → subgroupDef_59 → AuxNs3403 → AuxNs73
def auxDef_3489 : Prop := finrankLogNnrealDef → AuxNs73 → auxDef_5211
def auxDef_10538 : Prop := Indep → valuationAlgHomNnrealDef_13 → auxDef_5211 → aux_decl_852
def auxDef_5283 : Prop := auxDef_12210 → auxDef_5227 → Lift → Indep → auxDef_180 → AuxNs1402 → aux_decl_852 → AuxNs273
def auxDef_3399 : Prop := AuxNs28
def auxDef_6938 : Prop := auxDef_10038 → aux_sym_142
def auxDef_7535 : Prop := auxDef_10038 → AuxNs117
def auxDef_5468 : Prop := auxDef_10038 → nnrealDef_79 → AuxNs392 → AuxNs28 → aux_sym_142 → AuxNs117 → auxDef_4963
def auxDef_2783 : Prop := auxDef_9559
def auxDef_4838 : Prop := auxDef_2210
def auxDef_5757 : Prop := auxDef_41
def auxDef_13522 : Prop := AuxNs392 → auxDef_9559 → auxDef_2210 → auxDef_41 → AuxNs5324
def auxDef_2252 : Prop := auxDef_4827
def auxDef_9192 : Prop := auxDef_4827 → auxDef_51
def auxDef_3936 : Prop := auxDef_5269
def auxDef_10816 : Prop := auxDef_5269 → AuxNs4960
def auxDef_1047 : Prop := AuxNs4960 → AuxNs411
def auxDef_4372 : Prop := AuxNs411 → AuxNs450
def auxDef_544 : Prop := AuxNs392 → AuxNs188 → finsetDef_302 → AuxNs273 → auxDef_4963 → AuxNs5324 → auxDef_51 → AuxNs5669
def auxDef_896 : Prop := auxDef_10038 → AuxNs392 → AuxNs188 → finsetDef_302 → AuxNs1824 → AuxNs450 → AuxNs5669 → AuxNs29
def auxDef_1311 : Prop := auxDef_10038 → AuxNs29 → Dual

end aux_sym_5167.AuxNs727.AuxNs266
