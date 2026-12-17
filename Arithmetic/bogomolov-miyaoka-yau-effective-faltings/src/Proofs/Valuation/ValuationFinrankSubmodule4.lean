import Proofs.Derivation.DerivationMatrixDet33

noncomputable section

namespace aux_sym_5167.AuxNs6291.Height

open Module AuxNs253
open scoped NNReal Classical

set_option linter.unusedVariables false

section aux_sym_8238
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def aux_decl_387 {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (x : aux_sym_9762 Ω F) : ℝ≥0 :=
  b (x.val (M.gen X (M.sp x) * X.D x.aux_sym_350))

structure ValuationNnrealStruct2 (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (x : aux_sym_9762 Ω F) (μ : ℝ≥0) : Prop where
  upper : ∀ n ≥ (1 : ℤ), ∀ j : ℕ, ∀ q ∈ X.R n 0, x.aux_decl_218 (j - n * X.K x) q →
    b (aux_decl_138 X n x.aux_sym_350 x j q) * μ ^ (n + j) ≤ aux_sym_5384 X n b q
  unit : ∃ s ∈ X.R 3 0, aux_sym_5384 X 3 b s ≤ 1 ∧ b (aux_decl_138 X 3 x.aux_sym_350 x 0 s) * μ ^ 3 = 1

def auxDef_1785 {t : Ω} (C : AuxNs409 L F t) (x : aux_sym_9762 Ω F) (h : ℝ) : Prop :=
  ∃ μ : aux_sym_3292 L t → ℝ≥0, (∀ b, ValuationNnrealStruct2 C.X b.1 x (μ b)) ∧ AuxNs46 (fun b => aux_sym_6360 (μ b)) ∧ h = aux_sym_181 fun b => aux_sym_6360 (μ b)

def aux_sym_92 {t : Ω} (C : AuxNs409 L F t) (n : ℤ) (E : AuxNs84 Ω F) : ℝ := aux_sym_2348 (C.ν n) (C.X.R n (-E))

end aux_sym_8238

def AuxNs536 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => ∀ x : aux_sym_9762 Ω F, ∀ n ≥ (1 : ℤ), ∀ j : ℕ,
  ∀ q ∈ X.R n 0, x.aux_decl_218 (j - n * X.K x) q → b (aux_decl_138 X n x.aux_sym_350 x j q) * aux_decl_387 M X b x ^ (n + j) ≤ aux_sym_5384 X n b q

def auxDef_11044 : Prop := ∀ (L : Type) [Field L] (S : AuxNs5357 L), S.auxDef_3918 → ∀ β : S.aux_sym_10325,
  ∃ y ∈ S.aux_sym_4509 3 0, y β.1 ≠ 0 ∧ β.2.aux_sym_61 (y β.1 * S.gen β ^ 3) = 0

def auxDef_13193 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ x : aux_sym_9762 Ω F,
  ∃ s ∈ X.R 3 0, aux_sym_5384 X 3 b s ≤ 1 ∧ b (aux_decl_138 X 3 x.aux_sym_350 x 0 s) * aux_decl_387 M X b x ^ 3 = 1

def auxDef_10499 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (V : Type) [AddCommGroup V] [Module Ω V] (ν : aux_sym_3292 L t → V → ℝ≥0) (W : Submodule Ω V) (l : V →ₗ[Ω] Ω)
    (φ : aux_sym_3292 L t → ℝ≥0), AuxNs1126 ν W → (∃ v ∈ W, l v ≠ 0) → (∀ b, φ b ≠ 0) →
    ((∀ b, (∀ v ∈ W, b.1 (l v) * φ b ≤ ν b v) ∧ ∃ v ∈ W, l v ≠ 0 ∧ ν b v ≤ b.1 (l v) * φ b) →
      AuxNs46 fun b => aux_sym_6360 (φ b)) ∧
    (AuxNs46 (fun b => aux_sym_6360 (φ b)) →
      ((∀ b, ∀ v ∈ W, b.1 (l v) * φ b ≤ ν b v) →
        aux_sym_2348 ν W - aux_sym_2348 ν (W ⊓ LinearMap.ker l) ≤ aux_sym_181 fun b => aux_sym_6360 (φ b)) ∧
      ((∀ b, ∃ v ∈ W, l v ≠ 0 ∧ ν b v ≤ b.1 (l v) * φ b) →
        (aux_sym_181 fun b => aux_sym_6360 (φ b)) ≤ aux_sym_2348 ν W - aux_sym_2348 ν (W ⊓ LinearMap.ker l)))

def finrankSubmoduleNnrealDef : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (V : Type) [AddCommGroup V] [Module Ω V] (ν : aux_sym_3292 L t → V → ℝ≥0) (W : Submodule Ω V) (a : ℝ), AuxNs1126 ν W →
    aux_sym_2348 ν (⊥ : Submodule Ω V) = 0 ∧ (∀ a', a ≤ a' → finrankSubmoduleNnrealDef_4 ν W a → finrankSubmoduleNnrealDef_4 ν W a') ∧
    (∀ W' ≤ W, finrank Ω W = finrank Ω W' + 1 → finrankSubmoduleNnrealDef_4 ν W' a → -a ≤ aux_sym_2348 ν W - aux_sym_2348 ν W' → finrankSubmoduleNnrealDef_4 ν W a) ∧
    ∀ v ∈ W, v ≠ 0 → finrankSubmoduleNnrealDef_4 ν (Ω ∙ v) (-aux_sym_6081 ν v)

def auxDef_2482 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ x, ∃ h, auxDef_1785 C x h

def finsuppDef_52 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ x h, auxDef_1785 C x h → ∀ n ≥ (2 : ℤ), ∀ j : ℕ,
  C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) ≠ C.X.R n (-Finsupp.single x (j : ℤ)) →
    aux_sym_92 C n (Finsupp.single x (j : ℤ)) - aux_sym_92 C n (Finsupp.single x ((j : ℤ) + 1)) ≤ (n + j) * h

def AuxNs1516 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ x h, auxDef_1785 C x h → ∀ E ≥ (0 : AuxNs84 Ω F),
  ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀, n * h - c ≤ aux_sym_92 C n E - aux_sym_92 C n (E + Finsupp.single x 1)

def auxDef_3647 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ x h, auxDef_1785 C x h → h ≤ 0 →
  C.aux_sym_5702 ≤ 4 * aux_sym_2928 Ω F * (aux_sym_2928 Ω F - 1) * h

def aux_sym_86 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ η : ℝ, (∀ x h, auxDef_1785 C x h → η ≤ h) →
  ∀ E ≥ (0 : AuxNs84 Ω F), ∃ (c : ℝ) (n₀ : ℤ), ∀ n ≥ n₀, n * E.aux_sym_377 * η - c ≤ aux_sym_92 C n 0 - aux_sym_92 C n E ∧
    (0 ≤ η → ∀ a ≥ c, finrankSubmoduleNnrealDef_4 (C.ν n) (C.X.R n (-E)) a → finrankSubmoduleNnrealDef_4 (C.ν n) (C.X.R n 0) a)

def auxDef_3224 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ c ≥ (2 : ℤ), ∀ s ∈ C.X.R c 0, s ≠ 0 →
  ∃ E ≥ (0 : AuxNs84 Ω F), E.aux_sym_377 = c * (2 * aux_sym_2928 Ω F - 2) ∧ ∀ n ≥ (2 : ℤ),
    aux_sym_92 C n 0 + (2 * n - 1) * (aux_sym_2928 Ω F - 1) * aux_sym_6081 (C.ν c) s ≤ aux_sym_92 C (c + n) E ∧
    ∀ a, finrankSubmoduleNnrealDef_4 (C.ν n) (C.X.R n 0) a → finrankSubmoduleNnrealDef_4 (C.ν (c + n)) (C.X.R (c + n) (-E)) (a - aux_sym_6081 (C.ν c) s)

def auxDef_5947 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ η : ℝ, (∀ x h, auxDef_1785 C x h → η ≤ h) →
  ∀ c ≥ (2 : ℤ), ∀ s ∈ C.X.R c 0, s ≠ 0 → (2 * aux_sym_2928 Ω F - 2) * (aux_sym_6081 (C.ν c) s + c * η) ≤ c * C.aux_sym_5702

def AuxNs1833 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ c ≥ (2 : ℤ), ∃ s ∈ C.X.R c 0, s ≠ 0 ∧
  C.la + c * (c - 1) / 2 * C.aux_sym_5702 ≤ (2 * c - 1) * (aux_sym_2928 Ω F - 1) * (aux_sym_6081 (C.ν c) s + 1)

def auxDef_221 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => 0 ≤ C.aux_sym_5702 ∧ ∀ x h, auxDef_1785 C x h → 0 ≤ h

def auxDef_7941 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C =>
  ∀ ε > (0 : ℝ), ∃ c, ∀ n ≥ (2 : ℤ), finrankSubmoduleNnrealDef_4 (C.ν n) (C.X.R n 0) (ε * n + c)

def auxDef_9621 : Prop := AuxNs2638 → AuxNs5595 → AuxNs5246 → algHomDef_52 → derivationDef_52 → derivationDef_15 → AuxNs536
def auxDef_517 : Prop := AuxNs2638 → AuxNs5595 → auxDef_11044
def auxDef_6912 : Prop := AuxNs2638 → AuxNs5595 → AuxNs5246 → algHomDef_52 → auxDef_2777 → auxDef_11044 → auxDef_13193
def auxDef_4508 : Prop := ValuationNormNnrealStruct → auxDef_10499
def auxDef_10200 : Prop := ValuationNormNnrealStruct → finrankSubmoduleNnrealDef
def auxDef_10146 : Prop := AuxNs2638 → ValuationNormNnrealStruct → auxDef_483 → submoduleLinIndepDef_2 → algHomDef_52 → AuxNs536 → auxDef_13193 →
  auxDef_10499 → auxDef_2482
def auxDef_13314 : Prop := AuxNs2638 → ValuationNormNnrealStruct → submoduleLinIndepDef_2 → algHomDef_52 → auxDef_10499 → finsuppDef_52
def AuxNs4864 : Prop := AuxNs2638 → ValuationNormNnrealStruct → submoduleLinIndepDef_2 → algHomDef_52 → auxDef_10499 → AuxNs1516
def auxDef_3885 : Prop := AuxNs2638 → submoduleLinIndepDef_2 → auxDef_13941 → finrankSubmoduleNnrealDef → finsuppDef_52 → auxDef_3647
def auxDef_7706 : Prop := AuxNs2638 → ValuationNormNnrealStruct → submoduleLinIndepDef_2 → finrankSubmoduleNnrealDef → auxDef_2482 → AuxNs1516 → aux_sym_86
def auxDef_4791 : Prop := AuxNs2638 → ValuationNormNnrealStruct → submoduleLinIndepDef_2 → finrankSubmoduleNnrealDef → auxDef_3224
def auxDef_10773 : Prop := auxDef_13941 → aux_sym_86 → auxDef_3224 → auxDef_5947
def auxDef_8544 : Prop := AuxNs2638 → ValuationNormNnrealStruct → submoduleLinIndepDef_2 → auxDef_13941 → AuxNs1833
def auxDef_13881 : Prop := auxDef_3647 → auxDef_5947 → AuxNs1833 → auxDef_221
def auxDef_10410 : Prop := ValuationNormNnrealStruct → submoduleLinIndepDef_2 → finrankSubmoduleNnrealDef → aux_sym_86 → auxDef_3224 → AuxNs1833 → auxDef_221 → auxDef_7941
def AuxNs4169 : Prop := ValuationNormNnrealStruct → auxDef_13941 → auxDef_5947 → auxDef_221 → auxDef_7941 → AuxNs80

end aux_sym_5167.AuxNs6291.Height
