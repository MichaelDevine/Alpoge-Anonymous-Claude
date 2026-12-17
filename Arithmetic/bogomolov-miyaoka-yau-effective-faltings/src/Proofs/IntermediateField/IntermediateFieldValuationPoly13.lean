import Proofs.Galois.GaloisIntermediateFieldValuation7

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

set_option linter.unusedVariables false

def auxDef_2983 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (B : Finset S.aux_sym_10325), auxDef_269 b V.v f → (∀ β ∈ B, V.aux_sym_8954 f β) →
  ∃ g ∈ V.A Ω f, ∀ β ∈ B, ∀ β' ∈ B, V.ev β g = V.ev β' g → V.AuxNs6868 Ω f β β'

def AuxNs5005 : Prop := auxDef_5440 → auxDef_2983

def auxDef_8943 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (φ : F → L), auxDef_269 b V.v f →
  (∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, φ (a + a') = φ a + φ a' ∧ φ (a * a') = φ a * φ a') →
  (∀ (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 → φ (algebraMap Ω F c) = l) →
    ∃ β, V.aux_sym_8954 f β ∧ ∀ a ∈ V.A Ω f, V.ev β a = φ a

def auxDef_4051 : Prop := AuxNs2638 → valuationNnrealDef_22 → valuationPolyNnrealDef_2 → auxDef_10701 → auxDef_5440 → aux_sym_2892 → valuationPolyAlgHomDef → auxDef_8943

def AuxNs4442 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, auxDef_269 b V.v f →
  (∀ x : aux_sym_9762 Ω F, x.aux_decl_218 0 f → b (x.val f) ≤ 1 → ∃ β, V.aux_sym_995 b f β x) ∧
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → w f ≤ 1 → (∃ i, V.v i = w) ∨
    ∃ β, V.aux_sym_8954 f β ∧ ∀ a ∈ V.A Ω f, w (a - aux_sym_2745 Ω (V.ev β a)) < 1

def auxDef_13202 : Prop := AuxNs2638 → valuationAlgHomNnrealDef_16 → auxDef_5440 → auxDef_8943 → AuxNs4442

def auxDef_89 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (l : L), auxDef_269 b V.v f → auxDef_269 b V.v (f - aux_sym_2745 Ω l)⁻¹ ∧
  (∀ β, (V.aux_sym_8954 (f - aux_sym_2745 Ω l)⁻¹ β ↔ ¬(V.aux_sym_8954 f β ∧ V.ev β f = l)) ∧
    (¬V.aux_sym_8954 f β ↔ V.aux_sym_8954 (f - aux_sym_2745 Ω l)⁻¹ β ∧ V.ev β (f - aux_sym_2745 Ω l)⁻¹ = 0)) ∧
  ∀ β β', V.AuxNs6868 Ω f β β' → V.ev β f ≠ l → V.AuxNs6868 Ω (f - aux_sym_2745 Ω l)⁻¹ β β'

def auxDef_572 : Prop := AuxNs2638 → valuationAlgHomNnrealDef_16 → auxDef_10701 → auxDef_5440 → auxDef_89

def AuxNs466 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, auxDef_269 b V.v f → ∀ g ∈ V.A Ω f, ∃ n : ℕ, ∀ ν : L,
  auxDef_269 b V.v (f ^ n + aux_sym_2745 Ω ν * g) ∧ (∀ x : aux_sym_9762 Ω F, x.aux_decl_218 0 (f ^ n + aux_sym_2745 Ω ν * g) ↔ x.aux_decl_218 0 f) ∧
    ∀ β, V.aux_sym_8954 (f ^ n + aux_sym_2745 Ω ν * g) β ↔ V.aux_sym_8954 f β

def auxDef_8437 : Prop := AuxNs2638 → valuationAlgHomNnrealDef_16 → auxDef_10701 → auxDef_5440 → AuxNs466

def AuxNs3468 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β, auxDef_269 b V.v f → V.aux_sym_8954 f β → ∀ a ∈ V.A Ω f, (∀ i, V.v i a = 1) →
  ∑ᶠ (x) (_ : V.aux_sym_995 b f β x), x.aux_sym_61 a = ∑ᶠ (β') (_ : V.AuxNs6868 Ω f β β'), β'.2.aux_sym_61 (V.red β'.1 a)

def auxDef_10876 : Prop := AuxNs2638 → auxDef_10701 → auxDef_5440 → aux_sym_2892 → auxDef_2983 → AuxNs4442 → AuxNs466 → AuxNs3468

def AuxNs3913 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β a, auxDef_269 b V.v f → V.aux_sym_8954 f β → a ≠ 0 →
  ∑ᶠ (x) (_ : V.aux_sym_995 b f β x), x.aux_sym_61 a = ∑ᶠ (β') (_ : V.AuxNs6868 Ω f β β'), V.aux_sym_120 Ω β' a

def auxDef_10057 : Prop := AuxNs2638 → valuationNnrealDef_22 → valuationPolyNnrealDef_2 → aux_sym_49 → auxDef_10701 → auxDef_5440 → AuxNs3468 → AuxNs3913

def finrankSubmoduleDef : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (W : Submodule Ω F) (U : Submodule L (∀ i, S.K i)), AuxNs420 b (valuationNnrealFinsetDef_2 V.v) W →
  Module.Finite L U → (∀ a ∈ W, (∀ i, V.v i a ≤ 1) → (fun i => V.red i a) ∈ U) → finrank Ω W ≤ finrank L U ∧
    (finrank L U ≤ finrank Ω W → ∀ y ∈ U, ∃ a ∈ W, ∀ i, V.v i a ≤ 1 ∧ V.red i a = y i)

def auxDef_297 : Prop := auxDef_10701 → finrankSubmoduleDef

def finrankSubmoduleAlgHomDef_2 : Prop :=
  ∀ (L : Type) [Field L] (S : AuxNs5357 L) (y : ∀ i, S.K i) (B : Finset S.aux_sym_10325) (π : S.aux_sym_10325 → S.aux_sym_10325),
  (∀ i (l : L), y i ≠ algebraMap L _ l) → (∀ β ∈ B, β.2.aux_decl_218 0 (y β.1) ∧ (π β).2.aux_decl_218 0 (y (π β).1) ∧ π β ∉ B) →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ U : Submodule L (∀ i, S.K i), Module.Finite L U ∧
      (∀ q, q ∈ U ↔ (∀ β : S.aux_sym_10325, β.2.aux_decl_218 (n * min 0 (β.2.aux_sym_61 (y β.1))) (q β.1)) ∧
        ∀ β ∈ B, β.2.val (q β.1) = (π β).2.val (q (π β).1)) ∧
      (finrank L U + B.card + ∑ i, aux_sym_2928 L (S.K i) : ℤ) = n * ∑ i, (aux_decl_448 L (y i)).aux_sym_5160 + S.n

def auxDef_13307 : Prop := AuxNs2638 → finrankSubmoduleAlgHomDef_2

def auxDef_12644 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (B : Finset S.aux_sym_10325) (π : S.aux_sym_10325 → S.aux_sym_10325), auxDef_269 b V.v f →
  (∀ β ∈ B, V.AuxNs6868 Ω f β (π β) ∧ π β ∉ B) → ∑ i, aux_sym_2928 L (S.K i) + B.card + 1 ≤ aux_sym_2928 Ω F + S.n ∧
    (aux_sym_2928 Ω F + S.n ≤ ∑ i, aux_sym_2928 L (S.K i) + B.card + 1 → ∀ q : ∀ i, S.K i,
      (∀ β, V.aux_sym_8954 f β → β.2.aux_decl_218 0 (q β.1)) → (∀ β ∈ B, β.2.val (q β.1) = (π β).2.val (q (π β).1)) →
        ∃ a ∈ V.A Ω f, ∀ i, V.red i a = q i)

def auxDef_5926 : Prop := AuxNs2638 → valuationAlgHomNnrealDef_16 → valuationSubmoduleNnrealDef_6 → auxDef_10701 → auxDef_5440 → sumDef_56 → finrankSubmoduleDef → finrankSubmoduleAlgHomDef_2 → auxDef_12644

def cardSumDef_4 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, V.AuxNs6813 b f →
  2 * (aux_sym_2928 Ω F + S.n) = 2 * ∑ i, aux_sym_2928 L (S.K i) + S.aux_decl_114.card + 2 ∧
  (∀ q : ∀ i, S.K i, (∀ β, V.aux_sym_8954 f β → β.2.aux_decl_218 0 (q β.1)) →
    (∀ β ∈ S.aux_decl_114, β.2.val (q β.1) = (S.aux_sym_2786 β).2.val (q (S.aux_sym_2786 β).1)) → ∃ a ∈ V.A Ω f, ∀ i, V.red i a = q i) ∧
  ∀ β β', V.aux_sym_8954 f β → (V.AuxNs6868 Ω f β β' ↔ β' = β ∨ β' = S.aux_sym_2786 β)

def auxDef_738 : Prop := AuxNs2638 → auxDef_10701 → auxDef_5440 → auxDef_12644 → cardSumDef_4

def auxDef_5257 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (β : S.aux_sym_10325) (y : S.K β.1), V.AuxNs6813 b f → V.aux_sym_8954 f β → β.2.aux_decl_218 0 y →
  ∃ s ∈ V.A Ω f, ∃ a ∈ V.A Ω f, V.ev β s = 1 ∧ (∀ i, i ≠ β.1 → i ≠ (S.aux_sym_2786 β).1 → V.v i s < 1) ∧
    V.red β.1 a = y * V.red β.1 s ∧ (β ∈ S.aux_decl_114 → V.red (S.aux_sym_2786 β).1 a = β.2.val y • V.red (S.aux_sym_2786 β).1 s)

def auxDef_3890 : Prop := AuxNs2638 → auxDef_10701 → auxDef_5440 → cardSumDef_4 → auxDef_5257

def auxDef_7692 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β, V.AuxNs6813 b f → V.aux_sym_8954 f β → ∀ a ∈ V.Loc β (V.aux_sym_995 b f β),
  ∃ s ∈ V.A Ω f, V.ev β s = 1 ∧ s * a ∈ V.A Ω f

def auxDef_1216 : Prop := AuxNs2638 → auxDef_10701 → auxDef_5440 → auxDef_5257 → auxDef_7692

def auxDef_13218 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β, V.AuxNs6813 b f → V.aux_sym_8954 f β → V.Germ b β (V.aux_sym_995 b f β)

def auxDef_6754 : Prop := AuxNs2638 → auxDef_10701 → auxDef_5440 → AuxNs3913 → cardSumDef_4 → auxDef_5257 → auxDef_7692 → auxDef_13218

def auxDef_6354 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (C : aux_sym_9762 k F → Prop) (u : F)
  (n : ℕ) (r : Fin (n + 1) → F), u ≠ 0 → (∀ x, C x → x.aux_decl_218 0 u ∧ ∀ j, x.aux_decl_218 0 (r j)) →
  ∑ᶠ (x) (_ : C x), x.aux_sym_61 u = n → ∃ c : Fin (n + 1) → k, c ≠ 0 ∧ ∀ x, C x → x.aux_decl_218 0 ((∑ j, c j • r j) / u)

def auxDef_5042 : Prop := AuxNs2638 → auxDef_6354

def algHomDef_76 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ β ∈ S.aux_decl_114, ∀ C, V.Germ b β C → V.Germ b (S.aux_sym_2786 β) C →
  ∀ a ∈ V.Loc β C, ∀ a' ∈ V.Loc β C, β.2.aux_sym_61 (V.red β.1 a) = 1 → V.v (S.aux_sym_2786 β).1 a < 1 →
  (S.aux_sym_2786 β).2.aux_sym_61 (V.red (S.aux_sym_2786 β).1 a') = 1 → V.v β.1 a' < 1 → ∀ r ∈ V.Loc β C,
    ∃ e : Ω, b e ≤ 1 ∧ ∃ r₁ ∈ V.Loc β C, ∃ r₂ ∈ V.Loc β C, r = algebraMap Ω F e + a * r₁ + a' * r₂

def auxDef_13792 : Prop := AuxNs2638 → auxDef_10701 → auxDef_6354 → algHomDef_76

def nnrealDef_4 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ β ∈ S.aux_decl_114, ∀ C t, V.Germ b β C → V.Germ b (S.aux_sym_2786 β) C →
  V.AuxNs5263 β (S.aux_sym_2786 β) C t → ∃ s : ℝ≥0, 0 < s ∧ ∀ a ∈ V.Loc β C, β.2.aux_sym_61 (V.red β.1 a) = 1 → s ≤ V.v (S.aux_sym_2786 β).1 a

def auxDef_3284 : Prop := AuxNs2638 → auxDef_10701 → nnrealDef_4

def algHomDef_182 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ β ∈ S.aux_decl_114, ∀ C t, V.Germ b β C → V.Germ b (S.aux_sym_2786 β) C →
  V.AuxNs5263 β (S.aux_sym_2786 β) C t → ∃ x ∈ V.Loc β C, ∃ y ∈ V.Loc β C, β.2.aux_sym_61 (V.red β.1 x) = 1 ∧
    (S.aux_sym_2786 β).2.aux_sym_61 (V.red (S.aux_sym_2786 β).1 y) = 1 ∧ ∃ c, c ≠ 0 ∧ b c < 1 ∧ x * y = algebraMap Ω F c

def auxDef_5808 : Prop := AuxNs2638 → auxDef_10701 → algHomDef_76 → nnrealDef_4 → algHomDef_182

def auxDef_6932 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, V.AuxNs6813 b f → ∃ l : L, V.AuxNs6813 b (f - aux_sym_2745 Ω l)⁻¹

def auxDef_4028 : Prop := auxDef_89 → auxDef_6932

def valuationAlgHomNnrealDef_19 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (w : Valuation F ℝ≥0), V.AuxNs6813 b f → (∀ c, w (algebraMap Ω F c) = b c) →
  w f ≤ 1 → ∃ β, V.aux_sym_8954 f β ∧ (w f < 1 → V.ev β f = 0) ∧ ∀ a ∈ V.Loc β (V.aux_sym_995 b f β), w a ≤ 1

def auxDef_4347 : Prop := valuationAlgHomNnrealDef_16 → auxDef_5440 → AuxNs4442 → auxDef_7692 → valuationAlgHomNnrealDef_19

def aux_sym_280 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, V.AuxNs6813 b f → ∃ sp : aux_sym_9762 Ω F → S.aux_sym_10325,
  (∀ β, V.Germ b β fun x => sp x = β ∨ sp x = S.aux_sym_2786 β) ∧
  (∀ β ∈ S.aux_decl_114, ∀ x, sp x = β ∨ sp x = S.aux_sym_2786 β ↔ V.aux_sym_995 b f β x) ∧
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) →
    ∃ β, ∀ a ∈ V.Loc β fun x => sp x = β ∨ sp x = S.aux_sym_2786 β, w a ≤ 1

def auxDef_10510 : Prop := AuxNs2638 → auxDef_5440 → AuxNs4442 → auxDef_89 → cardSumDef_4 → auxDef_13218 → auxDef_6932 → valuationAlgHomNnrealDef_19 → aux_sym_280

def AuxNs786 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (X : Frame Ω F), V.AuxNs6813 b f →
  (∀ β ∈ S.aux_decl_114, ∃ t, V.AuxNs5263 β (S.aux_sym_2786 β) (V.aux_sym_995 b f β) t) → ∃ sp par, AuxNs6188 X b ⟨V, sp, par⟩

def auxDef_8299 : Prop := AuxNs2638 → valuationAlgHomNnrealDef_16 → aux_sym_1806 → auxDef_10701 → submoduleFinsetDef_12 → cardSumDef_4 → algHomDef_182 → aux_sym_280 → AuxNs786

def valuationNnrealFinsetDef_7 : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0), AuxNs2722 L b →
  ∀ B : Finset Ω, ∃ p, ValuationNnrealFinsetStruct b B p

def auxDef_8684 : Prop := valuationNnrealFinsetDef_7

def valuationNnrealFinsetDef_4 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (w : Valuation F ℝ≥0), ValuationNnrealFinsetStruct b B p → ∀ π₀ ∈ B.offDiag,
  AuxNs4021 b w (aux_sym_8326 x π₀.1 π₀.2) → (∀ π ∈ B.offDiag, w (algHomDef_5 x p π) ≤ 1) ∧ AuxNs4021 b w (∑ π ∈ B.offDiag, algHomDef_5 x p π)

def auxDef_3729 : Prop := valuationNnrealDef_22 → valuationAlgHomNnrealDef_16 → valuationPolyNnrealDef_2 → valuationNnrealFinsetDef_4

def valuationAlgHomNnrealDef_28 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (w : Valuation F ℝ≥0), ValuationNnrealFinsetStruct b B p →
  (∀ c, x ≠ algebraMap Ω F c) → AuxNs4021 b w (∑ π ∈ B.offDiag, algHomDef_5 x p π) →
    ∃ π ∈ B.offDiag, AuxNs4021 b w (aux_sym_8326 x π.1 π.2)

def auxDef_13419 : Prop := valuationAlgHomNnrealDef_16 → valuationAlgHomNnrealDef_28

def algHomFinsetSumDef : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ [AuxNs699 Ω F] (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (y : aux_sym_9762 Ω F), ValuationNnrealFinsetStruct b B p →
  (∀ c, x ≠ algebraMap Ω F c) → (y.aux_decl_218 0 (∑ π ∈ B.offDiag, algHomDef_5 x p π) → ∀ π ∈ B.offDiag, y.aux_decl_218 0 (algHomDef_5 x p π)) ∧
    ((y.aux_decl_218 0 x → y.val x ∈ B) → y.aux_decl_218 0 (∑ π ∈ B.offDiag, algHomDef_5 x p π) ∧ b (y.val (∑ π ∈ B.offDiag, algHomDef_5 x p π)) ≤ 1)

def auxDef_3510 : Prop := AuxNs2638 → algHomFinsetSumDef

def finsetDef_424 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (β : S.aux_sym_10325), ValuationNnrealFinsetStruct b B p → ∀ π₀ ∈ B.offDiag,
  V.z β.1 = aux_sym_8326 x π₀.1 π₀.2 → ¬β.2.aux_decl_218 0 (S.X β.1).x → ∀ π ∈ B.offDiag, V.aux_sym_8954 (algHomDef_5 x p π) β

def auxDef_5927 : Prop := AuxNs2638 → auxDef_10701 → finsetDef_424

def finsetDef_283 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ [AuxNs699 Ω F] (X : Frame Ω F) (B : Finset Ω), B.offDiag.Nonempty →
  (∀ y : aux_sym_9762 Ω F, y.aux_decl_218 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B) →
    ∃ (S : AuxNs5357 L) (V : AuxStruct285 F S) (f : F), AuxStruct159 b V ∧ V.AuxNs150 b X B f ∧
      ∀ w, (∃ i, V.v i = w) ↔ ∃ π ∈ B.offDiag, AuxNs4021 b w (aux_sym_8326 X.x π.1 π.2)

def auxDef_14118 : Prop := AuxNs2638 → valuationAlgHomNnrealDef_16 → valuationPolyNnrealDef_2 → valuationNnrealDef_16 → aux_sym_5890 → auxDef_10701 → valuationNnrealFinsetDef_7 →
  valuationNnrealFinsetDef_4 → valuationAlgHomNnrealDef_28 → algHomFinsetSumDef → finsetDef_424 → finsetDef_283

def AuxNs228 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f, V.AuxNs150 b X B f → ∀ π ∈ B.offDiag, ∀ β,
  (∀ β', V.AuxNs6868 Ω f β β' → (V.AuxNs6466 β (aux_sym_8326 X.x π.1 π.2)⁻¹ → V.AuxNs6466 β' (aux_sym_8326 X.x π.1 π.2)⁻¹) ∧
    ∀ e, b (e - π.1) ≤ b (π.2 - π.1) → V.AuxNs6466 β (aux_sym_8326 X.x e (e + π.2 - π.1)) → V.AuxNs6466 β' (aux_sym_8326 X.x e (e + π.2 - π.1))) ∧
  ∀ y e, V.aux_sym_995 b f β y → y.aux_decl_218 0 X.x → y.val X.x = e → e ∈ B → b (e - π.1) ≤ b (π.2 - π.1) →
    V.AuxNs6466 β (aux_sym_8326 X.x e (e + π.2 - π.1))

def auxDef_4231 : Prop := AuxNs2638 → auxDef_10701 → auxDef_5440 → AuxNs228

def algHomDef_10 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β, V.AuxNs150 b X B f → V.aux_sym_8954 f β → ∃ a : Ω,
  (∀ β', V.AuxNs6868 Ω f β β' → V.aux_sym_120 Ω β' (X.x - algebraMap Ω F a) ≠ 0) ∧
    ∀ y, V.aux_sym_995 b f β y → y.aux_decl_218 0 X.x → y.val X.x ∈ B → y.val X.x = a

def auxDef_1554 : Prop := AuxNs2638 → valuationAlgHomNnrealDef_16 → auxDef_10701 → auxDef_5440 → AuxNs228 → algHomDef_10

def algHomDef_105 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (X : Frame k F) (P : aux_sym_9762 k F),
  (∀ c : k, X.x ≠ algebraMap k F c) ∧ (P.aux_decl_218 0 X.x → 0 ≤ X.K P) ∧ ∀ u c : k, u ≠ 0 →
    P.aux_sym_61 (u • X.x + algebraMap k F c) ≠ 0 → X.K P = P.aux_sym_61 (u • X.x + algebraMap k F c) - 1

def auxDef_586 : Prop := AuxNs2638 → algHomDef_105

def algHomDef_270 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β (a : Ω), V.AuxNs150 b X B f → V.aux_sym_8954 f β →
  (∀ β', V.AuxNs6868 Ω f β β' → V.aux_sym_120 Ω β' (X.x - algebraMap Ω F a) ≠ 0) →
  (∀ y, V.aux_sym_995 b f β y → y.aux_decl_218 0 X.x → y.val X.x ∈ B → y.val X.x = a) →
    (∀ β', V.AuxNs6868 Ω f β β' → S.aux_sym_1352 β' = V.aux_sym_120 Ω β' (X.x - algebraMap Ω F a) - 1) ∧
    V.up b X f β - V.aux_decl_44 Ω f β =
      V.aux_sym_5 Ω f β - {y | V.aux_sym_995 b f β y ∧ y.aux_sym_61 (X.x - algebraMap Ω F a) ≠ 0}.ncard

def auxDef_14263 : Prop := AuxNs2638 → auxDef_10701 → auxDef_5440 → AuxNs3913 → algHomDef_105 → algHomDef_270

def auxDef_13143 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β, V.AuxNs150 b X B f → V.aux_sym_8954 f β →
  V.up b X f β - V.aux_decl_44 Ω f β ≤ 2 * ((V.aux_sym_5 Ω f β : ℤ) - 1) ∧
    (2 * ((V.aux_sym_5 Ω f β : ℤ) - 1) ≤ V.up b X f β - V.aux_decl_44 Ω f β → V.AuxNs5212 b X f β)

def auxDef_4214 : Prop := AuxNs2638 → auxDef_10701 → auxDef_5440 → AuxNs3913 → algHomDef_10 → algHomDef_105 → algHomDef_270 → auxDef_13143

def sumDef_8 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β₀, V.AuxNs150 b X B f → V.aux_sym_8954 f β₀ →
  ∃ R : Finset S.aux_sym_10325, β₀ ∈ R ∧ V.AuxNs2807 Ω f R ∧ ∑ β ∈ R, V.up b X f β = 2 * (aux_sym_2928 Ω F : ℤ) - 2 ∧
    ∑ β ∈ R, V.aux_decl_44 Ω f β ≤ ∑ i, (2 * (aux_sym_2928 L (S.K i) : ℤ) - 2)

def auxDef_11352 : Prop := AuxNs2638 → auxDef_5440 → AuxNs4442 → algHomDef_105 → sumDef_8

def finsetSumDef_126 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (R : Finset S.aux_sym_10325), auxDef_269 b V.v f → V.AuxNs2807 Ω f R →
  ∑ i, (aux_sym_2928 L (S.K i) : ℤ) + ∑ β ∈ R, ((V.aux_sym_5 Ω f β : ℤ) - 1) + 1 ≤ aux_sym_2928 Ω F + S.n

def auxDef_11293 : Prop := auxDef_5440 → auxDef_12644 → finsetSumDef_126

def finsetSumDef_85 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f, V.AuxNs150 b X B f → (∀ β, V.aux_sym_8954 f β → V.AuxNs5212 b X f β) ∧
  ∃ R : Finset S.aux_sym_10325, V.AuxNs2807 Ω f R ∧
    (aux_sym_2928 Ω F + S.n : ℤ) ≤ ∑ i, (aux_sym_2928 L (S.K i) : ℤ) + ∑ β ∈ R, ((V.aux_sym_5 Ω f β : ℤ) - 1) + 1

def auxDef_10637 : Prop := auxDef_5440 → auxDef_13143 → sumDef_8 → finsetSumDef_126 → finsetSumDef_85

def algHomDef_162 : Prop := valuationNnrealDef_20 fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f, V.AuxNs150 b X B f →
  ∃ (S' : AuxNs5357 L) (V' : AuxStruct285 F S'), AuxStruct159 b V' ∧ V'.AuxNs6813 b f ∧ Set.range V'.v = Set.range V.v ∧
    ∀ β ∈ S'.aux_decl_114, ∃ a : Ω, V'.AuxNs5263 β (S'.aux_sym_2786 β) (V'.aux_sym_995 b f β) (X.x - algebraMap Ω F a)

def auxDef_5107 : Prop := auxDef_5440 → finsetSumDef_85 → algHomDef_162

def algHomFinsetDef_10 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ [AuxNs699 Ω F] (X : Frame Ω F) (B : Finset Ω), B.offDiag.Nonempty →
  (∀ y : aux_sym_9762 Ω F, y.aux_decl_218 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B) → ∃ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S), AuxNs6188 X b M ∧
    (∀ w, (∃ i, M.v i = w) ↔ ∃ π ∈ B.offDiag, AuxNs4021 b w (aux_sym_8326 X.x π.1 π.2)) ∧
    ∀ β ∈ S.aux_decl_114, ∃ a : Ω, M.v β.1 (X.x - algebraMap Ω F a) ≠ M.v (S.aux_sym_2786 β).1 (X.x - algebraMap Ω F a)

def auxDef_9043 : Prop := AuxNs786 → finsetDef_283 → algHomDef_162 → algHomFinsetDef_10

def auxDef_30 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b =>
  ∀ [AuxNs699 Ω F] (X : Frame Ω F) (S : AuxNs5357 L) (M : AuxStruct121 Ω F S), AuxNs6188 X b M → S.AuxNs4271

def auxDef_1641 : Prop := AuxNs2638 → auxDef_10701 → auxDef_30

def algHomFinsetDef_15 : Prop := auxDef_5384 fun L Ω F _ _ _ _ _ t =>
  ∀ C : AuxNs409 L F t, ∃ B : Finset Ω, B.offDiag.Nonempty ∧
  (∀ y : aux_sym_9762 Ω F, y.aux_decl_218 0 C.X.x → C.X.K y ≠ 0 → y.val C.X.x ∈ B) ∧ ∀ γ : Ω ≃ₐ[C.N.1] Ω, ∀ a ∈ B, γ a ∈ B

def auxDef_3698 : Prop := AuxNs2638 → algHomDef_105 → algHomFinsetDef_15

def AuxNs5398 : Prop := auxDef_5384 fun L Ω F _ _ _ _ _ t =>
  ∀ (C : AuxNs409 L F t) (b : aux_sym_3292 L t) (B : Finset Ω) (S : AuxNs5357 L) (M : AuxStruct121 Ω F S),
  (∀ γ : Ω ≃ₐ[C.N.1] Ω, ∀ a ∈ B, γ a ∈ B) →
  (∀ w, (∃ i, M.v i = w) ↔ ∃ π ∈ B.offDiag, AuxNs4021 b.1 w (aux_sym_8326 C.X.x π.1 π.2)) → C.AuxNs5301 b M

def auxDef_9515 : Prop := AuxNs5398

def finsetDef_229 : Prop := auxDef_5384 fun L Ω F _ _ _ _ _ t =>
  ∀ (x : F) (B : Finset Ω),
  AuxNs1717 fun b : aux_sym_3292 L t => ∀ π ∈ B.offDiag, ∀ w, AuxNs4021 b.1 w (aux_sym_8326 x π.1 π.2) ↔ AuxNs4021 b.1 w x

def auxDef_1972 : Prop := ValuationNormNnrealStruct → valuationAlgHomNnrealDef_16 → auxDef_8169 → finsetDef_229

def algHomDef_154 : Prop := auxDef_5384 fun L Ω F _ _ _ _ _ t =>
  ∀ x a : F, (∀ c, x ≠ algebraMap Ω F c) →
  AuxNs1717 fun b : aux_sym_3292 L t => ∀ w, AuxNs4021 b.1 w x → w a ≤ 1

def auxDef_10253 : Prop := AuxNs2638 → ValuationNormNnrealStruct → valuationNnrealDef_22 → valuationPolyNnrealDef_2 → auxDef_8169 → algHomDef_154

def algHomDef_156 : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t → ∀ N N' : AuxNs345 L t,
  AuxNs1717 fun b : aux_sym_3292 L t => ∀ γ : Ω ≃ₐ[N.1] Ω, b.AuxNs3684 γ b → ∀ a ∈ N'.1, γ a = a

def auxDef_9108 : Prop := ValuationNormNnrealStruct → auxDef_8169 → algHomDef_156

def algHomDef_36 : Prop := auxDef_5384 fun L Ω F _ _ _ _ _ t =>
  ∀ C : AuxNs409 L F t, AuxNs1717 fun b : aux_sym_3292 L t => ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.AuxNs3684 γ b →
  ∀ f, (∀ w, AuxNs4021 b.1 w C.X.x → w f ≤ 1) → ∀ w, AuxNs4021 b.1 w C.X.x → w (C.ρ γ f - f) < 1

def auxDef_11664 : Prop := AuxNs2638 → ValuationNormNnrealStruct → valuationNnrealDef_22 → valuationPolyNnrealDef_2 → valuationNnrealDef_16 → valuationTraceLinearMapDef → auxDef_8169 →
  algHomDef_105 → algHomDef_154 → algHomDef_156 → algHomDef_36

def auxDef_1488 : Prop := auxDef_5384 fun L Ω F _ _ _ _ _ t =>
  ∀ C : AuxNs409 L F t, AuxNs1717 C.aux_sym_8606 ∧
  AuxNs1717 fun b : aux_sym_3292 L t => ∃ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S), AuxNs6188 C.X b.1 M ∧ ∀ i, AuxNs4021 b.1 (M.v i) C.X.x

def auxDef_11315 : Prop := ValuationNormNnrealStruct → auxDef_8169 → algHomFinsetDef_10 → auxDef_30 → algHomFinsetDef_15 → finsetDef_229 → algHomDef_36 →
  auxDef_1488

end aux_sym_5167.AuxNs6291.AuxNs6813
