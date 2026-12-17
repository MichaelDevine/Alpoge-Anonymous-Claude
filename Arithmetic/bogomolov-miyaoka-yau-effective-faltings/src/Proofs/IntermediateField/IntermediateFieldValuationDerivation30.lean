import Proofs.Valuation.ValuationDerivationSubmoduleDefs
import Proofs.Galois.GaloisIntermediateFieldValuationDefs
import Proofs.IntermediateField.IntermediateFieldRingHomAlgHomDefs

noncomputable section

namespace aux_sym_5167.AuxNs6291

open Module IntermediateField
open scoped NNReal Classical

def auxDef_6787 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] (t : Ω),
    AuxNs409 L F t → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] (t : Ω),
    AuxNs311 L t → 2 ≤ aux_sym_2928 Ω F → ∀ C : AuxNs409 L F t, p L Ω F t C

def valuationNnrealDef_11 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0) (S : AuxNs5357 L), AuxStruct121 Ω F S → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] (t : Ω),
    AuxNs311 L t → 2 ≤ aux_sym_2928 Ω F → ∀ (X : Frame Ω F) (b : aux_sym_3292 L t) (S : AuxNs5357 L) (M : AuxStruct121 Ω F S),
      AuxNs6188 X b.1 M → p L Ω F X b.1 S M

def auxDef_4424 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C =>
  (∀ b, ∃ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S), AuxNs6188 C.X b.1 M ∧ C.AuxNs5301 b M) ∧ AuxNs1717 C.aux_sym_8606 ∧
  AuxNs1717 fun b : aux_sym_3292 L t => ∃ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S), AuxNs6188 C.X b.1 M ∧ ∀ i, AuxNs4021 b.1 (M.v i) C.X.x

def auxDef_107 : Prop := valuationNnrealDef_11 fun _ _ _ _ _ _ _ _ _ _ _ S _ => S.AuxNs4271

def valuationDerivationSubmoduleDef : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] (t : Ω),
  AuxNs311 L t → ∀ (b : aux_sym_3292 L t) (w : Valuation F ℝ≥0) (z : F), AuxNs4021 b.1 w z → (∀ f, ∃ c, w f = b.1 c) ∧
    (∀ a : Derivation ℤ F F, (∀ c, w (a (algebraMap Ω F c)) ≤ b.1 c) → w (a z) ≤ 1 → ∀ f, w (a f) ≤ w f) ∧
    (∀ W : Submodule Ω F, Module.Finite Ω W → AuxNs420 b.1 w W) ∧
    ∃ (S : AuxNs5357 L) (V : AuxStruct285 F S), AuxStruct159 b.1 V ∧ ∀ i, V.v i = w ∧ V.z i = z

def auxDef_483 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ _ C =>
  ∀ b, ∃ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S), AuxNs6188 C.X b.1 M ∧ S.auxDef_3918 ∧ C.AuxNs5301 b M

def auxDef_8276 : Prop := valuationNnrealDef_11 fun _ _ _ _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ β ∈ S.aux_sym_1207, ∀ η > 0,
  ∃ m x y c A, ValuationSubmoduleAlgHomStruct X b M β η m x y c A

def AuxNs5246 : Prop := valuationNnrealDef_11 fun L Ω _ _ _ _ _ _ _ X b S M =>
  (∀ i f, M.v i f ≤ 1 → M.aux_sym_8801 X 1 (X.D f) i = (S.X i).D (M.red i f)) ∧
  (∀ β x, M.Over x β → x.aux_sym_61 (M.gen X β) = X.K x) ∧
  (∀ β, M.aux_sym_4658 X (-1) β.1 (M.gen X β) = 1 ∧ M.aux_sym_4658 X (-1) (S.aux_sym_2786 β).1 (M.gen X β) = 1 ∧
    β.2.aux_sym_61 (M.aux_sym_8801 X (-1) (M.gen X β) β.1 / S.gen β) = 0) ∧
  (∀ n ≥ (1 : ℤ), ∀ q ∈ X.R n 0, aux_sym_5384 X n b q = Finset.univ.sup fun i => M.aux_sym_4658 X n i q) ∧
  (∀ (n : ℤ) (E : AuxNs84 Ω _), (∀ x, E x ≠ 0 → M.sp x ∉ S.aux_decl_114) →
    (∀ q ∈ X.R n E, (∀ i, M.aux_sym_4658 X n i q ≤ 1) → M.aux_sym_8801 X n q ∈ S.aux_sym_4509 n (M.push E)) ∧
    (finrank L (S.aux_sym_4509 n (M.push E)) ≤ finrank Ω (X.R n E) →
      ∀ y ∈ S.aux_sym_4509 n (M.push E), ∃ q ∈ X.R n E, (∀ i, M.aux_sym_4658 X n i q ≤ 1) ∧ M.aux_sym_8801 X n q = y))

def finrankSumDef_3 : Prop := ∀ (L : Type) [Field L] (S : AuxNs5357 L) (n : ℤ) (E : ∀ i, AuxNs84 L (S.K i)) (T : Set S.ι),
  (∀ β ∈ S.aux_decl_114, E β.1 β.2 = 0) → (∀ i ∈ T, S.d i = 0 ∧ aux_sym_2928 L (S.K i) = 0 ∧ 0 ≤ (E i).aux_sym_377) →
  (∀ β ∈ S.aux_decl_114, β.1 ∈ T → (S.aux_sym_2786 β).1 ∉ T) → (∀ i ∉ T, 0 < (n - 1) * S.d i + (E i).aux_sym_377) →
    Module.Finite L (S.aux_sym_4509 n E) ∧ 2 * (finrank L (S.aux_sym_4509 n E) : ℤ) = ∑ i, ((2 * n - 1) * S.d i + 2 * (E i).aux_sym_377)

def submoduleLinIndepDef_2 : Prop := auxDef_6787 fun _ Ω F _ _ _ _ _ _ _ C => ∀ n ≥ (2 : ℤ),
  AuxNs1126 (C.ν n) (C.X.R n 0) ∧ AuxNs1126 (C.hat n) (C.X.R n 0) ∧
  (∃ (r : ℕ) (e : Fin r → F), Submodule.span Ω (Set.range e) = C.X.R n 0 ∧ LinearIndependent Ω e ∧
    (∀ γ i, C.ρ γ (e i) = e i) ∧ aux_sym_309 C.N (C.ν n) e ∧ aux_sym_309 C.N (C.hat n) e) ∧
  (∀ b, ∀ q ∈ C.X.R n 0, C.ν n b q ≤ C.hat n b q ∧
    ((∀ γ, C.ρ γ q = q) → ∃ c ∈ C.N.1, C.hat n b q = b.1 c)) ∧
  ∀ n' ≥ (2 : ℤ), ∀ b, ∀ q ∈ C.X.R n 0, ∀ q' ∈ C.X.R n' 0,
    C.ν (n + n') b (q * q') ≤ C.ν n b q * C.ν n' b q' ∧ C.hat (n + n') b (q * q') ≤ C.hat n b q * C.hat n' b q'

def auxDef_126 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F] (X : Frame Ω F),
  (∀ (d : Derivation ℤ Ω Ω) (f : F), ∃! a : Derivation ℤ F F, AuxNs1031 d a ∧ a X.x = f) ∧
  ∃ θ : Derivation ℤ Ω Ω →ₗ[Ω] X.R 2 0 →ₗ[Ω] Ω, (∀ d a, AuxNs1031 d a → ∀ q : X.R 2 0, aux_sym_1211 X a q = θ d q) ∧
    (∀ d, θ d = 0 ↔ ∃ a, AuxNs1031 d a ∧ ∀ P : aux_sym_9762 Ω F, P.aux_decl_218 0 (a P.aux_sym_350)) ∧
    (derivationDef_81 X → ∀ y : aux_sym_9762 Ω F, ∃ (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), AuxNs1031 d a ∧ y.aux_sym_61 (a y.aux_sym_350) = -1 ∧
      ∀ P : aux_sym_9762 Ω F, P ≠ y → P.aux_decl_218 0 (a P.aux_sym_350)) ∧
    ∀ (j : F ≃+* F) (σ : Ω ≃+* Ω), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) → ∀ d d' : Derivation ℤ Ω Ω,
      (∀ c, d' (σ c) = σ (d c)) → ∀ q q' : X.R 2 0, q'.1 = j q.1 * X.D (j X.x) ^ 2 → θ d' q' = σ (θ d q)

def auxDef_10442 : Prop := auxDef_6787 fun L Ω _ _ _ _ _ _ _ _ C => ∀ b (d : Derivation ℤ Ω Ω) a, AuxNs1031 d a →
  ((∀ c, b.1 (d c) ≤ b.1 c) ∨
    (C.aux_sym_8606 b ∧ (∀ c, d (algebraMap L Ω c) = 0) ∧ ∀ c ∈ C.N.1, b.1 c ≤ 1 → b.1 (d c) ≤ 1)) →
    ∀ q ∈ C.X.R 2 0, b.1 (aux_sym_1211 C.X a q) ≤ C.ν 2 b q

def AuxNs6662 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (b : aux_sym_3292 L t) (d : Derivation ℤ Ω Ω) (u : Ω), (∀ c, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') →
    u ≠ 0 → b.1 u < 1 → b.1 (d u) ≤ b.1 u → (∀ c, b.1 (d c) ≤ b.1 c) ∧
      ((∀ c, d (algebraMap L Ω c) = 0) → d u = u → ∀ c, c ≠ 0 →
        ∃ ρ : ℚ, aux_sym_6360 (b.1 c) = ρ * aux_sym_6360 (b.1 u) ∧ b.1 (d c / c - ρ) < 1)

def auxDef_13941 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C =>
  AuxNs46 (fun b : aux_sym_3292 L t => delta L C.X b.1) ∧
  (∀ (b : aux_sym_3292 L t) (S : AuxNs5357 L) (M : AuxStruct121 Ω F S), AuxNs6188 C.X b.1 M → S.auxDef_3918 → delta L C.X b.1 = M.aux_sym_134) ∧
  ∀ n ≥ (2 : ℤ), aux_sym_2348 (C.ν n) (C.X.R n 0) = C.la + n * (n - 1) / 2 * C.aux_sym_5702

def AuxNs80 : Prop := auxDef_6787 fun _ Ω F _ _ _ _ _ _ _ C => 0 ≤ C.aux_sym_5702 ∧ 0 ≤ C.aux_decl_190 ∧
  (∀ ε > (0 : ℝ), ∃ c, ∀ n ≥ (2 : ℤ), finrankSubmoduleNnrealDef_4 (C.ν n) (C.X.R n 0) (ε * n + c)) ∧
  ∀ n ≥ (2 : ℤ), ∀ q ∈ C.X.R n 0, q ≠ 0 → (2 * aux_sym_2928 Ω F - 2) * aux_sym_6081 (C.ν n) q ≤ n * C.aux_sym_5702

def valuationNnrealSumDef_2 (L : Type) {Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F)
    (b : Valuation Ω ℝ≥0) (p : ℝ) : Prop := ∃ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S), AuxNs6188 X b M ∧ S.auxDef_3918 ∧
  ((∃ τ : S.aux_sym_10325 → ℝ, (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ (∀ i, ∑ β ∈ S.aux_sym_1207 with β.1 = i, τ β ≤ S.d i) ∧
    p ≤ ∑ β ∈ S.aux_sym_1207, (2 * τ β - τ β ^ 2) * M.aux_decl_49 β / 2) ∨
  ∃ β ∈ S.aux_sym_1207, aux_sym_2928 L (S.K β.1) = 1 ∧ S.d β.1 = 1 ∧ p ≤ 4 * M.aux_decl_49 β)

def AuxNs215 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => 10 ^ 12 ≤ aux_sym_2928 Ω F → derivationDef_81 C.X →
  ∀ p : aux_sym_3292 L t → ℝ, AuxNs46 p → (∀ b, valuationNnrealSumDef_2 L C.X b.1 (p b)) → aux_sym_181 p ≤ (1 + 1 / 1000) * C.aux_sym_5702 + C.aux_decl_190 / 1000

structure DerivationAlgHomCardStruct {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω} (C : AuxNs409 L F t)
    {r : ℕ} (d₀ : Derivation ℤ Ω Ω) (d : Fin r → Derivation ℤ Ω Ω) (a₀ : Derivation ℤ F F)
    (a : Fin r → Derivation ℤ F F) : Prop where
  card : r + 4 = 3 * aux_sym_2928 Ω F
  aux_sym_6637 : d₀ t = 1 ∧ ∀ c, d₀ (algebraMap L Ω c) = 0
  aux_sym_648 : ∀ i, d i t = 0 ∧ ∀ c, ∃ c', d i (algebraMap L Ω c) = algebraMap L Ω c'
  lift : AuxNs1031 d₀ a₀ ∧ ∀ i, AuxNs1031 (d i) (a i)
  inj : ∀ q ∈ C.X.R 2 0, aux_sym_1211 C.X a₀ q = 0 → (∀ i, aux_sym_1211 C.X (a i) q = 0) → q = 0

def AuxNs345.aux_decl_336 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (N : AuxNs345 L t) : ℝ :=
  aux_sym_181 (fun b : aux_sym_3292 L t => 1 - b.aux_sym_303 N) - 2

def AuxNs20 : Prop := auxDef_6787 fun _ Ω F _ _ _ _ _ _ _ C => 10 ^ 20 ≤ aux_sym_2928 Ω F →
  ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, DerivationAlgHomCardStruct C d₀ d a₀ a → 0 ≤ C.N.aux_decl_336 ∧ C.aux_sym_5702 ≤ 20 * C.N.aux_decl_336 ∧
    -(10 ^ 18 * C.N.aux_decl_336) ≤ aux_sym_2348 (C.hat 2) (.span Ω {q | q ∈ C.X.R 2 0 ∧ aux_sym_1211 C.X a₀ q = 0}) ∧
    ∀ b i, ∀ q ∈ C.X.R 2 0, aux_sym_1211 C.X a₀ q = 0 → b.1 (aux_sym_1211 C.X (a i) q) ≤ C.ν 2 b q

def Core : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => 10 ^ 20 ≤ aux_sym_2928 Ω F →
  ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, DerivationAlgHomCardStruct C d₀ d a₀ a →
  (∀ (σ : Ω ≃ₐ[L⟮t⟯] Ω) (j : F ≃+* F), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) → ∀ c ∈ C.N.1, σ c = c) →
    aux_sym_2928 Ω F ≤ 10 ^ 30 * finrank L⟮t⟯ C.N.1

def AuxNs203 : Prop := ∀ (g : ℕ) (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], AuxNs4317 Ω F g →
  ∀ (L Ω' : Type) [Field L] [Field Ω'] [Algebra ℂ L] [Algebra L Ω'] [Algebra ℂ Ω'] [IsScalarTower ℂ L Ω'] (t : Ω'),
    AuxNs311 L t → ∀ (N : AuxNs345 L t) (φ : aux_sym_3255 Ω F →ₐ[ℂ] Ω'), (∀ x, φ x ∈ N.1) → (∃ x, Transcendental L (φ x)) →
      g ≤ 10 ^ 30 * finrank L⟮t⟯ N.1

end aux_sym_5167.AuxNs6291
