import Proofs.Valuation.ValuationDerivationMatrix3

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

def auxDef_1259 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] (_ : Ω)
    (ρ r : ℕ), Ext Ω F ρ r → (Fin ρ → F) → (Fin r → F →ₗ[Ω] Ω) → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] (t : Ω), AuxNs311 L t →
    2 ≤ aux_sym_2928 Ω F → ∀ (ρ r : ℕ) (E : Ext Ω F ρ r) η ξ, E.Is L t η ξ → p L Ω F t ρ r E η ξ

def valuationNnrealFinsetDef_3 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0) (S : AuxNs5357 L), AuxStruct121 Ω F S → Finset S.aux_sym_10325 → Prop) : Prop :=
  valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => ∀ P, AuxStruct266 X b M P → p L Ω F X b S M P

def valuationLinearMapNnrealDef (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] (_ : Ω)
    (ρ r : ℕ) (_ : Ext Ω F ρ r) (_ : Fin r → F →ₗ[Ω] Ω) (_ : Valuation Ω ℝ≥0) (S : AuxNs5357 L), AuxStruct121 Ω F S →
      Finset S.aux_sym_10325 → (S.aux_sym_10325 → Fin ρ) → Prop) : Prop :=
  auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : aux_sym_3292 L t) (S : AuxNs5357 L) (M : AuxStruct121 Ω F S) P w io,
    AuxStruct266 E.X b.1 M P → AuxNs464 E.X b.1 M P η w io → p L Ω F t ρ r E ξ b.1 S M P io

def AuxNs3 : Prop := valuationNnrealFinsetDef_3 fun L Ω F _ _ _ _ _ _ X b S M P => (∀ i, 0 ≤ S.d i) ∧
  (∃ n₀, ∀ n ≥ n₀, ∃ G, aux_sym_6058 X M n G) ∧ (S.aux_decl_114 = ∅ → ∀ n ≥ 3, ∃ G, aux_sym_6058 X M n G)

def AuxNs324 : Prop := valuationNnrealFinsetDef_3 fun L Ω F _ _ _ _ _ _ X b S M P => ∀ f : F,
  (∀ β, ∃ f', M.v β.1 (f' / M.gen X β) ≤ 1 ∧ M.v (S.aux_sym_2786 β).1 (f' / M.gen X β) ≤ 1 ∧
    ∀ y, M.Over y β → y.aux_decl_218 0 ((f - f') / M.gen X β)) → ∀ β : S.aux_sym_10325, M.v β.1 (f / M.gen X β) ≤ 1

def AuxNs2266 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] (t : Ω),
  AuxNs311 L t → 2 ≤ aux_sym_2928 Ω F → ∀ (X : Frame Ω F) l k, AuxNs5102 L t X l k → ∀ (b : aux_sym_3292 L t) (S : AuxNs5357 L) (M : AuxStruct121 Ω F S)
    P, AuxStruct266 X b.1 M P → ∀ β (V : ValuationSubring F), (∀ a ∈ M.AuxStruct4 β, a ∈ V) →
      l.sup V.valuation * V.valuation (M.gen X β) ^ 3 = max 1 (V.valuation (algebraMap Ω F t)) ^ k

def AuxNs4953 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β ∈ S.aux_decl_114, ∀ c : Ω,
  M.par β * M.par (S.aux_sym_2786 β) = algebraMap Ω F c → ∃ y y' : aux_sym_9762 Ω F, y ≠ y' ∧ M.Over y β ∧ M.Over y' β ∧
    (∀ y'', M.Over y'' β → y''.aux_sym_61 (M.par β - M.par (S.aux_sym_2786 β)) = if y'' = y ∨ y'' = y' then 1 else 0) ∧
    (∀ a ∈ M.AuxStruct4 β, (∃ a' ∈ M.AuxStruct4 β, ∃ a'' ∈ M.AuxStruct4 β, a = M.par β * a' + M.par (S.aux_sym_2786 β) * a'') ↔
      b (y.val a + y'.val a) ≤ b c) ∧
    ∀ y'' ∈ ({y, y'} : Set _), ∀ a, y''.aux_decl_218 0 a →
      2 * c * X.aux_sym_81 y'' (a / (M.gen X β * M.par β * (M.par β - M.par (S.aux_sym_2786 β)))) = y''.val a

def AuxNs3227 : Prop := valuationNnrealFinsetDef_3 fun L Ω F _ _ _ _ _ _ X b S M P => ∀ (ρ : ℕ) (η : Fin ρ → F),
  Submodule.span Ω (Set.range η) = X.R 2 0 → LinearIndependent Ω η →
    ∃ (m : Matrix (Fin ρ) (Fin ρ) Ω) (w : _) (io : _), m.det ≠ 0 ∧ AuxNs464 X b M P (fun i => ∑ j, m i j • η j) w io

def AuxNs395 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => ∃ D : Finset (aux_sym_9762 Ω F),
  (∀ y ∈ D, M.sp y ∉ S.aux_decl_114) ∧ Set.InjOn M.sp D ∧ ∀ ψ : X.R 2 0 →ₗ[Ω] Ω, (∀ q, b (ψ q) ≤ aux_sym_5384 X 2 b q.1) →
    ∃ c : aux_sym_9762 Ω F → Ω, (∀ y, b (c y) ≤ 1) ∧ ∀ q, ψ q = ∑ y ∈ D, c y * y.val (q.1 * M.gen X (M.sp y) ^ 2)

def AuxNs3628 : Prop := valuationLinearMapNnrealDef fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∃ f lam, AuxNs100 E M P io f lam

def AuxNs5398 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), AuxNs1031 d a →
  (∀ c, b (d c) ≤ b c) → (∃ f, ∀ β, M.v β.1 ((a (M.par β) / X.D (M.par β) - f) / M.gen X β) ≤ 1 ∧
    M.v (S.aux_sym_2786 β).1 ((a (M.par β) / X.D (M.par β) - f) / M.gen X β) ≤ 1) ∧ ∀ β,
    (∀ y, M.Over y β → y.aux_decl_218 0 ((a y.aux_sym_350 / X.D y.aux_sym_350 - a (M.par β) / X.D (M.par β)) / M.gen X β)) ∧
    ∀ o ∈ M.AuxStruct4 β, a o - a (M.par β) / X.D (M.par β) * X.D o ∈ M.AuxStruct4 β ∧ M.gen X β * X.D o ∈ M.AuxStruct4 β

def AuxNs5785 : Prop := valuationLinearMapNnrealDef fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam, AuxNs100 E M P io f lam →
  ∃ c : L, sum_aux_2 E b M (t - algebraMap L Ω c) lam

def Span : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, AuxStruct59 M G → (∀ i, S.d i + 2 < auxDef_3817 M G i) →
  ∃ s : Finset F, (∀ a ∈ s, a ∈ auxDef_3305 M G) ∧ ∀ β, ∃ a ∈ s, a ≠ 0 ∧ G β / a ∈ M.AuxStruct4 β ∧ (β ∉ S.aux_decl_114 → ∃ a' ∈ s,
    X.D (a' / a) ≠ 0 ∧ M.gen X β * X.D (a' / a) ∈ M.AuxStruct4 β ∧ (M.gen X β * X.D (a' / a))⁻¹ ∈ M.AuxStruct4 β)

def AuxNs58 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ P ⊆ S.aux_decl_114, ∀ ω : F, ω = 1 ∨ ω = -1 → ∀ q : S.aux_sym_10325 → F,
  (∀ β, q β = if β ∈ P ∨ S.aux_sym_2786 β ∈ P then M.par β + ω * M.par (S.aux_sym_2786 β) else 1) →
    AuxStruct59 M q ∧ ∀ i, -(S.val i : ℤ) ≤ auxDef_3817 M q i

def AuxNs2708 : Prop := valuationLinearMapNnrealDef fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam, AuxNs100 E M P io f lam →
  ∀ n G, aux_sym_6058 E.X M n G → ∀ (σ : F) (a a' : S.aux_sym_10325 → F), (∀ β, a β ∈ M.AuxStruct4 β ∧ a' β ∈ M.AuxStruct4 β ∧
    σ = G β * (a β * (aux_sym_4166 M P β / M.gen E.X β) + a' β * (aux_sym_4166 M P (S.aux_sym_2786 β) / M.gen E.X (S.aux_sym_2786 β)))) →
      ∃ w, ∀ β, AuxNs445 E.X M P lam G β (w, σ) (a β) (a' β)

def AuxNs897 : Prop := valuationLinearMapNnrealDef fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam, AuxNs100 E M P io f lam →
  ∀ n G, aux_sym_6058 E.X M n G → ∀ τ, ∃ d, AuxNs6888 E.X M P τ lam G d

def valuationLinearMapAlgHomDef (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] (_ : Ω)
    (ρ r : ℕ) (_ : Ext Ω F ρ r) (_ : Fin r → F →ₗ[Ω] Ω) (_ : Valuation Ω ℝ≥0) (S : AuxNs5357 L), AuxStruct121 Ω F S →
      Finset S.aux_sym_10325 → ℕ → Finset (AuxNs5020 Ω F ρ) → Prop) : Prop :=
  valuationLinearMapNnrealDef fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam n G (c : L) d, AuxNs100 E M P io f lam → aux_sym_6058 E.X M n G →
    sum_aux_2 E b M (t - algebraMap L Ω c) lam → AuxNs6888 E.X M P (t - algebraMap L Ω c) lam G d →
      p L Ω F t ρ r E ξ b S M P n d

def AuxNs6907 : Prop := valuationLinearMapAlgHomDef fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d => aux_sym_7570 E n d

def AuxNs2049 : Prop := valuationLinearMapAlgHomDef fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d => ∀ V, AuxNs1608 b V → AuxNs3805 t E b d V

def aux_sym_3229 : Prop := valuationLinearMapAlgHomDef fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d => ∀ V, AuxNs1608 b V → submoduleDef_63 E d V

def AuxNs1300 : Prop := valuationLinearMapAlgHomDef fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d =>
  (∃ c : L, ∀ v ∈ aux_decl_65 b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1) ∧
    ∀ y, aux_sym_4185 E.X b M P ξ ≤ y → matrixDetSubmoduleDef_4 E b d (∑ β ∈ P, M.aux_sym_272 β) y

def AuxNs3468 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ P ⊆ S.aux_decl_114, ∀ (n : ℤ) (k : ℕ) (q : F) (G : S.aux_sym_10325 → F),
  q ∈ X.R n 0 → q ≠ 0 → (∀ β, β ∈ P ∨ S.aux_sym_2786 β ∈ P → G β ≠ 0 ∧ G (S.aux_sym_2786 β) / G β ∈ M.AuxStruct4 β ∧
    (∀ y, M.Over y β → y.aux_sym_61 (G β) = -(n * X.K y)) ∧
    (auxDef_2326 M β).valuation q = (auxDef_2326 M β).valuation (G β * M.par β ^ k)) →
      sum_aux_3 X (fun y => ∑ β ∈ P with M.Over y β, M.aux_sym_272 β / 2) n q ≤ k * ∑ β ∈ P, M.aux_sym_272 β

def AuxNs2711 : Prop := valuationLinearMapAlgHomDef fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P n d =>
  ∃ μ 𝒱, AuxNs20 t E n b d μ 𝒱 (∑ β ∈ P, M.aux_sym_272 β)

def AuxNs5966 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ m : Matrix (Fin ρ) (Fin ρ) Ω, m.det ≠ 0 →
  (E.aux_sym_78 m).Is L t (fun i => ∑ j, m i j • η j) ξ

def AuxNs393 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ m : Matrix (Fin ρ) (Fin ρ) Ω, m.det ≠ 0 →
  ∀ n (b : aux_sym_3292 L t) d y, aux_sym_8606 L t (E.aux_sym_78 m) n b.1 d y → aux_sym_8606 L t E n b.1 (d.image (AuxNs5020.aux_sym_78 m)) y

def auxDef_2936 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : aux_sym_3292 L t) (S : AuxNs5357 L) (M : AuxStruct121 Ω F S) P n G
  y, AuxStruct266 E.X b.1 M P → aux_sym_6058 E.X M n G → aux_sym_4185 E.X b.1 M P ξ ≤ y → ∃ d, aux_sym_8606 L t E n b.1 d y

def auxDef_2981 : Prop := AuxStruct41 → AuxStruct222 → AuxNs3
def auxDef_403 : Prop := AuxStruct41 → AuxStruct222 → AuxNs3 → AuxNs324
def auxDef_6930 : Prop := AuxStruct41 → AuxStruct222 → AuxNs2266
def auxDef_7768 : Prop := AuxStruct41 → AuxStruct222 → AuxNs4953
def auxDef_6430 : Prop := AuxStruct41 → AuxStruct222 → AuxNs4953 → AuxNs3227
def auxDef_11719 : Prop := AuxStruct41 → AuxStruct222 → AuxNs395
def auxDef_5575 : Prop := AuxStruct41 → AuxStruct222 → AuxNs4953 → AuxNs395 → AuxNs3628
def auxDef_9515 : Prop := AuxStruct41 → AuxStruct222 → AuxNs5398
def auxDef_8184 : Prop := AuxStruct41 → AuxStruct222 → AuxNs324 → AuxNs5398 → AuxNs5785
def auxDef_8127 : Prop := AuxStruct41 → AuxStruct222 → AuxNs5398 → Span
def auxDef_2147 : Prop := AuxStruct41 → AuxStruct222 → AuxNs58
def auxDef_12829 : Prop := AuxStruct41 → AuxStruct222 → AuxNs2708
def auxDef_5963 : Prop := AuxStruct41 → AuxStruct222 → AuxNs3 → Span → AuxNs58 → AuxNs2708 → AuxNs897
def auxDef_8741 : Prop := AuxStruct41 → AuxStruct222 → AuxNs2266 → AuxNs6907
def auxDef_2191 : Prop := AuxStruct41 → AuxStruct222 → AuxNs2266 → AuxNs2049
def auxDef_14105 : Prop := AuxStruct41 → AuxStruct222 → aux_sym_3229
def auxDef_9447 : Prop := AuxStruct41 → AuxNs1300
def auxDef_10876 : Prop := AuxStruct41 → AuxStruct222 → AuxNs3468
def auxDef_1062 : Prop := AuxStruct41 → AuxStruct222 → AuxNs2266 → AuxNs3468 → AuxNs2711
def auxDef_12451 : Prop := AuxStruct41 → AuxNs5966
def auxDef_10129 : Prop := AuxStruct41 → AuxNs393

theorem aux_sym_10984 (h1 : AuxNs3227) (h2 : AuxNs3628) (h3 : AuxNs5785) (h4 : AuxNs897) (h5 : AuxNs6907)
    (aux_sym_10106 : AuxNs2049) (h7 : aux_sym_3229) (h_step_21241 : AuxNs1300) (h_step_256 : AuxNs2711) (h_step_42554 : AuxNs5966) (h_step_11541 : AuxNs393) :
    auxDef_2936 := by
  intro L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P n G y hP hG hy
  obtain ⟨m, w, io, hm, hA⟩ := h1 L Ω F t hB hg E.X b S M hP.model P hP ρ η hE.span hE.ind
  have h_step_42058 := h_step_42554 L Ω F t hB hg ρ r E η ξ hE m hm
  obtain ⟨f, lam, hF⟩ := h2 L Ω F t hB hg ρ r _ _ ξ h_step_42058 b S M P w io hP hA
  obtain ⟨c, hc⟩ := h3 L Ω F t hB hg ρ r _ _ ξ h_step_42058 b S M P w io hP hA f lam hF
  obtain ⟨d, hd⟩ := h4 L Ω F t hB hg ρ r _ _ ξ h_step_42058 b S M P w io hP hA f lam hF n G hG (t - algebraMap L Ω c)
  have k : ∀ {p}, valuationLinearMapAlgHomDef p → p L Ω F t ρ r (E.aux_sym_78 m) ξ b.1 S M P n d :=
    fun h => h L Ω F t hB hg ρ r _ _ ξ h_step_42058 b S M P w io hP hA f lam n G c d hF hG hc hd
  obtain ⟨μ, 𝒱, hμ⟩ := k h_step_256
  exact ⟨_, h_step_11541 L Ω F t hB hg ρ r E η ξ hE m hm n b d y
    ⟨⟨k h5, k aux_sym_10106, k h7, (k h_step_21241).1⟩, _, μ, 𝒱, (k h_step_21241).2 y hy, hμ⟩⟩

end aux_sym_5167.AuxNs6225.AuxNs18
