import Proofs.IntermediateField.IntermediateFieldValuationMatrix9

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs36

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

def auxDef_1818 (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω], Ω → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t → p L Ω t

def AuxNs144 : Prop := auxDef_1818 fun L Ω _ _ _ t => ∀ (K : Type) [Field K] [Algebra Ω K] (V : ValuationSubring K),
  (Over L Ω V ↔ ∃ b : aux_sym_3292 L t, AuxNs1608 b.1 V) ∧ ∀ b : aux_sym_3292 L t, AuxNs1608 b.1 V →
    (∀ a, algebraMap Ω K a ∈ V) ∨ ∀ a, algebraMap Ω K a ∈ V ↔ b.1 a ≤ 1

def valuationAlgHomNnrealDef_27 : Prop := valuationNnrealDef_23 fun L Ω F _ _ _ _ _ b => ∀ V : ValuationSubring F,
  (∀ a, algebraMap Ω F a ∈ V ↔ b a ≤ 1) → (∀ f : F, ∃ c : Ω, c ≠ 0 ∧ c • f ∈ V) →
    ∃ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) ∧ ∀ f, (w f < 1 → f ∈ V) ∧ (f ∈ V → w f ≤ 1)

def AuxNs934 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ x : aux_sym_9762 Ω F, (∀ f, f ∈ valuationNnrealDef_9 x b ↔ x.aux_decl_218 0 f ∧ b (x.val f) ≤ 1) ∧ AuxNs1608 b (valuationNnrealDef_9 x b) ∧ AuxNs1608 b x.R ∧
    ∀ β, M.Over x β → ∀ a ∈ M.AuxStruct4 β, a ∈ valuationNnrealDef_9 x b ∧ a ∈ x.R) ∧
  ∀ β, (∀ f, f ∈ auxDef_2326 M β ↔ M.v β.1 f ≤ 1 ∧ β.2.aux_decl_218 0 (M.red β.1 f)) ∧ AuxNs1608 b (auxDef_2326 M β) ∧
    (∀ a, a ∈ M.AuxStruct4 β ↔ ∀ V, AuxNs1608 b V → (∀ a' ∈ M.AuxStruct4 β, a' ∈ V) → a ∈ V) ∧
    ∀ a ∈ M.AuxStruct4 β, a ∈ auxDef_2326 M β ∧ M.ev (S.aux_sym_2786 β) a = M.ev β a ∧ (a⁻¹ ∈ auxDef_2326 M β → a⁻¹ ∈ M.AuxStruct4 β) ∧
      (M.ev β a ≠ 0 ↔ a ≠ 0 ∧ a⁻¹ ∈ M.AuxStruct4 β)

def AuxNs4442 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ V, AuxNs1608 b V → ∃ β, ∀ a ∈ M.AuxStruct4 β, a ∈ V

def submoduleDef_69 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, AuxStruct59 M G →
  (∀ x β, M.Over x β → aux_sym_2075 M G x = -x.aux_sym_61 (G β)) ∧ (∀ β : S.aux_sym_10325, auxDef_3210 M G β.1 β.2 = -M.aux_sym_120 Ω β (G β) ∧
    auxDef_3210 M G (S.aux_sym_2786 β).1 (S.aux_sym_2786 β).2 = -M.aux_sym_120 Ω (S.aux_sym_2786 β) (G β) ∧
    nnrealISupDef M G β.1 = M.v β.1 (G β) ∧ nnrealISupDef M G (S.aux_sym_2786 β).1 = M.v (S.aux_sym_2786 β).1 (G β)) ∧ (∀ i, nnrealISupDef M G i ≠ 0) ∧
  (∀ φ, φ ∈ auxDef_3305 M G ↔ φ ∈ aux_sym_2217 Ω (aux_sym_2075 M G) ∧ aux_sym_10002 M G φ ≤ 1) ∧
  (∀ (c : Ω) φ, aux_sym_10002 M G (c • φ) = b c * aux_sym_10002 M G φ) ∧
  ∀ W : Submodule Ω F, Module.Finite Ω W → AuxNs420 b (aux_sym_10002 M G) W

def sumDef_97 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, AuxStruct59 M G → (aux_sym_2075 M G).aux_sym_377 = ∑ i, auxDef_3817 M G i ∧
  (∀ φ, φ ≠ 0 → ∀ i, {P | M.aux_sym_120 Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) ≠ 0}.Finite ∧ ∑ᶠ P, M.aux_sym_120 Ω ⟨i, P⟩ (φ / G ⟨i, P⟩) = auxDef_3817 M G i) ∧
  ∀ φ ∈ auxDef_3305 M G, ∀ i, M.v i φ = nnrealISupDef M G i → 0 ≤ auxDef_3817 M G i

def auxDef_1881 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ f, f ≠ 0 → AuxStruct59 M (fun _ => f) ∧ aux_sym_2075 M (fun _ => f) = -aux_decl_448 Ω f ∧ ∀ i, auxDef_3817 M (fun _ => f) i = 0) ∧
  ∀ G, AuxStruct59 M G → (∀ n : ℤ, AuxStruct59 M (G ^ n) ∧ aux_sym_2075 M (G ^ n) = n • aux_sym_2075 M G ∧
      ∀ i, auxDef_3210 M (G ^ n) i = n • auxDef_3210 M G i ∧ auxDef_3817 M (G ^ n) i = n * auxDef_3817 M G i ∧ nnrealISupDef M (G ^ n) i = nnrealISupDef M G i ^ n) ∧
    (∀ G', AuxStruct59 M G' → AuxStruct59 M (G * G') ∧ aux_sym_2075 M (G * G') = aux_sym_2075 M G + aux_sym_2075 M G' ∧
      ∀ i, auxDef_3210 M (G * G') i = auxDef_3210 M G i + auxDef_3210 M G' i ∧ auxDef_3817 M (G * G') i = auxDef_3817 M G i + auxDef_3817 M G' i ∧
        nnrealISupDef M (G * G') i = nnrealISupDef M G i * nnrealISupDef M G' i) ∧
    ∀ G', (∀ β, G' β ≠ 0 ∧ G' β / G β ∈ M.AuxStruct4 β ∧ G β / G' β ∈ M.AuxStruct4 β) → AuxStruct59 M G' ∧ aux_sym_2075 M G' = aux_sym_2075 M G ∧
      auxDef_3210 M G' = auxDef_3210 M G ∧ nnrealISupDef M G' = nnrealISupDef M G ∧ auxDef_3305 M G' = auxDef_3305 M G

def auxDef_5557 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M =>
  (AuxStruct59 M (M.gen X)⁻¹ ∧ aux_sym_2075 M (M.gen X)⁻¹ = X.K ∧
    ∀ i, auxDef_3817 M (M.gen X)⁻¹ i = S.d i ∧ nnrealISupDef M (M.gen X)⁻¹ i = M.v i (X.D (M.z i))) ∧
  ∀ E : AuxNs84 Ω F, (∀ x, E x ≠ 0 → M.sp x ∉ S.aux_decl_114) → ∃ G, AuxStruct59 M G ∧ aux_sym_2075 M G = E ∧ auxDef_3210 M G = M.push E ∧
    (∀ i, nnrealISupDef M G i = 1) ∧ ∀ β ∈ S.aux_decl_114, G β = 1

def auxDef_11051 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (s : S.ι → Ω) (k : S.aux_sym_10325 → ℤ) (G : S.aux_sym_10325 → F),
  (∀ i, s i ≠ 0) → (∀ β ∈ S.aux_decl_114, aux_sym_6360 (b (s (S.aux_sym_2786 β).1)) - aux_sym_6360 (b (s β.1)) = k β * M.aux_sym_272 β) →
  (∀ β, G β = s β.1 • if β ∈ S.aux_decl_114 then M.par β ^ k β else 1) → AuxStruct59 M G ∧ aux_sym_2075 M G = 0 ∧
    ∀ i, nnrealISupDef M G i = b (s i) ∧ auxDef_3817 M G i = -∑ β ∈ S.aux_decl_114 with β.1 = i, k β

def AuxNs115 : Prop := ∀ (L : Type) [Field L] (S : AuxNs5357 L) (w : S.aux_sym_10325 → ℚ) (e : S.ι → ℚ), S.AuxNs4271 →
  (∀ β ∈ S.aux_decl_114, 0 < w β ∧ w (S.aux_sym_2786 β) = w β) → ∑ i, e i = 0 →
    ∃ h : S.ι → ℚ, ∀ i, ∑ β ∈ S.aux_decl_114 with β.1 = i, w β * (h β.1 - h (S.aux_sym_2786 β).1) = e i

def sumDef_125 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ e : S.ι → ℤ, ∑ i, e i = 0 → ∃ (n : ℕ) (G : _), 0 < n ∧ AuxStruct59 M G ∧ aux_sym_2075 M G = 0 ∧ ∀ i, auxDef_3817 M G i = n * e i) ∧
  ∀ (e : S.ι → ℤ) (c : ℤ), 0 ≤ e → e ≠ 0 → ∃ (n₀ : ℕ) (G : _), AuxStruct59 M G ∧ aux_sym_2075 M G = 0 ∧
    ∀ n ≥ n₀, ∀ i, c ≤ n * e i + auxDef_3817 M G i

def AuxNs3403 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G T, AuxStruct59 M G → AuxNs6177 M G T →
  aux_sym_2217 Ω (X.K - aux_sym_2075 M G) = ⊥ ∧ ∀ h : S.ι → F, (∀ β, h β.1 / G β ∈ auxDef_2326 M β) →
    (∀ β ∈ S.aux_decl_114, M.ev β (h β.1 / G β) = M.ev (S.aux_sym_2786 β) (h (S.aux_sym_2786 β).1 / G β)) →
      ∃ φ ∈ auxDef_3305 M G, ∀ i, M.v i (φ - h i) < nnrealISupDef M G i

def auxDef_13281 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G T, AuxStruct59 M G → AuxNs6177 M G T →
  ∀ h : S.aux_sym_10325 → F, (∀ β, (h (S.aux_sym_2786 β) - h β) / G β ∈ M.AuxStruct4 β) →
    (∀ i P P', M.v i (h ⟨i, P⟩ - h ⟨i, P'⟩) ≤ nnrealISupDef M G i) → {x : aux_sym_9762 Ω F | ¬x.aux_decl_218 0 (h (M.sp x))}.Finite →
      ∃ φ, ∀ β, (φ - h β) / G β ∈ M.AuxStruct4 β

def AuxNs1114 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G (n : ∀ i, AuxNs84 L (S.K i)) (a : S.aux_sym_10325 → F),
  AuxStruct59 M G → (∀ i, 0 ≤ n i ∧ S.d i + (n i).aux_sym_377 < auxDef_3817 M G i) →
  (∀ β, a β / G β ∈ M.AuxStruct4 β ∧ a (S.aux_sym_2786 β) = a β) → ∃ φ ∈ auxDef_3305 M G,
    ∀ β : S.aux_sym_10325, β.2.aux_decl_218 (n β.1 β.2 + S.aux_sym_5043 β.1 β.2) (M.red β.1 ((φ - a β) / G β))

def auxDef_10070 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G, AuxStruct59 M G → ∀ β,
  ((∀ i, S.d i + 1 < auxDef_3817 M G i) → ∃ φ ∈ auxDef_3305 M G, M.ev β (φ / G β) = 1) ∧
  ((∀ i, S.d i + 2 < auxDef_3817 M G i) → ∃ φ ∈ auxDef_3305 M G, β.2.aux_sym_61 (M.red β.1 (φ / G β)) = 1 ∧
    (β ∈ S.aux_decl_114 → (S.aux_sym_2786 β).2.aux_decl_218 2 (M.red (S.aux_sym_2786 β).1 (φ / G β))))

def AuxNs60 : Prop := auxDef_1818 fun L Ω _ _ _ t => ∀ ψ : aux_sym_3292 L t → ℝ, AuxNs46 ψ → 0 < aux_sym_181 ψ →
  ∃ a : Ω, a ≠ 0 ∧ ∀ b, 0 ≤ ψ b + aux_sym_6360 (b.1 a)

def nnrealFinsetDef_4 : Prop := auxDef_1818 fun L Ω _ _ _ t => AuxNs46 (fun b : aux_sym_3292 L t => aux_sym_6360 (max 1 (b.1 t))) ∧
  aux_sym_181 (fun b : aux_sym_3292 L t => aux_sym_6360 (max 1 (b.1 t))) = -1 ∧
  ∀ φ : aux_sym_3292 L t → ℝ≥0, (∀ b, ∃ c, c ≠ 0 ∧ φ b = b.1 c) → AuxNs46 (fun b => aux_sym_6360 (φ b)) →
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset Ω, ∀ b, A.sup b.1 = φ b * max 1 (b.1 t) ^ k

def submoduleNnrealFinsetDef : Prop := auxDef_1818 fun L Ω _ _ _ t => ∀ (V : Type) [AddCommGroup V] [Module Ω V]
  (ν : aux_sym_3292 L t → V → ℝ≥0) (W : Submodule Ω V), AuxNs1126 ν W → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset V, ∀ b,
    (∀ q ∈ A, q ∈ W ∧ ν b q ≤ max 1 (b.1 t) ^ k) ∧ ∀ v ∈ W, ν b v ≤ max 1 (b.1 t) ^ k →
      ∃ c : V → Ω, (∀ q, b.1 (c q) ≤ 1) ∧ v = ∑ q ∈ A, c q • q

def AuxNs96 : Prop := ∀ (Ω K W : Type) [Field Ω] [Field K] [Algebra Ω K] [AddCommGroup W] [Module K W] (G : Finset W)
  (w : W), (∀ V : ValuationSubring K, (∀ a, algebraMap Ω K a ∈ V) → w ∈ aux_sym_5846 G V) → ∃ A : Finset Ω,
    ∀ (V : ValuationSubring K) (c : K), c ∈ V → (∀ a ∈ A, c * algebraMap Ω K a ∈ V) → c • w ∈ aux_sym_5846 G V

def auxDef_9140 : Prop := auxDef_5384 fun L Ω F _ _ _ _ _ t => ∀ (C : AuxNs409 L F t) (Φ : Finset F),
  (∃ C' : AuxNs409 L F t, C'.X = C.X ∧ C.N.1 ≤ C'.N.1 ∧ ∀ γ, ∀ u ∈ Φ, C'.ρ γ u = u) ∧
  ∀ (b : aux_sym_3292 L t) w z, AuxNs4021 b.1 w z → ∃ N : AuxNs345 L t, ∀ γ : Ω ≃ₐ[C.N.1] Ω, (∀ a ∈ N.1, γ a = a) →
    b.AuxNs3684 γ b → ∀ f, w (C.ρ γ f) = w f

def linIndepAlgHomDef : Prop := auxDef_5384 fun L Ω F _ _ _ _ _ t => ∀ (x : F) (r : ℕ) (e : Fin r → F),
  (∀ c, x ≠ algebraMap Ω F c) → LinearIndependent Ω e →
    AuxNs1717 fun b : aux_sym_3292 L t => ∀ w, AuxNs4021 b.1 w x → AuxNs3290 b.1 w e

def AuxNs1192 : Prop := auxDef_5384 fun L Ω F _ _ _ _ _ t => ∀ (C : AuxNs409 L F t) (N : AuxNs345 L t) (ν : aux_sym_3292 L t → F → ℝ≥0)
  (W : Submodule Ω F), (∀ b, AuxNs420 b.1 (ν b) W) → (∀ (γ : Ω ≃ₐ[C.N.1] Ω) b b', (∀ a ∈ N.1, γ a = a) → b.AuxNs3684 γ b' →
    ∀ φ ∈ W, C.ρ γ φ ∈ W → ν b' φ = ν b (C.ρ γ φ)) →
  AuxNs1717 (fun b => ∃ w, AuxNs4021 b.1 w C.X.x ∧ ∀ φ ∈ W, ν b φ = w φ) → AuxNs1126 ν W

def auxDef_11476 : Prop := valuationNnrealDef_15 fun L Ω F _ _ _ _ _ _ X b S M => ∀ u, (∀ w, AuxNs4021 b w u → ∃ i, M.v i = w) →
  ∀ β, u ∈ M.AuxStruct4 β ∨ u⁻¹ ∈ M.AuxStruct4 β

def finsetDef_201 : Prop := valuationNnrealDef_13 fun L Ω F _ _ _ _ _ _ X b => ∀ Φ : Finset F, ∃ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S),
  AuxNs6188 X b M ∧ AuxNs1035 M Φ ∧ ∀ u ∈ Φ, ∀ w, AuxNs4021 b w u → ∃ i, M.v i = w

def finsetDef_13 : Prop := auxDef_5384 fun L Ω F _ _ _ _ _ t => ∀ (X : Frame Ω F) (Φ : Finset F),
  AuxNs1717 fun b : aux_sym_3292 L t => ∃ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S), AuxNs6188 X b.1 M ∧ AuxNs1035 M Φ ∧ Subsingleton S.ι ∧
    ∀ w, AuxNs4021 b.1 w X.x ↔ ∃ i, M.v i = w

def auxDef_8338 : Prop := auxDef_5384 fun L Ω F _ _ _ _ _ t => ∀ (X : Frame Ω F) (Φ : Finset F),
  ∃ 𝒜 : AuxStruct20 L F t, aux_decl_856 𝒜 X Φ

def aux_sym_7859 : Prop := auxDef_6339 fun L Ω K _ _ _ _ _ t x => ∀ B, AlgHomFinsuppStruct L t x B → ∀ D N : AuxNs190 K,
  (∀ (N' : AuxNs190 K) (s : K), s ≠ 0 → (∀ V, Over L Ω V → ∃ u, AuxStruct27 N V u ∧ AuxStruct27 N' V (s * u)) → B D N = B D N') ∧
  ∀ ψ : aux_sym_3292 L t → ℝ, AuxNs46 ψ → (∀ b, ∃ c : Ω, aux_sym_6360 (b.1 c) = -ψ b ∧ ∀ V, AuxNs1608 b.1 V → AuxStruct27 N V (algebraMap Ω K c)) →
    B D N = aux_sym_181 ψ * B D (aux_sym_347 K t)

def auxDef_6020 : Prop := AuxStruct41 → AuxNs144
def auxDef_980 : Prop := AuxStruct41 → valuationAlgHomNnrealDef_27
def auxDef_3407 : Prop := AuxStruct41 → AuxNs934
def auxDef_13202 : Prop := AuxStruct41 → AuxNs144 → valuationAlgHomNnrealDef_27 → AuxNs934 → AuxNs4442
def auxDef_14212 : Prop := AuxStruct41 → AuxNs934 → submoduleDef_69
def auxDef_11491 : Prop := AuxStruct41 → AuxNs934 → submoduleDef_69 → sumDef_97
def auxDef_1483 : Prop := AuxStruct41 → AuxNs934 → submoduleDef_69 → auxDef_1881
def auxDef_9876 : Prop := AuxStruct41 → AuxNs934 → submoduleDef_69 → auxDef_5557
def AuxNs1490 : Prop := AuxStruct41 → AuxNs934 → submoduleDef_69 → auxDef_11051
def auxDef_10456 : Prop := AuxNs115
def auxDef_3124 : Prop := AuxStruct41 → auxDef_1881 → auxDef_11051 → AuxNs115 → sumDef_125
def auxDef_9759 : Prop := AuxStruct41 → AuxNs934 → submoduleDef_69 → sumDef_97 → auxDef_1881 → AuxNs3403
def auxDef_3528 : Prop := AuxStruct41 → AuxNs934 → submoduleDef_69 → AuxNs3403 → auxDef_13281
def auxDef_8260 : Prop := AuxStruct41 → AuxNs934 → submoduleDef_69 → sumDef_97 → AuxNs3403 → AuxNs1114
def auxDef_9264 : Prop := AuxStruct41 → AuxNs934 → submoduleDef_69 → AuxNs1114 → auxDef_10070
def AuxNs3006 : Prop := AuxStruct41 → AuxNs60
def auxDef_11206 : Prop := AuxStruct41 → nnrealFinsetDef_4
def auxDef_14178 : Prop := AuxStruct41 → nnrealFinsetDef_4 → submoduleNnrealFinsetDef
def auxDef_13391 : Prop := AuxNs96
def auxDef_6162 : Prop := AuxStruct41 → auxDef_9140
def auxDef_1420 : Prop := AuxStruct41 → linIndepAlgHomDef
def auxDef_11544 : Prop := AuxStruct41 → linIndepAlgHomDef → AuxNs1192
def auxDef_13689 : Prop := AuxStruct41 → AuxNs934 → auxDef_11476
def auxDef_2669 : Prop := AuxStruct41 → auxDef_11476 → finsetDef_201
def auxDef_7726 : Prop := AuxStruct41 → linIndepAlgHomDef → auxDef_11476 → finsetDef_13
def AuxNs1179 : Prop := AuxStruct41 → auxDef_9140 → finsetDef_201 → finsetDef_13 → auxDef_8338
def auxDef_637 : Prop := AuxStruct41 → AuxNs144 → AuxNs60 → nnrealFinsetDef_4 → aux_sym_7859

end AuxNs36

structure AuxStruct222 : Prop where
  under : AuxNs36.AuxNs144
  rings : AuxNs36.AuxNs934
  centre : AuxNs36.AuxNs4442
  one : AuxNs36.submoduleDef_69
  deg : AuxNs36.sumDef_97
  mul : AuxNs36.auxDef_1881
  aux_sym_10060 : AuxNs36.auxDef_5557
  vertical : AuxNs36.auxDef_11051
  aux_sym_10388 : AuxNs36.sumDef_125
  aux_sym_1139 : AuxNs36.AuxNs3403
  aux_sym_2895 : AuxNs36.auxDef_13281
  aux_sym_5969 : AuxNs36.AuxNs1114
  aux_sym_7363 : AuxNs36.auxDef_10070
  aux_sym_4787 : AuxNs36.AuxNs60
  fld_1828 : AuxNs36.nnrealFinsetDef_4
  fld_2839 : AuxNs36.submoduleNnrealFinsetDef
  aux_sym_10485 : AuxNs36.AuxNs96
  aux_sym_4661 : AuxNs36.auxDef_9140
  fld_490 : AuxNs36.linIndepAlgHomDef
  aux_sym_1002 : AuxNs36.AuxNs1192
  fld_2653 : AuxNs36.auxDef_11476
  aux_sym_2993 : AuxNs36.finsetDef_201
  aux_sym_9529 : AuxNs36.finsetDef_13
  atlas : AuxNs36.auxDef_8338
  aux_sym_1626 : AuxNs36.aux_sym_7859

end aux_sym_5167.AuxNs6225
