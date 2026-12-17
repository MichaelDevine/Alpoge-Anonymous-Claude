import Proofs.IntermediateField.IntermediateFieldKaehlerMatrix
import Proofs.IntermediateField.IntermediateFieldValuationDerivation32

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

section aux_sym_8238

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}

structure aux_decl_536 (E : Ext Ω F ρ r) (N : AuxNs345 L t) (j : (Ω ≃ₐ[N.1] Ω) → AuxNs1877 Ω F F) : Prop where
  base : ∀ γ c, (j γ).τ c = γ c
  fixed : ∀ γ, E.AuxNs177 L t (j γ)
  one : ∀ f, (j 1).σ f = f
  cont : ∀ f, ∃ N' : AuxNs345 L t, ∀ γ γ', (∀ a ∈ N'.1, γ a = γ' a) → (j γ).σ f = (j γ').σ f

variable (L Ω) in
def AuxNs6603 {ι : Type} [Fintype ι] (s : ι → F) (p : F → Prop) : Prop :=
  ∃ Z : Finset (ι → L), 0 ∉ Z ∧ ∀ l : ι → L, (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) → p (∑ i, aux_sym_2745 Ω (l i) * s i)

variable (K : Type) [Field K] [Algebra Ω K] [Algebra F K] (t) (E : Ext Ω F ρ r) (d : Finset (AuxNs5020 Ω F ρ))

def aux_sym_10316 : AuxNs190 K := aux_sym_205 (algebraMap F K ∘ fun i : d => i.1.s)

def aux_sym_9065 : AuxNs190 K := (1 / 3 : ℚ) • (aux_sym_205 (algebraMap F K ∘ fun q : E.l => q.1) - (E.k : ℚ) • aux_sym_347 K t)

def aux_decl_230 : AuxNs190 K := aux_sym_10316 K d + aux_sym_9065 t K E - aux_sym_205 (algebraMap F K ∘ fun i : d => i.1.g.2)

variable (L) in
def AuxNs1384 (n : ℤ) (z : aux_sym_3292 L t → ℝ) (q : F) : Prop := ∀ b, ∃ μ, algHomDef_2 t E b.1 d μ ∧ sum_aux_3 E.X μ n q ≤ z b

end aux_sym_8238

def linearMapAlgHomDef_5 (p : ∀ (L Ω F K : Type) [Field L] [Field Ω] [Field F] [Field K] [Algebra L Ω] [Algebra Ω F] [Algebra Ω K]
    [Algebra F K] [AuxNs699 Ω F] (_ : Ω) (ρ r : ℕ), Ext Ω F ρ r → (AuxNs190 K →ₗ[ℚ] AuxNs190 K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra F K] [IsScalarTower Ω F K],
    AuxNs311 Ω (algebraMap F K E.X.x) → ∀ B, AlgHomFinsuppStruct L t (algebraMap F K E.X.x) B → p L Ω F K t ρ r E B

def AuxStruct10 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) (ξ : Fin r → F →ₗ[Ω] Ω) (d : Derivation ℤ Ω Ω)
  (a : Derivation ℤ F F), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) → AuxNs1031 d a →
  (∀ η ∈ C.X.R 2 0, (∀ i, ξ i η = 0) → aux_sym_1211 C.X a η = 0) →
    ∃ (ρ : ℕ) (E : Ext Ω F ρ r) (η : _), E.X = C.X ∧ E.Is L t η ξ ∧ ∀ v, E.Ξ *ᵥ v = 0 → E.κ ⬝ᵥ v = 0

def AuxNs101 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ =>
  AuxNs311 Ω (algebraMap F (AlgebraicClosure F) E.X.x) ∧ 0 < finrank Ω⟮E.X.x⟯ F ∧
  ∃ A A', DerivationAlgHomStruct L t (algebraMap F (AlgebraicClosure F) E.X.x) A A' ∧
    ∀ f, A (algebraMap F _ f) = algebraMap F _ (E.a f) ∧ A' (algebraMap F _ f) = algebraMap F _ (E.X.D f)

def AuxNs5574 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ N₀ : AuxNs345 L t,
  ∃ (N : AuxNs345 L t) (j : _), N₀.1 ≤ N.1 ∧ aux_decl_536 E N j

def AuxNs5317 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ j, E.AuxNs177 L t j → ∀ (b b' : aux_sym_3292 L t) n d,
  b.AuxNs3684 j.τ b' → (AuxNs781 L t E n b'.1 d → AuxNs781 L t E n b.1 (d.image (AuxNs5020.aux_sym_192 j))) ∧
    ∀ z y, matrixDetSubmoduleDef_4 E b'.1 d z y → matrixDetSubmoduleDef_4 E b.1 (d.image (AuxNs5020.aux_sym_192 j)) z y

def AuxNs6753 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ j, E.AuxNs177 L t j → ∀ (b b' : aux_sym_3292 L t) n d μ 𝒱 z,
  b.AuxNs3684 j.τ b' → AuxNs20 t E n b'.1 d μ 𝒱 z → ∃ μ' aux_sym_2726, AuxNs20 t E n b.1 (d.image (AuxNs5020.aux_sym_192 j)) μ' aux_sym_2726 z ∧
    ∀ (k : ℤ) q, q ≠ 0 → sum_aux_3 E.X μ' k (j.σ q) = sum_aux_3 E.X μ k q

def AuxNs407 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : aux_sym_3292 L t) n d d' y, aux_sym_8606 L t E n b.1 d y →
  d ⊆ d' → (∀ i ∈ d', i ∈ d ∨ AuxNs188 b.1 d i) → aux_sym_8606 L t E n b.1 d' y

def AuxStruct286 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : aux_sym_3292 L t) n d y (c : Ω), c ≠ 0 →
  aux_sym_8606 L t E n b.1 d y → aux_sym_8606 L t E n b.1 (d.image (AuxNs5020.aux_sym_10448 c)) y

def aux_sym_388 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ : aux_sym_3292 L t) n d d', AuxNs781 L t E n b₀.1 d →
  aux_sym_7570 E n d' → ∃ A : Finset Ω, ∀ (b : aux_sym_3292 L t) (c c' : Ω), c ≠ 0 → b.1 c' ≤ b.1 c → (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) →
    ∀ i ∈ d', AuxNs188 b.1 (d.image (AuxNs5020.aux_sym_10448 c)) (i.aux_sym_10448 c')

def AuxNs2968 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ n d, aux_sym_7570 E n d → AuxNs1717 fun b : aux_sym_3292 L t =>
  aux_decl_65 b.1 d = {v | ∀ j, b.1 (v j) ≤ 1} ∧ matrixDetSubmoduleDef_4 E b.1 d 0 0 ∧ (∀ v ∈ aux_decl_65 b.1 d, b.1 (E.κ ⬝ᵥ v * t) ≤ 1) ∧
  AuxNs20 t E n b.1 d 0 ∅ 0 ∧ ∀ V, AuxNs1608 b.1 V → aux_sym_6786 d V ≠ 0 ∧ aux_sym_178 d V ≠ 0 ∧
    aux_sym_178 d V ^ 3 * aux_sym_8248 t E V = aux_sym_6786 d V ^ 3 * E.l.sup V.valuation

def AuxNs5089 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ : aux_sym_3292 L t) n d, AuxNs781 L t E n b₀.1 d →
  AuxNs1717 fun b : aux_sym_3292 L t => AuxNs781 L t E n b.1 d

def AuxNs1830 : Prop := auxDef_1818 fun L Ω _ _ _ t => ∀ (I : Type) (N : AuxNs345 L t) (aux_sym_10448 : Ω → I → I)
  (mv : (Ω ≃ₐ[N.1] Ω) → I → I) (p : aux_sym_3292 L t → Finset I → Prop) (dom : aux_sym_3292 L t → Finset I → I → Prop),
  (∀ i, ∃ N' : AuxNs345 L t, ∀ γ γ', (∀ a ∈ N'.1, γ a = γ' a) → mv γ i = mv γ' i) →
  (∀ (γ : Ω ≃ₐ[N.1] Ω) b b' d, b.AuxNs3684 γ b' → p b' d → p b (d.image (mv γ))) → (∀ b, ∃ d, p b d) →
  (∀ b d, p b d → AuxNs1717 fun b' => p b' d) → (∀ b d d', p b d → d ⊆ d' → (∀ i ∈ d', i ∈ d ∨ dom b d i) → p b d') →
  (∀ b d c, c ≠ 0 → p b d → p b (d.image (aux_sym_10448 c))) →
  (∀ b₀ b₁ d d', p b₀ d → p b₁ d' → ∃ A : Finset Ω, ∀ b c c', c ≠ 0 → b.1 c' ≤ b.1 c →
    (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) → ∀ i ∈ d', dom b (d.image (aux_sym_10448 c)) (aux_sym_10448 c' i)) → ∃ d, ∀ b, p b d

def AuxNs6799 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ =>
  (∀ b : aux_sym_3292 L t, ∃ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S), AuxStruct266 E.X b.1 M ∅) ∧ AuxNs1717 fun b : aux_sym_3292 L t =>
    ∃ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S), AuxStruct266 E.X b.1 M ∅ ∧ S.aux_decl_114 = ∅ ∧ aux_sym_4185 E.X b.1 M ∅ ξ ≤ 0

def auxDef_122 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (φ : aux_sym_3292 L t → ℝ) (ε : ℝ), AuxNs46 φ →
  (∀ b, AuxNs5434 L E.X b.1 ξ (φ b)) → 0 < ε → ∃ (y : aux_sym_3292 L t → ℝ) (n : ℕ), AuxNs46 y ∧ aux_sym_181 y ≤ aux_sym_181 φ + ε ∧
    ∀ b, ∃ d, aux_sym_8606 L t E n b.1 d (y b)

def auxDef_12271 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (y : aux_sym_3292 L t → ℝ) n, AuxNs46 y →
  (∀ b, ∃ d, aux_sym_8606 L t E n b.1 d (y b)) → ∃ d, ∀ b, aux_sym_8606 L t E n b.1 d (y b)

def AuxNs1254 : Prop := ∀ (L Ω F : Type) [Field L] [Infinite L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (ι : Type)
  [Fintype ι] (s : ι → F), (∀ p, AuxNs6603 L Ω s p → ∃ l : ι → L, p (∑ i, aux_sym_2745 Ω (l i) * s i)) ∧ (s ≠ 0 →
    ∀ 𝒱 : Finset (ValuationSubring F), (∀ V ∈ 𝒱, Over L Ω V) →
      AuxNs6603 L Ω s fun q => q ≠ 0 ∧ ∀ V ∈ 𝒱, V.valuation q = Finset.univ.sup fun i => V.valuation (s i))

def AuxNs1722 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ =>
  ((fun q : E.l => q.1) ≠ 0 ∧ aux_sym_6598 Ω (fun q : E.l => q.1) = (3 : ℤ) • E.X.K) ∧ ∀ n d, aux_sym_7570 E n d →
    ((fun i : d => i.1.s) ≠ 0 ∧ aux_sym_6598 Ω (fun i : d => i.1.s) = (n : ℤ) • E.X.K) ∧
    ((fun i : d => i.1.g.2) ≠ 0 ∧ aux_sym_6598 Ω (fun i : d => i.1.g.2) = (n + 1 : ℤ) • E.X.K) ∧
    ∀ i ∈ d, i.s ∈ E.X.R n 0 ∧ i.g.2 ∈ E.X.R (n + 1) 0

def AuxNs5070 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (y z : aux_sym_3292 L t → ℝ) (n : ℕ) d, AuxNs46 z →
  (∀ b, aux_sym_8606 L t E n b.1 d (y b)) → (∀ b z', matrixDetSubmoduleDef_4 E b.1 d z' (y b) → z' ≤ z b) →
    AuxNs6603 L Ω (fun i : d => i.1.g.2) (AuxNs1384 L t E d (n + 1) z) ∧ AuxNs6603 L Ω (fun i : d => i.1.s) (AuxNs1384 L t E d n 0) ∧
      AuxNs6603 L Ω (fun q : E.l => q.1) (AuxNs1384 L t E d 3 0)

def AuxNs4035 : Prop := auxDef_1259 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ n d, aux_sym_7570 E n d → ∀ y : aux_sym_9762 Ω F,
  ∃ ψ : aux_sym_3292 L t → ℝ, AuxNs46 ψ ∧ 3 * aux_sym_181 ψ = 3 * aux_decl_372 L (fun i : d => i.1.s) t y + aux_decl_372 L (fun q : E.l => q.1) t y -
    E.k - 3 * aux_decl_372 L (fun i : d => i.1.g.2) t y ∧ ∀ b μ, algHomDef_2 t E b.1 d μ → ψ b ≤ μ y

def finrankAlgHomDef_7 : Prop := linearMapAlgHomDef_5 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ n d, aux_sym_7570 E n d → ∀ (ι : Type) [Fintype ι]
  (s : ι → F) (k : ℤ) (z : aux_sym_3292 L t → ℝ), s ≠ 0 → aux_sym_6598 Ω s = k • E.X.K → AuxNs46 z → AuxNs6603 L Ω s (AuxNs1384 L t E d k z) →
    finrank Ω⟮E.X.x⟯ F * B (aux_decl_230 t K E d) (aux_sym_205 (algebraMap F K ∘ s)) ≤ aux_sym_181 z

def AuxNs5285 : Prop := linearMapAlgHomDef_5 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => linearMapDef_14 L Ω B (aux_sym_9065 t K E) ∧
  B (aux_sym_347 K t) (aux_sym_347 K t) = 0 ∧ finrank Ω⟮E.X.x⟯ F * B (aux_sym_347 K t) (aux_sym_9065 t K E) = 2 * aux_sym_2928 Ω F - 2

def AuxNs3114 : Prop := linearMapAlgHomDef_5 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ C : AuxNs409 L F t, C.X = E.X →
  C.aux_sym_5702 ≤ finrank Ω⟮E.X.x⟯ F * B (aux_sym_9065 t K E) (aux_sym_9065 t K E)

def AuxNs289 : Prop := linearMapAlgHomDef_5 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ (A A' : Derivation ℤ K K) n d
  (ν : aux_sym_3292 L t → (Fin ρ → Ω) → ℝ≥0),
  (∀ f, A (algebraMap F K f) = algebraMap F K (E.a f) ∧ A' (algebraMap F K f) = algebraMap F K (E.X.D f)) →
  (∀ b : aux_sym_3292 L t, AuxNs781 L t E n b.1 d) → AuxNs1126 ν (⊤ : Submodule Ω (Fin ρ → Ω)) →
  (∀ b v, ν b v ≤ 1 ↔ v ∈ aux_decl_65 b.1 d) →
    aux_sym_7037 L Ω (aux_decl_230 t K E d) ∧ ∃ G, AuxStruct242 A A' E.κ ν (aux_sym_4847 d) G (aux_sym_10316 K d) (aux_sym_9065 t K E) (aux_decl_230 t K E d)

def auxDef_8210 : Prop := linearMapAlgHomDef_5 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ n d (z : aux_sym_3292 L t → ℝ) (k : ℕ), aux_sym_7570 E n d →
  AuxNs46 z → aux_sym_7037 L Ω (aux_decl_230 t K E d) → AuxNs6603 L Ω (fun i : d => i.1.g.2) (AuxNs1384 L t E d (n + 1) z) →
  AuxNs6603 L Ω (fun i : d => i.1.s) (AuxNs1384 L t E d n 0) → AuxNs6603 L Ω (fun q : E.l => q.1) (AuxNs1384 L t E d 3 0) →
    AuxNs2514 L t B (aux_sym_10316 K d + (k : ℚ) • aux_sym_347 K t) (aux_sym_9065 t K E) (aux_decl_230 t K E d) (aux_sym_181 z / finrank Ω⟮E.X.x⟯ F)

def auxDef_10459 : Prop := AuxStruct41 → AuxStruct222 → AuxStruct10
def auxDef_6484 : Prop := AuxStruct41 → AuxNs101
def auxDef_6621 : Prop := AuxStruct41 → AuxNs5574
def auxDef_7440 : Prop := AuxStruct41 → AuxNs5317
def auxDef_8864 : Prop := AuxStruct41 → AuxNs6753
def auxDef_2817 : Prop := AuxStruct41 → AuxNs407
def auxDef_3791 : Prop := AuxStruct41 → AuxStruct286
def auxDef_13717 : Prop := AuxStruct41 → AuxStruct222 → AuxNs1722 → aux_sym_388
def auxDef_12994 : Prop := AuxStruct41 → AuxStruct222 → AuxNs1722 → AuxNs2968
def auxDef_9548 : Prop := AuxStruct41 → AuxStruct222 → AuxNs1722 → AuxNs2968 → AuxNs5089
def auxDef_2728 : Prop := AuxStruct41 → AuxNs1830
def auxDef_10908 : Prop := AuxStruct41 → AuxStruct222 → AuxNs6799
def AuxNs4951 : Prop := AuxStruct41 → AuxNs3 → auxDef_2936 → AuxNs5574 → AuxNs5317 → AuxNs6753 → AuxNs6799 → auxDef_122
def auxDef_3858 : Prop := AuxStruct41 → AuxNs5574 → AuxNs5317 → AuxNs6753 → AuxNs407 → AuxStruct286 → aux_sym_388 → AuxNs2968 → AuxNs5089 → AuxNs1830 →
  auxDef_12271
def auxDef_5022 : Prop := AuxNs1254
def auxDef_2779 : Prop := AuxStruct41 → AuxNs1722
def auxDef_12627 : Prop := AuxStruct41 → AuxNs5574 → AuxNs6753 → AuxNs2968 → AuxNs1254 → AuxNs1722 → AuxNs5070
def auxDef_3959 : Prop := AuxStruct41 → AuxStruct222 → AuxNs1722 → AuxNs4035
def auxDef_1847 : Prop := AuxStruct41 → AuxNs1254 → AuxNs1722 → AuxNs4035 → finrankAlgHomDef_7
def auxDef_2445 : Prop := AuxStruct41 → AuxStruct222 → AuxNs1722 → AuxNs5285
def auxDef_13064 : Prop := AuxStruct41 → AuxStruct222 → AuxNs2266 → AuxNs6799 → AuxNs1722 → AuxNs5285 → AuxNs3114
def auxDef_9046 : Prop := AuxStruct41 → AuxStruct222 → auxDef_10629 → AuxNs1722 → AuxNs2968 → AuxNs289
def auxDef_7854 : Prop := AuxStruct41 → AuxNs101 → AuxNs1722 → finrankAlgHomDef_7 → AuxNs5285 → AuxNs3114 → auxDef_8210

end aux_sym_5167.AuxNs6225.AuxNs18
