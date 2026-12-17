import Proofs.Galois.GaloisIntermediateFieldValuationDefs
import Proofs.Galois.GaloisIntermediateFieldDerivation3

noncomputable section

namespace aux_sym_5167.AuxNs6291

open IntermediateField Module
open scoped NNReal

def valuationSubmoduleNnrealDef_2 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν : V → ℝ≥0) (W W' : Submodule Ω V), AuxNs420 b ν W → W' ≤ W → ∃ (r s : ℕ) (e : Fin r → V) (e' : Fin s → V),
    Submodule.span Ω (Set.range e) = W' ∧ Submodule.span Ω (Set.range (Fin.append e e')) = W ∧
      AuxNs3290 b ν (Fin.append e e')

def valuationMatrixDetDef_4 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν : V → ℝ≥0) (r : ℕ) (e : Fin r → V) (g : Matrix (Fin r) (Fin r) Ω), AuxNs3290 b ν e →
    aux_sym_10069 Ω ν (fun i => ∑ j, g i j • e j) = b g.det

def valuationSubmoduleNnrealDef_8 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W : Submodule Ω V), AuxNs420 b ν W → AuxNs420 b ν' W → ∃ (r : ℕ) (e : Fin r → V) (c : Fin r → Ω),
    Submodule.span Ω (Set.range e) = W ∧ AuxNs3290 b ν e ∧ AuxNs3290 b ν' (fun i => c i • e i) ∧
      drop ν ν' W = ∑ i, aux_sym_6360 (b (c i))

def valuationSubmoduleNnrealDef_4 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W : Submodule Ω V), AuxNs420 b ν W → AuxNs420 b ν' W → AuxNs420 b (ν ⊔ ν') W

def valuationSubmoduleLinearMapDef : Prop := ∀ (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V']
  [Module Ω V'] (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V),
    AuxNs420 b ν W → AuxNs420 b (aux_decl_310 ν f W) (W.map f) ∧ ∀ y ∈ W.map f, ∃ v ∈ W, f v = y ∧ ν v = aux_decl_310 ν f W y

def valuationFinrankSubmoduleDef : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W W' : Submodule Ω V) (c : ℝ≥0), AuxNs420 b ν W → AuxNs420 b ν' W → W' ≤ W → 0 < c →
    (∀ v ∈ W, c * ν' v ≤ ν v) → drop ν ν' W - (finrank Ω W - finrank Ω W' : ℝ) * aux_sym_6360 c ≤ drop ν ν' W'

def valuationMatrixDetDef_2 : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W : Submodule Ω V) (s : ℕ) (l : Fin s → V →ₗ[Ω] Ω) (c : Fin s → ℝ≥0) (σ : Fin s → V),
    AuxNs420 b ν W → AuxNs420 b ν' W → (∀ v ∈ W, ν v ≤ ν' v) → (∀ j, 0 < c j ∧ ∀ v ∈ W, b (l j v) ≤ c j * ν' v) →
    (∀ i, σ i ∈ W ∧ ν (σ i) ≤ 1) → (Matrix.of fun i j => l j (σ i)).det ≠ 0 →
      ∑ j, aux_sym_6360 (c j) - aux_sym_6360 (b (Matrix.of fun i j => l j (σ i)).det) ≤ drop ν ν' W

def auxDef_12678 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (N : AuxNs345 L t) (P : aux_sym_9762 L N.1), ∃ b : aux_sym_3292 L t, ∀ a : N.1, b.1 a ≤ 1 ↔ a ∈ P.R

def auxDef_4526 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (N : AuxNs345 L t)
    (π : aux_sym_3292 L t → aux_sym_9762 L N.1) : Prop :=
  Function.Surjective π ∧ (∀ b b', π b = π b' ↔ aux_sym_3292.aux_sym_7859 N b b') ∧
    ∀ b (a : N.1), aux_sym_6360 (b.1 a) = (π b).aux_sym_61 a * b.aux_sym_303 N

def auxDef_13425 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ N : AuxNs345 L t, AuxNs699 L N.1 ∧ ∃ π : aux_sym_3292 L t → aux_sym_9762 L N.1, auxDef_4526 N π

def finrankSumDef_5 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (N : AuxNs345 L t) (π : aux_sym_3292 L t → aux_sym_9762 L N.1), auxDef_4526 N π → ∀ ψ : aux_sym_9762 L N.1 →₀ ℝ,
    AuxNs46 (fun b => ψ (π b) * b.aux_sym_303 N) ∧
      aux_sym_181 (fun b => ψ (π b) * b.aux_sym_303 N) = ψ.sum (fun _ x => x) / finrank L⟮t⟯ N.1

def auxDef_13216 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (N : AuxNs345 L t) (π : aux_sym_3292 L t → aux_sym_9762 L N.1), auxDef_4526 N π → ∀ X : Frame L N.1, (X.x : Ω) = t →
    ∀ b, X.K (π b) * b.aux_sym_303 N = 1 - b.aux_sym_303 N + 2 * min 0 (aux_sym_6360 (b.1 t))

def auxDef_13211 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  AuxNs5836 (aux_sym_181 (L := L) (t := t))

def auxDef_9244 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (f : ℝ → ℝ → ℝ) (φ ψ : aux_sym_3292 L t → ℝ), f 0 0 = 0 → AuxNs46 φ → AuxNs46 ψ → AuxNs46 fun b => f (φ b) (ψ b)

def auxDef_1207 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ p q : aux_sym_3292 L t → Prop, AuxNs1717 p → AuxNs1717 q → AuxNs1717 fun b => p b ∧ q b

def auxDef_1342 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (N : AuxNs345 L t) (b : aux_sym_3292 L t), AuxNs1717 fun b' => ¬aux_sym_3292.aux_sym_7859 N b b'

def finsetDef_446 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (N : AuxNs345 L t) (p : aux_sym_3292 L t → Prop), AuxNs1717 p →
    ∃ s : Finset (aux_sym_3292 L t), ∀ b, p b ∨ ∃ b' ∈ s, aux_sym_3292.aux_sym_7859 N b b'

def auxDef_11907 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ a : Ω, a ≠ 0 → AuxNs46 (fun b : aux_sym_3292 L t => aux_sym_6360 (b.1 a)) ∧ aux_sym_181 (fun b : aux_sym_3292 L t => aux_sym_6360 (b.1 a)) = 0

def algHomDef_199 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (b : aux_sym_3292 L t), ∃ b', b.AuxNs3684 γ b'

def algHomDef_271 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (N : AuxNs345 L t) (b b' : aux_sym_3292 L t), aux_sym_3292.aux_sym_7859 N b b' → ∃ γ : Ω ≃ₐ[N.1] Ω, b.AuxNs3684 γ b'

def algHomDef_41 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (φ ψ : aux_sym_3292 L t → ℝ), AuxNs46 φ → (∀ b b', b.AuxNs3684 γ b' → ψ b = φ b') →
    AuxNs46 ψ ∧ aux_sym_181 ψ = aux_sym_181 φ

def algHomDef_246 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (b : aux_sym_3292 L t) (a : Ω), b.1 a ≤ 1 → ∃ c : L, b.1 (a - algebraMap L Ω c) < 1

def auxDef_13804 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (N : AuxNs345 L t) (b : aux_sym_3292 L t), 0 < b.aux_sym_303 N ∧ (∃ w ∈ N.1, aux_sym_6360 (b.1 w) = b.aux_sym_303 N) ∧
    ∀ a ∈ N.1, ∃ n : ℤ, aux_sym_6360 (b.1 a) = n * b.aux_sym_303 N

def galoisFinsetDef : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (N : AuxNs345 L t) (s : Finset Ω), ∃ N' : AuxNs345 L t, N.1 ≤ N'.1 ∧ (∀ a ∈ s, a ∈ N'.1) ∧
    IsGalois L⟮t⟯ N'.1

def algHomNnrealDef_7 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (N N' : AuxNs345 L t) (b : aux_sym_3292 L t) (w : Ω), w ∈ N.1 → aux_sym_6360 (b.1 w) = b.aux_sym_303 N →
    ∃ (e : ℕ) (u : Ω) (ζ : L) (γ : Ω ≃ₐ[N.1] Ω), 0 < e ∧ u ^ e = w ∧ IsPrimitiveRoot ζ e ∧ b.AuxNs3684 γ b ∧
      γ u = algebraMap L Ω ζ * u ∧ (∀ a ∈ N'.1, (γ ^ e) a = a) ∧
      (∀ a ∈ N'.1, ∃ n : ℤ, aux_sym_6360 (b.1 a) = n * aux_sym_6360 (b.1 u)) ∧
      (∀ γ' : Ω ≃ₐ[N.1] Ω, b.AuxNs3684 γ' b → ∃ j : ℕ, ∀ a ∈ N'.1, γ' a = (γ ^ j) a) ∧
      ∀ a ∈ N'.1, γ a = a → ∀ s : ℝ≥0, 0 < s → ∃ a' ∈ N.1, b.1 (a - a') < s

def submoduleNnrealDef_10 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : aux_sym_3292 L t → V → ℝ≥0) (W W' : Submodule Ω V), AuxNs1126 ν W → W' ≤ W → AuxNs1126 ν W'

def linIndepNnrealDef : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : aux_sym_3292 L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V), AuxNs1126 ν (.span Ω (Set.range e)) →
    LinearIndependent Ω e → AuxNs46 (fun b => aux_sym_6360 (aux_sym_10069 Ω (ν b) e)) ∧
      aux_sym_2348 ν (.span Ω (Set.range e)) = aux_sym_181 (fun b => aux_sym_6360 (aux_sym_10069 Ω (ν b) e)) ∧ (∃ N, aux_sym_309 N ν e) ∧
        AuxNs1717 fun b => AuxNs3290 b.1 (ν b) e

def submoduleNnrealDef_4 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : aux_sym_3292 L t → V → ℝ≥0) (W : Submodule Ω V) (v : V), AuxNs1126 ν W → v ∈ W → v ≠ 0 →
    AuxNs46 (fun b => aux_sym_6360 (ν b v)) ∧ aux_sym_2348 ν (Ω ∙ v) = aux_sym_6081 ν v

def submoduleNnrealDef_7 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν ν' : aux_sym_3292 L t → V → ℝ≥0) (W : Submodule Ω V), AuxNs1126 ν W → AuxNs1126 ν' W →
    AuxNs46 (fun b => drop (ν b) (ν' b) W) ∧ aux_sym_2348 ν W - aux_sym_2348 ν' W = aux_sym_181 fun b => drop (ν b) (ν' b) W

def submoduleLinearMapNnrealDef_2 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : aux_sym_3292 L t → V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V), AuxNs1126 ν W →
    AuxNs1126 (fun b => aux_decl_310 (ν b) f W) (W.map f) ∧
      aux_sym_2348 (fun b => aux_decl_310 (ν b) f W) (W.map f) = aux_sym_2348 ν W - aux_sym_2348 ν (W ⊓ LinearMap.ker f)

def finrankSubmoduleLinearMapDef_6 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : aux_sym_3292 L t → V → ℝ≥0) (ν' : aux_sym_3292 L t → V' → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V)
    (φ : aux_sym_3292 L t → ℝ≥0), AuxNs1126 ν W → AuxNs1126 ν' (W.map f) → (∀ b, 0 < φ b) → AuxNs46 (fun b => aux_sym_6360 (φ b)) →
    (∀ b, ∀ v ∈ W, ν' b (f v) ≤ φ b * ν b v) →
      aux_sym_2348 ν W - aux_sym_2348 ν (W ⊓ LinearMap.ker f) + finrank Ω (W.map f) * aux_sym_181 (fun b => aux_sym_6360 (φ b)) ≤
        aux_sym_2348 ν' (W.map f)

def submoduleNnrealDef_6 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : aux_sym_3292 L t → V → ℝ≥0) (A B : Submodule Ω V), AuxNs1126 ν (A ⊔ B) →
    aux_sym_2348 ν A + aux_sym_2348 ν B ≤ aux_sym_2348 ν (A ⊔ B) + aux_sym_2348 ν (A ⊓ B)

def submoduleNnrealProdDef : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : aux_sym_3292 L t → V → ℝ≥0) (ν' : aux_sym_3292 L t → V' → ℝ≥0) (W : Submodule Ω V) (W' : Submodule Ω V'),
    AuxNs1126 ν W → AuxNs1126 ν' W' →
    AuxNs1126 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') ∧
      aux_sym_2348 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') = aux_sym_2348 ν W + aux_sym_2348 ν' W'

def finrankSubmoduleNnrealDef_2 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : aux_sym_3292 L t → V → ℝ≥0) (W : Submodule Ω V) (ε : ℝ), AuxNs1126 ν W → W ≠ ⊥ → 0 < ε →
    ∃ v ∈ W, v ≠ 0 ∧ aux_sym_2348 ν W / finrank Ω W - ε ≤ aux_sym_6081 ν v

def submoduleNnrealDef_3 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : aux_sym_3292 L t → V → ℝ≥0) (W : Submodule Ω V), AuxNs1126 ν W → ∃ a, finrankSubmoduleNnrealDef_4 ν W a

def submoduleLinearMapNnrealDef : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : aux_sym_3292 L t → V → ℝ≥0) (ν' : aux_sym_3292 L t → V' → ℝ≥0) (h_step_47281 : aux_sym_3292 L t → V'' → ℝ≥0)
    (f : V →ₗ[Ω] V' →ₗ[Ω] V'') (W : Submodule Ω V) (W' : Submodule Ω V') (a a' : ℝ), AuxNs1126 ν W → AuxNs1126 ν' W' →
    AuxNs1126 h_step_47281 (Submodule.map₂ f W W') →
    (∀ b, ∀ v ∈ W, ∀ v' ∈ W', h_step_47281 b (f v v') ≤ ν b v * ν' b v') → finrankSubmoduleNnrealDef_4 ν W a → finrankSubmoduleNnrealDef_4 ν' W' a' →
      finrankSubmoduleNnrealDef_4 h_step_47281 (Submodule.map₂ f W W') (a + a')

def matrixLinIndepNnrealDef : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (N : AuxNs345 L t) (ν : aux_sym_3292 L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V) (b : aux_sym_3292 L t),
    LinearIndependent Ω e → aux_sym_309 N ν e → AuxNs420 b.1 (ν b) (.span Ω (Set.range e)) →
      ∃ (g : Matrix (Fin r) (Fin r) Ω) (c : Fin r → Ω), (∀ i j, g i j ∈ N.1) ∧
        AuxNs3290 b.1 (ν b) fun i => c i • ∑ j, g i j • e j

def finrankLinIndepNnrealDef : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (N : AuxNs345 L t) (ν : aux_sym_3292 L t → V → ℝ≥0) (r s : ℕ) (e : Fin r → V) (g : Fin s → Fin r → Ω),
    LinearIndependent Ω e → aux_sym_309 N ν e → AuxNs1126 ν (.span Ω (Set.range e)) → (∀ i j, g i j ∈ N.1) →
    LinearIndependent L g → (∀ b i, ν b (∑ j, g i j • e j) ≤ 1) → (∀ b j, ν b (e j) ≤ 1) →
      (s : ℝ) ≤ r + finrank L⟮t⟯ N.1 * aux_sym_2348 ν (.span Ω (Set.range e))

def auxDef_9227 {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω} {r : ℕ}
    (N : AuxNs345 L t) (ν : aux_sym_3292 L t → V → ℝ≥0) (e : Fin r → V) : Prop :=
  aux_sym_309 N ν e ∧ ∀ b : aux_sym_3292 L t, ∃ g : Matrix (Fin r) (Fin r) Ω, (∀ i j, g i j ∈ N.1) ∧
    AuxNs3290 b.1 (ν b) fun i => ∑ j, g i j • e j

def linIndepNnrealDef_2 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (N : AuxNs345 L t) (ν : aux_sym_3292 L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V), LinearIndependent Ω e →
    aux_sym_309 N ν e → AuxNs1126 ν (.span Ω (Set.range e)) → ∃ N' : AuxNs345 L t, N.1 ≤ N'.1 ∧ auxDef_9227 N' ν e

def submoduleLinIndepNnrealDef : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ N : AuxNs345 L t, ∃ h : ℝ, ∀ (V : Type) [AddCommGroup V] [Module Ω V] (ν : aux_sym_3292 L t → V → ℝ≥0) (r : ℕ)
    (e : Fin r → V), 0 < r → LinearIndependent Ω e → auxDef_9227 N ν e → AuxNs1126 ν (.span Ω (Set.range e)) →
      ∃ v ∈ Submodule.span Ω (Set.range e), v ≠ 0 ∧ aux_sym_2348 ν (.span Ω (Set.range e)) / r - h ≤ aux_sym_6081 ν v

def finrankSubmoduleNnrealDef_3 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : aux_sym_3292 L t → V → ℝ≥0) (W : Submodule Ω V) (ε : ℝ), AuxNs1126 ν W → finrank Ω W = 2 → 0 < ε →
    ∃ v ∈ W, v ≠ 0 ∧ aux_sym_2348 ν W / 2 - ε ≤ aux_sym_6081 ν v


def valuationNnrealDef_6 : Prop := ∀ (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  (b : Valuation Ω ℝ≥0), aux_decl_590 Ω V V' b

def auxDef_5672 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t → GaloisFinrankAlgHomStruct L t

def AuxNs6850 : Prop := valuationSubmoduleNnrealDef_2

def auxDef_13201 : Prop := valuationMatrixDetDef_4

def auxDef_12577 : Prop := valuationSubmoduleNnrealDef_2 → valuationMatrixDetDef_4 → valuationSubmoduleNnrealDef_8

def auxDef_1257 : Prop := valuationSubmoduleNnrealDef_8 → valuationSubmoduleNnrealDef_4

def auxDef_12176 : Prop := valuationSubmoduleNnrealDef_2 → valuationSubmoduleLinearMapDef

def auxDef_949 : Prop := valuationSubmoduleNnrealDef_2 → valuationMatrixDetDef_4 → valuationSubmoduleNnrealDef_8 → valuationSubmoduleLinearMapDef → valuationFinrankSubmoduleDef

def auxDef_4705 : Prop := valuationMatrixDetDef_4 → valuationSubmoduleNnrealDef_8 → valuationMatrixDetDef_2

def auxDef_9135 : Prop := galoisFinsetDef

def auxDef_1156 : Prop := algHomDef_199

def auxDef_9046 : Prop := AuxNs2638 → galoisFinsetDef → auxDef_12678

def auxDef_2344 : Prop := AuxNs2638 → auxDef_12678 → auxDef_13425

def auxDef_7892 : Prop := AuxNs2638 → auxDef_13425 → auxDef_13804

def auxDef_4096 : Prop := AuxNs2638 → auxDef_13425 → algHomDef_246

def auxDef_8110 : Prop := AuxNs2638 → galoisFinsetDef → auxDef_13425 → algHomDef_271

def auxDef_9680 : Prop := AuxNs2638 → galoisFinsetDef → auxDef_13425 → auxDef_13804 → auxDef_1207

def auxDef_14193 : Prop := galoisFinsetDef → auxDef_1207 → auxDef_9244

def auxDef_13394 : Prop := AuxNs2638 → auxDef_13425 → auxDef_13804 → auxDef_1342

def auxDef_11914 : Prop := AuxNs2638 → galoisFinsetDef → auxDef_13425 → finsetDef_446

def auxDef_1713 : Prop := AuxNs2638 → galoisFinsetDef → auxDef_13425 → auxDef_13804 → finsetDef_446 → auxDef_1342 → auxDef_13211

def AuxNs4075 : Prop := AuxNs2638 → auxDef_13425 → auxDef_13804 → auxDef_1342 → auxDef_13211 → finrankSumDef_5

def AuxNs4619 : Prop := AuxNs2638 → auxDef_13425 → auxDef_13804 → auxDef_13216

def auxDef_12551 : Prop := AuxNs2638 → galoisFinsetDef → auxDef_13425 → auxDef_13804 → auxDef_13211 → finrankSumDef_5 → auxDef_11907

def auxDef_3166 : Prop := AuxNs2638 → galoisFinsetDef → auxDef_13425 → auxDef_13804 → algHomDef_199 → algHomDef_271 → finsetDef_446 → auxDef_13211 → finrankSumDef_5 → algHomDef_41

def auxDef_317 : Prop := AuxNs2638 → galoisFinsetDef → auxDef_13425 → auxDef_13804 → algHomDef_271 → algHomNnrealDef_7

def auxDef_2635 : Prop := valuationNnrealDef_6 → auxDef_5672 → submoduleNnrealDef_10

def auxDef_6209 : Prop := valuationNnrealDef_6 → auxDef_5672 → submoduleNnrealDef_10 → linIndepNnrealDef

def auxDef_11138 : Prop := valuationNnrealDef_6 → auxDef_5672 → submoduleNnrealDef_10 → linIndepNnrealDef → submoduleNnrealDef_4

def auxDef_4057 : Prop := valuationNnrealDef_6 → auxDef_5672 → linIndepNnrealDef → submoduleNnrealDef_7

def auxDef_3753 : Prop := valuationNnrealDef_6 → auxDef_5672 → linIndepNnrealDef → submoduleNnrealProdDef

def auxDef_11481 : Prop := valuationNnrealDef_6 → auxDef_5672 → submoduleNnrealDef_10 → linIndepNnrealDef → submoduleNnrealDef_7 → submoduleLinearMapNnrealDef_2

def auxDef_599 : Prop := valuationNnrealDef_6 → auxDef_5672 → submoduleNnrealDef_10 → linIndepNnrealDef → submoduleLinearMapNnrealDef_2 → finrankSubmoduleLinearMapDef_6

def auxDef_1970 : Prop := valuationNnrealDef_6 → auxDef_5672 → submoduleNnrealDef_10 → linIndepNnrealDef → submoduleNnrealProdDef → submoduleLinearMapNnrealDef_2 → finrankSubmoduleLinearMapDef_6 → submoduleNnrealDef_6

def auxDef_13105 : Prop := valuationNnrealDef_6 → auxDef_5672 → submoduleNnrealDef_10 → linIndepNnrealDef → submoduleNnrealDef_4 → submoduleNnrealDef_3

def auxDef_9146 : Prop := valuationNnrealDef_6 → auxDef_5672 → matrixLinIndepNnrealDef

def auxDef_9122 : Prop := valuationNnrealDef_6 → auxDef_5672 → AuxNs2638 → submoduleNnrealDef_10 → linIndepNnrealDef → matrixLinIndepNnrealDef → finrankLinIndepNnrealDef

def auxDef_11093 : Prop := valuationNnrealDef_6 → auxDef_5672 → submoduleNnrealDef_10 → linIndepNnrealDef → matrixLinIndepNnrealDef → linIndepNnrealDef_2

def auxDef_740 : Prop := valuationNnrealDef_6 → auxDef_5672 → AuxNs2638 → submoduleNnrealDef_10 → linIndepNnrealDef → submoduleNnrealDef_4 → submoduleLinIndepNnrealDef

def auxDef_7121 : Prop := valuationNnrealDef_6 → auxDef_5672 → AuxNs2638 → submoduleNnrealDef_10 → linIndepNnrealDef → submoduleNnrealDef_4 → linIndepNnrealDef_2 → submoduleLinIndepNnrealDef → finrankSubmoduleNnrealDef_3

def auxDef_13277 : Prop := valuationNnrealDef_6 → auxDef_5672 → submoduleNnrealDef_10 → linIndepNnrealDef → submoduleNnrealDef_4 → submoduleLinearMapNnrealDef_2 → submoduleNnrealDef_3 → submoduleNnrealDef_6 → finrankSubmoduleNnrealDef_3 → finrankSubmoduleNnrealDef_2

def auxDef_3579 : Prop := valuationNnrealDef_6 → auxDef_5672 → submoduleNnrealDef_10 → linIndepNnrealDef → submoduleNnrealDef_4 → submoduleLinearMapNnrealDef_2 → finrankSubmoduleLinearMapDef_6 → submoduleNnrealDef_3 → finrankSubmoduleNnrealDef_2 → submoduleLinearMapNnrealDef

structure SumStruct5 : Prop where
  sub : AuxNs6850
  fld_1397 : auxDef_13201
  common : auxDef_12577
  inter : auxDef_1257
  fld_1721 : auxDef_12176
  fld_564 : auxDef_949
  fld_1110 : auxDef_4705
  level : auxDef_9135
  move : auxDef_1156
  extend : auxDef_9046
  restr : auxDef_2344
  aux_sym_4795 : auxDef_7892
  residue : auxDef_4096
  conj : auxDef_8110
  both : auxDef_9680
  map₂ : auxDef_14193
  off : auxDef_13394
  finite : auxDef_11914
  fld_1035 : auxDef_1713
  sum : AuxNs4075
  frame : AuxNs4619
  product : auxDef_12551
  inv : auxDef_3166
  aux_sym_939 : auxDef_317
  fld_94 : auxDef_2635
  fld_1538 : auxDef_6209
  fld_274 : auxDef_11138
  fld_1572 : auxDef_4057
  dProd : auxDef_3753
  fld_857 : auxDef_11481
  fld_2993 : auxDef_599
  fld_489 : auxDef_1970
  fld_1986 : auxDef_13105
  fld_2629 : auxDef_9146
  fld_741 : auxDef_9122
  fld_55 : auxDef_11093
  fld_1402 : auxDef_740
  fld_2625 : auxDef_7121
  fld_1192 : auxDef_13277
  aux_sym_7271 : auxDef_3579

end aux_sym_5167.AuxNs6291
