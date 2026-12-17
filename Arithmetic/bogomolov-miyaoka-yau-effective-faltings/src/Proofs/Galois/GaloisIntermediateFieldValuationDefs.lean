import Proofs.IntermediateField.IntermediateFieldValuationMatrix6
import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerDefs3

noncomputable section

namespace aux_sym_5167.AuxNs6291

open IntermediateField Module
open scoped NNReal

structure aux_decl_590 (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
    (b : Valuation Ω ℝ≥0) : Prop where
  sub : ∀ (ν : V → ℝ≥0) W W', AuxNs420 b ν W → W' ≤ W → ∃ (r s : ℕ) (e : Fin r → V) (e' : Fin s → V),
    Submodule.span Ω (Set.range e) = W' ∧ Submodule.span Ω (Set.range (Fin.append e e')) = W ∧
      AuxNs3290 b ν (Fin.append e e')
  aux_sym_3275 : ∀ (ν : V → ℝ≥0) (r : ℕ) (e : Fin r → V) (g : Matrix (Fin r) (Fin r) Ω), AuxNs3290 b ν e →
    aux_sym_10069 Ω ν (fun i => ∑ j, g i j • e j) = b g.det
  common : ∀ (ν ν' : V → ℝ≥0) W, AuxNs420 b ν W → AuxNs420 b ν' W → ∃ (r : ℕ) (e : Fin r → V) (c : Fin r → Ω),
    Submodule.span Ω (Set.range e) = W ∧ AuxNs3290 b ν e ∧ AuxNs3290 b ν' (fun i => c i • e i) ∧
      drop ν ν' W = ∑ i, aux_sym_6360 (b (c i))
  inter : ∀ (ν ν' : V → ℝ≥0) W, AuxNs420 b ν W → AuxNs420 b ν' W → AuxNs420 b (ν ⊔ ν') W
  linear_map_nnreal_fld_2 : ∀ (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') W, AuxNs420 b ν W → AuxNs420 b (aux_decl_310 ν f W) (W.map f) ∧
    ∀ y ∈ W.map f, ∃ v ∈ W, f v = y ∧ ν v = aux_decl_310 ν f W y
  nnreal_fld : ∀ (ν ν' : V → ℝ≥0) W W' (c : ℝ≥0), AuxNs420 b ν W → AuxNs420 b ν' W → W' ≤ W → 0 < c →
    (∀ v ∈ W, c * ν' v ≤ ν v) → drop ν ν' W - (finrank Ω W - finrank Ω W' : ℝ) * aux_sym_6360 c ≤ drop ν ν' W'
  linear_map_nnreal_fld : ∀ (ν ν' : V → ℝ≥0) W (s : ℕ) (l : Fin s → V →ₗ[Ω] Ω) (c : Fin s → ℝ≥0) (σ : Fin s → V),
    AuxNs420 b ν W → AuxNs420 b ν' W → (∀ v ∈ W, ν v ≤ ν' v) → (∀ j, 0 < c j ∧ ∀ v ∈ W, b (l j v) ≤ c j * ν' v) →
    (∀ i, σ i ∈ W ∧ ν (σ i) ≤ 1) → (Matrix.of fun i j => l j (σ i)).det ≠ 0 →
      ∑ j, aux_sym_6360 (c j) - aux_sym_6360 (b (Matrix.of fun i j => l j (σ i)).det) ≤ drop ν ν' W

variable (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (t : Ω)

structure GaloisFinrankAlgHomStruct : Prop where
  fld_1035 : AuxNs5836 (aux_sym_181 (L := L) (t := t))
  map₂ : ∀ (f : ℝ → ℝ → ℝ) (φ ψ : aux_sym_3292 L t → ℝ), f 0 0 = 0 → AuxNs46 φ → AuxNs46 ψ → AuxNs46 fun b => f (φ b) (ψ b)
  both : ∀ p q : aux_sym_3292 L t → Prop, AuxNs1717 p → AuxNs1717 q → AuxNs1717 fun b => p b ∧ q b
  off : ∀ (N : AuxNs345 L t) (b : aux_sym_3292 L t), AuxNs1717 fun b' => ¬aux_sym_3292.aux_sym_7859 N b b'
  finite : ∀ (N : AuxNs345 L t) (p : aux_sym_3292 L t → Prop), AuxNs1717 p →
    ∃ s : Finset (aux_sym_3292 L t), ∀ b, p b ∨ ∃ b' ∈ s, aux_sym_3292.aux_sym_7859 N b b'
  product : ∀ a : Ω, a ≠ 0 → AuxNs46 (fun b : aux_sym_3292 L t => aux_sym_6360 (b.1 a)) ∧ aux_sym_181 (fun b : aux_sym_3292 L t => aux_sym_6360 (b.1 a)) = 0
  move : ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (b : aux_sym_3292 L t), ∃ b', b.AuxNs3684 γ b'
  conj : ∀ (N : AuxNs345 L t) (b b' : aux_sym_3292 L t), aux_sym_3292.aux_sym_7859 N b b' → ∃ γ : Ω ≃ₐ[N.1] Ω, b.AuxNs3684 γ b'
  inv : ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (φ ψ : aux_sym_3292 L t → ℝ), AuxNs46 φ → (∀ b b', b.AuxNs3684 γ b' → ψ b = φ b') →
    AuxNs46 ψ ∧ aux_sym_181 ψ = aux_sym_181 φ
  residue : ∀ (b : aux_sym_3292 L t) (a : Ω), b.1 a ≤ 1 → ∃ c : L, b.1 (a - algebraMap L Ω c) < 1
  aux_sym_4795 : ∀ (N : AuxNs345 L t) (b : aux_sym_3292 L t), 0 < b.aux_sym_303 N ∧ (∃ w ∈ N.1, aux_sym_6360 (b.1 w) = b.aux_sym_303 N) ∧
    ∀ a ∈ N.1, ∃ n : ℤ, aux_sym_6360 (b.1 a) = n * b.aux_sym_303 N
  level : ∀ (N : AuxNs345 L t) (s : Finset Ω), ∃ N' : AuxNs345 L t, N.1 ≤ N'.1 ∧ (∀ a ∈ s, a ∈ N'.1) ∧ IsGalois L⟮t⟯ N'.1
  aux_sym_7738 : ∀ N : AuxNs345 L t, AuxNs699 L N.1 ∧ ∃ π : aux_sym_3292 L t → aux_sym_9762 L N.1, Function.Surjective π ∧
    (∀ b b', π b = π b' ↔ aux_sym_3292.aux_sym_7859 N b b') ∧ (∀ b (a : N.1), aux_sym_6360 (b.1 a) = (π b).aux_sym_61 a * b.aux_sym_303 N) ∧
    (∀ ψ : aux_sym_9762 L N.1 →₀ ℝ, AuxNs46 (fun b => ψ (π b) * b.aux_sym_303 N) ∧
      aux_sym_181 (fun b => ψ (π b) * b.aux_sym_303 N) = ψ.sum (fun _ x => x) / finrank L⟮t⟯ N.1) ∧
    ∀ X : Frame L N.1, (X.x : Ω) = t → ∀ b, X.K (π b) * b.aux_sym_303 N = 1 - b.aux_sym_303 N + 2 * min 0 (aux_sym_6360 (b.1 t))
  aux_sym_939 : ∀ (N N' : AuxNs345 L t) (b : aux_sym_3292 L t) (w : Ω), w ∈ N.1 → aux_sym_6360 (b.1 w) = b.aux_sym_303 N →
    ∃ (e : ℕ) (u : Ω) (ζ : L) (γ : Ω ≃ₐ[N.1] Ω), 0 < e ∧ u ^ e = w ∧ IsPrimitiveRoot ζ e ∧ b.AuxNs3684 γ b ∧
      γ u = algebraMap L Ω ζ * u ∧ (∀ a ∈ N'.1, (γ ^ e) a = a) ∧ (∀ a ∈ N'.1, ∃ n : ℤ, aux_sym_6360 (b.1 a) = n * aux_sym_6360 (b.1 u)) ∧
      (∀ γ' : Ω ≃ₐ[N.1] Ω, b.AuxNs3684 γ' b → ∃ j : ℕ, ∀ a ∈ N'.1, γ' a = (γ ^ j) a) ∧
      ∀ a ∈ N'.1, γ a = a → ∀ s : ℝ≥0, 0 < s → ∃ a' ∈ N.1, b.1 (a - a') < s

structure aux_decl_653 (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
    [AddCommGroup V''] [Module Ω V''] : Prop where
  sub : ∀ (ν : aux_sym_3292 L t → V → ℝ≥0) W W', AuxNs1126 ν W → W' ≤ W → AuxNs1126 ν W'
  basis : ∀ (ν : aux_sym_3292 L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V), AuxNs1126 ν (.span Ω (Set.range e)) →
    LinearIndependent Ω e → AuxNs46 (fun b => aux_sym_6360 (aux_sym_10069 Ω (ν b) e)) ∧
      aux_sym_2348 ν (.span Ω (Set.range e)) = aux_sym_181 (fun b => aux_sym_6360 (aux_sym_10069 Ω (ν b) e)) ∧ (∃ N, aux_sym_309 N ν e) ∧
        AuxNs1717 fun b => AuxNs3290 b.1 (ν b) e
  line : ∀ (ν : aux_sym_3292 L t → V → ℝ≥0) W v, AuxNs1126 ν W → v ∈ W → v ≠ 0 →
    AuxNs46 (fun b => aux_sym_6360 (ν b v)) ∧ aux_sym_2348 ν (Ω ∙ v) = aux_sym_6081 ν v
  drop_eq : ∀ (ν ν' : aux_sym_3292 L t → V → ℝ≥0) W, AuxNs1126 ν W → AuxNs1126 ν' W →
    AuxNs46 (fun b => drop (ν b) (ν' b) W) ∧ aux_sym_2348 ν W - aux_sym_2348 ν' W = aux_sym_181 fun b => drop (ν b) (ν' b) W
  aux_sym_8109 : ∀ (ν : aux_sym_3292 L t → V → ℝ≥0) (f : V →ₗ[Ω] V') W, AuxNs1126 ν W →
    AuxNs1126 (fun b => aux_decl_310 (ν b) f W) (W.map f) ∧
      aux_sym_2348 (fun b => aux_decl_310 (ν b) f W) (W.map f) = aux_sym_2348 ν W - aux_sym_2348 ν (W ⊓ LinearMap.ker f)
  map_le : ∀ (ν : aux_sym_3292 L t → V → ℝ≥0) (ν' : aux_sym_3292 L t → V' → ℝ≥0) (f : V →ₗ[Ω] V') W (φ : aux_sym_3292 L t → ℝ≥0),
    AuxNs1126 ν W → AuxNs1126 ν' (W.map f) → (∀ b, 0 < φ b) → AuxNs46 (fun b => aux_sym_6360 (φ b)) →
    (∀ b, ∀ v ∈ W, ν' b (f v) ≤ φ b * ν b v) →
      aux_sym_2348 ν W - aux_sym_2348 ν (W ⊓ LinearMap.ker f) + finrank Ω (W.map f) * aux_sym_181 (fun b => aux_sym_6360 (φ b)) ≤ aux_sym_2348 ν' (W.map f)
  aux_sym_3775 : ∀ (ν : aux_sym_3292 L t → V → ℝ≥0) A B, AuxNs1126 ν (A ⊔ B) → aux_sym_2348 ν A + aux_sym_2348 ν B ≤ aux_sym_2348 ν (A ⊔ B) + aux_sym_2348 ν (A ⊓ B)
  prod : ∀ (ν : aux_sym_3292 L t → V → ℝ≥0) (ν' : aux_sym_3292 L t → V' → ℝ≥0) W W', AuxNs1126 ν W → AuxNs1126 ν' W' →
    AuxNs1126 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') ∧
      aux_sym_2348 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') = aux_sym_2348 ν W + aux_sym_2348 ν' W'
  small : ∀ (ν : aux_sym_3292 L t → V → ℝ≥0) W (ε : ℝ), AuxNs1126 ν W → W ≠ ⊥ → 0 < ε →
    ∃ v ∈ W, v ≠ 0 ∧ aux_sym_2348 ν W / finrank Ω W - ε ≤ aux_sym_6081 ν v
  bounded : ∀ (ν : aux_sym_3292 L t → V → ℝ≥0) W, AuxNs1126 ν W → ∃ a, finrankSubmoduleNnrealDef_4 ν W a
  tensor : ∀ (ν : aux_sym_3292 L t → V → ℝ≥0) (ν' : aux_sym_3292 L t → V' → ℝ≥0) (h_step_47281 : aux_sym_3292 L t → V'' → ℝ≥0)
    (f : V →ₗ[Ω] V' →ₗ[Ω] V'') W W' a a', AuxNs1126 ν W → AuxNs1126 ν' W' → AuxNs1126 h_step_47281 (Submodule.map₂ f W W') →
    (∀ b, ∀ v ∈ W, ∀ v' ∈ W', h_step_47281 b (f v v') ≤ ν b v * ν' b v') → finrankSubmoduleNnrealDef_4 ν W a → finrankSubmoduleNnrealDef_4 ν' W' a' →
      finrankSubmoduleNnrealDef_4 h_step_47281 (Submodule.map₂ f W W') (a + a')
  aux_sym_7831 : ∀ (N : AuxNs345 L t) (ν : aux_sym_3292 L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V) (b : aux_sym_3292 L t),
    LinearIndependent Ω e → aux_sym_309 N ν e → AuxNs420 b.1 (ν b) (.span Ω (Set.range e)) →
      ∃ (g : Matrix (Fin r) (Fin r) Ω) (c : Fin r → Ω), (∀ i j, g i j ∈ N.1) ∧
        AuxNs3290 b.1 (ν b) fun i => c i • ∑ j, g i j • e j
  sections : ∀ (N : AuxNs345 L t) (ν : aux_sym_3292 L t → V → ℝ≥0) (r s : ℕ) (e : Fin r → V) (g : Fin s → Fin r → Ω),
    LinearIndependent Ω e → aux_sym_309 N ν e → AuxNs1126 ν (.span Ω (Set.range e)) → (∀ i j, g i j ∈ N.1) →
    LinearIndependent L g → (∀ b i, ν b (∑ j, g i j • e j) ≤ 1) → (∀ b j, ν b (e j) ≤ 1) →
      (s : ℝ) ≤ r + finrank L⟮t⟯ N.1 * aux_sym_2348 ν (.span Ω (Set.range e))

structure ValuationNormNnrealStruct : Prop where
  norm : ∀ (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
    (b : Valuation Ω ℝ≥0), aux_decl_590 Ω V V' b
  mean : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t → GaloisFinrankAlgHomStruct L t
  degree : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t → ∀ (V V' V'' : Type)
    [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V''] [Module Ω V''],
      aux_decl_653 L t V V' V''

end aux_sym_5167.AuxNs6291
