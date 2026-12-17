module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix24
public import Proofs.Matrix.MatrixDetRingHom24
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2

@[expose] public section

open AuxNs3019 aux_sym_4157 UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module Filter Topology
open scoped MatrixGroups Classical

namespace AuxNs3512
noncomputable section

abbrev aux_sym_10380 := Matrix (Fin 2) (Fin 2) ℤ
abbrev aux_sym_27 (N : ℕ) (X : aux_sym_10380) : matrixZmodDef_42 N := X.map ((↑) : ℤ → ZMod N)
abbrev Sub (p : ℕ) := Submodule (ZMod p) (matrixZmodDef_42 p)

section h_step_14188
variable {p : ℕ} [Fact p.Prime]

def AuxNs2332 (U : Sub p) (X : matrixZmodDef_42 p) : Prop := ∀ Y ∈ U, matrixTraceZmodDef_2 X Y = 0
def aux_sym_192 (g h : matrixZmodDef_42 p) (U : Sub p) : Sub p := U.map (LinearMap.mulLeftRight (ZMod p) (g, h))
def AuxNs2220 (i : ℕ) (U : Sub p) : Prop := finrank (ZMod p) U = i ∧
  (i = 3 ∧ (∀ X, AuxNs2332 U X → X.det = 0) ∨ i = 2 ∧ ∃ X ∈ U, X.det ≠ 0)
def wt (i y : ℕ) (U : Sub p) (X : matrixZmodDef_42 p) (m : ℝ) : ℝ :=
  (if X ∈ U then exp (-2 * π * m / √y) else 0) +
    if AuxNs2332 U X then y / p ^ (4 - i) * exp (-2 * π * m * √y / p ^ 2) else 0

structure MatrixDetZmodStruct (i y N m₀ : ℕ) (c : Sub p → ℤ → matrixZmodDef_42 p → ℤ) (F : Sub p → matrixZmodDef_42 p → ℍ → ℂ) (U : Sub p) : Prop where
  expansion : ∀ X, AuxNs6518 p m₀ (F U X) fun k => (c U ((k : ℤ) - m₀) X : ℂ)
  inversion : ∀ X τ, F U X (ModularGroup.S • τ) = ((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (matrixTraceZmodDef_2 X Y) * F U Y τ
  dvd : ∀ m X, (2 * p : ℤ) ∣ c U m X
  low : ∀ m X, m < -(m₀ : ℤ) → c U m X = 0
  off : ∀ (m : ℤ) X, (m : ZMod p) ≠ -X.det → c U m X = 0
  const : ∀ X, X.det = 0 → X ≠ 0 → c U 0 X = N * wt i y U X 0
  polar : ∀ (m : ℕ) X, 0 < m → m ≤ m₀ → (m : ZMod p) = X.det →
    N * wt i y U X m / 2 ≤ c U (-(m : ℤ)) X ∧ c U (-(m : ℤ)) X ≤ 2 * N * wt i y U X m
  move : ∀ g h : matrixZmodDef_42 p, g.det * h.det = 1 → ∀ m X, c (aux_sym_192 g h U) m (g * X * h) = c U m X
  adj : ∀ U' : Sub p, (∀ X, X.adjugate ∈ U' ↔ X ∈ U) → ∀ m X, c U' m X.adjugate = c U m X

def aux_sym_61 (f : ℍ → ℂ) (τ : ℍ) : ℕ∞ := analyticOrderAt (fun z => f (ofComplex z)) τ
def aux_sym_199 (i y : ℕ) (U : Sub p) (τ₁ τ₂ : ℍ) : ℝ := ∑' X : {X // aux_sym_9908 X τ₁ τ₂}, wt i y U (aux_sym_27 p X.1) X.1.det
def auxDef_4857 (y : ℕ) (U : Sub p) (X : aux_sym_10380) : Prop := aux_sym_27 p X ≠ 0 ∧ aux_sym_27 p X ∈ U ∧ X.det ^ 2 ≤ y
def lo (y : ℕ) (U : Sub p) (τ₁ τ₂ : ℍ) : ℕ := {X | aux_sym_9908 X τ₁ τ₂ ∧ auxDef_4857 y U X}.ncard

structure Core (i N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → aux_sym_540 p) (n : ℕ)
    (m : Sub p → Fin r → Fin r → aux_sym_540 p) (R : Sub p → ℍ → ℍ → ℂ) : Prop where
  pos : 0 < N ∧ 0 < n
  pole : A ≤ 10 ^ 8 * p * N
  expansion : ∀ k, AuxNs6518 p A (b k) fun e => β k e
  fld_647 : ∀ (g : SL(2, ℤ)) k, ∃ k', ∀ τ, b k (g • τ) = b k' τ
  level : ∀ (g : SL(2, ℤ)) k, aux_sym_27 p g.1 = 1 → ∀ τ, b k (g • τ) = b k τ
  tensor : ∀ U τ₁ τ₂, AuxNs2220 i U → n * R U τ₁ τ₂ = ∑ k, ∑ k', m U k k' * b k τ₁ * b k' τ₂
  twist : ∀ σ : aux_sym_540 p ≃+* aux_sym_540 p, ∃ u : Equiv.Perm (Fin r),
    (∀ k e, σ (β k e) = β (u k) e) ∧ ∀ U, AuxNs2220 i U → ∃ U', AuxNs2220 i U' ∧ ∀ τ₁ τ₂,
      n * R U' τ₁ τ₂ = ∑ k, ∑ k', (σ (m U k k') : ℂ) * b (u k) τ₁ * b (u k') τ₂
  aux_sym_7223 : ∀ U (g h : SL(2, ℤ)) τ₁ τ₂, AuxNs2220 i U →
    R (aux_sym_192 (aux_sym_27 p g.1) (aux_sym_27 p h.1) U) τ₁ (g • τ₂) = R U (h • τ₁) τ₂
  integral : ∀ U, AuxNs2220 i U → ∀ e e', (n : aux_sym_540 p) ∣ ∑ k, ∑ k', m U k k' * β k e * β k' e'

structure Lift (i y N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → aux_sym_540 p) (n : ℕ)
    (m : Sub p → Fin r → Fin r → aux_sym_540 p) (R : Sub p → ℍ → ℍ → ℂ) : Prop
    extends Core i N A r b β n m R where
  order : ∀ U τ₁ τ₂, AuxNs2220 i U → ∃ μ : ℕ, aux_sym_61 (R U τ₁) τ₂ = μ ∧ N * lo y U τ₁ τ₂ ≤ 100 * μ ∧
    μ ≤ 100 * N * aux_sym_199 i y U τ₁ τ₂
  size : ∀ U τ₁ τ₂, AuxNs2220 i U → log ‖R U τ₁ τ₂‖ ≤ 10 ^ 30 * N * (log⁺ ‖aux_sym_10519 τ₁‖ + log⁺ ‖aux_sym_10519 τ₂‖ + log p ^ 3)
end h_step_14188

def AuxNs6365 : Prop := ∀ (p : ℕ) [Fact p.Prime] (i y : ℕ), 37 ≤ p → 1 ≤ y → y ≤ p ^ (4 - i) →
  ∃ N m₀ c F, 0 < N ∧ p ^ 2 ≤ m₀ ∧ ∀ U : Sub p, AuxNs2220 i U → MatrixDetZmodStruct i y N m₀ c F U
def AuxNs6016 : Prop := ∀ (p : ℕ) [Fact p.Prime] (i y : ℕ), 37 ≤ p → 1 ≤ y → y ≤ p ^ (4 - i) →
  ∃ N A r b β n m R, Lift (p := p) i y N A r b β n m R

structure aux_sym_2504 where
  τ : ℍ
  u : ℂ
  aux_sym_8326 : u ^ 6 = complexDef_55 τ

def aux_sym_2504.c₄ (P : aux_sym_2504) : ℂ := complexDef_157 P.τ / P.u ^ 2
def aux_sym_2504.c₆ (P : aux_sym_2504) : ℂ := complexDef_214 P.τ / P.u ^ 3
def aux_sym_2504.x (P : aux_sym_2504) (N : ℕ) (a : Fin 2 → ZMod N) : ℂ := weierstrassZmodComplexDef N a P.τ / P.u
def auxDef_3070 (τ : ℍ) : Prop := ∀ X, aux_sym_9908 X τ τ → ∃ k : ℤ, X = k • 1
def AuxNs369 (X : aux_sym_10380) : Prop := ∀ (k : ℤ) (Y : aux_sym_10380), X = k • Y → IsUnit k
def AuxNs297 (σ : ℂ ≃+* ℂ) (P P' : aux_sym_2504) (N : ℕ) (M : matrixZmodDef_42 N) : Prop :=
  σ P.c₄ = P'.c₄ ∧ σ P.c₆ = P'.c₆ ∧ IsUnit M.det ∧ ∀ a, a ≠ 0 → σ (P.x N a) = P'.x N (M *ᵥ a)
def aux_sym_7087 (O : ValuationSubring ℂ) (N : ℕ) (P P' : aux_sym_2504) : Prop :=
  P.c₄ - P'.c₄ ∈ O.nonunits ∧ P.c₆ - P'.c₆ ∈ O.nonunits ∧ ∀ a, a ≠ 0 → P.x N a - P'.x N a ∈ O.nonunits

def AuxNs163 : Prop := ∀ (O : ValuationSubring ℂ) (N : ℕ) (P : aux_sym_2504), 1 < N → (6 * N : ℂ)⁻¹ ∈ O → P.c₄ ∈ O →
  ∀ a, a ≠ 0 → P.x N a ∈ O ∧ ∀ a', a' ≠ 0 → P.x N a - P.x N a' ∈ O.nonunits → a = a' ∨ a = -a'
def Loc : Prop := ∀ (O : ValuationSubring ℂ) (p A : ℕ) [Fact p.Prime] (f : ℍ → ℂ), 37 ≤ p → (6 * p : ℂ)⁻¹ ∈ O →
  (∀ g : SL(2, ℤ), (aux_sym_27 p g.1 = 1 → ∀ τ, f (g • τ) = f τ) ∧
    ∃ β, (∀ e, β e ∈ O) ∧ AuxNs6518 p A (fun τ => f (g • τ)) β) →
  ∀ (P : aux_sym_2504) (s : Finset aux_sym_2504) (m : aux_sym_2504 → ℕ) (δ : aux_sym_2504 → ℂ) (μ : ℕ) (ρ : ℂ), P.c₄ ∈ O → P ∉ s →
  (∀ Q ∈ insert P s, auxDef_3070 Q.τ) → Set.InjOn (fun Q : aux_sym_2504 => (Q.c₄, Q.c₆)) (insert P s : Finset aux_sym_2504) →
  (∀ Q ∈ s, aux_sym_7087 O p Q P ∧ m Q ≤ aux_sym_61 f Q.τ ∧ δ Q ≠ 0 ∧ (Q.c₄ - P.c₄) / δ Q ∈ O ∧ (Q.c₆ - P.c₆) / δ Q ∈ O) →
  Tendsto (fun τ => f τ / (aux_sym_10519 τ - aux_sym_10519 P.τ) ^ μ) (𝓝[≠] P.τ) (𝓝 ρ) →
  ρ * (aux_sym_10519 P.τ * (aux_sym_10519 P.τ - 1728)) ^ μ / ∏ Q ∈ s, δ Q ^ m Q ∈ O

section Field
variable {L : Type} [Field L] [NumberField L]
def aux_sym_8790 (w : HeightOneSpectrum (𝓞 L)) : ℤ := aux_sym_7900 w (ringChar (𝓞 L ⧸ w.asIdeal) : L)
def aux_decl_264 (b : HeightOneSpectrum (𝓞 L) → ℝ) : ℝ := (∑ᶠ w, b w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L
def aux_sym_5331 (p : ℕ) (j : L) : ℝ := aux_decl_264 fun w => if aux_sym_7900 w j < 0 ∧ aux_sym_7900 w (6 * p : L) = 0 then aux_sym_8790 w else 0
def auxDef_11916 (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1
variable (L) in
def finrankLogDef_3 : ℝ := log |(discr L : ℝ)| / finrank ℚ L
def AuxNs1940 (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (k : ℕ) (z z' : ℂ) : Prop :=
  ∃ a, ι a = z - z' ∧ w.valuation L a ≤ WithZero.exp (-k : ℤ)
end Field

def AuxNs6593 : Prop := ∀ (p : ℕ) [Fact p.Prime] (i y : ℕ) (U : Sub p), 37 ≤ p → 1 ≤ y → y ≤ p ^ (4 - i) → AuxNs2220 i U →
  ∀ (L : Type) [Field L] [NumberField L] (ι : L →+* ℂ) (τ : ℍ) (P : aux_sym_2504) (j j' : L), ι j = aux_sym_10519 τ → ι j' = aux_sym_10519 P.τ →
  auxDef_3070 τ → auxDef_3070 P.τ → ∀ (s : HeightOneSpectrum (𝓞 L) → Finset aux_sym_2504) (k : HeightOneSpectrum (𝓞 L) → aux_sym_2504 → ℕ),
  (∀ w, P ∉ s w ∧ Set.InjOn (fun Q : aux_sym_2504 => (Q.c₄, Q.c₆)) (insert P (s w) : Finset aux_sym_2504) ∧ ∀ Q ∈ s w,
    aux_sym_7900 w (6 * p : L) = 0 ∧ 0 ≤ aux_sym_7900 w j ∧ 0 ≤ aux_sym_7900 w j' ∧ 1 ≤ k w Q ∧ AuxNs1940 ι w (k w Q) Q.c₄ P.c₄ ∧
      AuxNs1940 ι w (k w Q) Q.c₆ P.c₆ ∧ ∀ a, a ≠ 0 → AuxNs1940 ι w 1 (Q.x p a) (P.x p a)) →
  aux_decl_264 (fun w => ∑ Q ∈ s w, lo y U τ Q.τ * k w Q) ≤
    10 ^ 40 * (1 + aux_sym_199 i y U τ P.τ) * (ht j + ht j' + log p ^ 3 + aux_sym_5331 p j + aux_sym_5331 p j')

def AuxNs39 : Prop := ∀ (σ : ℂ ≃+* ℂ) (P : aux_sym_2504), (∃ P' : aux_sym_2504, σ P.c₄ = P'.c₄ ∧ σ P.c₆ = P'.c₆) ∧
  ∀ P' : aux_sym_2504, auxDef_3070 P.τ → σ P.c₄ = P'.c₄ → σ P.c₆ = P'.c₆ → auxDef_3070 P'.τ ∧ ∀ (N : ℕ) [NeZero N], 1 < N →
    ∃ M, AuxNs297 σ P P' N M ∧ σ (zmodComplexDef_20 N) = zmodComplexDef_20 N ^ M.det.val
def detRingHomComplexDef_2 : Prop := ∀ (σ : ℂ ≃+* ℂ) (P Q P' Q' : aux_sym_2504) (X : aux_sym_10380), auxDef_3070 P.τ → aux_sym_9908 X P.τ Q.τ →
  σ (aux_sym_10519 P.τ) = aux_sym_10519 P'.τ → σ (aux_sym_10519 Q.τ) = aux_sym_10519 Q'.τ → ∃ X', aux_sym_9908 X' P'.τ Q'.τ ∧ X'.det = X.det ∧
    (AuxNs369 X → AuxNs369 X') ∧ ∀ N M M', 1 < N → AuxNs297 σ P P' N M → AuxNs297 σ Q Q' N M' →
      aux_sym_27 N X' * M = M' * aux_sym_27 N X ∨ aux_sym_27 N X' * M = -(M' * aux_sym_27 N X)

def Ext : Prop := ∀ (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ),
  (∀ ι' : K →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (ι x) = ι' x) ∧
    ∀ z, (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → σ z = z) → z ∈ ι.range

def AuxNs5938 {p : ℕ} (σ : ℂ ≃+* ℂ) (τ : ℍ) (φ : matrixZmodDef_42 p) : Prop :=
  ∃ (P P' : aux_sym_2504) (M : matrixZmodDef_42 p) (c : ZMod p), P.τ = τ ∧ P'.τ = τ ∧ AuxNs297 σ P P' p M ∧ M * φ = c • (φ * M)
structure AuxNs3011 {p : ℕ} {K : Type} [Field K] (ι : K →+* ℂ) (τ : ℍ) (φ : matrixZmodDef_42 p) : Prop where
  cm : auxDef_3070 τ
  ne : φ ≠ 0
  tr : φ.trace = 0
  fix : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → AuxNs5938 σ τ φ
def aux_sym_92 (p : ℕ) (X : aux_sym_10380) : ℕ := ordCompl[p] X.det.natAbs
def auxDef_1821 (p : ℕ) (τ : ℍ) : Prop := ∀ (t : Fin 3 → ℍ) (X Y Z : aux_sym_10380), (∀ k, ∃ σ : ℂ ≃+* ℂ, σ (aux_sym_10519 τ) = aux_sym_10519 (t k)) →
  AuxNs369 X → AuxNs369 Y → AuxNs369 Z → aux_sym_9908 X (t 0) (t 1) → aux_sym_9908 Y (t 1) (t 2) → aux_sym_9908 Z (t 0) (t 2) →
  Squarefree (aux_sym_92 p X) ∧ aux_sym_92 p Z * (aux_sym_92 p X).gcd (aux_sym_92 p Y) ^ 2 = aux_sym_92 p X * aux_sym_92 p Y

def AuxNs4442 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : matrixZmodDef_42 p),
  37 ≤ p → AuxNs3011 ι τ φ → ∃ (τ' : ℍ) (φ' : matrixZmodDef_42 p), AuxNs3011 ι τ' φ' ∧ φ'.det = φ.det ∧ auxDef_1821 p τ'
def expLogFinsetDef : Prop := ∀ s : Finset ℕ, (∀ a ∈ s, Squarefree a ∧ ∀ b ∈ s, a * b / a.gcd b ^ 2 ∈ s) →
  ∑ a ∈ s, (a : ℝ) ^ (-1 / 4 : ℝ) ≤ exp (2 * (1 + log s.card) ^ (3 / 4 : ℝ))
def Dual : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : matrixZmodDef_42 p),
  37 ≤ p → AuxNs3011 ι τ φ → φ.det = 0 → auxDef_1821 p τ → ∃ (τ' : ℍ) (φ' : matrixZmodDef_42 p) (X : aux_sym_10380), AuxNs3011 ι τ' φ' ∧ φ'.det = 0 ∧
    auxDef_1821 p τ' ∧ aux_sym_9908 X τ τ' ∧ X.det = p

def auxDef_41 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field K] [NumberField K] [Algebra K L]
  (b : HeightOneSpectrum (𝓞 L) → ℝ), b.support.Finite →
  (∀ w, aux_sym_8790 w * (1 + Nat.log (ringChar (𝓞 L ⧸ w.asIdeal)) (finrank ℚ K)) ≤ b w ∨ ∃ t : L, w.valuation L t ≤ 1 ∧
    (∀ σ, auxDef_11916 w σ → σ t = t → ∀ x : K, σ (algebraMap K L x) = algebraMap K L x) ∧
    ∑ᶠ t' ∈ {t' | ∃ σ, auxDef_11916 w σ ∧ σ t = t'}, (aux_sym_7900 w (t' - t) : ℝ) ≤ b w) → finrankLogDef_3 K ≤ aux_decl_264 b
def auxDef_1317 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field K] [NumberField K] [Algebra K L],
  {w : HeightOneSpectrum (𝓞 L) | ∃ σ, auxDef_11916 w σ ∧ σ ≠ 1}.Finite ∧
  aux_decl_264 (fun w : HeightOneSpectrum (𝓞 L) => if ∃ σ, auxDef_11916 w σ ∧ ∃ x : K, σ (algebraMap K L x) ≠ algebraMap K L x
    then aux_sym_8790 w else 0) ≤ 2 * finrankLogDef_3 K
def AuxNs6595 : Prop := ∀ (L : Type) [Field L] [NumberField L], (∀ w : HeightOneSpectrum (𝓞 L), 1 ≤ aux_sym_8790 w ∧ aux_sym_8790 w ≤ finrank ℚ L) ∧
  (∀ l : ℕ, l.Prime → aux_decl_264 (fun w : HeightOneSpectrum (𝓞 L) => if aux_sym_7900 w (l : L) = 0 then 0 else aux_sym_8790 w) = log l) ∧
  (∀ (K : Type) [Field K] [NumberField K] (f : K →+* L) (p : ℕ) (j : K), aux_sym_5331 p (f j) = aux_sym_5331 p j) ∧
  ∀ (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)), ∃ O : ValuationSubring ℂ, ∀ x,
    (ι x ∈ O ↔ w.valuation L x ≤ 1) ∧ (ι x ∈ O.nonunits ↔ w.valuation L x < 1)
def AuxNs3026 : Prop := ∀ l : ℕ, l.Prime → ∃ Ψ : MvPolynomial (Fin 2) ℤ, (∀ k, Ψ.degreeOf k ≤ l) ∧ Ψ.totalDegree < 2 * l ∧
  ∀ (τ : ℍ) (z : ℂ), ∏ B, (z - aux_sym_10519 (aux_sym_10341 l B τ)) =
    (z - aux_sym_10519 τ ^ l) * (z ^ l - aux_sym_10519 τ) + l * MvPolynomial.aeval ![aux_sym_10519 τ, z] Ψ
def AuxNs6116 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (j : K), 37 ≤ p →
  ι j = aux_sym_10519 τ → (∀ φ : matrixZmodDef_42 p, AuxNs3011 ι τ φ → φ.det ≠ 0 → p * aux_sym_5331 p j ≤ finrank ℚ K * ht j) ∧
    ∀ τ' (j' : K) (X : aux_sym_10380), ι j' = aux_sym_10519 τ' → aux_sym_9908 X τ τ' → X.det = p → p * aux_sym_5331 p j ≤ finrank ℚ K * (ht j + ht j')

def aux_sym_8905 {p : ℕ} (φ : matrixZmodDef_42 p) : ℝ := (p : ℝ) ^ (if φ.det = 0 then 1 / 4 else 1 / 2 : ℝ)
def numberFieldFinrankRingHomDef_46 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) (P : aux_sym_2504) (φ : matrixZmodDef_42 p)
  (j : K), 37 ≤ p → ι j = aux_sym_10519 P.τ → AuxNs3011 ι P.τ φ → auxDef_1821 p P.τ → finrank ℚ K ≤ p →
  (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) ↔ AuxNs5938 σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆) →
  finrankLogDef_3 K ≤ 10 ^ 50 * (finrank ℚ K / aux_sym_8905 φ + exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / p ^ (1 / 80 : ℝ)) *
    (ht j + log p ^ 3 + aux_sym_5331 p j) + 10 * log p * (1 + aux_sym_5331 p j)
def aux_sym_340 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : matrixZmodDef_42 p)
  (j : K), 37 ≤ p → ι j = aux_sym_10519 τ → AuxNs3011 ι τ φ → auxDef_1821 p τ →
  aux_sym_8905 φ ^ 2 ≤ 10 ^ 50 * (finrank ℚ K + aux_sym_8905 φ * √(finrank ℚ K)) * (ht j + log p ^ 3 + aux_sym_5331 p j) + 100 * finrankLogDef_3 K
def auxDef_10779 : Prop := ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ)
  [Fact p.Prime], 37 ≤ p → GaloisImagesInternal.auxDef_3070 W → (GaloisImagesInternal.aux_sym_6058 W p → ¬(p : ℤ) ∣ discr F → GaloisImagesInternal.aux_sym_142 W p) ∧
  (¬GaloisImagesInternal.aux_sym_6058 W p ∨ GaloisImagesInternal.aux_sym_66 W p → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (ι : K →+* ℂ) (τ : ℍ) (φ : matrixZmodDef_42 p),
    finrank ℚ K ≤ 60 * finrank ℚ F ∧ AuxNs3011 ι τ φ ∧ (φ.det = 0 → GaloisImagesInternal.weierstrassDef W p ∧ ¬GaloisImagesInternal.aux_sym_66 W p))
def AuxNs404 : Prop := AuxNs6595 → Ext → AuxNs39 → auxDef_10779 → AuxNs4442 → Dual → AuxNs6116 → numberFieldFinrankRingHomDef_46 → aux_sym_340 → GaloisImagesInternal.aux_decl_146

end
end AuxNs3512
