import Proofs.IntermediateField.IntermediateFieldDerivationMatrixDefs
import Proofs.Galois.GaloisIntermediateFieldMatrixIff
import Proofs.Valuation.ValuationDerivationLinearMap

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

def aux_sym_251 {W : Type} [AddCommGroup W] [Module F W] (V : ValuationSubring F) (a : F) (S : Set W) : Submodule V W :=
  .span V ((a • ·) '' S)

structure Loc (V : ValuationSubring F) (N : ℕ) (κ : Fin ρ → Ω) (E G G' : Set (aux_sym_5458 F ρ)) (Λ : Set (F × F))
    (p l : aux_sym_5458 F ρ) (u ξ z m : F) : Prop where
  aux_sym_6817 : ξ ∈ V
  aux_sym_5578 : z ^ N * ξ ^ 2 ∈ V
  mm : m ^ N / ξ ∈ V
  one : l.2 = 1
  sec : ∀ g ∈ G, g - g.2 • l ∈ aux_sym_251 V (u * ξ) (insert (z • p) E)
  log : ∀ g ∈ G, aux_sym_7793 κ g ∈ aux_sym_251 V (u * ξ) Λ
  aux_sym_5854 : aux_sym_7793 κ p ∈ aux_sym_251 V m Λ
  sub : ∀ v ∈ G', v ∈ aux_sym_251 V u {p} ⊔ aux_sym_251 V (u * ξ) E
  gen : u • p ∈ Submodule.span V G' ⊔ aux_sym_251 V (u * ξ) E

section aux_sym_8606

variable (t : Ω) (E : Ext Ω F ρ r) (n N : ℕ) (b : Valuation Ω ℝ≥0) (d d' : Finset (AuxNs5020 Ω F ρ))

def aux_sym_8292 : Set (F × F) := {ω | ∃ i ∈ d, ω = aux_decl_102 E.a E.X.D i.φ}

def AuxNs3805 (V : ValuationSubring F) : Prop := ∃ (u ξ z m : F) (p : Fin ρ → Ω) (l : aux_sym_5458 F ρ), u ≠ 0 ∧ ξ ≠ 0 ∧
  V.valuation u = aux_sym_6786 d V ∧ aux_sym_178 d V ^ 3 * aux_sym_8248 t E V = V.valuation (ξ * u) ^ 3 * E.l.sup V.valuation ∧ p ∈ aux_decl_65 b d ∧
  (∃ c : Ω, ∃ p₀ ∈ aux_sym_4847 d, p = c • p₀) ∧ Loc V N E.κ (up F '' aux_decl_65 b d) (aux_sym_7356 d) (aux_sym_7356 d')
    (aux_sym_8292 E d) (up F p) l u ξ z m

def AuxNs5708 : Prop := ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ∀ i ∈ d, ∀ e : Fin ρ → Ω,
  i.s • up F e ∈ aux_sym_5846 (aux_sym_7356 d') V

variable (L) in
structure AuxNs781 : Prop where
  adm : aux_sym_7570 E n d
  fill : AuxNs5708 d d ∧ AuxNs5708 d d'
  aux_sym_3124 : ∀ V, AuxNs1608 b V → AuxNs3805 t E N b d d' V
  fld_1326 : ∃ c : L, ∀ v ∈ aux_decl_65 b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

variable (L) in
def aux_sym_8606 (y : ℝ) : Prop :=
  AuxNs781 L t E n N b d d' ∧ ∃ z μ 𝒱, matrixDetSubmoduleDef_4 E b d z y ∧ AuxNs20 t E n b d μ 𝒱 (N ^ 2 * z)

def auxDef_10414 (i : AuxNs5020 Ω F ρ) : Prop := ∀ V : ValuationSubring F, AuxNs1608 b V → i.g ∈ aux_sym_5846 (aux_sym_7356 d) V

end aux_sym_8606

section Model

variable {S : AuxNs5357 L} (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : AuxStruct121 Ω F S) (P : Finset S.aux_sym_10325)

def aux_sym_4185 (ω : Ω) (ξ : Fin r → F →ₗ[Ω] Ω) : ℝ := (2 * aux_sym_2928 Ω F - 2) * drop (aux_sym_156 b (algHomFinsetDef X b M P ω))
  (aux_sym_156 b (algHomFinsetDef X b M P ω) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) +
    3 * ∑ β ∈ P, aux_sym_6360 (b ω) ^ 2 / M.aux_sym_272 β

structure AuxNs215 (ω : Ω) (N : ℕ) (k : S.aux_sym_10325 → ℕ) : Prop where
  aux_sym_2786 : ∀ β, k (S.aux_sym_2786 β) = k β
  one : ∀ β, 1 ≤ k β ∧ k β ≤ N
  pow : ∀ β ∈ P, ω ≠ 0 ∧ b ω ^ N = M.v (S.aux_sym_2786 β).1 (M.par β) ^ k β

structure AuxNs4645 (ω : Ω) (io : S.aux_sym_10325 → Fin ρ) (la : Fin ρ → Ω) : Prop where
  node : ∀ β ∈ P, la (io β) • (M.par β * M.par (S.aux_sym_2786 β)) = algebraMap Ω F ω
  one : ∀ j, (∀ β ∈ P, io β ≠ j) → la j = 1
  size : ∀ j, 1 ≤ b (la j)

def aux_sym_6738 (β : S.aux_sym_10325) (V : ValuationSubring F) : Prop := (∀ a ∈ M.AuxStruct4 β, a ∈ V) ∧ aux_sym_4166 M P (S.aux_sym_2786 β) / aux_sym_4166 M P β ∈ V

def aux_sym_68 (io : S.aux_sym_10325 → Fin ρ) (la : Fin ρ → Ω) (β : S.aux_sym_10325) : Fin ρ → Ω :=
  if β ∈ P ∨ S.aux_sym_2786 β ∈ P then Pi.single (io β) (la (io β)) else 0

variable (F) in
def aux_sym_241 (la : Fin ρ → Ω) : Set (aux_sym_5458 F ρ) := .range fun j => up F (Pi.single j (la j))

structure FinsetStruct2 (τ : Ω) (lam : S.aux_sym_10325 → Fin ρ → F) (G : S.aux_sym_10325 → F) (k : S.aux_sym_10325 → ℕ) (io : S.aux_sym_10325 → Fin ρ) (la : Fin ρ → Ω)
    (d d' : Finset (AuxNs5020 Ω F ρ)) : Prop where
  aux_sym_8325 : (∀ i ∈ d, i.c = 1) ∧ (aux_sym_4847 d : Set (Fin ρ → Ω)) = insert 0 (.range fun j => Pi.single j (la j))
  aux_sym_6542 : ∃ d₀, AuxNs6888 X M P τ lam G d₀ ∧ (∀ V, aux_sym_6786 d V = aux_sym_6786 d₀ V) ∧ ∀ i ∈ d₀, ∃ i' ∈ d, i'.φ = i.φ
  top : ∀ β V, aux_sym_6738 M P β V → aux_sym_178 d V = V.valuation (G β * aux_sym_4166 M P β ^ k β / M.gen X β)
  sec : ∀ β V, aux_sym_6738 M P β V → ∀ g ∈ aux_sym_7356 d, g - g.2 • (lam β, 1) ∈
    aux_sym_251 V (G β * aux_sym_4166 M P β ^ k β) (insert ((aux_sym_4166 M P β ^ 2)⁻¹ • up F (aux_sym_68 P io (1 : Fin ρ → Ω) β)) (aux_sym_241 F la))
  fill : ∀ β V, aux_sym_6738 M P β V → aux_sym_251 V (G β * aux_sym_4166 M P β ^ k β) (aux_sym_241 F la) ≤ aux_sym_5846 (aux_sym_7356 d) V ⊓ aux_sym_5846 (aux_sym_7356 d') V
  sub : ∀ β V, aux_sym_6738 M P β V →
    aux_sym_5846 (aux_sym_7356 d') V = aux_sym_251 V (G β) {up F (aux_sym_68 P io la β)} ⊔ aux_sym_251 V (G β * aux_sym_4166 M P β ^ k β) (aux_sym_241 F la)

end Model

section complexFinsetDef_3

variable {K : Type} [Field K] [Algebra Ω K]

def AuxNs1695 (D : AuxNs190 K) : Prop := ∃ S : Finset K, ∀ V, AuxNs4727.aux_decl_53 D V = S.sup V.valuation

structure AuxStruct28 {t : Ω} (A A' : Derivation ℤ K K) (κ : Fin r → Ω) (ν : aux_sym_3292 L t → (Fin r → Ω) → ℝ≥0)
    (P : Finset (Fin r → Ω)) (G G' : Finset (aux_sym_5458 K r)) (Ψ : Finset K) (N : ℕ) (D aux_sym_9593 aux_sym_4950 : AuxNs190 K) : Prop where
  fld_761 : AuxNs1126 ν (⊤ : Submodule Ω (Fin r → Ω))
  fld_1326 : algHomFinsetDef_4 ν κ
  pos : 0 < N
  loc : ∀ b V, AuxNs1608 b.1 V → ∃ u θ x z m p l, AuxStruct27 D V u ∧ AuxStruct27 aux_sym_9593 V θ ∧ AuxStruct27 (-aux_sym_4950) V x ∧ ν b p ≤ 1 ∧
    (∃ c : Ω, ∃ p₀ ∈ P, p = c • p₀) ∧ (G.sup fun g => V.valuation g.2) = V.valuation (u * θ * x ^ N) ∧
      Loc V N κ (up K '' {v | ν b v ≤ 1}) G G' (aux_decl_102 A A' '' Ψ) (up K p) l u (x ^ N) z m
  flat : AuxNs1717 fun b : aux_sym_3292 L t => ∀ V, AuxNs1608 b.1 V → AuxStruct27 aux_sym_4950 V 1

variable (L Ω) in
def Sub (G G' : Finset (aux_sym_5458 K r)) (D D' : AuxNs190 K) : Prop := ∀ V, Over L Ω V → ∀ u u', AuxStruct27 D V u → AuxStruct27 D' V u' →
  ∀ w : aux_sym_5458 K r, u' • w ∈ aux_sym_5846 G' V ↔ w.2 = 0 ∧ u • w ∈ aux_sym_5846 G V

end complexFinsetDef_3

end aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585
