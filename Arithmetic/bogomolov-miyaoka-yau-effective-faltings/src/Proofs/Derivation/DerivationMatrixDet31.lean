import Proofs.Valuation.ValuationAlgHomSubring2
import Proofs.Galois.GaloisIntermediateFieldDerivation3

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

section aux_sym_9993
variable {L V : Type} [Field L] [AddCommGroup V] [Module L V]

def aux_sym_199 (ζ : L) (T : End L V) (W : Submodule L V) (j : ℕ) : ℕ := finrank L ↥(W ⊓ T.eigenspace (ζ ^ j))

def submoduleSumDef (e : ℕ) (ζ : L) (T : End L V) (W : Submodule L V) : ℝ := ∑ j ∈ range e, aux_sym_199 ζ T W j * ((j : ℝ) / e)

def aux_sym_8472 (e : ℕ) (ζ : L) (T : End L V) (W : Submodule L V) : ℝ := ∑ j ∈ Ico 1 e, (aux_sym_199 ζ T W j : ℝ)

structure AuxNs5071 (e : ℕ) (ζ : L) (T : End L V) (W : Submodule L V) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  fin : Module.Finite L W
  map : ∀ v ∈ W, T v ∈ W
  pow : ∀ v ∈ W, (T ^ e) v = v

variable (L) in
def aux_sym_1882 {α : Type} (E : Finset α) (aux_sym_3399 : α → α) : Submodule L (α → L) :=
  .span L {h | ∃ β ∈ E, h = Pi.single β 1 + Pi.single (aux_sym_3399 β) 1}

end aux_sym_9993

section AuxStruct209
variable {L K : Type} [Field L] [Field K] [Algebra L K]

def aux_sym_47 (φ : K ≃ₐ[L] K) (P : aux_sym_9762 L K) : aux_sym_9762 L K := P.aux_sym_166 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩

def aux_sym_5201 (φ : K ≃ₐ[L] K) (P : aux_sym_9762 L K) : ℕ := Function.minimalPeriod (aux_sym_47 φ) P

def aux_sym_7321 (φ : K ≃ₐ[L] K) (P : aux_sym_9762 L K) : L := P.val (φ P.aux_sym_350 / P.aux_sym_350)

def pull (X : Frame L K) (φ : K ≃ₐ[L] K) : End L K := LinearMap.mulRight L (X.D (φ X.x) ^ 2) ∘ₗ φ.toLinearMap

structure aux_sym_126 (X : Frame L K) (E : AuxNs84 L K) (φ : K ≃ₐ[L] K) (e : ℕ) (ζ : L) (d s : ℕ) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  pow : φ ^ e = 1
  red : ∀ P, E P = 0 ∨ E P = 1
  inv : ∀ P, E (aux_sym_47 φ P) = E P
  card : E.aux_sym_377 = s
  deg : d + 2 = 2 * aux_sym_2928 L K + s
  aux_sym_940 : 0 < d

end AuxStruct209

def algHomDef_62 (p : ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (_ : Frame L K) (_ : AuxNs84 L K)
    (_ : K ≃ₐ[L] K) (_ : ℕ) (_ : L) (_ _ : ℕ), Prop) : Prop :=
  ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [AuxNs699 L K] (X : Frame L K) (E : AuxNs84 L K) (φ : K ≃ₐ[L] K)
    (e : ℕ) (ζ : L) (d s : ℕ), aux_sym_126 X E φ e ζ d s → p L K X E φ e ζ d s

section AuxNs5357
variable {L : Type} [Field L]

structure AuxNs120 (S : AuxNs5357 L) where
  I : S.AuxNs199 S
  Φ : (∀ i, S.K i) ≃ₐ[L] (∀ i, S.K i)
  π : Equiv.Perm S.aux_sym_10325
  map : ∀ f i, Φ f (I.π i) = I.φ i (f i)
  aux_sym_1028 : ∀ β, π β = I.aux_sym_1028 β
  aux_sym_2786 : ∀ β, π (S.aux_sym_2786 β) = S.aux_sym_2786 (π β)

namespace AuxNs120
variable {S : AuxNs5357 L} (G : AuxNs120 S)

def σ : Equiv.Perm S.ι := G.I.π

def T : End L (∀ i, S.K i) :=
  LinearMap.mulRight L ((fun i => (S.X i).D (G.Φ (fun j => (S.X j).x) i)) ^ 2) ∘ₗ G.Φ.toLinearMap

def aux_sym_6738 (k : ℕ) (i : S.ι) (φ : S.K i ≃ₐ[L] S.K i) : Prop :=
  (G.σ ^ k) i = i ∧ (∀ f, (G.Φ ^ k) f i = φ (f i)) ∧ ∀ P, (G.π ^ k) ⟨i, P⟩ = ⟨i, aux_sym_47 φ P⟩

def aux_sym_34 (i : S.ι) : Prop := G.aux_sym_6738 1 i 1

def aux_sym_864 : Finset S.aux_sym_10325 := S.aux_sym_1207.filter fun β => G.π β ≠ β ∧ G.π β ≠ S.aux_sym_3399 β

def A (e : ℕ) (ζ : L) : ℝ := submoduleSumDef e ζ G.T (S.aux_sym_4509 2 0)

end AuxNs120

def aux_decl_365 (S : AuxNs5357 L) (i : S.ι) : Submodule L (∀ i, S.K i) :=
  ((S.X i).R 2 (S.aux_sym_5043 i)).map (LinearMap.single L S.K i)

def aux_sym_3447 (S : AuxNs5357 L) (e : ℕ) (lam : S.aux_sym_10325 → ℕ) (β : S.aux_sym_10325) : ℝ := ((lam β + lam (S.aux_sym_3399 β) : ℕ) : ℝ) / e

structure AuxStruct29 (S : AuxNs5357 L) (G : AuxNs120 S) (e : ℕ) (ζ : L) (lam : S.aux_sym_10325 → ℕ) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  aux_sym_1380 : S.auxDef_3918
  conn : S.AuxNs4271
  pow : G.Φ ^ e = 1
  len : ∀ β ∈ S.aux_decl_114, 0 < lam β ∧ lam (G.π β) = lam β
  edge : ∀ β ∈ S.aux_decl_114, ∀ k φ φ', (G.π ^ k) β = β → G.aux_sym_6738 k β.1 φ → G.aux_sym_6738 k (S.aux_sym_2786 β).1 φ' →
    aux_sym_7321 φ β.2 * aux_sym_7321 φ' (S.aux_sym_2786 β).2 = ζ ^ (k * lam β)

def AuxNs6799 (S : AuxNs5357 L) (l : S.aux_sym_10325 → ℝ) (p : ℝ) : Prop :=
  (∃ τ : S.aux_sym_10325 → ℝ, (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ (∀ i, ∑ β ∈ S.aux_sym_1207 with β.1 = i, τ β ≤ S.d i) ∧
    p ≤ ∑ β ∈ S.aux_sym_1207, (2 * τ β - τ β ^ 2) * l β / 2) ∨
  ∃ β ∈ S.aux_sym_1207, aux_sym_2928 L (S.K β.1) = 1 ∧ S.d β.1 = 1 ∧ p ≤ 4 * l β

end AuxNs5357

def auxDef_11229 (p : ∀ (L : Type) [Field L] (S : AuxNs5357 L) (_ : AuxNs120 S) (_ : ℕ) (_ : L) (_ : S.aux_sym_10325 → ℕ), Prop) : Prop :=
  ∀ (L : Type) [Field L] (S : AuxNs5357 L) (G : AuxNs120 S) (e : ℕ) (ζ : L) (lam : S.aux_sym_10325 → ℕ), AuxStruct29 S G e ζ lam → p L S G e ζ lam

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

def aux_sym_369 (C : AuxNs409 L F t) (γ : Ω ≃ₐ[C.N.1] Ω) : AuxNs1877 Ω F F := ⟨C.ρ γ, γ.toRingEquiv, C.aux_sym_1933 γ⟩

structure aux_sym_22 {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) (j : AuxNs1877 Ω F F) (G : AuxNs120 S) (k : ℕ) : Prop where
  v : ∀ i f, M.v ((G.σ ^ k) i) (j.σ f) = M.v i f
  red : ∀ i i' f (y : ∀ i, S.K i), (G.σ ^ k) i = i' → M.v i f ≤ 1 → y i = M.red i f →
    (G.Φ ^ k) y i' = M.red i' (j.σ f)
  cls : ∀ β x, M.Over (x.aux_sym_166 j) ((G.π ^ k) β) ↔ M.Over x β

def auxDef_3171 (C : AuxNs409 L F t) (b : aux_sym_3292 L t) {S : AuxNs5357 L} (M : AuxStruct121 Ω F S) (N' : AuxNs345 L t) : Prop :=
  ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.AuxNs3684 γ b → (∀ a ∈ N'.1, γ a = a) →
    ∀ i f, M.v i (C.ρ γ f) = M.v i f ∧ (M.v i f ≤ 1 → M.v i (C.ρ γ f - f) < 1)

structure AuxNs5212 (N N' : AuxNs345 L t) (b : aux_sym_3292 L t) (e : ℕ) (u : Ω) (ζ : L) (γ : Ω ≃ₐ[N.1] Ω) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  size : 0 < aux_sym_6360 (b.1 u) ∧ e * aux_sym_6360 (b.1 u) = b.aux_sym_303 N
  aux_sym_8187 : b.AuxNs3684 γ b
  aux_sym_10938 : γ u = algebraMap L Ω ζ * u
  pow : ∀ a ∈ N'.1, (γ ^ e) a = a
  int : ∀ a ∈ N'.1, ∃ n : ℤ, aux_sym_6360 (b.1 a) = n * aux_sym_6360 (b.1 u)
  gen : ∀ γ' : Ω ≃ₐ[N.1] Ω, b.AuxNs3684 γ' b → ∃ j : ℕ, ∀ a ∈ N'.1, γ' a = (γ ^ j) a

structure AuxNs464 (C : AuxNs409 L F t) (b : aux_sym_3292 L t) {r : ℕ} (q : Fin r → F) (c : Fin r → Ω) : Prop where
  span : Submodule.span Ω (Set.range q) = C.X.R 2 0
  inv : ∀ γ j, C.ρ γ (q j) = q j
  on : AuxNs3290 b.1 (C.ν 2 b) fun j => c j • q j
  size : ∀ j, 0 ≤ aux_sym_6360 (b.1 (c j)) ∧ aux_sym_6360 (b.1 (c j)) < b.aux_sym_303 C.N

def aux_decl_273 (N : AuxNs345 L t) (b : aux_sym_3292 L t) : ℝ := 1 - b.aux_sym_303 N + 2 * min 0 (aux_sym_6360 (b.1 t))

def aux_sym_211 (X : Frame Ω F) {r : ℕ} (a₀ : Derivation ℤ F F) (a : Fin r → Derivation ℤ F F) (e : Fin (r + 1) → F) : Ω :=
  (Matrix.of fun i j => aux_sym_1211 X (Matrix.vecCons a₀ a i) (e j)).det

def aux_sym_3781 (C : AuxNs409 L F t) {r : ℕ} (a₀ : Derivation ℤ F F) (a : Fin r → Derivation ℤ F F) (e : Fin (r + 1) → F)
    (b : aux_sym_3292 L t) : ℝ := aux_sym_6360 (aux_sym_10069 Ω (C.ν 2 b) e) - aux_sym_6360 (b.1 (aux_sym_211 C.X a₀ a e)) - aux_decl_273 C.N b

def auxDef_3411 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (t : Ω)
    (_ : AuxNs409 L F t) (_ : aux_sym_3292 L t) (S : AuxNs5357 L), AuxStruct121 Ω F S → Prop) : Prop :=
  auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ (b : aux_sym_3292 L t) (S : AuxNs5357 L) (M : AuxStruct121 Ω F S), AuxNs6188 C.X b.1 M →
    S.auxDef_3918 → C.AuxNs5301 b M → p L Ω F t C b S M

def derivationDef_70 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (t : Ω)
    (_ : AuxNs409 L F t) (r : ℕ) (_ : Derivation ℤ Ω Ω) (_ : Fin r → Derivation ℤ Ω Ω) (_ : Derivation ℤ F F),
    (Fin r → Derivation ℤ F F) → Prop) : Prop :=
  auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, DerivationAlgHomCardStruct C d₀ d a₀ a →
    p L Ω F t C r d₀ d a₀ a

end aux_sym_5167.AuxNs6291.AuxNs3879
