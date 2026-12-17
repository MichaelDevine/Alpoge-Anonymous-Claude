import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyDefs9
import Proofs.Convex.ConvexIntermediateFieldMatrix

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix IsLocalRing
open aux_sym_7836 (AuxNs4060 aux_sym_10647 Eqv aux_sym_4062)
open Lie (AuxNs120 aux_sym_1028)
variable {n l : ℕ} (H : AuxNs4060 n l) {R : Type} [CommRing R]

structure Std : Prop where
  aux_sym_9261 : (aux_sym_9261 H.L ℚ).det ≠ 0
  aux_sym_8728 : ∀ i, H.wt i ≠ 0 → ad H.L ℤ (Pi.single i 1) ^ 3 = 0
  base : (∀ k, ∃ i, H.wt i = Pi.single k 1) ∧ ∀ i, 0 ≤ H.wt i ∨ H.wt i ≤ 0
  rank : (Finset.univ.filter fun i => H.wt i = 0).card = l
def x (i : Fin n) (a : R) : aux_sym_5046 n R :=
  1 + a • ad H.L R (Pi.single i 1) + (Ring.inverse 2 * a ^ 2) • ad H.L R (Pi.single i 1) ^ 2
abbrev AuxStruct24 (l : ℕ) := AddSubgroup (Fin l → ℤ)
variable (Λ : AuxStruct24 l) (A : Subring R)
def T : Submonoid (aux_sym_5046 n R) := .closure {g | ∃ (ν : Fin l → ℤ) (u : Rˣ), u.1 ∈ A ∧ u⁻¹.1 ∈ A ∧ g = H.aux_sym_9569 ν u}
def U (Ψ : Set (Fin l → ℤ)) : Submonoid (aux_sym_5046 n R) := .closure {g | ∃ i, H.wt i ≠ 0 ∧ H.wt i ∈ Ψ ∧ ∃ a ∈ A, g = x H i a}
def G : Submonoid (aux_sym_5046 n R) := T H A ⊔ U H A Λ
def aux_sym_10408 (ν : Fin l → ℤ) : Submonoid (aux_sym_5046 n R) := U H A {v | v ∈ Λ ∧ 0 < v ⬝ᵥ ν}
def N : Set (aux_sym_5046 n R) := {g | g ∈ G H Λ A ∧ ∀ j, H.wt j ≠ 0 → ∃ i, ∀ i', i' ≠ i → g i' j = 0}
def aux_sym_1389 (ν : Fin l → ℤ) : AuxStruct24 l := Λ ⊓ (AddMonoidHom.mk' (· ⬝ᵥ ν) fun a b => add_dotProduct a b ν).ker
def lead (ν : Fin l → ℤ) (g : aux_sym_5046 n R) : R := (g.submatrix (fun i : {i // 0 ≤ H.wt i ⬝ᵥ ν} => i.1) fun i => i.1).det
def AuxStruct67 (v : aux_sym_3583 n R) : Prop := ∀ i, H.wt i ≠ 0 → v i = 0
def AuxNs149 (c : ℕ) (A : Subring R) : Prop := ∃ b ∈ A, b * c.factorial = 1
def idealDef {F : Type} [Field F] (O : ValuationSubring F) (ϖ : Fˣ) : Prop :=
  IsNoetherianRing O ∧ ∃ h : ϖ.1 ∈ O, maximalIdeal O = Ideal.span {⟨ϖ.1, h⟩}
def idealDef_9 (I : Ideal R) (g h : aux_sym_5046 n R) : Prop := ∀ i j, (g - h) i j ∈ I
def AuxNs366 (P : ∀ {n l : ℕ}, AuxNs4060 n l → ℕ → AuxStruct24 l → Prop) : Prop := ∀ n l (H : AuxNs4060 n l), Std H → ∃ c, 0 < c ∧ ∀ Λ, P H c Λ

def detDef_9 : Prop := ∀ n (L : MatrixSumStruct n), Lie.AuxStruct11 L → (aux_sym_9261 L ℚ).det ≠ 0 →
  (∀ i, (L.c i).IsDiag ∨ L.c i ^ 3 = 0) → ∃ (l : ℕ) (H : AuxNs4060 n l), H.L = L ∧ Std H
def auxDef_3761 : Prop := AuxNs366 fun H c Λ => ∀ (R : Type) [CommRing R] (A : Subring R), AuxNs149 c A → H.K A = G H ⊤ A ∧
  (∀ g ∈ G H Λ A, AuxNs120 H.L g ∧ (∀ i j, g i j ∈ A) ∧ ∃ g' ∈ G H Λ A, g * g' = 1) ∧ ∀ i, H.wt i ≠ 0 →
    (∀ a b : R, x H i a * x H i b = x H i (a + b)) ∧ (∃ j, H.wt i + H.wt j = 0) ∧
    (∀ ν (u : Rˣ) (a : R), H.aux_sym_9569 ν u * x H i a = x H i ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) * a) * H.aux_sym_9569 ν u) ∧ ∀ j, H.wt j ≠ 0 →
      (H.wt i + H.wt j ≠ 0 → ∀ a ∈ A, ∀ b ∈ A, ∃ y ∈ U H A {v | ∃ p q : ℕ, v = (p + 1) • H.wt i + (q + 1) • H.wt j},
        x H i a * x H j b = x H j b * x H i a * y) ∧
      (H.wt i + H.wt j = 0 → ∃ (m : ℤ) (ν : _), m ∣ c.factorial ∧ H.wt i ⬝ᵥ ν = 2 ∧ ∀ (a b : R) (u : Rˣ),
        2 * u.1 = 2 + m * a * b → x H i a * x H j b = x H j (b * u⁻¹.1) * H.aux_sym_9569 ν u * x H i (a * u⁻¹.1))
def auxDef_6783 : Prop := AuxNs366 fun H c Λ => ∀ (R : Type) [CommRing R] (A : Subring R), AuxNs149 c A → ∀ ν (s : List _), s.Nodup →
  (∀ i, i ∈ s ↔ H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν) → ∀ g ∈ aux_sym_10408 H Λ A ν, ∃! a : _ → R, (∀ i, a i ∈ A) ∧ (∀ i, i ∉ s → a i = 0) ∧
    g = (s.map fun i => x H i (a i)).prod
def auxDef_10264 : Prop := AuxNs366 fun H c Λ => ∀ (R : Type) [CommRing R], AuxNs149 c (⊤ : Subring R) → ∀ ν (g : aux_sym_5046 _ R), AuxNs120 H.L g →
  (IsUnit (lead H ν g) ↔ ∃ u ∈ aux_sym_10408 H ⊤ (⊤ : Subring R) (-ν), ∃ u' ∈ aux_sym_10408 H ⊤ (⊤ : Subring R) ν, ∃ m, AuxNs120 H.L m ∧ g = u * m * u' ∧
    ∀ i j, (H.wt i ⬝ᵥ ν).sign ≠ (H.wt j ⬝ᵥ ν).sign → m i j = 0) ∧
  (IsLocalRing R → g ∈ G H Λ (⊤ : Subring R) → IsUnit (lead H ν g) →
    ∃ u ∈ aux_sym_10408 H Λ (⊤ : Subring R) (-ν), ∃ u' ∈ aux_sym_10408 H Λ (⊤ : Subring R) ν, ∃ m ∈ G H (aux_sym_1389 Λ ν) (⊤ : Subring R), g = u * m * u')
def subringFinsetCardDef : Prop := AuxNs366 fun H c Λ => ∀ (k : Type) [Field k], AuxNs149 c (⊤ : Subring k) →
  (∀ g ∈ G H Λ (⊤ : Subring k), ∃ u ∈ aux_sym_10408 H Λ (⊤ : Subring k) 1, ∃ w ∈ N H Λ (⊤ : Subring k), ∃ u' ∈ aux_sym_10408 H Λ (⊤ : Subring k) 1, g = u * w * u') ∧
  (∀ w ∈ N H Λ (⊤ : Subring k), ∀ w' ∈ N H Λ (⊤ : Subring k), ∀ u ∈ aux_sym_10408 H Λ (⊤ : Subring k) 1, ∀ u' ∈ aux_sym_10408 H Λ (⊤ : Subring k) 1, u * w = w' * u' → w = w') ∧
  ∃ 𝒩 : Finset (aux_sym_5046 _ k), 𝒩.card ≤ c ∧ ↑𝒩 ⊆ N H Λ (⊤ : Subring k) ∧ ∀ w ∈ N H Λ (⊤ : Subring k), ∃ w₀ ∈ 𝒩, ∃ t ∈ T H (⊤ : Subring k), w = w₀ * t
def auxDef_11238 : Prop := AuxNs366 fun H c _ => ∃ 𝒟 : Finset (aux_sym_5046 _ ℤ), (∀ δ ∈ 𝒟, ∀ i j, δ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1) ∧
  ∀ (R : Type) [CommRing R] [IsLocalRing R], AuxNs149 c (⊤ : Subring R) → ∀ g : aux_sym_5046 _ R,
    AuxNs120 H.L g ↔ ∃! δ, δ ∈ 𝒟 ∧ ∃ k ∈ H.K (⊤ : Subring R), (c.factorial : R) • g = δ.map (Int.cast : ℤ → R) * k
def subringDef_31 : Prop := AuxNs366 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), AuxNs149 c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ((∀ i j, g i j ∈ O) → g ∈ G H Λ O.toSubring) ∧
    ∃ u ∈ aux_sym_10408 H Λ (⊤ : Subring F) 1, ∃ t ∈ T H (⊤ : Subring F), ∃ k ∈ G H Λ O.toSubring, g = u * t * k
def auxDef_11512 : Prop := AuxNs366 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, idealDef O ϖ → AuxNs149 c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ∃! ν, (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ ν) ∧
    ∃ k ∈ G H Λ O.toSubring, ∃ k' ∈ G H Λ O.toSubring, g = k * H.aux_sym_9569 ν ϖ * k'
def listProdDef_5 : Prop := AuxNs366 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ), ϖ.1 ∈ O → AuxNs149 c O.toSubring →
  ∀ ν, ∀ k ∈ G H Λ O.toSubring, H.aux_sym_9569 (-ν) ϖ * k * H.aux_sym_9569 ν ϖ ∈ G H Λ O.toSubring → ∃ s : List (_ × F), s.length ≤ c ∧
    (∀ p ∈ s, H.wt p.1 ≠ 0 ∧ H.wt p.1 ∈ Λ ∧ p.2 ∈ O ∧ (ϖ ^ (-(H.wt p.1 ⬝ᵥ ν)) : Fˣ) * p.2 ∈ O) ∧
      ∃ t ∈ T H O.toSubring, k = (s.map fun p => x H p.1 p.2).prod * t
def aux_sym_3096 : Prop := AuxNs366 fun H c _ => ∀ (R : Type) [CommRing R] (A : Subring R), AuxNs149 c A →
  (∀ g ∈ H.K A, ∃ t ∈ T H A, ∃ e ∈ U H A Set.univ, g = t * e) ∧ ∀ t ∈ T H A, t ^ c ∈ U H A Set.univ
def AuxNs539 : Prop := AuxNs366 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ (q : ℕ), idealDef O ϖ → AuxNs149 c O.toSubring →
  0 < q → Nat.card (ResidueField O) = q → ∀ ν (s : Finset _), (∀ i, i ∈ s ↔ H.wt i ∈ Λ) → ∃ m : ℕ,
    Set.encard {S : Set (aux_sym_5046 _ F) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.aux_sym_9569 ν ϖ * ·) '' G H Λ O.toSubring} = m ∧
      q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat ≤ m ∧ m ≤ c * q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat
def aux_sym_8344 : Prop := AuxNs366 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), AuxNs149 c O.toSubring → ∀ d ∈ O,
  ∀ η ∈ T H (⊤ : Subring F), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∃ b ∈ O, b * (η i i - 1) = d) → ∀ g ∈ G H Λ (⊤ : Subring F),
    ∀ k ∈ G H Λ O.toSubring, η * g = g * k → ∃ t ∈ T H (⊤ : Subring F), ∀ i j, d ^ c * (t * g) i j ∈ O ∧ d ^ c * (t * g)⁻¹ i j ∈ O

def auxDef_9754 : Prop := AuxNs366 fun H c Λ => ∀ (O : Type) [CommRing O] (I : Ideal O) [IsAdicComplete I O] [IsLocalRing O],
  AuxNs149 c (⊤ : Subring O) → (∀ t₀ ∈ T H (⊤ : Subring O), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) →
    ∀ g ∈ G H Λ (⊤ : Subring O), idealDef_9 I g t₀ → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ t ∈ T H (⊤ : Subring O), idealDef_9 I k 1 ∧ k * g = t * k) ∧
  ∀ y₀ y : aux_sym_3583 _ O, AuxStruct67 H y₀ → (∀ i, H.wt i ≠ 0 → IsUnit (ad H.L O y₀ i i)) → (∀ i, (y - y₀) i ∈ I) →
    ∃ k ∈ H.K (⊤ : Subring O), idealDef_9 I k 1 ∧ AuxStruct67 H (k *ᵥ y)
def aux_sym_8373 : Prop := AuxNs366 fun H c Λ => ∀ (k : Type) [Field k] [IsAlgClosed k], AuxNs149 c (⊤ : Subring k) →
  (∀ g ∈ G H Λ (⊤ : Subring k), ∃ h ∈ G H Λ (⊤ : Subring k), ∃ t ∈ T H (⊤ : Subring k), ∃ u ∈ aux_sym_10408 H Λ (⊤ : Subring k) 1, h * g = t * u * h ∧ t * u = u * t) ∧
  (∀ y : aux_sym_3583 _ k, Module.End.IsSemisimple (toLin' (ad H.L k y)) → ∃ h ∈ H.K (⊤ : Subring k), AuxStruct67 H (h *ᵥ y)) ∧
  ∀ t ∈ T H (⊤ : Subring k), ∀ t' ∈ T H (⊤ : Subring k), ∀ h ∈ G H Λ (⊤ : Subring k), h * t = t' * h → ∃ w ∈ N H Λ (⊤ : Subring k), w * t = t' * w
def auxDef_5027 : Prop := ∀ n (L : MatrixSumStruct n) (K : Type) [Field K] [CharZero K], (aux_sym_9261 L ℚ).det ≠ 0 → ∀ g : aux_sym_5046 n K, AuxNs120 L g →
  ∃ (s : aux_sym_5046 n K) (e h f : aux_sym_3583 n K), AuxNs120 L s ∧ Module.End.IsSemisimple (toLin' s) ∧ s ∈ Algebra.adjoin K {g} ∧
    IsNilpotent (ad L K e) ∧ g = s * IsNilpotent.exp (ad L K e) ∧ s *ᵥ e = e ∧ s *ᵥ f = f ∧ aux_sym_1028 L K e f = h ∧
    aux_sym_1028 L K h e = (2 : K) • e ∧ aux_sym_1028 L K h f = -((2 : K) • f)
def subringISupDef : Prop := AuxNs366 fun H _ _ => ∀ (K : Type) [Field K] [CharZero K] (h : aux_sym_3583 _ K),
  ⨆ j : ℤ, Module.End.eigenspace (toLin' (ad H.L K h)) j = ⊤ →
    ∃ k ∈ H.K (⊤ : Subring K), ∃ ν, ad H.L K (k *ᵥ h) = diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : K)
def auxDef_4223 : Prop := AuxNs366 fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
  [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (σ : O →+* O) (q : ℕ) (θ : aux_sym_5046 _ O), 2 ≤ q →
  AuxNs149 c (⊤ : Subring O) → (∀ a, σ a - a ^ q ∈ maximalIdeal O) → AuxNs120 H.L θ →
  (∀ i j, θ i j ≠ 0 → (H.wt i ∈ Λ ↔ H.wt j ∈ Λ)) → ∀ g ∈ G H Λ (⊤ : Subring O), ∃ h ∈ G H Λ (⊤ : Subring O), h * g * θ = θ * h.map σ
def auxDef_3080 : Prop := AuxNs366 fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  [IsAlgClosed (ResidueField O)] (τ : O →+* O) (e : ℕ) (ζ : Oˣ), AuxNs149 c (⊤ : Subring O) → IsUnit (e : O) →
  IsPrimitiveRoot (residue O ζ) e → ζ ^ e = 1 → τ ^ e = 1 → (∀ a, τ a - a ∈ maximalIdeal O) → ∀ g ∈ G H Λ (⊤ : Subring O),
    ((List.range e).map fun j => g.map (τ ^ j : O →+* O)).prod = 1 → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ ν, k * g = H.aux_sym_9569 ν ζ * k.map τ
def auxDef_8262 : Prop := AuxNs366 fun H c Λ => ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [ExpChar k p], c < p →
  ∀ S ≤ G H Λ (⊥ : Subring k), (∀ w ∈ N H Λ (⊥ : Subring k), ∃ h ∈ G H Λ (⊤ : Subring k), (∃ t ∈ T H (⊤ : Subring k), h.map (frobenius k p) = h * w * t) ∧
    ∀ g ∈ G H Λ (⊥ : Subring k), (∃ t ∈ T H (⊤ : Subring k), g * h = h * t) → g ∈ S) → S = G H Λ (⊥ : Subring k)
def auxDef_9268 : Prop := AuxNs366 fun H c Λ => ∀ (p : ℕ) [Fact p.Prime], c < p → ∀ S ≤ G H Λ (⊤ : Subring ℤ_[p]), T H (⊤ : Subring ℤ_[p]) ≤ S →
  (∀ g ∈ G H Λ (⊤ : Subring ℤ_[p]), ∃ s ∈ S, idealDef_9 (Ideal.span {(p : ℤ_[p])}) g s) →
    ∀ g ∈ G H Λ (⊤ : Subring ℤ_[p]), ∀ j : ℕ, ∃ s ∈ S, idealDef_9 (Ideal.span {(p : ℤ_[p]) ^ j}) g s
def auxDef_10987 : Prop := AuxNs366 fun H c _ => ∃ 𝒬 : Finset (MvPolynomial _ ℤ), ∀ (k : Type) [Field k], AuxNs149 c (⊤ : Subring k) →
  (∀ P ∈ 𝒬, ∀ g ∈ H.K (⊤ : Subring k), ∀ y, MvPolynomial.aeval (g *ᵥ y) P = MvPolynomial.aeval y P) ∧ ∀ y y' : aux_sym_3583 _ k,
    AuxStruct67 H y → AuxStruct67 H y' → (∀ P ∈ 𝒬, MvPolynomial.aeval y P = MvPolynomial.aeval y' P) → ∃ w ∈ N H ⊤ (⊤ : Subring k), y' = w *ᵥ y
def subgroupComplexDef_11 : Prop := ∀ n, ∃ c : ℕ, ∀ S : Subgroup (GL (Fin n) ℂ), Finite S → ∃ B : Subgroup S, B.Normal ∧ B.index ≤ c ∧
  ∀ a ∈ B, ∀ b ∈ B, a * b = b * a

def aux_sym_1505 (D : AuxStruct54) {r : ℕ} [Fact r.Prime] (P : Matrix (Fin D.n) (Fin n) ℚ_[r]) : Prop := P.rank = n ∧
  (∀ y, P * ad H.L ℚ_[r] y = ad D.L ℚ_[r] (P *ᵥ y) * P) ∧ ∀ a y, ∃ y', ad D.L ℚ_[r] a *ᵥ P *ᵥ y = P *ᵥ y'
def aux_sym_3254 (D : AuxStruct54) (r M : ℕ) : Set (aux_sym_5046 D.n ℚ) := {α | D.Hom D α ∧ (∃ j, aux_sym_10647 (r ^ j) α) ∧ Eqv r M α 1}
def aux_sym_9564 : Prop := ∀ (D : AuxStruct54) (M : ℕ) (K : Type) [Field K] [CharZero K], 0 < M →
  (∀ a, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ aux_sym_8218 a = 0) → a = 0) → ∀ W : Submodule K (aux_sym_3583 D.n K),
    (∀ γ ∈ D.aux_sym_5807 M, ∀ a ∈ W, γ.1.map (Int.cast : ℤ → K) *ᵥ a ∈ W) → ∀ b, ∀ a ∈ W, ad D.L K b *ᵥ a ∈ W
def aux_sym_8085 : Prop := AuxNs366 fun H c _ => ∀ (D : AuxStruct54) (r : ℕ) [Fact r.Prime] P, c < r → aux_sym_1505 H D (r := r) P →
  (∀ a, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ aux_sym_8218 a = 0) → a = 0) → ∀ M, 0 < M → M.Coprime r → ∀ i, H.wt i ≠ 0 → ∀ (a : ℚ_[r]) (ε : ℝ),
    0 < ε → ∃ α ∈ aux_sym_3254 D r M, ∀ j j', ‖(α j j' : ℚ_[r]) - (1 + a • ad D.L ℚ_[r] (Pᵀ i) +
      (a ^ 2 / 2) • ad D.L ℚ_[r] (Pᵀ i) ^ 2 : aux_sym_5046 D.n ℚ_[r]) j j'‖ < ε
def aux_sym_8087 : Prop := AuxNs366 fun {n _} H c _ => ∀ (D : AuxStruct54) (r : ℕ) [Fact r.Prime] P, c < r → aux_sym_1505 H D (r := r) P → n = D.n →
  ∀ M, 0 < M → M.Coprime r → ∃ s : Finset (aux_sym_5046 D.n ℚ), ↑s ⊆ aux_sym_3254 D r M ∧ ∀ Y ∈ D.pp D.y₀, ∀ (F : Finset (aux_sym_3583 D.n ℝ)) (ε : ℝ),
    ↑F ⊆ D.X → 0 < ε → ∃ α ∈ Submonoid.closure (↑s ∪ {α | ∃ γ ∈ D.aux_sym_5807 M, α = aux_sym_7836.aux_sym_3395 γ.1} : Set (aux_sym_5046 D.n ℚ)),
      ∀ y ∈ F, ‖aux_sym_4062 α *ᵥ y - NormedSpace.exp (ad D.L ℝ Y) *ᵥ y‖ < ε
def mvpolyEvalDef_46 : Prop := ∀ (Δ 𝒢 : Type) [Group Δ] [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [ConnectedSpace 𝒢]
  (ι : Δ →* 𝒢), DenseRange ι → ∀ (K : Type) [Field K] m (f : Δ →* aux_sym_5046 m K) (V : Set 𝒢), IsOpen V → V.Nonempty →
    ∀ Q : MvPolynomial (Fin m × Fin m) K, (∀ δ, ι δ ∈ V → MvPolynomial.eval (fun i => f δ i.1 i.2) Q = 0) →
      ∀ δ, MvPolynomial.eval (fun i => f δ i.1 i.2) Q = 0
def submoduleRingHomComplexDef_2 : Prop := ∀ n (L : MatrixSumStruct n), ∀ J ∈ aux_sym_8060 L, ∀ E r A (P : Lie.AuxNs2409 L J E (r := r) A ⊤), Lie.aux_sym_3590 E → P.aux_sym_142 →
  ∃ J' ∈ aux_sym_94 L J, ∃ P' : Lie.AuxNs2409 L J' E A ⊤, P'.aux_sym_142 ∧ P'.μ = P.μ ∧ ∀ (v : Fin r → ℤ) (e : aux_sym_3583 n ℂ), Lie.AuxNs153 A v →
    (∃ j, Odd ((v ᵥ* A) j)) → (∀ i, e i ∈ E) → (∀ j, aux_sym_1028 L ℂ (aux_sym_1028 L ℂ (P'.e j) (P'.f j)) e = (v ᵥ* A) j • e) →
    ∀ a : aux_sym_3583 n ℚ, (fun i => (a i : ℂ)) ∈ Submodule.span ℂ {z | ∃ σ : ℂ ≃+* ℂ, z = σ ∘ e ∨ z = σ ∘ aux_sym_1028 L ℂ e (star e)} →
      IsNilpotent (ad L ℚ a) → a = 0
def auxDef_1980 : Prop := aux_sym_9564 → auxDef_3761 → auxDef_9754 → aux_sym_8085
def auxDef_3227 : Prop := aux_sym_9564 → auxDef_9754 → Lie.aux_sym_8163 → aux_sym_8087

end aux_sym_6671.aux_sym_5566
