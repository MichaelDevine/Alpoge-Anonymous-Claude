module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinear1310
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinear2358
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinear1214

@[expose] public section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs58

open MvPolynomial

def Bounded2 (s : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ s ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ s

variable {g M : ℕ}

def PolynomialRingsNs958 (s : ℕ) {ι D : Type} (H : Set D) (F : ι → D → ℂ) : Prop :=
  ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ Bounded2 s P ∧ ∀ d ∈ H, aeval (fun i => F i d) P = 0

def PolynomialRingsNs1654 (s M k : ℕ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop := ∀ f : Frame g M,
  PolynomialRingsNs958 s {d : ℂ × Matrix (Fin g) (Fin g) ℂ | Siegel d.2} fun (o : Option (Option (matrixDef_580 g))) d =>
    o.elim (d.1 ^ k * u d.2) fun i => d.1 * matrixDef_668 M d.2 (f i)

def IsIdealMatrixNormExistsPred (g M s : ℕ) : Prop := (∀ a : CoreArithmeticNs3768 g M, PolynomialRingsNs1654 s M 1 fun τ => matrixDef_668 M τ a) ∧
  (∀ f : Frame g M, PolynomialRingsNs1654 s M (abelianHeightsDef_282 g) fun τ => matrixDetMatrixDef_8 M τ f) ∧
  (∀ E : Fin g → CoreArithmeticNs3768 g M, PolynomialRingsNs1654 s M (g + 2) fun τ => matrixDetMatrixDef_14 M τ E) ∧
  ∀ (f : Frame g M) (c : Fin (g + 2) → CoreArithmeticNs3768 g M),
    PolynomialRingsNs958 s {d : (ℂ × ℂ) × Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | Siegel d.2.1}
      (Sum.elim (fun i d => d.1.1 * matrixDef_668 M d.2.1 (f i)) fun j d => d.1.2 * matrixDef_362 M d.2.1 d.2.2 (c j))

def IsPolynomialRingsLtPred86 (M₀ G : ℕ → ℕ) : Prop :=
  ∀ g, 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → IsIdealMatrixNormExistsPred g M (G (g + M))

def PolynomialRingsNs1810 (g M C : ℕ) : Prop :=
  ∀ (d : ℕ) (F : combinatoricsGraphDef_64 g), F ∈ submoduleAbsDef_6 g M d →
    (∀ (Γ : MatrixLinearNs1210 g M) (G : combinatoricsGraphDef_64 g), G ∈ submoduleAbsDef_6 g M d → Γ.matrixLinearDef_40 G = F →
      ∀ m, sumDef_322 m ≤ (C : ℤ) * (d + 1) → matrixLinearDef_1414 M d m G = 0) → F = 0

def IsPolynomialRingsLtPred80 (level : ℕ → ℕ) (slope : ℕ → ℕ → ℕ) : Prop :=
  ∀ g, 0 < level g ∧ 4 ∣ level g ∧ ∀ M, 0 < M → level g ∣ M → PolynomialRingsNs1810 g M (slope g M)

abbrev ZmodStruct58 (g M : ℕ) : Type :=
  Equiv.Perm (CoreArithmeticNs3768 g M) × (CoreArithmeticNs3768 g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) × ZMod (8 * M ^ 2)

def finrankDef_26 (g : ℕ) : ℕ := g * (g + 1) / 2

def polynomialRingsDef_1200 (g M : ℕ) : ℕ := (M ^ (2 * g)).factorial * (8 * M ^ 2) ^ (M ^ (2 * g)) * (8 * M ^ 2) ^ 2

def polynomialRingsDef_522 (g M r k C : ℕ) : ℕ := 2 * polynomialRingsDef_1200 g M * (8 * M ^ 2) * (3 * C * k * r) ^ finrankDef_26 g

def polynomialRingsDef_290 (g M r k C : ℕ) : ℕ := r * k * (polynomialRingsDef_522 g M r k C - 1)

def polynomialRingsDef_1148 (g M r k H E C : ℕ) : ℕ :=
  2 ^ (finrankDef_26 g * r) * (2 ^ finrankDef_26 g * H) ^ polynomialRingsDef_290 g M r k C *
    (C * (polynomialRingsDef_290 g M r k C + 1) + 1) ^ ((E + finrankDef_26 g) * polynomialRingsDef_290 g M r k C + finrankDef_26 g * r)

def polynomialRingsDef_920 (g M r k H E C : ℕ) : ℕ :=
  polynomialRingsDef_522 g M r k C ^ (r - 1) * polynomialRingsDef_522 g M r k C ^ (r - 1) * (polynomialRingsDef_1148 g M r k H E C + 1)

def polynomialRingsDef_208 (g M k H E C δ : ℕ) : ℕ :=
  polynomialRingsDef_290 g M (finrankDef_26 g + 2) k C +
    polynomialRingsDef_920 g M (finrankDef_26 g + 2) k H E C * δ ^ polynomialRingsDef_290 g M (finrankDef_26 g + 2) k C

def polynomialRingsDef_658 (g : ℕ) : ℕ := g.factorial * 2 ^ ((finrankDef_26 g + g + 1) * (2 * g + 4))

def polynomialRingsDef_820 (g : ℕ) : ℕ := (finrankDef_26 g + 1) * (2 * g + 4)

def polynomialRingsDef_180 (g : ℕ) : ℕ := finrankDef_26 g + 1 + 2 * (g + 1)

def polynomialRingsDef_590 (g : ℕ) : ℕ := (finrankDef_26 g + 1).factorial * 2 ^ ((finrankDef_26 g + g + 1) * (2 * polynomialRingsDef_180 g + 2 * finrankDef_26 g + 4))

def polynomialRingsDef_444 (g : ℕ) : ℕ := (finrankDef_26 g + 1) * (2 * polynomialRingsDef_180 g + 2 * finrankDef_26 g + 4)

def absDef_278 (slope : ℕ → ℕ → ℕ) (g M : ℕ) : ℕ :=
  polynomialRingsDef_208 g M 1 (2 ^ g) 0 (max 1 (slope g M)) 1 +
    polynomialRingsDef_208 g M (polynomialRingsDef_180 g) (polynomialRingsDef_590 g) (polynomialRingsDef_444 g) (max 1 (slope g M)) (M ^ (2 * finrankDef_26 g)) +
    polynomialRingsDef_208 g M (g + 2) (polynomialRingsDef_658 g) (polynomialRingsDef_820 g) (max 1 (slope g M)) (M ^ g) +
    polynomialRingsDef_208 (g + 1) M 1 (2 ^ (g + 1)) 0 (max 1 (slope (g + 1) M)) 1

def polynomialRingsDef_174 (level : ℕ → ℕ) (g : ℕ) : ℕ := level g * level (g + 1)

def sumDef_392 (slope : ℕ → ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ g ∈ Finset.range (t + 2), ∑ M ∈ Finset.range (t + 1), absDef_278 slope g M

end Arithmetic2.AbelianHeights.CoreArithmeticNs58
