import Proofs.ArtinGalois.PolynomialRingsNs1684ArtinGaloisNs2550
import Proofs.MatrixLinear.LieMatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix IsLocalRing
open PolynomialRingsNs1684 (ArtinGaloisNs1828 CoreArithmeticNs3878 Eqv submoduleMatrixMatrixDef_2)
open Lie (MatrixLinearNs34 matrix_linear_le_of_matrix_lem_2)
variable {n l : ℕ} (H : ArtinGaloisNs1828 n l) {R : Type} [CommRing R]

structure Std : Prop where
  matrix_linear_mem_lem_2370 : (matrix_linear_mem_lem_2370 H.L ℚ).det ≠ 0
  convexMeasureDef_696 : ∀ i, H.wt i ≠ 0 → ad H.L ℤ (Pi.single i 1) ^ 3 = 0
  base : (∀ k, ∃ i, H.wt i = Pi.single k 1) ∧ ∀ i, 0 ≤ H.wt i ∨ H.wt i ≤ 0
  rank : (Finset.univ.filter fun i => H.wt i = 0).card = l
def x (i : Fin n) (a : R) : CoreArithmeticNs1920 n R :=
  1 + a • ad H.L R (Pi.single i 1) + (Ring.inverse 2 * a ^ 2) • ad H.L R (Pi.single i 1) ^ 2
abbrev ArtinGaloisFramesNs (l : ℕ) := AddSubgroup (Fin l → ℤ)
variable (Λ : ArtinGaloisFramesNs l) (A : Subring R)
def T : Submonoid (CoreArithmeticNs1920 n R) := .closure {g | ∃ (ν : Fin l → ℤ) (u : Rˣ), u.1 ∈ A ∧ u⁻¹.1 ∈ A ∧ g = H.tensorPower ν u}
def U (Ψ : Set (Fin l → ℤ)) : Submonoid (CoreArithmeticNs1920 n R) := .closure {g | ∃ i, H.wt i ≠ 0 ∧ H.wt i ∈ Ψ ∧ ∃ a ∈ A, g = x H i a}
def G : Submonoid (CoreArithmeticNs1920 n R) := T H A ⊔ U H A Λ
def CoreArithmeticNs3786 (ν : Fin l → ℤ) : Submonoid (CoreArithmeticNs1920 n R) := U H A {v | v ∈ Λ ∧ 0 < v ⬝ᵥ ν}
def N : Set (CoreArithmeticNs1920 n R) := {g | g ∈ G H Λ A ∧ ∀ j, H.wt j ≠ 0 → ∃ i, ∀ i', i' ≠ i → g i' j = 0}
def polynomial_rings_eq_lem_776 (ν : Fin l → ℤ) : ArtinGaloisFramesNs l := Λ ⊓ (AddMonoidHom.mk' (· ⬝ᵥ ν) fun a b => add_dotProduct a b ν).ker
def lead (ν : Fin l → ℤ) (g : CoreArithmeticNs1920 n R) : R := (g.submatrix (fun i : {i // 0 ≤ H.wt i ⬝ᵥ ν} => i.1) fun i => i.1).det
def SchemesCurvesNs156 (v : IsPolynomialRingsEqPred490 n R) : Prop := ∀ i, H.wt i ≠ 0 → v i = 0
def ConvexMeasureSitesNs2 (c : ℕ) (A : Subring R) : Prop := ∃ b ∈ A, b * c.factorial = 1
def IsIdealExistsPred {F : Type} [Field F] (O : ValuationSubring F) (ϖ : Fˣ) : Prop :=
  IsNoetherianRing O ∧ ∃ h : ϖ.1 ∈ O, maximalIdeal O = Ideal.span {⟨ϖ.1, h⟩}
def IsIdealMemPred4 (I : Ideal R) (g h : CoreArithmeticNs1920 n R) : Prop := ∀ i j, (g - h) i j ∈ I
def CoreArithmeticNs186 (P : ∀ {n l : ℕ}, ArtinGaloisNs1828 n l → ℕ → ArtinGaloisFramesNs l → Prop) : Prop := ∀ n l (H : ArtinGaloisNs1828 n l), Std H → ∃ c, 0 < c ∧ ∀ Λ, P H c Λ

def IsDetExistsPred16 : Prop := ∀ n (L : MatrixMatrixSumStruct n), Lie.MatrixLinearNs30 L → (matrix_linear_mem_lem_2370 L ℚ).det ≠ 0 →
  (∀ i, (L.c i).IsDiag ∨ L.c i ^ 3 = 0) → ∃ (l : ℕ) (H : ArtinGaloisNs1828 n l), H.L = L ∧ Std H
def MvpolyPolyStruct108 : Prop := CoreArithmeticNs186 fun H c Λ => ∀ (R : Type) [CommRing R] (A : Subring R), ConvexMeasureSitesNs2 c A → H.K A = G H ⊤ A ∧
  (∀ g ∈ G H Λ A, MatrixLinearNs34 H.L g ∧ (∀ i j, g i j ∈ A) ∧ ∃ g' ∈ G H Λ A, g * g' = 1) ∧ ∀ i, H.wt i ≠ 0 →
    (∀ a b : R, x H i a * x H i b = x H i (a + b)) ∧ (∃ j, H.wt i + H.wt j = 0) ∧
    (∀ ν (u : Rˣ) (a : R), H.tensorPower ν u * x H i a = x H i ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) * a) * H.tensorPower ν u) ∧ ∀ j, H.wt j ≠ 0 →
      (H.wt i + H.wt j ≠ 0 → ∀ a ∈ A, ∀ b ∈ A, ∃ y ∈ U H A {v | ∃ p q : ℕ, v = (p + 1) • H.wt i + (q + 1) • H.wt j},
        x H i a * x H j b = x H j b * x H i a * y) ∧
      (H.wt i + H.wt j = 0 → ∃ (m : ℤ) (ν : _), m ∣ c.factorial ∧ H.wt i ⬝ᵥ ν = 2 ∧ ∀ (a b : R) (u : Rˣ),
        2 * u.1 = 2 + m * a * b → x H i a * x H j b = x H j (b * u⁻¹.1) * H.tensorPower ν u * x H i (a * u⁻¹.1))
def MatrixStruct62 : Prop := CoreArithmeticNs186 fun H c Λ => ∀ (R : Type) [CommRing R] (A : Subring R), ConvexMeasureSitesNs2 c A → ∀ ν (s : List _), s.Nodup →
  (∀ i, i ∈ s ↔ H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν) → ∀ g ∈ CoreArithmeticNs3786 H Λ A ν, ∃! a : _ → R, (∀ i, a i ∈ A) ∧ (∀ i, i ∉ s → a i = 0) ∧
    g = (s.map fun i => x H i (a i)).prod
def IsFinrankExistsPred134 : Prop := CoreArithmeticNs186 fun H c Λ => ∀ (R : Type) [CommRing R], ConvexMeasureSitesNs2 c (⊤ : Subring R) → ∀ ν (g : CoreArithmeticNs1920 _ R), MatrixLinearNs34 H.L g →
  (IsUnit (lead H ν g) ↔ ∃ u ∈ CoreArithmeticNs3786 H ⊤ (⊤ : Subring R) (-ν), ∃ u' ∈ CoreArithmeticNs3786 H ⊤ (⊤ : Subring R) ν, ∃ m, MatrixLinearNs34 H.L m ∧ g = u * m * u' ∧
    ∀ i j, (H.wt i ⬝ᵥ ν).sign ≠ (H.wt j ⬝ᵥ ν).sign → m i j = 0) ∧
  (IsLocalRing R → g ∈ G H Λ (⊤ : Subring R) → IsUnit (lead H ν g) →
    ∃ u ∈ CoreArithmeticNs3786 H Λ (⊤ : Subring R) (-ν), ∃ u' ∈ CoreArithmeticNs3786 H Λ (⊤ : Subring R) ν, ∃ m ∈ G H (polynomial_rings_eq_lem_776 Λ ν) (⊤ : Subring R), g = u * m * u')
def IsCardExistsPred128 : Prop := CoreArithmeticNs186 fun H c Λ => ∀ (k : Type) [Field k], ConvexMeasureSitesNs2 c (⊤ : Subring k) →
  (∀ g ∈ G H Λ (⊤ : Subring k), ∃ u ∈ CoreArithmeticNs3786 H Λ (⊤ : Subring k) 1, ∃ w ∈ N H Λ (⊤ : Subring k), ∃ u' ∈ CoreArithmeticNs3786 H Λ (⊤ : Subring k) 1, g = u * w * u') ∧
  (∀ w ∈ N H Λ (⊤ : Subring k), ∀ w' ∈ N H Λ (⊤ : Subring k), ∀ u ∈ CoreArithmeticNs3786 H Λ (⊤ : Subring k) 1, ∀ u' ∈ CoreArithmeticNs3786 H Λ (⊤ : Subring k) 1, u * w = w' * u' → w = w') ∧
  ∃ 𝒩 : Finset (CoreArithmeticNs1920 _ k), 𝒩.card ≤ c ∧ ↑𝒩 ⊆ N H Λ (⊤ : Subring k) ∧ ∀ w ∈ N H Λ (⊤ : Subring k), ∃ w₀ ∈ 𝒩, ∃ t ∈ T H (⊤ : Subring k), w = w₀ * t
def IsArtinGaloisExistsPred448 : Prop := CoreArithmeticNs186 fun H c _ => ∃ 𝒟 : Finset (CoreArithmeticNs1920 _ ℤ), (∀ δ ∈ 𝒟, ∀ i j, δ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1) ∧
  ∀ (R : Type) [CommRing R] [IsLocalRing R], ConvexMeasureSitesNs2 c (⊤ : Subring R) → ∀ g : CoreArithmeticNs1920 _ R,
    MatrixLinearNs34 H.L g ↔ ∃! δ, δ ∈ 𝒟 ∧ ∃ k ∈ H.K (⊤ : Subring R), (c.factorial : R) • g = δ.map (Int.cast : ℤ → R) * k
def IsMatrixLinearExistsPred484 : Prop := CoreArithmeticNs186 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), ConvexMeasureSitesNs2 c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ((∀ i j, g i j ∈ O) → g ∈ G H Λ O.toSubring) ∧
    ∃ u ∈ CoreArithmeticNs3786 H Λ (⊤ : Subring F) 1, ∃ t ∈ T H (⊤ : Subring F), ∃ k ∈ G H Λ O.toSubring, g = u * t * k
def IsArtinGaloisLtPred84 : Prop := CoreArithmeticNs186 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, IsIdealExistsPred O ϖ → ConvexMeasureSitesNs2 c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ∃! ν, (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ ν) ∧
    ∃ k ∈ G H Λ O.toSubring, ∃ k' ∈ G H Λ O.toSubring, g = k * H.tensorPower ν ϖ * k'
def IsMatrixLinearExistsPred376 : Prop := CoreArithmeticNs186 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ), ϖ.1 ∈ O → ConvexMeasureSitesNs2 c O.toSubring →
  ∀ ν, ∀ k ∈ G H Λ O.toSubring, H.tensorPower (-ν) ϖ * k * H.tensorPower ν ϖ ∈ G H Λ O.toSubring → ∃ s : List (_ × F), s.length ≤ c ∧
    (∀ p ∈ s, H.wt p.1 ≠ 0 ∧ H.wt p.1 ∈ Λ ∧ p.2 ∈ O ∧ (ϖ ^ (-(H.wt p.1 ⬝ᵥ ν)) : Fˣ) * p.2 ∈ O) ∧
      ∃ t ∈ T H O.toSubring, k = (s.map fun p => x H p.1 p.2).prod * t
def CurveReduction : Prop := CoreArithmeticNs186 fun H c _ => ∀ (R : Type) [CommRing R] (A : Subring R), ConvexMeasureSitesNs2 c A →
  (∀ g ∈ H.K A, ∃ t ∈ T H A, ∃ e ∈ U H A Set.univ, g = t * e) ∧ ∀ t ∈ T H A, t ^ c ∈ U H A Set.univ
def TensorLiouvilleNs22 : Prop := CoreArithmeticNs186 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ (q : ℕ), IsIdealExistsPred O ϖ → ConvexMeasureSitesNs2 c O.toSubring →
  0 < q → Nat.card (ResidueField O) = q → ∀ ν (s : Finset _), (∀ i, i ∈ s ↔ H.wt i ∈ Λ) → ∃ m : ℕ,
    Set.encard {S : Set (CoreArithmeticNs1920 _ F) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.tensorPower ν ϖ * ·) '' G H Λ O.toSubring} = m ∧
      q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat ≤ m ∧ m ≤ c * q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat
def IdealPrimeStruct52 : Prop := CoreArithmeticNs186 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), ConvexMeasureSitesNs2 c O.toSubring → ∀ d ∈ O,
  ∀ η ∈ T H (⊤ : Subring F), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∃ b ∈ O, b * (η i i - 1) = d) → ∀ g ∈ G H Λ (⊤ : Subring F),
    ∀ k ∈ G H Λ O.toSubring, η * g = g * k → ∃ t ∈ T H (⊤ : Subring F), ∀ i j, d ^ c * (t * g) i j ∈ O ∧ d ^ c * (t * g)⁻¹ i j ∈ O

def LinIndepAbsStruct : Prop := CoreArithmeticNs186 fun H c Λ => ∀ (O : Type) [CommRing O] (I : Ideal O) [IsAdicComplete I O] [IsLocalRing O],
  ConvexMeasureSitesNs2 c (⊤ : Subring O) → (∀ t₀ ∈ T H (⊤ : Subring O), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) →
    ∀ g ∈ G H Λ (⊤ : Subring O), IsIdealMemPred4 I g t₀ → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ t ∈ T H (⊤ : Subring O), IsIdealMemPred4 I k 1 ∧ k * g = t * k) ∧
  ∀ y₀ y : IsPolynomialRingsEqPred490 _ O, SchemesCurvesNs156 H y₀ → (∀ i, H.wt i ≠ 0 → IsUnit (ad H.L O y₀ i i)) → (∀ i, (y - y₀) i ∈ I) →
    ∃ k ∈ H.K (⊤ : Subring O), IsIdealMemPred4 I k 1 ∧ SchemesCurvesNs156 H (k *ᵥ y)
def CoreArithmeticNs3092 : Prop := CoreArithmeticNs186 fun H c Λ => ∀ (k : Type) [Field k] [IsAlgClosed k], ConvexMeasureSitesNs2 c (⊤ : Subring k) →
  (∀ g ∈ G H Λ (⊤ : Subring k), ∃ h ∈ G H Λ (⊤ : Subring k), ∃ t ∈ T H (⊤ : Subring k), ∃ u ∈ CoreArithmeticNs3786 H Λ (⊤ : Subring k) 1, h * g = t * u * h ∧ t * u = u * t) ∧
  (∀ y : IsPolynomialRingsEqPred490 _ k, Module.End.IsSemisimple (toLin' (ad H.L k y)) → ∃ h ∈ H.K (⊤ : Subring k), SchemesCurvesNs156 H (h *ᵥ y)) ∧
  ∀ t ∈ T H (⊤ : Subring k), ∀ t' ∈ T H (⊤ : Subring k), ∀ h ∈ G H Λ (⊤ : Subring k), h * t = t' * h → ∃ w ∈ N H Λ (⊤ : Subring k), w * t = t' * w
def IsAbsLePred72 : Prop := ∀ n (L : MatrixMatrixSumStruct n) (K : Type) [Field K] [CharZero K], (matrix_linear_mem_lem_2370 L ℚ).det ≠ 0 → ∀ g : CoreArithmeticNs1920 n K, MatrixLinearNs34 L g →
  ∃ (s : CoreArithmeticNs1920 n K) (e h f : IsPolynomialRingsEqPred490 n K), MatrixLinearNs34 L s ∧ Module.End.IsSemisimple (toLin' s) ∧ s ∈ Algebra.adjoin K {g} ∧
    IsNilpotent (ad L K e) ∧ g = s * IsNilpotent.exp (ad L K e) ∧ s *ᵥ e = e ∧ s *ᵥ f = f ∧ matrix_linear_le_of_matrix_lem_2 L K e f = h ∧
    matrix_linear_le_of_matrix_lem_2 L K h e = (2 : K) • e ∧ matrix_linear_le_of_matrix_lem_2 L K h f = -((2 : K) • f)
def IsMatrixLinearExistsPred628 : Prop := CoreArithmeticNs186 fun H _ _ => ∀ (K : Type) [Field K] [CharZero K] (h : IsPolynomialRingsEqPred490 _ K),
  ⨆ j : ℤ, Module.End.eigenspace (toLin' (ad H.L K h)) j = ⊤ →
    ∃ k ∈ H.K (⊤ : Subring K), ∃ ν, ad H.L K (k *ᵥ h) = diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : K)
def IsIdealIffPred6 : Prop := CoreArithmeticNs186 fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
  [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (σ : O →+* O) (q : ℕ) (θ : CoreArithmeticNs1920 _ O), 2 ≤ q →
  ConvexMeasureSitesNs2 c (⊤ : Subring O) → (∀ a, σ a - a ^ q ∈ maximalIdeal O) → MatrixLinearNs34 H.L θ →
  (∀ i j, θ i j ≠ 0 → (H.wt i ∈ Λ ↔ H.wt j ∈ Λ)) → ∀ g ∈ G H Λ (⊤ : Subring O), ∃ h ∈ G H Λ (⊤ : Subring O), h * g * θ = θ * h.map σ
def IsIdealExistsPred12 : Prop := CoreArithmeticNs186 fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  [IsAlgClosed (ResidueField O)] (τ : O →+* O) (e : ℕ) (ζ : Oˣ), ConvexMeasureSitesNs2 c (⊤ : Subring O) → IsUnit (e : O) →
  IsPrimitiveRoot (residue O ζ) e → ζ ^ e = 1 → τ ^ e = 1 → (∀ a, τ a - a ∈ maximalIdeal O) → ∀ g ∈ G H Λ (⊤ : Subring O),
    ((List.range e).map fun j => g.map (τ ^ j : O →+* O)).prod = 1 → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ ν, k * g = H.tensorPower ν ζ * k.map τ
def PrimeInjStruct : Prop := CoreArithmeticNs186 fun H c Λ => ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [ExpChar k p], c < p →
  ∀ S ≤ G H Λ (⊥ : Subring k), (∀ w ∈ N H Λ (⊥ : Subring k), ∃ h ∈ G H Λ (⊤ : Subring k), (∃ t ∈ T H (⊤ : Subring k), h.map (frobenius k p) = h * w * t) ∧
    ∀ g ∈ G H Λ (⊥ : Subring k), (∃ t ∈ T H (⊤ : Subring k), g * h = h * t) → g ∈ S) → S = G H Λ (⊥ : Subring k)
def IsMatrixLinearExistsPred404 : Prop := CoreArithmeticNs186 fun H c Λ => ∀ (p : ℕ) [Fact p.Prime], c < p → ∀ S ≤ G H Λ (⊤ : Subring ℤ_[p]), T H (⊤ : Subring ℤ_[p]) ≤ S →
  (∀ g ∈ G H Λ (⊤ : Subring ℤ_[p]), ∃ s ∈ S, IsIdealMemPred4 (Ideal.span {(p : ℤ_[p])}) g s) →
    ∀ g ∈ G H Λ (⊤ : Subring ℤ_[p]), ∀ j : ℕ, ∃ s ∈ S, IsIdealMemPred4 (Ideal.span {(p : ℤ_[p]) ^ j}) g s
def IsMatrixLinearExistsPred482 : Prop := CoreArithmeticNs186 fun H c _ => ∃ 𝒬 : Finset (MvPolynomial _ ℤ), ∀ (k : Type) [Field k], ConvexMeasureSitesNs2 c (⊤ : Subring k) →
  (∀ P ∈ 𝒬, ∀ g ∈ H.K (⊤ : Subring k), ∀ y, MvPolynomial.aeval (g *ᵥ y) P = MvPolynomial.aeval y P) ∧ ∀ y y' : IsPolynomialRingsEqPred490 _ k,
    SchemesCurvesNs156 H y → SchemesCurvesNs156 H y' → (∀ P ∈ 𝒬, MvPolynomial.aeval y P = MvPolynomial.aeval y' P) → ∃ w ∈ N H ⊤ (⊤ : Subring k), y' = w *ᵥ y
def IsMatrixPrimeExistsPred10 : Prop := ∀ n, ∃ c : ℕ, ∀ S : Subgroup (GL (Fin n) ℂ), Finite S → ∃ B : Subgroup S, B.Normal ∧ B.index ≤ c ∧
  ∀ a ∈ B, ∀ b ∈ B, a * b = b * a

def CoreArithmeticNs638 (D : PolynomialRingsNs280) {r : ℕ} [Fact r.Prime] (P : Matrix (Fin D.n) (Fin n) ℚ_[r]) : Prop := P.rank = n ∧
  (∀ y, P * ad H.L ℚ_[r] y = ad D.L ℚ_[r] (P *ᵥ y) * P) ∧ ∀ a y, ∃ y', ad D.L ℚ_[r] a *ᵥ P *ᵥ y = P *ᵥ y'
def CoreArithmeticNs1252 (D : PolynomialRingsNs280) (r M : ℕ) : Set (CoreArithmeticNs1920 D.n ℚ) := {α | D.Hom D α ∧ (∃ j, CoreArithmeticNs3878 (r ^ j) α) ∧ Eqv r M α 1}
def IsSubmoduleEqZeroPred8 : Prop := ∀ (D : PolynomialRingsNs280) (M : ℕ) (K : Type) [Field K] [CharZero K], 0 < M →
  (∀ a, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 a = 0) → a = 0) → ∀ W : Submodule K (IsPolynomialRingsEqPred490 D.n K),
    (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ a ∈ W, γ.1.map (Int.cast : ℤ → K) *ᵥ a ∈ W) → ∀ b, ∀ a ∈ W, ad D.L K b *ᵥ a ∈ W
def matrix_linear_exists_lem_1118 : Prop := CoreArithmeticNs186 fun H c _ => ∀ (D : PolynomialRingsNs280) (r : ℕ) [Fact r.Prime] P, c < r → CoreArithmeticNs638 H D (r := r) P →
  (∀ a, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 a = 0) → a = 0) → ∀ M, 0 < M → M.Coprime r → ∀ i, H.wt i ≠ 0 → ∀ (a : ℚ_[r]) (ε : ℝ),
    0 < ε → ∃ α ∈ CoreArithmeticNs1252 D r M, ∀ j j', ‖(α j j' : ℚ_[r]) - (1 + a • ad D.L ℚ_[r] (Pᵀ i) +
      (a ^ 2 / 2) • ad D.L ℚ_[r] (Pᵀ i) ^ 2 : CoreArithmeticNs1920 D.n ℚ_[r]) j j'‖ < ε
def IsPrimeCoprimeNormExistsPred : Prop := CoreArithmeticNs186 fun {n _} H c _ => ∀ (D : PolynomialRingsNs280) (r : ℕ) [Fact r.Prime] P, c < r → CoreArithmeticNs638 H D (r := r) P → n = D.n →
  ∀ M, 0 < M → M.Coprime r → ∃ s : Finset (CoreArithmeticNs1920 D.n ℚ), ↑s ⊆ CoreArithmeticNs1252 D r M ∧ ∀ Y ∈ D.pp D.y₀, ∀ (F : Finset (IsPolynomialRingsEqPred490 D.n ℝ)) (ε : ℝ),
    ↑F ⊆ D.X → 0 < ε → ∃ α ∈ Submonoid.closure (↑s ∪ {α | ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, α = PolynomialRingsNs1684.matrixMatrixDef_106 γ.1} : Set (CoreArithmeticNs1920 D.n ℚ)),
      ∀ y ∈ F, ‖submoduleMatrixMatrixDef_2 α *ᵥ y - NormedSpace.exp (ad D.L ℝ Y) *ᵥ y‖ < ε
def MvpolyPolyStruct316 : Prop := ∀ (Δ 𝒢 : Type) [Group Δ] [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [ConnectedSpace 𝒢]
  (ι : Δ →* 𝒢), DenseRange ι → ∀ (K : Type) [Field K] m (f : Δ →* CoreArithmeticNs1920 m K) (V : Set 𝒢), IsOpen V → V.Nonempty →
    ∀ Q : MvPolynomial (Fin m × Fin m) K, (∀ δ, ι δ ∈ V → MvPolynomial.eval (fun i => f δ i.1 i.2) Q = 0) →
      ∀ δ, MvPolynomial.eval (fun i => f δ i.1 i.2) Q = 0
def IsSubmoduleAbsExistsPred12 : Prop := ∀ n (L : MatrixMatrixSumStruct n), ∀ J ∈ matrix_linear_nonempty_lem_12 L, ∀ E r A (P : Lie.MatrixLinearNs946 L J E (r := r) A ⊤), Lie.CombinatoricsGraphNs366 E → P.Full →
  ∃ J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, ∃ P' : Lie.MatrixLinearNs946 L J' E A ⊤, P'.Full ∧ P'.μ = P.μ ∧ ∀ (v : Fin r → ℤ) (e : IsPolynomialRingsEqPred490 n ℂ), Lie.ComplexAnalyticNs2 A v →
    (∃ j, Odd ((v ᵥ* A) j)) → (∀ i, e i ∈ E) → (∀ j, matrix_linear_le_of_matrix_lem_2 L ℂ (matrix_linear_le_of_matrix_lem_2 L ℂ (P'.e j) (P'.f j)) e = (v ᵥ* A) j • e) →
    ∀ a : IsPolynomialRingsEqPred490 n ℚ, (fun i => (a i : ℂ)) ∈ Submodule.span ℂ {z | ∃ σ : ℂ ≃+* ℂ, z = σ ∘ e ∨ z = σ ∘ matrix_linear_le_of_matrix_lem_2 L ℂ e (star e)} →
      IsNilpotent (ad L ℚ a) → a = 0
def IsMatrixLinearEqPred232 : Prop := IsSubmoduleEqZeroPred8 → MvpolyPolyStruct108 → LinIndepAbsStruct → matrix_linear_exists_lem_1118
def IsMatrixLinearEqPred390 : Prop := IsSubmoduleEqZeroPred8 → LinIndepAbsStruct → Lie.IsFinrankClosedConvexExistsPred → IsPrimeCoprimeNormExistsPred

end PureShimura.MatrixLinearNs1452
