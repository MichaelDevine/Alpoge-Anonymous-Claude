import Proofs.Polynomial.PolyMatrixDet78
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly162
import Proofs.MvPolynomial.MvpolyPolyMatrixDefs2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199
open Matrix Complex
open Lie (aux_sym_1028)
open E (AuxStruct297 AuxNs181 AuxNs5436)

structure aux_sym_360 (l : ℕ) [Fact l.Prime] where
  j : ℚ_[l] →+* ℂ
  O : ValuationSubring ℂ
  int : ∀ a, j a ∈ O ↔ ‖a‖ ≤ 1
  alg : ∀ z : ℂ, IsAlgebraic j.fieldRange z
def AuxNs6770 {l : ℕ} [Fact l.Prime] {ι : Type} (u : ℕ → Matrix ι ι ℤ) (g : Matrix ι ι ℚ_[l]) : Prop :=
  ∀ k a b, ‖g a b - u (l ^ k) a b‖ ≤ ((l : ℝ) ^ k)⁻¹
def AuxNs4222 (r : ℕ) (a : ℂ) : Prop := ∀ (q : ℕ) (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ), q.Prime → ¬ q ∣ r →
  O.valuation (q : ℂ) < 1 → (∀ b ∈ O, IsAlgebraic ℚ b → O.valuation (σ b - b) < 1) → σ a = a
section
variable {D : AuxStruct54} (C : D.AuxNs171) (k : AuxStruct297) (y : aux_sym_3583 D.n ℝ) {l : ℕ} [Fact l.Prime] (P : aux_sym_360 l)
def aux_sym_5578 : aux_sym_5898 D.n := D.aux_decl_364 y ⊓ D.aux_sym_5619 (D.aux_decl_364 y)
def aux_sym_284 : aux_sym_10453 D.n ℂ := Submodule.span ℂ {z | ∃ u g x, AuxNs181 C k y u ∧ AuxNs6770 u g ∧ aux_sym_5128 g (ad D.L ℚ_[l] x) ∧ z = P.j ∘ x}
def aux_sym_9323 : aux_sym_10453 D.n ℂ := aux_sym_13 (D.aux_sym_1508 (D.aux_decl_364 y)) ⊓ (aux_sym_284 C k y P ⊔ aux_sym_13 (aux_sym_5578 y))
variable (U : aux_sym_5898 D.n)
def aux_sym_1043 {m : ℕ} (σ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_5046 m ℂ) : Prop := ∀ x ∈ aux_sym_13 U, (∀ x' ∈ aux_sym_13 U, σ (aux_sym_1028 D.L ℂ x x') = σ x * σ x' - σ x' * σ x) ∧
  (D.aux_sym_68 y *ᵥ x = x ∨ D.pm y *ᵥ x = x → ∀ τ : ℂ ≃+* ℂ, σ (τ ∘ x) ^ 2 = 0)
def AuxNs998 (𝔢 : aux_sym_5898 D.n) : Prop := AuxNs5436 D 𝔢 y ∧ D.AuxNs458 U y ∧ 𝔢 ⊔ U = D.aux_sym_1508 (D.aux_decl_364 y) ∧ 𝔢 ≤ D.aux_sym_5619 U ∧
  ∃ (m : ℕ) (σ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_5046 m ℂ), aux_sym_1043 y U σ ∧ Set.InjOn σ (aux_sym_13 U)
variable {g : ℕ} (ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] aux_sym_9078.AuxNs196 g ℚ)
def ext (R : Type) [Field R] [CharZero R] (x : aux_sym_3583 D.n R) : aux_sym_9078.AuxNs196 g R := ∑ i, x i • (ρ (Pi.single i 1)).map Rat.cast
structure aux_sym_3254 (τ : aux_sym_9078.aux_sym_3628 g) (i : aux_sym_9078.AuxNs196 g ℚ) : Prop where
  re : Real D U ρ y τ
  im : i * i = -1 ∧ aux_sym_9078.aux_sym_2941 i ∧ ∀ x ∈ U, i * ρ x = ρ x * i
  un : ∀ m (σ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_5046 m ℂ), aux_sym_1043 y U σ → ∀ ε : ℤˣ, ∀ p : FreeAlgebra ℂ U, (1 + (ε • I) • i.map Rat.cast) *
    FreeAlgebra.lift ℂ (fun x : U => (ρ x).map (Rat.cast : ℚ → ℂ)) p = 0 → FreeAlgebra.lift ℂ (fun x : U => σ (aux_sym_135 (aux_sym_8218 x))) p = 0
  aux_sym_822 : ∀ a ∈ aux_sym_4713 U, y - a ∈ aux_sym_4713 (D.aux_sym_5619 U) → aux_sym_9078.aux_sym_822 τ ∈ Algebra.adjoin ℝ {ext ρ ℝ a, aux_sym_9078.toR i}
def auxDef_1495 (r : ℕ) : Prop := 0 < r ∧ ∀ A ∈ Algebra.adjoin ℚ (ρ '' U), (∀ x ∈ U, A * ρ x = ρ x * A) →
  ∀ a ∈ spectrum ℂ (A.map (Rat.cast : ℚ → ℂ)), AuxNs4222 r a
def AuxNs449 (u : ℕ → aux_sym_5046 D.n ℤ) (v : ℕ → aux_sym_9078.AuxNs196 g ℤ) : Prop := ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, 0 < N → ∀ a b (A B : aux_sym_9078.AuxNs196 g ℤ),
  aux_sym_7755 a ∈ U → aux_sym_7755 b ∈ U → (∀ i, ((d * N : ℕ) : ℤ) ∣ (u (d * N) *ᵥ a - b) i) → aux_sym_9078.aux_sym_345 A = (d : ℚ) • ρ (aux_sym_7755 a) →
    aux_sym_9078.aux_sym_345 B = (d : ℚ) • ρ (aux_sym_7755 b) → aux_sym_9078.AuxNs1940 N (v N * A) (B * v N)
end
variable (S : aux_sym_10109)
def auxDef_3532 (Q : ∀ (D : AuxStruct54) (_ : aux_sym_3583 D.n ℝ) (_ : AuxStruct297) (l : ℕ) [Fact l.Prime], aux_sym_360 l → Prop) : Prop :=
  ∀ (D : AuxStruct54) y k (l : ℕ) [Fact l.Prime] (P : aux_sym_360 l), (S.C D).AuxStruct101 k y → Q D y k l P
def aux_sym_3628 (Q : ∀ D : AuxStruct54, aux_sym_3583 D.n ℝ → AuxStruct297 → ℝ → Prop) : Prop := ∀ D U₀, Top.AuxNs3660 D U₀ → ∃ c : ℕ, ∀ y ∈ aux_sym_4713 U₀, ∀ k η,
  (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → Q D y k ((Module.finrank ℚ k + η + 2) ^ c)
def AuxNs5891 {D : AuxStruct54} (y : aux_sym_3583 D.n ℝ) (V : aux_sym_10453 D.n ℂ) : Prop := V ≤ aux_sym_13 (D.aux_decl_364 y) ∧ ∀ (s : ℕ) (m : Fin s → ℤ) (w : Fin s → aux_sym_3583 D.n ℂ)
  (ω : Fin s → aux_sym_3583 D.n ℂ →ₗ[ℂ] ℂ), (∀ i, w i ≠ 0 ∧ ∀ z ∈ aux_sym_13 (aux_sym_5578 y), aux_sym_1028 D.L ℂ z (w i) = ω i z • w i) →
    (∀ z ∈ aux_sym_13 (aux_sym_5578 y) ⊓ (V ⊔ aux_sym_13 (D.aux_sym_1508 (D.aux_decl_364 y))), ∑ i, m i * ω i z = 0) → ∀ z ∈ aux_sym_13 (aux_sym_5578 y), ∑ i, m i * ω i z = 0

def auxDef_1261 : Prop := auxDef_3532 S fun D y k _ _ P => Top.auxDef_13952 D → D.aux_sym_3590 y → AuxNs5891 y (aux_sym_284 (S.C D) k y P)

def auxDef_6416 : Prop := ∀ (l : ℕ) [Fact l.Prime], Nonempty (aux_sym_360 l) ∧ ∀ (P : aux_sym_360 l) (τ : ℂ ≃+* ℂ), ∃ v : aux_sym_7836.AuxNs5604 l,
  ∀ a, v.ν (τ (P.j a)) = ‖a‖
def complexDef_162 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ y ∈ D.X, (∃ 𝔢 U, AuxNs998 y U 𝔢) ∧ D.aux_decl_364 y = aux_sym_5578 y ⊔ D.aux_sym_1508 (D.aux_decl_364 y) ∧
  aux_sym_13 (aux_sym_5578 y) ≤ Submodule.span ℂ {z ∈ aux_sym_13 (aux_sym_5578 y) | aux_sym_9732 c (ad D.L ℂ z)} ∧ ∀ 𝔢 U, AuxNs998 y U 𝔢 → AuxNs2617 D.L (aux_sym_13 𝔢) ∧ AuxNs2617 D.L (aux_sym_13 U) ∧
    ∀ N N' N'', D.AuxNs313 (aux_sym_5578 y) N → D.AuxNs313 𝔢 N' → D.AuxNs313 U N'' → D.AuxStruct232 y (N * N' * N'')
def AuxNs2552 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ y U 𝔢, AuxNs998 (D := D) y U 𝔢 → ∃ g ≤ c, ∃ ρ, ∃ (τ : aux_sym_9078.aux_sym_3628 g), ∃ i r, aux_sym_3254 y U ρ τ i ∧ auxDef_1495 U ρ r
def Over {g : ℕ} (k : AuxStruct297) (τ : aux_sym_9078.aux_sym_3628 g) : Prop := FiniteDimensional ℚ k ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) →
  ∃ v, aux_sym_9078.AuxNs1714 σ τ τ v
def auxDef_5261 : Prop := ∀ g, ∃ c : ℕ, ∀ (k : AuxStruct297) (τ : aux_sym_9078.aux_sym_3628 g) (𝔩 : aux_sym_9078.Lie g), Over k τ → aux_sym_9078.AuxNs458 𝔩 τ → 𝔩 ≤ aux_sym_9078.aux_decl_364 τ →
  ∃ b : ℕ, b ≤ (Module.finrank ℚ k + 2) ^ c ∧ aux_sym_9078.AuxNs313 (𝔩 : Set (aux_sym_9078.AuxNs196 g ℚ)) b ∧ ∀ A, aux_sym_9078.aux_sym_345 A ∈ 𝔩 → ∀ N, 0 < N →
    ∃ B ∈ AddSubgroup.closure {w | ∃ σ v, (∀ a ∈ k, σ a = a) ∧ aux_sym_9078.AuxNs1714 σ τ τ v ∧ aux_sym_9078.AuxNs1940 3 (v 3) 1 ∧ w = v N},
      aux_sym_9078.AuxNs1940 N (b • A) B
def finrankCardDef : Prop := ∀ (D : AuxStruct54) g, ∃ c : ℕ, ∀ y k U N ρ (τ : aux_sym_9078.aux_sym_3628 g) i r, (S.C D).AuxStruct101 k y → aux_sym_3254 y U ρ τ i → auxDef_1495 U ρ r → D.AuxNs313 U N →
  ∃ g' ≤ c, ∃ ρ', ∃ (τ' : aux_sym_9078.aux_sym_3628 g'), ∃ i', ∃ k' : AuxStruct297, aux_sym_3254 y U ρ' τ' i' ∧ k ≤ k' ∧ FiniteDimensional ℚ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * c ^ N.primeFactors.card * (r + 2) ^ c ∧
    (∀ a, aux_sym_7755 a ∈ U → ∃ A, aux_sym_9078.aux_sym_345 A = (c.factorial : ℚ) • ρ' (aux_sym_7755 a)) ∧ ∀ σ u, (∀ a ∈ k', σ a = a) →
      (S.C D).AuxNs1714 σ y y u → ∃ v, aux_sym_9078.AuxNs1714 σ τ' τ' v ∧ aux_sym_9078.AuxNs1940 3 (v 3) 1 ∧ AuxNs449 U ρ' u v
def auxDef_1551 : Prop := auxDef_3532 S fun D y k _ _ P => AuxNs5891 y (aux_sym_284 (S.C D) k y P) ∧ Lie.Sub D.L (aux_sym_284 (S.C D) k y P) ∧
  ∀ k', k ≤ k' → FiniteDimensional ℚ k' → aux_sym_284 (S.C D) k' y P = aux_sym_284 (S.C D) k y P
def aux_sym_8992 : Prop := auxDef_3532 S fun D y k _ _ P => ∀ U 𝔢, AuxNs998 y U 𝔢 → let 𝔰 := aux_sym_9323 (S.C D) k y P
  AuxNs2617 D.L 𝔰 ∧ 𝔰 ≤ aux_sym_284 (S.C D) k y P ∧ (∀ a, AuxNs4985 D.L a (aux_sym_13 (aux_sym_5578 y) ⊔ aux_sym_13 𝔢 ⊔ 𝔰) → AuxNs4985 D.L a (aux_sym_13 U)) ∧
    ∀ m (σ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_5046 m ℂ), aux_sym_1043 y U σ → ∀ x ∈ aux_sym_13 U, σ x ∈ Algebra.adjoin ℂ (σ '' ↑(aux_sym_13 U ⊓ (𝔰 ⊔ aux_sym_13 𝔢)))
def auxDef_11570 : Prop := aux_sym_3628 S fun D y k X => ∀ p₀, ∃ (p b : ℕ) (s : Set ℂ), p.Prime ∧ p ≠ p₀ ∧ 0 < b ∧ (p * b : ℝ) ≤ X ∧
  (∀ a ∈ s, IsAlgebraic ℚ a ∧ AuxNs4222 b a) ∧ ∀ (l : ℕ) [Fact l.Prime] (P : aux_sym_360 l), l ≠ p → ∃ e,
    AuxNs104 D.L P.O b (aux_sym_13 (aux_sym_5578 y)) (aux_sym_9323 (S.C D) k y P) e ∧ ∀ χ i j, e χ i j ∈ Subfield.closure (Set.range P.j ∪ s)
def auxDef_9620 : Prop := aux_sym_3628 S fun _ y _ X => ∀ U 𝔢 g ρ (τ : aux_sym_9078.aux_sym_3628 g), AuxNs998 y U 𝔢 → Real _ U ρ y τ → ∃ r : ℕ, auxDef_1495 U ρ r ∧ (r : ℝ) ≤ X
def auxDef_3992 : Prop := aux_sym_3628 S fun D y _ X => ∃ N, D.AuxNs313 (aux_sym_5578 y) N ∧ (N : ℝ) ≤ X
def auxDef_12462 : Prop := aux_sym_3628 S fun D y _ X => ∀ U 𝔢, AuxNs998 y U 𝔢 → ∃ N, D.AuxNs313 U N ∧ (N : ℝ) ≤ X

def auxDef_12631 : Prop := auxDef_375 → auxDef_12005 → auxDef_2904 → aux_sym_2902.auxDef_10222 → finrankCardDef S
def auxDef_623 : Prop := auxDef_13449 → finrankDef_51 → auxDef_5492 → auxDef_10135 → aux_sym_2902.auxDef_10222 → Top.auxDef_407 → auxDef_1261 S → auxDef_1551 S
def aux_decl_589 : Prop := auxDef_375 → traceSubmoduleLinearMapDef_3 → auxDef_10044 → auxDef_13449 → auxDef_6416 → complexDef_162 → AuxNs2552 → auxDef_5261 → auxDef_2904 → aux_sym_2902.linearMapDef_113 → AuxNs2521.mvpolySubmoduleComplexDef_9 S → E.aux_sym_8642 S → finrankCardDef S →
  auxDef_1551 S → aux_sym_8992 S
def auxDef_12626 : Prop := auxDef_13449 → E.aux_sym_8136 → E.matrixLinearMapSubgroupDef → AuxNs2521.primeDef_121 → E.auxDef_3853 S → E.numberFieldFinrankLogDef_52 S → E.auxDef_1748 S → E.auxDef_3992 S → complexDef_162 → auxDef_1551 S → aux_sym_8992 S → auxDef_11570 S
def auxDef_3620 : Prop := auxDef_375 → auxDef_6416 → aux_sym_8992 S → auxDef_11570 S → auxDef_9620 S
def auxDef_3029 : Prop := auxDef_6416 → complexDef_162 → auxDef_11570 S → auxDef_3992 S
def auxDef_13145 : Prop := auxDef_6416 → complexDef_162 → AuxNs2552 → auxDef_5261 → aux_sym_672 → aux_sym_2902.auxDef_10222 → E.auxDef_9023 S → finrankCardDef S → aux_sym_8992 S → auxDef_11570 S → auxDef_9620 S → auxDef_12462 S
def auxDef_12343 : Prop := complexDef_162 → E.auxDef_9023 S → auxDef_3992 S → auxDef_12462 S → Top.auxDef_6147 S

end aux_sym_6671.aux_sym_3199
