import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly24
import Proofs.Polynomial.PolyMatrixRingHom5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.I

open Metric
open scoped MatrixGroups

noncomputable section

def complexDef_288 (n : ℕ) : Set (Fin n → ℂ) := Set.univ.pi fun _ => AuxNs14

def complexDef_44 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : AuxStruct203 n) : ℂ → Fin n → ℂ :=
  fun u => aux_sym_47 γ (P.β u)

def auxDef_9398 {n : ℕ} (C : AuxStruct209 n) (α : ℂ → Fin n → ℂ) : Prop :=
  ∃ (γ : Fin n → SL(2, ℤ)) (P : AuxStruct203 n), Over P C ∧ α = complexDef_44 γ P

def aux_sym_8606 {n : ℕ} (α0 : AuxStruct203 n) (α : ℂ → Fin n → ℂ) : Prop :=
  ∀ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F (complexDef_288 n) →
    ((∀ u ∈ AuxNs14, F (α u) = 0) ↔ ∀ u ∈ AuxNs14, F (α0.β u) = 0)

def complexDef_639 {n : ℕ} (α0 : AuxStruct203 n) (γ : Fin n → SL(2, ℤ)) : Prop :=
  ∀ α : ℂ → Fin n → ℂ, aux_sym_8606 α0 α → aux_sym_8606 α0 (fun u => aux_sym_47 γ (α u))

structure AuxStruct10 (n : ℕ) where
  C : AuxStruct209 n
  α0 : AuxStruct203 n
  S0 : Finset (Fin n)
  aux_sym_3171 : Over α0 C
  fld_1634 : S0.Nonempty
  fld_2799 : S0 ⊆ C.S

def aux_sym_1469 : Prop :=
  ∀ (n : ℕ) (C : AuxStruct209 n) (α0 : AuxStruct203 n) (α α' : ℂ → Fin n → ℂ), auxDef_9398 C α → auxDef_9398 C α' →
    ¬ (α '' AuxNs14 ∩ α' '' AuxNs14).Countable → (aux_sym_8606 α0 α ↔ aux_sym_8606 α0 α')

def aux_sym_4450 : Prop :=
  ∀ (n : ℕ) (C : AuxStruct209 n) (α : ℂ → Fin n → ℂ), auxDef_9398 C α → C.S.Nonempty →
    ∀ z : Fin n → ℂ, {u | u ∈ AuxNs14 ∧ α u = z}.Countable

def complexDef_636 : Prop :=
  ∀ (n : ℕ) (C : AuxStruct209 n) (α0 : AuxStruct203 n) (α : ℂ → Fin n → ℂ), C.S.Nonempty → auxDef_9398 C α →
    aux_sym_8606 α0 α → ∀ (ι : Type) [Countable ι] (A : ι → ℂ → Fin n → ℂ), (∀ m, auxDef_9398 C (A m)) →
      ∀ (W : Set (Fin n → ℂ)) (O : Set ℂ) (pick : ℂ → ι), W.Countable → O ⊆ AuxNs14 →
        (∀ u ∈ O, α u ∉ W → ∃ v ∈ AuxNs14, A (pick u) v = α u) →
          {u | u ∈ O ∧ (α u ∈ W ∨ ¬ aux_sym_8606 α0 (A (pick u)))}.Countable

def complexDef_548 : Prop :=
  ∀ (n : ℕ) (α0 : AuxStruct203 n) (γ : Fin n → SL(2, ℤ)) (α : ℂ → Fin n → ℂ),
    aux_sym_8606 α0 α → aux_sym_8606 α0 (fun u => aux_sym_47 γ (α u)) → complexDef_639 α0 γ

def auxDef_6378 : Prop :=
  ∀ (n : ℕ) (α0 : AuxStruct203 n) (γ : Fin n → SL(2, ℤ)) (P : AuxStruct203 n),
    aux_sym_8606 α0 (complexDef_44 γ P) →
      aux_sym_8606 α0 (complexDef_44 (fun k => γ k * ModularGroup.T ^ (P.e k : ℤ)) P)

def aux_sym_10340 : Prop :=
  ∀ (n : ℕ) (X : AuxStruct10 n) (i : Fin n), i ∈ X.C.S →
    AuxNs14 ⊆ closure (⋃ (α : ℂ → Fin n → ℂ) (_ : auxDef_9398 X.C α ∧ aux_sym_8606 X.α0 α), (fun u => α u i) '' AuxNs14)

def aux_sym_1028 (p r : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![p 0 * r 1 - p 1 * r 0, 2 * (p 0 * r 2 - p 2 * r 0), p 1 * r 2 - p 2 * r 1]

def polyDef_93 (p : Fin 3 → ℚ) : Polynomial ℚ :=
  Polynomial.C (p 0) + Polynomial.C (p 1) * Polynomial.X + Polynomial.C (p 2) * Polynomial.X ^ 2

def complexDef_439 {σ : Type} (p : Fin 3 → ℚ) (k : σ) : MvPolynomial σ ℂ :=
  MvPolynomial.C (p 0 : ℂ) + MvPolynomial.C (p 1 : ℂ) * MvPolynomial.X k +
    MvPolynomial.C (p 2 : ℂ) * MvPolynomial.X k ^ 2

def aux_sym_1508 {σ : Type} (ξ : σ → Fin 3 → ℚ) :
    Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) :=
  MvPolynomial.mkDerivation ℂ fun k => complexDef_439 (ξ k) k

def auxDef_6151 {σ : Type} (ξ aux_sym_444 : σ → Fin 3 → ℚ) : σ → Fin 3 → ℚ := fun k => aux_sym_1028 (ξ k) (aux_sym_444 k)

def mvpolyComplexFinsetDef_8 {n : ℕ} (α0 : AuxStruct203 n) (S0 : Finset (Fin n)) : Set (MvPolynomial S0 ℂ) :=
  {Q | ∀ u ∈ AuxNs14, MvPolynomial.eval (fun k : S0 => α0.β u k) Q = 0}

def finsetDef_25 {n : ℕ} (α0 : AuxStruct203 n) (S0 : Finset (Fin n)) : Set (S0 → Fin 3 → ℚ) :=
  {ξ | ∀ Q ∈ mvpolyComplexFinsetDef_8 α0 S0, aux_sym_1508 ξ Q ∈ mvpolyComplexFinsetDef_8 α0 S0}

def aux_sym_273 (a c : ℚ) : Fin 3 → ℚ := ![a ^ 2, -2 * a * c, c ^ 2]

def finsetDef_92 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : AuxStruct203 n) (S0 : Finset (Fin n)) :
    S0 → Fin 3 → ℚ :=
  fun k => (P.e k : ℚ) • aux_sym_273 (γ k 0 0 : ℚ) (γ k 1 0 : ℚ)

def auxDef_5370 : Prop :=
  ∀ (σ : Type) (ξ aux_sym_444 : σ → Fin 3 → ℚ), aux_sym_1508 (auxDef_6151 ξ aux_sym_444) = ⁅aux_sym_1508 ξ, aux_sym_1508 aux_sym_444⁆

def finsetDef_161 : Prop :=
  ∀ (n : ℕ) (α0 : AuxStruct203 n) (S0 : Finset (Fin n)),
    0 ∈ finsetDef_25 α0 S0 ∧ (∀ ξ ∈ finsetDef_25 α0 S0, ∀ aux_sym_444 ∈ finsetDef_25 α0 S0, ξ + aux_sym_444 ∈ finsetDef_25 α0 S0) ∧
      (∀ q : ℚ, ∀ ξ ∈ finsetDef_25 α0 S0, q • ξ ∈ finsetDef_25 α0 S0) ∧
        ∀ ξ ∈ finsetDef_25 α0 S0, ∀ aux_sym_444 ∈ finsetDef_25 α0 S0, auxDef_6151 ξ aux_sym_444 ∈ finsetDef_25 α0 S0

def auxDef_2050 : Prop :=
  ∀ (n : ℕ) (X : AuxStruct10 n) (γ : Fin n → SL(2, ℤ)) (P : AuxStruct203 n), Over P X.C →
    aux_sym_8606 X.α0 (complexDef_44 γ P) → finsetDef_92 γ P X.S0 ∈ finsetDef_25 X.α0 X.S0

def auxDef_13372 : Prop :=
  ∀ (n : ℕ) (X : AuxStruct10 n) (i : Fin n) (hi : i ∈ X.S0),
    (∃ (γ : Fin n → SL(2, ℤ)) (P : AuxStruct203 n), Over P X.C ∧ aux_sym_8606 X.α0 (complexDef_44 γ P) ∧
      ∃ e : ℚ, 0 < e ∧ finsetDef_92 γ P X.S0 ⟨i, hi⟩ = ![e, 0, 0]) ∧
    (∃ (γ : Fin n → SL(2, ℤ)) (P : AuxStruct203 n), Over P X.C ∧ aux_sym_8606 X.α0 (complexDef_44 γ P) ∧
      ∃ e : ℚ, 0 < e ∧ finsetDef_92 γ P X.S0 ⟨i, hi⟩ = ![0, 0, e])

def auxDef_7073 {n : ℕ} (X : AuxStruct10 n) : Prop :=
  ∀ (i : Fin n) (hi : i ∈ X.S0) (p : Fin 3 → ℚ), ∃ ξ ∈ finsetDef_25 X.α0 X.S0, ξ ⟨i, hi⟩ = p

def auxDef_12022 : Prop := ∀ (n : ℕ) (X : AuxStruct10 n), auxDef_7073 X

def submoduleDef_48 : Prop :=
  ∀ J : Submodule ℚ (Fin 3 → ℚ), (∀ r : Fin 3 → ℚ, ∀ p ∈ J, aux_sym_1028 r p ∈ J) → J ≠ ⊥ → J = ⊤

def auxDef_7900 : Prop :=
  ∀ (n : ℕ) (X : AuxStruct10 n), auxDef_7073 X →
    (∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      ∃ ξ ∈ finsetDef_25 X.α0 X.S0, ξ ⟨i, hi⟩ = 0 ∧ ξ ⟨k, hk⟩ ≠ 0) →
    Indep X.α0 X.S0

def linearMapDef_95 : Prop :=
  ∀ (n : ℕ) (X : AuxStruct10 n), auxDef_7073 X →
    ∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      (∀ ξ ∈ finsetDef_25 X.α0 X.S0, ξ ⟨i, hi⟩ = 0 → ξ ⟨k, hk⟩ = 0) →
        ∃ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (aux_sym_1028 p r) = aux_sym_1028 (θ p) (θ r)) ∧
          ∀ ξ ∈ finsetDef_25 X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)

def auxDef_4167 (a c a' c' : ℚ) : Fin 3 → ℚ := ![a * a', -(a * c' + c * a'), c * c']

def complexSumDef_48 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun j => ∑ m : Fin 3, p m * ((θ (Pi.single m 1) j : ℚ) : ℂ)

def aux_sym_1521 (p : Fin 3 → ℂ) (w : ℂ) : ℂ := p 0 + p 1 * w + p 2 * w ^ 2

def AuxNs5395 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) : ℂ :=
  aux_sym_1521 (complexSumDef_48 θ ![z ^ 2, -2 * z, 1]) w

def complexDef_647 (z : ℂ) : ℂ := ModularForm.discriminant (UpperHalfPlane.ofComplex z)

def AuxNs3026 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) : ℂ := AuxNs5395 θ z w ^ 6 * complexDef_647 z * complexDef_647 w

def push (g : SL(2, ℤ)) (p : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![p 0 * (g 0 0 : ℚ) ^ 2 - p 1 * (g 0 0 : ℚ) * (g 0 1 : ℚ) + p 2 * (g 0 1 : ℚ) ^ 2,
    -2 * p 0 * (g 0 0 : ℚ) * (g 1 0 : ℚ) + p 1 * ((g 0 0 : ℚ) * (g 1 1 : ℚ) + (g 0 1 : ℚ) * (g 1 0 : ℚ))
      - 2 * p 2 * (g 0 1 : ℚ) * (g 1 1 : ℚ),
    p 0 * (g 1 0 : ℚ) ^ 2 - p 1 * (g 1 0 : ℚ) * (g 1 1 : ℚ) + p 2 * (g 1 1 : ℚ) ^ 2]

def linearMapDef_111 : Prop :=
  ∀ (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ),
    (∀ p r, θ (aux_sym_1028 p r) = aux_sym_1028 (θ p) (θ r)) → 0 < lam → 0 < mu →
      θ ![1, 0, 0] = lam • aux_sym_273 a c → θ ![0, 0, 1] = mu • aux_sym_273 a' c' →
        lam * mu * (c * a' - a * c') ^ 2 = 1 ∧
          θ ![0, 1, 0] = (c * a' - a * c')⁻¹ • auxDef_4167 a c a' c'

def linearMapComplexDef_8 : Prop :=
  ∀ (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ),
    (∀ p r, θ (aux_sym_1028 p r) = aux_sym_1028 (θ p) (θ r)) → 0 < lam → 0 < mu →
      θ ![1, 0, 0] = lam • aux_sym_273 a c → θ ![0, 0, 1] = mu • aux_sym_273 a' c' →
        ∀ z w : ℂ, AuxNs5395 θ z w =
          (lam : ℂ) * (((a' : ℂ) - (c' : ℂ) * w) / (((lam * (c * a' - a * c') : ℚ)) : ℂ) -
            z * ((a : ℂ) - (c : ℂ) * w)) ^ 2

def finsetDef_240 : Prop :=
  (∀ (g : SL(2, ℤ)) (p r : Fin 3 → ℚ), push g (aux_sym_1028 p r) = aux_sym_1028 (push g p) (push g r)) ∧
    (∀ (g h : SL(2, ℤ)) (p : Fin 3 → ℚ), push (g * h) p = push g (push h p)) ∧
      (∀ p : Fin 3 → ℚ, push 1 p = p) ∧
        ∀ (n : ℕ) (γ' γ : Fin n → SL(2, ℤ)) (P : AuxStruct203 n) (S0 : Finset (Fin n)) (k : S0),
          push (γ' k) (finsetDef_92 γ P S0 k) = finsetDef_92 (γ' * γ) P S0 k

def linearMapDef_94 : Prop :=
  ∀ (n : ℕ) (X : AuxStruct10 n) (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
    ∀ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (aux_sym_1028 p r) = aux_sym_1028 (θ p) (θ r)) →
      (∀ ξ ∈ finsetDef_25 X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)) →
        ∀ γ : Fin n → SL(2, ℤ), complexDef_639 X.α0 γ →
          ∀ p : Fin 3 → ℚ, θ (push (γ i) p) = push (γ k) (θ p)

def linearMapDef_45 : Prop :=
  ∀ (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ)),
    (∀ p, θ (push g p) = push h (θ p)) →
      ∀ z ∈ AuxNs14, ∀ w ∈ AuxNs14, AuxNs3026 θ (aux_sym_1354 g z) (aux_sym_1354 h w) = AuxNs3026 θ z w

def aux_sym_2306 : Prop :=
  ∀ (n : ℕ) (X : AuxStruct10 n) (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
    ∀ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (aux_sym_1028 p r) = aux_sym_1028 (θ p) (θ r)) →
      (∀ ξ ∈ finsetDef_25 X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)) →
        ∀ u ∈ AuxNs14, AuxNs3026 θ (X.α0.β u i) (X.α0.β u k) = 0

def aux_sym_5475 : Prop :=
  ∀ (n : ℕ) (C : AuxStruct209 n) (α0 : AuxStruct203 n) (S0 : Finset (Fin n)), Over α0 C → S0.Nonempty →
    S0 ⊆ C.S →
      Indep α0 S0 ∨ ∃ i ∈ S0, ∃ k ∈ S0, i ≠ k ∧
        ∃ g : Matrix (Fin 2) (Fin 2) ℤ, ∀ u ∈ AuxNs14, matrixDetComplexDef_46 g (α0.β u k) (α0.β u i)

def aux_sym_3060 : Prop := aux_sym_5475

def auxDef_13989 : Prop :=
  (aux_sym_1469 ∧ aux_sym_4450 ∧ complexDef_636 ∧ complexDef_548 ∧ auxDef_6378) ∧ aux_sym_10340 ∧ (auxDef_5370 ∧ finsetDef_161 ∧ auxDef_2050 ∧ auxDef_13372 ∧ auxDef_12022) ∧ (submoduleDef_48 ∧ auxDef_7900 ∧ linearMapDef_95) ∧
    (linearMapDef_111 ∧ linearMapComplexDef_8 ∧ finsetDef_240 ∧ linearMapDef_94 ∧ linearMapDef_45) ∧ aux_sym_2306 ∧ aux_sym_3060

def auxDef_12896 : Prop := aux_sym_1422.P.aux_sym_6704 → aux_sym_1422.P.aux_sym_8014 → aux_sym_1422.P.aux_sym_2948 → aux_sym_1422.P.aux_sym_2651 → auxDef_13989

theorem complex_eq_lem_405 (g : SL(2, ℤ)) (τ : UpperHalfPlane) :
    aux_sym_1354 g (τ : ℂ) = ((g • τ : UpperHalfPlane) : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [aux_sym_1354]

theorem aux_lem_19086 {n : ℕ} (α0 : AuxStruct203 n) : aux_sym_8606 α0 α0.β := fun _ _ => Iff.rfl

theorem aux_eq_lem_4361 {n : ℕ} (P : AuxStruct203 n) : complexDef_44 1 P = P.β := by
  funext u k
  simp [complexDef_44, aux_sym_47, aux_sym_1354]

theorem aux_lem_19050 {n : ℕ} (C : AuxStruct209 n) (P : AuxStruct203 n) (h : Over P C) : auxDef_9398 C P.β :=
  ⟨1, P, h, (aux_eq_lem_4361 P).symm⟩

theorem aux_eq_lem_7742 : aux_sym_1028 ![1, 0, 0] ![0, 0, 1] = ![0, 2, 0] := by
  ext j; fin_cases j <;> simp [aux_sym_1028]

theorem aux_eq_lem_7096 : aux_sym_1028 ![1, 0, 0] ![0, 2, 0] = ![2, 0, 0] := by
  ext j; fin_cases j <;> simp [aux_sym_1028]

theorem poly_eq_lem_197 (p r : Fin 3 → ℚ) :
    polyDef_93 (aux_sym_1028 p r) = polyDef_93 p * Polynomial.derivative (polyDef_93 r) -
      Polynomial.derivative (polyDef_93 p) * polyDef_93 r := by
  simp only [polyDef_93, aux_sym_1028, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.derivative_X_pow, map_sub, map_mul, zero_mul, zero_add,
    mul_one, Nat.cast_ofNat, map_ofNat]
  ring

theorem linear_map_eq_lem_54 :
    (∀ p r, (LinearEquiv.refl ℚ (Fin 3 → ℚ)) (aux_sym_1028 p r) =
      aux_sym_1028 ((LinearEquiv.refl ℚ (Fin 3 → ℚ)) p) ((LinearEquiv.refl ℚ (Fin 3 → ℚ)) r)) ∧
    (LinearEquiv.refl ℚ (Fin 3 → ℚ)) ![1, 0, 0] = (1 : ℚ) • aux_sym_273 1 0 ∧
    (LinearEquiv.refl ℚ (Fin 3 → ℚ)) ![0, 0, 1] = (1 : ℚ) • aux_sym_273 0 (-1) := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩ <;> (ext j; fin_cases j <;> simp [aux_sym_273])

def polyComplexFinsetDef_3 : AuxStruct209 1 where
  G := ∅
  S := Finset.univ
  c := fun _ => 0
  poly_complex_fld := fun _ _ => Polynomial.X - Polynomial.C Polynomial.X
  const := fun k hk => absurd (Finset.mem_univ k) hk
  fld_1863 := fun _ _ _ _ => Polynomial.X_sub_C_ne_zero (Polynomial.X : Polynomial ℂ)
  poly_fld := by
    intro i _ k _ x _
    have hik : i = k := Subsingleton.elim i k
    subst hik
    simp [Polynomial.evalEval]
  fibre := by
    intro i _ a
    apply Set.Subsingleton.finite
    intro x hx y hy
    funext j
    have hj : j = i := Subsingleton.elim j i
    subst hj
    rw [hx.2, hy.2]

def complexDef_401 : AuxStruct203 1 where
  e := fun _ => 1
  φ := fun _ _ => Complex.I
  B := 1
  aux_sym_3129 := 1
  diff := fun _ => differentiableOn_const _
  bound := fun _ _ _ => by simp
  fld_2935 := one_pos
  complex_dist_fld := fun _ _ _ => by simp

theorem aux_lem_10877 : Over complexDef_401 polyComplexFinsetDef_3 := by
  refine ⟨fun u _ => ?_, fun k hk => absurd (Finset.mem_univ k) hk, fun k _ => ?_⟩
  · intro F hF
    exact absurd hF (Finset.notMem_empty F)
  · rintro ⟨z, hz⟩
    have h1 := hz Complex.I (by simp [AuxNs14])
    have h2 := hz (2 * Complex.I) (by simp [AuxNs14])
    simp only [AuxStruct203.β, complexDef_401, Nat.cast_one, one_mul] at h1 h2
    apply Complex.I_ne_zero
    linear_combination h2 - h1

def finsetDef_208 : AuxStruct10 1 where
  C := polyComplexFinsetDef_3
  α0 := complexDef_401
  S0 := Finset.univ
  aux_sym_3171 := aux_lem_10877
  fld_1634 := Finset.univ_nonempty
  fld_2799 := fun x _ => Finset.mem_univ x

theorem aux_nonempty_lem_83 : Nonempty (AuxStruct10 1) := ⟨finsetDef_208⟩

end

end aux_sym_1422.I
