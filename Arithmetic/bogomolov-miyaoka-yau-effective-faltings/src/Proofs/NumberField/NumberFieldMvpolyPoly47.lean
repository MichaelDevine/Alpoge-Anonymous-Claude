import Proofs.WittVector.WittNumberFieldPlace4
import Proofs.Polynomial.PolyPrimeNorm

noncomputable section
namespace aux_sym_5167.D
open Polynomial NumberField

section Ring
variable {R : Type} [CommRing R]

def AuxNs5388 (A T : ℕ) (u : R[X][X]) : Prop := u.natDegree ≤ A ∧ ∀ i, (u.coeff i).natDegree ≤ T

def aux_decl_807 (u : R[X][X]) : R[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def polyDef_73 (G u : R[X][X]) : R[X][X] := derivative G * aux_decl_807 u - aux_decl_807 G * derivative u

def mvpolyPolyAevalDef_18 (G : (MvPolynomial (Fin 2) R)[X]) : R[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : R[X]), (Polynomial.X : R[X])]).toRingHom

def auxDef_8103 (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : ℕ × ℕ :=
  ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)

def polyDef_174 (e : ℕ × ℕ) : R[X][X] := monomial e.1 (monomial e.2 1)

def auxDef_1910 (P : R[X][X]) (e : ℕ × ℕ) : R := (P.coeff e.1).coeff e.2

def polyDef_202 (G u : R[X][X]) : R[X][X] := derivative G * polyDef_73 G u - u * polyDef_73 G (derivative G)

def auxDef_8193 (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)

def auxDef_12128 (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)

def polyMatrixDef_4 (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((3 * N + 1) * (3 * a * N + 1))) (Fin (auxDef_8193 a N)) R := fun o c =>
  auxDef_1910 (Fin.addCases (motive := fun _ => R[X][X]) (fun aux_sym_1945 => polyDef_202 G (polyDef_174 (auxDef_8103 (N - 1) (a * N) aux_sym_1945)))
    (fun aux_sym_4323 => -(G * polyDef_174 (auxDef_8103 (2 * N) (2 * a * N) aux_sym_4323))) c) (auxDef_8103 (3 * N) (3 * a * N) o)

def polyMatrixDef_6 (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((2 * N + 1) * (2 * a * N + 1))) (Fin (auxDef_12128 a N)) R := fun o c =>
  auxDef_1910 (Fin.addCases (motive := fun _ => R[X][X]) (fun aux_sym_822 => polyDef_174 (auxDef_8103 (N - 1) (a * N) aux_sym_822) * G)
    (fun aux_sym_1371 => polyDef_174 (auxDef_8103 (N - 1) (a * N) aux_sym_1371) * derivative G) c) (auxDef_8103 (2 * N) (2 * a * N) o)
end Ring

def polyDef_18 {K : Type} [Field K] (G u w : K[X][X]) : Prop :=
  derivative G * aux_decl_696 G u - u * aux_decl_696 G (derivative G) = G * w

def polyRingHomDef_4 : Prop :=
  ∀ (a N : ℕ) (R : Type) [CommRing R] (G : R[X][X]) (K : Type) [Field K] (φ : R →+* K), 1 ≤ N →
    AuxNs5388 N (a * N) (G.map (mapRingHom φ)) →
    ((∀ u w : K[X][X], AuxNs5388 (N - 1) (a * N) u → AuxNs5388 (2 * N) (2 * a * N) w → polyDef_18 (G.map (mapRingHom φ)) u w →
        w = 0 ∧ ∃ c : K, u = C (C c) * derivative (G.map (mapRingHom φ))) →
      auxDef_8193 a N ≤ ((polyMatrixDef_4 a N G).map φ).rank + 1) ∧
    (derivative (G.map (mapRingHom φ)) ≠ 0 → ∀ u w : K[X][X], AuxNs5388 (N - 1) (a * N) u → AuxNs5388 (2 * N) (2 * a * N) w →
      polyDef_18 (G.map (mapRingHom φ)) u w → (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative (G.map (mapRingHom φ))) →
      ((polyMatrixDef_4 a N G).map φ).rank + 2 ≤ auxDef_8193 a N) ∧
    ((∀ x y : K[X][X], AuxNs5388 (N - 1) (a * N) x → AuxNs5388 (N - 1) (a * N) y →
        x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → x = 0 ∧ y = 0) →
      auxDef_12128 a N ≤ ((polyMatrixDef_6 a N G).map φ).rank) ∧
    (∀ x y : K[X][X], AuxNs5388 (N - 1) (a * N) x → AuxNs5388 (N - 1) (a * N) y →
      x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → (x ≠ 0 ∨ y ≠ 0) →
      ((polyMatrixDef_6 a N G).map φ).rank < auxDef_12128 a N)

def polyAlgHomDef_18 : Prop :=
  polyDef_212 → ∀ (L : Type) [Field L] [CharZero L] (N : ℕ) (G : L[X][X]), G.Monic → G.natDegree = N → 1 ≤ N →
    Irreducible (G.map (mapRingHom (algebraMap L (AlgebraicClosure L)))) →
    (∀ u w : L[X][X], u.natDegree ≤ N - 1 → polyDef_18 G u w → w = 0 ∧ ∃ c : L, u = C (C c) * derivative G) ∧
    (∀ x y : L[X][X], y.natDegree < N → x * G + y * derivative G = 0 → x = 0 ∧ y = 0)

def polyDef_179 : Prop :=
  polyDef_215 → ∀ (K : Type) [Field K] (p : ℕ) [CharP K p] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
    G₁.Monic → G₂.Monic → 1 ≤ G₁.natDegree → 1 ≤ G₂.natDegree → G.natDegree = N → N < p → aux_sym_7418 a (a * N : ℕ) G →
    derivative G ≠ 0 ∧
    ((∃ u w : K[X][X], AuxNs5388 (N - 1) (a * N) u ∧ AuxNs5388 (2 * N) (2 * a * N) w ∧ polyDef_18 G u w ∧
        (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative G)) ∨
      (∃ x y : K[X][X], AuxNs5388 (N - 1) (a * N) x ∧ AuxNs5388 (N - 1) (a * N) y ∧ x * G + y * derivative G = 0 ∧
        (x ≠ 0 ∨ y ≠ 0)))

def auxDef_5863 (a N : ℕ) : ℕ := 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4

def numberFieldMvpolyLogDef_2 : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ : ℝ), 0 ≤ Λ →
    AuxNs6769 a N aux_sym_5294 → (∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    (∀ i j, Real.log (max 1 (house ((polyMatrixDef_4 a N (mvpolyPolyAevalDef_18 aux_sym_5294) i j : 𝓞 F) : F))) ≤ 2 * Λ + Real.log (auxDef_5863 a N)) ∧
    (∀ i j, Real.log (max 1 (house ((polyMatrixDef_6 a N (mvpolyPolyAevalDef_18 aux_sym_5294) i j : 𝓞 F) : F))) ≤ 2 * Λ + Real.log (auxDef_5863 a N))

end aux_sym_5167.D
