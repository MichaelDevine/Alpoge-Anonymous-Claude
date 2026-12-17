import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly6
import Proofs.Derivation.DerivationMvpolyPoly12
set_option autoImplicit false
noncomputable section
namespace aux_sym_10004.L
open MvPolynomial
open AuxNs

section
variable {k : Type} [Field k] {N : ℕ}
def aux_sym_34 (f : AuxNs.aux_sym_328 k N) (q : aux_sym_7951 k N) : Prop := ∃ c : k, f.pull q = C c * q ^ f.d
def AuxNs262 (f : AuxNs.aux_sym_328 k N) (q : aux_sym_7951 k N) : Prop := Prime q ∧ AuxNs781 q ∧ ∃ l, 0 < l ∧ aux_sym_34 (f.pow l) q
def AuxNs21 (f : AuxNs.aux_sym_328 k N) : Prop := ∃ q q', AuxNs262 f q ∧ AuxNs262 f q' ∧ ¬ Associated q q'
def aux_sym_378 (n : Fin (N + 1) → k) : aux_sym_7951 k N := ∑ i, C (n i) * X i
def aux_sym_5331 (v : Fin (N + 1) → k) (q : aux_sym_7951 k N) : aux_sym_7951 k N := ∑ i, C (v i) * pderiv i q
def evalDef_14 (A B D : aux_sym_7951 k 2) : Prop := ∀ y, eval y A = 0 → eval y B = 0 → eval y D = 0 → y = 0
end
abbrev P (N : ℕ) := aux_sym_7951 aux_sym_7787 N
abbrev aux_sym_5412 (N : ℕ) := AuxNs.aux_sym_328 aux_sym_7787 N

def primeDef_72 : Prop := ∀ N (f : aux_sym_5412 N) (p : P N), Prime p → ∃ q, Prime q ∧ ∀ a, p ∣ f.pull a ↔ q ∣ a
def auxDef_3078 : Prop := (∀ A B : P 1, (∀ y, eval y A = 0 → eval y B = 0 → y = 0) → IsRelPrime A B) ∧
  ∀ n : Fin 3 → aux_sym_7787, n ≠ 0 → Prime (aux_sym_378 n) ∧ ∀ A : P 2, (eval 0 A = 0 → ∃ y, y ≠ 0 ∧ eval y (aux_sym_378 n) = 0 ∧ eval y A = 0) ∧
    ∀ p s, n = crossProduct p s → (∀ a b : aux_sym_7787, eval (a • p + b • s) A = 0) → aux_sym_378 n ∣ A
def auxDef_5346 : Prop := ∀ (A B D u : P 2) (n : ℕ), AuxNs781 A → AuxNs781 B → AuxNs781 D → 0 < A.totalDegree → 0 < B.totalDegree →
  0 < D.totalDegree → evalDef_14 A B D → D ^ n * u ∈ Ideal.span {A, B} → u ∈ Ideal.span {A, B}
def auxDef_11674 : Prop := auxDef_3078 → auxDef_5346
def auxDef_6107 : Prop := ∀ N (f : aux_sym_5412 N), 2 ≤ f.d → (∀ q, Prime q → aux_sym_34 f q → q ^ (f.d - 1) ∣ f.aux_sym_211) ∧
  (∀ q l n, aux_sym_34 (f.pow l) q → aux_sym_34 (f.pow (l * n)) q) ∧
  ∀ s : Finset (P N), (∀ q ∈ s, AuxNs262 f q) → (∀ q ∈ s, ∀ q' ∈ s, Associated q q' → q = q') → ∑ q ∈ s, q.totalDegree ≤ N + 1
def auxDef_4247 : Prop := primeDef_72 → auxDef_6107
def auxDef_9964 : Prop := ∀ N (f : aux_sym_5412 N) (M q : P N), AuxNs781 M → aux_sym_34 f M → Prime q → q ∣ M → AuxNs262 f q
def auxDef_5117 : Prop := primeDef_72 → auxDef_9964
def primeDef_50 : Prop := ∀ (f : aux_sym_5412 2) (q : P 2), 2 ≤ f.d → Prime q → q.IsHomogeneous 2 → ¬ aux_sym_34 f q
def auxDef_7838 : Prop := auxDef_3078 → auxDef_5346 → primeDef_50
def auxDef_4762 : Prop := ∀ q : P 2, Prime q → q.IsHomogeneous 3 → ∃ v w n : Fin 3 → aux_sym_7787, v ≠ 0 ∧ n ≠ 0 ∧ aux_sym_378 n ∣ aux_sym_5331 v q ∧
  evalDef_14 (aux_sym_378 n) (aux_sym_5331 w q) q
def auxDef_2721 : Prop := auxDef_3078 → auxDef_4762
def primeDef_89 : Prop := ∀ (f : aux_sym_5412 2) (q : P 2), 2 ≤ f.d → Prime q → q.IsHomogeneous 3 → ¬ aux_sym_34 f q
def auxDef_12072 : Prop := primeDef_72 → auxDef_3078 → auxDef_5346 → auxDef_6107 → auxDef_4762 → primeDef_89
def mvpolyPolyCoeffDef_15 : Prop := ∀ (σ R : Type) [CommRing R] [Algebra aux_sym_7787 R] (g : σ → Polynomial R) (b : σ → ℕ) (φ : MvPolynomial σ aux_sym_7787)
  (n : ℕ), (∀ i, (g i).natDegree ≤ b i) → weightedTotalDegree b φ ≤ n → (aeval g φ).natDegree ≤ n ∧
    (aeval g φ).coeff n = aeval (fun i => (g i).coeff (b i)) (weightedHomogeneousComponent b n φ)
def auxDef_3277 : Prop := ∀ (f f' : aux_sym_5412 2) (G H : Fin 3 → P 2) (e e' : ℕ), 3 ≤ f.d → f'.d = f.d → 0 < e → 0 < e' →
  (∀ i, (G i).IsHomogeneous e ∧ (H i).IsHomogeneous e') → f.F 2 = X 2 ^ f.d → f'.F 2 = X 2 ^ f.d → G 2 = X 2 ^ e →
    H 2 = X 2 ^ e' → (∃ i, ¬ X 2 ∣ G i) → (∃ i, ¬ X 2 ∣ H i) → (∀ i, bind₁ G (H i) = X 2 ^ (e * e' - 1) * X i) →
    (∀ i, bind₁ H (G i) = X 2 ^ (e * e' - 1) * X i) → (∀ i, bind₁ G (f'.F i) = f.pull (G i)) → e = 1
def auxDef_10047 : Prop := auxDef_3078 → mvpolyPolyCoeffDef_15 → auxDef_3277
def auxDef_2537 : Prop := ∀ N (k : ℕ) (γ : Fin (N + 1) → P N), 1 ≤ N → auxDef_6619 k γ → ∃ (G H : Fin (N + 1) → P N) (h M M' : P N) (e e' : ℕ),
  h ≠ 0 ∧ (∀ i, γ i = h * G i ∧ (G i).IsHomogeneous e ∧ (H i).IsHomogeneous e') ∧ AuxNs781 M ∧ AuxNs781 M' ∧
    (∀ p, Prime p → (∃ i, ¬ p ∣ G i) ∧ ∃ i, ¬ p ∣ H i) ∧ (∀ i, bind₁ G (H i) = M * X i ∧ bind₁ H (G i) = M' * X i) ∧
    M.totalDegree + 1 = e * e' ∧ bind₁ G M' = M ^ e ∧ Function.Injective (bind₁ G) ∧ (e = 1 → aux_sym_9993 γ)
def auxDef_3655 : Prop := auxDef_3078 → auxDef_2537 → auxDef_12429
def auxDef_11668 : Prop := ∀ (f f' : aux_sym_5412 2) (k : ℕ) (γ : Fin 3 → P 2), 2 ≤ f.d → f'.d = f.d → auxDef_6619 k γ →
  (∀ i j, f.pull (γ i) * bind₁ γ (f'.F j) = f.pull (γ j) * bind₁ γ (f'.F i)) → aux_sym_9993 γ ∨ AuxNs21 f ∨ AuxNs21 f'
def auxDef_2713 : Prop := primeDef_72 → auxDef_6107 → auxDef_9964 → primeDef_50 → primeDef_89 → auxDef_3277 → auxDef_2537 → auxDef_11668
def auxDef_12057 : Prop := ∃ c : ℕ, ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs1847 K δ) (σ : K →+* aux_sym_7787) (g : aux_sym_5412 2),
  g.d = δ → (∀ i, g.F i = map σ (f.F i)) → AuxNs21 g → ¬ AuxStruct27 (c * Module.finrank ℚ K ^ 4) {x : auxDef_270 K 2 | x ≠ 0 ∧ f.AuxStruct28 x}
def auxDef_6466 : Prop := auxDef_6107 → primeDef_50 → primeDef_89 → auxDef_12057
def auxDef_8005 : Prop := auxDef_11668 → auxDef_12057 → aux_sym_556

end aux_sym_10004.L
