import Proofs.NumberField.NumberFieldMvpolyPoly35
import Proofs.NumberField.NumberFieldPlaceDerivation
import Proofs.Derivation.DerivationMatrixSubmodule2
import Proofs.NumberField.NumberFieldPlaceMvpoly5
import Proofs.NumberField.NumberFieldPlaceMvpoly27

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial NumberField Module Matrix Height aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270)
open aux_sym_4157 (aux_sym_8097)
open Fintype (card)

def auxDef_4412 {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (x : ι → F) (V : σ → ι → F) (c : ℝ) :
    Prop := ∀ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι), (∀ w, matrixDetDef_2 x V (a w) ≠ 0) →
  (∀ w, matrixDetDef_2 x V (b w) ≠ 0) → aux_sym_5267 (matrixDetDef_2 x V) (fun I s => x (I s)) a b ≤ Real.log |(discr F : ℝ)| + c

def numberFieldMvpolyFinrankDef_118 (a β : ℕ) {F σ : Type} [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] {r : ℕ}
    (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) (V : σ → σ ⊕ Fin r → F) : Prop :=
  card σ + finrank ℚ F ≤ a ∧ r ≤ 2 ^ β ∧ (∀ l, aux_sym_388 (2 ^ β) (R l)) ∧ (∀ l, x l ≠ 0) ∧ AuxNs332 (aux_sym_100 R) x V

def auxDef_10853 {F σ ν : Type} [Field F] [NumberField F] (x : σ ⊕ ν → F) (k : σ × Fin (finrank ℚ F)) : ℚ :=
  (minpoly ℚ (x (.inl k.1))).coeff k.2

def aux_sym_3113 (a β : ℕ) : ℕ := 2 ^ ((a + 11) ^ 163 * (β + 1))

def auxDef_6511 (a β : ℕ) : ℕ := auxDef_4738 0 (aux_sym_3113 a β) ^ 4

def depth (a β : ℕ) : ℕ := aux_sym_4185 (auxDef_6511 a β) 9 * aux_sym_199 (a ^ 2 + 1) (auxDef_6511 a β)

def auxDef_5744 (a β : ℕ) : ℕ := depth a β ^ (2 * a ^ 2 + 2) * auxDef_6511 a β

def AuxNs5201 : Prop := ∀ (γ : Type) [Fintype γ] (g : ℕ) (P : MvPolynomial γ ℤ) (y : γ → ℚ), aux_sym_388 g P →
  logHeight₁ (aeval y P) ≤ g * (1 + ∑ k, logHeight₁ (y k))

def AuxNs4631 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ ℚ) (𝒢' : Germ F) (ε : 𝒢.AuxNs447 𝒢') (a X L k : ℕ),
  Function.Surjective ε.e → 𝒢.AuxNs1374 a X L k → 𝒢'.AuxNs1374 a X L k

def numberFieldMvpolyFinrankDef_18 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β a' X L r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V (𝒢 : Germ ℚ) (c : σ × Fin (finrank ℚ F) → 𝒢.K),
  numberFieldMvpolyFinrankDef_118 a β R x V → aux_sym_3113 a β ≤ a' → 𝒢.s ≤ a' → a' ≤ L → 2 ≤ X →
  (∀ k, 𝒢.aux_sym_8954 X L (c k) ∧ 𝒢.z.val (c k) = auxDef_10853 x k) →
    ∃ (𝒢' : Germ F) (ε : 𝒢.AuxNs447 𝒢') (ξ : σ ⊕ Fin r → 𝒢'.K), Function.Surjective ε.e ∧
      𝒢'.AuxNs220 (aux_sym_3113 a β) X (L + aux_sym_4185 a' 1) ξ ∧ 𝒢'.z.val ∘ ξ = x ∧ (∀ l, aeval ξ (aux_sym_100 R l) = 0) ∧
        auxDef_11208 (aux_sym_3113 a β) (ε.j ∘ c) (Fin.elim0 : Fin 0 → 𝒢'.K) ξ

def numberFieldDerivationMatrixDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (ι μ β : Type) [Fintype μ] [Fintype β]
  (n M s : ℕ) (Λ : ℝ) (ξ : ι → 𝒢.K) (f : μ → 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (y : μ → ℚ) (U : Matrix β μ ℚ)
  (C : Matrix (Fin s) β ℚ), 2 ≤ M → 𝒢.aux_sym_57 n M ξ f (Fin.elim0 : Fin 0 → _) u → (∀ l, y l ≠ 0 ∧ 𝒢.z.val (f l) = y l) →
  𝒢.aux_sym_6674 u f = U.map Rat.cast → (∀ w i, AuxNs3116 w (Real.exp Λ) y ((C * U) i)) →
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ 4 * n ^ 2 * (finrank ℚ F + 2) * Real.log M ∧
      auxDef_2803 N (Λ + Real.log M + 1) (𝒢.z.val ∘ ξ) (C.map Rat.cast * 𝒢.aux_sym_6674 u ξ)

def mvpolyMatrixCardDef_3 : Prop := ∀ (F σ ν : Type) [Field F] [CharZero F] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (𝒢 : Germ F) (a X L : ℕ) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (ξ : σ ⊕ ν → 𝒢.K) (V : Matrix σ (σ ⊕ ν) F), 𝒢.AuxNs1374 a X L 3 →
  card σ ≤ a → (∀ l, 𝒢.aux_sym_8954 X L (ξ l)) → (∀ i, aeval ξ (ρ i) = 0) → AuxNs332 ρ (𝒢.z.val ∘ ξ) V →
    ∃ (s : ℕ) (e : Fin s ↪ σ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (A : Matrix (Fin s) (σ ⊕ ν) F)
      (N : Matrix (Fin 𝒢.s) (Fin s) F), AlgebraicIndependent ℚ (ξ ∘ .inl ∘ e) ∧ 𝒢.aux_sym_6674 𝒢.D ξ = N * A ∧ N.rank = s ∧
      A = A.submatrix id .inl * V ∧ A.submatrix id (.inl ∘ e) = 1 ∧ ∀ i ∉ Set.range e,
        let c : Option (Fin s) → σ ⊕ ν := fun o => .inl (o.elim i e)
        let x := 𝒢.z.val ∘ ξ
        aux_sym_270 X (size (L + aux_sym_4185 a 2)) (P i) ∧ aeval (x ∘ c) (P i) = 0 ∧ aeval (x ∘ c) (pderiv none (P i)) ≠ 0 ∧
          ∀ k, ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o) = 0

def auxDef_4379 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (a β X L r : ℕ) (J : ℝ)
  (𝒢 : Germ ℚ) (𝒢' : Germ F) (ε : 𝒢.AuxNs447 𝒢') (c : σ × Fin (finrank ℚ F) → 𝒢.K) (ξ : σ ⊕ Fin r → 𝒢'.K),
  card σ + finrank ℚ F ≤ a → 𝒢.aux_decl_607 (auxDef_6511 a β) X L (depth a β * L) J → (∀ k, 𝒢.T k ∈ Set.range c) →
  (∀ k, 𝒢.aux_sym_8954 X L (c k) ∧ logHeight₁ (𝒢.z.val (c k)) ≤ 2 * J) → Function.Surjective ε.e →
  𝒢'.AuxNs220 (aux_sym_3113 a β) X (L + aux_sym_4185 (auxDef_6511 a β) 1) ξ →
  auxDef_11208 (aux_sym_3113 a β) (ε.j ∘ c) (Fin.elim0 : Fin 0 → 𝒢'.K) ξ →
    ∃ e : Matrix (Fin 𝒢'.s) (Fin 𝒢'.s) F, e.det ≠ 0 ∧ ∀ (s : ℕ) (I : Fin s → Fin 𝒢'.s), ∃ N : ℕ,
      0 < N ∧ Real.log N ≤ J / (2 ^ (β + 3) * a ^ 2) ∧
        auxDef_2803 N (J / (2 ^ (β + 1) * a ^ 2)) (𝒢'.z.val ∘ ξ) (e.submatrix I id * 𝒢'.aux_sym_6674 𝒢'.D ξ)

def numberFieldMvpolyFinrankDef_92 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β X L r : ℕ) (J : ℝ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V (𝒢 : Germ ℚ) (c : σ × Fin (finrank ℚ F) → 𝒢.K),
  numberFieldMvpolyFinrankDef_118 a β R x V → 𝒢.aux_decl_607 (auxDef_6511 a β) X L (depth a β * L) J → (∀ k, 𝒢.T k ∈ Set.range c) →
  (∀ k, 𝒢.aux_sym_8954 X L (c k) ∧ 𝒢.z.val (c k) = auxDef_10853 x k ∧ logHeight₁ (auxDef_10853 x k) ≤ 2 * J) →
    aux_sym_6190 (2 ^ size (depth a β * L)) (x ∘ .inl) ∨ auxDef_4412 x V (J / 2 ^ β)

def numberFieldMvpolyOptionDef : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V, numberFieldMvpolyFinrankDef_118 a β R x V →
  (2 ^ size (auxDef_5744 a β) : ℕ) ≤ ∑ i, logHeight₁ (x (.inl i)) →
    aux_sym_6190 (2 ^ size (auxDef_5744 a β)) (x ∘ .inl) ∨ auxDef_4412 x V ((∑ i, logHeight₁ (x (.inl i))) / 2 ^ β)

def numberFieldMvpolyOptionDef_2 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V, numberFieldMvpolyFinrankDef_118 a β R x V →
    auxDef_4412 x V (aux_sym_3113 a β * (1 + ∑ i, logHeight₁ (x (.inl i))))

def auxDef_13710 : Prop := ∀ a β, aux_sym_3113 a β * (1 + 2 ^ size (auxDef_5744 a β)) ≤ auxDef_2572 a β

def AuxNs1471 : Prop := auxDef_8382 → AuxNs3435 → (∀ a, AuxNs5243 a (aux_sym_6031 a)^[81]) → auxDef_10347 → mvpolyAlgHomFinsetDef_7 →
  numberFieldMvpolyFinrankDef_18
def AuxNs1636 : Prop := aux_sym_6479.aux_sym_340.AuxNs5228 → One.AuxNs4575 → AuxNs4600 → numberFieldDerivationMatrixDef
def AuxNs5309 : Prop := derivationMvpolyLogDef → sumDef_148 → auxDef_230 → mvpolyMatrixCardDef_3
def auxDef_1365 : Prop := derivationMvpolyLogDef → auxDef_10347 → logDef_148 → AuxNs5201 → AuxNs4631 → auxDef_12666 → linIndepExpDef_2 →
  numberFieldDerivationMatrixDef → auxDef_4379
def AuxNs3033 : Prop := AuxNs3435 → derivationMvpolyLogDef → logDef_148 → AuxNs4631 → numberFieldMvpolyFinrankDef_18 → auxDef_4379 → mvpolyMatrixCardDef_3 → auxDef_218 →
  cardDef_77 → numberFieldMvpolyFinrankDef_92
def AuxNs1226 : Prop := AuxNs1934.aux_sym_340.numberFieldFinrankCoeffDef → derivationMvpolyLogDef → auxDef_10347 → logDef_148 → auxDef_78 → numberFieldMvpolyFinrankDef_92 →
  numberFieldMvpolyOptionDef
def AuxNs4439 : Prop := auxDef_8382 → AuxNs3435 → AuxNs296.numberFieldSumDef_6 → AuxNs3273 numberFieldSumDef_3 → AuxNs3273 mvpolyCardDef_13 →
  AuxNs3273 AuxNs5666.AuxNs1919 → numberFieldMvpolyOptionDef_2
def AuxNs6026 : Prop := logDef_148 → auxDef_13710
def AuxNs6779 : Prop := numberFieldMvpolyOptionDef → numberFieldMvpolyOptionDef_2 → auxDef_13710 → auxDef_2698

end aux_sym_5167.V.AuxNs1303
