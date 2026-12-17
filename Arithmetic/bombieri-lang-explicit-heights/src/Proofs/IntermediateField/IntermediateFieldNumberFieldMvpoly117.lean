import Proofs.NumberField.NumberFieldPlaceMvpoly16
import Proofs.NumberField.NumberFieldFinrankIdeal6

namespace aux_sym_5167.IntermediateFieldNumberFieldNs46
def aux_sym_6090 (q n : ℕ) : ℕ := (2 * n + 4) ^ 4 ^ (q + 1)
def auxDef_3758 (n : ℕ) : ℕ := aux_sym_6090 (2 * n + 1) (6 * n + 6) ^ 4
end aux_sym_5167.IntermediateFieldNumberFieldNs46

noncomputable section
namespace aux_sym_5167.IntermediateFieldNumberFieldNs46
open NumberField Height MvPolynomial Module AuxNs409

def mvpolyAevalDef_110 {F ι τ : Type} [Field F] [Fintype τ] {Λ : Set τ} (s : AuxNs134 F Λ) (ρ : ι → MvPolynomial τ F) : Prop :=
  ∀ x y : τ → AlgebraicClosure F, x ≠ 0 → (∀ l ∈ Λ, x l ≠ 0) → (∀ i, aeval x (ρ i) = 0) → AuxNs410 ρ x y →
    (∀ a b c, x c ^ (s.W + s.k) * s.aux_sym_42 a b x y = x b ^ (s.W + s.k) * s.aux_sym_42 a c x y) ∧
      ∀ a b (t : AlgebraicClosure F), s.aux_sym_42 a b x (y + t • x) = s.aux_sym_42 a b x y

def AuxNs203 (aux_sym_889 : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : AuxNs134 F Λ) (z : τ → F), finrank ℚ F ∈ 𝒟 → aux_sym_889 ∨ Λ = ∅ → Fintype.card ι ≤ n → Fintype.card τ ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → s.m ≤ n → s.W ≤ n → s.k ≤ n → mvpolyAevalDef_110 s ρ →
    (∀ l ∈ Λ, z l ≠ 0) → (∀ i, eval z (ρ i) = 0) → s.MvpolyAlgHomStruct2 ρ z →
      (s.k / s.m - 1 / (n + 1) : ℝ) * logHeight z ≤ numberFieldIdealLogDef_6 (fun _ => ()) Λ z +
        A n * (aux_decl_970 ρ + finrank ℚ F) + B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def auxDef_122 : Prop := ∃ A C, AuxNs203 True Set.univ A C C
def aux_sym_6479 : Prop := ∀ d, ∃ A C, AuxNs203 True {d} A (fun _ _ => 1) C
def AuxNs2938 : Prop := ∃ A C, Computable A ∧ Computable₂ C ∧ AuxNs203 False Set.univ A C C
def aux_sym_10058 : Prop := ∃ (A B : ℕ → ℕ) (C : ℕ → ℕ → ℕ), AuxNs203 True Set.univ A (fun n _ => B n) C

def AuxNs3896 : Prop := ∀ (q n : ℕ) (ι F : Type) [Fintype ι] [Field F] [NumberField F]
  (f P : MvPolynomial (Fin (q + 1)) F) (ρ : ι → MvPolynomial (Fin (q + 1)) F) (H : ℝ),
  Fintype.card ι ≤ (n + 1) ^ (q + 1) → (finSuccEquiv F q f).Monic → f.totalDegree = (finSuccEquiv F q f).natDegree →
    f.totalDegree ≤ n → P.totalDegree ≤ n → (∀ i, (ρ i).totalDegree ≤ n) → (∀ α, aux_sym_4157.ht (f.coeff α) ≤ H) →
    (∀ i α, aux_sym_4157.ht ((ρ i).coeff α) ≤ H) →
    (∃ x : Fin (q + 1) → AlgebraicClosure F, aeval x f = 0 ∧ (∀ i, aeval x (ρ i) = 0) ∧ aeval x P ≠ 0) →
    ∃ (ρ' : Set (MvPolynomial (Fin q) F)) (P' : MvPolynomial (Fin q) F), P'.totalDegree ≤ 2 * n ^ 2 ∧
      (∀ g ∈ ρ', g.totalDegree ≤ 2 * n ^ 2 ∧ ∀ α, aux_sym_4157.ht (g.coeff α) ≤ (n + 2) ^ (2 * q + 8) * (H + 1)) ∧
      (∃ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ', aeval x g = 0) ∧ aeval x P' ≠ 0) ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra F L] (x : Fin q → L), (∀ g ∈ ρ', aeval x g = 0) → aeval x P' ≠ 0 →
        ∃ ξ : L, aeval (Fin.cons ξ x : Fin (q + 1) → L) f = 0 ∧ (∀ i, aeval (Fin.cons ξ x : Fin (q + 1) → L) (ρ i) = 0) ∧
          aeval (Fin.cons ξ x : Fin (q + 1) → L) P ≠ 0

def intermediateFieldNumberFieldMvpolyDef_4 : Prop := ∀ (q n : ℕ) (F : Type) [Field F] [NumberField F] (ρ : Set (MvPolynomial (Fin q) F))
  (P : MvPolynomial (Fin q) F) (H : ℝ), 0 ≤ H → P.totalDegree ≤ n →
    (∀ g ∈ ρ, g.totalDegree ≤ n ∧ ∀ α, aux_sym_4157.ht (g.coeff α) ≤ H) →
    (∃ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ, aeval x g = 0) ∧ aeval x P ≠ 0) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (x : Fin q → L), finrank F L ≤ aux_sym_6090 q n ∧
      IntermediateField.adjoin F (Set.range x) = ⊤ ∧ (∀ i, aux_sym_4157.ht (x i) ≤ aux_sym_6090 q n * (H + 1)) ∧
      (∀ g ∈ ρ, aeval x g = 0) ∧ aeval x P ≠ 0
def auxDef_4607 : Prop := AuxNs3896 → intermediateFieldNumberFieldMvpolyDef_4

def numberFieldMvpolyLinearMapDef : Prop := ∀ (q n : ℕ) (F : Type) [Field F] [NumberField F] (ρ : Set (MvPolynomial (Fin q) F))
  (P : MvPolynomial (Fin q) F) (H : ℝ), 0 ≤ H → P.totalDegree ≤ n →
    (∀ g ∈ ρ, g.totalDegree ≤ n ∧ ∀ α, aux_sym_4157.ht (g.coeff α) ≤ H) →
    (∃ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ, aeval x g = 0) ∧ aeval x P ≠ 0) →
    ∃ φ : MvPolynomial (Fin q) F →ₗ[F] F, φ P ≠ 0 ∧
      (∀ α : Fin q →₀ ℕ, α.degree ≤ n → aux_sym_4157.ht (φ (monomial α 1)) ≤ (q + n + 1) * aux_sym_6090 q n ^ 3 * (H + 1)) ∧
      ∀ Q, (∀ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ, aeval x g = 0) → aeval x Q = 0) → φ Q = 0
def auxDef_10833 : Prop := intermediateFieldNumberFieldMvpolyDef_4 → numberFieldMvpolyLinearMapDef

def numberFieldMvpolyFinrankDef_102 : Prop := ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ)
  (ρ : ι → MvPolynomial τ F) (s : AuxNs134 F Λ), Fintype.card τ ≤ n → (∀ i, (ρ i).totalDegree ≤ n) →
    s.m ≤ n → s.W ≤ n → s.k ≤ n → mvpolyAevalDef_110 s ρ → ∃ s' : AuxNs134 F Λ, s'.m = s.m ∧ s'.W = s.W ∧ s'.k = s.k ∧
      mvpolyAevalDef_110 s' ρ ∧ aux_decl_970 s'.σ ≤ auxDef_3758 n * (aux_decl_970 ρ + finrank ℚ F) ∧
      ∀ a, ∃ c : Fin s'.N → F, ∀ b, s.σ (a, b) = ∑ a', c a' • s'.σ (a', b)
def auxDef_2345 : Prop := numberFieldMvpolyLinearMapDef → numberFieldMvpolyFinrankDef_102

def auxDef_12963 : Prop := numberFieldMvpolyFinrankDef_102 → ∀ aux_sym_889 𝒟 A B C, numberFieldMvpolyFinrankDef_98 aux_sym_889 𝒟 A B C →
  AuxNs203 aux_sym_889 𝒟 (fun n => A n * (auxDef_3758 n + 1)) B C

end aux_sym_5167.IntermediateFieldNumberFieldNs46
