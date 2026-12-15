import Proofs.MatrixLinear.MatrixLinearNs2726Iff160

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418
open MatrixLinearNs2726

abbrev polynomialRingsDef_1176 (ι : Type) := (ι → ℝ) → ℂ
section
variable {I : Type} [Fintype I] [DecidableEq I]
def CoreArithmeticNs2090 (L : List (CoreArithmeticNs2252 I)) (D : ℕ) (f : polynomialRingsDef_1176 I) : Prop :=
  (fun x => (f x).re) ∈ W L ^ D ∧ (fun x => (f x).im) ∈ W L ^ D
def Ext {ν : Type} (L : List (CoreArithmeticNs2252 I)) (F : ν → polynomialRingsDef_1176 I) (L' : List (CoreArithmeticNs2252 I)) : Prop :=
  ∀ f ∈ L', f ∈ L ∨ ∃ a, f = (fun x => (F a x).re) ∨ f = fun x => (F a x).im
def core_arithmetic_eq_of_prime_lem_4 {κ : Type} {n : ℕ} (e : Fin n × I ↪ κ) (L : List (CoreArithmeticNs2252 I)) : List (CoreArithmeticNs2252 κ) :=
  (List.finRange n).flatMap fun i => L.map (pull fun j => e (i, j))
def CardStruct90 (L : List (CoreArithmeticNs2252 I)) (c b : ℕ) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (n : ℕ) (e : Fin n × I ↪ κ) (S : ℕ) (H : κ → CoreArithmeticNs2252 κ) (P : Finset (κ → ℝ)),
    b ≤ S → Fintype.card κ ≤ S → n ≤ S → (∀ i, H i ∈ W (core_arithmetic_eq_of_prime_lem_4 e L) ^ S) →
    (∀ p ∈ P, (∀ i, H i p = 0) ∧ MatrixLinearNs2330 H p) → P.card ≤ absDef_436 c S
def IsPolynomialRingsEqPred1404 (f : polynomialRingsDef_1176 I) : Prop := ∀ k : ℕ, ContDiff ℝ k f
def derivDef_70 (j : I) (f : polynomialRingsDef_1176 I) : polynomialRingsDef_1176 I := fun x => fderiv ℝ f x (Pi.single j 1)
end

def PolynomialRingsStruct140 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (CoreArithmeticNs2252 I)) (b : ℕ), 16 ≤ b → L.length ≤ b →
  Chain2 b L → CardStruct90 L 4 b
def IsMatrixLinearEqZeroPred12 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L L' : List (CoreArithmeticNs2252 I)) (c b : ℕ) (ν : Type) [Fintype ν]
  (φ : ν → polynomialRingsDef_1176 I) (q : ν → ℕ → polynomialRingsDef_1176 I), 16 ≤ b → CardStruct90 L c b → (∀ f ∈ L, CoreArithmeticNs3798 f) → Fintype.card ν ≤ b → (∀ a, IsPolynomialRingsEqPred1404 (φ a)) →
  (∀ a k, CoreArithmeticNs2090 L b (q a k)) → (∀ a x, ∑ k ∈ Finset.range (b + 1), q a k x * φ a x ^ k = 0) →
  (∀ a, Dense {x | ∑ k ∈ Finset.range b, (k + 1) * q a (k + 1) x * φ a x ^ k ≠ 0}) → Ext L φ L' → CardStruct90 L' (c + 1) b
def SumStruct4 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L L' : List (CoreArithmeticNs2252 I)) (c b : ℕ) (r μ : Type) [Fintype r]
  [DecidableEq r] [Fintype μ] (G G' : (I → ℝ) → Matrix r r ℂ) (Ω : I → (I → ℝ) → Matrix r r ℂ) (ψ : μ → CoreArithmeticNs2252 I),
  16 ≤ b → 2 ≤ c → CardStruct90 L c b → IsMatrixLinearMemPred44 b L → Fintype.card r ≤ b → Fintype.card μ ≤ b →
  (∀ a a', IsPolynomialRingsEqPred1404 fun x => G x a a') → (∀ j a a', CoreArithmeticNs2090 L b fun x => Ω j x a a') →
  (∀ j x a a', derivDef_70 j (fun y => G y a a') x = (G x * Ω j x) a a') →
  (∀ x, G x * G' x = 1 ∧ ∀ a a', ‖G x a a'‖ ≤ b ∧ ‖G' x a a'‖ ≤ b) →
  (∀ l, ψ l ∈ W L ^ b ∧ ∀ x, |ψ l x| ≤ b) →
  (∀ x ξ a a', ‖fderiv ℝ (fun y => G y a a') x ξ‖ ≤ b * ∑ l, |fderiv ℝ (ψ l) x ξ|) →
  Ext L (fun (p : r × r) x => G x p.1 p.2) L' → CardStruct90 L' (c + 4) b
def IsFinrankPrimeValExistsPred : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (CoreArithmeticNs2252 I)) (c b : ℕ), 16 ≤ b → 2 ≤ c → IsMatrixLinearMemPred44 b L →
  CardStruct90 L c b → ∃ K : ArtinGaloisNs950 c, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : I ↪ κ) (S : ℕ), b ≤ S → Fintype.card κ ≤ S →
    K.ok S (L.map (pull e))
def NormStruct40 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (CoreArithmeticNs2252 I)) (D D' : ℕ) (f f' : polynomialRingsDef_1176 I),
  (∀ z : ℂ, CoreArithmeticNs2090 L D fun _ => z) ∧ (∀ u ∈ W L ^ D, CoreArithmeticNs2090 L D fun x => (u x : ℂ)) ∧
  (CoreArithmeticNs2090 L D f → (D ≤ D' → CoreArithmeticNs2090 L D' f) ∧ (CoreArithmeticNs2090 L D f' → CoreArithmeticNs2090 L D (f + f')) ∧ (CoreArithmeticNs2090 L D' f' → CoreArithmeticNs2090 L (D + D') (f * f')) ∧
    (fun x => ‖f x‖ ^ 2) ∈ W L ^ (2 * D) ∧ (∀ L', (∀ u ∈ L, u ∈ L') → CoreArithmeticNs2090 L' D f) ∧
    ∀ α, IsMatrixLinearMemPred44 α L → IsPolynomialRingsEqPred1404 f ∧ ∀ j, CoreArithmeticNs2090 L (D + α) (derivDef_70 j f)) ∧
  (∀ (ν : Type) (F : ν → polynomialRingsDef_1176 I) (P : MvPolynomial ν ℂ), (∀ a, CoreArithmeticNs2090 L D (F a)) → P.totalDegree ≤ D' →
    CoreArithmeticNs2090 L (D' * D) fun x => MvPolynomial.eval (fun a => F a x) P) ∧
  ∀ (ν : Type) [Fintype ν] (F : ν → polynomialRingsDef_1176 I), ∃ L', Ext L F L' ∧ (∀ u ∈ L, u ∈ L') ∧ (∀ a, CoreArithmeticNs2090 L' 1 (F a)) ∧
    (IsMatrixLinearMemPred44 D L → (∀ a, IsPolynomialRingsEqPred1404 (F a) ∧ ∀ j, CoreArithmeticNs2090 L' D (derivDef_70 j (F a))) → IsMatrixLinearMemPred44 D L')

end CoreArithmeticNs1418
