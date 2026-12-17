import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly59
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace26

set_option autoImplicit false
noncomputable section
namespace AuxNs2186
open MvPolynomial IntermediateField Set
open Filter hiding map
open aux_sym_9017 (auxDef_959 auxDef_8165 auxDef_2564 aux_sym_2744 ht)
open aux_sym_4033.aux_sym_7037 (aux_sym_7783)
open aux_sym_10583 (aux_sym_407 Over aux_sym_9734)
open AuxNs (aux_sym_9762 AuxNs699 aux_sym_377)
open Fintype (card)
section aux_sym_4681
variable {k K ι ν τ τ' : Type} [Field k] [Field K] [Algebra k K] [Fintype ι]
def aux_sym_10007 (O : ValuationSubring K) (F : MvPolynomial τ K) : O.ValueGroup := F.support.sup fun α => O.valuation (F.coeff α)
def AuxNs5902 (δ : ℕ) (P : MvPolynomial τ (MvPolynomial ι k)) : Prop := (∀ q, (∀ α, q ∣ P.coeff α) → IsUnit q) ∧ (P.support.sup fun α => (P.coeff α).totalDegree) = δ
def aux_sym_5223 (y : ι → K) (P : MvPolynomial τ (MvPolynomial ι k)) : MvPolynomial τ K := map (aeval y : MvPolynomial ι k →ₐ[k] K).toRingHom P
def aux_sym_43 (c : K) (R : MvPolynomial (Option τ) K) : MvPolynomial τ K := aeval (fun o : Option τ => o.elim (C c) X) R
def aux_sym_6682 (t : ν → k) (N : MvPolynomial (τ ⊕ ι ⊕ ν) k) : MvPolynomial τ (MvPolynomial ι k) := aeval (Sum.elim X (Sum.elim (C ∘ X) (C ∘ C ∘ t))) N
def aux_sym_5849 (v : aux_sym_9762 k K) (α : ν → K) (t : ν → k) : Prop := ∀ j, v.aux_sym_10637 (α j - algebraMap k K (t j)) 1
def aux_sym_6097 (X : Set (ν → k)) (x x' : ν → k) : Prop := ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : AuxNs699 k E) (α : ν → E) (v v' : aux_sym_9762 k E), aux_sym_5849 v α x ∧ aux_sym_5849 v' α x' ∧ ∀ w t, aux_sym_5849 w α t → t ∈ X
variable (k) (y : ι → K)
def mvpolyDef_327 (O : ValuationSubring K) : Prop := Over k O ∧ ∀ (τ : Type) δ (P : MvPolynomial τ (MvPolynomial ι k)), AuxNs5902 δ P → aux_sym_10007 O (aux_sym_5223 y P) = ht y O ^ δ
def aux_sym_225 (F : MvPolynomial τ K) : MvPolynomial τ (AlgebraicClosure K) := ∏ᶠ s : K →ₐ[adjoin k (range y)] AlgebraicClosure K, map s.toRingHom F
def aux_sym_235 (δ : ℕ) (F : MvPolynomial τ K) : Prop := ∃ c ≠ (0 : AlgebraicClosure K), ∃ P : MvPolynomial τ (MvPolynomial ι k), AuxNs5902 δ P ∧ aux_sym_225 k y F = C c * aux_sym_5223 (algebraMap K _ ∘ y) P
def Le (g : ℕ) (F : MvPolynomial τ K) (G : MvPolynomial τ' K) : Prop := ∃ φ ≠ (0 : K), ∀ O, mvpolyDef_327 k y O → O.valuation φ * aux_sym_10007 O F ≤ aux_sym_10007 O G * ht y O ^ g
def aux_sym_6279 (σ : Type) [Fintype σ] [DecidableEq σ] (O : ValuationSubring K) (b : ι) : Prop := y b ≠ 0 ∧ (∀ l, y l / y b ∈ O) ∧ ∃ (u : σ → K) (i : σ), aux_sym_2744 k O u i ∧ ∀ j ≠ i, u j ∈ range fun l => y l / y b
end aux_sym_4681
def auxDef_9744 (p : ∀ (k K ι τ : Type) [Field k] [Field K] [Algebra k K] [Fintype ι], (ι → K) → Prop) : Prop :=
  auxDef_2564 fun k K ι _ _ _ _ _ => IsAlgClosed k → Nonempty ι → ∀ (τ : Type) (y : ι → K), IsTranscendenceBasis k y → p k K ι τ y

def auxDef_7142 : Prop := ∀ (K τ : Type) [Field K] (O : ValuationSubring K) (F G : MvPolynomial τ K), aux_sym_10007 O (F * G) = aux_sym_10007 O F * aux_sym_10007 O G
def mvpolyAevalDef_80 : Prop := auxDef_959 fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] [Nonempty ι] (y : ι → K), AlgebraicIndependent k y → ∀ a ∈ adjoin k (range y), a ≠ 0 → ∀ δ δ' : ℕ,
  (∀ O, mvpolyDef_327 k y O → O.valuation a * ht y O ^ δ' ≤ ht y O ^ δ) → ∃ p : MvPolynomial ι k, a = aeval y p ∧ p.totalDegree + δ' ≤ δ
def mvpolyAlgHomCoeffDef_2 : Prop := auxDef_9744 fun k K _ τ _ _ _ _ y => ∀ F : MvPolynomial τ K, (∀ α, (aux_sym_225 k y F).coeff α ∈ adjoin k (range (algebraMap K (AlgebraicClosure K) ∘ y))) ∧ (F ≠ 0 ↔ ∃ δ, aux_sym_235 k y δ F)
def mvpolyDef_49 : Prop := auxDef_9744 fun k K _ τ _ _ _ _ y => (∀ φ ≠ (0 : K), aux_sym_235 k y 0 (C φ : MvPolynomial τ K)) ∧ ∀ (F : MvPolynomial τ K) δ δ', aux_sym_235 k y δ F → (∀ G, aux_sym_235 k y δ' G → aux_sym_235 k y (δ + δ') (F * G)) ∧
  ∀ (τ' : Type) (G : MvPolynomial τ' K), aux_sym_235 k y δ' G → Le k y 0 F G → δ ≤ δ' ∧ Le k y (δ' - δ) G F
def auxDef_11408 : Prop := auxDef_9744 fun k K _ τ _ _ _ _ y => ∀ R : MvPolynomial (Option τ) K, (∀ c, aux_sym_43 (algebraMap k K c) R ≠ 0) →
  ∃ (δ : ℕ) (B : MvPolynomial (Option τ) K), aux_sym_235 k y δ B ∧ (∀ c, Le k y 0 (aux_sym_43 (algebraMap k K c) R) B) ∧ ∀ᶠ c in cofinite, aux_sym_235 k y δ (aux_sym_43 (algebraMap k K c) R)
def auxDef_3028 : Prop := aux_sym_3197.auxDef_11751 fun k E _ _ _ ψ => ∀ (ν : Type) [Fintype ν], ∀ α ≠ (0 : ν → E), ∃ R : MvPolynomial (Option ν) k, ∀ c : k, ∃ (v : Fin (aux_sym_377 k ψ) → aux_sym_9762 k E) (t : Fin (aux_sym_377 k ψ) → ν → k),
  aux_sym_43 c R = ∏ i, ∑ j, C (t i j) * X j ∧ range v = {w | w.aux_sym_10637 (ψ - algebraMap k E c) 1} ∧ ∀ i, t i ≠ 0 ∧ ∃ e : E, aux_sym_5849 (v i) (e • α) (t i)
def mvpolySumDef_29 : Prop := auxDef_9744 fun k K _ τ _ _ _ _ y => ∀ (ν : Type) [Fintype ν] (μ : ν → MvPolynomial τ K) (X : Set (ν → k)) δ x x', (∀ t ∈ X, aux_sym_235 k y δ (∑ j, t j • μ j)) → aux_sym_6097 X x x' →
  ∃ g, ∀ J, Le k y g ((∑ j, x' j • μ j) ^ J) ((∑ j, x j • μ j) ^ J)

def auxDef_4192 : Prop := auxDef_959 fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] (ξ : ι → K), ∃ n ≤ card ι, ∃ y : Fin n → K, AlgebraicIndependent k y ∧ (∀ i, y i ∈ aux_sym_9017.aux_sym_251 k ξ) ∧
  (∀ O, Over k O → ht ξ O = ht y O) ∧ ∀ l, IsIntegral (Algebra.adjoin k (range y)) (ξ l)
def auxDef_8218 : Prop := auxDef_8165 fun k _ => ∀ (K ι ν : Type) [Field K] [Algebra k K] [Fintype ι] [Fintype ν] (ξ : ν → K) (a : ι → ν → k), let y := fun i => ∑ j, a i j • ξ j; let X := {x : ν → k | aux_sym_407 k ξ ≤ aux_sym_407 k x}
  AlgebraicIndependent k y → (∀ l, IsIntegral (Algebra.adjoin k (range y)) (ξ l)) → ∀ x ∈ X, ∃ s ∈ X, (∀ i, ∑ j, a i j * s j = 0) ∧ (x = s ∨ aux_sym_6097 X x s)
def auxDef_7877 : Prop := aux_sym_7783 fun σ B => auxDef_8165 fun k _ => ∀ N ≤ σ, ∀ X : Set (Fin N → k), aux_sym_9017.AuxStruct27.AuxNs200 σ X → ∃ S : Set (Fin N → k), S.encard ≤ B ∧ ∀ x ∈ X, ∃ s ∈ S, x = s ∨ aux_sym_6097 X x s
def aux_sym_556 : Prop := auxDef_8165 fun k _ => ∀ (ι τ : Type) [Fintype ι] δ (P : MvPolynomial τ (MvPolynomial ι k)), AuxNs5902 δ P ↔ (∀ α, (P.coeff α).totalDegree ≤ δ) ∧ ∃ (p q : ι → k) (A : (τ →₀ ℕ) → Polynomial k),
  let r := fun α => aeval (fun i => Polynomial.C (p i) + Polynomial.C (q i) * Polynomial.X) (P.coeff α); (∃ α, (r α).coeff δ ≠ 0) ∧ (∀ α, (A α).natDegree ≤ δ) ∧ ∑ α ∈ P.support, A α * r α = 1
def auxDef_9964 : Prop := aux_sym_7783 fun σ B => auxDef_8165 fun k _ => ∀ (τ ι ν : Type) [Fintype τ] [Fintype ι] [Fintype ν] (N : MvPolynomial (τ ⊕ ι ⊕ ν) k), card τ + card ι + card ν ≤ σ → N.totalDegree ≤ σ → ∀ δ,
  ∃ M ≤ B, ∃ (X : Set (Fin M → k)) (e : ν ↪ Fin M), aux_sym_9017.AuxStruct27.AuxNs200 B X ∧ (· ∘ e) '' X = {t | ∃ c ≠ (0 : MvPolynomial ι k), ∃ P : MvPolynomial τ (MvPolynomial ι k), AuxNs5902 δ P ∧ aux_sym_6682 t N = C c * P}
def auxDef_3111 : Prop := auxDef_9744 fun k K ι τ _ _ _ _ y => ∀ (ν : Type) [Fintype ν] (μ : ν → MvPolynomial τ K) (c : ℕ), (∀ j, (μ j).totalDegree ≤ 1 ∧ ∀ O, Over k O → aux_sym_10007 O (μ j) ≤ ht y O ^ c) →
  ∃ N : MvPolynomial (τ ⊕ ι ⊕ ν) k, N.totalDegree ≤ (c + 2) * Module.finrank (adjoin k (range y)) K ∧ ∀ t, aux_sym_225 k y (∑ j, t j • μ j) = aux_sym_5223 (algebraMap K _ ∘ y) (aux_sym_6682 t N)
def auxDef_7607 : Prop := auxDef_2564 fun k K σ _ _ _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → K) (y : κ → K), 1 ∈ range x → IsTranscendenceBasis k y → (∀ O, Over k O → ht x O = ht y O) →
  ∀ O b, aux_sym_6279 k x σ O b → mvpolyDef_327 k y O
def aux_sym_5197 : Prop := aux_sym_7783 fun s B => auxDef_2564 fun k K σ _ _ _ _ _ => IsAlgClosed k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → AuxNs297 k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ aux_sym_9017.aux_sym_251 k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, aux_sym_6279 k x σ O b → O.valuation φ * aux_sym_9734 O (U j) ^ J ≤ aux_sym_9734 O (U i) ^ J * ht x O ^ g
def auxDef_2060 : Prop := auxDef_4192 → auxDef_3111 → auxDef_9964 → auxDef_7877 → mvpolySumDef_29 → auxDef_7607 → aux_sym_5197
end AuxNs2186
